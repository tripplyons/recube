/* The run loop of the game host. See host.h. */
#include "render.h"

#include <limits.h>
#include <mach-o/dyld.h>
#include <pthread.h>
#include <signal.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

extern const uint8_t embed_dol[], embed_dol_end[], embed_modules[], embed_modules_end[];
extern const char embed_symbols[], embed_symbols_end[];

const char *host_stop_reason;
uint64_t host_frames;
static uint64_t frame_limit;
static double seconds_limit;
static volatile sig_atomic_t interrupted;
static uint64_t idle_sleeps;

bool host_quit_asked;
const char *host_log_path;

void host_stop(const char *why) { if (!host_stop_reason) host_stop_reason = why; }
void host_quit(const char *why) { if (!host_stop_reason) { host_quit_asked = true; host_stop_reason = why; } }

/* The dispatcher asks for a block that the image does not have. Stop the guest. */
static void stop_stub(void) {}
void *no_block(uint32_t pc) {
    (void)pc;
    guest_ctx[STATUS] = ST_NOBLOCK;
    return (void *)stop_stub;
}

/* ---------------------------------------------------------------- PC samples */

/* Where the guest was at each timer wake-up. Printed when the guest stops, to show
 * where a guest that makes no progress spends its time. */
#define SAMPLE_SLOTS 4096
static struct { uint32_t pc, count; } samples[SAMPLE_SLOTS];

static void sample(uint32_t pc) {
    uint32_t i = (pc >> 2) * 2654435761u >> 20;
    for (int k = 0; k < 8; k++, i = (i + 1) & (SAMPLE_SLOTS - 1)) {
        if (samples[i].pc == pc || !samples[i].count) { samples[i].pc = pc; samples[i].count++; return; }
    }
}

static void print_samples(void) {
    fprintf(stderr, "most frequent PCs at timer wake-ups:\n");
    for (int n = 0; n < 12; n++) {
        int best = -1;
        for (int i = 0; i < SAMPLE_SLOTS; i++)
            if (samples[i].count && (best < 0 || samples[i].count > samples[best].count)) best = i;
        if (best < 0) break;
        fprintf(stderr, "  %8u  %08x %s\n", samples[best].count, samples[best].pc, sym_name(samples[best].pc));
        samples[best].count = 0;
    }
}

/* ---------------------------------------------------------------- report */

static void report(void) {
    uint32_t pc = guest_ctx[PC];
    fprintf(stderr, "\nguest stopped: %s\n", host_stop_reason);
    fprintf(stderr, "pc %08x %s\nlr %08x %s\n", pc, sym_name(pc), guest_ctx[LR], sym_name(guest_ctx[LR]));
    if (is_ram(pc)) fprintf(stderr, "instruction %08x\n", rd32(guest_mem + pc));
    fprintf(stderr, "msr %08x cr %08x ctr %08x xer %08x srr0 %08x srr1 %08x frames %llu\n", guest_ctx[MSR], guest_ctx[CR],
            guest_ctx[CTR], guest_ctx[XER], guest_ctx[SPR + SPR_SRR0], guest_ctx[SPR + SPR_SRR1], (unsigned long long)host_frames);
    for (int i = 0; i < 32; i++) fprintf(stderr, "r%-2d %08x%s", i, guest_ctx[i], i % 8 == 7 ? "\n" : " ");
    fprintf(stderr, "call stack:\n");
    uint32_t sp = guest_ctx[1];
    for (int depth = 0; depth < 24 && ram_at(sp, 8); depth++) {
        uint32_t next = ram32(sp), lr = ram_at(next, 8) ? ram32(next + 4) : 0;
        if (!ram_at(next, 8) || next <= sp) break;
        fprintf(stderr, "  %08x %s\n", lr, sym_name(lr));
        sp = next;
    }
    print_samples();
    fprintf(stderr, "sleeps in the guest's idle loop: %llu\n", (unsigned long long)idle_sleeps);
}

/* ---------------------------------------------------------------- run loop */

static void on_sigint(int sig) { (void)sig; interrupted = 1; }

static void run(void) {
    _Atomic uint32_t *status = (_Atomic uint32_t *)&guest_ctx[STATUS];
    uint64_t start = cpu_ticks();
    /* The guest thread sleeps to exact deadlines (cpu_idle). */
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    while (!host_stop_reason) {
        run_blocks(guest_ctx, guest_mem);
        uint32_t st = atomic_load(status), pc = guest_ctx[PC];
        switch (st) {
        case ST_RUN: case ST_POKE: break;
        case ST_ENV:
            if (!rel_hook(pc)) interp_step();
            break;
        case ST_SC: cpu_exception(0xC00, pc, 0); break;
        case ST_NOBLOCK:
            /* Code that runs with address translation off (the exception vectors, the
             * OS routines that set up the BAT registers) has a physical PC. The model
             * has no translation, and the image holds the same code at the cached
             * address. */
            if (pc < RAM_SIZE && pc_has_block(pc | RAM_BASE)) guest_ctx[PC] = pc | RAM_BASE;
            else host_stop("no recompiled code at this pc");
            break;
        default: host_stop("the guest executed an instruction that the model does not define"); break;
        }
        if (host_stop_reason) break;
        /* The timer thread writes the status only while it is 0, so this store cannot
         * race with it. A wake-up that arrived meanwhile is in cpu_poked. */
        atomic_store(status, ST_RUN);
        if (atomic_exchange(&cpu_poked, 0)) {
            sample(pc);
            for (;;) {
                ev_run_due();
                if (interrupted) host_quit("interrupted");
                if (frame_limit && host_frames >= frame_limit) host_quit("frame limit reached");
                if (seconds_limit > 0 && (double)(cpu_ticks() - start) > seconds_limit * TICKS_PER_SEC) host_quit("time limit reached");
                cpu_check_interrupts();
                /* A guest that waits for an interrupt: sleep in place of the turns of its loop. */
                if (host_stop_reason || !cpu_idle_loop(guest_ctx[PC])) break;
                cpu_idle();
                idle_sleeps++;
            }
        }
        cpu_check_interrupts();
    }
    audio_finish();
    report();
}

bool input_script(const char *path);     /* input.c */

/* ---------------------------------------------------------------- application bundle */

/* tools/gameapp.sh puts this executable in an application bundle with the disc image
 * beside it (Contents/MacOS/game, Contents/Resources/disc.img). The path of that image,
 * or 0 for an executable that is not in such a bundle. */
static const char *bundle_disc(void) {
    static char path[PATH_MAX + 32];
    char exe[PATH_MAX];
    uint32_t n = sizeof exe;
    if (_NSGetExecutablePath(exe, &n) || !realpath(exe, path)) return 0;
    char *slash = strrchr(path, '/');
    if (!slash) return 0;
    strcpy(slash, "/../Resources/disc.img");
    return access(path, R_OK) ? 0 : path;
}

/* A game that the Finder started has /dev/null for its messages. Send them to
 * ~/Library/Logs/recube/GAMEID.log. */
static void log_to_file(void) {
    static char path[1024];
    char id[7] = { 0 };
    const char *home = getenv("HOME");
    struct stat err, null;
    if (!home || stat("/dev/null", &null)) return;
    if (!fstat(2, &err) && !(S_ISCHR(err.st_mode) && err.st_rdev == null.st_rdev)) return;
    disc_read(0, (uint8_t *)id, 6);
    for (int i = 0; i < 6; i++)
        if (!(id[i] >= '0' && id[i] <= '9') && !(id[i] >= 'A' && id[i] <= 'Z')) id[i] = '_';
    snprintf(path, sizeof path, "%s/Library/Logs/recube", home);
    mkdir(path, 0755);
    size_t n = strlen(path);
    snprintf(path + n, sizeof path - n, "/%s.log", id);
    if (!freopen(path, "w", stderr)) return;
    setvbuf(stderr, 0, _IOLBF, 0);
    host_log_path = path;
}

int main(int argc, char **argv) {
    const char *disc = 0, *dump = 0, *card = 0, *wav = 0;
    int scale = 2, dump_every = 1;
    double volume = 1.0;
    bool headless = false, usage = false;
    for (int i = 1; i < argc; i++) {
        bool arg = i + 1 < argc;
        if (!strcmp(argv[i], "--frames") && arg) frame_limit = strtoull(argv[++i], 0, 0);
        else if (!strcmp(argv[i], "--seconds") && arg) seconds_limit = atof(argv[++i]);
        else if (!strcmp(argv[i], "--scale") && arg) scale = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--speed") && arg) cpu_speed = atof(argv[++i]);
        else if (!strcmp(argv[i], "--dump") && arg) dump = argv[++i];
        else if (!strcmp(argv[i], "--card") && arg) card = argv[++i];
        else if (!strcmp(argv[i], "--wav") && arg) wav = argv[++i];
        else if (!strcmp(argv[i], "--volume") && arg) volume = atof(argv[++i]);
        else if (!strcmp(argv[i], "--dump-every") && arg) dump_every = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--script") && arg) { if (!input_script(argv[++i])) { perror(argv[i]); return 2; } }
        else if (!strcmp(argv[i], "--headless")) headless = true;
        else if (argv[i][0] != '-' && !disc) disc = argv[i];
        else { usage = true; break; }
    }
    bool bundled = !disc && !usage;
    if (bundled) disc = bundle_disc();
    if (!disc || usage) {
        fprintf(stderr, "usage: %s DISC [options]\n"
                        "In an application bundle, DISC defaults to Contents/Resources/disc.img.\n"
                        "  --scale N        render at N times the console's resolution (default 2)\n"
                        "  --headless       no window\n"
                        "  --frames N       stop after N frames\n"
                        "  --seconds N      stop after N seconds of guest time\n"
                        "  --speed X        run guest time X times as fast as real time\n"
                        "  --card FILE      memory card image for slot A, \"none\" for an empty slot\n"
                        "                   (default: ~/Library/Application Support/recube/GAMEID.raw)\n"
                        "  --dump DIR       write frames to DIR as PNG files\n"
                        "  --dump-every N   write every Nth frame only\n"
                        "  --volume X       sound output volume from 0 to 1 (default 1)\n"
                        "  --wav FILE       write the sound output to FILE\n"
                        "  --script FILE    scripted controller input (see input.c)\n"
                        "GC_LOG=cpu,mmio,pi,vi,di,si,exi,dsp,ai,gx,os selects log categories.\n", argv[0]);
        return 2;
    }
    log_init();
    sym_init(embed_symbols, (size_t)(embed_symbols_end - embed_symbols));
    if (!disc_open(disc)) return 2;
    if (bundled) log_to_file();
    guest_init_image(embed_dol, (size_t)(embed_dol_end - embed_dol));
    rel_init(embed_modules, (size_t)(embed_modules_end - embed_modules));
    disc_boot();
    cpu_init();
    pi_init(); vi_init(); di_init(); si_init(); exi_init(); dsp_init(); ai_init(); gx_init();
    char card_path[1024];
    if (!card) {
        /* One card for each game, named by the game ID at the start of memory. */
        const char *home = getenv("HOME");
        snprintf(card_path, sizeof card_path, "%s/Library/Application Support/recube", home ? home : ".");
        mkdir(card_path, 0755);
        size_t n = strlen(card_path);
        snprintf(card_path + n, sizeof card_path - n, "/%.6s.raw", (const char *)guest_mem + RAM_BASE);
        card = card_path;
    }
    if (strcmp(card, "none")) card_open(card);
    /* Sound goes to the output device only in a window at real-time speed. */
    audio_init(!headless && cpu_speed == 1.0, volume, wav);
    rd_init(scale, dump, dump_every);
    signal(SIGINT, on_sigint);
    cpu_start_timer();
    /* The window shows the game's name from the disc header. */
    char title[0x41] = { 0 };
    disc_read(0x20, (uint8_t *)title, 0x40);
    if (headless) run(); else window_run(run, scale, title[0] ? title : "recube");
    return 0;
}
