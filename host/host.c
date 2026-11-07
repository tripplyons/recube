/* Editable game host. Not part of the IDS contract: the benchmarks use runtime/runtime.c.
 *
 * It runs recompiled blocks through runtime/dispatch.S like the pinned runtime, and in
 * addition acts as the guest's environment. When a block stops with status 3 (the
 * guest needs its environment, PC at the instruction), the host performs that one
 * instruction and resumes at PC + 4:
 *   - time base reads (mftb, mfspr 268/269) come from the host clock at the bus rate / 4;
 *   - decrementer reads and writes keep a plain value;
 *   - loads and stores to the uncached RAM mirror (0xC0000000) go to RAM, and those to
 *     the locked cache (0xE0000000) go to a 16 KiB scratch area.
 * Anything else (hardware registers at 0xCC000000, traps, DMA) stops the run with a
 * report. This is the first piece of the hardware layer. */
#include <math.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

enum { CR = 32, XER = 33, LR = 34, CTR = 35, PC = 36, STATUS = 37, FPSCR = 38, MSR = 39,
       FPR0 = 64, FPR1 = 128, SPR = 1024, SLOTS = 2048 };

uint32_t ids_ctx[SLOTS];
uint8_t *ids_mem;

struct block_entry { uint32_t pc, pad; void *code; };
extern struct block_entry ids_block_table[];
extern uint64_t ids_block_count;
void ids_run(uint32_t *ctx, uint8_t *mem);

static uint32_t be32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static void put32(uint32_t a, uint32_t v) {
    uint8_t *p = ids_mem + a;
    p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v;
}

static void load_dol(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *d = malloc((size_t)n);
    if (n < 0x100 || fread(d, 1, (size_t)n, f) != (size_t)n) { fprintf(stderr, "bad dol\n"); exit(2); }
    fclose(f);
    for (int i = 0; i < 18; i++) {
        uint32_t off = be32(d + 4 * i), addr = be32(d + 0x48 + 4 * i), size = be32(d + 0x90 + 4 * i);
        if (size == 0) continue;
        if ((uint64_t)off + size > (uint64_t)n) { fprintf(stderr, "bad dol section\n"); exit(2); }
        for (uint32_t k = 0; k < size; k++) ids_mem[(uint32_t)(addr + k)] = d[off + k];
    }
    memset(ids_ctx, 0, sizeof ids_ctx);
    ids_ctx[PC] = be32(d + 0xE0);
    free(d);
}

static void boot_state(void) {
    put32(0x80000020, 0x0D15EA5E);
    put32(0x80000024, 1);
    put32(0x80000028, 0x01800000);
    put32(0x8000002C, 3);
    put32(0x800000F0, 0x01800000);
    put32(0x800000F8, 162000000);
    put32(0x800000FC, 486000000);
    ids_ctx[MSR] = 0x00002032;
    ids_ctx[SPR + 287] = 0x00083214;
}

#define CODE_BASE 0x80000000u
#define CODE_WORDS (0x01800000u / 4)
static void **lookup_table;

void host_ret(void);
__asm__(".text\n.p2align 2\n_host_ret:\n ret\n");

void *ids_lookup(uint32_t pc) {
    uint32_t i = (pc - CODE_BASE) / 4;
    void *code = 0;
    if (!(pc & 3) && i < CODE_WORDS) code = lookup_table[i];
    if (!code) {
        fprintf(stderr, "stop: no recompiled block for pc %08x (instruction %08x)\n", pc,
                (pc - CODE_BASE) < 0x01800000u ? be32(ids_mem + pc) : 0);
        /* Status 4 and a block that only returns make the dispatcher stop. */
        ids_ctx[STATUS] = 4;
        return (void *)host_ret;
    }
    return code;
}

/* ---------------------------------------------------------------- environment */

static struct timespec t0;
static uint64_t n_tb, n_mirror, n_dec, n_other;

static uint64_t timebase(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    uint64_t ns = (uint64_t)(t.tv_sec - t0.tv_sec) * 1000000000ull + (uint64_t)(t.tv_nsec - t0.tv_nsec);
    return ns * 162000000ull / 4 / 1000000000ull;
}

static uint32_t fld(uint32_t w, int a, int b) { return (w >> (31 - b)) & ((1u << (b - a + 1)) - 1); }

static const char *stop_reason;
static uint32_t stop_ea;

/* Host pointer for a non-RAM guest address, or null when it is not memory. */
static uint8_t *mem_at(uint32_t ea, uint32_t size) {
    if (ea >= 0xC0000000u && ea + size <= 0xC1800000u) return ids_mem + (ea - 0x40000000u);
    if (ea >= 0xE0000000u && ea + size <= 0xE0004000u) return ids_mem + ea;
    return 0;
}

static uint64_t ld(const uint8_t *p, int n) { uint64_t v = 0; for (int i = 0; i < n; i++) v = v << 8 | p[i]; return v; }
static void st(uint8_t *p, int n, uint64_t v) { for (int i = n - 1; i >= 0; i--) { p[i] = (uint8_t)v; v >>= 8; } }

static uint64_t fpr(int i) { return (uint64_t)ids_ctx[FPR0 + 2 * i + 1] << 32 | ids_ctx[FPR0 + 2 * i]; }
static void set_ps(int i, uint64_t v, int both) {
    ids_ctx[FPR0 + 2 * i] = (uint32_t)v; ids_ctx[FPR0 + 2 * i + 1] = (uint32_t)(v >> 32);
    if (both) { ids_ctx[FPR1 + 2 * i] = (uint32_t)v; ids_ctx[FPR1 + 2 * i + 1] = (uint32_t)(v >> 32); }
}

/* Spec.Fp.loadS and storeS. */
static uint64_t load_s(uint32_t x) {
    if ((x >> 23 & 0xFF) == 0xFF && (x & 0x7FFFFF))
        return (uint64_t)(x >> 31) << 63 | 0x7FFull << 52 | (uint64_t)(x & 0x7FFFFF) << 29;
    float f; memcpy(&f, &x, 4); double d = f; uint64_t r; memcpy(&r, &d, 8); return r;
}
static uint32_t store_s(uint64_t x) {
    if ((x >> 52 & 0x7FF) > 896 || (x << 1) == 0) return (uint32_t)(x >> 62 << 30 | (x >> 29 & 0x3FFFFFFF));
    double d; memcpy(&d, &x, 8); float f = (float)d; uint32_t r; memcpy(&r, &f, 4); return r;
}

/* One memory access to the mirror or locked cache. Returns 0 if it is not memory. */
static int mem_insn(uint32_t w) {
    uint32_t op = fld(w, 0, 5), d = fld(w, 6, 10), a = fld(w, 11, 15), b = fld(w, 16, 20);
    uint32_t xo = fld(w, 21, 30);
    int16_t si = (int16_t)(w & 0xFFFF);
    uint32_t ra0 = a ? ids_ctx[a] : 0;
    int size = 0, store = 0, upd = 0, kind = 0; /* kind 0 int zero-ext, 1 sign-ext halfword, 2 lfs, 3 lfd, 4 byte-reversed, 5 stfiwx */
    uint32_t ea;
    if (op >= 32 && op <= 55) {
        static const int sz[12] = { 4, 4, 1, 1, 4, 4, 1, 1, 2, 2, 2, 2 };
        if (op <= 43 || op == 44 || op == 45) {
            int k = (op - 32) / 2;
            size = op <= 43 ? sz[k] : 2;
            store = (op >= 36 && op <= 39) || op == 44 || op == 45;
            kind = (op == 42 || op == 43) ? 1 : 0;
        } else if (op >= 48) {
            int k = (op - 48) / 2;
            size = (k == 0 || k == 2) ? 4 : 8;
            store = k >= 2;
            kind = (k == 0 || k == 2) ? 2 : 3;
        } else return 0; /* lmw/stmw */
        upd = op & 1;
        ea = (upd ? ids_ctx[a] : ra0) + (uint32_t)(int32_t)si;
    } else if (op == 31) {
        switch (xo) {
        case 23: size = 4; break;           case 55: size = 4; upd = 1; break;
        case 87: size = 1; break;           case 119: size = 1; upd = 1; break;
        case 151: size = 4; store = 1; break; case 183: size = 4; store = 1; upd = 1; break;
        case 215: size = 1; store = 1; break; case 247: size = 1; store = 1; upd = 1; break;
        case 279: size = 2; break;           case 311: size = 2; upd = 1; break;
        case 343: size = 2; kind = 1; break; case 375: size = 2; kind = 1; upd = 1; break;
        case 407: size = 2; store = 1; break; case 439: size = 2; store = 1; upd = 1; break;
        case 534: size = 4; kind = 4; break; case 662: size = 4; kind = 4; store = 1; break;
        case 790: size = 2; kind = 4; break; case 918: size = 2; kind = 4; store = 1; break;
        case 535: size = 4; kind = 2; break; case 567: size = 4; kind = 2; upd = 1; break;
        case 599: size = 8; kind = 3; break; case 631: size = 8; kind = 3; upd = 1; break;
        case 663: size = 4; kind = 2; store = 1; break; case 695: size = 4; kind = 2; store = 1; upd = 1; break;
        case 727: size = 8; kind = 3; store = 1; break; case 759: size = 8; kind = 3; store = 1; upd = 1; break;
        case 983: size = 4; kind = 5; store = 1; break;
        default: return 0;
        }
        ea = (upd ? ids_ctx[a] : ra0) + ids_ctx[b];
    } else return 0;
    uint8_t *p = mem_at(ea, (uint32_t)size);
    if (!p) {
        stop_ea = ea;
        stop_reason = (ea >> 16) >= 0xCC00 && (ea >> 16) < 0xCE00 ? (store ? "hardware register store" : "hardware register load")
                                                                  : (store ? "store outside memory" : "load outside memory");
        return 0;
    }
    if (!store) {
        uint64_t v = ld(p, size);
        if (kind == 4) v = size == 2 ? (uint32_t)((v & 0xFF) << 8 | v >> 8) : __builtin_bswap32((uint32_t)v);
        if (kind == 1) v = (uint32_t)(int32_t)(int16_t)v;
        if (kind == 2) set_ps((int)d, load_s((uint32_t)v), 1);
        else if (kind == 3) set_ps((int)d, v, 0);
        else ids_ctx[d] = (uint32_t)v;
    } else {
        uint64_t v = ids_ctx[d];
        if (kind == 2) v = store_s(fpr((int)d));
        else if (kind == 3) v = fpr((int)d);
        else if (kind == 5) v = (uint32_t)fpr((int)d);
        else if (kind == 4) v = size == 2 ? ((v & 0xFF) << 8 | (v >> 8 & 0xFF)) : __builtin_bswap32((uint32_t)v);
        st(p, size, v);
    }
    if (upd) ids_ctx[a] = ea;
    n_mirror++;
    return 1;
}

/* Perform the instruction at PC for the guest. Returns 0 when the host cannot. */
static int environment(void) {
    uint32_t pc = ids_ctx[PC];
    if (pc - CODE_BASE >= 0x01800000u) { stop_reason = "pc outside memory"; return 0; }
    uint32_t w = be32(ids_mem + pc);
    uint32_t op = fld(w, 0, 5), xo = fld(w, 21, 30), d = fld(w, 6, 10);
    uint32_t spr = fld(w, 16, 20) << 5 | fld(w, 11, 15);
    if (op == 31 && (xo == 371 || xo == 339) && (spr == 268 || spr == 269)) {
        uint64_t tb = timebase();
        ids_ctx[d] = spr == 268 ? (uint32_t)tb : (uint32_t)(tb >> 32);
        n_tb++;
    } else if (op == 31 && xo == 339 && spr == 22) {
        ids_ctx[d] = ids_ctx[SPR + 22]; n_dec++;
    } else if (op == 31 && xo == 467 && spr == 22) {
        ids_ctx[SPR + 22] = ids_ctx[d]; n_dec++;
    } else if (op == 31 && xo == 467 && (spr == 284 || spr == 285)) {
        n_other++; /* time base writes: the host clock keeps running */
    } else if (!mem_insn(w)) {
        if (!stop_reason) stop_reason = "unmodeled instruction";
        return 0;
    }
    ids_ctx[PC] = pc + 4;
    ids_ctx[STATUS] = 0;
    return 1;
}

static void report(void) {
    printf("status %u pc %08x cr %08x xer %08x lr %08x ctr %08x fpscr %08x msr %08x\n",
           ids_ctx[STATUS], ids_ctx[PC], ids_ctx[CR], ids_ctx[XER], ids_ctx[LR], ids_ctx[CTR],
           ids_ctx[FPSCR], ids_ctx[MSR]);
    for (int i = 0; i < 32; i++) printf("r%d %08x%s", i, ids_ctx[i], i % 8 == 7 ? "\n" : " ");
    printf("environment calls: time base %llu, decrementer %llu, mirror/locked cache %llu, other %llu\n",
           (unsigned long long)n_tb, (unsigned long long)n_dec, (unsigned long long)n_mirror,
           (unsigned long long)n_other);
    fflush(stdout);
}

static void on_alarm(int sig) {
    (void)sig;
    fprintf(stderr, "stop: time limit (last block exit pc %08x)\n", ids_ctx[PC]);
    report();
    _exit(5);
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s game.dol [seconds]\n", argv[0]); return 2; }
    size_t span = (1ull << 32) + (1u << 16);
    ids_mem = mmap(0, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (ids_mem == MAP_FAILED) { perror("mmap"); return 2; }
    if (mprotect(ids_mem + (1ull << 32), 1u << 16, PROT_NONE)) { perror("mprotect"); return 2; }
    lookup_table = calloc(CODE_WORDS, sizeof(void *));
    for (uint64_t k = ids_block_count; k-- > 0;) {
        uint32_t pc = ids_block_table[k].pc, i = (pc - CODE_BASE) / 4;
        if (!(pc & 3) && i < CODE_WORDS) lookup_table[i] = ids_block_table[k].code;
    }
    load_dol(argv[1]);
    boot_state();
    clock_gettime(CLOCK_MONOTONIC, &t0);
    signal(SIGALRM, on_alarm);
    alarm(argc > 2 ? (unsigned)atoi(argv[2]) : 20);
    for (;;) {
        ids_run(ids_ctx, ids_mem);
        if (ids_ctx[STATUS] != 3 || !environment()) break;
    }
    report();
    uint32_t pc = ids_ctx[PC];
    uint32_t w = pc - CODE_BASE < 0x01800000u ? be32(ids_mem + pc) : 0;
    if (ids_ctx[STATUS] == 3)
        fprintf(stderr, "stop: %s at pc %08x, instruction %08x%s", stop_reason, pc, w, stop_ea ? "" : "\n");
    if (ids_ctx[STATUS] == 3 && stop_ea) fprintf(stderr, ", address %08x\n", stop_ea);
    if (ids_ctx[STATUS] == 2) fprintf(stderr, "stop: fault at pc %08x, instruction %08x\n", pc, w);
    if (ids_ctx[STATUS] == 1) fprintf(stderr, "stop: sc at pc %08x\n", pc);
    if (ids_ctx[STATUS] == 4) fprintf(stderr, "stop: no recompiled block (see above)\n");
    return 1;
}
