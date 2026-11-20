/* Exceptions, the time base, the decrementer, and timed events.
 *
 * Guest time is host time: the time base counts at 40.5 MHz of the host's monotonic
 * clock. A timer thread wakes the guest thread several thousand times a second by
 * setting the status slot, which every block tail tests. The guest thread then runs
 * the events that are due and takes pending interrupts. */
#include "host.h"

#include <pthread.h>
#include <time.h>

atomic_int cpu_poked;
bool cpu_irq_line;

static uint64_t t0_ns, tb_bias;
static uint64_t dec_set_at;       /* time base when the guest last wrote DEC */
static uint32_t dec_value;
static bool dec_pending;

static uint64_t now_ns(void) { return clock_gettime_nsec_np(CLOCK_UPTIME_RAW); }

/* Guest time per host time. Values above 1 make test runs shorter. */
double cpu_speed = 1.0;

uint64_t cpu_ticks(void) {
    uint64_t ns = now_ns() - t0_ns;
    if (cpu_speed != 1.0) ns = (uint64_t)((double)ns * cpu_speed);
    return tb_bias + ns * 81 / 2000;
}

/* ---------------------------------------------------------------- events */

static event_fn ev_fn[EV_COUNT];
static uint64_t ev_due[EV_COUNT];       /* 0 = not pending */
static uint64_t ev_next = UINT64_MAX;

static void ev_recompute(void) {
    uint64_t m = UINT64_MAX;
    for (int i = 0; i < EV_COUNT; i++) if (ev_due[i] && ev_due[i] < m) m = ev_due[i];
    ev_next = m;
}
void ev_register(int id, event_fn fn) { ev_fn[id] = fn; }
void ev_at(int id, uint64_t deadline) { ev_due[id] = deadline ? deadline : 1; ev_recompute(); }
void ev_after(int id, uint64_t ticks) { ev_at(id, cpu_ticks() + ticks); }
void ev_cancel(int id) { ev_due[id] = 0; ev_recompute(); }

void ev_run_due(void) {
    if (ev_next == UINT64_MAX) return;
    uint64_t now = cpu_ticks();
    while (ev_next <= now) {
        for (int i = 0; i < EV_COUNT; i++)
            if (ev_due[i] && ev_due[i] <= now) { ev_due[i] = 0; ev_fn[i](); }
        ev_recompute();
    }
}

/* ---------------------------------------------------------------- idle */

/* True if the code at pc is a loop that only an interrupt handler can end: loads from
 * the small data areas (base r13 or r2, always RAM), compares, and a branch back to pc.
 * Each turn of such a loop computes the same values, so the host can sleep through
 * the turns. An OS that has no thread to run waits in a loop of this kind. */
bool cpu_idle_loop(uint32_t pc) {
    static uint32_t known_pc;
    static bool known;
    if (pc == known_pc) return known;
    known_pc = pc;
    known = false;
    for (uint32_t a = pc; a < pc + 32 && ram_at(a, 4); a += 4) {
        uint32_t w = ram32(a), op = w >> 26, ra = w >> 16 & 31;
        bool load = (op == 32 || op == 34 || op == 40 || op == 42) && (ra == 13 || ra == 2);
        bool compare = op == 10 || op == 11 || (op == 31 && ((w >> 1 & 0x3FF) == 0 || (w >> 1 & 0x3FF) == 32));
        if (load || compare) continue;
        /* b or bc, relative, without link, back to pc. */
        if (op == 18 && !(w & 3)) known = a + (((int32_t)(w << 6) >> 6) & ~3) == pc;
        else if (op == 16 && !(w & 3)) known = a + (uint32_t)(int16_t)(w & 0xFFFC) == pc;
        break;
    }
    return known;
}

/* Sleep until the next event is due, for 1 ms at most. */
void cpu_idle(void) {
    uint64_t now = cpu_ticks();
    if (ev_next <= now) return;
    uint64_t ns = (ev_next - now) * 2000 / 81;
    if (cpu_speed != 1.0) ns = (uint64_t)((double)ns / cpu_speed);
    struct timespec ts = { 0, (long)(ns < 1000000 ? ns : 1000000) };
    nanosleep(&ts, 0);
}

/* ---------------------------------------------------------------- decrementer */

static void dec_event(void) { dec_pending = true; }

void cpu_set_dec(uint32_t v) {
    dec_set_at = cpu_ticks();
    dec_value = v;
    /* The exception is raised when the value passes from 0 to -1. */
    if (v & 0x80000000u) ev_cancel(EV_DEC);
    else ev_at(EV_DEC, dec_set_at + v + 1);
}

uint32_t cpu_get_dec(void) { return dec_value - (uint32_t)(cpu_ticks() - dec_set_at); }

/* ---------------------------------------------------------------- exceptions */

void cpu_exception(uint32_t vector, uint32_t srr0, uint32_t srr1_bits) {
    uint32_t msr = guest_ctx[MSR];
    guest_ctx[SPR + SPR_SRR0] = srr0;
    guest_ctx[SPR + SPR_SRR1] = (msr & 0x87C0FFFFu) | srr1_bits;
    /* Clear POW, EE, PR, FP, FE0, SE, BE, FE1, IR, DR, RI. */
    guest_ctx[MSR] = msr & ~0x0004EF36u;
    /* The vectors are at physical addresses. The model has no address translation, and
     * the image holds the vector code at the cached address of the same memory. */
    guest_ctx[PC] = RAM_BASE | vector;
    if (!rel_vector_ok(vector)) host_stop("exception vector code differs from the recompiled image");
    LOG(LOG_CPU, "exception %04x from %08x msr %08x\n", vector, srr0, msr);
}

void cpu_check_interrupts(void) {
    if (!(guest_ctx[MSR] & MSR_EE)) return;
    if (cpu_irq_line) cpu_exception(0x500, guest_ctx[PC], 0);
    else if (dec_pending) { dec_pending = false; cpu_exception(0x900, guest_ctx[PC], 0); }
}

/* ---------------------------------------------------------------- timer thread */

static void *timer_thread(void *arg) {
    (void)arg;
    pthread_set_qos_class_self_np(QOS_CLASS_USER_INTERACTIVE, 0);
    _Atomic uint32_t *status = (_Atomic uint32_t *)&guest_ctx[STATUS];
    for (;;) {
        struct timespec ts = { 0, (long)(125000 / (cpu_speed < 1 ? 1 : cpu_speed)) };
        nanosleep(&ts, 0);
        atomic_store(&cpu_poked, 1);
        uint32_t run = ST_RUN;
        /* Only a running guest is poked, so a stop that a block wrote is never lost. */
        atomic_compare_exchange_strong(status, &run, ST_POKE);
    }
    return 0;
}

void cpu_init(void) {
    t0_ns = now_ns();
    /* The IPL sets the time base from the clock chip: time since 2000-01-01, local. */
    time_t t = time(0);
    struct tm lt;
    localtime_r(&t, &lt);
    tb_bias = (uint64_t)(t + lt.tm_gmtoff - 946684800) * TICKS_PER_SEC;
    ev_register(EV_DEC, dec_event);
    cpu_set_dec(0xFFFFFFFFu);
}

void cpu_start_timer(void) {
    pthread_t th;
    pthread_create(&th, 0, timer_thread, 0);
}
