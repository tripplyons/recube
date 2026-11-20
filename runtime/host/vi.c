/* The video interface: display timing and the four display interrupts.
 *
 * NTSC timing: 525 lines per frame of two fields, 59.94 fields per second, or 263 lines
 * per field without interlace. PAL timing: 625 lines, 50 fields per second. The game
 * selects the format in the display configuration register. No PAL game has run on
 * this code yet. The beam position follows guest time. The picture itself comes from
 * the graphics processor's copy to the external frame buffer, not from the frame
 * buffer address registers. */
#include "host.h"

void si_poll(void);     /* si.c */

static uint16_t reg[0x40];
#define LINE_TICKS (pal() ? 2592u : 2574u)   /* 40.5 MHz / 15625 or 15734.27 lines per second */
static uint64_t origin;           /* time of line 1 of some frame */
static uint64_t due[4];

static bool pal(void) { return (reg[1] >> 8 & 3) == 1; }
static uint32_t lines(void) { return reg[1] & 4 ? (pal() ? 313 : 263) : (pal() ? 625 : 525); }
static uint64_t frame_ticks(void) { return (uint64_t)lines() * LINE_TICKS; }

static bool enabled(int i) { return reg[0x18 + 2 * i] & 0x1000; }
static bool status(int i) { return reg[0x18 + 2 * i] & 0x8000; }

static void update_irq(void) {
    bool any = false;
    for (int i = 0; i < 4; i++) any |= enabled(i) && status(i);
    pi_irq(IRQ_VI, any);
}

/* The next time after `now` at which the beam is at the line of interrupt i. */
static uint64_t next_time(int i, uint64_t now) {
    uint32_t line = reg[0x18 + 2 * i] & 0x3FF;
    if (line < 1) line = 1;
    uint64_t ft = frame_ticks(), t = origin + (uint64_t)(line - 1) * LINE_TICKS;
    if (t <= now) t += ((now - t) / ft + 1) * ft;
    return t;
}

static void schedule(void) {
    uint64_t now = cpu_ticks(), first = UINT64_MAX;
    for (int i = 0; i < 4; i++) {
        if (!enabled(i)) { due[i] = 0; continue; }
        if (!due[i]) due[i] = next_time(i, now);
        if (due[i] < first) first = due[i];
    }
    if (first == UINT64_MAX) ev_cancel(EV_VI); else ev_at(EV_VI, first);
}

static void vi_event(void) {
    uint64_t now = cpu_ticks();
    bool fired = false;
    for (int i = 0; i < 4; i++) {
        if (due[i] && due[i] <= now) {
            reg[0x18 + 2 * i] |= 0x8000;
            due[i] = next_time(i, now);
            fired = true;
        }
    }
    if (fired) { si_poll(); update_irq(); }
    schedule();
}

uint32_t vi_read(uint32_t off) {
    uint64_t t = (cpu_ticks() - origin) % frame_ticks();
    switch (off) {
    case 0x2C: return (uint32_t)(t / LINE_TICKS) + 1;                 /* vertical position */
    case 0x2E: return (uint32_t)(t % LINE_TICKS) * (pal() ? 864 : 858) / LINE_TICKS + 1; /* horizontal position */
    }
    return off < 0x80 ? reg[off >> 1] : 0;
}

void vi_write(uint32_t off, uint32_t v) {
    if (off >= 0x80) return;
    LOG(LOG_VI, "reg %02x <- %04x\n", off, v);
    reg[off >> 1] = (uint16_t)v;
    if (off == 0x02 && (v & 2)) reg[1] &= ~2;       /* reset */
    if (off >= 0x30 && off < 0x40) {
        int i = (int)(off - 0x30) / 4;
        due[i] = 0;                                  /* the line may have changed */
        update_irq();
        schedule();
    }
}

void vi_init(void) {
    origin = cpu_ticks();
    ev_register(EV_VI, vi_event);
}
