/* The audio interface: the streaming sample counter. The DSP side of audio output
 * (the sample DMA) is in dsp.c. */
#include "host.h"

static uint32_t cr, vol, it;
static uint64_t count_base, count_since;    /* samples before, and the time the count started */

static uint32_t rate(void) { return cr & 2 ? 48000 : 32000; }

/* The rate of the sample DMA that dsp.c runs: bit 6 selects 32 kHz. */
uint32_t ai_dma_rate(void) { return cr & 0x40 ? 32000 : 48000; }

static uint32_t count(void) {
    if (!(cr & 1)) return (uint32_t)count_base;
    return (uint32_t)(count_base + (cpu_ticks() - count_since) * rate() / TICKS_PER_SEC);
}

static void update_irq(void) { pi_irq(IRQ_AI, (cr & 4) && (cr & 8)); }

static void schedule(void) {
    ev_cancel(EV_AI);
    if (!(cr & 1)) return;
    uint32_t now = count(), left = it - now;
    if (left == 0 || left > 0x40000000u) return;
    ev_after(EV_AI, (uint64_t)left * TICKS_PER_SEC / rate() + 1);
}

static void ai_event(void) {
    if ((cr & 1) && count() - it < 0x40000000u) { cr |= 8; update_irq(); }
    else schedule();
}

uint32_t ai_read(uint32_t off) {
    switch (off) {
    case 0x00: return cr;
    case 0x04: return vol;
    case 0x08: return count();
    case 0x0C: return it;
    }
    return 0;
}

void ai_write(uint32_t off, uint32_t v) {
    switch (off) {
    case 0x00: {
        uint32_t now = count();
        if (v & 8) cr &= ~8u;                           /* acknowledge */
        cr = (cr & 8) | (v & 0x57);
        count_base = v & 0x20 ? 0 : now;                /* bit 5 resets the counter */
        count_since = cpu_ticks();
        update_irq();
        schedule();
        break;
    }
    case 0x04: vol = v; break;
    case 0x0C: it = v; schedule(); break;
    }
}

void ai_init(void) { ev_register(EV_AI, ai_event); }
