/* The graphics processor's CPU-side registers: the command processor, the pixel
 * engine, and the write-gather pipe. */
#include "gx.h"

#include <string.h>

static uint16_t cp[0x40], pe[0x10];
static uint8_t gather[32];
static unsigned gathered;

/* ---------------------------------------------------------------- pixel engine */

static void pe_update(void) {
    pi_irq(IRQ_PE_TOKEN, (pe[5] & 1) && (pe[5] & 4));
    pi_irq(IRQ_PE_FINISH, (pe[5] & 2) && (pe[5] & 8));
}

void pe_token(uint16_t token, bool interrupt) { pe[7] = token; if (interrupt) { pe[5] |= 4; pe_update(); } }
void pe_finish(void) { pe[5] |= 8; pe_update(); }

uint32_t pe_read(uint32_t off) { return off < 0x20 ? pe[off >> 1] : 0; }

void pe_write(uint32_t off, uint32_t v) {
    if (off >= 0x20) return;
    if (off == 0x0A) { pe[5] = (uint16_t)((pe[5] & 0xC & ~v) | (v & 3)); pe_update(); return; }
    pe[off >> 1] = (uint16_t)v;
}

/* ---------------------------------------------------------------- command processor */

/* The graphics processor reads the FIFO as soon as data arrives, so the read pointer
 * always equals the write pointer and the FIFO is always idle and empty. */
static uint32_t cp32(int i) { return (uint32_t)cp[i + 1] << 16 | cp[i]; }
static void set_cp32(int i, uint32_t v) { cp[i] = (uint16_t)v; cp[i + 1] = (uint16_t)(v >> 16); }

uint32_t cp_read(uint32_t off) {
    switch (off) {
    case 0x00: return 0x000C | (cp[0] & 0x10);            /* read idle, command idle */
    case 0x30: case 0x32: return 0;                       /* distance between the pointers */
    case 0x38: return cp[0x34 >> 1];                      /* read pointer = write pointer */
    case 0x3A: return cp[0x36 >> 1];
    }
    return off < 0x80 ? cp[off >> 1] : 0;
}

void cp_write(uint32_t off, uint32_t v) {
    if (off >= 0x80) return;
    LOG(LOG_GX, "CP %02x <- %04x\n", off, v);
    cp[off >> 1] = (uint16_t)v;
}

/* ---------------------------------------------------------------- write-gather pipe */

/* The pipe collects stores to 0xCC008000 and writes them to the FIFO in memory 32
 * bytes at a time. With the FIFO linked to the graphics processor, the same bytes are
 * its commands. */
static void wgp_flush(void) {
    uint8_t *p = ram_at(pi_fifo_wp, 32);
    if (p) memcpy(p, gather, 32);
    pi_fifo_wp = pi_fifo_wp == pi_fifo_end ? pi_fifo_base : pi_fifo_wp + 32;
    if (cp[1] & 0x10) {                                   /* linked */
        set_cp32(0x34 >> 1, pi_fifo_wp);
        gx_fifo_data(gather, 32);
    }
    gathered = 0;
}

void wgp_write(int size, uint64_t v) {
    for (int i = size - 1; i >= 0; i--) {
        gather[gathered++] = (uint8_t)(v >> (8 * i));
        if (gathered == 32) wgp_flush();
    }
}

void gx_init(void) { gx_draw_init(); }
