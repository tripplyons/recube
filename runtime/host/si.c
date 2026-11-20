/* The serial interface: four controller ports. input.c supplies the controller state. */
#include "host.h"

#include <string.h>

struct pad pads[4];

static uint32_t outbuf[4], inbuf_hi[4], inbuf_lo[4];
static uint32_t poll, comcsr, sisr, exilk;
static uint8_t iobuf[128];

/* SISR has six bits for each channel, channel 0 at the top. */
#define RDST(c) (0x20000000u >> (8 * (c)))
#define NOREP(c) (0x08000000u >> (8 * (c)))

static void update_irq(void) {
    bool rdst = false;
    for (int c = 0; c < 4; c++) rdst |= (sisr & RDST(c)) != 0;
    comcsr = rdst ? comcsr | 0x10000000u : comcsr & ~0x10000000u;
    pi_irq(IRQ_SI, (comcsr & 0x80000000u && comcsr & 0x40000000u) || (comcsr & 0x10000000u && comcsr & 0x08000000u));
}

/* The eight bytes of a controller's answer to the poll command, by poll mode. */
static void pad_report(int c, uint8_t *r) {
    const struct pad *p = &pads[c];
    unsigned mode = outbuf[c] >> 8 & 7;
    r[0] = (uint8_t)(p->buttons >> 8);
    r[1] = (uint8_t)(p->buttons | 0x80);        /* the origin is valid */
    r[2] = p->sx; r[3] = p->sy;
    switch (mode) {
    case 0: case 5: case 6: case 7: r[4] = p->cx; r[5] = p->cy; r[6] = (uint8_t)((p->lt & 0xF0) | p->rt >> 4); r[7] = 0; break;
    case 1: r[4] = (uint8_t)((p->cx & 0xF0) | p->cy >> 4); r[5] = p->lt; r[6] = p->rt; r[7] = 0; break;
    case 2: r[4] = (uint8_t)((p->cx & 0xF0) | p->cy >> 4); r[5] = (uint8_t)((p->lt & 0xF0) | p->rt >> 4); r[6] = 0; r[7] = 0; break;
    case 3: r[4] = p->cx; r[5] = p->cy; r[6] = p->lt; r[7] = p->rt; break;
    default: r[4] = p->cx; r[5] = p->cy; r[6] = 0; r[7] = 0; break;
    }
}

/* Called once per field: the answer of every polled controller arrives. */
void si_poll(void) {
    input_update();
    for (int c = 0; c < 4; c++) {
        if (!(poll & (0x80u >> c))) continue;
        if (!pads[c].connected) { inbuf_hi[c] = 0x80000000u; sisr |= NOREP(c); continue; }
        uint8_t r[8];
        pad_report(c, r);
        inbuf_hi[c] = rd32(r) & 0x3FFFFFFFu;
        inbuf_lo[c] = rd32(r + 4);
        sisr |= RDST(c);
        pads[c].rumble = (outbuf[c] & 3) == 1;
    }
    update_irq();
}

/* A command sent with SICOMCSR: the request and the answer share the buffer. */
static void transfer(void) {
    int c = comcsr >> 1 & 3;
    uint32_t inlen = comcsr >> 8 & 0x7F;
    if (!inlen) inlen = 128;
    uint8_t cmd = iobuf[0], r[128];
    memset(r, 0, sizeof r);
    bool ok = pads[c].connected;
    if (ok) {
        switch (cmd) {
        case 0x00: case 0xFF: r[0] = 0x09; r[1] = 0x00; r[2] = 0x00; break;    /* standard controller */
        case 0x40: pad_report(c, r); break;
        case 0x41: case 0x42:                                                   /* origin, recalibrate */
            pad_report(c, r);
            r[2] = r[3] = r[4] = r[5] = 0x80; r[6] = r[7] = 0; r[8] = r[9] = 0;
            break;
        default: WARN_N(10, "SI command %02x on port %d\n", cmd, c); ok = false;
        }
    }
    LOG(LOG_SI, "transfer port %d cmd %02x -> %s %02x%02x%02x%02x\n", c, cmd, ok ? "ok" : "no response", r[0], r[1], r[2], r[3]);
    if (ok) { memcpy(iobuf, r, inlen); comcsr &= ~0x20000000u; }
    else { sisr |= NOREP(c); comcsr |= 0x20000000u; }
    comcsr = (comcsr & ~1u) | 0x80000000u;
    update_irq();
}

static void si_event(void) { transfer(); }

uint32_t si_read(uint32_t off) {
    if (off >= 0x80) return rd32(iobuf + ((off - 0x80) & 0x7C));
    if (off < 0x30) {
        uint32_t c = off / 12, v;
        switch (off % 12) {
        case 0: return outbuf[c];
        case 4: v = inbuf_hi[c]; sisr &= ~RDST(c); update_irq(); return v;
        default: v = inbuf_lo[c]; sisr &= ~RDST(c); update_irq(); return v;
        }
    }
    switch (off) {
    case 0x30: return poll;
    case 0x34: return comcsr;
    case 0x38: return sisr;
    case 0x3C: return exilk;
    }
    return 0;
}

void si_write(uint32_t off, uint32_t v) {
    if (off >= 0x80) { wr32(iobuf + ((off - 0x80) & 0x7C), v); return; }
    if (off < 0x30) { if (off % 12 == 0) outbuf[off / 12] = v; return; }
    switch (off) {
    case 0x30: poll = v; LOG(LOG_SI, "poll %08x\n", v); break;
    case 0x34:
        if (v & 0x80000000u) comcsr &= ~0x80000000u;             /* acknowledge transfer complete */
        comcsr = (comcsr & 0xB0000000u) | (v & 0x487F7F06u);
        if (v & 1) { comcsr |= 1; ev_after(EV_SI, 4000); }      /* the answer takes about 100 microseconds */
        update_irq();
        break;
    case 0x38:
        /* Error bits clear when written as 1. Bit 31 latches the output buffers. */
        sisr &= ~(v & 0x0F0F0F0Fu);
        break;
    case 0x3C: exilk = v; break;
    }
}

void si_init(void) {
    ev_register(EV_SI, si_event);
    for (int c = 0; c < 4; c++) { pads[c].sx = pads[c].sy = pads[c].cx = pads[c].cy = 0x80; }
    pads[0].connected = true;
}
