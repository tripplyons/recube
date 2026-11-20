/* The graphics command stream: register loads, display lists, and draw commands. */
#include "gx.h"

#include <stdlib.h>
#include <string.h>

void pe_token(uint16_t token, bool interrupt);      /* gx.c */
void pe_finish(void);

struct gx_regs gx;
static uint32_t bp_mask = 0xFFFFFF;

/* ---------------------------------------------------------------- register loads */

static void load_bp(uint32_t w) {
    uint32_t r = w >> 24, v = (gx.bp[r] & ~bp_mask) | (w & bp_mask & 0xFFFFFF);
    if (r == BP_MASK) { bp_mask = w & 0xFFFFFF; return; }
    bp_mask = 0xFFFFFF;
    LOG(LOG_GX, "BP %02x <- %06x\n", r, v);
    switch (r) {
    case BP_DONE:
        if (v & 2) { gx_draw_flush(); pe_finish(); }
        return;
    case BP_TOKEN: gx.bp[r] = v; pe_token((uint16_t)v, false); return;
    case BP_TOKEN_INT: gx.bp[r] = v; pe_token((uint16_t)v, true); return;
    case BP_COPY: gx.bp[r] = v; gx_bp_copy(); return;
    case BP_TLUT_LOAD: gx_draw_flush(); gx.bp[r] = v; gx_load_tlut(); return;
    }
    if (r >= BP_TEV_REG && r < BP_TEV_REG + 8) {
        /* Bit 23 selects the constant color registers. */
        uint32_t *reg = v >> 23 ? &gx.tev_konst[r - BP_TEV_REG] : &gx.tev_color[r - BP_TEV_REG];
        if (*reg != v) { gx_draw_flush(); *reg = v; }
        return;
    }
    /* A new image address can name new texture data even when the value is the same. */
    bool image = (r >= 0x94 && r < 0x98) || (r >= 0xB4 && r < 0xB8);
    if (gx.bp[r] == v && !image) return;
    gx_draw_flush();
    gx.bp[r] = v;
    if (r >= 0x80 && r < 0xC0) gx_tex_touch((int)(r & 3) + (r >= 0xA0 ? 4 : 0));
    gx_state_changed();
}

static void load_cp(uint32_t r, uint32_t v) {
    LOG(LOG_GX, "CP %02x <- %08x\n", r, v);
    switch (r & 0xF0) {
    case 0x30: gx.mat_a = v; break;
    case 0x40: gx.mat_b = v; break;
    case 0x50: gx.vcd_lo = v; break;
    case 0x60: gx.vcd_hi = v; break;
    case 0x70: gx.vat[0][r & 7] = v; break;
    case 0x80: gx.vat[1][r & 7] = v; break;
    case 0x90: gx.vat[2][r & 7] = v; break;
    case 0xA0: gx.array_base[r & 15] = v; break;
    case 0xB0: gx.array_stride[r & 15] = v & 0xFF; break;
    }
}

static void set_xf(uint32_t addr, uint32_t v) {
    if (addr < 0x1000) { gx.xf[addr].u = v; return; }
    addr -= 0x1000;
    if (addr >= 0x60 || gx.xr[addr].u == v) return;
    /* The viewport is part of the render state. Everything else takes effect when
     * vertices are transformed. */
    if (addr >= XR_VIEWPORT && addr < XR_VIEWPORT + 6) { gx_draw_flush(); gx_state_changed(); }
    gx.xr[addr].u = v;
}

static void load_xf(uint32_t addr, uint32_t n, const uint8_t *p) {
    LOG(LOG_GX, "XF %04x, %u words\n", addr, n);
    for (uint32_t i = 0; i < n; i++) set_xf(addr + i, rd32(p + 4 * i));
}

/* Load transform memory from one element of an indexed array. */
static void load_indexed(int k, uint32_t index, uint32_t v) {
    uint32_t n = (v >> 12) + 1, addr = v & 0xFFF;
    const uint8_t *p = ram_at(gx.array_base[12 + k] + index * gx.array_stride[12 + k], 4 * n);
    if (!p) { WARN_N(10, "GX: indexed load from outside memory\n"); return; }
    for (uint32_t i = 0; i < n; i++) set_xf(addr + i, rd32(p + 4 * i));
}

/* ---------------------------------------------------------------- commands */

/* Perform the complete commands in p[0..len). Return the number of bytes used. */
static uint32_t run(const uint8_t *p, uint32_t len, bool in_list) {
    uint32_t i = 0;
    while (i < len) {
        uint32_t op = p[i], left = len - i;
        if (op & 0x80) {
            if (left < 3) break;
            uint32_t n = rd16(p + i + 1), size = gx_vertex_size(op & 7);
            if (left - 3 < n * size) break;
            gx_draw_command((op >> 3) & 7, op & 7, n, p + i + 3);
            i += 3 + n * size;
            continue;
        }
        switch (op) {
        case 0x00: case 0x44: case 0x48: i++; continue;
        case 0x08:
            if (left < 6) return i;
            load_cp(p[i + 1], rd32(p + i + 2));
            i += 6;
            continue;
        case 0x10: {
            if (left < 5) return i;
            uint32_t n = (rd16(p + i + 1) & 0xF) + 1;
            if (left < 5 + 4 * n) return i;
            load_xf(rd16(p + i + 3), n, p + i + 5);
            i += 5 + 4 * n;
            continue;
        }
        case 0x20: case 0x28: case 0x30: case 0x38:
            if (left < 5) return i;
            load_indexed((int)(op - 0x20) >> 3, rd16(p + i + 1), rd16(p + i + 3));
            i += 5;
            continue;
        case 0x40: {
            if (left < 9) return i;
            uint32_t addr = rd32(p + i + 1), size = rd32(p + i + 5);
            i += 9;
            const uint8_t *list = ram_at(addr, size);
            if (in_list) WARN_N(10, "GX: display list call inside a display list\n");
            else if (!list) WARN_N(10, "GX: display list at %08x outside memory\n", addr);
            else run(list, size, true);
            continue;
        }
        case 0x61:
            if (left < 5) return i;
            load_bp(rd32(p + i + 1));
            i += 5;
            continue;
        }
        WARN_N(20, "GX: unknown command %02x\n", op);
        i++;
    }
    return i;
}

/* Bytes of an incomplete command, kept until the rest arrives. */
static uint8_t *pending;
static uint32_t pending_len, pending_cap;

void gx_fifo_data(const uint8_t *p, uint32_t len) {
    if (pending_len + len > pending_cap) {
        pending_cap = (pending_len + len) * 2 + 4096;
        pending = realloc(pending, pending_cap);
    }
    memcpy(pending + pending_len, p, len);
    pending_len += len;
    uint32_t used = run(pending, pending_len, false);
    memmove(pending, pending + used, pending_len - used);
    pending_len -= used;
}
