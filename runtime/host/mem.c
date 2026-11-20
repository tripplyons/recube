/* Guest addresses outside main RAM, and the hardware register map at 0xCC000000. */
#include "gx.h"

#include <string.h>

uint8_t *ram_at(uint32_t ea, uint32_t len) {
    uint32_t top = ea >> 28, off = ea & 0x0FFFFFFFu;
    /* Cached (0x8), uncached (0xC) and physical (0x0) addresses name the same RAM.
     * Prelinked modules live above the console's 24 MiB, and the game hands their
     * data to the hardware by physical address like any other. */
    if ((top == 0x8 || top == 0xC || top == 0x0) && off < MODEL_SIZE && len <= MODEL_SIZE - off)
        return guest_mem + RAM_BASE + off;
    return 0;
}

/* The locked cache: 16 KiB of scratch memory at 0xE0000000. */
uint8_t *lc_at(uint32_t ea, uint32_t len) {
    if (ea >= 0xE0000000u && ea - 0xE0000000u < 0x4000u && len <= 0x4000u - (ea - 0xE0000000u))
        return guest_mem + ea;
    return 0;
}

struct device { uint32_t (*read)(uint32_t); void (*write)(uint32_t, uint32_t); int width; const char *name; };

/* Devices by bits 8-15 of the address. */
static const struct device *device_at(uint32_t ea, uint32_t *off) {
    static const struct device cp = { cp_read, cp_write, 2, "CP" }, pe = { pe_read, pe_write, 2, "PE" },
        vi = { vi_read, vi_write, 2, "VI" }, pi = { pi_read, pi_write, 4, "PI" },
        mi = { mi_read, mi_write, 2, "MI" }, dsp = { dsp_read, dsp_write, 2, "DSP" },
        di = { di_read, di_write, 4, "DI" }, si = { si_read, si_write, 4, "SI" },
        exi = { exi_read, exi_write, 4, "EXI" }, ai = { ai_read, ai_write, 4, "AI" };
    uint32_t a = ea & 0xFFFF;
    *off = a & 0xFF;
    switch (a >> 8) {
    case 0x00: return &cp;
    case 0x10: return &pe;
    case 0x20: return &vi;
    case 0x30: return &pi;
    case 0x40: return &mi;
    case 0x50: return &dsp;
    case 0x60: return &di;
    case 0x64: return &si;
    case 0x68: return &exi;
    case 0x6C: return &ai;
    }
    if (a >= 0x6000 && a < 0x6400) { *off = a - 0x6000; return &di; }
    if (a >= 0x6400 && a < 0x6800) { *off = a - 0x6400; return &si; }
    if (a >= 0x6800 && a < 0x6C00) { *off = a - 0x6800; return &exi; }
    if (a >= 0x6C00 && a < 0x7000) { *off = a - 0x6C00; return &ai; }
    return 0;
}

static uint64_t reg_read(const struct device *d, uint32_t off, int size) {
    if (size == d->width) return d->read(off);
    if (size > d->width) {      /* join */
        uint64_t v = 0;
        for (int i = 0; i < size; i += d->width) v = v << (8 * d->width) | d->read(off + (uint32_t)i);
        return v;
    }
    uint32_t base = off & ~(uint32_t)(d->width - 1);
    uint32_t v = d->read(base);
    int shift = 8 * (d->width - size - (int)(off - base));
    return (v >> shift) & ((1u << (8 * size)) - 1);
}

static void reg_write(const struct device *d, uint32_t off, int size, uint64_t v) {
    if (size == d->width) { d->write(off, (uint32_t)v); return; }
    if (size > d->width) {      /* split */
        for (int i = 0; i < size; i += d->width)
            d->write(off + (uint32_t)i, (uint32_t)(v >> (8 * (size - d->width - i))) & (d->width == 2 ? 0xFFFFu : 0xFFFFFFFFu));
        return;
    }
    uint32_t base = off & ~(uint32_t)(d->width - 1);
    int shift = 8 * (d->width - size - (int)(off - base));
    uint32_t m = ((1u << (8 * size)) - 1) << shift;
    d->write(base, (d->read(base) & ~m) | ((uint32_t)v << shift & m));
}

static uint64_t ld(const uint8_t *p, int n) { uint64_t v = 0; for (int i = 0; i < n; i++) v = v << 8 | p[i]; return v; }
static void st(uint8_t *p, int n, uint64_t v) { for (int i = n - 1; i >= 0; i--) { p[i] = (uint8_t)v; v >>= 8; } }

uint64_t mem_read(uint32_t ea, int size) {
    uint8_t *p = ram_at(ea, (uint32_t)size);
    if (!p) p = lc_at(ea, (uint32_t)size);
    if (p) return ld(p, size);
    if ((ea & 0xFF000000u) == 0xC8000000u) {       /* a pixel of the frame buffer */
        uint32_t x = ea >> 2 & 0x3FF, y = ea >> 12 & 0x3FF;
        return ea & 0x00400000 ? gx_peek_z(x, y) : gx_peek_color(x, y);
    }
    if ((ea & 0xFFFF0000u) == 0xCC000000u) {
        uint32_t off;
        const struct device *d = device_at(ea, &off);
        if (d) {
            uint64_t v = reg_read(d, off, size);
            LOG(LOG_MMIO, "read%d  %s+%03x -> %llx\n", size * 8, d->name, off, (unsigned long long)v);
            return v;
        }
        WARN_N(20, "read of unknown hardware register %08x at pc %08x\n", ea, guest_ctx[PC]);
        return 0;
    }
    fprintf(stderr, "load from unmapped address %08x\n", ea);
    host_stop("load outside memory");
    return 0;
}

void mem_write(uint32_t ea, int size, uint64_t v) {
    if ((ea & 0xFFFFFFE0u) == 0xCC008000u) { wgp_write(size, v); return; }
    if ((ea & 0xFF000000u) == 0xC8000000u) return;  /* a store to a frame buffer pixel */
    uint8_t *p = ram_at(ea, (uint32_t)size);
    if (!p) p = lc_at(ea, (uint32_t)size);
    if (p) { st(p, size, v); return; }
    if ((ea & 0xFFFF0000u) == 0xCC000000u) {
        uint32_t off;
        const struct device *d = device_at(ea, &off);
        if (d) {
            LOG(LOG_MMIO, "write%d %s+%03x <- %llx\n", size * 8, d->name, off, (unsigned long long)v);
            reg_write(d, off, size, v);
            return;
        }
        WARN_N(20, "write of unknown hardware register %08x <- %llx at pc %08x\n", ea, (unsigned long long)v, guest_ctx[PC]);
        return;
    }
    fprintf(stderr, "store to unmapped address %08x\n", ea);
    host_stop("store outside memory");
}
