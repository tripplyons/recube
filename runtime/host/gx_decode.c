/* Texture decoding: the console's block formats to RGBA8. */
#include "gx.h"

#include <string.h>

/* Block width, height and size in bytes of each texture format. */
static const struct { uint8_t bw, bh, bytes; } blocks[16] = {
    [0] = { 8, 8, 32 }, [1] = { 8, 4, 32 }, [2] = { 8, 4, 32 }, [3] = { 4, 4, 32 },
    [4] = { 4, 4, 32 }, [5] = { 4, 4, 32 }, [6] = { 4, 4, 64 }, [8] = { 8, 8, 32 },
    [9] = { 8, 4, 32 }, [10] = { 4, 4, 32 }, [14] = { 8, 8, 32 } };

uint32_t gx_texture_bytes(uint32_t w, uint32_t h, uint32_t format) {
    uint32_t bw = blocks[format & 15].bw, bh = blocks[format & 15].bh;
    if (!bw) return 0;
    return ((w + bw - 1) / bw) * ((h + bh - 1) / bh) * blocks[format & 15].bytes;
}

static inline uint32_t rgba(uint32_t r, uint32_t g, uint32_t b, uint32_t a) { return r | g << 8 | b << 16 | a << 24; }
static inline uint32_t x5(uint32_t v) { return v << 3 | v >> 2; }
static inline uint32_t x6(uint32_t v) { return v << 2 | v >> 4; }

static inline uint32_t rgb565(uint32_t v) { return rgba(x5(v >> 11), x6(v >> 5 & 63), x5(v & 31), 255); }
static inline uint32_t rgb5a3(uint32_t v) {
    if (v & 0x8000) return rgba(x5(v >> 10 & 31), x5(v >> 5 & 31), x5(v & 31), 255);
    return rgba((v >> 8 & 15) * 17, (v >> 4 & 15) * 17, (v & 15) * 17, (v >> 12 & 7) * 255 / 7);
}
static inline uint32_t ia8(uint32_t v) { return rgba(v & 0xFF, v & 0xFF, v & 0xFF, v >> 8); }

static inline uint32_t lookup(const uint8_t *tlut, uint32_t format, uint32_t i) {
    uint32_t v = rd16(tlut + 2 * i);
    return format == 0 ? ia8(v) : format == 1 ? rgb565(v) : rgb5a3(v);
}

/* One 4x4 block of the compressed format into a region of an 8-wide block. */
static void dxt(uint32_t *out, const uint8_t *s) {
    uint32_t c0 = rd16(s), c1 = rd16(s + 2), c[4];
    uint32_t r0 = x5(c0 >> 11), g0 = x6(c0 >> 5 & 63), b0 = x5(c0 & 31);
    uint32_t r1 = x5(c1 >> 11), g1 = x6(c1 >> 5 & 63), b1 = x5(c1 & 31);
    c[0] = rgba(r0, g0, b0, 255);
    c[1] = rgba(r1, g1, b1, 255);
    if (c0 > c1) {
        c[2] = rgba((r0 * 5 + r1 * 3) >> 3, (g0 * 5 + g1 * 3) >> 3, (b0 * 5 + b1 * 3) >> 3, 255);
        c[3] = rgba((r0 * 3 + r1 * 5) >> 3, (g0 * 3 + g1 * 5) >> 3, (b0 * 3 + b1 * 5) >> 3, 255);
    } else {
        c[2] = rgba((r0 + r1) / 2, (g0 + g1) / 2, (b0 + b1) / 2, 255);
        c[3] = c[2] & 0x00FFFFFF;
    }
    for (int y = 0; y < 4; y++)
        for (int x = 0; x < 4; x++) out[y * 8 + x] = c[s[4 + y] >> (6 - 2 * x) & 3];
}

/* Decode one block to `out`, row by row, block width times block height pixels. */
static void block(uint32_t *out, const uint8_t *s, uint32_t format, const uint8_t *tlut, uint32_t tf) {
    uint32_t v;
    switch (format) {
    case 0:
        for (int i = 0; i < 64; i++) { v = (s[i / 2] >> (i & 1 ? 0 : 4) & 15) * 17; out[i] = rgba(v, v, v, v); }
        break;
    case 1: for (int i = 0; i < 32; i++) { v = s[i]; out[i] = rgba(v, v, v, v); } break;
    case 2: for (int i = 0; i < 32; i++) { v = (s[i] & 15) * 17; out[i] = rgba(v, v, v, (s[i] >> 4) * 17); } break;
    case 3: for (int i = 0; i < 16; i++) out[i] = ia8(rd16(s + 2 * i)); break;
    case 4: for (int i = 0; i < 16; i++) out[i] = rgb565(rd16(s + 2 * i)); break;
    case 5: for (int i = 0; i < 16; i++) out[i] = rgb5a3(rd16(s + 2 * i)); break;
    case 6: for (int i = 0; i < 16; i++) out[i] = rgba(s[2 * i + 1], s[32 + 2 * i], s[33 + 2 * i], s[2 * i]); break;
    case 8: for (int i = 0; i < 64; i++) out[i] = lookup(tlut, tf, s[i / 2] >> (i & 1 ? 0 : 4) & 15); break;
    case 9: for (int i = 0; i < 32; i++) out[i] = lookup(tlut, tf, s[i]); break;
    case 10: for (int i = 0; i < 16; i++) out[i] = lookup(tlut, tf, rd16(s + 2 * i) & 0x3FFF); break;
    case 14: dxt(out, s); dxt(out + 4, s + 8); dxt(out + 32, s + 16); dxt(out + 36, s + 24); break;
    default: for (int i = 0; i < 64; i++) out[i] = rgba(255, 0, 255, 255);
    }
}

void gx_decode_texture(uint8_t *out, const uint8_t *src, uint32_t w, uint32_t h, uint32_t format,
                       const uint8_t *tlut, uint32_t tlut_format) {
    uint32_t bw = blocks[format & 15].bw, bh = blocks[format & 15].bh, bytes = blocks[format & 15].bytes;
    uint32_t tmp[64];
    if (!bw) { memset(out, 0xFF, (size_t)w * h * 4); return; }
    for (uint32_t by = 0; by < h; by += bh)
        for (uint32_t bx = 0; bx < w; bx += bw, src += bytes) {
            block(tmp, src, format, tlut, tlut_format);
            uint32_t cols = w - bx < bw ? w - bx : bw;
            for (uint32_t y = 0; y < bh && by + y < h; y++)
                memcpy(out + ((size_t)(by + y) * w + bx) * 4, tmp + y * bw, cols * 4);
        }
}
