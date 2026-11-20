/* The texture cache. A texture is known by its address, shape and a hash of its data,
 * so a texture that the game rewrites in place becomes a new entry.
 *
 * A copy out of the frame buffer never reaches guest memory. The renderer keeps it as
 * a texture, and a short marker in guest memory at the copy's address says that the
 * copy is still what the game has there. */
#include "render.h"

#include <stdlib.h>
#include <string.h>

struct entry {
    uint32_t addr, w, h, format, levels;
    uint64_t hash;
    int handle;
    uint64_t used;                       /* frame of the last use */
};
#define SLOTS 8192
static struct entry table[SLOTS];
static uint64_t frame;

struct copy { uint32_t addr, w, h, serial; int handle; };
#define COPIES 64
static struct copy copies[COPIES];
static uint32_t copy_serial;
#define COPY_MAGIC 0x45464243u

/* What each texture map resolved to, valid while `gen` matches. */
static struct { uint32_t gen, seen; int handle; float size[2]; } memo[8];
static uint32_t tlut_gen;

void gx_tex_touch(int map) { memo[map].gen++; }

static uint64_t hash_bytes(const uint8_t *p, size_t n, uint64_t h) {
    uint64_t a = h ^ 0x9E3779B97F4A7C15ull, b = h + n, c = 0xD6E8FEB86659FD93ull, d = 0xA0761D6478BD642Full;
    while (n >= 32) {
        uint64_t w[4];
        memcpy(w, p, 32);
        a = (a ^ w[0]) * 0x9FB21C651E98DF25ull; b = (b ^ w[1]) * 0xC2B2AE3D27D4EB4Full;
        c = (c ^ w[2]) * 0x165667B19E3779F9ull; d = (d ^ w[3]) * 0x27D4EB2F165667C5ull;
        a ^= a >> 29; b ^= b >> 31; c ^= c >> 30; d ^= d >> 28;
        p += 32; n -= 32;
    }
    for (; n; n--, p++) a = (a ^ *p) * 0x100000001B3ull;
    return a ^ (b << 1) ^ (c >> 1) ^ d * 31;
}

void gx_load_tlut(void) {
    uint32_t src = (gx.bp[BP_TLUT_ADDR] & 0x1FFFFF) << 5, load = gx.bp[BP_TLUT_LOAD];
    uint32_t dst = (load & 0x3FF) << 9, n = (load >> 10 & 0x7FF) * 32;
    const uint8_t *p = ram_at(src, n);
    if (!p || dst + n > sizeof gx.tmem) { WARN_N(10, "GX: lookup table load outside memory\n"); return; }
    memcpy(gx.tmem + dst, p, n);
    tlut_gen++;
}

static struct copy *find_copy(uint32_t addr) {
    for (int i = 0; i < COPIES; i++)
        if (copies[i].handle >= 0 && copies[i].serial && copies[i].addr == addr) return &copies[i];
    return 0;
}

static bool copy_alive(const struct copy *c) {
    const uint8_t *p = ram_at(c->addr, 12);
    return p && rd32(p) == COPY_MAGIC && rd32(p + 4) == c->serial && rd32(p + 8) == ~c->serial;
}

void gx_tex_copy(uint32_t addr, int handle, uint32_t w, uint32_t h, uint32_t format) {
    (void)format;
    uint8_t *p = ram_at(addr, 32);
    if (!p) { rd_texture_free(handle); return; }
    struct copy *c = find_copy(addr);
    if (c) rd_texture_free(c->handle);
    for (int i = 0; i < COPIES && !c; i++) {
        if (!copies[i].serial) c = &copies[i];
        else if (!copy_alive(&copies[i])) { rd_texture_free(copies[i].handle); c = &copies[i]; }
    }
    if (!c) { c = &copies[copy_serial % COPIES]; rd_texture_free(c->handle); }
    *c = (struct copy){ addr, w, h, ++copy_serial, handle };
    wr32(p, COPY_MAGIC); wr32(p + 4, c->serial); wr32(p + 8, ~c->serial);
    for (int i = 0; i < 8; i++) gx_tex_touch(i);
}

static int lookup(uint32_t addr, uint32_t w, uint32_t h, uint32_t format, uint32_t levels, uint32_t tlut_reg) {
    /* The size of all levels. Stop at the last level that lies in memory. */
    uint32_t total = 0, n = 0;
    for (; n < levels; n++) {
        uint32_t lw = w >> n, lh = h >> n;
        if (n && (!lw || !lh)) break;
        uint32_t bytes = gx_texture_bytes(lw ? lw : 1, lh ? lh : 1, format);
        if (!ram_at(addr, total + bytes)) break;
        total += bytes;
    }
    levels = n;
    const uint8_t *src = ram_at(addr, total);
    if (!levels || !src) { WARN_N(10, "GX: texture at %08x outside memory\n", addr); return -1; }

    const uint8_t *tlut = gx.tmem + ((tlut_reg & 0x3FF) << 9);
    uint32_t tf = tlut_reg >> 10 & 3;
    uint64_t hash = hash_bytes(src, total, format);
    if (format >= 8 && format <= 10)
        hash = hash_bytes(tlut, format == 8 ? 32 : format == 9 ? 512 : 32768, hash ^ tf);

    uint32_t slot = (uint32_t)((hash ^ addr * 0x9E3779B1u) % SLOTS);
    struct entry *e = 0, *victim = 0;
    for (int k = 0; k < 16; k++) {
        struct entry *c = &table[(slot + (uint32_t)k) % SLOTS];
        if (c->w && c->hash == hash && c->addr == addr && c->w == w && c->h == h && c->format == format && c->levels == levels) { e = c; break; }
        if (!victim || !c->w || (victim->w && c->used < victim->used)) victim = c;
    }
    if (!e) {
        e = victim;
        if (e->w) rd_texture_free(e->handle);
        /* All levels, one after another. */
        size_t pixels = 0;
        for (uint32_t i = 0; i < levels; i++) pixels += (size_t)((w >> i) ? w >> i : 1) * ((h >> i) ? h >> i : 1);
        uint8_t *buf = malloc(pixels * 4), *out = buf;
        for (uint32_t i = 0; i < levels; i++) {
            uint32_t lw = (w >> i) ? w >> i : 1, lh = (h >> i) ? h >> i : 1;
            gx_decode_texture(out, src, lw, lh, format, tlut, tf);
            src += gx_texture_bytes(lw, lh, format);
            out += (size_t)lw * lh * 4;
        }
        *e = (struct entry){ addr, w, h, format, levels, hash, rd_texture(w, h, levels, buf), frame };
        free(buf);
    }
    e->used = frame;
    return e->handle;
}

int gx_texture(int i, float size[2]) {
    uint32_t seen = memo[i].gen * 31 + tlut_gen;
    if (memo[i].seen != seen || memo[i].handle < 0) {
        int r = bp_tex(i);
        uint32_t mode0 = gx.bp[r], mode1 = gx.bp[r + 4], image0 = gx.bp[r + 8];
        uint32_t addr = (gx.bp[r + 0x14] & 0xFFFFFF) << 5;
        uint32_t w = (image0 & 0x3FF) + 1, h = (image0 >> 10 & 0x3FF) + 1, format = image0 >> 20 & 15;
        uint32_t levels = mode0 >> 5 & 3 ? ((mode1 >> 8 & 0xFF) + 15) / 16 + 1 : 1;
        struct copy *c = find_copy(addr);
        memo[i].handle = c && copy_alive(c) ? c->handle : lookup(addr, w, h, format, levels, gx.bp[r + 0x18]);
        memo[i].size[0] = (float)w;
        memo[i].size[1] = (float)h;
        memo[i].seen = seen;
    }
    size[0] = memo[i].size[0];
    size[1] = memo[i].size[1];
    return memo[i].handle;
}

void gx_tex_frame(void) {
    frame++;
    for (int i = 0; i < 8; i++) gx_tex_touch(i);
    if (frame % 64) return;
    for (int i = 0; i < SLOTS; i++)
        if (table[i].w && frame - table[i].used > 600) { rd_texture_free(table[i].handle); table[i].w = 0; }
}
