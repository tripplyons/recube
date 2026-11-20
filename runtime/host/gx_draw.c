/* Draw batches: triangles that share one render state. A batch ends when a register
 * that the render state depends on is about to change. This file also translates the
 * registers to the renderer's state, and performs the copies out of the frame buffer. */
#include "render.h"

#include <math.h>
#include <stdlib.h>
#include <string.h>

#define BATCH (3 * 65536)
static struct vtx *batch;
static uint32_t batch_n;
static bool batch_thin;                  /* lines and points: no culling */

void gx_draw_init(void) { batch = malloc(BATCH * sizeof *batch); }
void gx_state_changed(void) {}

static inline void tri(const struct vtx *a, const struct vtx *b, const struct vtx *c) {
    if (batch_n + 3 > BATCH) gx_draw_flush();
    batch[batch_n++] = *a; batch[batch_n++] = *b; batch[batch_n++] = *c;
}

/* A rectangle around the segment a-b (or the point a = b), `width` pixels thick. */
static void thick(const struct vtx *a, const struct vtx *b, float width) {
    float vw = 2 * fabsf(gx.xr[XR_VIEWPORT].f), vh = 2 * fabsf(gx.xr[XR_VIEWPORT + 1].f);
    if (a->pos[3] <= 0 || b->pos[3] <= 0 || vw <= 0 || vh <= 0) return;
    float dx = (b->pos[0] / b->pos[3] - a->pos[0] / a->pos[3]) * vw / 2;
    float dy = (b->pos[1] / b->pos[3] - a->pos[1] / a->pos[3]) * vh / 2;
    float len = sqrtf(dx * dx + dy * dy);
    if (len > 0) { dx /= len; dy /= len; } else { dx = 1; dy = 0; }
    float nx = -dy * width / vw, ny = dx * width / vh;       /* half the width, in clip units */
    float ex = a == b ? dx * width / vw : 0, ey = a == b ? dy * width / vh : 0;
    struct vtx q[4] = { *a, *a, *b, *b };
    q[0].pos[0] += (nx - ex) * a->pos[3]; q[0].pos[1] += (ny - ey) * a->pos[3];
    q[1].pos[0] -= (nx + ex) * a->pos[3]; q[1].pos[1] -= (ny + ey) * a->pos[3];
    q[2].pos[0] -= (nx - ex) * b->pos[3]; q[2].pos[1] -= (ny - ey) * b->pos[3];
    q[3].pos[0] += (nx + ex) * b->pos[3]; q[3].pos[1] += (ny + ey) * b->pos[3];
    tri(&q[0], &q[1], &q[2]);
    tri(&q[0], &q[2], &q[3]);
}

void gx_draw_prims(int prim, const struct vtx *v, uint32_t n) {
    bool thin = prim >= 5;
    if (batch_n && batch_thin != thin) gx_draw_flush();
    batch_thin = thin;
    if (!thin && (gx.bp[BP_GENMODE] >> 14 & 3) == 3) return;      /* cull everything */
    float line = (float)(gx.bp[BP_LPSIZE] & 0xFF) / 6.0f, point = (float)(gx.bp[BP_LPSIZE] >> 8 & 0xFF) / 6.0f;
    if (line < 1) line = 1;
    if (point < 1) point = 1;
    switch (prim) {
    case 0: case 1:
        for (uint32_t i = 0; i + 3 < n; i += 4) { tri(&v[i], &v[i + 1], &v[i + 2]); tri(&v[i], &v[i + 2], &v[i + 3]); }
        break;
    case 2: for (uint32_t i = 0; i + 2 < n; i += 3) tri(&v[i], &v[i + 1], &v[i + 2]); break;
    case 3:
        for (uint32_t i = 0; i + 2 < n; i++)
            if (i & 1) tri(&v[i + 1], &v[i], &v[i + 2]); else tri(&v[i], &v[i + 1], &v[i + 2]);
        break;
    case 4: for (uint32_t i = 1; i + 1 < n; i++) tri(&v[0], &v[i], &v[i + 1]); break;
    case 5: for (uint32_t i = 0; i + 1 < n; i += 2) thick(&v[i], &v[i + 1], line); break;
    case 6: for (uint32_t i = 0; i + 1 < n; i++) thick(&v[i], &v[i + 1], line); break;
    case 7: for (uint32_t i = 0; i < n; i++) thick(&v[i], &v[i], point); break;
    }
}

/* ---------------------------------------------------------------- render state */

static bool efb_has_alpha(void) { return (gx.bp[BP_ZCOMPARE] & 7) == 1; }

static void scissor_offset(int *x, int *y) {
    *x = (int)(gx.bp[BP_SCISSOR_OFF] & 0x3FF) * 2;
    *y = (int)(gx.bp[BP_SCISSOR_OFF] >> 10 & 0x3FF) * 2;
}

static void blend_state(struct rd_state *s) {
    static const uint8_t dst_factor[8] = { RD_ZERO, RD_ONE, RD_SRC_COLOR, RD_INV_SRC_COLOR,
                                           RD_SRC_ALPHA, RD_INV_SRC_ALPHA, RD_DST_ALPHA, RD_INV_DST_ALPHA };
    uint32_t cm = gx.bp[BP_CMODE0];
    s->write_color = cm >> 3 & 1;
    s->write_alpha = (cm >> 4 & 1) && efb_has_alpha();
    if (cm >> 11 & 1) { s->blend = 1; s->subtract = 1; s->src = RD_ONE; s->dst = RD_ONE; }
    else if (cm & 1) { s->blend = 1; s->src = (uint8_t)(cm >> 8 & 7); s->dst = dst_factor[cm >> 5 & 7]; }
    else if (cm >> 1 & 1) {
        /* Logic operations: the ones that are a blend. Others draw the source. */
        switch (cm >> 12 & 15) {
        case 0: s->blend = 1; s->src = RD_ZERO; s->dst = RD_ZERO; break;
        case 5: s->blend = 1; s->src = RD_ZERO; s->dst = RD_ONE; break;
        case 10: s->blend = 1; s->src = RD_INV_DST_COLOR; s->dst = RD_ZERO; break;
        case 15: s->blend = 1; s->src = RD_ONE; s->dst = RD_ONE; break;
        }
    }
    if (!efb_has_alpha()) {              /* a frame buffer without alpha reads as opaque */
        if (s->src == RD_DST_ALPHA) s->src = RD_ONE; else if (s->src == RD_INV_DST_ALPHA) s->src = RD_ZERO;
        if (s->dst == RD_DST_ALPHA) s->dst = RD_ONE; else if (s->dst == RD_INV_DST_ALPHA) s->dst = RD_ZERO;
    }
}

void gx_draw_flush(void) {
    if (!batch_n) return;
    uint32_t n = batch_n, maps;
    batch_n = 0;
    struct rd_state s;
    struct tev_uniforms u;
    memset(&s, 0, sizeof s);
    s.shader = gx_tev_shader(&maps);
    gx_tev_uniforms(&u);
    for (int i = 0; i < 8; i++) {
        s.tex[i] = -1;
        u.tex_size[i][0] = u.tex_size[i][1] = 1;
        if (!(maps >> i & 1)) continue;
        uint32_t mode0 = gx.bp[bp_tex(i)];
        s.tex[i] = gx_texture(i, u.tex_size[i]);
        if (s.tex[i] < 0) s.tex[i] = 0;              /* the renderer's white texture */
        s.sampler[i] = (uint16_t)((mode0 & 0xF) | (mode0 >> 4 & 1) << 4 | (mode0 >> 7 & 1) << 5 | (mode0 >> 5 & 3) << 6);
    }
    blend_state(&s);
    s.const_alpha = gx.bp[BP_CMODE1] >> 8 & 1;
    uint32_t zm = gx.bp[BP_ZMODE];
    s.depth_test = zm & 1;
    s.depth_func = zm >> 1 & 7;
    s.depth_write = (zm & 1) && (zm >> 4 & 1);
    s.cull = batch_thin ? 0 : gx.bp[BP_GENMODE] >> 14 & 3;

    int ox, oy;
    scissor_offset(&ox, &oy);
    uint32_t tl = gx.bp[BP_SCISSOR_TL], br = gx.bp[BP_SCISSOR_BR];
    s.scissor[0] = (int)(tl >> 12 & 0x7FF) - ox;
    s.scissor[1] = (int)(tl & 0x7FF) - oy;
    s.scissor[2] = (int)(br >> 12 & 0x7FF) - ox + 1 - s.scissor[0];
    s.scissor[3] = (int)(br & 0x7FF) - oy + 1 - s.scissor[1];

    const union word *vp = &gx.xr[XR_VIEWPORT];
    float wd = fabsf(vp[0].f), ht = fabsf(vp[1].f);
    s.viewport[0] = vp[3].f - wd - (float)ox;
    s.viewport[1] = vp[4].f - ht - (float)oy;
    s.viewport[2] = 2 * wd;
    s.viewport[3] = 2 * ht;
    s.viewport[4] = fminf(fmaxf((vp[5].f - vp[2].f) / 16777216.0f, 0), 1);
    s.viewport[5] = fminf(fmaxf(vp[5].f / 16777216.0f, 0), 1);
    rd_draw(&s, batch, n, &u);
}

/* ---------------------------------------------------------------- frame buffer copies */

/* The conversion from a frame buffer pixel to the texel that the game will read with
 * the texture format that matches the copy format. */
static void copy_conversion(struct rd_copy *c, uint32_t format, bool intensity) {
    /* For each output channel, the input channel (0-3), or 4 for the constant 1. */
    static const uint8_t color_src[16][4] = {
        { 0, 0, 0, 0 }, { 0, 0, 0, 0 }, { 0, 0, 0, 3 }, { 0, 0, 0, 3 }, { 0, 1, 2, 4 }, { 0, 1, 2, 3 },
        { 0, 1, 2, 3 }, { 3, 3, 3, 3 }, { 0, 0, 0, 0 }, { 1, 1, 1, 1 }, { 2, 2, 2, 2 }, { 0, 0, 0, 1 },
        { 1, 1, 1, 2 }, { 0, 1, 2, 3 }, { 0, 1, 2, 3 }, { 0, 1, 2, 3 } };
    static const uint8_t depth_src[16][4] = {
        { 0, 0, 0, 0 }, { 0, 0, 0, 0 }, { 0, 0, 0, 0 }, { 1, 1, 1, 0 }, { 0, 1, 2, 4 }, { 0, 1, 2, 4 },
        { 0, 1, 2, 4 }, { 0, 0, 0, 0 }, { 0, 0, 0, 0 }, { 1, 1, 1, 1 }, { 2, 2, 2, 2 }, { 0, 0, 0, 1 },
        { 2, 2, 2, 1 }, { 0, 1, 2, 4 }, { 0, 1, 2, 4 }, { 0, 1, 2, 4 } };
    memset(c->matrix, 0, sizeof c->matrix);
    memset(c->add, 0, sizeof c->add);
    const uint8_t *src = c->depth ? depth_src[format] : color_src[format];
    for (int i = 0; i < 4; i++) {
        if (intensity && !c->depth && format < 4 && (i < 3 || format < 2)) {
            c->matrix[4 * i] = 0.257f; c->matrix[4 * i + 1] = 0.504f; c->matrix[4 * i + 2] = 0.098f;
            c->add[i] = 16.0f / 255.0f;
        } else if (src[i] == 4 || (src[i] == 3 && !c->depth && !efb_has_alpha())) c->add[i] = 1.0f;
        else c->matrix[4 * i + src[i]] = 1.0f;
    }
}

void gx_bp_copy(void) {
    gx_draw_flush();
    uint32_t ctl = gx.bp[BP_COPY], tl = gx.bp[BP_EFB_TL], wh = gx.bp[BP_EFB_WH];
    int x = (int)(tl & 0x3FF), y = (int)(tl >> 10 & 0x3FF), w = (int)(wh & 0x3FF) + 1, h = (int)(wh >> 10 & 0x3FF) + 1;
    uint32_t addr = (gx.bp[BP_COPY_ADDR] & 0xFFFFFF) << 5;
    if (ctl >> 14 & 1) {
        LOG(LOG_GX, "copy to the display buffer %08x: %d,%d %dx%d\n", addr, x, y, w, h);
        rd_present(x, y, w, h);
        host_frames++;
        gx_tex_frame();
    } else {
        uint32_t format = (ctl >> 4 & 7) | (ctl >> 3 & 1) << 3;
        struct rd_copy c = { .x = x, .y = y, .w = w, .h = h, .half = ctl >> 9 & 1, .depth = (gx.bp[BP_ZCOMPARE] & 7) == 3 };
        copy_conversion(&c, format, ctl >> 15 & 1);
        LOG(LOG_GX, "copy to texture %08x: %d,%d %dx%d format %u%s\n", addr, x, y, w, h, format, c.half ? " half" : "");
        uint32_t tw = (uint32_t)(c.half ? (w + 1) / 2 : w), th = (uint32_t)(c.half ? (h + 1) / 2 : h);
        gx_tex_copy(addr, rd_copy(&c), tw, th, format);
    }
    if (ctl >> 11 & 1) {
        uint32_t ar = gx.bp[BP_CLEAR_AR], gb = gx.bp[BP_CLEAR_GB], cm = gx.bp[BP_CMODE0];
        float rgba[4] = { (float)(ar & 0xFF) / 255.0f, (float)(gb >> 8 & 0xFF) / 255.0f, (float)(gb & 0xFF) / 255.0f,
                          (float)(ar >> 8 & 0xFF) / 255.0f };
        rd_clear(x, y, w, h, cm >> 3 & 1, (cm >> 4 & 1) && efb_has_alpha(), gx.bp[BP_ZMODE] >> 4 & 1, rgba,
                 (float)(gx.bp[BP_CLEAR_Z] & 0xFFFFFF) / 16777216.0f);
    }
}

uint32_t gx_peek_z(uint32_t x, uint32_t y) { gx_draw_flush(); return rd_peek((int)x, (int)y, true); }
uint32_t gx_peek_color(uint32_t x, uint32_t y) { gx_draw_flush(); return rd_peek((int)x, (int)y, false); }
