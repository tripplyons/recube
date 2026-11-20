/* Vertex decoding: the vertex descriptor and attribute tables say how each vertex of a
 * draw command is stored. */
#include "gx.h"

#include <stdlib.h>
#include <string.h>

/* How to read one attribute. */
struct attr {
    uint8_t mode;                 /* 0 absent, 1 in the command, 2 8-bit index, 3 16-bit index */
    uint8_t fmt, count, size;     /* size in bytes of the data in the command */
    float scale;
    const uint8_t *base;          /* indexed: the array */
    uint32_t stride;
};

struct loader {
    uint32_t size;
    bool pmtx, tmtx[8], nrm3;
    struct attr pos, nrm, col[2], tex[8];
};

static uint32_t comp_size(uint32_t fmt) { return fmt < 2 ? 1 : fmt < 4 ? 2 : 4; }

static void finish(struct attr *a, uint32_t direct, int array) {
    a->size = a->mode == 1 ? (uint8_t)direct : a->mode == 2 ? 1 : a->mode == 3 ? 2 : 0;
    if (a->mode >= 2) {
        a->base = guest_mem + RAM_BASE + (gx.array_base[array] & 0x03FFFFFFu);
        a->stride = gx.array_stride[array];
    }
}

static void build(struct loader *l, int vat) {
    static const uint8_t color_size[8] = { 2, 3, 4, 2, 3, 4, 4, 4 };
    uint32_t lo = gx.vcd_lo, hi = gx.vcd_hi, a = gx.vat[0][vat], b = gx.vat[1][vat], c = gx.vat[2][vat];
    memset(l, 0, sizeof *l);
    l->pmtx = lo & 1;
    for (int i = 0; i < 8; i++) l->tmtx[i] = lo >> (1 + i) & 1;

    l->pos.mode = lo >> 9 & 3;
    l->pos.count = a & 1 ? 3 : 2;
    l->pos.fmt = a >> 1 & 7;
    l->pos.scale = 1.0f / (float)(1u << (a >> 4 & 31));
    finish(&l->pos, l->pos.count * comp_size(l->pos.fmt), 0);

    l->nrm.mode = lo >> 11 & 3;
    l->nrm.count = a >> 9 & 1 ? 9 : 3;
    l->nrm.fmt = a >> 10 & 7;
    l->nrm.scale = l->nrm.fmt <= 1 ? 1.0f / 64 : 1.0f / 16384;
    l->nrm3 = (a >> 31) && l->nrm.count == 9 && l->nrm.mode >= 2;
    finish(&l->nrm, l->nrm.count * comp_size(l->nrm.fmt), 1);
    if (l->nrm3) l->nrm.size *= 3;

    for (int i = 0; i < 2; i++) {
        l->col[i].mode = lo >> (13 + 2 * i) & 3;
        l->col[i].fmt = a >> (14 + 4 * i) & 7;
        finish(&l->col[i], color_size[l->col[i].fmt], 2 + i);
    }

    /* Texture coordinate i: count, format and shift, spread over the three tables. */
    uint32_t tc[8] = {
        a >> 21, b, b >> 9, b >> 18, (b >> 27 & 0xF) | (c & 0x1F) << 4, c >> 5, c >> 14, c >> 23 };
    for (int i = 0; i < 8; i++) {
        l->tex[i].mode = hi >> (2 * i) & 3;
        l->tex[i].count = tc[i] & 1 ? 2 : 1;
        l->tex[i].fmt = tc[i] >> 1 & 7;
        l->tex[i].scale = 1.0f / (float)(1u << (tc[i] >> 4 & 31));
        finish(&l->tex[i], l->tex[i].count * comp_size(l->tex[i].fmt), 4 + i);
    }

    l->size = (uint32_t)l->pmtx + l->pos.size + l->nrm.size + l->col[0].size + l->col[1].size;
    for (int i = 0; i < 8; i++) l->size += (uint32_t)l->tmtx[i] + l->tex[i].size;
}

uint32_t gx_vertex_size(int vat) {
    struct loader l;
    build(&l, vat);
    return l.size;
}

/* The attribute's data: in the command at *p, or in its array. Advances *p. */
static inline const uint8_t *locate(const struct attr *a, const uint8_t **p) {
    const uint8_t *q = *p;
    *p += a->size;
    if (a->mode == 1) return q;
    return a->base + (a->mode == 2 ? q[0] : rd16(q)) * a->stride;
}

static inline void numbers(float *out, const uint8_t *q, uint32_t fmt, uint32_t n, float scale) {
    switch (fmt) {
    case 0: for (uint32_t i = 0; i < n; i++) out[i] = (float)q[i] * scale; break;
    case 1: for (uint32_t i = 0; i < n; i++) out[i] = (float)(int8_t)q[i] * scale; break;
    case 2: for (uint32_t i = 0; i < n; i++) out[i] = (float)rd16(q + 2 * i) * scale; break;
    case 3: for (uint32_t i = 0; i < n; i++) out[i] = (float)(int16_t)rd16(q + 2 * i) * scale; break;
    default:
        for (uint32_t i = 0; i < n; i++) { union word w = { rd32(q + 4 * i) }; out[i] = w.f; }
    }
}

static inline void color(uint8_t out[4], const uint8_t *q, uint32_t fmt) {
    uint32_t v;
    switch (fmt) {
    case 0:
        v = rd16(q);
        out[0] = (uint8_t)((v >> 11) * 255 / 31); out[1] = (uint8_t)((v >> 5 & 63) * 255 / 63);
        out[2] = (uint8_t)((v & 31) * 255 / 31); out[3] = 255;
        break;
    case 1: case 2: out[0] = q[0]; out[1] = q[1]; out[2] = q[2]; out[3] = 255; break;
    case 3:
        v = rd16(q);
        out[0] = (uint8_t)((v >> 12) * 17); out[1] = (uint8_t)((v >> 8 & 15) * 17);
        out[2] = (uint8_t)((v >> 4 & 15) * 17); out[3] = (uint8_t)((v & 15) * 17);
        break;
    case 4:
        v = (uint32_t)q[0] << 16 | q[1] << 8 | q[2];
        out[0] = (uint8_t)((v >> 18) * 255 / 63); out[1] = (uint8_t)((v >> 12 & 63) * 255 / 63);
        out[2] = (uint8_t)((v >> 6 & 63) * 255 / 63); out[3] = (uint8_t)((v & 63) * 255 / 63);
        break;
    default: memcpy(out, q, 4);
    }
}

static struct vtx *out_buf;

void gx_draw_command(int prim, int vat, uint32_t n, const uint8_t *p) {
    struct loader l;
    build(&l, vat);
    if (!n) return;
    if (!l.pos.mode) { WARN_N(5, "GX: draw command without positions\n"); return; }
    if (!out_buf) out_buf = malloc(65536 * sizeof *out_buf);
    gx_xf_begin();

    struct raw_vtx v;
    memset(&v, 0, sizeof v);
    v.has_col = (uint8_t)((l.col[0].mode != 0) | (l.col[1].mode != 0) << 1);
    uint32_t n_nrm = l.nrm.fmt == 4 ? 4 : comp_size(l.nrm.fmt);
    for (uint32_t k = 0; k < n; k++) {
        v.pmtx = l.pmtx ? *p++ & 63 : gx.mat_a & 63;
        for (int i = 0; i < 8; i++) {
            uint32_t def = i < 4 ? gx.mat_a >> (6 + 6 * i) : gx.mat_b >> (6 * (i - 4));
            v.tmtx[i] = l.tmtx[i] ? *p++ & 63 : def & 63;
        }
        const uint8_t *q = locate(&l.pos, &p);
        v.pos[2] = 0;
        numbers(v.pos, q, l.pos.fmt, l.pos.count, l.pos.scale);
        if (l.nrm.mode) {
            if (l.nrm3) {
                /* One index for each of the normal, the tangent and the binormal. */
                uint32_t isz = l.nrm.mode == 2 ? 1 : 2;
                for (uint32_t j = 0; j < 3; j++) {
                    uint32_t idx = isz == 1 ? p[j] : rd16(p + 2 * j);
                    numbers(v.nrm + 3 * j, l.nrm.base + idx * l.nrm.stride + 3 * j * n_nrm, l.nrm.fmt, 3, l.nrm.scale);
                }
                p += l.nrm.size;
            } else {
                q = locate(&l.nrm, &p);
                numbers(v.nrm, q, l.nrm.fmt, l.nrm.count, l.nrm.scale);
            }
        }
        for (int i = 0; i < 2; i++)
            if (l.col[i].mode) { q = locate(&l.col[i], &p); color(v.col[i], q, l.col[i].fmt); }
        for (int i = 0; i < 8; i++) {
            if (!l.tex[i].mode) continue;
            q = locate(&l.tex[i], &p);
            v.tex[i][1] = 0;
            numbers(v.tex[i], q, l.tex[i].fmt, l.tex[i].count, l.tex[i].scale);
        }
        gx_transform(&v, &out_buf[k]);
    }
    gx_draw_prims(prim, out_buf, n);
}
