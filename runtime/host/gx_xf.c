/* Transform and lighting on the CPU: position and normal matrices, projection, the two
 * color channels, and texture coordinate generation. */
#include "gx.h"

#include <math.h>
#include <string.h>

struct channel {
    bool lit, mat_vtx, amb_vtx;
    uint32_t mask, diffuse, attn;
};

/* The transform state of the current draw command. */
static struct {
    float proj[6];
    bool ortho, need_normal, dual;
    int nchan, ntex;
    struct channel chan[2][2];           /* [channel][0 color, 1 alpha] */
    struct { uint32_t type, src, emboss_src, emboss_light, post; bool stq, abc1, normalize; } tex[8];
} s;

static struct channel channel(uint32_t ctl) {
    struct channel c = { .lit = ctl >> 1 & 1, .mat_vtx = ctl & 1, .amb_vtx = ctl >> 6 & 1,
                         .mask = (ctl >> 2 & 0xF) | (ctl >> 11 & 0xF) << 4,
                         .diffuse = ctl >> 7 & 3, .attn = ctl >> 9 & 3 };
    return c;
}

void gx_xf_begin(void) {
    for (int i = 0; i < 6; i++) s.proj[i] = gx.xr[XR_PROJ + i].f;
    s.ortho = gx.xr[XR_PROJ + 6].u & 1;
    s.nchan = (int)(gx.xr[XR_NUMCHAN].u & 3);
    s.ntex = (int)(gx.xr[XR_NUMTEX].u & 15);
    if (s.ntex > 8) s.ntex = 8;
    s.dual = gx.xr[XR_DUALTEX].u & 1;
    s.need_normal = false;
    for (int i = 0; i < 2; i++) {
        s.chan[i][0] = channel(gx.xr[XR_COLOR_CTL + i].u);
        s.chan[i][1] = channel(gx.xr[XR_ALPHA_CTL + i].u);
        if (i < s.nchan && (s.chan[i][0].lit || s.chan[i][1].lit)) s.need_normal = true;
    }
    for (int i = 0; i < s.ntex; i++) {
        uint32_t t = gx.xr[XR_TEX + i].u, d = gx.xr[XR_DUAL + i].u;
        s.tex[i].stq = t >> 1 & 1;
        s.tex[i].abc1 = t >> 2 & 1;
        s.tex[i].type = t >> 4 & 7;
        s.tex[i].src = t >> 7 & 31;
        s.tex[i].emboss_src = t >> 12 & 7;
        s.tex[i].emboss_light = t >> 15 & 7;
        s.tex[i].post = d & 63;
        s.tex[i].normalize = d >> 8 & 1;
        if (s.tex[i].type == 1) s.need_normal = true;
    }
}

static inline float dot3(const float *a, const float *b) { return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]; }
static inline void normalize(float *v) {
    float d = dot3(v, v);
    if (d > 0) { d = 1.0f / sqrtf(d); v[0] *= d; v[1] *= d; v[2] *= d; }
}

/* The sum of the light contributions for one channel, in units of 0-255. `first` and
 * `count` select the components: 0, 3 for color and 3, 1 for alpha. */
static void light(const struct channel *c, const float pos[3], const float n[3], float acc[4], int first, int count) {
    for (int k = 0; k < 8; k++) {
        if (!(c->mask >> k & 1)) continue;
        const union word *l = &gx.xf[0x600 + 0x10 * k];
        float ldir[3] = { l[10].f - pos[0], l[11].f - pos[1], l[12].f - pos[2] }, attn = 1.0f;
        if (c->attn == 1) {                          /* specular */
            normalize(ldir);
            float d = dot3(n, ldir) >= 0 ? fmaxf(0, dot3(n, &l[13].f)) : 0;
            float k0 = l[7].f, k1 = l[8].f, k2 = l[9].f;
            if (c->diffuse != 0) {
                float len = sqrtf(k0 * k0 + k1 * k1 + k2 * k2);
                if (len > 0) { k0 /= len; k1 /= len; k2 /= len; }
            }
            float den = k0 + k1 * d + k2 * d * d;
            attn = den != 0 ? fmaxf(0, l[4].f + l[5].f * d + l[6].f * d * d) / den : 0;
        } else if (c->attn == 3) {                   /* spotlight */
            float dist2 = dot3(ldir, ldir), dist = sqrtf(dist2);
            if (dist > 0) { ldir[0] /= dist; ldir[1] /= dist; ldir[2] /= dist; }
            float d = fmaxf(0, dot3(ldir, &l[13].f));
            float den = l[7].f + l[8].f * dist + l[9].f * dist2;
            attn = den != 0 ? fmaxf(0, l[4].f + l[5].f * d + l[6].f * d * d) / den : 0;
        } else {
            normalize(ldir);
        }
        float diff = 1.0f;
        if (c->diffuse == 1) diff = dot3(ldir, n);
        else if (c->diffuse == 2) diff = fmaxf(0, dot3(ldir, n));
        uint32_t col = l[3].u;
        for (int j = first; j < first + count; j++)
            acc[j] += attn * diff * (float)(col >> (24 - 8 * j) & 0xFF);
    }
}

static void light_channel(int ch, const uint8_t vc[4], const float pos[3], const float n[3], uint8_t out[4]) {
    uint32_t mat = gx.xr[XR_MAT + ch].u, amb = gx.xr[XR_AMB + ch].u;
    for (int part = 0; part < 2; part++) {
        const struct channel *c = &s.chan[ch][part];
        int first = part ? 3 : 0, count = part ? 1 : 3;
        float acc[4];
        if (c->lit) {
            for (int j = first; j < first + count; j++)
                acc[j] = c->amb_vtx ? (float)vc[j] : (float)(amb >> (24 - 8 * j) & 0xFF);
            light(c, pos, n, acc, first, count);
        }
        for (int j = first; j < first + count; j++) {
            uint32_t m = c->mat_vtx ? vc[j] : mat >> (24 - 8 * j) & 0xFF;
            if (c->lit) {
                int a = (int)acc[j];
                a = a < 0 ? 0 : a > 255 ? 255 : a;
                m = m * (uint32_t)(a + (a >> 7)) >> 8;
            }
            out[j] = (uint8_t)m;
        }
    }
}

void gx_transform(const struct raw_vtx *in, struct vtx *out) {
    const float *m = &gx.xf[in->pmtx * 4].f;
    float pos[3] = { dot3(m, in->pos) + m[3], dot3(m + 4, in->pos) + m[7], dot3(m + 8, in->pos) + m[11] };
    const float *p = s.proj;
    if (s.ortho) {
        out->pos[0] = p[0] * pos[0] + p[1];
        out->pos[1] = p[2] * pos[1] + p[3];
        out->pos[3] = 1.0f;
        out->pos[2] = p[4] * pos[2] + p[5] + 1.0f;
    } else {
        out->pos[0] = p[0] * pos[0] + p[1] * pos[2];
        out->pos[1] = p[2] * pos[1] + p[3] * pos[2];
        out->pos[3] = -pos[2];
        out->pos[2] = p[4] * pos[2] + p[5] - pos[2];
    }

    float n[3] = { 0, 0, 1 }, tan[3] = { 0 }, bin[3] = { 0 };
    if (s.need_normal) {
        const float *nm = &gx.xf[0x400 + (in->pmtx & 31) * 3].f;
        n[0] = dot3(nm, in->nrm); n[1] = dot3(nm + 3, in->nrm); n[2] = dot3(nm + 6, in->nrm);
        normalize(n);
        tan[0] = dot3(nm, in->nrm + 3); tan[1] = dot3(nm + 3, in->nrm + 3); tan[2] = dot3(nm + 6, in->nrm + 3);
        bin[0] = dot3(nm, in->nrm + 6); bin[1] = dot3(nm + 3, in->nrm + 6); bin[2] = dot3(nm + 6, in->nrm + 6);
    }

    /* A channel without a vertex color reads the other color, or white. */
    static const uint8_t white[4] = { 255, 255, 255, 255 };
    const uint8_t *vc[2];
    vc[0] = in->has_col & 1 ? in->col[0] : white;
    vc[1] = in->has_col & 2 ? in->col[1] : vc[0];
    for (int ch = 0; ch < 2; ch++) {
        if (ch < s.nchan) light_channel(ch, vc[ch], pos, n, out->col[ch]);
        else memcpy(out->col[ch], ch == 1 && s.nchan == 1 && !(in->has_col & 2) ? out->col[0] : vc[ch], 4);
    }

    for (int i = 0; i < s.ntex; i++) {
        float *t = out->tex[i];
        float v[3];
        uint32_t src = s.tex[i].src;
        switch (s.tex[i].type) {
        case 0: {
            if (src == 0) memcpy(v, in->pos, sizeof v);
            else if (src == 1) memcpy(v, in->nrm, sizeof v);
            else if (src == 3) memcpy(v, in->nrm + 3, sizeof v);
            else if (src == 4) memcpy(v, in->nrm + 6, sizeof v);
            else if (src >= 5 && src < 13) { v[0] = in->tex[src - 5][0]; v[1] = in->tex[src - 5][1]; v[2] = 1.0f; }
            else { v[0] = v[1] = 0; v[2] = 1.0f; }
            if (!s.tex[i].abc1) v[2] = 1.0f;
            const float *tm = &gx.xf[in->tmtx[i] * 4].f;
            t[0] = dot3(tm, v) + tm[3];
            t[1] = dot3(tm + 4, v) + tm[7];
            t[2] = s.tex[i].stq ? dot3(tm + 8, v) + tm[11] : 1.0f;
            if (s.dual) {
                const float *p0 = &gx.xf[0x500 + s.tex[i].post * 4].f;
                const float *p1 = &gx.xf[0x500 + (s.tex[i].post + 1 & 63) * 4].f;
                const float *p2 = &gx.xf[0x500 + (s.tex[i].post + 2 & 63) * 4].f;
                float u[3] = { t[0], t[1], t[2] };
                if (s.tex[i].normalize) normalize(u);
                t[0] = dot3(p0, u) + p0[3]; t[1] = dot3(p1, u) + p1[3]; t[2] = dot3(p2, u) + p2[3];
            }
            break;
        }
        case 1: {                                    /* emboss map */
            const union word *l = &gx.xf[0x600 + 0x10 * s.tex[i].emboss_light];
            float ldir[3] = { l[10].f - pos[0], l[11].f - pos[1], l[12].f - pos[2] };
            normalize(ldir);
            const float *from = out->tex[s.tex[i].emboss_src];
            t[0] = from[0] + dot3(ldir, tan); t[1] = from[1] + dot3(ldir, bin); t[2] = from[2];
            break;
        }
        default: {                                   /* from a color channel */
            const uint8_t *c = out->col[s.tex[i].type == 3];
            t[0] = (float)c[0] / 255.0f; t[1] = (float)c[1] / 255.0f; t[2] = 1.0f;
        }
        }
    }
    for (int i = s.ntex; i < 8; i++) { out->tex[i][0] = out->tex[i][1] = 0; out->tex[i][2] = 1.0f; }
}
