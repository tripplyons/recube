/* The texture environment: up to 16 stages that combine texture samples, rasterized
 * colors and register colors, followed by the alpha test and fog. This file writes a
 * Metal fragment shader for each configuration in use. The shaders compute with
 * integers, as the hardware does. */
#include "render.h"

#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

/* Everything that the text of a shader depends on. */
struct key {
    uint32_t ntev, nind, alpha, fog, ztex, misc, iref, ind_scale[2], swap[8];
    struct { uint32_t color, alpha, order, ksel, ind; } stage[16];
};

static struct { struct key key; int handle; uint32_t maps; } *cache;
static int cache_n, cache_cap, last = -1;

static char *src;
static size_t src_len, src_cap;

static void emit(const char *fmt, ...) __attribute__((format(printf, 1, 2)));
static void emit(const char *fmt, ...) {
    va_list ap;
    if (src_cap - src_len < 1024) src = realloc(src, src_cap = src_cap * 2 + 4096);
    va_start(ap, fmt);
    src_len += (size_t)vsnprintf(src + src_len, src_cap - src_len, fmt, ap);
    va_end(ap);
}

static void make_key(struct key *k) {
    uint32_t gen = gx.bp[BP_GENMODE];
    memset(k, 0, sizeof *k);
    k->ntev = (gen >> 10 & 15) + 1;
    k->nind = gen >> 16 & 7;
    if (k->nind > 4) k->nind = 4;
    k->alpha = gx.bp[BP_ALPHA] >> 16 & 0xFF;
    k->fog = gx.bp[BP_FOG3] >> 20 & 15;
    k->ztex = gx.bp[BP_ZTEX] & 15;
    if (!(k->ztex >> 2)) k->ztex = 0;
    k->misc = (gx.bp[BP_CMODE1] >> 8 & 1) | (gx.bp[BP_ZCOMPARE] >> 6 & 1) << 1;
    for (int i = 0; i < 8; i++) k->swap[i] = gx.bp[BP_KSEL + i] & 15;
    if (k->nind) {
        k->iref = gx.bp[BP_IREF] & ((1u << (6 * k->nind)) - 1);
        k->ind_scale[0] = gx.bp[BP_RAS1_SS0] & 0xFFFF;
        k->ind_scale[1] = gx.bp[BP_RAS1_SS0 + 1] & 0xFFFF;
    }
    for (uint32_t n = 0; n < k->ntev; n++) {
        uint32_t order = gx.bp[BP_TREF + n / 2] >> (n & 1 ? 12 : 0) & 0x3FF;
        if (!(order & 0x40)) order &= ~7u;           /* no texture: the map does not matter */
        k->stage[n].color = gx.bp[BP_TEV_COLOR + 2 * n];
        k->stage[n].alpha = gx.bp[BP_TEV_COLOR + 2 * n + 1];
        k->stage[n].order = order;
        k->stage[n].ksel = gx.bp[BP_KSEL + n / 2] >> (n & 1 ? 14 : 4) & 0x3FF;
        uint32_t ind = gx.bp[BP_IND_CMD + n] & 0x1FFFFF;
        k->stage[n].ind = (ind & 3) < k->nind ? ind | 1u << 24 : 0;
    }
}

/* ---------------------------------------------------------------- shader text */

static const char *const color_in[16] = {
    "prev.rgb", "prev.aaa", "c0.rgb", "c0.aaa", "c1.rgb", "c1.aaa", "c2.rgb", "c2.aaa",
    "tex.rgb", "tex.aaa", "ras.rgb", "ras.aaa", "int3(255)", "int3(128)", "konst.rgb", "int3(0)" };
static const char *const alpha_in[8] = { "prev.a", "c0.a", "c1.a", "c2.a", "tex.a", "ras.a", "konst.a", "0" };
static const char *const dest[4] = { "prev", "c0", "c1", "c2" };
static const int konst_value[8] = { 255, 223, 191, 159, 128, 96, 64, 32 };

static void swizzle(char out[5], const struct key *k, uint32_t table) {
    out[0] = "rgba"[k->swap[2 * table] & 3]; out[1] = "rgba"[k->swap[2 * table] >> 2 & 3];
    out[2] = "rgba"[k->swap[2 * table + 1] & 3]; out[3] = "rgba"[k->swap[2 * table + 1] >> 2 & 3];
    out[4] = 0;
}

/* One combiner: d + ((1 - c) * a + c * b), with bias and scale, or a comparison. `m`
 * is the component mask, "rgb" or "a". */
static void combine(const char *to, const char *m, uint32_t reg) {
    uint32_t bias = reg >> 16 & 3, sub = reg >> 18 & 1, clamp = reg >> 19 & 1, scale = reg >> 20 & 3;
    bool alpha = m[0] == 'a';
    const char *zero = alpha ? "0" : "int3(0)";
    emit("    %s.%s = clamp(", to, m);
    if (bias != 3) {
        static const char *const bias_add[3] = { "", " + 128", " - 128" };
        static const char *const left[4] = { "", " << 1", " << 2", "" };
        const char *round = scale == 3 ? (sub ? " + 127" : " + 128") : "";
        emit("(((d.%s%s)%s) %s (((((a.%s << 8) + (b.%s - a.%s) * (c.%s + (c.%s >> 7)))%s)%s) >> 8))%s",
             m, bias_add[bias], left[scale], sub ? "-" : "+", m, m, m, m, m, left[scale], round, scale == 3 ? " >> 1" : "");
    } else {
        uint32_t mode = scale << 1 | sub;
        const char *cmp = mode & 1 ? "==" : ">";
        emit("d.%s + ", m);
        if (mode < 2) emit("((a.r %s b.r) ? c.%s : %s)", cmp, m, zero);
        else if (mode < 4) emit("(((a.g << 8 | a.r) %s (b.g << 8 | b.r)) ? c.%s : %s)", cmp, m, zero);
        else if (mode < 6) emit("(((a.b << 16 | a.g << 8 | a.r) %s (b.b << 16 | b.g << 8 | b.r)) ? c.%s : %s)", cmp, m, zero);
        else if (alpha) emit("((a.a %s b.a) ? c.a : 0)", cmp);
        else if (mode == 6) emit("select(int3(0), c.rgb, a.rgb > b.rgb)");
        else emit("select(int3(0), c.rgb, a.rgb == b.rgb)");
    }
    emit(", %s);\n", clamp ? "0, 255" : "-1024, 1023");
}

static void compare(const char *name, uint32_t func, int ref) {
    static const char *const op[8] = { 0, "<", "==", "<=", ">", "!=", ">=", 0 };
    if (func == 0) emit("    bool %s = false;\n", name);
    else if (func == 7) emit("    bool %s = true;\n", name);
    else emit("    bool %s = prev.a %s u.alpha_ref[%d];\n", name, op[func], ref);
}

static uint32_t generate(const struct key *k) {
    uint32_t maps = 0, coords = 0;
    src_len = 0;
    for (uint32_t n = 0; n < k->ntev; n++)
        if (k->stage[n].order & 0x40 || k->stage[n].ind) coords |= 1u << (k->stage[n].order >> 3 & 7);
    for (uint32_t i = 0; i < k->nind; i++) coords |= 1u << (k->iref >> (6 * i + 3) & 7);

    emit("    int4 prev = u.color[0], c0 = u.color[1], c1 = u.color[2], c2 = u.color[3];\n"
         "    int4 ras0 = int4(round(in.c0 * 255.0)), ras1 = int4(round(in.c1 * 255.0));\n"
         "    int4 ras, tex = int4(255), konst, a, b, c, d;\n"
         "    int2 tc = int2(0), wrapped, trans; int bump = 0; int3 crd;\n");
    for (int i = 0; i < 8; i++) {
        if (!(coords >> i & 1)) continue;
        emit("    float2 st%d = (in.t%d.z == 0.0 ? in.t%d.xy : in.t%d.xy / in.t%d.z) * u.su_scale[%d];\n", i, i, i, i, i, i);
        emit("    int2 fix%d = int2(floor(st%d * 128.0));\n", i, i);
    }
    for (uint32_t i = 0; i < k->nind; i++) {
        uint32_t map = k->iref >> (6 * i) & 7, coord = k->iref >> (6 * i + 3) & 7;
        uint32_t sc = k->ind_scale[i / 2] >> (8 * (i & 1));
        maps |= 1u << map;
        emit("    int3 ind%u = int3(round(x%u.sample(s%u, float2(fix%u >> int2(%u, %u)) / (128.0 * u.tex_size[%u])).abg * 255.0));\n",
             i, map, map, coord, sc & 15, sc >> 4 & 15, map);
    }

    for (uint32_t n = 0; n < k->ntev; n++) {
        uint32_t order = k->stage[n].order, cc = k->stage[n].color, ac = k->stage[n].alpha, ind = k->stage[n].ind;
        uint32_t map = order & 7, coord = order >> 3 & 7, chan = order >> 7 & 7;
        char sw[5];
        emit("    // stage %u\n", n);
        if (ind) {
            uint32_t bt = ind & 3, fmt = ind >> 2 & 3, bias = ind >> 4 & 7, bs = ind >> 7 & 3, mid = ind >> 9 & 15;
            uint32_t wrap[2] = { ind >> 13 & 7, ind >> 16 & 7 };
            static const int bump_mask[4] = { 248, 224, 240, 248 }, shift[4] = { 0, 3, 4, 5 };
            if (bs) emit("    bump = ind%u.%c & %d;\n", bt, "xxyz"[bs], bump_mask[fmt]);
            if (mid) {
                int add = fmt == 0 ? -128 : 1;
                emit("    crd = (ind%u >> %d) + int3(%d, %d, %d);\n", bt, shift[fmt],
                     bias & 1 ? add : 0, bias & 2 ? add : 0, bias & 4 ? add : 0);
                uint32_t m = (mid & 3) - 1, type = mid >> 2;
                if ((mid & 3) == 0 || type > 2) emit("    trans = int2(0);\n");
                else {
                    if (type == 0)
                        emit("    trans = int2(idot(u.ind_mtx[%u].xyz, crd), idot(u.ind_mtx[%u].xyz, crd)) >> 3;\n", 2 * m, 2 * m + 1);
                    else
                        emit("    trans = (fix%u * crd.%s) >> 8;\n", coord, type == 1 ? "xx" : "yy");
                    emit("    trans = u.ind_mtx[%u].w >= 0 ? trans >> u.ind_mtx[%u].w : trans << -u.ind_mtx[%u].w;\n",
                         2 * m + 1, 2 * m + 1, 2 * m + 1);
                }
            } else emit("    trans = int2(0);\n");
            for (int j = 0; j < 2; j++) {
                char xy = "xy"[j];
                if (wrap[j] == 0) emit("    wrapped.%c = fix%u.%c;\n", xy, coord, xy);
                else if (wrap[j] >= 6) emit("    wrapped.%c = 0;\n", xy);
                else emit("    wrapped.%c = fix%u.%c & %d;\n", xy, coord, xy, ((256 << 7) >> (wrap[j] - 1)) - 1);
            }
            emit("    tc = %swrapped + trans;\n    tc = (tc << 8) >> 8;\n", ind >> 20 & 1 ? "tc + " : "");
        }
        static const char *const ras_src[8] = { "ras0", "ras1", "int4(0)", "int4(0)", "int4(0)",
                                                "int4(bump)", "int4(bump | (bump >> 5))", "int4(0)" };
        swizzle(sw, k, ac & 3);
        emit("    ras = %s.%s;\n", ras_src[chan], sw);
        if (order & 0x40) {
            maps |= 1u << map;
            swizzle(sw, k, ac >> 2 & 3);
            if (ind) emit("    tex = int4(round(x%u.sample(s%u, float2(tc) / (128.0 * u.tex_size[%u])) * 255.0)).%s;\n", map, map, map, sw);
            else emit("    tex = int4(round(x%u.sample(s%u, st%u / u.tex_size[%u]) * 255.0)).%s;\n", map, map, coord, map, sw);
        } else emit("    tex = int4(255);\n");

        uint32_t kc = k->stage[n].ksel & 31, ka = k->stage[n].ksel >> 5 & 31;
        char kcs[32], kas[32];
        if (kc < 8) snprintf(kcs, sizeof kcs, "int3(%d)", konst_value[kc]);
        else if (kc < 12) snprintf(kcs, sizeof kcs, "int3(0)");
        else if (kc < 16) snprintf(kcs, sizeof kcs, "u.konst[%u].rgb", kc - 12);
        else snprintf(kcs, sizeof kcs, "u.konst[%u].%s", kc & 3, (const char *[]){ "rrr", "ggg", "bbb", "aaa" }[(kc - 16) >> 2]);
        if (ka < 8) snprintf(kas, sizeof kas, "%d", konst_value[ka]);
        else if (ka < 16) snprintf(kas, sizeof kas, "0");
        else snprintf(kas, sizeof kas, "u.konst[%u].%c", ka & 3, "rgba"[(ka - 16) >> 2]);
        emit("    konst = int4(%s, %s);\n", kcs, kas);

        emit("    a = int4(%s, %s) & 255;\n", color_in[cc >> 12 & 15], alpha_in[ac >> 13 & 7]);
        emit("    b = int4(%s, %s) & 255;\n", color_in[cc >> 8 & 15], alpha_in[ac >> 10 & 7]);
        emit("    c = int4(%s, %s) & 255;\n", color_in[cc >> 4 & 15], alpha_in[ac >> 7 & 7]);
        emit("    d = int4(%s, %s);\n", color_in[cc & 15], alpha_in[ac >> 4 & 7]);
        combine(dest[cc >> 22 & 3], "rgb", cc);
        combine(dest[ac >> 22 & 3], "a", ac);
    }
    uint32_t last_c = k->stage[k->ntev - 1].color >> 22 & 3, last_a = k->stage[k->ntev - 1].alpha >> 22 & 3;
    emit("    prev = int4(%s.rgb, %s.a) & 255;\n", dest[last_c], dest[last_a]);

    uint32_t f0 = k->alpha & 7, f1 = k->alpha >> 3 & 7, logic = k->alpha >> 6 & 3;
    if (!(f0 == 7 && f1 == 7)) {
        static const char *const lop[4] = { "&&", "||", "!=", "==" };
        compare("t0", f0, 0);
        compare("t1", f1, 1);
        emit("    if (!(t0 %s t1)) discard_fragment();\n", lop[logic]);
    }

    emit("    int z = clamp(int(in.pos.z * 16777216.0), 0, 0xFFFFFF);\n");
    if (k->ztex) {
        /* With the depth test before texturing, the texture's depth goes to the fog only. */
        emit("    z = (u.ztex_bias + idot(u.ztex_mul, tex)%s) & 0xFFFFFF;\n", (k->ztex >> 2) == 1 ? " + z" : "");
        if (!(k->misc & 2)) emit("    o.z = float(z) / 16777216.0;\n");
    }
    uint32_t fsel = k->fog >> 1 & 7;
    if (fsel) {
        if (k->fog & 1) emit("    float ze = u.fog_a * float(z) / 16777216.0;\n");
        else emit("    float ze = (u.fog_a * 16777216.0) / float(u.fog_b_mag - (z >> u.fog_b_shift));\n");
        emit("    float fog = clamp(ze - u.fog_c, 0.0, 1.0);\n");
        if (fsel == 4) emit("    fog = 1.0 - exp2(-8.0 * fog);\n");
        else if (fsel == 5) emit("    fog = 1.0 - exp2(-8.0 * fog * fog);\n");
        else if (fsel == 6) emit("    fog = exp2(-8.0 * (1.0 - fog));\n");
        else if (fsel == 7) emit("    fog = 1.0 - fog; fog = exp2(-8.0 * fog * fog);\n");
        emit("    int ifog = int(round(fog * 256.0));\n"
             "    prev.rgb = (prev.rgb * (256 - ifog) + u.fog_color.rgb * ifog) >> 8;\n");
    }
    emit("    o.a = float4(prev) / 255.0;\n");
    if (k->misc & 1) emit("    prev.a = u.dst_alpha;\n");
    emit("    o.c = float4(prev) / 255.0;\n");
    return maps;
}

int gx_tev_shader(uint32_t *maps) {
    struct key k;
    make_key(&k);
    if (last < 0 || memcmp(&cache[last].key, &k, sizeof k)) {
        int i = 0;
        while (i < cache_n && memcmp(&cache[i].key, &k, sizeof k)) i++;
        if (i == cache_n) {
            if (cache_n == cache_cap) cache = realloc(cache, (size_t)(cache_cap = cache_cap * 2 + 64) * sizeof *cache);
            cache[i].key = k;
            cache[i].maps = generate(&k);
            cache[i].handle = rd_shader(src, k.misc >> 1 & 1, k.ztex && !(k.misc & 2));
            cache_n++;
            LOG(LOG_GX, "shader %d:\n%s", cache[i].handle, src);
        }
        last = i;
    }
    *maps = cache[last].maps;
    return cache[last].handle;
}

/* ---------------------------------------------------------------- uniforms */

static int32_t s11(uint32_t v) { return (int32_t)(v << 21) >> 21; }

static float fog_float(uint32_t reg) {
    union word w = { (reg >> 19 & 1) << 31 | (reg >> 11 & 0xFF) << 23 | (reg & 0x7FF) << 12 };
    return w.f;
}

void gx_tev_uniforms(struct tev_uniforms *u) {
    memset(u, 0, sizeof *u);
    for (int i = 0; i < 4; i++) {
        uint32_t ra = gx.tev_color[2 * i], bg = gx.tev_color[2 * i + 1];
        u->color[i][0] = s11(ra); u->color[i][3] = s11(ra >> 12);
        u->color[i][2] = s11(bg); u->color[i][1] = s11(bg >> 12);
        ra = gx.tev_konst[2 * i]; bg = gx.tev_konst[2 * i + 1];
        u->konst[i][0] = ra & 0xFF; u->konst[i][3] = ra >> 12 & 0xFF;
        u->konst[i][2] = bg & 0xFF; u->konst[i][1] = bg >> 12 & 0xFF;
    }
    u->alpha_ref[0] = gx.bp[BP_ALPHA] & 0xFF;
    u->alpha_ref[1] = gx.bp[BP_ALPHA] >> 8 & 0xFF;
    u->dst_alpha = gx.bp[BP_CMODE1] & 0xFF;
    u->ztex_bias = gx.bp[BP_ZTEX_BIAS] & 0xFFFFFF;
    static const int32_t ztex_mul[3][4] = { { 0, 0, 0, 1 }, { 1, 0, 0, 256 }, { 65536, 256, 1, 0 } };
    uint32_t zt = gx.bp[BP_ZTEX] & 3;
    memcpy(u->ztex_mul, ztex_mul[zt > 2 ? 2 : zt], sizeof u->ztex_mul);
    for (int m = 0; m < 3; m++) {
        uint32_t r0 = gx.bp[BP_IND_MTX + 3 * m], r1 = gx.bp[BP_IND_MTX + 3 * m + 1], r2 = gx.bp[BP_IND_MTX + 3 * m + 2];
        int32_t shift = 17 - (int32_t)((r0 >> 22 & 3) | (r1 >> 22 & 3) << 2 | (r2 >> 22 & 3) << 4);
        u->ind_mtx[m][0] = s11(r0); u->ind_mtx[m][1] = s11(r1); u->ind_mtx[m][2] = s11(r2); u->ind_mtx[m][3] = shift;
        u->ind_mtx[m][4] = s11(r0 >> 11); u->ind_mtx[m][5] = s11(r1 >> 11); u->ind_mtx[m][6] = s11(r2 >> 11); u->ind_mtx[m][7] = shift;
    }
    uint32_t fc = gx.bp[BP_FOG_COLOR];
    u->fog_color[0] = fc >> 16 & 0xFF; u->fog_color[1] = fc >> 8 & 0xFF; u->fog_color[2] = fc & 0xFF;
    u->fog_a = fog_float(gx.bp[BP_FOG0]);
    u->fog_c = fog_float(gx.bp[BP_FOG3]);
    u->fog_b_mag = gx.bp[BP_FOG0 + 1] & 0xFFFFFF;
    u->fog_b_shift = gx.bp[BP_FOG0 + 2] & 31;
    for (int i = 0; i < 8; i++) {
        u->su_scale[i][0] = (float)((gx.bp[BP_SU_SSIZE + 2 * i] & 0xFFFF) + 1);
        u->su_scale[i][1] = (float)((gx.bp[BP_SU_SSIZE + 2 * i + 1] & 0xFFFF) + 1);
    }
}
