/* The interpreter's floating-point half: opcodes 59 and 63, paired singles, and the
 * floating-point and quantized loads and stores.
 *
 * It computes what Spec.Fp and Spec.Ppc.Float define, with the host's IEEE operations:
 * round to nearest, single results rounded from the double result, and no FPSCR
 * status flags. */
#include "interp.h"

#include <math.h>
#include <string.h>

typedef uint64_t D;

static inline D *ps0(unsigned i) { return (D *)&R[FPR0 + 2 * i]; }
static inline D *ps1(unsigned i) { return (D *)&R[FPR1 + 2 * i]; }
static inline double f(D x) { double d; memcpy(&d, &x, 8); return d; }
static inline D b(double d) { D x; memcpy(&x, &d, 8); return x; }
static inline bool is_nan(D x) { return (x >> 52 & 0x7FF) == 0x7FF && (x & 0xFFFFFFFFFFFFFull); }

#define SIGN 0x8000000000000000ull
#define ONE 0x3FF0000000000000ull

/* Round to single precision, kept as a double. */
static inline D rs(D x) { return b((double)(float)f(x)); }
static inline D add(D x, D y) { return b(f(x) + f(y)); }
static inline D sub(D x, D y) { return b(f(x) - f(y)); }
static inline D mul(D x, D y) { return b(f(x) * f(y)); }
static inline D dvd(D x, D y) { return b(f(x) / f(y)); }
static inline D fmad(D x, D y, D z) { return b(fma(f(x), f(y), f(z))); }
static inline D neg_num(D x) { return is_nan(x) ? x : x ^ SIGN; }
static inline D sel(D a, D bb, D c) { return !is_nan(a) && f(a) >= 0.0 ? c : bb; }

/* Spec.Fp.loadS and storeS. */
static D load_s(uint32_t x) {
    if ((x >> 23 & 0xFF) == 0xFF && (x & 0x7FFFFF))
        return (D)(x >> 31) << 63 | 0x7FFull << 52 | (D)(x & 0x7FFFFF) << 29;
    float s; memcpy(&s, &x, 4);
    return b((double)s);
}
static uint32_t store_s(D x) {
    if ((x >> 52 & 0x7FF) > 896 || (x << 1) == 0) return (uint32_t)(x >> 62 << 30 | (x >> 29 & 0x3FFFFFFF));
    float s = (float)f(x);
    uint32_t r; memcpy(&r, &s, 4);
    return r;
}

static uint32_t fpcc(D x, D y) {
    if (is_nan(x) || is_nan(y)) return 1;
    double p = f(x), q = f(y);
    return p < q ? 8 : p > q ? 4 : 2;
}

/* Saturating conversions; NaN handling is the caller's. */
static int32_t sat(double d) {
    if (d >= 2147483648.0) return INT32_MAX;
    if (d <= -2147483648.0) return INT32_MIN;
    return (int32_t)d;
}
static D ctiw(D x, bool trunc) {
    uint32_t i = is_nan(x) ? 0x80000000u : (uint32_t)sat(trunc ? f(x) : nearbyint(f(x)));
    return (D)(i == 0 && (x & SIGN) ? 0xFFF80001u : 0xFFF80000u) << 32 | i;
}

static inline void set_both(unsigned d, D v0, D v1) { *ps0(d) = v0; *ps1(d) = v1; }
static inline void cr1(uint32_t w) { if (w & 1) set_crf(1, R[FPSCR] >> 28); }

void fp_mem(int kind, unsigned d, uint32_t ea) {
    switch (kind) {
    case 0: { D v = load_s(ld32(ea)); set_both(d, v, v); break; }
    case 1: *ps0(d) = ld64(ea); break;
    case 2: st32(ea, store_s(*ps0(d))); break;
    case 3: st64(ea, *ps0(d)); break;
    default: st32(ea, (uint32_t)*ps0(d)); break;
    }
}

bool fp_op59(uint32_t w) {
    unsigned d = w >> 21 & 31;
    D A = *ps0(w >> 16 & 31), B = *ps0(w >> 11 & 31), C = *ps0(w >> 6 & 31), r;
    switch (w >> 1 & 31) {
    case 18: r = rs(dvd(A, B)); break;
    case 20: r = rs(sub(A, B)); break;
    case 21: r = rs(add(A, B)); break;
    case 24: r = rs(dvd(ONE, B)); break;
    case 25: r = rs(mul(A, C)); break;
    case 28: r = rs(fmad(A, C, B ^ SIGN)); break;
    case 29: r = rs(fmad(A, C, B)); break;
    case 30: r = neg_num(rs(fmad(A, C, B ^ SIGN))); break;
    case 31: r = neg_num(rs(fmad(A, C, B))); break;
    default: return false;
    }
    set_both(d, r, r);
    cr1(w);
    return true;
}

bool fp_op63(uint32_t w) {
    unsigned d = w >> 21 & 31, xo = w >> 1 & 0x3FF;
    D A = *ps0(w >> 16 & 31), B = *ps0(w >> 11 & 31), C = *ps0(w >> 6 & 31), r;
    bool arith = true;
    switch (xo & 31) {
    case 18: r = dvd(A, B); break;
    case 20: r = sub(A, B); break;
    case 21: r = add(A, B); break;
    case 22: r = b(sqrt(f(B))); break;
    case 23: r = sel(A, B, C); break;
    case 25: r = mul(A, C); break;
    case 26: r = dvd(ONE, b(sqrt(f(B)))); break;
    case 28: r = fmad(A, C, B ^ SIGN); break;
    case 29: r = fmad(A, C, B); break;
    case 30: r = neg_num(fmad(A, C, B ^ SIGN)); break;
    case 31: r = neg_num(fmad(A, C, B)); break;
    default: arith = false; r = 0; break;
    }
    if (arith) { *ps0(d) = r; cr1(w); return true; }
    uint32_t m;
    switch (xo) {
    case 0: case 32: set_crf(d >> 2, fpcc(A, B)); return true;
    case 12: r = rs(B); set_both(d, r, r); break;
    case 14: *ps0(d) = ctiw(B, false); break;
    case 15: *ps0(d) = ctiw(B, true); break;
    case 40: *ps0(d) = B ^ SIGN; break;
    case 72: *ps0(d) = B; break;
    case 136: *ps0(d) = B | SIGN; break;
    case 264: *ps0(d) = B & ~SIGN; break;
    case 583: *ps0(d) = 0xFFF8000000000000ull | R[FPSCR]; break;
    case 711:
        m = 0;
        for (unsigned k = 0; k < 8; k++) if (w >> 17 & (0x80u >> k)) m |= 0xFu << (28 - 4 * k);
        R[FPSCR] = (R[FPSCR] & ~m) | ((uint32_t)B & m);
        break;
    case 134: {
        unsigned sh = 28 - 4 * (d >> 2);
        R[FPSCR] = (R[FPSCR] & ~(0xFu << sh)) | (w >> 12 & 0xF) << sh;
        break;
    }
    case 38: R[FPSCR] |= 0x80000000u >> d; break;
    case 70: R[FPSCR] &= ~(0x80000000u >> d); break;
    case 64: set_crf(d >> 2, R[FPSCR] >> (28 - 4 * (w >> 18 & 7))); return true;      /* mcrfs */
    default: return false;
    }
    cr1(w);
    return true;
}

/* ---------------------------------------------------------------- paired singles */

static inline int scale_of(uint32_t bits) { return bits < 32 ? (int)bits : (int)bits - 64; }

static D dequant(int32_t i, int scale) { return b((double)((float)i * ldexpf(1.0f, -scale))); }

static uint32_t quant(D x, int scale, int32_t lo, int32_t hi) {
    float s = (float)f(x) * ldexpf(1.0f, scale);
    int32_t i = s != s ? 0 : sat((double)s);
    return (uint32_t)(i < lo ? lo : i > hi ? hi : i);
}

static D q_load(unsigned ty, int sc, uint32_t ea) {
    switch (ty) {
    case 4: return dequant((int32_t)ld8(ea), sc);
    case 5: return dequant((int32_t)ld16(ea), sc);
    case 6: return dequant((int8_t)ld8(ea), sc);
    case 7: return dequant((int16_t)ld16(ea), sc);
    default: return load_s(ld32(ea));
    }
}

static void q_store(unsigned ty, int sc, uint32_t ea, D v) {
    switch (ty) {
    case 4: st8(ea, quant(v, sc, 0, 255)); break;
    case 5: st16(ea, quant(v, sc, 0, 65535)); break;
    case 6: st8(ea, quant(v, sc, -128, 127)); break;
    case 7: st16(ea, quant(v, sc, -32768, 32767)); break;
    default: st32(ea, store_s(v)); break;
    }
}

static inline unsigned q_size(unsigned ty) { return ty == 4 || ty == 6 ? 1 : ty == 5 || ty == 7 ? 2 : 4; }

void fp_psq_load(unsigned d, uint32_t ea, bool one, unsigned gqr) {
    uint32_t g = R[SPR + SPR_GQR0 + gqr];
    unsigned ty = g >> 16 & 7;
    int sc = scale_of(g >> 24 & 0x3F);
    D v0 = q_load(ty, sc, ea);
    set_both(d, v0, one ? ONE : q_load(ty, sc, ea + q_size(ty)));
}

void fp_psq_store(unsigned d, uint32_t ea, bool one, unsigned gqr) {
    uint32_t g = R[SPR + SPR_GQR0 + gqr];
    unsigned ty = g & 7;
    int sc = scale_of(g >> 8 & 0x3F);
    q_store(ty, sc, ea, *ps0(d));
    if (!one) q_store(ty, sc, ea + q_size(ty), *ps1(d));
}

bool fp_op4(uint32_t w) {
    unsigned d = w >> 21 & 31, a = w >> 16 & 31, bb = w >> 11 & 31, c = w >> 6 & 31;
    D A0 = *ps0(a), A1 = *ps1(a), B0 = *ps0(bb), B1 = *ps1(bb), C0 = *ps0(c), C1 = *ps1(c), r0, r1;
    bool five = true;
    switch (w >> 1 & 31) {
    case 10: r0 = rs(add(A0, B1)); r1 = rs(C1); break;
    case 11: r0 = rs(C0); r1 = rs(add(A0, B1)); break;
    case 12: r0 = rs(mul(A0, C0)); r1 = rs(mul(A1, C0)); break;
    case 13: r0 = rs(mul(A0, C1)); r1 = rs(mul(A1, C1)); break;
    case 14: r0 = rs(fmad(A0, C0, B0)); r1 = rs(fmad(A1, C0, B1)); break;
    case 15: r0 = rs(fmad(A0, C1, B0)); r1 = rs(fmad(A1, C1, B1)); break;
    case 18: r0 = rs(dvd(A0, B0)); r1 = rs(dvd(A1, B1)); break;
    case 20: r0 = rs(sub(A0, B0)); r1 = rs(sub(A1, B1)); break;
    case 21: r0 = rs(add(A0, B0)); r1 = rs(add(A1, B1)); break;
    case 23: r0 = sel(A0, B0, C0); r1 = sel(A1, B1, C1); break;
    case 24: r0 = rs(dvd(ONE, B0)); r1 = rs(dvd(ONE, B1)); break;
    case 25: r0 = rs(mul(A0, C0)); r1 = rs(mul(A1, C1)); break;
    case 26: r0 = rs(dvd(ONE, b(sqrt(f(B0))))); r1 = rs(dvd(ONE, b(sqrt(f(B1))))); break;
    case 28: r0 = rs(fmad(A0, C0, B0 ^ SIGN)); r1 = rs(fmad(A1, C1, B1 ^ SIGN)); break;
    case 29: r0 = rs(fmad(A0, C0, B0)); r1 = rs(fmad(A1, C1, B1)); break;
    case 30: r0 = neg_num(rs(fmad(A0, C0, B0 ^ SIGN))); r1 = neg_num(rs(fmad(A1, C1, B1 ^ SIGN))); break;
    case 31: r0 = neg_num(rs(fmad(A0, C0, B0))); r1 = neg_num(rs(fmad(A1, C1, B1))); break;
    default: five = false; r0 = r1 = 0; break;
    }
    if (!five) {
        five = true;
        switch (w >> 1 & 0x3FF) {
        case 0: case 32: set_crf(d >> 2, fpcc(A0, B0)); return true;
        case 64: case 96: set_crf(d >> 2, fpcc(A1, B1)); return true;
        case 40: r0 = B0 ^ SIGN; r1 = B1 ^ SIGN; break;
        case 72: r0 = B0; r1 = B1; break;
        case 136: r0 = B0 | SIGN; r1 = B1 | SIGN; break;
        case 264: r0 = B0 & ~SIGN; r1 = B1 & ~SIGN; break;
        case 528: r0 = A0; r1 = B0; break;
        case 560: r0 = A0; r1 = B1; break;
        case 592: r0 = A1; r1 = B0; break;
        case 624: r0 = A1; r1 = B1; break;
        case 1014: {                                                                   /* dcbz_l */
            uint32_t ea = ((a ? R[a] : 0) + R[bb]) & ~31u;
            uint8_t *p = lc_at(ea, 32);
            if (!p) p = ram_at(ea, 32);
            if (p) memset(p, 0, 32);
            return true;
        }
        default: five = false; break;
        }
    }
    if (five) { set_both(d, r0, r1); cr1(w); return true; }
    uint32_t ea = (a ? R[a] : 0) + R[bb];
    bool one = w >> 10 & 1;
    unsigned gqr = w >> 7 & 7;
    switch (w >> 1 & 0x3F) {
    case 6: fp_psq_load(d, ea, one, gqr); break;
    case 38: ea = R[a] + R[bb]; fp_psq_load(d, ea, one, gqr); R[a] = ea; break;
    case 7: fp_psq_store(d, ea, one, gqr); break;
    case 39: ea = R[a] + R[bb]; fp_psq_store(d, ea, one, gqr); R[a] = ea; break;
    default: return false;
    }
    return true;
}
