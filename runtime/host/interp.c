/* A PowerPC (Gekko) interpreter: integer, branch, system and memory instructions.
 *
 * It follows Spec.Ppc where the model defines an instruction, and adds what the model
 * leaves to the environment: hardware addresses, the time base, exceptions, MSR[FP]. */
#include "interp.h"

#include <string.h>

static inline uint32_t rotl(uint32_t x, unsigned n) { n &= 31; return n ? x << n | x >> (32 - n) : x; }
static inline uint32_t mask(unsigned mb, unsigned me) {
    uint32_t m1 = 0xFFFFFFFFu >> mb, m2 = 0xFFFFFFFFu << (31 - me);
    return mb <= me ? m1 & m2 : m1 | m2;
}
static inline void cmp_s(unsigned f, int32_t a, int32_t b) { set_crf(f, (a < b ? 8u : a > b ? 4u : 2u) | R[XER] >> 31); }
static inline void cmp_u(unsigned f, uint32_t a, uint32_t b) { set_crf(f, (a < b ? 8u : a > b ? 4u : 2u) | R[XER] >> 31); }

/* a + b + c. Sets CA when `ca`, and OV and SO when `oe`. */
static inline uint32_t add3(uint32_t a, uint32_t b, uint32_t c, bool ca, bool oe) {
    uint64_t s = (uint64_t)a + b + c;
    uint32_t r = (uint32_t)s;
    if (ca) R[XER] = (R[XER] & ~XER_CA) | (s >> 32 ? XER_CA : 0);
    if (oe) {
        if ((~(a ^ b) & (a ^ r)) >> 31) R[XER] |= XER_OV | XER_SO;
        else R[XER] &= ~XER_OV;
    }
    return r;
}

static void set_ov(bool ov) { if (ov) R[XER] |= XER_OV | XER_SO; else R[XER] &= ~XER_OV; }

/* The locked cache DMA that a write to DMAL starts. */
static void lc_dma(void) {
    uint32_t u = R[SPR + SPR_DMAU], l = R[SPR + SPR_DMAL];
    if (!(l & 2)) return;
    uint32_t mem = u & ~31u, lc = l & ~31u, blocks = (u & 31) << 2 | (l >> 2 & 3);
    if (blocks == 0) blocks = 128;
    uint8_t *m = ram_at(mem, blocks * 32), *c = lc_at(lc, blocks * 32);
    if (m && c) { if (l & 0x10) memcpy(c, m, blocks * 32); else memcpy(m, c, blocks * 32); }
    else WARN_N(5, "locked cache DMA outside memory: %08x %08x x%u\n", mem, lc, blocks);
    R[SPR + SPR_DMAL] = l & ~3u;
}

static uint32_t mfspr(unsigned spr) {
    switch (spr) {
    case 1: return R[XER];
    case 8: return R[LR];
    case 9: return R[CTR];
    case SPR_DEC: return cpu_get_dec();
    case SPR_TBL: return (uint32_t)cpu_ticks();
    case SPR_TBU: return (uint32_t)(cpu_ticks() >> 32);
    default: return R[SPR + spr];
    }
}

static void mtspr(unsigned spr, uint32_t v) {
    switch (spr) {
    case 1: R[XER] = v; break;
    case 8: R[LR] = v; break;
    case 9: R[CTR] = v; break;
    case SPR_DEC: cpu_set_dec(v); break;
    case SPR_TBLW: case SPR_TBUW: break;      /* the host clock keeps running */
    case SPR_DMAL: R[SPR + spr] = v; lc_dma(); break;
    default: R[SPR + spr] = v; break;
    }
}

static void zero_line(uint32_t ea) {
    ea &= ~31u;
    uint8_t *p = ram_at(ea, 32);
    if (!p) p = lc_at(ea, 32);
    if (p) memset(p, 0, 32);
}

/* True when the instruction needs MSR[FP]. */
static inline bool is_fp(uint32_t w) {
    uint32_t op = w >> 26;
    if (op == 4 || op == 59 || op == 63 || (op >= 48 && op <= 57) || op == 60 || op == 61) return true;
    if (op == 31) {
        uint32_t xo = w >> 1 & 0x3FF;
        return xo == 535 || xo == 567 || xo == 599 || xo == 631 || xo == 663 || xo == 695 || xo == 727 || xo == 759 || xo == 983;
    }
    return false;
}

/* Opcode 31. Returns false for an unknown encoding. Sets *trap for a taken trap. */
static bool op31(uint32_t w, bool *trap) {
    unsigned d = w >> 21 & 31, a = w >> 16 & 31, b = w >> 11 & 31, xo = w >> 1 & 0x3FF;
    bool oe = w >> 10 & 1, rc = w & 1;
    uint32_t ra = R[a], rb = R[b], rs = R[d], ra0 = a ? ra : 0, ca = R[XER] >> 29 & 1, r, ea;
    bool arith = true, logic = true;
    switch (xo & 0x1FF) {
    case 8: r = add3(~ra, rb, 1, true, oe); break;
    case 10: r = add3(ra, rb, 0, true, oe); break;
    case 40: r = add3(~ra, rb, 1, false, oe); break;
    case 104: r = add3(~ra, 0, 1, false, oe); break;
    case 136: r = add3(~ra, rb, ca, true, oe); break;
    case 138: r = add3(ra, rb, ca, true, oe); break;
    case 200: r = add3(~ra, 0, ca, true, oe); break;
    case 202: r = add3(ra, 0, ca, true, oe); break;
    case 232: r = add3(~ra, 0xFFFFFFFFu, ca, true, oe); break;
    case 234: r = add3(ra, 0xFFFFFFFFu, ca, true, oe); break;
    case 266: r = add3(ra, rb, 0, false, oe); break;
    case 235: {
        int64_t p = (int64_t)(int32_t)ra * (int32_t)rb;
        r = (uint32_t)p;
        if (oe) set_ov(p != (int32_t)r);
        break;
    }
    case 459:
        r = rb ? ra / rb : 0;
        if (oe) set_ov(rb == 0);
        break;
    case 491: {
        bool bad = rb == 0 || (ra == 0x80000000u && rb == 0xFFFFFFFFu);
        r = bad ? ((int32_t)ra < 0 ? 0xFFFFFFFFu : 0) : (uint32_t)((int32_t)ra / (int32_t)rb);
        if (oe) set_ov(bad);
        break;
    }
    case 11: if (oe) { arith = false; break; } r = (uint32_t)((uint64_t)ra * rb >> 32); break;
    case 75: if (oe) { arith = false; break; } r = (uint32_t)((int64_t)(int32_t)ra * (int32_t)rb >> 32); break;
    default: arith = false; r = 0; break;
    }
    if (arith) {
        R[d] = r;
        if (rc) cmp_s(0, (int32_t)r, 0);
        return true;
    }
    switch (xo) {
    case 28: r = rs & rb; break;
    case 60: r = rs & ~rb; break;
    case 124: r = ~(rs | rb); break;
    case 284: r = ~(rs ^ rb); break;
    case 316: r = rs ^ rb; break;
    case 412: r = rs | ~rb; break;
    case 444: r = rs | rb; break;
    case 476: r = ~(rs & rb); break;
    case 26: r = rs ? (uint32_t)__builtin_clz(rs) : 32; break;
    case 922: r = (uint32_t)(int32_t)(int16_t)rs; break;
    case 954: r = (uint32_t)(int32_t)(int8_t)rs; break;
    case 24: r = rb & 0x20 ? 0 : rs << (rb & 31); break;
    case 536: r = rb & 0x20 ? 0 : rs >> (rb & 31); break;
    case 792: case 824: {
        unsigned n = xo == 824 ? b : rb & 63;
        bool neg = (int32_t)rs < 0, c;
        if (n > 31) { r = neg ? 0xFFFFFFFFu : 0; c = neg; }
        else { r = (uint32_t)((int32_t)rs >> n); c = neg && (rs & ((1u << n) - 1)) != 0; }
        R[XER] = (R[XER] & ~XER_CA) | (c ? XER_CA : 0);
        break;
    }
    default: logic = false; break;
    }
    if (logic) {
        R[a] = r;
        if (rc) cmp_s(0, (int32_t)r, 0);
        return true;
    }
    unsigned spr = (w >> 11 & 31) << 5 | (w >> 16 & 31);
    switch (xo) {
    case 0: cmp_s(d >> 2, (int32_t)ra, (int32_t)rb); break;
    case 32: cmp_u(d >> 2, ra, rb); break;
    case 4:
        *trap = ((d & 16) && (int32_t)ra < (int32_t)rb) || ((d & 8) && (int32_t)ra > (int32_t)rb) ||
                ((d & 4) && ra == rb) || ((d & 2) && ra < rb) || ((d & 1) && ra > rb);
        break;
    case 19: R[d] = R[CR]; break;
    case 83: R[d] = R[MSR]; break;
    case 144: {
        uint32_t m = 0;
        for (unsigned f = 0; f < 8; f++) if (w >> 12 & (0x80u >> f)) m |= 0xFu << (28 - 4 * f);
        R[CR] = (R[CR] & ~m) | (rs & m);
        break;
    }
    case 146: R[MSR] = rs; break;
    case 210: R[40 + (a & 15)] = rs; break;
    case 242: R[40 + (rb >> 28)] = rs; break;
    case 595: R[d] = R[40 + (a & 15)]; break;
    case 659: R[d] = R[40 + (rb >> 28)]; break;
    case 339: case 371: R[d] = mfspr(spr); break;
    case 467: mtspr(spr, rs); break;
    case 512: set_crf(d >> 2, R[XER] >> 28); R[XER] &= 0x0FFFFFFFu; break;            /* mcrxr */
    case 54: case 86: case 246: case 278: case 306: case 470: case 566: case 982: break; /* cache, TLB */
    case 598: case 854: break;                                                         /* sync, eieio */
    case 1014: zero_line(ra0 + rb); break;
    case 23: R[d] = ld32(ra0 + rb); break;
    case 55: ea = ra + rb; R[d] = ld32(ea); R[a] = ea; break;
    case 87: R[d] = ld8(ra0 + rb); break;
    case 119: ea = ra + rb; R[d] = ld8(ea); R[a] = ea; break;
    case 279: R[d] = ld16(ra0 + rb); break;
    case 311: ea = ra + rb; R[d] = ld16(ea); R[a] = ea; break;
    case 343: R[d] = (uint32_t)(int32_t)(int16_t)ld16(ra0 + rb); break;
    case 375: ea = ra + rb; R[d] = (uint32_t)(int32_t)(int16_t)ld16(ea); R[a] = ea; break;
    case 534: R[d] = __builtin_bswap32(ld32(ra0 + rb)); break;
    case 790: R[d] = __builtin_bswap16((uint16_t)ld16(ra0 + rb)); break;
    case 151: st32(ra0 + rb, rs); break;
    case 183: ea = ra + rb; st32(ea, rs); R[a] = ea; break;
    case 215: st8(ra0 + rb, rs); break;
    case 247: ea = ra + rb; st8(ea, rs); R[a] = ea; break;
    case 407: st16(ra0 + rb, rs); break;
    case 439: ea = ra + rb; st16(ea, rs); R[a] = ea; break;
    case 662: st32(ra0 + rb, __builtin_bswap32(rs)); break;
    case 918: st16(ra0 + rb, __builtin_bswap16((uint16_t)rs)); break;
    case 20: R[d] = ld32(ra0 + rb); break;                                             /* lwarx */
    case 150: st32(ra0 + rb, rs); set_crf(0, 2 | R[XER] >> 31); break;                 /* stwcx. */
    case 597: {                                                                        /* lswi */
        unsigned n = b ? b : 32, reg = d;
        ea = ra0;
        for (unsigned i = 0; i < n; i++) {
            if (i % 4 == 0) R[reg] = 0;
            R[reg] |= ld8(ea + i) << (24 - 8 * (i % 4));
            if (i % 4 == 3) reg = (reg + 1) & 31;
        }
        break;
    }
    case 725: {                                                                        /* stswi */
        unsigned n = b ? b : 32, reg = d;
        ea = ra0;
        for (unsigned i = 0; i < n; i++) {
            st8(ea + i, R[reg] >> (24 - 8 * (i % 4)));
            if (i % 4 == 3) reg = (reg + 1) & 31;
        }
        break;
    }
    case 535: fp_mem(0, d, ra0 + rb); break;
    case 567: ea = ra + rb; fp_mem(0, d, ea); R[a] = ea; break;
    case 599: fp_mem(1, d, ra0 + rb); break;
    case 631: ea = ra + rb; fp_mem(1, d, ea); R[a] = ea; break;
    case 663: fp_mem(2, d, ra0 + rb); break;
    case 695: ea = ra + rb; fp_mem(2, d, ea); R[a] = ea; break;
    case 727: fp_mem(3, d, ra0 + rb); break;
    case 759: ea = ra + rb; fp_mem(3, d, ea); R[a] = ea; break;
    case 983: fp_mem(4, d, ra0 + rb); break;
    default: return false;
    }
    return true;
}

/* Condition test of bc, bclr and bcctr. Decrements CTR when the form asks for it. */
static inline bool branch_taken(unsigned bo, unsigned bi) {
    bool ctr_ok = true, cond_ok = true;
    if (!(bo & 4)) { R[CTR]--; ctr_ok = (R[CTR] != 0) != ((bo & 2) != 0); }
    if (!(bo & 16)) cond_ok = (R[CR] >> (31 - bi) & 1) == (bo >> 3 & 1);
    return ctr_ok && cond_ok;
}

static bool op19(uint32_t w, uint32_t pc, uint32_t *npc) {
    unsigned bo = w >> 21 & 31, bi = w >> 16 & 31, bb = w >> 11 & 31, xo = w >> 1 & 0x3FF;
    uint32_t cr = R[CR], ca = cr >> (31 - bi) & 1, cb = cr >> (31 - bb) & 1, v;
    switch (xo) {
    case 0: set_crf(bo >> 2, cr >> (28 - 4 * (bi >> 2))); return true;                 /* mcrf */
    case 16: case 528: {
        uint32_t target = (xo == 16 ? R[LR] : R[CTR]) & ~3u;
        bool taken = branch_taken(bo, bi);
        if (w & 1) R[LR] = pc + 4;
        if (taken) *npc = target;
        return true;
    }
    case 50: {
        uint32_t m = 0x87C0FF73u;
        R[MSR] = ((R[MSR] & ~m) | (R[SPR + SPR_SRR1] & m)) & ~0x00040000u;
        *npc = R[SPR + SPR_SRR0] & ~3u;
        return true;
    }
    case 150: return true;                                                             /* isync */
    case 33: v = !(ca | cb); break;
    case 129: v = ca & !cb; break;
    case 193: v = ca ^ cb; break;
    case 225: v = !(ca & cb); break;
    case 257: v = ca & cb; break;
    case 289: v = !(ca ^ cb); break;
    case 417: v = ca | !cb; break;
    case 449: v = ca | cb; break;
    default: return false;
    }
    uint32_t m = 0x80000000u >> bo;
    R[CR] = v ? cr | m : cr & ~m;
    return true;
}

void interp_step(void) {
    uint32_t pc = R[PC];
    if (!is_ram(pc) || (pc & 3)) { host_stop("pc outside memory"); return; }
    interp_exec(rd32(guest_mem + pc));
}

void interp_exec(uint32_t w) {
    {
        uint32_t pc = R[PC], npc = pc + 4;
        unsigned op = w >> 26, d = w >> 21 & 31, a = w >> 16 & 31;
        uint32_t ra = R[a], ra0 = a ? ra : 0, rs = R[d], ea;
        uint32_t si = (uint32_t)(int32_t)(int16_t)w, ui = w & 0xFFFF;
        bool ok = true, trap = false, msr_changed = false;

        if (!(R[MSR] & MSR_FP) && is_fp(w)) { cpu_exception(0x800, pc, 0); return; }
        switch (op) {
        case 3: {
            int32_t x = (int32_t)ra, y = (int32_t)si;
            trap = ((d & 16) && x < y) || ((d & 8) && x > y) || ((d & 4) && x == y) ||
                   ((d & 2) && ra < si) || ((d & 1) && ra > si);
            break;
        }
        case 4: ok = fp_op4(w); break;
        case 7: R[d] = ra * si; break;
        case 8: R[d] = add3(~ra, si, 1, true, false); break;
        case 10: cmp_u(d >> 2, ra, ui); break;
        case 11: cmp_s(d >> 2, (int32_t)ra, (int32_t)si); break;
        case 12: R[d] = add3(ra, si, 0, true, false); break;
        case 13: R[d] = add3(ra, si, 0, true, false); cmp_s(0, (int32_t)R[d], 0); break;
        case 14: R[d] = ra0 + si; break;
        case 15: R[d] = ra0 + (si << 16); break;
        case 16: {
            bool taken = branch_taken(d, a);
            if (w & 1) R[LR] = pc + 4;
            if (taken) npc = (w & 2 ? 0 : pc) + (uint32_t)(int32_t)(int16_t)(w & 0xFFFC);
            break;
        }
        case 17: cpu_exception(0xC00, pc + 4, 0); return;
        case 18: {
            uint32_t li = (uint32_t)((int32_t)(w << 6) >> 6) & ~3u;
            if (w & 1) R[LR] = pc + 4;
            npc = (w & 2 ? 0 : pc) + li;
            break;
        }
        case 19:
            ok = op19(w, pc, &npc);
            msr_changed = (w >> 1 & 0x3FF) == 50;
            break;
        case 20: {
            uint32_t m = mask(w >> 6 & 31, w >> 1 & 31);
            R[a] = (rotl(rs, w >> 11 & 31) & m) | (ra & ~m);
            if (w & 1) cmp_s(0, (int32_t)R[a], 0);
            break;
        }
        case 21:
            R[a] = rotl(rs, w >> 11 & 31) & mask(w >> 6 & 31, w >> 1 & 31);
            if (w & 1) cmp_s(0, (int32_t)R[a], 0);
            break;
        case 23:
            R[a] = rotl(rs, R[w >> 11 & 31]) & mask(w >> 6 & 31, w >> 1 & 31);
            if (w & 1) cmp_s(0, (int32_t)R[a], 0);
            break;
        case 24: R[a] = rs | ui; break;
        case 25: R[a] = rs | ui << 16; break;
        case 26: R[a] = rs ^ ui; break;
        case 27: R[a] = rs ^ ui << 16; break;
        case 28: R[a] = rs & ui; cmp_s(0, (int32_t)R[a], 0); break;
        case 29: R[a] = rs & ui << 16; cmp_s(0, (int32_t)R[a], 0); break;
        case 31:
            ok = op31(w, &trap);
            msr_changed = (w >> 1 & 0x3FF) == 146;
            break;
        case 32: R[d] = ld32(ra0 + si); break;
        case 33: ea = ra + si; R[d] = ld32(ea); R[a] = ea; break;
        case 34: R[d] = ld8(ra0 + si); break;
        case 35: ea = ra + si; R[d] = ld8(ea); R[a] = ea; break;
        case 36: st32(ra0 + si, rs); break;
        case 37: ea = ra + si; st32(ea, rs); R[a] = ea; break;
        case 38: st8(ra0 + si, rs); break;
        case 39: ea = ra + si; st8(ea, rs); R[a] = ea; break;
        case 40: R[d] = ld16(ra0 + si); break;
        case 41: ea = ra + si; R[d] = ld16(ea); R[a] = ea; break;
        case 42: R[d] = (uint32_t)(int32_t)(int16_t)ld16(ra0 + si); break;
        case 43: ea = ra + si; R[d] = (uint32_t)(int32_t)(int16_t)ld16(ea); R[a] = ea; break;
        case 44: st16(ra0 + si, rs); break;
        case 45: ea = ra + si; st16(ea, rs); R[a] = ea; break;
        case 46: ea = ra0 + si; for (unsigned k = d; k < 32; k++, ea += 4) R[k] = ld32(ea); break;
        case 47: ea = ra0 + si; for (unsigned k = d; k < 32; k++, ea += 4) st32(ea, R[k]); break;
        case 48: fp_mem(0, d, ra0 + si); break;
        case 49: ea = ra + si; fp_mem(0, d, ea); R[a] = ea; break;
        case 50: fp_mem(1, d, ra0 + si); break;
        case 51: ea = ra + si; fp_mem(1, d, ea); R[a] = ea; break;
        case 52: fp_mem(2, d, ra0 + si); break;
        case 53: ea = ra + si; fp_mem(2, d, ea); R[a] = ea; break;
        case 54: fp_mem(3, d, ra0 + si); break;
        case 55: ea = ra + si; fp_mem(3, d, ea); R[a] = ea; break;
        case 56: case 57: case 60: case 61: {
            ea = (op & 1 ? ra : ra0) + (uint32_t)((int32_t)(w << 20) >> 20);
            if (op < 60) fp_psq_load(d, ea, w >> 15 & 1, w >> 12 & 7);
            else fp_psq_store(d, ea, w >> 15 & 1, w >> 12 & 7);
            if (op & 1) R[a] = ea;
            break;
        }
        case 59: ok = fp_op59(w); break;
        case 63: ok = fp_op63(w); break;
        default: ok = false; break;
        }
        if (!ok) {
            fprintf(stderr, "unknown instruction %08x at pc %08x\n", w, pc);
            host_stop("unknown instruction");
            return;
        }
        if (trap) { cpu_exception(0x700, pc, 0x00020000); return; }
        R[PC] = npc;
        (void)msr_changed;
    }
}
