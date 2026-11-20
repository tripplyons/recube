/* AX, the audio program of Nintendo's SDK: its mailbox protocol and its mixer.
 *
 * The CPU sends the address of a command list for each 5 ms frame of 160 samples at
 * 32 kHz. The commands clear nine mix buffers, mix a linked list of voices into them,
 * exchange the auxiliary buffers with the CPU for effects, and write the stereo
 * output. A voice is a parameter block in main memory that reads PCM or ADPCM samples
 * from audio RAM.
 *
 * Games carry different builds of AX. They differ in the mixer control bits, the
 * commands, and the end of the parameter block. This file follows the build in dsp.c's
 * table. Not done: the initial time delay, and the polyphase resampler, which falls
 * back to linear interpolation. A switch to another DSP task is not supported. */
#include "host.h"

#include <string.h>

extern uint8_t *aram;                                    /* dsp.c: 16 MiB */

enum { FRAME = 160, MS = 32 };
enum { L, R, S, AL, AR, AS, BL, BR, BS, BUFS };
static int32_t mix[BUFS][FRAME];

/* The parameter block, as 16-bit words. */
enum { PB_NEXT = 0, PB_SRC_TYPE = 4, PB_MIX_CTRL = 6, PB_RUNNING = 7, PB_STREAM = 8, PB_MIX = 9,
       PB_UPDATES = 34, PB_UPDATE_DATA = 39, PB_DPOP = 41, PB_VOLUME = 50, PB_VOLUME_DELTA = 51,
       PB_LOOPING = 55, PB_FORMAT = 56, PB_LOOP_ADDR = 57, PB_END_ADDR = 59, PB_CUR_ADDR = 61,
       PB_COEFS = 63, PB_PRED_SCALE = 80, PB_YN1 = 81, PB_YN2 = 82, PB_RATIO = 83, PB_FRAC = 85,
       PB_LAST = 86, PB_LOOP_PRED_SCALE = 90, PB_LOOP_YN1 = 91, PB_LOOP_YN2 = 92, PB_WORDS = 96 };

/* The mix word and the last-sample (dpop) word of each buffer, and the control bit that
 * turns the buffer on: bit 0 the first effect, bit 1 the second, bit 2 surround. */
static const struct { uint8_t vol, dpop, need; } route[BUFS] = {
    [L] = { 0, 0, 0 },   [R] = { 2, 3, 0 },   [S] = { 14, 6, 4 },
    [AL] = { 4, 1, 1 },  [AR] = { 6, 4, 1 },  [AS] = { 16, 7, 5 },
    [BL] = { 8, 2, 2 },  [BR] = { 10, 5, 2 }, [BS] = { 12, 8, 6 },
};

static inline int32_t clamp16(int32_t v) { return v > 32767 ? 32767 : v < -32767 ? -32767 : v; }
static inline uint32_t pb32(const uint16_t *pb, int i) { return (uint32_t)pb[i] << 16 | pb[i + 1]; }
static inline uint8_t aram8(uint32_t a) { return aram[a & 0x00FFFFFFu]; }

/* ---------------------------------------------------------------- a voice */

struct voice { uint16_t *pb; uint32_t cur, end, loop; bool ended; };

/* The next sample from audio RAM. At the end address a looping voice goes back to the
 * loop address, and another voice stops. */
static int16_t next_sample(struct voice *v) {
    uint16_t *pb = v->pb;
    int32_t val = 0;
    if (v->ended) return 0;
    switch (pb[PB_FORMAT]) {
    case 0x00: {                                         /* ADPCM: addresses count nibbles */
        if ((v->cur & 15) == 0) { pb[PB_PRED_SCALE] = aram8(v->cur >> 1); v->cur += 2; }
        const uint16_t *c = pb + PB_COEFS + 2 * (pb[PB_PRED_SCALE] >> 4 & 7);
        int32_t n = v->cur & 1 ? aram8(v->cur >> 1) & 15 : aram8(v->cur >> 1) >> 4;
        if (n >= 8) n -= 16;
        val = (n << (pb[PB_PRED_SCALE] & 15)) + ((0x400 + (int16_t)c[0] * (int16_t)pb[PB_YN1] + (int16_t)c[1] * (int16_t)pb[PB_YN2]) >> 11);
        val = clamp16(val);
        break;
    }
    case 0x0A: val = (int16_t)(aram8(v->cur * 2) << 8 | aram8(v->cur * 2 + 1)); break;      /* 16 bit */
    case 0x19: val = (int16_t)(aram8(v->cur) << 8); break;                                  /* 8 bit */
    default: WARN_N(5, "AX voice with sample format %04x\n", pb[PB_FORMAT]); v->ended = true; pb[PB_RUNNING] = 0; return 0;
    }
    pb[PB_YN2] = pb[PB_YN1];
    pb[PB_YN1] = (uint16_t)val;
    v->cur++;
    if (v->cur == v->end + 1) {
        v->cur = v->loop;
        if (pb[PB_LOOPING] != 1) { pb[PB_RUNNING] = 0; v->ended = true; }
        else if (!pb[PB_STREAM]) {
            pb[PB_PRED_SCALE] = pb[PB_LOOP_PRED_SCALE];
            pb[PB_YN1] = pb[PB_LOOP_YN1];
            pb[PB_YN2] = pb[PB_LOOP_YN2];
        }
    }
    return (int16_t)val;
}

/* One millisecond of a voice: read and resample, apply the envelope, and add to the
 * buffers that the control word selects, from sample `at` on. */
static void voice_ms(struct voice *v, int at) {
    uint16_t *pb = v->pb;
    int16_t in[MS];
    if (pb[PB_RUNNING] != 1) return;
    if (pb[PB_SRC_TYPE] == 2) {
        for (int i = 0; i < MS; i++) in[i] = next_sample(v);
        for (int i = 0; i < 4; i++) pb[PB_LAST + i] = (uint16_t)in[MS - 4 + i];
    } else {
        uint32_t pos = pb[PB_FRAC], ratio = pb32(pb, PB_RATIO);
        for (int i = 0; i < MS; i++) {
            for (pos += ratio; pos >= 0x10000; pos -= 0x10000) {
                memmove(pb + PB_LAST, pb + PB_LAST + 1, 3 * sizeof *pb);
                pb[PB_LAST + 3] = (uint16_t)next_sample(v);
            }
            int32_t a = (int16_t)pb[PB_LAST + 2], b = (int16_t)pb[PB_LAST + 3];
            in[i] = (int16_t)(a + (((b - a) * (int32_t)pos) >> 16));
        }
        pb[PB_FRAC] = (uint16_t)pos;
    }
    for (int i = 0; i < MS; i++) {
        in[i] = (int16_t)clamp16((in[i] * (int32_t)pb[PB_VOLUME]) >> 15);
        pb[PB_VOLUME] += pb[PB_VOLUME_DELTA];
    }
    uint16_t ctrl = pb[PB_MIX_CTRL];
    for (int b = 0; b < BUFS; b++) {
        if ((ctrl & route[b].need) != route[b].need) continue;
        uint16_t *vol = pb + PB_MIX + route[b].vol, delta = ctrl & 8 ? vol[1] : 0;
        int32_t s = 0;
        for (int i = 0; i < MS; i++) {
            s = clamp16((int32_t)(((int64_t)in[i] * *vol) >> 15));
            mix[b][at + i] += s;
            *vol += delta;
        }
        pb[PB_DPOP + route[b].dpop] = (uint16_t)s;
    }
}

/* Mix the voices of a frame. A voice can carry updates: words that the DSP stores into
 * the block at the start of a given millisecond. */
static void voices(uint32_t addr) {
    for (int count = 0; addr && count < 512; count++) {
        uint8_t *mem = ram_at(addr, PB_WORDS * 2);
        if (!mem) { WARN_N(5, "AX voice outside memory at %08x\n", addr); return; }
        uint16_t pb[PB_WORDS];
        for (int i = 0; i < PB_WORDS; i++) pb[i] = rd16(mem + 2 * i);
        struct voice v = { pb, pb32(pb, PB_CUR_ADDR), pb32(pb, PB_END_ADDR), pb32(pb, PB_LOOP_ADDR), false };
        uint32_t update = pb32(pb, PB_UPDATE_DATA);
        for (int ms = 0; ms < 5; ms++) {
            for (unsigned n = pb[PB_UPDATES + ms]; n; n--, update += 4) {
                const uint8_t *u = ram_at(update, 4);
                if (!u || rd16(u) >= PB_WORDS) break;
                pb[rd16(u)] = rd16(u + 2);
                if (rd16(u) >= PB_LOOP_ADDR && rd16(u) <= PB_CUR_ADDR + 1) {
                    if (rd16(u) >= PB_CUR_ADDR) v.cur = pb32(pb, PB_CUR_ADDR);
                    v.end = pb32(pb, PB_END_ADDR); v.loop = pb32(pb, PB_LOOP_ADDR);
                }
            }
            voice_ms(&v, ms * MS);
        }
        pb[PB_CUR_ADDR] = (uint16_t)(v.cur >> 16); pb[PB_CUR_ADDR + 1] = (uint16_t)v.cur;
        for (int i = PB_NEXT + 4; i < PB_WORDS; i++) wr16(mem + 2 * i, pb[i]);
        addr = pb32(pb, PB_NEXT);
    }
}

/* ---------------------------------------------------------------- commands */

/* Each buffer starts a frame at a value that then changes by a step for each sample. */
static void setup(uint32_t addr) {
    const uint8_t *p = ram_at(addr, BUFS * 6);
    if (!p) { memset(mix, 0, sizeof mix); return; }
    for (int b = 0; b < BUFS; b++, p += 6) {
        int32_t v = (int32_t)rd32(p), step = (int16_t)rd16(p + 4);
        if (!v) step = 0;
        for (int i = 0; i < FRAME; i++, v += step) mix[b][i] = v;
    }
}

static void store(uint32_t addr, int first, int count) {
    uint8_t *p = ram_at(addr, (uint32_t)count * FRAME * 4);
    if (!p) { WARN_N(5, "AX buffer outside memory at %08x\n", addr); return; }
    for (int b = 0; b < count; b++) for (int i = 0; i < FRAME; i++, p += 4) wr32(p, (uint32_t)mix[first + b][i]);
}

static void add(uint32_t addr, int first, int count, uint16_t volume) {
    const uint8_t *p = ram_at(addr, (uint32_t)count * FRAME * 4);
    if (!p) { WARN_N(5, "AX buffer outside memory at %08x\n", addr); return; }
    for (int b = 0; b < count; b++)
        for (int i = 0; i < FRAME; i++, p += 4)
            mix[first + b][i] += (int32_t)(((int64_t)(int32_t)rd32(p) * volume) >> 15);
}

static void output(uint32_t surround, uint32_t lr) {
    uint8_t *p = ram_at(lr, FRAME * 4);
    store(surround, S, 1);
    if (!p) { WARN_N(5, "AX output outside memory at %08x\n", lr); return; }
    for (int i = 0; i < FRAME; i++, p += 4) { wr16(p, (uint32_t)clamp16(mix[R][i])); wr16(p + 2, (uint32_t)clamp16(mix[L][i])); }
}

static void run_list(uint32_t addr) {
    uint32_t pb = 0, a, b;
#define WORD() (addr += 2, ram_at(addr - 2, 2) ? rd16(ram_at(addr - 2, 2)) : 0x0F)
#define LONG() (a = WORD(), a << 16 | WORD())
    for (int n = 0; n < 4096; n++) {
        uint16_t cmd = (uint16_t)WORD();
        switch (cmd) {
        case 0x00: setup(LONG()); break;
        case 0x01: {                                     /* add a buffer set to all three sets */
            uint32_t src = LONG();
            for (int set = 0; set < 3; set++) add(src, 3 * set, 3, (uint16_t)WORD());
            break;
        }
        case 0x02: pb = LONG(); break;
        case 0x03: voices(pb); break;
        case 0x04: case 0x05:                            /* effect send and return */
            b = LONG(); store(b, cmd == 4 ? AL : BL, 3);
            b = LONG(); add(b, L, 3, 0x8000);
            break;
        case 0x06: store(LONG(), L, 3); break;
        case 0x07:                                       /* take both main channels from one buffer */
            b = LONG();
            memset(mix, 0, 3 * sizeof mix[0]);
            add(b, L, 1, 0x8000); add(b, R, 1, 0x8000);
            break;
        case 0x09: add(LONG(), L, 3, 0x8000); break;
        case 0x0A: addr += 4; break;                     /* compressor table: not used here */
        case 0x0B: case 0x0C: break;
        case 0x0D: b = LONG(); addr = b; break;         /* the list goes on elsewhere; a size follows the address */
        case 0x0E: b = LONG(); output(b, LONG()); break;
        case 0x0F: return;
        default: WARN_N(10, "AX command %04x is not supported: the rest of the frame is lost\n", cmd); return;
        }
    }
#undef WORD
#undef LONG
}

/* ---------------------------------------------------------------- mail */

static bool list_next;

static void start(void) { list_next = false; dsp_mail(0xDCD10000, true); }

static void mail(uint32_t m) {
    if (list_next) {
        list_next = false;
        run_list(m);
        dsp_mail(0xDCD10002, true);                      /* the frame is done: yield */
    } else if ((m & 0xFFFF0000u) == 0xBABE0000u) list_next = true;
    else if (m == 0xCDD10000) dsp_mail(0xDCD10001, true);                /* resume */
    else if (m == 0xCDD10002) dsp_rom();                                 /* quit */
    else if (m == 0xCDD10003) { }                                        /* go on: a list follows */
    else WARN_N(5, "AX mail %08x is not supported%s\n", m, m == 0xCDD10001 ? ": a switch to another DSP task" : "");
}

const struct dsp_program dsp_ax = { "AX", start, mail };
