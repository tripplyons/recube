/* The voice mixer of the "Zelda" DSP program (zelda.c has its mailbox protocol).
 *
 * The game keeps one parameter block of 0x180 bytes for each of 64 voices in main
 * memory. For each frame of 80 samples, the DSP reads the samples of each active voice
 * (from audio RAM, from main memory, or from an oscillator), resamples them to the
 * output rate, and adds them to mixing buffers with volume ramps. It writes the play
 * position back to the block: the game reads it to free finished voices and to refill
 * the buffers of streamed music.
 *
 * The filters of a voice (FIR and IIR) are not done. */
#include "host.h"

#include <string.h>

#define FRAME 0x50
#define ARAM_MASK 0x00FFFFFFu
#define MAX_RAW (FRAME * 16)             /* raw samples for one frame at the largest ratio */
extern uint8_t *aram;

/* Word offsets in a voice block. */
enum {
    V_ENABLED = 0x00, V_DONE = 0x01, V_RATIO = 0x02, V_RESET = 0x04, V_END_REACHED = 0x05, V_PAUSED = 0x06,
    V_CHANNELS = 0x08,                 /* 6 of { buffer ID, target volume, current volume, delays } */
    V_PAN = 0x28, V_PAN_REVERB = 0x29, V_PAN_VOLUME = 0x2A, V_PAN_TARGET = 0x2B, V_USE_PAN = 0x2C,
    V_FRACTION = 0x30, V_AFC_LEFT = 0x32, V_LAST_SAMPLE = 0x33, V_POSITION = 0x34, V_BEFORE_LOOP = 0x36,
    V_ARAM_ADDR = 0x38, V_REMAINING = 0x3A, V_HISTORY = 0x3C, V_AFC_SAMPLES = 0x58,
    V_SOURCE = 0x80, V_LOOPING = 0x81, V_LOOP_YN1 = 0x82, V_LOOP_YN2 = 0x83, V_END_REQUESTED = 0x85,
    V_LOOP_START = 0x88, V_LOOP_END = 0x8A, V_BASE = 0x8C,
};

/* Sample sources. For the audio RAM formats, the number is also the bytes for 16 samples. */
enum { SRC_SQUARE = 0, SRC_SAW = 1, SRC_SQUARE_25 = 3, SRC_PATTERN_1 = 4, SRC_AFC_LQ = 5, SRC_PATTERN_0 = 7, SRC_PCM8 = 8,
       SRC_AFC_HQ = 9, SRC_PATTERN_0_VAR = 10, SRC_PATTERN_2 = 11, SRC_PATTERN_3 = 12, SRC_PCM16 = 16, SRC_PCM16_RAM = 33 };

static uint32_t vpb_base, reverb_base;
static int16_t resample_coeffs[0x100], patterns[0x100], sine[0x80], afc_coeffs[0x20];

/* The mixing buffers. The game names a buffer by its address in the DSP's memory. */
enum { B_FL, B_FR, B_BL, B_BR, B_FL_REV, B_FR_REV, B_BL_REV, B_BR_REV, B_REV0, B_REV1, B_X0, B_X1, B_X2, B_COUNT };
static int32_t bufs[B_COUNT][FRAME];

static int32_t *buffer_for(uint16_t id) {
    switch (id) {
    case 0x0D00: return bufs[B_FL];
    case 0x0D60: return bufs[B_FR];
    case 0x0F40: return bufs[B_BL];
    case 0x0CA0: return bufs[B_BR];
    case 0x0E80: return bufs[B_FL_REV];
    case 0x0EE0: return bufs[B_FR_REV];
    case 0x0C00: return bufs[B_BL_REV];
    case 0x0C50: return bufs[B_BR_REV];
    case 0x0DC0: return bufs[B_REV0];
    case 0x0E20: return bufs[B_REV1];
    case 0x09A0: return bufs[B_X0];
    case 0x0FA0: return bufs[B_X1];
    case 0x0B00: return bufs[B_X2];
    }
    return 0;
}

static int16_t clamp16(int32_t v) { return (int16_t)(v < -0x8000 ? -0x8000 : v > 0x7FFF ? 0x7FFF : v); }

/* Command 1: the addresses of the voice blocks, of the tables, and of the reverb blocks. */
void zelda_setup(const uint32_t *args, unsigned n) {
    if (n < 5) return;
    vpb_base = args[1];
    reverb_base = args[4];
    const uint8_t *t = ram_at(args[2], 0x500), *a = ram_at(args[3], 0x40);
    if (t) {
        for (int i = 0; i < 0x100; i++) resample_coeffs[i] = (int16_t)rd16(t + 2 * i);
        for (int i = 0; i < 0x100; i++) patterns[i] = (int16_t)rd16(t + 0x200 + 2 * i);
        for (int i = 0; i < 0x80; i++) sine[i] = (int16_t)rd16(t + 0x400 + 2 * i);
    }
    if (a) for (int i = 0; i < 0x20; i++) afc_coeffs[i] = (int16_t)rd16(a + 2 * i);
}

/* ---------------------------------------------------------------- a voice block */

static uint8_t *vp;                                      /* the block of the current voice */
static uint16_t W(int i) { return rd16(vp + 2 * i); }
static int16_t S(int i) { return (int16_t)rd16(vp + 2 * i); }
static void SW(int i, uint32_t v) { wr16(vp + 2 * i, v); }
static uint32_t L(int i) { return rd32(vp + 2 * i); }
static void SL(int i, uint32_t v) { wr32(vp + 2 * i, v); }

/* Decode blocks of 16 samples. The last two samples of the block buffer are the history. */
static void decode_afc(int16_t *out, uint32_t blocks) {
    uint32_t addr = L(V_ARAM_ADDR), source = W(V_SOURCE);
    int32_t yn1 = S(V_AFC_SAMPLES + 15), yn2 = S(V_AFC_SAMPLES + 14);
    for (uint32_t b = 0; b < blocks; b++) {
        uint8_t head = aram[addr++ & ARAM_MASK];
        int32_t delta = 1 << (head >> 4), nibbles[16];
        const int16_t *c = afc_coeffs + 2 * (head & 15);
        if (source == SRC_AFC_HQ) {
            for (int i = 0; i < 16; i += 2) {
                uint8_t v = aram[addr++ & ARAM_MASK];
                nibbles[i] = v >> 4; nibbles[i + 1] = v & 15;
            }
            for (int i = 0; i < 16; i++) nibbles[i] = (nibbles[i] >= 8 ? nibbles[i] - 16 : nibbles[i]) * 2048;
        } else {
            for (int i = 0; i < 16; i += 4) {
                uint8_t v = aram[addr++ & ARAM_MASK];
                nibbles[i] = v >> 6; nibbles[i + 1] = v >> 4 & 3; nibbles[i + 2] = v >> 2 & 3; nibbles[i + 3] = v & 3;
            }
            for (int i = 0; i < 16; i++) nibbles[i] = (nibbles[i] >= 2 ? nibbles[i] - 4 : nibbles[i]) * 8192;
        }
        for (int i = 0; i < 16; i++) {
            int32_t s = clamp16((delta * nibbles[i] + yn1 * c[0] + yn2 * c[1]) >> 11);
            *out++ = (int16_t)s;
            yn2 = yn1; yn1 = s;
        }
    }
    SL(V_ARAM_ADDR, addr);
    SW(V_AFC_SAMPLES + 14, (uint16_t)yn2);
    SW(V_AFC_SAMPLES + 15, (uint16_t)yn1);
}

static void raw_afc(int16_t *dst, uint32_t want) {
    static int16_t tmp[MAX_RAW + 32];
    if (W(V_RESET)) {
        SW(V_AFC_SAMPLES + 14, 0); SW(V_AFC_SAMPLES + 15, 0);
        SW(V_AFC_LEFT, 0);
        SL(V_REMAINING, L(V_LOOP_END));
        SL(V_ARAM_ADDR, L(V_BASE));
    }
    if (W(V_DONE)) { memset(dst, 0, want * 2); return; }
    for (;;) {
        /* Samples that an earlier frame decoded and did not use. */
        uint32_t left = W(V_AFC_LEFT), n = left < want ? left : want, remaining = L(V_REMAINING);
        for (uint32_t i = 0; i < n; i++) *dst++ = S(V_AFC_SAMPLES + 16 - (int)left + (int)i);
        SW(V_AFC_LEFT, left - n);
        want -= n;
        if (!want) return;
        if (want <= remaining) {
            uint32_t blocks = (want + 15) >> 4, decoded = blocks << 4;
            if (decoded < remaining) { left = decoded - want; SL(V_REMAINING, remaining - decoded); }
            else { left = remaining - want; SL(V_REMAINING, 0); }
            decode_afc(tmp, blocks);
            memcpy(dst, tmp, want * 2);
            SW(V_AFC_LEFT, left);
            if (left) for (int i = 0; i < 16; i++) SW(V_AFC_SAMPLES + i, (uint16_t)tmp[decoded - 16 + (uint32_t)i]);
            return;
        }
        /* The request passes the end: finish the sound, or go to the loop point. */
        if (remaining) {
            decode_afc(tmp, (remaining + 15) >> 4);
            memcpy(dst, tmp, remaining * 2);
            dst += remaining; want -= remaining;
        }
        if (!W(V_LOOPING)) {
            SW(V_DONE, 1);
            memset(dst, 0, want * 2);
            return;
        }
        uint32_t start = L(V_LOOP_START);
        SL(V_ARAM_ADDR, L(V_BASE) + (start >> 4) * W(V_SOURCE));
        SW(V_AFC_SAMPLES + 14, W(V_LOOP_YN2)); SW(V_AFC_SAMPLES + 15, W(V_LOOP_YN1));
        decode_afc(tmp, 1);
        for (int i = 0; i < 16; i++) SW(V_AFC_SAMPLES + i, (uint16_t)tmp[i]);
        uint32_t length = L(V_LOOP_END) > start ? L(V_LOOP_END) - start : 0;
        if (!length) { SW(V_DONE, 1); memset(dst, 0, want * 2); return; }   /* a loop without samples */
        left = 16 - (start & 15);
        if (left > length) left = length;
        SW(V_AFC_LEFT, left);
        SL(V_REMAINING, length - left);
    }
}

static void raw_pcm(int16_t *dst, uint32_t want, uint32_t size) {
    if (W(V_DONE)) { memset(dst, 0, want * 2); return; }
    if (W(V_RESET)) {
        SL(V_REMAINING, L(V_LOOP_END) - L(V_POSITION));
        SL(V_ARAM_ADDR, L(V_BASE) + L(V_POSITION) * size);
    }
    bool end = false;
    while (want) {
        if (end) {
            end = false;
            if (!W(V_LOOPING) || L(V_LOOP_END) <= L(V_LOOP_START)) {
                memset(dst, 0, want * 2);
                SW(V_DONE, 1);
                break;
            }
            SL(V_POSITION, L(V_LOOP_START));
            SL(V_REMAINING, L(V_LOOP_END) - L(V_POSITION));
            SL(V_ARAM_ADDR, L(V_BASE) + L(V_POSITION) * size);
        }
        uint32_t addr = L(V_ARAM_ADDR), remaining = L(V_REMAINING), n = remaining < want ? remaining : want;
        for (uint32_t i = 0; i < n; i++, addr += size)
            *dst++ = size == 1 ? (int16_t)(aram[addr & ARAM_MASK] << 8)
                               : (int16_t)(aram[addr & ARAM_MASK] << 8 | aram[(addr + 1) & ARAM_MASK]);
        SL(V_REMAINING, remaining - n);
        SL(V_ARAM_ADDR, addr);
        want -= n;
        if (remaining == n) end = true;
    }
    SW(V_END_REACHED, end);
}

/* 16-bit samples in a ring buffer in main memory: streamed music that the CPU decodes.
 * The game reads the position and the distance to the wrap point to refill the buffer. */
static void raw_ram(int16_t *dst, uint32_t want) {
    if (W(V_RESET)) SW(V_POSITION, 0);
    uint32_t pos = W(V_POSITION), remaining = L(V_REMAINING), size = W(V_LOOP_END);
    if (want > remaining) {
        const uint8_t *src = ram_at(L(V_BASE) + pos * 2, remaining * 2);
        int16_t last = 0;
        for (uint32_t i = 0; i < want; i++) dst[i] = i < remaining && src ? (last = (int16_t)rd16(src + 2 * i)) : last;
        SW(V_POSITION, pos + remaining);
        SL(V_REMAINING, 0);
        SW(V_DONE, 1);
        return;
    }
    SL(V_REMAINING, remaining - want);
    uint32_t before = (size - pos) & 0xFFFF, n = want <= before ? want : before;
    SW(V_BEFORE_LOOP, before);
    const uint8_t *src = ram_at(L(V_BASE) + pos * 2, n * 2);
    for (uint32_t i = 0; i < n; i++) dst[i] = src ? (int16_t)rd16(src + 2 * i) : 0;
    if (want <= before) { SW(V_POSITION, pos + want); return; }
    SL(V_BASE, L(V_LOOP_START));
    src = ram_at(L(V_LOOP_START), (want - n) * 2);
    for (uint32_t i = n; i < want; i++) dst[i] = src ? (int16_t)rd16(src + 2 * (i - n)) : 0;
    SW(V_POSITION, want - n);
}

/* The 80 input samples of the current voice. */
static void load_input(int16_t *out) {
    uint32_t source = W(V_SOURCE), ratio = W(V_RATIO);
    switch (source) {
    case SRC_SQUARE: case SRC_SQUARE_25: {
        uint32_t pos = (uint32_t)W(V_FRACTION) << 1, mask = source == SRC_SQUARE ? 1 : 3;
        for (int i = 0; i < FRAME; i++) { out[i] = (pos >> 16) & mask ? -0x4000 : 0x4000; pos += ratio << 5; }
        SW(V_FRACTION, pos >> 1);
        return;
    }
    case SRC_SAW: {
        uint32_t pos = W(V_FRACTION);
        for (int i = 0; i < FRAME; i++) { out[i] = (int16_t)pos; pos += ratio >> 1; }
        SW(V_FRACTION, pos);
        return;
    }
    case SRC_PATTERN_0: case SRC_PATTERN_0_VAR: case SRC_PATTERN_1: case SRC_PATTERN_2: case SRC_PATTERN_3: {
        const int16_t *p = patterns + 0x40 * (source == SRC_PATTERN_1 ? 1 : source == SRC_PATTERN_2 ? 2 : source == SRC_PATTERN_3 ? 3 : 0);
        uint32_t pos = (uint32_t)W(V_FRACTION) << 6;
        for (int i = 0; i < FRAME; i++) { out[i] = p[pos >> 16 & 0x3F]; pos = (pos + (ratio << 5)) & 0x3FFFFF; }
        SW(V_FRACTION, pos >> 6);
        return;
    }
    case SRC_AFC_LQ: case SRC_AFC_HQ: case SRC_PCM8: case SRC_PCM16: case SRC_PCM16_RAM: break;
    default:
        WARN_N(5, "DSP voice with sample source %u\n", source);
        memset(out, 0, FRAME * 2);
        return;
    }

    /* A paused voice repeats its last sample. */
    if (W(V_PAUSED)) { for (int i = 0; i < FRAME; i++) out[i] = S(V_LAST_SAMPLE); return; }

    /* Read the raw samples that the frame covers, behind the last 4 of the frame before. */
    static int16_t raw[4 + MAX_RAW + 32];
    uint32_t pos = W(V_FRACTION), want = (pos + FRAME * ratio) >> 12;
    for (int i = 0; i < 4; i++) raw[i] = S(V_HISTORY + i);
    if (source == SRC_AFC_LQ || source == SRC_AFC_HQ) raw_afc(raw + 4, want);
    else if (source == SRC_PCM16_RAM) raw_ram(raw + 4, want);
    else raw_pcm(raw + 4, want, source == SRC_PCM8 ? 1 : 2);

    /* Resample with a 4-tap filter. Ratios of 4 and more take the nearest sample. */
    if (ratio >= 0x4000) {
        for (int i = 0; i < FRAME; i++) { pos += ratio; out[i] = raw[pos >> 12]; }
    } else {
        for (int i = 0; i < FRAME; i++) {
            const int16_t *c = resample_coeffs + ((pos & 0xFFF) >> 6) * 4, *in = raw + (pos >> 12);
            out[i] = clamp16((c[0] * in[0] + c[1] * in[1] + c[2] * in[2] + c[3] * in[3]) >> 15);
            pos += ratio;
        }
    }
    for (int i = 0; i < 4; i++) SW(V_HISTORY + i, (uint16_t)raw[(pos >> 12) + (uint32_t)i]);
    SW(V_LAST_SAMPLE, (uint16_t)out[FRAME - 1]);
    SW(V_FRACTION, pos & 0xFFF);
}

/* Add the input to a buffer with a volume that moves by `step` for each sample. Both
 * are 16.16 fixed point. Returns the volume at the end. */
static int32_t add_ramp(int32_t *dst, const int16_t *src, int32_t vol, int32_t step) {
    if (!vol && !step) return vol;
    for (int i = 0; i < FRAME; i++) { dst[i] += ((vol >> 16) * src[i]) >> 16; vol += step; }
    return vol;
}

static void add_voice(unsigned voice) {
    vp = ram_at(vpb_base + voice * 0x180, 0x180);
    if (!vp || !W(V_ENABLED) || W(V_DONE)) return;
    int16_t in[FRAME];
    load_input(in);

    if (W(V_USE_PAN)) {
        /* The game gives a position (left to right, front to back) and one volume. */
        if (W(V_END_REQUESTED)) {
            SW(V_PAN_TARGET, (uint16_t)(S(V_PAN_VOLUME) / 2));
            if (!S(V_PAN_TARGET)) SW(V_DONE, 1);
        }
        unsigned x = W(V_PAN) >> 8 & 0x7F, y = W(V_PAN) & 0x7F;
        int32_t right = sine[x], back = sine[y], left = sine[x ^ 0x7F], front = sine[y ^ 0x7F];
        int32_t quad[4] = { left * front >> 16, left * back >> 16, right * front >> 16, right * back >> 16 };
        int32_t cur = S(V_PAN_VOLUME), delta = S(V_PAN_TARGET) - cur, reverb = S(V_PAN_REVERB);
        static const int dry[4] = { B_FL, B_BL, B_FR, B_BR }, wet[4] = { B_FL_REV, B_BL_REV, B_FR_REV, B_BR_REV };
        for (int i = 0; i < 4; i++) {
            int32_t v = quad[i] * cur >> 16, d = quad[i] * delta >> 16;
            add_ramp(bufs[dry[i]], in, v * 65536, d * 65536 / FRAME);
            add_ramp(bufs[wet[i]], in, (v * reverb >> 16) * 65536, (d * reverb >> 16) * 65536 / FRAME);
        }
        SW(V_PAN_VOLUME, W(V_PAN_TARGET));
    } else {
        if (W(V_END_REQUESTED)) {
            bool silent = true;
            for (int i = 0; i < 6; i++) {
                int16_t half = (int16_t)(S(V_CHANNELS + 4 * i + 2) / 2);
                SW(V_CHANNELS + 4 * i + 1, (uint16_t)half);
                silent &= half == 0;
            }
            if (silent) SW(V_DONE, 1);
        }
        for (int i = 0; i < 6; i++) {
            int c = V_CHANNELS + 4 * i;
            int32_t *dst = buffer_for(W(c));
            if (!dst) continue;
            int32_t cur = S(c + 2), step = (int32_t)(int16_t)(S(c + 1) - cur) * 65536 / FRAME;
            SW(c + 2, (uint32_t)(add_ramp(dst, in, cur * 65536, step) >> 16));
        }
    }
    if (!W(V_PAUSED)) SW(V_RESET, 0);
}

/* ---------------------------------------------------------------- reverb */

/* Each of 4 reverb lines is a ring of frames in main memory: a delay. Before the voices
 * are mixed, the frame that leaves the delay goes through a filter and is added to two
 * buffers. After the voices, the line's own buffer enters the delay. */
static uint16_t reverb_frame[4];
static int16_t reverb_tail[4][8];

static void reverb(bool after) {
    static const int source[4] = { B_REV0, B_REV1, B_FL_REV, B_FR_REV };
    for (int r = 0; r < 4; r++) {
        const uint8_t *pb = reverb_base ? ram_at(reverb_base + (uint32_t)r * 0x20, 0x20) : 0;
        uint16_t frames = pb ? rd16(pb + 2) : 0;
        if (pb && rd16(pb) && frames) {
            if (reverb_frame[r] >= frames) reverb_frame[r] = 0;
            uint8_t *ring = ram_at(rd32(pb + 4) + reverb_frame[r] * FRAME * 2u, FRAME * 2);
            if (ring && !after) {
                int16_t line[FRAME + 8];
                memcpy(line, reverb_tail[r], sizeof reverb_tail[r]);
                for (int i = 0; i < FRAME; i++) line[i + 8] = (int16_t)rd16(ring + 2 * i);
                memcpy(reverb_tail[r], line + FRAME, sizeof reverb_tail[r]);
                for (int i = 0; i < FRAME; i++) {
                    int32_t s = 0;
                    for (int j = 0; j < 8; j++) s += line[i + j] * (int16_t)rd16(pb + 0x10 + 2 * j);
                    line[i] = clamp16(s >> 15);
                }
                for (int d = 0; d < 2; d++) {
                    int32_t *dst = buffer_for(rd16(pb + 8 + 4 * d)), vol = (int16_t)rd16(pb + 10 + 4 * d);
                    if (dst) for (int i = 0; i < FRAME; i++) dst[i] += line[i] * vol >> 15;
                }
            } else if (ring) {
                for (int i = 0; i < FRAME; i++) wr16(ring + 2 * i, (uint16_t)clamp16(bufs[source[r]][i]));
                reverb_frame[r] = (uint16_t)((reverb_frame[r] + 1) % frames);
            }
        }
        if (after) memset(bufs[source[r]], 0, sizeof bufs[0]);
    }
}

/* ---------------------------------------------------------------- a frame */

/* Mix one frame: 80 samples for each of the left and right buffers. A voice takes part
 * when its bit in `voice_flags` is set. `volume` is 4.12 fixed point. */
void zelda_frame(uint32_t lbuf, uint32_t rbuf, const uint16_t *voice_flags, unsigned voices, uint16_t volume) {
    memset(bufs[B_FL], 0, sizeof bufs[0]);
    memset(bufs[B_FR], 0, sizeof bufs[0]);
    memset(bufs[B_BL], 0, sizeof bufs[0]);
    memset(bufs[B_BR], 0, sizeof bufs[0]);
    memset(bufs[B_X0], 0, 3 * sizeof bufs[0]);
    reverb(false);
    /* The reverb of the rear channels goes to the lines of the front channels. */
    for (int i = 0; i < FRAME; i++) {
        bufs[B_FL_REV][i] += bufs[B_BL_REV][i];
        bufs[B_FR_REV][i] += bufs[B_BR_REV][i];
    }
    memset(bufs[B_BL_REV], 0, sizeof bufs[0]);
    memset(bufs[B_BR_REV], 0, sizeof bufs[0]);

    if (vpb_base)
        for (unsigned v = 0; v < voices; v++)
            if (voice_flags[v >> 4] & (0x8000 >> (v & 15))) add_voice(v);

    /* Stereo output: the rear channels go to the front. */
    uint8_t *l = ram_at(lbuf, FRAME * 2), *r = ram_at(rbuf, FRAME * 2);
    for (int i = 0; i < FRAME; i++) {
        int32_t fl = bufs[B_FL][i] + bufs[B_BL][i], fr = bufs[B_FR][i] + bufs[B_BR][i];
        if (l) wr16(l + 2 * i, (uint16_t)clamp16((int32_t)((int64_t)fl * volume >> 12)));
        if (r) wr16(r + 2 * i, (uint16_t)clamp16((int32_t)((int64_t)fr * volume >> 12)));
    }
    reverb(true);
}
