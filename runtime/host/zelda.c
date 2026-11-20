/* The mailbox protocol of the "Zelda" audio program, which Nintendo's JAudio library
 * uploads to the DSP. zelda_mix.c mixes the voices.
 *
 * Other games use other builds of this program, with differences in the protocol and in
 * the voice blocks. Only the build in dsp.c's table is known to match this code. */
#include "host.h"

#include <string.h>

void zelda_setup(const uint32_t *args, unsigned n);                        /* zelda_mix.c */
void zelda_frame(uint32_t lbuf, uint32_t rbuf, const uint16_t *voice_flags, unsigned voices, uint16_t volume);

/* The audio program. The CPU sends a word count and then that many words: one command.
 * A count of zero announces a sync word, which releases 16 voices for mixing. */
static struct {
    enum { Z_WAIT, Z_SYNC, Z_WORDS } state;
    uint32_t words[16], want, have;
    bool can_execute, pending;
    uint32_t frames, frame, voices, voice, max_voice, lbuf, rbuf;
    uint16_t flags[16], volume;
} z;

static void render(void) {
    while (z.frame < z.frames) {
        if (z.max_voice < z.voices) return;              /* wait for the voices of this frame */
        zelda_frame(z.lbuf, z.rbuf, z.flags, z.voices, z.volume);
        z.lbuf += 0xA0; z.rbuf += 0xA0;
        z.max_voice = 0;
        /* Ask for the next frame's voices. */
        dsp_mail(0xDCD10004, true);
        dsp_mail(0xF355FF00 | z.frame, false);
        z.frame++;
    }
    z.frames = 0;
    z.can_execute = false;                               /* until the CPU answers the frame end */
    dsp_mail(0xDCD10005, true);
}

static void command(void) {
    uint32_t cmd = z.words[0];
    z.pending = false;
    LOG(LOG_DSP, "command %08x (%u words)\n", cmd, z.have);
    switch (cmd >> 24 & 0x7F) {
    case 0x01: zelda_setup(z.words, z.have); break;
    case 0x02:
        z.frames = cmd >> 16 & 0xFF; z.frame = 0; z.voices = 64; z.max_voice = 0;
        z.lbuf = z.words[1]; z.rbuf = z.words[2]; z.volume = (uint16_t)cmd;
        render();
        return;                                          /* no acknowledgement */
    default: break;
    }
    dsp_mail(0xDCD10004, true);
    dsp_mail(0xF3550000 | cmd >> 16, false);
}

static void mail(uint32_t m) {
    switch (z.state) {
    case Z_WAIT:
        if (m & 0x80000000u) {
            if ((m & 0xFFFF) == 3) { z.can_execute = true; if (z.pending) command(); }
            else WARN_N(5, "DSP task control mail %08x\n", m);
        } else if (m == 0) z.state = Z_SYNC;
        else { z.want = m < 16 ? m : 16; z.have = 0; z.state = Z_WORDS; }
        break;
    case Z_SYNC: {
        unsigned group = m >> 16 & 0xF;
        z.flags[group] = (uint16_t)m;
        z.max_voice = (group + 1) << 4;
        z.state = Z_WAIT;
        if (z.frames) render();
        break;
    }
    case Z_WORDS:
        z.words[z.have++] = m;
        if (z.have == z.want) {
            z.state = Z_WAIT;
            z.pending = true;
            if (z.can_execute) command();
        }
        break;
    }
}

/* The program reports that it runs. */
static void start(void) {
    memset(&z, 0, sizeof z);
    z.can_execute = true;
    dsp_mail(0xDCD10000, true);
    dsp_mail(0xF3551111, false);
}

const struct dsp_program dsp_zelda = { "zelda", start, mail };
