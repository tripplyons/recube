/* Audio output. The guest's sample DMA delivers blocks of 16-bit stereo samples at
 * 32 kHz or 48 kHz. A ring buffer carries them to the output unit of the system, which
 * runs at 48 kHz. The callback resamples, and it bends the rate by up to half a percent
 * to keep the ring half full: the guest clock and the output clock are not the same.
 *
 * With a path from --wav, the samples also go to a WAV file. */
#include "host.h"

#include <AudioToolbox/AudioToolbox.h>
#include <stdatomic.h>

#define RING 16384                       /* frames; a power of 2 */
#define OUT_RATE 48000.0

static int16_t ring[RING][2];
static _Atomic uint32_t ring_w, ring_r;  /* frame counts; the difference is the fill */
static _Atomic uint32_t src_rate = 32000;
static double frac;                      /* position between two frames, callback only */
static bool started, playing;
static float volume = 1.0f;
static _Atomic uint32_t underruns;       /* times the ring ran dry while playing */
static AudioUnit unit;

static FILE *wav;
static uint32_t wav_frames, wav_rate;

static OSStatus render(void *ref, AudioUnitRenderActionFlags *flags, const AudioTimeStamp *ts, UInt32 bus, UInt32 n, AudioBufferList *io) {
    (void)ref; (void)flags; (void)ts; (void)bus;
    float *out = io->mBuffers[0].mData;
    uint32_t r = atomic_load(&ring_r), w = atomic_load(&ring_w), rate = atomic_load(&src_rate);
    int32_t fill = (int32_t)(w - r), target = (int32_t)(rate / 12);       /* about 80 ms */
    /* Start to play when the ring holds the target, and stop when it runs dry. */
    if (!playing && fill >= target) playing = true;
    double error = (double)(fill - target) / target;
    double step = rate / OUT_RATE * (1.0 + 0.005 * (error > 1 ? 1 : error < -1 ? -1 : error));
    for (UInt32 i = 0; i < n; i++) {
        if (!playing || (int32_t)(w - r) < 2) {
            if (playing) atomic_fetch_add(&underruns, 1);
            playing = false;
            out[2 * i] = out[2 * i + 1] = 0;
            continue;
        }
        const int16_t *a = ring[r & (RING - 1)], *b = ring[(r + 1) & (RING - 1)];
        out[2 * i] = volume * (float)((a[0] + (b[0] - a[0]) * frac) / 32768.0);
        out[2 * i + 1] = volume * (float)((a[1] + (b[1] - a[1]) * frac) / 32768.0);
        frac += step;
        uint32_t whole = (uint32_t)frac;
        frac -= whole;
        r += whole;
        if ((int32_t)(w - r) < 0) r = w;
    }
    atomic_store(&ring_r, r);
    return noErr;
}

static void start(void) {
    started = true;
    AudioComponentDescription d = { .componentType = kAudioUnitType_Output, .componentSubType = kAudioUnitSubType_DefaultOutput,
                                    .componentManufacturer = kAudioUnitManufacturer_Apple };
    AudioComponent c = AudioComponentFindNext(0, &d);
    if (!c || AudioComponentInstanceNew(c, &unit)) { fprintf(stderr, "no audio output\n"); return; }
    AudioStreamBasicDescription f = { .mSampleRate = OUT_RATE, .mFormatID = kAudioFormatLinearPCM,
                                      .mFormatFlags = kAudioFormatFlagIsFloat | kAudioFormatFlagIsPacked,
                                      .mBytesPerPacket = 8, .mFramesPerPacket = 1, .mBytesPerFrame = 8,
                                      .mChannelsPerFrame = 2, .mBitsPerChannel = 32 };
    AURenderCallbackStruct cb = { render, 0 };
    if (AudioUnitSetProperty(unit, kAudioUnitProperty_StreamFormat, kAudioUnitScope_Input, 0, &f, sizeof f) ||
        AudioUnitSetProperty(unit, kAudioUnitProperty_SetRenderCallback, kAudioUnitScope_Input, 0, &cb, sizeof cb) ||
        AudioUnitInitialize(unit) || AudioOutputUnitStart(unit))
        fprintf(stderr, "audio output did not start\n");
}

static void wav_header(void) {
    uint8_t h[44] = "RIFF\0\0\0\0WAVEfmt \x10\0\0\0\x01\0\x02\0";
    uint32_t bytes = wav_frames * 4, v[] = { wav_rate, wav_rate * 4 };
    memcpy(h + 24, v, 8);
    h[32] = 4; h[34] = 16;
    memcpy(h + 36, "data", 4);
    memcpy(h + 40, &bytes, 4);
    bytes += 36;
    memcpy(h + 4, &bytes, 4);
    fseek(wav, 0, SEEK_SET);
    fwrite(h, 1, sizeof h, wav);
    fseek(wav, 0, SEEK_END);
}

void audio_finish(void) {
    if (wav) { wav_header(); fflush(wav); }
    if (started) fprintf(stderr, "sound output ran dry %u times\n", atomic_load(&underruns));
}

/* `device` is false for runs without sound output (no window, or not at real-time speed). */
static bool use_device;
void audio_init(bool device, double vol, const char *wav_path) {
    use_device = device;
    volume = (float)(vol < 0 ? 0 : vol > 1 ? 1 : vol);
    if (wav_path && !(wav = fopen(wav_path, "wb"))) perror(wav_path);
}

/* A block from the sample DMA: big-endian pairs, the right channel first. */
void audio_push(const uint8_t *samples, uint32_t frames, uint32_t rate) {
    if (wav) {
        if (!wav_rate) { wav_rate = rate; wav_header(); }
        for (uint32_t i = 0; i < frames; i++) {
            uint8_t le[4] = { samples[4 * i + 3], samples[4 * i + 2], samples[4 * i + 1], samples[4 * i] };
            fwrite(le, 1, 4, wav);
        }
        wav_frames += frames;
    }
    if (!use_device) return;
    if (!started) start();
    atomic_store(&src_rate, rate);
    uint32_t w = atomic_load(&ring_w);
    if (w - atomic_load(&ring_r) + frames > RING - 2) return;            /* the output is behind: drop the block */
    for (uint32_t i = 0; i < frames; i++, w++) {
        ring[w & (RING - 1)][0] = (int16_t)rd16(samples + 4 * i + 2);
        ring[w & (RING - 1)][1] = (int16_t)rd16(samples + 4 * i);
    }
    atomic_store(&ring_w, w);
}
