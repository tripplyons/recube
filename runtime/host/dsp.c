/* The DSP interface: mailboxes, the control register, audio RAM, and the sample DMA
 * that feeds the audio output.
 *
 * The DSP itself is not emulated. The host answers the mailbox protocol of the boot
 * ROM, which loads a program, and of each program in the table below. A game with a
 * program that is not in the table gets no sound. */
#include "host.h"

#include <stdlib.h>
#include <string.h>

uint32_t ai_dma_rate(void);                              /* ai.c */

#define ARAM_SIZE 0x01000000u
uint8_t *aram;

static uint16_t csr = 0x0804;        /* halted, boot ROM mapped */
static uint16_t ar_size, ar_refresh;
static uint32_t ar_mmaddr, ar_araddr, ar_count;
static uint32_t dma_addr, dma_latched_addr;
static uint16_t dma_control, dma_latched_blocks;
static uint16_t to_dsp_hi;

/* ---------------------------------------------------------------- mail to the CPU */

static struct { uint32_t value; bool irq; } queue[64];
static unsigned q_head, q_count;

static void update_irq(void) {
    pi_irq(IRQ_DSP, (csr & 0x0008 && csr & 0x0010) || (csr & 0x0020 && csr & 0x0040) || (csr & 0x0080 && csr & 0x0100));
}

/* Queue a mail. With `irq`, the DSP interrupt is raised when the CPU can read it. */
void dsp_mail(uint32_t value, bool irq) {
    if (q_count == 64) { WARN_N(5, "DSP mail queue is full\n"); return; }
    queue[(q_head + q_count) & 63].value = value;
    queue[(q_head + q_count) & 63].irq = irq;
    if (q_count++ == 0 && irq) { csr |= 0x0080; update_irq(); }
    LOG(LOG_DSP, "mail to CPU %08x%s\n", value, irq ? " (interrupt)" : "");
}

static void mail_taken(void) {
    if (!q_count) return;
    q_head = (q_head + 1) & 63;
    if (--q_count && queue[q_head].irq) { csr |= 0x0080; update_irq(); }
}

/* ---------------------------------------------------------------- programs */

/* The boot ROM takes pairs of a tag and a value that describe the program to load, and
 * the last pair starts it. The host does not run the program. It finds the program's
 * hash in the table and answers the program's mailbox protocol itself. */
static const struct { uint32_t hash; const struct dsp_program *program; } programs[] = {
    { 0x86840740, &dsp_zelda },          /* JAudio: The Wind Waker */
    { 0x4E8A8B21, &dsp_ax },             /* AX: Super Smash Bros. Melee */
};

static void unknown_mail(uint32_t m) { (void)m; }
static const struct dsp_program unknown = { "unknown", 0, unknown_mail };

static const struct dsp_program *program;        /* 0 while the boot ROM runs */
static uint32_t rom_tag, rom_addr, rom_len;

static uint32_t program_hash(const uint8_t *p, uint32_t n) {
    uint32_t h = 0;
    for (uint32_t i = 0; i < n; i++) { h ^= p[i]; h = h << 3 | h >> 29; }
    return h;
}

static void rom_mail(uint32_t m) {
    if (!rom_tag) { rom_tag = m; return; }
    uint32_t tag = rom_tag;
    rom_tag = 0;
    if (tag == 0x80F3A001) rom_addr = m;                 /* the program in main memory */
    else if (tag == 0x80F3A002) rom_len = m;
    if (tag != 0x80F3D001) return;                       /* the entry point: start */
    const uint8_t *code = ram_at(rom_addr, rom_len);
    uint32_t hash = code ? program_hash(code, rom_len) : 0;
    program = &unknown;
    for (unsigned i = 0; i < sizeof programs / sizeof *programs; i++)
        if (programs[i].hash == hash) program = programs[i].program;
    if (program == &unknown)
        fprintf(stderr, "DSP program with hash %08x (%u bytes) is not supported: no sound, and the game can wait for it forever\n", hash, rom_len);
    LOG(LOG_DSP, "program %08x \"%s\" started at %04x\n", hash, program->name, m);
    if (program->start) program->start();
}

static void to_dsp(uint32_t m) {
    LOG(LOG_DSP, "mail to DSP %08x\n", m);
    if (program) program->mail(m); else rom_mail(m);
}

/* Run the boot ROM again. It reports that it waits for a program. */
void dsp_rom(void) {
    program = 0;
    rom_tag = 0;
    dsp_mail(0x8071FEED, false);
}

static void reset(void) {
    q_count = 0;
    dsp_rom();
}

/* ---------------------------------------------------------------- audio RAM */

static void aram_dma(void) {
    uint32_t len = ar_count & 0x7FFFFFFF;
    bool to_ram = ar_count >> 31;
    uint8_t *p = ram_at(ar_mmaddr, len);
    LOG(LOG_DSP, "ARAM %s ram %08x aram %08x len %x\n", to_ram ? "read to" : "write from", ar_mmaddr, ar_araddr, len);
    if (p) {
        for (uint32_t i = 0; i < len; i++) {
            uint32_t a = ar_araddr + i;
            if (to_ram) p[i] = a < ARAM_SIZE ? aram[a] : 0;
            else if (a < ARAM_SIZE) aram[a] = p[i];
        }
    }
    ar_mmaddr += len; ar_araddr += len; ar_count &= 0x80000000u;
    csr |= 0x0200;
    ev_after(EV_ARAM, 2000 + len / 4);
}

static void aram_event(void) { csr = (csr & ~0x0200) | 0x0020; update_irq(); }

/* ---------------------------------------------------------------- sample DMA */

/* One block of 16-bit stereo samples goes to the output. When it ends, the interrupt
 * asks for the next block. A block that follows another starts at the time the other
 * ended, not at the time the host noticed it: the stream keeps its rate. After a stall
 * of the host the blocks come faster until the stream has caught up, but a block lasts
 * a quarter of its length at least, so that the guest can prepare the next one. */
static uint64_t dma_end;

static void dma_start(bool follows) {
    dma_latched_addr = dma_addr;
    dma_latched_blocks = dma_control & 0x7FFF;
    uint32_t bytes = (uint32_t)dma_latched_blocks * 32, rate = ai_dma_rate();
    const uint8_t *p = ram_at(dma_latched_addr, bytes);
    if (p) audio_push(p, bytes / 4, rate);
    uint64_t now = cpu_ticks(), length = (uint64_t)(bytes / 4) * TICKS_PER_SEC / rate;
    /* After a long stall of the host, give up the old schedule. */
    dma_end = (follows && now - dma_end < TICKS_PER_SEC / 10 ? dma_end : now) + length;
    ev_at(EV_DSP, dma_end > now + length / 4 ? dma_end : now + length / 4);
}

static void dma_event(void) {
    csr |= 0x0008;
    update_irq();
    if (dma_control & 0x8000) dma_start(true);
}

/* ---------------------------------------------------------------- registers */

uint32_t dsp_read(uint32_t off) {
    switch (off) {
    case 0x00: return 0;                                 /* mail to the DSP: always taken */
    case 0x02: return 0;
    case 0x04: return q_count ? (queue[q_head].value >> 16) | 0x8000 : 0;
    case 0x06: { uint32_t v = q_count ? queue[q_head].value & 0xFFFF : 0; mail_taken(); return v; }
    case 0x0A: return csr;
    case 0x12: return ar_size;
    case 0x16: return 1;                                 /* audio RAM is ready */
    case 0x1A: return ar_refresh;
    case 0x20: return ar_mmaddr >> 16;
    case 0x22: return ar_mmaddr & 0xFFFF;
    case 0x24: return ar_araddr >> 16;
    case 0x26: return ar_araddr & 0xFFFF;
    case 0x28: return ar_count >> 16;
    case 0x2A: return ar_count & 0xFFFF;
    case 0x30: return dma_addr >> 16;
    case 0x32: return dma_addr & 0xFFFF;
    case 0x36: return dma_control;
    case 0x3A: return 0;                                 /* blocks left */
    }
    WARN_N(10, "DSP read of register %02x\n", off);
    return 0;
}

void dsp_write(uint32_t off, uint32_t v) {
    switch (off) {
    case 0x00: to_dsp_hi = (uint16_t)v; break;
    case 0x02: to_dsp((uint32_t)to_dsp_hi << 16 | v); break;
    case 0x0A: {
        uint16_t flags = csr & 0x00A8 & ~v;              /* interrupt flags clear when written as 1 */
        bool rom_unmapped = (csr & 0x0800) && !(v & 0x0800);
        csr = (uint16_t)((csr & 0x0200) | (v & 0x0956) | flags);
        if (v & 1) reset();
        /* With the boot ROM unmapped, the DSP runs the stub that the OS wrote to audio
         * RAM. The stub reports that it runs. */
        else if (rom_unmapped) { q_count = 0; dsp_mail(0x80544348, false); }
        update_irq();
        break;
    }
    case 0x12: ar_size = (uint16_t)v; break;
    case 0x16: break;
    case 0x1A: ar_refresh = (uint16_t)v; break;
    case 0x20: ar_mmaddr = (ar_mmaddr & 0xFFFF) | (v & 0x03FF) << 16; break;
    case 0x22: ar_mmaddr = (ar_mmaddr & 0xFFFF0000u) | (v & 0xFFE0); break;
    case 0x24: ar_araddr = (ar_araddr & 0xFFFF) | (v & 0x03FF) << 16; break;
    case 0x26: ar_araddr = (ar_araddr & 0xFFFF0000u) | (v & 0xFFE0); break;
    case 0x28: ar_count = (ar_count & 0xFFFF) | (v & 0x83FF) << 16; break;
    case 0x2A: ar_count = (ar_count & 0xFFFF0000u) | (v & 0xFFE0); aram_dma(); break;
    case 0x30: dma_addr = (dma_addr & 0xFFFF) | (v & 0x03FF) << 16; break;
    case 0x32: dma_addr = (dma_addr & 0xFFFF0000u) | (v & 0xFFE0); break;
    case 0x36: {
        bool was_on = dma_control & 0x8000;
        dma_control = (uint16_t)v;
        if (!was_on && (v & 0x8000)) dma_start(false);
        if (was_on && !(v & 0x8000)) ev_cancel(EV_DSP);
        break;
    }
    default: WARN_N(10, "DSP write of register %02x <- %04x\n", off, v);
    }
}

void dsp_init(void) {
    aram = calloc(1, ARAM_SIZE);
    ev_register(EV_ARAM, aram_event);
    ev_register(EV_DSP, dma_event);
    reset();
}
