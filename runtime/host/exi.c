/* The external interface: three serial channels. Channel 0 device 1 is the clock chip
 * with its 64 bytes of battery-backed settings (SRAM) and the IPL ROM. Channel 0
 * device 0 is the memory card in slot A (card.c). */
#include "host.h"

#include <string.h>
#include <time.h>

static struct { uint32_t csr, mar, len, cr, data; } ch[3];
static uint8_t sram[64];
uint8_t *exi_sram(void) { return sram; }

/* The device selected on channel 0 keeps a command across transfers. */
static uint32_t command;
static uint32_t position;         /* bytes moved since the command */
static bool have_command;

static void update_irq(void) {
    bool any = false;
    for (int i = 0; i < 3; i++) any |= (ch[i].csr & 0x0001 && ch[i].csr & 0x0002) || (ch[i].csr & 0x0004 && ch[i].csr & 0x0008) || (ch[i].csr & 0x0400 && ch[i].csr & 0x0800);
    pi_irq(IRQ_EXI, any);
}

static uint32_t rtc_seconds(void) {
    time_t t = time(0);
    struct tm lt;
    localtime_r(&t, &lt);
    return (uint32_t)(t + lt.tm_gmtoff - 946684800);
}

/* One byte to (write) or from the clock chip. */
static uint8_t rtc_byte(bool write, uint8_t out) {
    uint8_t in = 0;
    uint32_t i = position++;
    if (!have_command) {
        command = command << 8 | out;
        if (i == 3) { have_command = true; position = 0; }
        return 0;
    }
    uint32_t base = command & 0x7FFFFF00;
    if (base == 0x20000000) {                    /* clock */
        if (!write && i < 4) in = (uint8_t)(rtc_seconds() >> (24 - 8 * i));
    } else if (base == 0x20000100) {             /* settings */
        uint32_t k = ((command >> 6) & 3) + i;   /* the address counts 4 bytes */
        if (k < 64) { if (write && (command & 0x80000000u)) sram[k] = out; else in = sram[k]; }
    }
    return in;                                   /* ROM contents read as zero */
}

static void transfer(int c) {
    uint32_t cr = ch[c].cr, cs = ch[c].csr >> 7 & 7;
    uint8_t (*byte)(bool, uint8_t) = c == 0 && cs == 2 ? rtc_byte : c == 0 && cs == 1 && card_present() ? card_byte : 0;
    bool write = (cr >> 2 & 3) == 1;
    if (cr & 2) {                                /* DMA */
        uint8_t *p = ram_at(ch[c].mar, ch[c].len);
        if (p) for (uint32_t i = 0; i < ch[c].len; i++) { uint8_t b = byte ? byte(write, p[i]) : 0xFF; if (!write) p[i] = b; }
        ch[c].mar += ch[c].len;
        ch[c].len = 0;
    } else {
        uint32_t n = (cr >> 4 & 3) + 1, in = 0;
        for (uint32_t i = 0; i < n; i++) {
            uint8_t out = (uint8_t)(ch[c].data >> (24 - 8 * i));
            uint8_t b = byte ? byte(write, out) : 0xFF;
            in |= (uint32_t)b << (24 - 8 * i);
        }
        if (!write) ch[c].data = in;
    }
    LOG(LOG_EXI, "ch%d cs%u %s cmd %08x data %08x\n", c, cs, write ? "write" : "read", command, ch[c].data);
    ch[c].cr &= ~1u;
    ch[c].csr |= 0x0008;                         /* transfer complete */
    update_irq();
}

/* A device raises its interrupt line. */
void exi_interrupt(int c) { ch[c].csr |= 0x0002; update_irq(); }

uint32_t exi_read(uint32_t off) {
    uint32_t c = off / 0x14, r = off % 0x14;
    if (c > 2) return 0;
    switch (r) {
    case 0x00: return ch[c].csr | (c == 0 && card_present() ? 0x1000 : 0);    /* bit 12: a device is present */
    case 0x04: return ch[c].mar;
    case 0x08: return ch[c].len;
    case 0x0C: return ch[c].cr;
    default: return ch[c].data;
    }
}

void exi_write(uint32_t off, uint32_t v) {
    uint32_t c = off / 0x14, r = off % 0x14;
    if (c > 2) return;
    switch (r) {
    case 0x00: {
        uint32_t old = ch[c].csr;
        /* Interrupt flags clear when written as 1. The rest is read-write. */
        uint32_t flags = (old & ~v) & 0x080A;
        ch[c].csr = (v & 0x07F5) | flags;
        if (c == 0 && ((old ^ v) & 0x380)) {
            have_command = false; position = 0; command = 0;
            card_select((v & 0x380) == 0x080);
        }
        update_irq();
        break;
    }
    case 0x04: ch[c].mar = v & 0x03FFFFE0; break;
    case 0x08: ch[c].len = v & 0x03FFFFE0; break;
    case 0x0C: ch[c].cr = v; if (v & 1) transfer((int)c); break;
    default: ch[c].data = v; break;
    }
}

void exi_init(void) {
    /* Settings: stereo sound, English. The checksum covers bytes 12-19 as four words. */
    memset(sram, 0, sizeof sram);
    sram[0x13] = 0x2C;
    uint16_t sum = 0, inv = 0;
    for (int i = 0x0C; i < 0x14; i += 2) { uint16_t w = (uint16_t)(sram[i] << 8 | sram[i + 1]); sum += w; inv += (uint16_t)~w; }
    sram[0] = (uint8_t)(sum >> 8); sram[1] = (uint8_t)sum; sram[2] = (uint8_t)(inv >> 8); sram[3] = (uint8_t)inv;
}
