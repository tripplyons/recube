/* The disc interface: the drive answers read commands from the disc image. */
#include "host.h"

#include <string.h>

static uint32_t sr, cvr, cmd[3], mar, len, cr, imm;

static void update_irq(void) {
    pi_irq(IRQ_DI, (sr & 0x02 && sr & 0x04) || (sr & 0x08 && sr & 0x10) || (sr & 0x20 && sr & 0x40) || (cvr & 2 && cvr & 4));
}

static void di_event(void) {
    uint8_t op = (uint8_t)(cmd[0] >> 24);
    bool ok = true;
    switch (op) {
    case 0xA8: {                                        /* read */
        uint64_t off = (uint64_t)cmd[1] << 2;
        uint8_t *p = ram_at(mar, len);
        LOG(LOG_DI, "read %llx +%x -> %08x\n", (unsigned long long)off, len, mar);
        if (p && (cr & 2)) disc_read(off, p, len); else ok = false;
        break;
    }
    case 0x12: {                                        /* inquiry */
        uint8_t *p = ram_at(mar, len);
        if (p && (cr & 2)) { memset(p, 0, len); wr32(p + 4, 0x20020402); p[8] = 0x61; } else ok = false;
        break;
    }
    case 0xAB: case 0xE1: case 0xE2: case 0xE3: case 0xE4: imm = 0; break;   /* seek, audio, stop motor */
    case 0xE0: imm = 0; break;                          /* request error: none */
    default: WARN_N(10, "DI command %08x\n", cmd[0]); ok = false;
    }
    if (cr & 2) { mar += len; len = 0; }
    cr &= ~1u;
    sr |= ok ? 0x10 : 0x04;                             /* transfer complete, or device error */
    update_irq();
}

uint32_t di_read(uint32_t off) {
    switch (off) {
    case 0x00: return sr;
    case 0x04: return cvr;                              /* bit 0 clear: the lid is closed */
    case 0x08: case 0x0C: case 0x10: return cmd[(off - 8) / 4];
    case 0x14: return mar;
    case 0x18: return len;
    case 0x1C: return cr;
    case 0x20: return imm;
    case 0x24: return 0;
    }
    return 0;
}

void di_write(uint32_t off, uint32_t v) {
    switch (off) {
    case 0x00:
        sr = (sr & 0x54 & ~v) | (v & 0x2A);             /* flags clear when written as 1 */
        if (v & 1) { ev_cancel(EV_DI); cr &= ~1u; sr |= 0x40; }  /* break */
        update_irq();
        break;
    case 0x04: cvr = (cvr & 4 & ~v) | (v & 2); update_irq(); break;
    case 0x08: case 0x0C: case 0x10: cmd[(off - 8) / 4] = v; break;
    case 0x14: mar = v & 0x03FFFFE0; break;
    case 0x18: len = v & 0x03FFFFE0; break;
    case 0x1C:
        cr = v & 7;
        if (v & 1) {
            /* A seek, then about 20 MiB per second. */
            uint64_t ticks = TICKS_PER_SEC / 2000;
            if ((cmd[0] >> 24) == 0xA8) ticks += (uint64_t)len * 2;
            ev_after(EV_DI, ticks);
        }
        break;
    case 0x20: imm = v; break;
    }
}

void di_init(void) { ev_register(EV_DI, di_event); }
