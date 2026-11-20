/* The processor interface (interrupt controller, FIFO pointers) and the memory
 * interface (protection registers, which nothing here enforces). */
#include "host.h"

static uint32_t intsr, intmr;
uint32_t pi_fifo_base, pi_fifo_end, pi_fifo_wp;
static uint16_t mi[0x80];

static void update(void) { cpu_irq_line = (intsr & intmr) != 0; }

void pi_irq(int cause, bool level) {
    uint32_t bit = 1u << cause;
    if (level && !(intsr & bit)) LOG(LOG_PI, "interrupt cause %d raised (mask %08x)\n", cause, intmr);
    intsr = level ? intsr | bit : intsr & ~bit;
    update();
}

uint32_t pi_read(uint32_t off) {
    switch (off) {
    case 0x00: return intsr | 0x00010000;      /* bit 16: reset button released */
    case 0x04: return intmr;
    case 0x0C: return pi_fifo_base;
    case 0x10: return pi_fifo_end;
    case 0x14: return pi_fifo_wp;
    case 0x24: return 0;
    case 0x2C: return 0x246500B1;              /* console revision */
    }
    WARN_N(10, "PI read of register %02x\n", off);
    return 0;
}

void pi_write(uint32_t off, uint32_t v) {
    switch (off) {
    case 0x00: intsr &= ~(v & 3); update(); break;     /* error and reset switch are latched */
    case 0x04: intmr = v; update(); LOG(LOG_PI, "interrupt mask %08x\n", v); break;
    case 0x0C: pi_fifo_base = v & 0x03FFFFE0; break;
    case 0x10: pi_fifo_end = v & 0x03FFFFE0; break;
    case 0x14: pi_fifo_wp = v & 0x03FFFFE0; break;
    case 0x24: break;                                  /* reset lines */
    default: WARN_N(10, "PI write of register %02x <- %08x\n", off, v);
    }
}

void pi_init(void) {}

uint32_t mi_read(uint32_t off) { return mi[(off & 0x7F) >> 1]; }
void mi_write(uint32_t off, uint32_t v) { mi[(off & 0x7F) >> 1] = (uint16_t)v; }
