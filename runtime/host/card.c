/* The memory card in slot A: 2 MiB of flash memory (251 blocks) behind a serial
 * command set. The image file is the raw contents of the flash memory. A new card is
 * blank, and the game offers to format it. */
#include "host.h"

#include <stdlib.h>
#include <string.h>

#define CARD_ID 0x00000010u       /* size in megabits; 8 KiB sectors */
#define CARD_SIZE (2u << 20)
#define SECTOR 0x2000u

enum { ST_READY = 0x01, ST_PROGRAM_ERROR = 0x08, ST_ERASE_ERROR = 0x10, ST_UNLOCKED = 0x40, ST_BUSY = 0x80 };

static FILE *file;
static uint8_t *flash;
static uint8_t status = ST_READY | ST_UNLOCKED | ST_BUSY;
static uint8_t command, int_enable;
static uint32_t position, address;
static uint8_t page[512];
static uint32_t page_n;

bool card_present(void) { return flash != 0; }

static void save(uint32_t at, uint32_t n) {
    if (!file) return;
    fseek(file, at, SEEK_SET);
    fwrite(flash + at, 1, n, file);
    fflush(file);
}

/* An erase or a program operation ends. */
static void done(void) {
    status = (uint8_t)((status | ST_READY) & ~ST_BUSY);
    if (int_enable) exi_interrupt(0);
}

void card_select(bool selected) {
    if (!flash) return;
    if (!selected) {
        /* The card starts the operation when the chip select goes up. */
        if (command == 0xF1 && position >= 3) {
            memset(flash + (address & (CARD_SIZE - SECTOR)), 0xFF, SECTOR);
            save(address & (CARD_SIZE - SECTOR), SECTOR);
            ev_after(EV_EXI0, TICKS_PER_SEC / 2000);
        } else if (command == 0xF2 && position >= 5) {
            for (uint32_t i = 0; i < page_n; i++) flash[(address + i) & (CARD_SIZE - 1)] = page[i];
            save(address & (CARD_SIZE - 1), (address & (CARD_SIZE - 1)) + page_n <= CARD_SIZE ? page_n : 0);
            ev_after(EV_EXI0, TICKS_PER_SEC / 5000);
        } else if (command == 0xF4 && position >= 1) {
            memset(flash, 0xFF, CARD_SIZE);
            save(0, CARD_SIZE);
            ev_after(EV_EXI0, TICKS_PER_SEC / 100);
        } else {
            command = 0;
            return;
        }
        status = (uint8_t)((status | ST_BUSY) & ~ST_READY);
        command = 0;
        return;
    }
    position = 0;
    page_n = 0;
    command = 0;
}

uint8_t card_byte(bool write, uint8_t out) {
    uint32_t i = position++;
    uint8_t in = 0xFF;
    (void)write;
    if (i == 0) {
        command = out;
        address = 0;
        if (out == 0x89) status &= (uint8_t)~(ST_PROGRAM_ERROR | ST_ERASE_ERROR);
        return in;
    }
    switch (command) {
    case 0x00: if (i >= 2) in = (uint8_t)(CARD_ID >> (24 - 8 * ((i - 2) & 3))); break;
    case 0x83: in = status; break;
    case 0x85: in = 0; break;
    case 0x81: if (i == 1) int_enable = out & 1; break;
    case 0x52: case 0xF2:
        if (i == 1) address = (uint32_t)out << 17;
        else if (i == 2) address |= (uint32_t)out << 9;
        else if (i == 3) address |= (uint32_t)(out & 3) << 7;
        else if (i == 4) address |= out & 0x7F;
        else if (command == 0xF2) { if (page_n < sizeof page) page[page_n++] = out; }
        else if (i >= 9) in = flash[address++ & (CARD_SIZE - 1)];
        break;
    case 0xF1:
        if (i == 1) address = (uint32_t)out << 17;
        else if (i == 2) address |= (uint32_t)out << 9;
        break;
    }
    return in;
}

/* The OS checks a formatted card against the flash ID that it keeps in the console's
 * settings. Derive that ID from the card's header, so that any formatted image passes:
 * the header holds the ID with a pseudo-random sequence added. */
static void set_flash_id(void) {
    uint8_t *sram = exi_sram(), sum = 0;
    bool formatted = rd16(flash + 32) == 0 && rd16(flash + 34) == (CARD_ID & 0xFFFF);
    uint64_t rand = (uint64_t)rd32(flash + 12) << 32 | rd32(flash + 16);
    for (int i = 0; i < 12; i++) {
        rand = (rand * 1103515245 + 12345) >> 16;
        sram[20 + i] = formatted ? (uint8_t)(flash[i] - (uint8_t)rand) : 0;
        rand = ((rand * 1103515245 + 12345) >> 16) & 0x7FFF;
        sum = (uint8_t)(sum + sram[20 + i]);
    }
    sram[58] = (uint8_t)~sum;
}

bool card_open(const char *path) {
    flash = malloc(CARD_SIZE);
    memset(flash, 0xFF, CARD_SIZE);
    file = fopen(path, "r+b");
    if (file) {
        if (fread(flash, 1, CARD_SIZE, file) != CARD_SIZE) fprintf(stderr, "%s: shorter than a 251-block card; the rest reads as blank\n", path);
    } else {
        file = fopen(path, "w+b");
        if (!file) { perror(path); free(flash); flash = 0; return false; }
        save(0, CARD_SIZE);
    }
    set_flash_id();
    ev_register(EV_EXI0, done);
    return true;
}
