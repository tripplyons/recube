/* The disc image (plain or CISO) and the boot state.
 *
 * On a console the IPL runs the disc's apploader, which loads the boot DOL and the
 * file system table and fills in low memory. The DOL is part of this executable
 * already, so disc_boot only does the rest. */
#include "host.h"

#include <stdlib.h>
#include <string.h>

static FILE *disc;
static bool ciso;
static uint32_t ciso_block;
static int32_t *ciso_map;         /* block number in the file, or -1 for a hole */
static uint32_t ciso_blocks;

bool disc_open(const char *path) {
    disc = fopen(path, "rb");
    if (!disc) { perror(path); return false; }
    uint8_t *head = malloc(0x8000);
    if (fread(head, 1, 0x8000, disc) != 0x8000) { fprintf(stderr, "%s: too short\n", path); return false; }
    ciso = !memcmp(head, "CISO", 4);
    if (ciso) {
        memcpy(&ciso_block, head + 4, 4);
        ciso_blocks = 0x8000 - 8;
        ciso_map = malloc(ciso_blocks * sizeof *ciso_map);
        int32_t n = 0;
        for (uint32_t i = 0; i < ciso_blocks; i++) ciso_map[i] = head[8 + i] ? n++ : -1;
    }
    free(head);
    return true;
}

void disc_read(uint64_t off, uint8_t *dst, uint32_t len) {
    if (!ciso) {
        fseeko(disc, (off_t)off, SEEK_SET);
        size_t got = fread(dst, 1, len, disc);
        memset(dst + got, 0, len - got);
        return;
    }
    while (len) {
        uint64_t blk = off / ciso_block, inner = off % ciso_block;
        uint32_t take = (uint32_t)(ciso_block - inner < len ? ciso_block - inner : len);
        size_t got = 0;
        if (blk < ciso_blocks && ciso_map[blk] >= 0) {
            fseeko(disc, (off_t)(0x8000 + (uint64_t)ciso_map[blk] * ciso_block + inner), SEEK_SET);
            got = fread(dst, 1, take, disc);
        }
        memset(dst + got, 0, take - got);
        off += take; dst += take; len -= take;
    }
}

void disc_boot(void) {
    uint8_t h[0x440];
    disc_read(0, h, sizeof h);
    uint32_t fst_off = rd32(h + 0x424), fst_size = rd32(h + 0x428), fst_max = rd32(h + 0x42C);
    uint8_t *lo = guest_mem + RAM_BASE;
    memcpy(lo, h, 0x20);                              /* disc ID */
    wr32(lo + 0x20, 0x0D15EA5E);                      /* boot magic: started by the IPL */
    wr32(lo + 0x24, 1);                               /* version */
    wr32(lo + 0x28, RAM_SIZE);                        /* physical memory size */
    wr32(lo + 0x2C, 3);                               /* console type: retail */
    uint32_t fst = (RAM_BASE + RAM_SIZE - fst_max) & ~31u;
    uint32_t bi2 = fst - 0x2000;
    disc_read(fst_off, guest_mem + fst, fst_size);
    disc_read(0x440, guest_mem + bi2, 0x2000);
    wr32(lo + 0x30, 0);                               /* arena low: the OS chooses */
    wr32(lo + 0x34, bi2);                             /* arena high */
    wr32(lo + 0x38, fst);
    wr32(lo + 0x3C, fst_max);
    /* Video mode: NTSC for discs from the USA, Japan, Korea and Taiwan, PAL for the rest. */
    wr32(lo + 0xCC, strchr("EJKW", h[3]) ? 0 : 1);
    wr32(lo + 0xD0, 0x01000000);                      /* ARAM size */
    wr32(lo + 0xF0, RAM_SIZE);                        /* simulated memory size */
    wr32(lo + 0xF4, bi2);
    wr32(lo + 0xF8, 162000000);                       /* bus clock */
    wr32(lo + 0xFC, 486000000);                       /* CPU clock */
    wr16(lo + 0x30E6, 0x8200);                        /* production pad spec */
    guest_ctx[MSR] = MSR_FP | MSR_IR | MSR_DR | MSR_RI;
    guest_ctx[SPR + 287] = 0x00083214;                /* PVR: Gekko */
    guest_ctx[SPR + 1008] = 0x0011C464;               /* HID0 */
    guest_ctx[SPR + SPR_HID2] = 0xE0000000;           /* paired singles, quantized loads, locked cache */
    fprintf(stderr, "disc %.6s \"%s\", FST at %08x\n", h, (const char *)h + 0x20, fst);
}
