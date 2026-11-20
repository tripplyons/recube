/* Guest memory, the DOL loader, the boot state, and block lookup. See guest.h. */
#include "guest.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

_Alignas(16) uint32_t guest_ctx[SLOTS];
uint8_t *guest_mem;

/* The recompiled program (Spec.Render): each block's guest entry address and code. */
struct block_entry { uint32_t pc, pad; void *code; };
extern struct block_entry block_table[];
extern uint64_t block_count;

uint32_t be32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }

static void put32(uint32_t a, uint32_t v) {
    uint8_t *p = guest_mem + a;
    p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v;
}

static void map_memory(void) {
    size_t span = (1ull << 32) + (1u << 16);
    guest_mem = mmap(0, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (guest_mem == MAP_FAILED) { perror("mmap"); exit(2); }
    /* Guard region: a native access that crosses 2^32 traps instead of wrapping. */
    if (mprotect(guest_mem + (1ull << 32), 1u << 16, PROT_NONE)) { perror("mprotect"); exit(2); }
}

/* Same section rules as Spec.Dol.parse. Text and data both go into guest memory. */
static void load_dol(const uint8_t *d, size_t n) {
    if (n < 0x100) { fprintf(stderr, "bad dol\n"); exit(2); }
    for (int i = 0; i < 18; i++) {
        uint32_t off = be32(d + 4 * i), addr = be32(d + 0x48 + 4 * i), size = be32(d + 0x90 + 4 * i);
        if (size == 0) continue;
        if ((uint64_t)off + size > n) { fprintf(stderr, "bad dol section\n"); exit(2); }
        for (uint32_t k = 0; k < size; k++) guest_mem[(uint32_t)(addr + k)] = d[off + k];
    }
    memset(guest_ctx, 0, sizeof guest_ctx);
    guest_ctx[PC] = be32(d + 0xE0);
}

/* The state the IPL leaves for a game: the boot block in low memory, MSR with FP and
 * address translation on, and the Gekko processor version. */
static void boot_state(void) {
    put32(0x80000020, 0x0D15EA5E);  /* boot magic */
    put32(0x80000024, 1);           /* version */
    put32(0x80000028, RAM_SIZE);    /* physical memory size */
    put32(0x8000002C, 3);           /* console type: retail */
    put32(0x800000F0, RAM_SIZE);    /* simulated memory size */
    put32(0x800000F8, 162000000);   /* bus clock */
    put32(0x800000FC, 486000000);   /* CPU clock */
    guest_ctx[MSR] = 0x00002032;
    guest_ctx[SPR + 287] = 0x00083214; /* PVR */
}

/* ---------------------------------------------------------------- block lookup */

/* One entry for each word of directly addressed memory, so the usual lookup is one load. */
#define RAM_WORDS (MODEL_SIZE / 4)
static void **lookup_table;

static void index_blocks(void) {
    lookup_table = calloc(RAM_WORDS, sizeof(void *));
    if (!lookup_table) { perror("calloc"); exit(2); }
    for (uint64_t k = block_count; k-- > 0;) {   /* the first entry for a PC wins */
        uint32_t pc = block_table[k].pc, i = (pc - RAM_BASE) / 4;
        if (!(pc & 3) && i < RAM_WORDS) lookup_table[i] = block_table[k].code;
    }
}

static void *find_block(uint32_t pc) {
    uint32_t i = (pc - RAM_BASE) / 4;
    if (!(pc & 3) && i < RAM_WORDS) return lookup_table[i];
    for (uint64_t k = 0; k < block_count; k++)
        if (block_table[k].pc == pc) return block_table[k].code;
    return 0;
}

int pc_has_block(uint32_t pc) { return find_block(pc) != 0; }

/* Called by the dispatcher. */
void *lookup_block(uint32_t pc) {
    void *code = find_block(pc);
    return code ? code : no_block(pc);
}

/* ---------------------------------------------------------------- front-end helpers */

void guest_init_image(const uint8_t *dol, size_t size) {
    map_memory();
    index_blocks();
    load_dol(dol, size);
    boot_state();
}

void guest_init(const char *dol_path) {
    FILE *f = fopen(dol_path, "rb");
    if (!f) { perror(dol_path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *d = malloc(n > 0 ? (size_t)n : 1);
    if (n < 0 || fread(d, 1, (size_t)n, f) != (size_t)n) { fprintf(stderr, "bad dol\n"); exit(2); }
    fclose(f);
    guest_init_image(d, (size_t)n);
    free(d);
}

void print_state(void) {
    printf("status %u pc %08x cr %08x xer %08x lr %08x ctr %08x fpscr %08x msr %08x\n",
           guest_ctx[STATUS], guest_ctx[PC], guest_ctx[CR], guest_ctx[XER], guest_ctx[LR], guest_ctx[CTR],
           guest_ctx[FPSCR], guest_ctx[MSR]);
    for (int i = 0; i < 32; i++) printf("r%d %08x%s", i, guest_ctx[i], i % 8 == 7 ? "\n" : " ");
}
