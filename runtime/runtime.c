/* Pinned runtime for recompiled GameCube programs.
 *
 * It loads a DOL into a 4 GiB guest address space, runs the recompiled blocks through
 * the dispatcher in dispatch.S, and prints the final guest state. It interprets no
 * guest instructions: if the guest reaches a PC with no block, it aborts.
 *
 * Context layout (32-bit slots, matches Spec.toPpc):
 *   0..31 GPRs, 32 CR, 33 XER, 34 LR, 35 CTR, 36 PC, 37 status, 38 FPSCR, 39 MSR,
 *   40..55 SR0-15, 64..127 FPR paired-single slot 0 (low word first), 128..191 slot 1,
 *   1024..2047 SPR 0-1023, other slots scratch.
 *
 * Status: 1 = sc, 2 = fault, 3 = the guest needs its environment (hardware access,
 * time base, trap); the PC then points at that instruction. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

enum { CR = 32, XER = 33, LR = 34, CTR = 35, PC = 36, STATUS = 37, FPSCR = 38, MSR = 39,
       FPR0 = 64, FPR1 = 128, SPR = 1024, SLOTS = 2048 };

uint32_t ids_ctx[SLOTS];
uint8_t *ids_mem;

struct block_entry { uint32_t pc, pad; void *code; };
extern struct block_entry ids_block_table[];
extern uint64_t ids_block_count;
void ids_run(uint32_t *ctx, uint8_t *mem);

static uint32_t be32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }

/* Same section rules as Spec.Dol.parse. Text and data both go into guest memory. */
static void load_dol(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long n = ftell(f);
    fseek(f, 0, SEEK_SET);
    uint8_t *d = malloc((size_t)n);
    if (n < 0x100 || fread(d, 1, (size_t)n, f) != (size_t)n) { fprintf(stderr, "bad dol\n"); exit(2); }
    fclose(f);
    for (int i = 0; i < 18; i++) {
        uint32_t off = be32(d + 4 * i), addr = be32(d + 0x48 + 4 * i), size = be32(d + 0x90 + 4 * i);
        if (size == 0) continue;
        if ((uint64_t)off + size > (uint64_t)n) { fprintf(stderr, "bad dol section\n"); exit(2); }
        for (uint32_t k = 0; k < size; k++) ids_mem[(uint32_t)(addr + k)] = d[off + k];
    }
    memset(ids_ctx, 0, sizeof ids_ctx);
    ids_ctx[PC] = be32(d + 0xE0);
    free(d);
}

static void put32(uint32_t a, uint32_t v) {
    uint8_t *p = ids_mem + a;
    p[0] = v >> 24; p[1] = v >> 16; p[2] = v >> 8; p[3] = v;
}

/* The state the IPL leaves for a game: the boot block in low memory, MSR with FP and
 * address translation on, and the Gekko processor version. */
static void boot_state(void) {
    put32(0x80000020, 0x0D15EA5E);  /* boot magic */
    put32(0x80000024, 1);           /* version */
    put32(0x80000028, 0x01800000);  /* physical memory size */
    put32(0x8000002C, 3);           /* console type: retail */
    put32(0x800000F0, 0x01800000);  /* simulated memory size */
    put32(0x800000F8, 162000000);   /* bus clock */
    put32(0x800000FC, 486000000);   /* CPU clock */
    ids_ctx[MSR] = 0x00002032;
    ids_ctx[SPR + 287] = 0x00083214; /* PVR */
}

/* ---------------------------------------------------------------- block lookup */

#define CODE_BASE 0x80000000u
#define CODE_WORDS (0x01800000u / 4)
static void **lookup_table;

/* Called by the dispatcher. Never returns null: a missing block aborts the run. */
void *ids_lookup(uint32_t pc) {
    uint32_t i = (pc - CODE_BASE) / 4;
    void *code = 0;
    if (!(pc & 3) && i < CODE_WORDS) code = lookup_table[i];
    else
        for (uint64_t k = 0; k < ids_block_count; k++)
            if (ids_block_table[k].pc == pc) { code = ids_block_table[k].code; break; }
    if (!code) { fprintf(stderr, "no recompiled block for pc %08x\n", pc); exit(3); }
    return code;
}

/* ---------------------------------------------------------------- main */

static uint64_t hash_mem(uint32_t lo, uint32_t size) {
    uint64_t h = 0xcbf29ce484222325ull;
    for (uint32_t i = 0; i < size; i += 8) {
        uint64_t v;
        memcpy(&v, ids_mem + lo + i, 8);
        h = (h ^ v) * 0x100000001b3ull;
        h ^= h >> 29;
    }
    return h;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s game.dol\n", argv[0]); return 2; }
    size_t span = (1ull << 32) + (1u << 16);
    ids_mem = mmap(0, span, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE, -1, 0);
    if (ids_mem == MAP_FAILED) { perror("mmap"); return 2; }
    /* Guard region: a native access that crosses 2^32 traps instead of wrapping. */
    if (mprotect(ids_mem + (1ull << 32), 1u << 16, PROT_NONE)) { perror("mprotect"); return 2; }
    lookup_table = calloc(CODE_WORDS, sizeof(void *));
    for (uint64_t k = ids_block_count; k-- > 0;) {   /* the first entry for a PC wins */
        uint32_t pc = ids_block_table[k].pc, i = (pc - CODE_BASE) / 4;
        if (!(pc & 3) && i < CODE_WORDS) lookup_table[i] = ids_block_table[k].code;
    }
    load_dol(argv[1]);
    boot_state();
    ids_run(ids_ctx, ids_mem);
    printf("status %u pc %08x cr %08x xer %08x lr %08x ctr %08x fpscr %08x msr %08x\n",
           ids_ctx[STATUS], ids_ctx[PC], ids_ctx[CR], ids_ctx[XER], ids_ctx[LR], ids_ctx[CTR],
           ids_ctx[FPSCR], ids_ctx[MSR]);
    for (int i = 0; i < 32; i++) printf("r%d %08x%s", i, ids_ctx[i], i % 8 == 7 ? "\n" : " ");
    uint64_t hf = 0xcbf29ce484222325ull;
    for (int i = FPR0; i < FPR1 + 64; i++) hf = (hf ^ ids_ctx[i]) * 0x100000001b3ull;
    printf("fpr %016llx\n", (unsigned long long)hf);
    printf("mem1 %016llx\n", (unsigned long long)hash_mem(CODE_BASE, 0x01800000u));
    if (ids_ctx[STATUS] != 1) {
        uint32_t pc = ids_ctx[PC];
        const char *why = ids_ctx[STATUS] == 2 ? "fault" : ids_ctx[STATUS] == 3 ? "needs environment" : "stopped";
        fprintf(stderr, "guest %s at pc %08x, instruction %08x\n", why, pc, be32(ids_mem + pc));
    }
    return ids_ctx[STATUS] == 1 ? 0 : 1;
}
