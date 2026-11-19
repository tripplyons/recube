/* Bare runner for recompiled programs: the guest has no environment.
 *
 * It runs the recompiled blocks until the guest stops, and prints the final guest
 * state with hashes of the floating-point registers and main RAM. It interprets no
 * guest instructions: if the guest reaches a PC with no block, it aborts. The exit
 * status is 0 when the guest stopped with `sc`. The benchmarks use this runner. */
#include "guest.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

void *no_block(uint32_t pc) {
    fprintf(stderr, "no recompiled block for pc %08x\n", pc);
    exit(3);
}

static uint64_t hash_mem(uint32_t lo, uint32_t size) {
    uint64_t h = 0xcbf29ce484222325ull;
    for (uint32_t i = 0; i < size; i += 8) {
        uint64_t v;
        memcpy(&v, guest_mem + lo + i, 8);
        h = (h ^ v) * 0x100000001b3ull;
        h ^= h >> 29;
    }
    return h;
}

int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: %s game.dol\n", argv[0]); return 2; }
    guest_init(argv[1]);
    run_blocks(guest_ctx, guest_mem);
    print_state();
    uint64_t hf = 0xcbf29ce484222325ull;
    for (int i = FPR0; i < FPR1 + 64; i++) hf = (hf ^ guest_ctx[i]) * 0x100000001b3ull;
    printf("fpr %016llx\n", (unsigned long long)hf);
    printf("mem1 %016llx\n", (unsigned long long)hash_mem(RAM_BASE, RAM_SIZE));
    if (guest_ctx[STATUS] != 1) {
        uint32_t pc = guest_ctx[PC];
        const char *why = guest_ctx[STATUS] == 2 ? "fault" : guest_ctx[STATUS] == 3 ? "needs environment" : "stopped";
        fprintf(stderr, "guest %s at pc %08x, instruction %08x\n", why, pc, be32(guest_mem + pc));
    }
    return guest_ctx[STATUS] == 1 ? 0 : 1;
}
