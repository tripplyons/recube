/* The guest machine as the runtime sees it: the context, guest memory, and the
 * recompiled blocks. The bare runner (bare.c) and the game host (host.c) share it.
 *
 * Context layout (32-bit slots, matches Spec.toPpc):
 *   0..31 GPRs, 32 CR, 33 XER, 34 LR, 35 CTR, 36 PC, 37 status, 38 FPSCR, 39 MSR,
 *   40..55 SR0-15, 64..127 FPR paired-single slot 0 (low word first), 128..191 slot 1,
 *   1024..2047 SPR 0-1023, other slots scratch.
 *
 * Status: 0 = running, 1 = sc, 2 = fault, 3 = the guest needs its environment (hardware
 * access, time base, trap); the PC then points at that instruction. */
#ifndef GUEST_H
#define GUEST_H

#include <stddef.h>
#include <stdint.h>

enum { CR = 32, XER = 33, LR = 34, CTR = 35, PC = 36, STATUS = 37, FPSCR = 38, MSR = 39,
       FPR0 = 64, FPR1 = 128, SPR = 1024, SLOTS = 2048 };

/* Directly addressed memory (Spec.isRam): MODEL_SIZE bytes at the cached address. The
 * first RAM_SIZE bytes are the console's main RAM. The rest holds modules that
 * tools/prelink.py linked at fixed addresses. */
#define RAM_BASE 0x80000000u
#define RAM_SIZE 0x01800000u
#define MODEL_SIZE 0x04000000u

extern _Alignas(16) uint32_t guest_ctx[SLOTS];
extern uint8_t *guest_mem; /* 4 GiB: guest address a is guest_mem[a] */

uint32_t be32(const uint8_t *p);

/* Map guest memory, index the recompiled blocks, load the DOL, and set the state the
 * IPL leaves for a game. Exits on failure. guest_init reads the DOL from a file. */
void guest_init(const char *dol_path);
void guest_init_image(const uint8_t *dol, size_t size);

/* Whether the recompiled program has a block that starts at pc. */
int pc_has_block(uint32_t pc);

/* Run blocks until the status slot is nonzero (dispatch.S). */
void run_blocks(uint32_t *ctx, uint8_t *mem);

/* Each front end defines what happens when the guest PC has no block. It returns code
 * for the dispatcher to call, or does not return. */
void *no_block(uint32_t pc);

/* Print the status, the special registers, and the GPRs. */
void print_state(void);

#endif
