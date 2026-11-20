/* Shared by the two halves of the interpreter. */
#ifndef INTERP_H
#define INTERP_H

#include "host.h"

#define R guest_ctx
#define XER_SO 0x80000000u
#define XER_OV 0x40000000u
#define XER_CA 0x20000000u

static inline uint32_t ld8(uint32_t ea) { return is_ram(ea) ? guest_mem[ea] : (uint32_t)mem_read(ea, 1); }
static inline uint32_t ld16(uint32_t ea) { return is_ram(ea) ? rd16(guest_mem + ea) : (uint32_t)mem_read(ea, 2); }
static inline uint32_t ld32(uint32_t ea) { return is_ram(ea) ? rd32(guest_mem + ea) : (uint32_t)mem_read(ea, 4); }
static inline uint64_t ld64(uint32_t ea) {
    return is_ram(ea) ? (uint64_t)rd32(guest_mem + ea) << 32 | rd32(guest_mem + ea + 4) : mem_read(ea, 8);
}
static inline void st8(uint32_t ea, uint32_t v) { if (is_ram(ea)) guest_mem[ea] = (uint8_t)v; else mem_write(ea, 1, v); }
static inline void st16(uint32_t ea, uint32_t v) { if (is_ram(ea)) wr16(guest_mem + ea, v); else mem_write(ea, 2, v); }
static inline void st32(uint32_t ea, uint32_t v) { if (is_ram(ea)) wr32(guest_mem + ea, v); else mem_write(ea, 4, v); }
static inline void st64(uint32_t ea, uint64_t v) {
    if (is_ram(ea)) { wr32(guest_mem + ea, (uint32_t)(v >> 32)); wr32(guest_mem + ea + 4, (uint32_t)v); }
    else mem_write(ea, 8, v);
}

static inline void set_crf(unsigned f, uint32_t v) {
    unsigned sh = 28 - 4 * f;
    R[CR] = (R[CR] & ~(0xFu << sh)) | ((v & 0xF) << sh);
}

/* interp_fp.c. Each returns false for an encoding it does not know. `ea` forms are
 * the floating-point and quantized loads and stores. */
bool fp_op59(uint32_t w);
bool fp_op63(uint32_t w);
bool fp_op4(uint32_t w);
/* kind: 0 lfs, 1 lfd, 2 stfs, 3 stfd, 4 stfiwx. */
void fp_mem(int kind, unsigned d, uint32_t ea);
void fp_psq_load(unsigned d, uint32_t ea, bool one, unsigned gqr);
void fp_psq_store(unsigned d, uint32_t ea, bool one, unsigned gqr);

#endif
