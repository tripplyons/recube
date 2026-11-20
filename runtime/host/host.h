/* The game host: everything a recompiled game needs besides its own code.
 *
 * All guest code runs as recompiled blocks. A block stops with status 3 at an
 * instruction that the model leaves to the environment: an access outside directly
 * addressed memory (hardware registers, RAM mirrors, the locked cache), the time base,
 * the decrementer, a trap, or a floating-point instruction while MSR[FP] is clear. The
 * host then performs that one instruction and resumes the blocks. It supplies:
 *   - main.c      the run loop;
 *   - interp*.c   the one-instruction interpreter for status 3 stops;
 *   - cpu.c       exceptions, the time base, the decrementer, and timed events;
 *   - mem.c       guest addresses outside directly addressed memory;
 *   - rel.c       module activation (OSLink) for modules that tools/prelink.py linked;
 *   - disc.c      the disc image and the boot state that the IPL and apploader leave;
 *   - the devices, one file each (pi.c, vi.c, ...), and the graphics processor (gx*).
 * The correctness proof does not cover any of it. */
#ifndef HOST_H
#define HOST_H

#include "../guest.h"

#include <stdatomic.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdio.h>

/* ---------------------------------------------------------------- CPU state */

#define MSR_EE 0x00008000u
#define MSR_PR 0x00004000u
#define MSR_FP 0x00002000u
#define MSR_IR 0x00000020u
#define MSR_DR 0x00000010u
#define MSR_RI 0x00000002u

enum { SPR_DSISR = 18, SPR_DAR = 19, SPR_DEC = 22, SPR_SRR0 = 26, SPR_SRR1 = 27,
       SPR_TBL = 268, SPR_TBU = 269, SPR_TBLW = 284, SPR_TBUW = 285, SPR_GQR0 = 912,
       SPR_HID2 = 920, SPR_WPAR = 921, SPR_DMAU = 922, SPR_DMAL = 923 };

/* Status values the host adds to the model's 0-3: a wake-up from the timer thread, and
 * a PC that has no recompiled block. */
enum { ST_RUN = 0, ST_SC = 1, ST_FAULT = 2, ST_ENV = 3, ST_POKE = 5, ST_NOBLOCK = 6 };

#define TICKS_PER_SEC 40500000ull /* time base: bus clock / 4 */

/* ---------------------------------------------------------------- cpu.c */

uint64_t cpu_ticks(void);                 /* the time base now */
extern double cpu_speed;                  /* guest time per host time, 1 = real time */
void cpu_set_dec(uint32_t v);
uint32_t cpu_get_dec(void);
/* Take an exception: save PC and MSR, enter the vector. */
void cpu_exception(uint32_t vector, uint32_t srr0, uint32_t srr1_bits);
/* Deliver a pending interrupt if the guest accepts interrupts. */
void cpu_check_interrupts(void);
bool cpu_idle_loop(uint32_t pc);
void cpu_idle(void);                     /* sleep until the next event */
void cpu_init(void);
void cpu_start_timer(void);
extern atomic_int cpu_poked;              /* set by the timer thread */
extern bool cpu_irq_line;                 /* external interrupt line, set by pi.c */

/* Timed events. Each id has one pending deadline in time base ticks. */
enum { EV_VI, EV_DI, EV_DSP, EV_AI, EV_SI, EV_EXI0, EV_EXI1, EV_EXI2, EV_DEC, EV_ARAM, EV_PE, EV_COUNT };
typedef void (*event_fn)(void);
void ev_register(int id, event_fn fn);
void ev_at(int id, uint64_t deadline);
void ev_after(int id, uint64_t ticks);
void ev_cancel(int id);
void ev_run_due(void);

/* ---------------------------------------------------------------- interp.c, main.c */

/* Perform the instruction at the guest PC, or the instruction word `w` as if it were
 * at the guest PC. */
void interp_step(void);
void interp_exec(uint32_t w);
/* Stop the guest. The run loop reports the reason and the guest state. host_quit is
 * for a stop that the user asked for; the window shows an alert after any other stop. */
extern const char *host_stop_reason;
extern bool host_quit_asked;
void host_stop(const char *why);
void host_quit(const char *why);
/* The file that holds this run's messages, or 0 when they go to the terminal. */
extern const char *host_log_path;
extern uint64_t host_frames;              /* frames presented so far */

/* ---------------------------------------------------------------- rel.c */

void rel_init(const uint8_t *table, size_t size);
/* If `pc` is a hooked function, perform the hook and return true. */
bool rel_hook(uint32_t pc);
/* Check that guest memory holds the vector code that the image has at `vector`. */
bool rel_vector_ok(uint32_t vector);

/* ---------------------------------------------------------------- mem.c */

/* Any guest address. Main RAM and its mirrors, the locked cache, hardware registers. */
uint64_t mem_read(uint32_t ea, int size);
void mem_write(uint32_t ea, int size, uint64_t v);
/* Host pointer to `len` bytes of RAM at a guest address in any mirror, or null. */
uint8_t *ram_at(uint32_t ea, uint32_t len);
uint8_t *lc_at(uint32_t ea, uint32_t len);

/* Spec.isRam: recompiled code reads and writes these addresses in place. */
static inline bool is_ram(uint32_t ea) { return (ea ^ 0x80000000u) < MODEL_SIZE; }
static inline uint16_t rd16(const uint8_t *p) { return (uint16_t)(p[0] << 8 | p[1]); }
static inline uint32_t rd32(const uint8_t *p) { return (uint32_t)p[0] << 24 | p[1] << 16 | p[2] << 8 | p[3]; }
static inline void wr16(uint8_t *p, uint32_t v) { p[0] = (uint8_t)(v >> 8); p[1] = (uint8_t)v; }
static inline void wr32(uint8_t *p, uint32_t v) { p[0] = (uint8_t)(v >> 24); p[1] = (uint8_t)(v >> 16); p[2] = (uint8_t)(v >> 8); p[3] = (uint8_t)v; }
/* Main RAM by cached address, for host code that knows the address is RAM. */
static inline uint32_t ram32(uint32_t a) { return rd32(guest_mem + a); }
static inline void set_ram32(uint32_t a, uint32_t v) { wr32(guest_mem + a, v); }

/* ---------------------------------------------------------------- devices */

/* Processor interface interrupt causes (bits of INTSR). */
enum { IRQ_ERROR, IRQ_RSW, IRQ_DI, IRQ_SI, IRQ_EXI, IRQ_AI, IRQ_DSP, IRQ_MEM, IRQ_VI,
       IRQ_PE_TOKEN, IRQ_PE_FINISH, IRQ_CP, IRQ_DEBUG, IRQ_HSP };
void pi_irq(int cause, bool level);

/* Each device reads and writes registers of its natural width; mem.c splits and joins
 * other access sizes. */
uint32_t pi_read(uint32_t off);            void pi_write(uint32_t off, uint32_t v);
uint32_t vi_read(uint32_t off);            void vi_write(uint32_t off, uint32_t v);   /* 16 bit */
uint32_t mi_read(uint32_t off);            void mi_write(uint32_t off, uint32_t v);   /* 16 bit */
uint32_t dsp_read(uint32_t off);           void dsp_write(uint32_t off, uint32_t v);  /* 16 bit */
uint32_t di_read(uint32_t off);            void di_write(uint32_t off, uint32_t v);
uint32_t si_read(uint32_t off);            void si_write(uint32_t off, uint32_t v);
uint32_t exi_read(uint32_t off);           void exi_write(uint32_t off, uint32_t v);
uint32_t ai_read(uint32_t off);            void ai_write(uint32_t off, uint32_t v);
uint32_t cp_read(uint32_t off);            void cp_write(uint32_t off, uint32_t v);   /* 16 bit */
uint32_t pe_read(uint32_t off);            void pe_write(uint32_t off, uint32_t v);   /* 16 bit */
void wgp_write(int size, uint64_t v);      /* the write-gather pipe at 0xCC008000 */

void pi_init(void); void vi_init(void); void di_init(void); void si_init(void);
void exi_init(void); void dsp_init(void); void ai_init(void); void gx_init(void);

/* A program that a game runs on the DSP. The host answers its mailbox protocol. */
struct dsp_program { const char *name; void (*start)(void); void (*mail)(uint32_t m); };
extern const struct dsp_program dsp_zelda;                                  /* zelda.c */
extern const struct dsp_program dsp_ax;                                     /* ax.c */
void dsp_rom(void);                                                         /* back to the boot ROM */
void dsp_mail(uint32_t value, bool irq);                                    /* mail to the CPU */

void audio_init(bool device, double volume, const char *wav_path);
void audio_push(const uint8_t *samples, uint32_t frames, uint32_t rate);
void audio_finish(void);
extern uint32_t pi_fifo_base, pi_fifo_end, pi_fifo_wp;     /* physical addresses */

/* exi.c and card.c */
uint8_t *exi_sram(void);                   /* the 64 bytes of settings */
void exi_interrupt(int channel);
/* Open the memory card image for slot A, or create it. */
bool card_open(const char *path);
bool card_present(void);
void card_select(bool selected);
uint8_t card_byte(bool write, uint8_t out);

/* A controller as the game reads it. Buttons use the bit layout of the poll answer:
 * 0x1000 Start, 0x0800 Y, 0x0400 X, 0x0200 B, 0x0100 A, 0x0040 L, 0x0020 R, 0x0010 Z,
 * 0x0008 up, 0x0004 down, 0x0002 right, 0x0001 left. Sticks rest at 0x80. */
struct pad { bool connected, rumble; uint16_t buttons; uint8_t sx, sy, cx, cy, lt, rt; };
extern struct pad pads[4];
void input_update(void);                   /* input.c: refresh pads[] */

/* ---------------------------------------------------------------- disc.c */

bool disc_open(const char *path);
void disc_read(uint64_t off, uint8_t *dst, uint32_t len);
/* Do what the IPL and the apploader do, except for loading the DOL: load the file
 * system table and fill in low memory and the registers. */
void disc_boot(void);

/* ---------------------------------------------------------------- log.c */

enum { LOG_CPU, LOG_MMIO, LOG_PI, LOG_VI, LOG_DI, LOG_SI, LOG_EXI, LOG_DSP, LOG_AI, LOG_GX, LOG_OS, LOG_N };
extern unsigned log_mask;
void log_init(void);
void logf_(int cat, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
#define LOG(cat, ...) do { if (log_mask & (1u << (cat))) logf_(cat, __VA_ARGS__); } while (0)
/* Print a warning the first `limit` times this call site is reached. */
#define WARN_N(limit, ...) do { static int n_; if (n_ < (limit)) { n_++; fprintf(stderr, "warn: " __VA_ARGS__); } } while (0)
const char *sym_name(uint32_t pc);         /* "name+off" from the symbol table, or "" */
void sym_init(const char *text, size_t size);
/* Format a guest printf call: the format string at `fmt`, arguments from GPR `first`. */
void guest_printf(char *out, size_t cap, uint32_t fmt, int first);

#endif
