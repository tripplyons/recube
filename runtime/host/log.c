/* Logging, the symbol table, and guest printf formatting. */
#include "host.h"

#include <stdarg.h>
#include <stdlib.h>
#include <string.h>

unsigned log_mask;
static const char *const cat_name[LOG_N] = { "cpu", "mmio", "pi", "vi", "di", "si", "exi", "dsp", "ai", "gx", "os" };

/* GC_LOG is a comma-separated list of categories, or "all". */
void log_init(void) {
    const char *e = getenv("GC_LOG");
    if (!e) return;
    if (strstr(e, "all")) log_mask = ~0u & ~(1u << LOG_MMIO);
    for (int i = 0; i < LOG_N; i++) {
        const char *p = strstr(e, cat_name[i]);
        if (p) log_mask |= 1u << i;
    }
}

void logf_(int cat, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    fprintf(stderr, "[%s] ", cat_name[cat]);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
}

/* ---------------------------------------------------------------- symbols */

struct sym { uint32_t addr, size; const char *name; uint32_t len; };
static struct sym *syms;
static size_t nsyms;

/* Lines of "address size name", sorted by address (tools/prelink.py). */
void sym_init(const char *text, size_t size) {
    size_t cap = 0;
    const char *p = text, *end = text + size;
    while (p < end) {
        const char *nl = memchr(p, '\n', (size_t)(end - p));
        if (!nl) break;
        char *q;
        uint32_t addr = (uint32_t)strtoul(p, &q, 16), sz = (uint32_t)strtoul(q, &q, 16);
        while (q < nl && *q == ' ') q++;
        if (nsyms == cap) { cap = cap ? cap * 2 : 4096; syms = realloc(syms, cap * sizeof *syms); }
        syms[nsyms++] = (struct sym){ addr, sz, q, (uint32_t)(nl - q) };
        p = nl + 1;
    }
}

const char *sym_name(uint32_t pc) {
    static char buf[4][160];
    static int turn;
    char *out = buf[turn++ & 3];
    out[0] = 0;
    size_t lo = 0, hi = nsyms;
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (syms[mid].addr <= pc) lo = mid + 1; else hi = mid;
    }
    /* Prefer the nearest symbol that covers the address. */
    for (size_t k = lo, tries = 0; k-- > 0 && tries < 8; tries++) {
        const struct sym *s = &syms[k];
        if (pc - s->addr < (s->size ? s->size : 4)) {
            if (pc == s->addr) snprintf(out, 160, "%.*s", (int)s->len, s->name);
            else snprintf(out, 160, "%.*s+0x%x", (int)s->len, s->name, pc - s->addr);
            break;
        }
    }
    return out;
}

/* ---------------------------------------------------------------- guest printf */

static const char *guest_str(uint32_t a) {
    static char buf[512];
    size_t n = 0;
    while (n < sizeof buf - 1 && ram_at(a + (uint32_t)n, 1) && guest_mem[a + n]) { buf[n] = (char)guest_mem[a + n]; n++; }
    buf[n] = 0;
    return buf;
}

/* The arguments of a variadic call at function entry (EABI): integers in r3-r10, doubles
 * in f1-f8, the rest in the caller's frame from 8(r1). */
struct vargs { int gpr, fpr; uint32_t stack; };

static uint32_t arg32(struct vargs *v) {
    if (v->gpr <= 10) return guest_ctx[v->gpr++];
    uint32_t x = (uint32_t)mem_read(v->stack, 4);
    v->stack += 4;
    return x;
}
static uint64_t arg64(struct vargs *v) {
    if (v->gpr <= 10) {
        if (!(v->gpr & 1)) v->gpr++;       /* pairs start at an odd register */
        if (v->gpr <= 9) { uint64_t x = (uint64_t)guest_ctx[v->gpr] << 32 | guest_ctx[v->gpr + 1]; v->gpr += 2; return x; }
        v->gpr = 11;
    }
    v->stack = (v->stack + 7) & ~7u;
    uint64_t x = mem_read(v->stack, 8);
    v->stack += 8;
    return x;
}
static double argf(struct vargs *v) {
    uint64_t bits;
    if (v->fpr <= 8) { bits = (uint64_t)guest_ctx[FPR0 + 2 * v->fpr + 1] << 32 | guest_ctx[FPR0 + 2 * v->fpr]; v->fpr++; }
    else { v->stack = (v->stack + 7) & ~7u; bits = mem_read(v->stack, 8); v->stack += 8; }
    double d;
    memcpy(&d, &bits, 8);
    return d;
}

void guest_printf(char *out, size_t cap, uint32_t fmt_addr, int first) {
    char fmt[512];
    snprintf(fmt, sizeof fmt, "%s", guest_str(fmt_addr));
    struct vargs v = { first, 1, guest_ctx[1] + 8 };
    size_t n = 0;
    out[0] = 0;
    for (const char *p = fmt; *p && n + 1 < cap; ) {
        if (*p != '%') { out[n++] = *p++; out[n] = 0; continue; }
        char spec[40];
        size_t k = 0;
        spec[k++] = *p++;
        while (*p && strchr("-+ #0123456789.", *p) && k < 30) spec[k++] = *p++;
        if (*p == '*') { k += (size_t)snprintf(spec + k, 12, "%d", (int)arg32(&v)); p++; }
        bool wide = false;
        while (*p == 'l' || *p == 'h' || *p == 'L') { if (p[0] == 'l' && p[1] == 'l') wide = true; p++; }
        char c = *p ? *p++ : 0;
        char piece[600];
        piece[0] = 0;
        switch (c) {
        case 'd': case 'i': case 'u': case 'x': case 'X': case 'o': case 'c':
            if (wide) { spec[k++] = 'l'; spec[k++] = 'l'; spec[k++] = c; spec[k] = 0; snprintf(piece, sizeof piece, spec, (unsigned long long)arg64(&v)); }
            else { spec[k++] = c; spec[k] = 0; snprintf(piece, sizeof piece, spec, arg32(&v)); }
            break;
        case 'p': snprintf(piece, sizeof piece, "%08x", arg32(&v)); break;
        case 'f': case 'g': case 'e': case 'F': case 'G': case 'E':
            spec[k++] = c; spec[k] = 0; snprintf(piece, sizeof piece, spec, argf(&v)); break;
        case 's': spec[k++] = 's'; spec[k] = 0; snprintf(piece, sizeof piece, spec, guest_str(arg32(&v))); break;
        case '%': piece[0] = '%'; piece[1] = 0; break;
        default: spec[k++] = c; spec[k] = 0; snprintf(piece, sizeof piece, "%s", spec); break;
        }
        n += (size_t)snprintf(out + n, cap - n, "%s", piece);
        if (n >= cap) n = cap - 1;
    }
}
