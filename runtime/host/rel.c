/* Module activation and the other hooks that tools/prelink.py put in the image.
 *
 * The prelinker gave every relocatable module a fixed address and linked it there, so
 * its code is part of the recompiled image. The game still loads each module file to
 * the heap and calls OSLink. The prelinker replaced the first instruction of the OS
 * functions that link and unlink a module with a trap, and this file does their work.
 * Each takes the module header in r3. A link brings the module's data at the fixed
 * address to its initial state and makes the header that the game loaded point there.
 * Differences from the console: a module's references to
 * another module are always resolved, even while the other module is not linked, and
 * the copy on the heap stays unrelocated. */
#include "host.h"

#include <stdlib.h>
#include <string.h>

struct hook { uint32_t addr, kind, word; };
struct section { uint32_t addr, size, flags, orig; };
struct module {
    uint32_t id, nsec, entry[3], orig_entry[3];
    char name[32];
    struct section sec[];
};
enum { SEC_EXEC = 1, SEC_BSS = 2 };
enum { HOOK_LINK = 1, HOOK_UNLINK = 3, HOOK_PRINTF = 4, HOOK_PANIC = 5 };

static const struct hook *hooks;
static const struct module **modules;
static uint32_t nhooks, nmodules, vec_size, data_base, data_size;
static uint8_t *data_image, *vec_image;

#define VECTOR_BASE 0x80000100u
#define MODULE_QUEUE 0x800030C8u   /* head, tail */
#define STRING_TABLE 0x800030D0u

void rel_init(const uint8_t *t, size_t size) {
    if (size < 36 || memcmp(t, "GCPL", 4)) return;
    const uint32_t *h = (const uint32_t *)(t + 4);
    vec_size = h[1]; data_base = h[4]; data_size = h[5]; nhooks = h[6]; nmodules = h[7];
    hooks = (const struct hook *)(h + 8);
    const uint8_t *p = (const uint8_t *)(hooks + nhooks);
    modules = calloc(nmodules ? nmodules : 1, sizeof *modules);
    for (uint32_t i = 0; i < nmodules; i++) {
        modules[i] = (const struct module *)p;
        p += sizeof(struct module) + modules[i]->nsec * sizeof(struct section);
    }
    /* The image is in guest memory now. Keep the parts that must not change or that
     * OSLink restores. */
    data_image = malloc(data_size ? data_size : 1);
    memcpy(data_image, guest_mem + data_base, data_size);
    vec_image = malloc(vec_size ? vec_size : 1);
    memcpy(vec_image, guest_mem + VECTOR_BASE, vec_size);
}

bool rel_vector_ok(uint32_t vector) {
    uint32_t off = vector - 0x100;
    if (off >= vec_size) return false;
    uint32_t len = vec_size - off < 0x98 ? vec_size - off : 0x98;
    return memcmp(guest_mem + RAM_BASE + vector, vec_image + off, len) == 0;
}

static const struct module *find_module(uint32_t id) {
    uint32_t lo = 0, hi = nmodules;         /* sorted by id */
    while (lo < hi) {
        uint32_t mid = (lo + hi) / 2;
        if (modules[mid]->id < id) lo = mid + 1; else hi = mid;
    }
    return lo < nmodules && modules[lo]->id == id ? modules[lo] : 0;
}

static const struct module *module_at(uint32_t a) {
    if (!ram_at(a, 0x4C)) { host_stop("module header outside memory"); return 0; }
    const struct module *m = find_module(ram32(a));
    if (!m) { fprintf(stderr, "module id %u at %08x is not in the image\n", ram32(a), a); host_stop("unknown module"); }
    return m;
}

static void do_link(uint32_t a) {
    const struct module *m = module_at(a);
    if (!m) return;
    uint32_t table = ram32(a + 0x10);
    if (table & 0x80000000u) { guest_ctx[3] = 0; return; }       /* linked already */
    table += a;
    for (uint32_t i = 0; i < m->nsec; i++) {
        const struct section *s = &m->sec[i];
        if (!s->addr) continue;
        if (s->flags & SEC_BSS) memset(guest_mem + s->addr, 0, s->size);
        else if (!(s->flags & SEC_EXEC)) memcpy(guest_mem + s->addr, data_image + (s->addr - data_base), s->size);
        set_ram32(table + 8 * i, s->addr | (s->flags & SEC_EXEC));
    }
    set_ram32(a + 0x10, table);
    set_ram32(a + 0x24, ram32(a + 0x24) + a);
    set_ram32(a + 0x28, ram32(a + 0x28) + a);
    if (ram32(STRING_TABLE)) set_ram32(a + 0x14, ram32(a + 0x14) + ram32(STRING_TABLE));
    for (int k = 0; k < 3; k++) set_ram32(a + 0x34 + 4 * (uint32_t)k, m->entry[k]);
    uint32_t tail = ram32(MODULE_QUEUE + 4);
    set_ram32(a + 4, 0);
    set_ram32(a + 8, tail);
    if (tail) set_ram32(tail + 4, a); else set_ram32(MODULE_QUEUE, a);
    set_ram32(MODULE_QUEUE + 4, a);
    LOG(LOG_OS, "OSLink %s (id %u) at %08x, prolog %08x\n", m->name, m->id, a, m->entry[0]);
    guest_ctx[3] = 1;
}

static void do_unlink(uint32_t a) {
    const struct module *m = module_at(a);
    if (!m) return;
    uint32_t table = ram32(a + 0x10);
    if (!(table & 0x80000000u)) { guest_ctx[3] = 0; return; }    /* not linked */
    uint32_t next = ram32(a + 4), prev = ram32(a + 8);
    if (next) set_ram32(next + 8, prev); else set_ram32(MODULE_QUEUE + 4, prev);
    if (prev) set_ram32(prev + 4, next); else set_ram32(MODULE_QUEUE, next);
    for (uint32_t i = 0; i < m->nsec; i++) set_ram32(table + 8 * i, m->sec[i].orig);
    set_ram32(a + 0x10, table - a);
    set_ram32(a + 0x24, ram32(a + 0x24) - a);
    set_ram32(a + 0x28, ram32(a + 0x28) - a);
    if (ram32(STRING_TABLE)) set_ram32(a + 0x14, ram32(a + 0x14) - ram32(STRING_TABLE));
    for (int k = 0; k < 3; k++) set_ram32(a + 0x34 + 4 * (uint32_t)k, m->orig_entry[k]);
    LOG(LOG_OS, "OSUnlink %s (id %u) at %08x\n", m->name, m->id, a);
    guest_ctx[3] = 1;
}

bool rel_hook(uint32_t pc) {
    const struct hook *h = 0;
    for (uint32_t i = 0; i < nhooks; i++) if (hooks[i].addr == pc) h = &hooks[i];
    if (!h) return false;
    char text[1024];
    switch (h->kind) {
    case HOOK_LINK: do_link(guest_ctx[3]); guest_ctx[PC] = guest_ctx[LR] & ~3u; break;
    case HOOK_UNLINK: do_unlink(guest_ctx[3]); guest_ctx[PC] = guest_ctx[LR] & ~3u; break;
    case HOOK_PRINTF:
        if (log_mask & (1u << LOG_OS)) { guest_printf(text, sizeof text, guest_ctx[3], 4); fputs(text, stderr); }
        interp_exec(h->word);
        break;
    case HOOK_PANIC:
        guest_printf(text, sizeof text, guest_ctx[5], 6);
        fprintf(stderr, "OSPanic at %s:%u: %s\n", (const char *)ram_at(guest_ctx[3], 1), guest_ctx[4], text);
        interp_exec(h->word);
        break;
    default: return false;
    }
    return true;
}
