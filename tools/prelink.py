#!/usr/bin/env python3
"""prelink.py DISC OUTDIR: build the image that recomp translates from a disc.

A game keeps code outside its boot DOL in two places. Relocatable modules (REL files)
are loaded to heap addresses and linked by OSLink at run time. The exception vectors
are copied from a template in the DOL to low memory at boot. A static recompiler needs
all code at known addresses, so this tool does both jobs ahead of time:

  * Every REL on the disc, loose or inside a RARC archive, gets a fixed address above
    the 24 MiB of console RAM. Its relocations are applied there.
  * The vector code that the OS will copy to 0x80000100.. is placed there from the start.
  * The OS functions that link and unlink a module get a trap as their first
    instruction. The host performs them: it activates the copy at the fixed address
    (see runtime/host/rel.c). The tool finds the functions by what they do, so a disc
    needs no symbol map.

Outputs in OUTDIR:
  game.dol     the boot DOL plus three sections: vectors, module text, module data
  modules.bin  what the host needs to activate a module (little-endian, see write_table)
  symbols.txt  "address size name" for the DOL and the modules, from the disc's maps
"""
import os
import re
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ciso_dol import Disc, dol_size  # noqa: E402

MODULE_BASE = 0x81800000   # first address after console RAM
MODULE_END = 0x84000000    # end of directly addressed memory (Spec.isRam)
VECTOR_BASE = 0x80000100
VECTORS = [0x100, 0x200, 0x300, 0x400, 0x500, 0x600, 0x700, 0x800, 0x900, 0xC00, 0xD00,
           0xF00, 0x1300, 0x1400, 0x1700]
TRAP = 0x0FE00000          # twi 31, r0, 0: the model hands it to the environment
HOOK_LINK, HOOK_UNLINK = 1, 3
# Functions whose calls the host prints (GC_LOG=os). The host then performs the
# instruction that the trap replaced, so the function still runs.
PROBES = {"OSReport": 4, "OSReport_Error": 4, "OSReport_Warning": 4, "OSReport_FatalError": 4,
          "OSReport_System": 4, "OSPanic": 5}


def be32(b, o):
    return struct.unpack_from(">I", b, o)[0]


def align(x, a):
    return (x + a - 1) & ~(a - 1)


# ---------------------------------------------------------------- disc files

def disc_files(disc):
    """Yield (path, offset, size) for every file in the disc's file system table."""
    fst_off, fst_size = struct.unpack(">II", disc.read(0x424, 8))
    fst = disc.read(fst_off, fst_size)
    n = be32(fst, 8)
    names = fst[n * 12:]

    def name(o):
        return names[o:names.index(b"\0", o)].decode("latin1")

    path, ends = [], []
    for i in range(1, n):
        while ends and i >= ends[-1]:
            ends.pop()
            path.pop()
        w0, a, b = struct.unpack_from(">III", fst, i * 12)
        if w0 >> 24:
            path.append(name(w0 & 0xFFFFFF))
            ends.append(b)
        else:
            yield "/".join(path + [name(w0 & 0xFFFFFF)]), a, b


def yaz0(d):
    """Decompress a Yaz0 stream. Other data passes through."""
    if d[:4] != b"Yaz0":
        return d
    n = be32(d, 4)
    out = bytearray()
    i = 16
    while len(out) < n:
        code = d[i]
        i += 1
        for _ in range(8):
            if len(out) >= n:
                break
            if code & 0x80:
                out.append(d[i])
                i += 1
            else:
                b1, b2 = d[i], d[i + 1]
                i += 2
                dist = ((b1 & 0xF) << 8 | b2) + 1
                cnt = b1 >> 4
                if cnt == 0:
                    cnt = d[i] + 0x12
                    i += 1
                else:
                    cnt += 2
                start = len(out) - dist
                if dist >= cnt:
                    out += out[start:start + cnt]
                else:
                    for k in range(cnt):
                        out.append(out[start + k])
            code <<= 1
    return bytes(out)


def rarc_files(d):
    """Yield (name, bytes) for every file in a RARC archive."""
    if d[:4] != b"RARC":
        return
    data_base = 0x20 + be32(d, 0x0C)
    n_entries = be32(d, 0x28)
    entries = 0x20 + be32(d, 0x2C)
    strings = 0x20 + be32(d, 0x34)
    for i in range(n_entries):
        e = entries + 20 * i
        attr = be32(d, e + 4)
        if (attr >> 24) & 2:        # directory
            continue
        o = strings + (attr & 0xFFFFFF)
        nm = d[o:d.index(b"\0", o)].decode("latin1")
        off, size = be32(d, e + 8), be32(d, e + 12)
        yield nm, d[data_base + off:data_base + off + size]


# ---------------------------------------------------------------- modules

class Module:
    def __init__(self, name, d):
        self.name, self.d = name, d
        self.id = be32(d, 0)
        self.nsec = be32(d, 0x0C)
        self.sec_off = be32(d, 0x10)
        self.version = be32(d, 0x1C)
        self.bss_size = be32(d, 0x20)
        self.imp_off, self.imp_size = be32(d, 0x28), be32(d, 0x2C)
        self.entry_sec = d[0x30:0x33]
        self.entry_off = struct.unpack_from(">III", d, 0x34)
        self.align = be32(d, 0x40) if self.version >= 2 else 32
        self.bss_align = be32(d, 0x44) if self.version >= 2 else 32
        self.align = min(max(self.align, 4), 32)
        self.bss_align = min(max(self.bss_align, 4), 32)
        # (file offset, size, executable, bss) for each section
        self.secs = []
        for i in range(self.nsec):
            off, size = struct.unpack_from(">II", d, self.sec_off + 8 * i)
            self.secs.append((off & ~3, size, bool(off & 1), (off & ~3) == 0 and size != 0))
        self.addr = [0] * self.nsec

    def entry(self, k):
        """Absolute address of prolog (0), epilog (1), or unresolved (2)."""
        sec = self.entry_sec[k]
        return self.addr[sec] + self.entry_off[k] if sec and self.addr[sec] else 0


class Region:
    """A growing run of bytes at a guest address."""

    def __init__(self, base):
        self.base, self.buf = base, bytearray()

    def end(self):
        return self.base + len(self.buf)

    def place(self, data, congruent, modulus):
        """Append data at the next address that equals `congruent` modulo `modulus`."""
        pad = (congruent - self.end()) % modulus
        self.buf += bytes(pad)
        addr = self.end()
        self.buf += data
        return addr


def layout(mods):
    """Give every section an address: all text, then all data, then all bss."""
    text = Region(MODULE_BASE)
    for m in mods:
        for i, (off, size, ex, bss) in enumerate(m.secs):
            if size and ex and not bss:
                m.addr[i] = text.place(m.d[off:off + size], off, m.align)
    text.buf += bytes(-len(text.buf) % 32)
    data = Region(text.end())
    for m in mods:
        for i, (off, size, ex, bss) in enumerate(m.secs):
            if size and not ex and not bss:
                m.addr[i] = data.place(m.d[off:off + size], off, m.align)
    data.buf += bytes(-len(data.buf) % 32)
    top = data.end()
    for m in mods:
        for i, (off, size, ex, bss) in enumerate(m.secs):
            if bss:
                m.addr[i] = align(top, m.bss_align)
                top = m.addr[i] + size
    if top > MODULE_END:
        sys.exit(f"modules need {top - MODULE_BASE:#x} bytes, more than the model's memory")
    return text, data, top


def relocate(m, by_id, regions):
    """Apply the module's relocations in place (the job of OSLink's Relocate)."""
    def patch(addr, mask, value, size=4):
        for r in regions:
            if r.base <= addr and addr + size <= r.end():
                o = addr - r.base
                if size == 2:
                    struct.pack_into(">H", r.buf, o, value & 0xFFFF)
                else:
                    old = be32(r.buf, o)
                    struct.pack_into(">I", r.buf, o, (old & ~mask | value & mask) & 0xFFFFFFFF)
                return
        raise ValueError(f"{m.name}: relocation target {addr:#x} outside the image")

    missing = set()
    for k in range(m.imp_size // 8):
        target_id, r = struct.unpack_from(">II", m.d, m.imp_off + 8 * k)
        target = by_id.get(target_id) if target_id else None
        if target_id and target is None:
            missing.add(target_id)
            continue
        p, live = 0, False
        while True:
            delta, typ, sec, addend = struct.unpack_from(">HBBI", m.d, r)
            r += 8
            if typ == 203:              # R_DOLPHIN_END
                break
            p += delta
            if typ == 202:              # R_DOLPHIN_SECTION
                live = m.addr[sec] != 0 and not m.secs[sec][3]
                p = m.addr[sec]
                continue
            if typ in (0, 201) or not live:
                continue
            x = (target.addr[sec] if target else 0) + addend
            if typ == 1:
                patch(p, 0xFFFFFFFF, x)
            elif typ == 2:
                patch(p, 0x03FFFFFC, x)
            elif typ in (3, 4):
                patch(p, 0, x, 2)
            elif typ == 5:
                patch(p, 0, x >> 16, 2)
            elif typ == 6:
                patch(p, 0, (x >> 16) + (x >> 15 & 1), 2)
            elif typ in (7, 8, 9):
                patch(p, 0x0000FFFC, x)
            elif typ == 10:
                patch(p, 0x03FFFFFC, x - p)
            elif typ in (11, 12, 13):
                patch(p, 0x0000FFFC, x - p)
            else:
                raise ValueError(f"{m.name}: relocation type {typ}")
    return missing


# ---------------------------------------------------------------- the boot DOL

class Dol:
    def __init__(self, d):
        self.d = bytearray(d)

    def slots(self):
        return [(be32(self.d, 4 * i), be32(self.d, 0x48 + 4 * i), be32(self.d, 0x90 + 4 * i))
                for i in range(18)]

    def offset(self, addr):
        for off, a, size in self.slots():
            if size and a <= addr < a + size:
                return off + addr - a
        return None

    def find(self, words):
        """Address of the first place in a text section that holds these words."""
        pat = b"".join(struct.pack(">I", w) for w in words)
        for off, a, size in self.slots()[:7]:
            k = self.d.find(pat, off, off + size)
            while k >= 0 and (k - off) % 4:
                k = self.d.find(pat, k + 1, off + size)
            if k >= 0:
                return a + k - off
        return None

    def add(self, text, addr, data):
        if not data:
            return
        data = bytes(data) + bytes(-len(data) % 32)
        for i in (range(7) if text else range(7, 18)):
            if be32(self.d, 0x90 + 4 * i) == 0:
                self.d += bytes(-len(self.d) % 32)
                struct.pack_into(">I", self.d, 4 * i, len(self.d))
                struct.pack_into(">I", self.d, 0x48 + 4 * i, addr)
                struct.pack_into(">I", self.d, 0x90 + 4 * i, len(data))
                self.d += data
                return
        sys.exit("no free DOL section slot")


def function_start(dol, off, o):
    """File offset of the start of the function around offset o, or None for a function
    that does not save the link register."""
    for k in range(o, max(o - 0x2000, off) - 4, -4):
        w = be32(dol.d, k)
        if w == 0x4E800020:                  # blr: the function before this one ended
            return None
        if w == 0x7C0802A6:                  # mflr r0, alone or after "stwu r1, -N(r1)"
            return k - 4 if k > off and be32(dol.d, k - 4) >> 16 == 0x9421 else k
    return None


def link_functions(dol):
    """Addresses of the OS functions that link a module, and of the one that unlinks.

    The OS keeps the linked modules in a queue with its head and tail at 0x800030C8 and
    0x800030CC. Only three kinds of function store there: the link function, OSUnlink,
    and the initialization, which saves no link register. The link function comes
    first in the OS library. Returns None if the code does not have this shape."""
    starts = set()
    for off, addr, size in dol.slots()[:7]:
        base, ptr = {}, {}                   # register -> offset where it got 0x80000000 / the queue address
        for o in range(off, off + size, 4):
            w = be32(dol.d, o)
            op, rt, ra, imm = w >> 26, w >> 21 & 31, w >> 16 & 31, w & 0xFFFF
            store = False
            if op == 15 and ra == 0 and imm == 0x8000:
                base[rt] = o
            elif op == 14 and imm == 0x30C8 and o - base.get(ra, -0x1000) < 0x100:
                ptr[rt] = o
            elif op == 36:                   # stw
                store = (imm in (0x30C8, 0x30CC) and o - base.get(ra, -0x1000) < 0x100) or \
                        (imm in (0, 4) and o - ptr.get(ra, -0x1000) < 0x100)
            if store:
                k = function_start(dol, off, o)
                if k is not None:
                    starts.add(addr + k - off)
    starts = sorted(starts)
    return (starts[:-1], starts[-1]) if len(starts) >= 2 else None


def vector_section(dol):
    """The code the OS copies to the exception vectors, as it is once OSInit is done.

    The template starts `mtsprg0 r4; lwz r4, 0xC0(0)` and ends at its second rfi. The OS
    sets the exception number in its `li r3, N`. The system call vector then gets its
    own short handler (`mfspr r9, HID0; ori r10, r9, 8; ... rfi`)."""
    RFI = 0x4C000064
    start = dol.find([0x7C9043A6, 0x808000C0])
    if start is None:
        return None
    o = dol.offset(start)
    words = []
    while len(words) < 64 and words.count(RFI) < 2:
        words.append(be32(dol.d, o + 4 * len(words)))
    if words.count(RFI) != 2 or 0x38600000 not in words:
        return None
    li = words.index(0x38600000)
    buf = bytearray(VECTORS[-1] + 4 * len(words) - 0x100)
    for n, v in enumerate(VECTORS):
        for k, w in enumerate(words):
            struct.pack_into(">I", buf, v - 0x100 + 4 * k, w | n if k == li else w)
    sc = dol.find([0x7D30FAA6, 0x612A0008, 0x7D50FBA6])
    if sc is not None:
        o = dol.offset(sc)
        k = 0
        while True:
            w = be32(dol.d, o + 4 * k)
            struct.pack_into(">I", buf, 0xC00 - 0x100 + 4 * k, w)
            k += 1
            if w == RFI or k >= 16:
                break
    return buf


# ---------------------------------------------------------------- symbols

MAP_LINE = re.compile(r"\s+[0-9a-f]{8} ([0-9a-f]{6}) ([0-9a-f]{8})\s+\d+ (\S+)")


def map_sections(text):
    """Parse a CodeWarrior link map into [(section name, [(address, size, name)])]."""
    out = []
    for line in text.splitlines():
        if line.endswith("section layout"):
            out.append((line.split()[0], []))
            continue
        m = MAP_LINE.match(line)
        if m and out and not m.group(3).startswith("."):
            out[-1][1].append((int(m.group(2), 16), int(m.group(1), 16), m.group(3)))
    return out


def module_symbols(m, text):
    """Map sections name the module's non-empty sections in order."""
    secs = map_sections(text)
    live = [i for i, s in enumerate(m.secs) if s[1]]
    if len(secs) != len(live):
        return []
    return [(m.addr[i] + a, size, f"{name}@{m.name}")
            for i, (_, syms) in zip(live, secs) for a, size, name in syms]


# ---------------------------------------------------------------- output

def write_table(path, hooks, vec_size, text, data, mods):
    """modules.bin, all fields 32-bit little-endian:
         "GCPL", 1, vector size, text base, text size, data base, data size,
         hook count, module count,
         hooks: (address, kind, replaced instruction)
                kind 1 OSLink, 2 OSLinkFixed, 3 OSUnlink, 4 printf, 5 panic
         modules: id, section count, prolog, epilog, unresolved (addresses),
                  prolog, epilog, unresolved (as in the file), name (32 bytes),
                  sections: (address, size, flags, offset word as in the file)
                            flags 1 executable, 2 bss"""
    out = bytearray(b"GCPL")
    out += struct.pack("<8I", 1, vec_size, text.base, len(text.buf), data.base, len(data.buf),
                       len(hooks), len(mods))
    for hook in hooks:
        out += struct.pack("<III", *hook)
    for m in mods:
        out += struct.pack("<8I", m.id, m.nsec, m.entry(0), m.entry(1), m.entry(2), *m.entry_off)
        out += m.name.encode("latin1")[:31].ljust(32, b"\0")
        for i, (off, size, ex, bss) in enumerate(m.secs):
            out += struct.pack("<IIII", m.addr[i], size, int(ex) | int(bss) << 1,
                               be32(m.d, m.sec_off + 8 * i))
    open(path, "wb").write(out)


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: prelink.py DISC OUTDIR")
    disc, out = Disc(sys.argv[1]), sys.argv[2]
    os.makedirs(out, exist_ok=True)
    dol_off = be32(disc.read(0x420, 4), 0)
    dol = Dol(disc.read(dol_off, dol_size(disc.read(dol_off, 0x100))))

    files = {p: (o, n) for p, o, n in disc_files(disc)}
    read = lambda p: disc.read(*files[p])  # noqa: E731
    maps = {os.path.basename(p)[:-4].lower(): p for p in files if p.lower().endswith(".map")}

    # Modules: loose .rel files and .rel files inside RARC archives.
    found = []
    for p in sorted(files):
        low = p.lower()
        if low.endswith(".rel"):
            found.append((os.path.basename(p), yaz0(read(p))))
        elif low.endswith(".arc"):
            d = yaz0(read(p)) if files[p][1] < (64 << 20) else b""
            if d[:4] == b"RARC" and b".rel\0" in d.lower():
                found += [(n, yaz0(x)) for n, x in rarc_files(d) if n.lower().endswith(".rel")]
    by_id = {}
    for name, d in found:
        m = Module(name[:-4], d)
        old = by_id.get(m.id)
        if old is not None and old.d != m.d:
            sys.exit(f"modules {old.name} and {m.name} share id {m.id}")
        by_id[m.id] = m
    mods = [by_id[k] for k in sorted(by_id)]

    text, data, top = layout(mods)
    missing = set()
    for m in mods:
        missing |= relocate(m, by_id, [text, data])
    if missing:
        print(f"warning: imports from modules that are not on the disc: {sorted(missing)}")

    # Symbols from the disc's link maps, if it has them. A map that is not a module's
    # belongs to the boot DOL if its symbols are in the DOL's sections.
    symbols = []
    names = {m.name.lower() for m in mods}
    for key in sorted(maps):
        if key in names:
            continue
        syms = [x for _, part in map_sections(read(maps[key]).decode("latin1")) for x in part]
        inside = sum(dol.offset(addr) is not None for addr, _, _ in syms)
        if syms and inside * 10 >= len(syms) * 9:
            symbols += syms
    hooks = []
    known = {name: addr for addr, _, name in symbols}

    def hook(addr, kind):
        o = dol.offset(addr)
        hooks.append((addr, kind, be32(dol.d, o)))
        struct.pack_into(">I", dol.d, o, TRAP)

    if mods:
        funcs = link_functions(dol)
        if funcs is None:
            sys.exit("the disc has modules, but the boot DOL has no code that links a module")
        links, unlink = funcs
        named = [known.get(n) for n in ("Link", "OSUnlink")]
        if all(named) and (named[0] not in links or named[1] != unlink):
            print(f"warning: the map puts Link and OSUnlink at {named[0]:#x} and {named[1]:#x}; "
                  f"the code search found {[hex(a) for a in links]} and {unlink:#x}")
        for addr in links:
            hook(addr, HOOK_LINK)
        hook(unlink, HOOK_UNLINK)
    for name, kind in PROBES.items():
        if name in known:
            hook(known[name], kind)
    for m in mods:
        if m.name.lower() in maps:
            symbols += module_symbols(m, read(maps[m.name.lower()]).decode("latin1"))

    vec = vector_section(dol)
    if vec is None:
        print("warning: exception vector template not found; the image has no vector code")
    dol.add(True, VECTOR_BASE, vec or b"")
    dol.add(True, text.base, text.buf)
    dol.add(False, data.base, data.buf)

    open(os.path.join(out, "game.dol"), "wb").write(dol.d)
    write_table(os.path.join(out, "modules.bin"), hooks, len(vec or b""), text, data, mods)
    with open(os.path.join(out, "symbols.txt"), "w") as f:
        for addr, size, name in sorted(set(symbols)):
            f.write(f"{addr:08x} {size:x} {name}\n")
    print(f"{len(mods)} modules: text {len(text.buf):#x} at {text.base:#x}, data {len(data.buf):#x} "
          f"at {data.base:#x}, bss to {top:#x}; {len(symbols)} symbols; "
          f"{len(hooks)} hooks; vectors {'found' if vec else 'missing'}")


if __name__ == "__main__":
    main()
