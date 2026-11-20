#!/usr/bin/env python3
"""Convert a big-endian PowerPC ELF32 executable to a GameCube DOL file.

Allocated sections become DOL sections: executable ones are text, others data,
and SHT_NOBITS ones form the single bss range."""
import struct, sys

def main(src, dst):
    elf = open(src, 'rb').read()
    assert elf[:4] == b'\x7fELF' and elf[4] == 1 and elf[5] == 2, 'need ELF32 big-endian'
    entry, = struct.unpack_from('>I', elf, 0x18)
    shoff, = struct.unpack_from('>I', elf, 0x20)
    shentsize, shnum = struct.unpack_from('>HH', elf, 0x2E)
    text, data, bss = [], [], []
    for i in range(shnum):
        _, typ, flags, addr, off, size = struct.unpack_from('>IIIIII', elf, shoff + i * shentsize)
        if not flags & 2 or size == 0:          # SHF_ALLOC
            continue
        if typ == 8:                             # SHT_NOBITS
            bss.append((addr, size))
        elif flags & 4:                          # SHF_EXECINSTR
            text.append((addr, elf[off:off + size]))
        else:
            data.append((addr, elf[off:off + size]))
    assert len(text) <= 7 and len(data) <= 11, 'too many sections'
    body, pos = bytearray(), 0x100
    offs, addrs, sizes = [0] * 18, [0] * 18, [0] * 18
    for slot, (addr, blob) in [(i, s) for i, s in enumerate(text)] + [(7 + i, s) for i, s in enumerate(data)]:
        blob = blob + b'\0' * (-len(blob) % 32)
        offs[slot], addrs[slot], sizes[slot] = pos, addr, len(blob)
        body += blob
        pos += len(blob)
    lo = min((a for a, _ in bss), default=0)
    hi = max((a + s for a, s in bss), default=0)
    hdr = struct.pack('>18I18I18III I', *offs, *addrs, *sizes, lo, hi - lo, entry)
    hdr += b'\0' * (0x100 - len(hdr))
    open(dst, 'wb').write(hdr + body)

if __name__ == '__main__':
    main(*sys.argv[1:3])
