#!/usr/bin/env python3
"""Extract the boot DOL (main.dol) from a GameCube disc image (.iso/.gcm or .ciso)."""
import struct
import sys


class Disc:
    def __init__(self, path):
        self.f = open(path, "rb")
        head = self.f.read(0x8000)
        self.ciso = head[:4] == b"CISO"
        if self.ciso:
            self.bs = struct.unpack_from("<I", head, 4)[0]
            self.map = {}
            n = 0
            for i, present in enumerate(head[8:0x8000]):
                if present:
                    self.map[i] = n
                    n += 1

    def read(self, off, size):
        if not self.ciso:
            self.f.seek(off)
            return self.f.read(size)
        out = bytearray()
        while size > 0:
            blk, inner = divmod(off, self.bs)
            take = min(size, self.bs - inner)
            if blk in self.map:
                self.f.seek(0x8000 + self.map[blk] * self.bs + inner)
                out += self.f.read(take)
            else:
                out += bytes(take)
            off += take
            size -= take
        return bytes(out)


def dol_size(h):
    offs = struct.unpack_from(">18I", h, 0)
    sizes = struct.unpack_from(">18I", h, 0x90)
    return max(o + s for o, s in zip(offs, sizes) if s)


def main():
    if len(sys.argv) != 3:
        sys.exit("usage: ciso_dol.py DISC OUT.dol")
    d = Disc(sys.argv[1])
    game_id = d.read(0, 6).decode("ascii", "replace")
    dol_off = struct.unpack(">I", d.read(0x420, 4))[0]
    h = d.read(dol_off, 0x100)
    dol = d.read(dol_off, dol_size(h))
    open(sys.argv[2], "wb").write(dol)
    print(f"{game_id}: main.dol at {dol_off:#x}, {len(dol)} bytes")


if __name__ == "__main__":
    main()
