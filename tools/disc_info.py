#!/usr/bin/env python3
"""disc_info.py DISC: check that DISC is a GameCube disc image that recube can read.

Prints two lines in UTF-8, the game ID and the game's name from the disc header. For any
other file it prints the reason on standard error and exits with status 1."""
import os
import struct
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ciso_dol import Disc  # noqa: E402

GAMECUBE_MAGIC = 0xC2339F3D     # at 0x1C of the disc header
WII_MAGIC = 0x5D1C9EA3          # at 0x18
# Container formats that hold a disc but that recube does not read, by their first bytes.
OTHER = {b"\x01\xc0\x0b\xb1": "GCZ", b"RVZ\x01": "RVZ", b"WIA\x01": "WIA", b"WBFS": "WBFS",
         b"\xae\x0f\x38\xa2": "TGC"}


def main():
    if len(sys.argv) != 2:
        sys.exit("usage: disc_info.py DISC")
    path = sys.argv[1]
    try:
        disc = Disc(path)
        head = disc.read(0, 0x440)
    except OSError as e:
        sys.exit(f"{path}: {e.strerror}")
    with open(path, "rb") as f:
        first = f.read(4)
    if first in OTHER:
        sys.exit(f"This is a {OTHER[first]} file. Recube reads ISO (GCM) and CISO images only. "
                 "Dolphin can convert the file to ISO.")
    if len(head) < 0x440:
        sys.exit("The file is too short to be a disc image.")
    if struct.unpack_from(">I", head, 0x18)[0] == WII_MAGIC:
        sys.exit("This is a Wii disc. Recube reads GameCube discs only.")
    if struct.unpack_from(">I", head, 0x1C)[0] != GAMECUBE_MAGIC:
        sys.exit("This is not a GameCube disc image. Recube reads ISO (GCM) and CISO images.")
    if b"NKIT" in head[0x200:0x210]:
        sys.exit("This is an NKit image, which leaves out parts of the disc. "
                 "Recube needs a full ISO or a CISO image.")
    # A disc for Japan (region letter J) has its name in Shift JIS.
    name = head[0x20:0x420].split(b"\0")[0].decode("shift_jis" if head[3:4] == b"J" else "latin1", "replace")
    out = head[:6].decode("ascii", "replace") + "\n" + " ".join(name.split()) + "\n"
    sys.stdout.buffer.write(out.encode("utf-8"))


if __name__ == "__main__":
    main()
