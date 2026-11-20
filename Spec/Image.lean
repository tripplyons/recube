/-! Guest words, guest memory, and the executable image read from a DOL file. -/
namespace Spec

/-- A 32-bit guest word. -/
abbrev W := BitVec 32

/-- Guest memory: one byte for every 32-bit address. -/
abbrev Mem := W → BitVec 8

/-- PowerPC bits `a..b` of `w`. PowerPC numbers bit 0 as the most significant bit. -/
def fld (w : W) (a b : Nat) : Nat := (w.toNat >>> (31 - b)) % 2 ^ (b - a + 1)

namespace Mem
/-! Big-endian accesses. Addresses wrap modulo 2^32. -/
def read8 (m : Mem) (a : W) : BitVec 8 := m a
def read16 (m : Mem) (a : W) : BitVec 16 := m a ++ m (a + 1)
def read32 (m : Mem) (a : W) : W := m a ++ m (a + 1) ++ m (a + 2) ++ m (a + 3)
def write8 (m : Mem) (a : W) (v : BitVec 8) : Mem := fun x => if x = a then v else m x
def write16 (m : Mem) (a : W) (v : BitVec 16) : Mem :=
  write8 (write8 m a (v.extractLsb' 8 8)) (a + 1) (v.extractLsb' 0 8)
def write32 (m : Mem) (a : W) (v : W) : Mem :=
  write8 (write8 (write8 (write8 m a (v.extractLsb' 24 8)) (a + 1) (v.extractLsb' 16 8))
    (a + 2) (v.extractLsb' 8 8)) (a + 3) (v.extractLsb' 0 8)
def read64 (m : Mem) (a : W) : BitVec 64 := read32 m a ++ read32 m (a + 4)
def write64 (m : Mem) (a : W) (v : BitVec 64) : Mem :=
  write32 (write32 m a (v.extractLsb' 32 32)) (a + 4) (v.extractLsb' 0 32)
end Mem

/-- Directly addressed memory: 64 MiB at the cached address 0x80000000. The first
24 MiB are the console's main RAM. The runtime uses the rest for modules that it links
ahead of time at fixed addresses, so that their code is part of the image. A guest
access whose first byte lies elsewhere (the uncached mirror, the locked cache, hardware
registers) is not a memory operation in this model: the guest stops and asks its
environment to perform it. Bytes after the first are read from the flat memory even
when they cross the end. -/
def isRam (a : W) : Bool := (a ^^^ 0x80000000).toNat < 0x04000000

/-- Reverse the byte order of a word. -/
def bswap32 (v : W) : W :=
  v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8

/-- One loaded section. -/
structure Section where
  addr : W
  bytes : ByteArray

/-- The executable part of a program. Instructions are fetched from here, never from
guest memory, so the model assumes the program does not modify its own code. -/
structure Image where
  text : Array Section
  entry : W

def Section.byte? (s : Section) (a : W) : Option (BitVec 8) :=
  let off := (a - s.addr).toNat
  if h : off < s.bytes.size then some (BitVec.ofNat 8 s.bytes[off].toNat) else none

/-- The byte at `a` from the first text section that contains it. -/
def Image.byte? (img : Image) (a : W) : Option (BitVec 8) :=
  img.text.findSome? fun s => s.byte? a

/-- The big-endian instruction word at `pc`, if all four bytes are in text sections. -/
def Image.fetch (img : Image) (pc : W) : Option W := do
  let b0 ← img.byte? pc
  let b1 ← img.byte? (pc + 1)
  let b2 ← img.byte? (pc + 2)
  let b3 ← img.byte? (pc + 3)
  pure (b0 ++ b1 ++ b2 ++ b3)

namespace Dol

def be32 (b : ByteArray) (i : Nat) : Nat :=
  b[i]!.toNat * 2 ^ 24 + b[i + 1]!.toNat * 2 ^ 16 + b[i + 2]!.toNat * 2 ^ 8 + b[i + 3]!.toNat

/-- Parse a DOL file. Text sections are header slots 0-6. Fails if any of the 18
section slots points outside the file. -/
def parse (b : ByteArray) : Option Image := Id.run do
  if b.size < 0x100 then return none
  let mut text : Array Section := #[]
  for i in [0:18] do
    let off := be32 b (4 * i)
    let addr := be32 b (0x48 + 4 * i)
    let size := be32 b (0x90 + 4 * i)
    if size = 0 then continue
    if off + size > b.size then return none
    if i < 7 then text := text.push { addr := BitVec.ofNat 32 addr, bytes := b.extract off (off + size) }
  return some { text, entry := BitVec.ofNat 32 (be32 b 0xE0) }

end Dol
end Spec
