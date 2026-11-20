import Spec.Ppc.Float

/-! Execution of one Gekko instruction word, and of a whole image. -/
namespace Spec.Ppc
open Spec.Fp (D)

/-- Execute the instruction word `w` at `s.pc`, without the MSR[FP] check. -/
def execCore (w : W) (s : State) : State :=
  let op := fld w 0 5
  let d := reg (fld w 6 10)
  let a := reg (fld w 11 15)
  let b := reg (fld w 16 20)
  let rc := fld w 31 31 = 1
  let rA := s.gpr a
  let rB := s.gpr b
  let rS := s.gpr d
  let ra0 : W := if fld w 11 15 = 0 then 0 else rA
  let si := simm w
  let ui := uimm w
  let rec0 := fun (s : State) (r : W) => if rc then cr0 s r else s
  match op with
  | 3 => s.external                                                          -- twi
  | 4 => paired w s
  | 7 => (s.setGpr d (rA * si)).next                                         -- mulli
  | 8 => let r := addCarry (~~~rA) si true; ((s.setGpr d r.1).setCa r.2).next -- subfic
  | 10 => if fld w 10 10 = 1 then s.fault else (cmpUnsigned s (fld w 6 8) rA ui).next -- cmpli
  | 11 => if fld w 10 10 = 1 then s.fault else (cmpSigned s (fld w 6 8) rA si).next   -- cmpi
  | 12 => let r := addCarry rA si false; ((s.setGpr d r.1).setCa r.2).next   -- addic
  | 13 => let r := addCarry rA si false; (cr0 ((s.setGpr d r.1).setCa r.2) r.1).next -- addic.
  | 14 => (s.setGpr d (ra0 + si)).next                                       -- addi
  | 15 => (s.setGpr d (ra0 + (si <<< 16))).next                              -- addis
  | 16 =>                                                                    -- bc
    let (s', taken) := branchCond s (fld w 6 10) (fld w 11 15)
    let bd : W := (w.extractLsb' 2 14 ++ (0 : BitVec 2)).signExtend 32
    let s' := if rc then { s' with lr := s.pc + 4 } else s'
    if taken then { s' with pc := (if fld w 30 30 = 1 then 0 else s.pc) + bd } else s'.next
  | 17 => { s.next with status := 1 }                                        -- sc
  | 18 =>                                                                    -- b
    let li : W := (w.extractLsb' 2 24 ++ (0 : BitVec 2)).signExtend 32
    let s' := if rc then { s with lr := s.pc + 4 } else s
    { s' with pc := (if fld w 30 30 = 1 then 0 else s.pc) + li }
  | 19 =>
    let xo := fld w 21 30
    let cd := fld w 6 10
    let ca := crBit s.cr (fld w 11 15)
    let cb := crBit s.cr (fld w 16 20)
    let setBit := fun (v : Bool) => ({ s with cr := setCrBit s.cr cd v }).next
    match xo with
    | 0 =>                                                                   -- mcrf
      let v := (s.cr >>> (28 - 4 * fld w 11 13)) &&& 0xF
      ({ s with cr := setCrField s.cr (fld w 6 8) v }).next
    | 16 | 528 =>                                                            -- bclr, bcctr
      if xo = 528 ∧ fld w 6 10 &&& 4 = 0 then s.fault else
      let target := (if xo = 16 then s.lr else s.ctr) &&& ~~~3
      let (s', taken) := branchCond s (fld w 6 10) (fld w 11 15)
      let s' := if rc then { s' with lr := s.pc + 4 } else s'
      if taken then { s' with pc := target } else s'.next
    | 33 => setBit (!(ca || cb))                                             -- crnor
    | 50 =>                                                                  -- rfi
      let m : W := 0x87C0FF73
      { s with msr := ((s.msr &&& ~~~m) ||| (s.spr 27 &&& m)) &&& ~~~0x00040000,
               pc := s.spr 26 &&& ~~~3 }
    | 129 => setBit (ca && !cb)                                              -- crandc
    | 150 => s.next                                                          -- isync
    | 193 => setBit (ca != cb)                                               -- crxor
    | 225 => setBit (!(ca && cb))                                            -- crnand
    | 257 => setBit (ca && cb)                                               -- crand
    | 289 => setBit (ca == cb)                                               -- creqv
    | 417 => setBit (ca || !cb)                                              -- crorc
    | 449 => setBit (ca || cb)                                               -- cror
    | _ => s.fault
  | 20 =>                                                                    -- rlwimi
    let m := mask (fld w 21 25) (fld w 26 30)
    let r := (rS.rotateLeft (fld w 16 20) &&& m) ||| (rA &&& ~~~m)
    (rec0 (s.setGpr a r) r).next
  | 21 =>                                                                    -- rlwinm
    let r := rS.rotateLeft (fld w 16 20) &&& mask (fld w 21 25) (fld w 26 30)
    (rec0 (s.setGpr a r) r).next
  | 23 =>                                                                    -- rlwnm
    let r := rS.rotateLeft (rB.toNat % 32) &&& mask (fld w 21 25) (fld w 26 30)
    (rec0 (s.setGpr a r) r).next
  | 24 => (s.setGpr a (rS ||| ui)).next                                      -- ori
  | 25 => (s.setGpr a (rS ||| (ui <<< 16))).next                             -- oris
  | 26 => (s.setGpr a (rS ^^^ ui)).next                                      -- xori
  | 27 => (s.setGpr a (rS ^^^ (ui <<< 16))).next                             -- xoris
  | 28 => let r := rS &&& ui; (cr0 (s.setGpr a r) r).next                    -- andi.
  | 29 => let r := rS &&& (ui <<< 16); (cr0 (s.setGpr a r) r).next           -- andis.
  | 31 =>
    let xo9 := fld w 22 30
    let xo := fld w 21 30
    match arith xo9 rA rB s.ca with
    | some (r, c) =>
      if fld w 21 21 = 1 then s.fault else
      let s' := s.setGpr d r
      let s' := match c with | some c => s'.setCa c | none => s'
      (rec0 s' r).next
    | none =>
    match logical xo w rS rB with
    | some (r, c) =>
      let s' := s.setGpr a r
      let s' := match c with | some c => s'.setCa c | none => s'
      (rec0 s' r).next
    | none =>
    match xo with
    | 0 => if fld w 10 10 = 1 then s.fault else (cmpSigned s (fld w 6 8) rA rB).next     -- cmp
    | 32 => if fld w 10 10 = 1 then s.fault else (cmpUnsigned s (fld w 6 8) rA rB).next  -- cmpl
    | 4 => s.external                                                        -- tw
    | 19 => (s.setGpr d s.cr).next                                           -- mfcr
    | 83 => (s.setGpr d s.msr).next                                          -- mfmsr
    | 144 =>                                                                 -- mtcrf
      let crm := fld w 12 19
      let m : W := (List.range 8).foldl (fun m f =>
        if crm &&& (0x80 >>> f) = 0 then m else m ||| ((0xF : W) <<< (28 - 4 * f))) 0
      ({ s with cr := (s.cr &&& ~~~m) ||| (rS &&& m) }).next
    | 146 => ({ s with msr := rS }).next                                     -- mtmsr
    | 512 =>                                                                 -- mcrxr
      ({ s with cr := setCrField s.cr (fld w 6 8) (s.xer >>> 28), xer := s.xer &&& 0x0FFFFFFF }).next
    | 210 => ({ s with sr := fun i => if i.val = fld w 12 15 then rS else s.sr i }).next   -- mtsr
    | 242 => ({ s with sr := fun i => if i.val = (rB >>> 28).toNat then rS else s.sr i }).next -- mtsrin
    | 595 => (s.setGpr d (s.sr (Fin.ofNat 16 (fld w 12 15)))).next          -- mfsr
    | 659 => (s.setGpr d (s.sr (Fin.ofNat 16 (rB >>> 28).toNat))).next      -- mfsrin
    | 339 | 467 =>                                                           -- mfspr, mtspr
      let spr := fld w 16 20 * 32 + fld w 11 15
      if xo = 339 then
        match spr with
        | 1 => (s.setGpr d s.xer).next
        | 8 => (s.setGpr d s.lr).next
        | 9 => (s.setGpr d s.ctr).next
        | 22 | 268 | 269 => s.external                                       -- DEC, TBL, TBU
        | k => (s.setGpr d (s.spr (Fin.ofNat 1024 k))).next
      else
        match spr with
        | 1 => ({ s with xer := rS }).next
        | 8 => ({ s with lr := rS }).next
        | 9 => ({ s with ctr := rS }).next
        | 22 | 284 | 285 | 923 => s.external                                 -- DEC, TBL, TBU, DMAL
        | k => ({ s with spr := fun i => if i.val = k then rS else s.spr i }).next
    | 371 => s.external                                                      -- mftb
    | 54 | 86 | 246 | 278 | 306 | 470 | 566 | 982 => s.next                  -- cache, TLB ops
    | 1014 =>                                                                -- dcbz
      let ea := (ra0 + rB) &&& ~~~31
      if !isRam ea then s.external else
      ({ s with mem := fun x => if (x - ea).toNat < 32 then 0 else s.mem x }).next
    | 598 | 854 => s.next                                                    -- sync, eieio
    | 23 | 55 | 87 | 119 | 279 | 311 | 343 | 375 | 534 | 790 =>              -- indexed loads
      let upd := xo = 55 ∨ xo = 119 ∨ xo = 311 ∨ xo = 375
      let ea := (if upd then rA else ra0) + rB
      if !isRam ea then s.external else
      let m := s.mem
      let v : W :=
        if xo = 23 ∨ xo = 55 then Mem.read32 m ea
        else if xo = 87 ∨ xo = 119 then (Mem.read8 m ea).setWidth 32
        else if xo = 279 ∨ xo = 311 then (Mem.read16 m ea).setWidth 32
        else if xo = 343 ∨ xo = 375 then (Mem.read16 m ea).signExtend 32
        else if xo = 534 then bswap32 (Mem.read32 m ea)
        else (m (ea + 1) ++ m ea).setWidth 32
      let s' := s.setGpr d v
      (if upd then s'.setGpr a ea else s').next
    | 151 | 183 | 215 | 247 | 407 | 439 | 662 | 918 =>                      -- indexed stores
      let upd := xo = 183 ∨ xo = 247 ∨ xo = 439
      let ea := (if upd then rA else ra0) + rB
      if !isRam ea then s.external else
      let m := s.mem
      let m' :=
        if xo = 151 ∨ xo = 183 then Mem.write32 m ea rS
        else if xo = 215 ∨ xo = 247 then Mem.write8 m ea (rS.extractLsb' 0 8)
        else if xo = 407 ∨ xo = 439 then Mem.write16 m ea (rS.extractLsb' 0 16)
        else if xo = 662 then Mem.write32 m ea (bswap32 rS)
        else Mem.write16 m ea (rS.extractLsb' 0 8 ++ rS.extractLsb' 8 8)
      let s' := { s with mem := m' }
      (if upd then s'.setGpr a ea else s').next
    | 535 => fpMem s 0 false d a (ra0 + rB)                                  -- lfsx
    | 567 => fpMem s 0 true d a (rA + rB)                                    -- lfsux
    | 599 => fpMem s 1 false d a (ra0 + rB)                                  -- lfdx
    | 631 => fpMem s 1 true d a (rA + rB)                                    -- lfdux
    | 663 => fpMem s 2 false d a (ra0 + rB)                                  -- stfsx
    | 695 => fpMem s 2 true d a (rA + rB)                                    -- stfsux
    | 727 => fpMem s 3 false d a (ra0 + rB)                                  -- stfdx
    | 759 => fpMem s 3 true d a (rA + rB)                                    -- stfdux
    | 983 => fpMem s 4 false d a (ra0 + rB)                                  -- stfiwx
    | _ => s.fault
  | 32 | 33 | 34 | 35 | 40 | 41 | 42 | 43 =>                                 -- loads
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + si
    if !isRam ea then s.external else
    let m := s.mem
    let v : W :=
      if op ≤ 33 then Mem.read32 m ea
      else if op ≤ 35 then (Mem.read8 m ea).setWidth 32
      else if op ≤ 41 then (Mem.read16 m ea).setWidth 32
      else (Mem.read16 m ea).signExtend 32
    let s' := s.setGpr d v
    (if upd then s'.setGpr a ea else s').next
  | 36 | 37 | 38 | 39 | 44 | 45 =>                                           -- stores
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + si
    if !isRam ea then s.external else
    let m := s.mem
    let m' :=
      if op ≤ 37 then Mem.write32 m ea rS
      else if op ≤ 39 then Mem.write8 m ea (rS.extractLsb' 0 8)
      else Mem.write16 m ea (rS.extractLsb' 0 16)
    let s' := { s with mem := m' }
    (if upd then s'.setGpr a ea else s').next
  | 46 =>                                                                    -- lmw
    let ea := ra0 + si
    if !isRam ea then s.external else
    ((List.range (32 - fld w 6 10)).foldl (fun t k =>
      t.setGpr (reg (fld w 6 10 + k)) (Mem.read32 s.mem (ea + BitVec.ofNat 32 (4 * k)))) s).next
  | 47 =>                                                                    -- stmw
    let ea := ra0 + si
    if !isRam ea then s.external else
    ({ s with mem := (List.range (32 - fld w 6 10)).foldl (fun m k =>
      Mem.write32 m (ea + BitVec.ofNat 32 (4 * k)) (s.gpr (reg (fld w 6 10 + k)))) s.mem }).next
  | 48 => fpMem s 0 false d a (ra0 + si)                                     -- lfs
  | 49 => fpMem s 0 true d a (rA + si)                                       -- lfsu
  | 50 => fpMem s 1 false d a (ra0 + si)                                     -- lfd
  | 51 => fpMem s 1 true d a (rA + si)                                       -- lfdu
  | 52 => fpMem s 2 false d a (ra0 + si)                                     -- stfs
  | 53 => fpMem s 2 true d a (rA + si)                                       -- stfsu
  | 54 => fpMem s 3 false d a (ra0 + si)                                     -- stfd
  | 55 => fpMem s 3 true d a (rA + si)                                       -- stfdu
  | 56 | 57 | 60 | 61 =>                                                     -- psq_l, psq_lu, psq_st, psq_stu
    let upd := op % 2 = 1
    let ea := (if upd then rA else ra0) + (w.extractLsb' 0 12).signExtend 32
    if op ≤ 57 then psqLoad s d a upd ea (fld w 16 16 = 1) (fld w 17 19)
    else psqStore s d a upd ea (fld w 16 16 = 1) (fld w 17 19)
  | 59 => fp59 w s
  | 63 => fp63 w s
  | _ => s.fault

/-- Instructions that use the floating-point registers or the FPSCR: opcodes 4, 59 and
63, and the floating-point and quantized loads and stores. -/
def usesFp (w : W) : Bool :=
  let op := fld w 0 5
  let xo := fld w 21 30
  op = 4 || op = 59 || op = 63 || (48 ≤ op && op ≤ 57) || op = 60 || op = 61 ||
  (op = 31 && (xo = 535 || xo = 567 || xo = 599 || xo = 631 || xo = 663 || xo = 695 ||
    xo = 727 || xo = 759 || xo = 983))

/-- MSR[FP]: floating point available. -/
def State.fpOn (s : State) : Bool := s.msr.getLsbD 13

/-- Execute the instruction word `w` at `s.pc`. A floating-point instruction with
MSR[FP] clear stops for the environment, which raises the floating-point unavailable
exception. -/
def exec (w : W) (s : State) : State :=
  if usesFp w && !s.fpOn then s.external else execCore w s

/-- One machine step. Instructions come from the image, not from guest memory. -/
def step (img : Image) (s : State) : State :=
  if s.status ≠ 0 then s else
  match img.fetch s.pc with
  | none => s.fault
  | some w => exec w s

def run (img : Image) : Nat → State → State
  | 0, s => s
  | n + 1, s => run img n (step img s)

end Spec.Ppc
