import Spec.Arm

/-! Prints an `Arm.Program` as Apple AArch64 assembly.

Block `j` instruction `i` gets the label `Lb{j}_{i}`, and block `j` also starts at the
symbol `_b{j}`. A branch to an instruction or block that does not exist names an
undefined label, so the assembler rejects it. Every block ends with `brk #0`, so running
off the end traps instead of entering the next block. Jumps between blocks name the
block symbol, and the file uses `.subsections_via_symbols`, so each block is a separate
atom: when the code is larger than the 128 MiB reach of `b`, the linker inserts branch
islands. The table `_block_table` lists each block's guest entry address and code. -/
namespace Spec.Render
open Spec.Arm

def wr (r : Reg) : String := s!"w{r.idx.val}"
def xr (r : Reg) : String := s!"x{r.idx.val}"
def wz : RZ → String
  | .reg r => wr r
  | .zr => "wzr"

def xz : RZ → String
  | .reg r => xr r
  | .zr => "xzr"
def dr (r : FReg) : String := s!"d{r.val}"
def sr (r : FReg) : String := s!"s{r.val}"

def logName : LogOp → String
  | .and => "and" | .bic => "bic" | .orr => "orr" | .orn => "orn" | .eor => "eor"
  | .eon => "eon" | .ands => "ands" | .bics => "bics"

def cond : Cond → String
  | .eq => "eq" | .ne => "ne" | .hs => "hs" | .lo => "lo" | .mi => "mi" | .pl => "pl"
  | .vs => "vs" | .vc => "vc" | .hi => "hi" | .ls => "ls" | .ge => "ge" | .lt => "lt"
  | .gt => "gt" | .le => "le"

def shift : Shift → String
  | .lsl => "lsl" | .lsr => "lsr" | .asr => "asr" | .ror => "ror"

def label (blk i : Nat) : String := s!"Lb{blk}_{i}"
def blockSym (blk : Nat) : String := s!"_b{blk}"

def instr (blk : Nat) : Instr → String
  | .movz d imm hw => s!"movz {wr d}, #{imm.toNat}, lsl #{if hw then 16 else 0}"
  | .movn d imm hw => s!"movn {wr d}, #{imm.toNat}, lsl #{if hw then 16 else 0}"
  | .movk d imm hw => s!"movk {wr d}, #{imm.toNat}, lsl #{if hw then 16 else 0}"
  | .addImm d n imm sh => s!"add {wr d}, {wr n}, #{imm.toNat}, lsl #{if sh then 12 else 0}"
  | .subImm d n imm sh => s!"sub {wr d}, {wr n}, #{imm.toNat}, lsl #{if sh then 12 else 0}"
  | .addsImm d n imm sh => s!"adds {wz d}, {wr n}, #{imm.toNat}, lsl #{if sh then 12 else 0}"
  | .subsImm d n imm sh => s!"subs {wz d}, {wr n}, #{imm.toNat}, lsl #{if sh then 12 else 0}"
  | .addReg fl d n m sh amt =>
    s!"{if fl then "adds" else "add"} {wz d}, {wz n}, {wz m}, {shift sh.toShift} #{amt.val}"
  | .subReg fl d n m sh amt =>
    s!"{if fl then "subs" else "sub"} {wz d}, {wz n}, {wz m}, {shift sh.toShift} #{amt.val}"
  | .adc fl d n m => s!"{if fl then "adcs" else "adc"} {wz d}, {wz n}, {wz m}"
  | .sbc fl d n m => s!"{if fl then "sbcs" else "sbc"} {wz d}, {wz n}, {wz m}"
  | .log op d n m sh amt => s!"{logName op} {wz d}, {wz n}, {wz m}, {shift sh} #{amt.val}"
  | .shiftv sh d n m =>
    let o := match sh with | .lsl => "lslv" | .lsr => "lsrv" | .asr => "asrv" | .ror => "rorv"
    s!"{o} {wz d}, {wz n}, {wz m}"
  | .bf op d n immr imms =>
    let o := match op with | .sbfm => "sbfm" | .bfm => "bfm" | .ubfm => "ubfm"
    s!"{o} {wz d}, {wz n}, #{immr.val}, #{imms.val}"
  | .extr d n m lsb => s!"extr {wz d}, {wz n}, {wz m}, #{lsb.val}"
  | .csel op d n m c =>
    let o := match op with
      | .csel => "csel" | .csinc => "csinc" | .csinv => "csinv" | .csneg => "csneg"
    s!"{o} {wz d}, {wz n}, {wz m}, {cond c}"
  | .madd d n m a => s!"madd {wz d}, {wz n}, {wz m}, {wz a}"
  | .msub d n m a => s!"msub {wz d}, {wz n}, {wz m}, {wz a}"
  | .smull d n m => s!"smull {xr d}, {wz n}, {wz m}"
  | .umull d n m => s!"umull {xr d}, {wz n}, {wz m}"
  | .lsr64 d n amt => s!"lsr {xr d}, {xr n}, #{amt.val}"
  | .udiv d n m => s!"udiv {wz d}, {wz n}, {wz m}"
  | .sdiv d n m => s!"sdiv {wz d}, {wz n}, {wz m}"
  | .clz d n => s!"clz {wz d}, {wz n}"
  | .rev d n => s!"rev {wz d}, {wz n}"
  | .ldrG sz d a =>
    let o := match sz with | .b => "ldrb" | .h => "ldrh" | .w => "ldr"
    s!"{o} {wr d}, [x28, {wr a}, uxtw]"
  | .ldrsG sz d a =>
    let o := match sz with | .b => "ldrsb" | .h => "ldrsh"
    s!"{o} {wr d}, [x28, {wr a}, uxtw]"
  | .strG sz src a =>
    let o := match sz with | .b => "strb" | .h => "strh" | .w => "str"
    s!"{o} {wz src}, [x28, {wr a}, uxtw]"
  | .ldrC d slot => s!"ldr {wr d}, [x27, #{4 * slot.val}]"
  | .strC src slot => s!"str {wz src}, [x27, #{4 * slot.val}]"
  | .fldrC d k => s!"ldr {dr d}, [x27, #{8 * k.val}]"
  | .fstrC n k => s!"str {dr n}, [x27, #{8 * k.val}]"
  | .fmovDX d n => s!"fmov {dr d}, {xz n}"
  | .fmovXD d n => s!"fmov {xr d}, {dr n}"
  | .fmovSW d n => s!"fmov {sr d}, {wz n}"
  | .fmovWS d n => s!"fmov {wr d}, {sr n}"
  | .fop1 op d n =>
    let o := match op with | .mov => "fmov" | .neg => "fneg" | .abs => "fabs" | .sqrt => "fsqrt"
    s!"{o} {dr d}, {dr n}"
  | .fop2 op dbl d n m =>
    let o := match op with | .add => "fadd" | .sub => "fsub" | .mul => "fmul" | .div => "fdiv"
    let f := if dbl then dr else sr
    s!"{o} {f d}, {f n}, {f m}"
  | .fop3 op d n m a =>
    let o := match op with
      | .madd => "fmadd" | .msub => "fmsub" | .nmadd => "fnmadd" | .nmsub => "fnmsub"
    s!"{o} {dr d}, {dr n}, {dr m}, {dr a}"
  | .fcvtSD d n => s!"fcvt {sr d}, {dr n}"
  | .fcvtDS d n => s!"fcvt {dr d}, {sr n}"
  | .fcmp n m => s!"fcmp {dr n}, {dr m}"
  | .fcmpZ n => s!"fcmp {dr n}, #0.0"
  | .fcsel d n m c => s!"fcsel {dr d}, {dr n}, {dr m}, {cond c}"
  | .fcvtzs d n dbl => s!"fcvtzs {wz d}, {if dbl then dr n else sr n}"
  | .fcvtns d n => s!"fcvtns {wz d}, {dr n}"
  | .scvtf d n dbl => s!"scvtf {if dbl then dr d else sr d}, {wz n}"
  | .log64 op d n m sh amt => s!"{logName op} {xz d}, {xz n}, {xz m}, {shift sh} #{amt.val}"
  | .movz64 d imm hw => s!"movz {xr d}, #{imm.toNat}, lsl #{16 * hw.val}"
  | .movk64 d imm hw => s!"movk {xr d}, #{imm.toNat}, lsl #{16 * hw.val}"
  | .rev64 d n => s!"rev {xr d}, {xr n}"
  | .ldrG64 d a => s!"ldr {xr d}, [x28, {wr a}, uxtw]"
  | .strG64 src a => s!"str {xz src}, [x28, {wr a}, uxtw]"
  | .b t => s!"b {label blk t}"
  | .bcond c t => s!"b.{cond c} {label blk t}"
  | .cbz nz r t => s!"{if nz then "cbnz" else "cbz"} {wr r}, {label blk t}"
  | .tbz nz r bit t => s!"{if nz then "tbnz" else "tbz"} {wr r}, #{bit.val}, {label blk t}"
  | .jmp j => s!"b {blockSym j}"
  | .exit => "ret"

/-- Intra-block branch target index of an instruction, if any. -/
def branchTarget : Instr → Option Nat
  | .b t | .bcond _ t | .cbz _ _ t | .tbz _ _ _ t => some t
  | _ => none

/-- The code of blocks `lo` to `hi - 1`. Each block symbol is visible to the linker but
not exported, so the code of a large program can be split over several files. Only
instructions targeted by an intra-block branch receive a local label. -/
def blocks (p : Program) (lo hi : Nat) : String := Id.run do
  let mut out : Array String := #["\t.text", "\t.p2align 2"]
  for j in [lo:hi] do
    let some b := p.blocks[j]? | continue
    let mut need : Array Bool := Array.replicate b.code.size false
    for ins in b.code do
      if let some t := branchTarget ins then
        if h : t < need.size then need := need.set t true
    out := out.push s!"\t.private_extern {blockSym j}"
    out := out.push s!"{blockSym j}:"
    for h : i in [0:b.code.size] do
      if need[i]! then
        out := out.push s!"{label j i}:"
      out := out.push s!"\t{instr j b.code[i]}"
    out := out.push "\tbrk #0"
  return "\n".intercalate (out.push "").toList

/-- The block table: the guest entry address and the code of every block. -/
def table (p : Program) : String := Id.run do
  let mut out : Array String := #["\t.data", "\t.p2align 3", "\t.globl _block_table", "_block_table:"]
  for h : j in [0:p.blocks.size] do
    let b := p.blocks[j]
    out := out.push s!"\t.long {b.entry.toNat}, 0"
    out := out.push (if b.code.size = 0 then "\t.quad 0" else s!"\t.quad {blockSym j}")
  out := out ++ #["\t.globl _block_count", "_block_count:", s!"\t.quad {p.blocks.size}", ""]
  return "\n".intercalate out.toList

/-- The end of every assembly file. -/
def trailer : String := "\t.subsections_via_symbols\n"

/-- The whole program as one assembly file. -/
def program (p : Program) : String := blocks p 0 p.blocks.size ++ table p ++ trailer

end Spec.Render
