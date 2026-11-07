// Pinned dispatcher. ids_run(ctx, mem) runs the guest until its status slot is nonzero.
// Register convention for recompiled blocks (matches Spec.Arm):
//   x27 = context base, x28 = guest memory base. Blocks never write x18 or x27-x31.
//   Blocks may clobber x0-x17, x19-x26, v0-v31 and the flags. They return with `ret`.
//   The FPCR keeps its default value (round to nearest, no flush to zero, no default NaN).
//   ids_lookup is a C function; it preserves x19-x28 and aborts if no block exists.
    .text
    .p2align 2
    .globl _ids_run
_ids_run:
    stp x29, x30, [sp, #-160]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    stp d8, d9, [sp, #96]
    stp d10, d11, [sp, #112]
    stp d12, d13, [sp, #128]
    stp d14, d15, [sp, #144]
    mov x27, x0
    mov x28, x1
1:  ldr w0, [x27, #148]          // status (slot 37)
    cbnz w0, 3f
    ldr w0, [x27, #144]          // pc (slot 36)
    bl _ids_lookup
    blr x0
    b 1b
3:  ldp d8, d9, [sp, #96]
    ldp d10, d11, [sp, #112]
    ldp d12, d13, [sp, #128]
    ldp d14, d15, [sp, #144]
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x27, x28, [sp, #80]
    ldp x29, x30, [sp], #160
    ret
