    .section .text.start,"ax"
    .globl _start
_start:
    lis   1, 0x8170        # stack top 0x81700000
    li    0, 0
    stwu  0, -16(1)
    bl    main
    sc                     # halt; result in r3
1:  b     1b
