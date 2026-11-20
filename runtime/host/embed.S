// The files that tools/prelink.py wrote for this game, as data in the executable.
    .section __DATA,__const
    .globl _embed_dol, _embed_dol_end, _embed_modules, _embed_modules_end
    .globl _embed_symbols, _embed_symbols_end
    .p2align 4
_embed_dol:
    .incbin "game.dol"
_embed_dol_end:
    .p2align 4
_embed_modules:
    .incbin "modules.bin"
_embed_modules_end:
    .p2align 4
_embed_symbols:
    .incbin "symbols.txt"
_embed_symbols_end:
    .byte 0
