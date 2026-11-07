ENTRY(_start)
SECTIONS {
  . = 0x80003100;
  .text : { *(.text.start) *(.text*) }
  . = ALIGN(32);
  .rodata : { *(.rodata*) *(.sdata2*) *(.sbss2*) }
  . = ALIGN(32);
  .data : { *(.data*) *(.sdata*) }
  . = ALIGN(32);
  __bss_start = .;
  .bss : { *(.sbss*) *(.bss*) *(COMMON) }
  __bss_end = .;
}
