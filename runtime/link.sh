#!/bin/sh
# link.sh [--bare] OUTDIR: link OUTDIR/blocks_*.o with the runtime into OUTDIR/game.
# recube runs it. Run it again by hand after a change to the runtime; the recompiled
# blocks are not rebuilt. The game host embeds OUTDIR/game.dol and OUTDIR/modules.bin.
set -e
bare=0
if [ "$1" = --bare ]; then bare=1; shift; fi
out=$1
rt=$(dirname "$0")
if [ $bare = 1 ]; then
    exec /usr/bin/clang -O2 -o "$out/game" "$rt/guest.c" "$rt/bare.c" "$rt/dispatch.S" "$out"/blocks_*.o
fi
[ -f "$out/modules.bin" ] || : > "$out/modules.bin"
exec /usr/bin/clang -O2 -fno-strict-aliasing -fobjc-arc -Wall -Wno-unused-function -I"$out" -o "$out/game" \
    "$rt/guest.c" "$rt/dispatch.S" "$rt"/host/*.c "$rt"/host/*.m "$rt/host/embed.S" "$out"/blocks_*.o \
    -framework Cocoa -framework Metal -framework QuartzCore -framework GameController \
    -framework AudioToolbox -framework CoreAudio -framework ImageIO -framework CoreGraphics
