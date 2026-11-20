#!/bin/sh
# test_app.sh ZIP: test a Recube.app that tools/build_app.sh packed, without a disc image.
#
# It unpacks the application and checks its signature. With the files inside the
# application, it then recompiles and runs the benchmark bench/crc.dol, and compiles the
# game host. A game application needs a disc, so no test here builds one.
set -e
[ $# = 1 ] || { echo "usage: test_app.sh ZIP" >&2; exit 1; }
repo=$(cd "$(dirname "$0")/.." && pwd)
case $1 in /*) zip=$1 ;; *) zip=$PWD/$1 ;; esac
tmp=$(mktemp -d "${TMPDIR:-/tmp}/recube-test.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
/usr/bin/ditto -x -k "$zip" "$tmp"
app=$tmp/Recube.app
res=$app/Contents/Resources
/usr/bin/codesign --verify --strict "$app"

cd "$res"
./recube --bare "$repo/bench/crc.dol" "$tmp/crc" 2>"$tmp/crc.log" || { cat "$tmp/crc.log" >&2; exit 1; }
r3=$("$tmp/crc/game" "$repo/bench/crc.dol" | awk '/^r0 / { print $8 }')
[ "$r3" = a558998c ] || { echo "bench/crc.dol gave r3 = $r3, not a558998c" >&2; exit 1; }

/usr/bin/clang -fsyntax-only -fno-strict-aliasing -fobjc-arc -Wall -Wno-unused-function \
    runtime/guest.c runtime/host/*.c runtime/host/*.m

if /usr/bin/python3 -B tools/disc_info.py "$repo/bench/crc.dol" 2>/dev/null; then
    echo "disc_info.py took a DOL file for a disc" >&2; exit 1
fi
if "$app/Contents/MacOS/Recube" "$repo/bench/crc.dol" >"$tmp/cli.log" 2>&1; then
    echo "Recube built an application from a DOL file" >&2; exit 1
fi
grep -q "not a GameCube disc image" "$tmp/cli.log" || { cat "$tmp/cli.log" >&2; exit 1; }
# Nothing may have written into the application.
/usr/bin/codesign --verify --strict "$app"
echo "Recube.app passed"
