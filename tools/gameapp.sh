#!/bin/sh
# gameapp.sh [--work DIR] DISC [OUT.app]: recompile the game on DISC into a macOS application.
#
# The application holds the recompiled game and a copy of the disc image:
#   OUT.app/Contents/MacOS/game          the recompiled game with the game host
#   OUT.app/Contents/Resources/disc.img  the disc image, a clone where the file system makes one
# OUT.app defaults to the game's name in the folder of DISC. The script does not replace an
# application that exists.
#
# The steps write the game's assembly and object files (2 to 4 GB for the games tested) to
# a temporary directory and remove it at the end. With --work DIR they use DIR and keep it.
#
# The script runs from the repository, or from Recube.app, which holds tools/, runtime/ and
# the recube command in Contents/Resources. A line that starts with "==>" names a step;
# Recube.app shows it as the status.
set -e

die() { echo "error: $*" >&2; exit 1; }
# Run a step so that a signal to this script stops it.
child=
trap '[ -z "$child" ] || kill "$child" 2>/dev/null; exit 143' TERM INT
step() { "$@" & child=$!; wait "$child"; child=; }
abspath() { case $1 in /*) echo "$1" ;; *) echo "$PWD/$1" ;; esac; }

work=
if [ "$1" = --work ]; then work=$(abspath "$2"); shift 2; fi
[ $# = 1 ] || [ $# = 2 ] || die "usage: gameapp.sh [--work DIR] DISC [OUT.app]"
disc=$(abspath "$1")
[ -z "$2" ] || out=$(abspath "$2")

root=$(cd "$(dirname "$0")/.." && pwd)
recube=$root/recube
[ -x "$recube" ] || recube=$root/.lake/build/bin/recube
[ -x "$recube" ] || die "the recube command is not built. Run 'lake build' first."
[ "$(uname -m)" = arm64 ] || die "Recube needs a Mac with Apple silicon."
/usr/bin/xcode-select -p >/dev/null 2>&1 ||
    die "Recube needs Apple's command-line developer tools. Install them with 'xcode-select --install'."
# -B: Python must not write a cache into Recube.app, which would break its signature.
python="/usr/bin/python3 -B"

echo "==> Reading the disc"
info=$($python "$root/tools/disc_info.py" "$disc") || exit 1
id=$(echo "$info" | sed -n 1p | tr -c 'A-Z0-9\n' _)
title=$(echo "$info" | sed -n 2p)
[ -n "$title" ] || title=$id
if [ -z "$out" ]; then out=$(dirname "$disc")/$(echo "$title" | tr '/:' '--').app; fi
case $out in *.app) ;; *) out=$out.app ;; esac
[ ! -e "$out" ] || die "$out exists. Move it away or give another name."
echo "$id \"$title\" -> $out"

stage=$(dirname "$out")/.$(basename "$out").building
tmp=
if [ -z "$work" ]; then tmp=$(mktemp -d "${TMPDIR:-/tmp}/recube.XXXXXX"); work=$tmp; fi
cleanup() { [ -z "$tmp" ] || rm -rf "$tmp"; rm -rf "$stage"; }
trap cleanup EXIT
mkdir -p "$work"

echo "==> Linking the game's modules"
step $python "$root/tools/prelink.py" "$disc" "$work"

echo "==> Recompiling the game. This takes a few minutes."
cd "$root"                      # recube reads runtime/ from the current directory
step "$recube" "$work/game.dol" "$work"

echo "==> Building the application"
rm -rf "$stage"
mkdir -p "$stage/Contents/MacOS" "$stage/Contents/Resources"
cp "$work/game" "$stage/Contents/MacOS/game"
step cp -c "$disc" "$stage/Contents/Resources/disc.img"
xml=$(printf '%s' "$title" | sed 's/&/\&amp;/g; s/</\&lt;/g; s/>/\&gt;/g')
cat > "$stage/Contents/Info.plist" <<PLIST
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleName</key><string>$xml</string>
    <key>CFBundleDisplayName</key><string>$xml</string>
    <key>CFBundleExecutable</key><string>game</string>
    <key>CFBundleIdentifier</key><string>recube.game.$id</string>
    <key>CFBundlePackageType</key><string>APPL</string>
    <key>CFBundleInfoDictionaryVersion</key><string>6.0</string>
    <key>CFBundleShortVersionString</key><string>1.0</string>
    <key>CFBundleVersion</key><string>1</string>
    <key>LSApplicationCategoryType</key><string>public.app-category.games</string>
    <key>NSPrincipalClass</key><string>NSApplication</string>
    <key>NSHighResolutionCapable</key><true/>
    <key>GCSupportsControllerUserInteraction</key><true/>
</dict>
</plist>
PLIST
step /usr/bin/codesign --force --sign - "$stage" 2>"$work/codesign.log" || { cat "$work/codesign.log" >&2; exit 1; }
mv "$stage" "$out"
echo "==> Done"
echo "$out"
