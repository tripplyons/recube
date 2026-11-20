#!/bin/sh
# build_app.sh [VERSION]: build Recube.app, the application that turns a disc image into a game
# application, and pack it as build/Recube-VERSION.zip. The release workflow runs it.
#
# The bundle holds what tools/gameapp.sh needs, laid out as in the repository:
#   Contents/MacOS/Recube      the window (app/main.m)
#   Contents/Resources/recube  the recompiler
#   Contents/Resources/tools   gameapp.sh and the Python tools
#   Contents/Resources/runtime the runtime sources, which gameapp.sh compiles for each game
# The signature is ad hoc, so macOS asks each user to allow the application once.
set -e
cd "$(dirname "$0")/.."
version=${1:-0.0.0}
app=build/Recube.app
res=$app/Contents/Resources

lake build                      # the recompiler, and the check of the proof
rm -rf "$app"
mkdir -p "$app/Contents/MacOS" "$res/tools" "$res/runtime/host"
/usr/bin/clang -O2 -fobjc-arc -Wall -mmacosx-version-min=12.0 -o "$app/Contents/MacOS/Recube" app/main.m \
    -framework Cocoa -framework UniformTypeIdentifiers
cp .lake/build/bin/recube "$res/recube"
cp tools/gameapp.sh tools/prelink.py tools/ciso_dol.py tools/disc_info.py "$res/tools/"
cp runtime/link.sh runtime/*.c runtime/*.h runtime/*.S "$res/runtime/"
cp runtime/host/*.c runtime/host/*.h runtime/host/*.m runtime/host/*.S "$res/runtime/host/"
cat > "$app/Contents/Info.plist" <<PLIST
<?xml version="1.0" encoding="UTF-8"?>
<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">
<plist version="1.0">
<dict>
    <key>CFBundleName</key><string>Recube</string>
    <key>CFBundleExecutable</key><string>Recube</string>
    <key>CFBundleIdentifier</key><string>recube.converter</string>
    <key>CFBundlePackageType</key><string>APPL</string>
    <key>CFBundleInfoDictionaryVersion</key><string>6.0</string>
    <key>CFBundleShortVersionString</key><string>$version</string>
    <key>CFBundleVersion</key><string>$version</string>
    <key>LSMinimumSystemVersion</key><string>12.0</string>
    <key>LSArchitecturePriority</key><array><string>arm64</string></array>
    <key>NSPrincipalClass</key><string>NSApplication</string>
    <key>NSHighResolutionCapable</key><true/>
    <key>CFBundleDocumentTypes</key>
    <array>
        <dict>
            <key>CFBundleTypeName</key><string>GameCube disc image</string>
            <key>CFBundleTypeRole</key><string>Viewer</string>
            <key>LSHandlerRank</key><string>Alternate</string>
            <key>CFBundleTypeExtensions</key>
            <array><string>iso</string><string>gcm</string><string>ciso</string></array>
        </dict>
    </array>
</dict>
</plist>
PLIST
/usr/bin/codesign --force --sign - "$res/recube"
/usr/bin/codesign --force --sign - "$app"
/usr/bin/codesign --verify --strict "$app"
rm -f "build/Recube-$version.zip"
/usr/bin/ditto -c -k --keepParent "$app" "build/Recube-$version.zip"
echo "built $app and build/Recube-$version.zip"
