#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work/cert" "$work/python.out" "$work/cpp.out"; rmdir "$work"' EXIT
if [ "$(uname -s)" = Darwin ] && [ -d /Applications/Xcode.app/Contents/Developer ]; then
  export DEVELOPER_DIR="${DEVELOPER_DIR:-/Applications/Xcode.app/Contents/Developer}"
  export SDKROOT="${SDKROOT:-$(xcrun --sdk macosx --show-sdk-path)}"
fi
# pkg-config supplies the non-system GMP include and library paths on macOS.
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=all \
  $(pkg-config --cflags gmpxx) verify.cpp $(pkg-config --libs gmpxx) -o "$work/cert"
python3 -B verify.py "$@" > "$work/python.out"
"$work/cert" "$@" > "$work/cpp.out"
cmp "$work/python.out" "$work/cpp.out"
cat "$work/python.out"
wc -c < "$work/python.out"
shasum -a 256 "$work/python.out" | cut -d ' ' -f 1
