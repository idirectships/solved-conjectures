#!/bin/sh
# Build in a fresh temporary directory and compare the complete stdout streams.
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/python.out" "$tmp/cpp.out" "$tmp/check"; rmdir "$tmp"' EXIT
set -- -std=c++17 -O2 -Wall -Wextra -Wpedantic -fsanitize=undefined -fno-sanitize-recover=all
if [ -n "${BOOST_INCLUDE:-}" ]; then
    set -- "$@" "-I$BOOST_INCLUDE"
elif [ -d /opt/homebrew/include/boost ]; then
    set -- "$@" -I/opt/homebrew/include
fi
"${CXX:-c++}" "$@" verify.cpp -o "$tmp/check"
python3 -B verify.py > "$tmp/python.out"
UBSAN_OPTIONS=halt_on_error=1 "$tmp/check" > "$tmp/cpp.out"
cmp "$tmp/python.out" "$tmp/cpp.out"
cat "$tmp/python.out"
