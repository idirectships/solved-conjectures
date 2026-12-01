#!/bin/sh
# Re-verify the Icosahedron CN4 certificate (exact rational, no floats). Run from this directory.
set -eu
cd "$(dirname "$0")"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
gzip -dc Icosahedron_cert.txt.gz > "$T/Icosahedron_cert.txt"
python3 -I -S verify_quintic_witness.py Icosahedron_witness.txt 2099 100 > "$T/ico_w.txt"
cmp "$T/ico_w.txt" Icosahedron_witness_verification.txt && echo "witness output matches shipped verification"
python3 -I -S verify_quintic_cert.py "$T/Icosahedron_cert.txt" --mutate > "$T/ico_py.txt" 2> "$T/ico_mut.txt"
cat "$T/ico_mut.txt"
cmp "$T/ico_py.txt" Icosahedron_verification.txt && echo "python output matches shipped verification"
CXX=${CXX:-}
if [ -z "$CXX" ]; then
  for c in clang++ g++ c++; do
    command -v "$c" >/dev/null 2>&1 && CXX=$c && break
  done
fi
if [ -n "$CXX" ]; then
  "$CXX" -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined -o "$T/vq" verify_quintic_cert.cpp
  "$T/vq" "$T/Icosahedron_cert.txt" --mutate > "$T/ico_cpp.txt" 2> "$T/ico_cpp_mut.txt"
  cat "$T/ico_cpp_mut.txt"
  cmp "$T/ico_cpp.txt" Icosahedron_verification.txt && echo "C++17 UBSan+ASan output byte-identical"
fi
tail -1 Icosahedron_verification.txt
