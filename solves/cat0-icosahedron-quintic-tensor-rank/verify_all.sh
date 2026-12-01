#!/bin/sh
# Portable end-to-end verification for the Platonic Icosahedron CAT(0) CN4
# graph-tensor certificate and exact strictly-copositive Zhou witness:
#   Icosahedron (n=12, 30 edges, 5-regular):
#     E <= 2099/100 = 20.99 < 1049897287/50000000 = 20.99794574 (6,907 leaves, depth 22)
# Requires python3, gzip, and a C++17 compiler (clang++, g++, or c++); lean optional (set SKIP_LEAN=1 to skip).
set -eu
cd "$(dirname "$0")"
CXX=${CXX:-}
if [ -z "$CXX" ]; then
  for c in clang++ g++ c++; do
    command -v "$c" >/dev/null 2>&1 && CXX=$c && break
  done
fi
[ -n "$CXX" ] || { echo "no C++ compiler found"; exit 1; }
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_quintic_cert.cpp -o "$T/vcpp"

echo "=== Icosahedron ==="
gzip -dc Icosahedron_cert.txt.gz > "$T/Icosahedron_cert.txt"
python3 -I -S verify_quintic_cert.py "$T/Icosahedron_cert.txt" --mutate > "$T/Icosahedron_py.txt" 2> "$T/Icosahedron_py.err"
grep -q '^mutants survived: 0$' "$T/Icosahedron_py.err"
cmp "$T/Icosahedron_py.txt" Icosahedron_verification.txt
echo "Icosahedron python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

"$T/vcpp" "$T/Icosahedron_cert.txt" --mutate > "$T/Icosahedron_cpp.txt" 2> "$T/Icosahedron_cpp.err"
grep -q '^mutants survived: 0$' "$T/Icosahedron_cpp.err"
cmp "$T/Icosahedron_cpp.txt" Icosahedron_verification.txt
cmp "$T/Icosahedron_py.txt" "$T/Icosahedron_cpp.txt"
echo "Icosahedron C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

N=$(grep '^target=' Icosahedron_verification.txt | cut -d= -f2)
python3 -I -S verify_quintic_witness.py Icosahedron_witness.txt "${N%/*}" "${N#*/}" > "$T/Icosahedron_wit.txt"
cmp "$T/Icosahedron_wit.txt" Icosahedron_witness_verification.txt
echo "Icosahedron Zhou witness (-I -S, exact Fraction): byte-identical, strictly copositive (4,095/4,095 supports)"

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Icosahedron/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Icosahedron/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 13 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
