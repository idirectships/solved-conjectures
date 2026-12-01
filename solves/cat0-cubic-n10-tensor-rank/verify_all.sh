#!/bin/sh
# Portable end-to-end verification for the CAT(0) cubic graph (n <= 10) certificates:
#   1) Petersen graph P_10:  E(P_10) <= 49/4 < 25/2  (415 leaves, depth 12)
#   2) Cubic graph G_{10,13}: E(G_{10,13}) <= 121/10 < 12.1356 (32 leaves, depth 7)
# Requires python3 and a C++17 compiler (clang++, g++, or c++); lean optional (set SKIP_LEAN=1 to skip).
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

echo "=== Petersen P_10 (49/4 < 25/2) ==="
python3 -I -S verify_petersen_cert.py petersen_cert_data.txt "$T/p.py.txt" >/dev/null
cmp "$T/p.py.txt" petersen_verification.txt
python3 -I -S verify_petersen_cert.py petersen_cert_data.txt --mutate | grep -q '^survivors: 0$'
echo "petersen python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_petersen_cert.cpp -o "$T/p.bin"
"$T/p.bin" petersen_cert_data.txt "$T/p.cpp.txt" >/dev/null
cmp "$T/p.cpp.txt" petersen_verification.txt
"$T/p.bin" petersen_cert_data.txt --mutate | grep -q '^survivors: 0$'
echo "petersen C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

echo "=== Cubic Graph G_{10,13} (121/10 < 12.1356) ==="
python3 -I -S verify_cubic10_cert.py cubic10_cert_13.txt "$T/c.py.txt" >/dev/null
cmp "$T/c.py.txt" cubic10_verification.txt
python3 -I -S verify_cubic10_cert.py cubic10_cert_13.txt --mutate | grep -q '^survivors: 0$'
echo "cubic10_13 python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_cubic10_cert.cpp -o "$T/c.bin"
"$T/c.bin" cubic10_cert_13.txt "$T/c.cpp.txt" >/dev/null
cmp "$T/c.cpp.txt" cubic10_verification.txt
"$T/c.bin" cubic10_cert_13.txt --mutate | grep -q '^survivors: 0$'
echo "cubic10_13 C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Challenge/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Challenge/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 18 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
