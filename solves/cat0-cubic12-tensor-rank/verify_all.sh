#!/bin/sh
# Portable end-to-end verification for the CAT(0) famous 12-vertex cubic (3-regular)
# graph-tensor certificates and exact strictly-copositive Zhou witnesses:
#   1) Tietze / J_3 (n=12, 18 edges): E <= 1509/100 = 15.09 < 75466830541203/5000000000000 (12 leaves, depth 5)
#   2) Durer GP(6,2) (n=12, 18 edges): E <= 1439/100 = 14.39 < 8997394411701/625000000000 (9,077 leaves, depth 19)
#   3) TruncTetra (n=12, 18 edges): E <= 1421/100 = 14.21 < 142109845242237/10000000000000 (1,019 leaves, depth 16)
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

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_cubic12_cert.cpp -o "$T/vcpp"

for B in Tietze Durer TruncTetra; do
  echo "=== $B ==="
  gzip -dc "${B}_cert_data.txt.gz" > "$T/${B}_cert.txt"
  python3 -I -S verify_cubic12_cert.py "$T/${B}_cert.txt" --mutate > "$T/${B}_py.txt" 2> "$T/${B}_py.err"
  grep -q '^mutants survived: 0$' "$T/${B}_py.err"
  cmp "$T/${B}_py.txt" "${B}_verification.txt"
  echo "$B python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

  "$T/vcpp" "$T/${B}_cert.txt" --mutate > "$T/${B}_cpp.txt" 2> "$T/${B}_cpp.err"
  grep -q '^mutants survived: 0$' "$T/${B}_cpp.err"
  cmp "$T/${B}_cpp.txt" "${B}_verification.txt"
  cmp "$T/${B}_py.txt" "$T/${B}_cpp.txt"
  echo "$B C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

  N=$(grep '^target=' "${B}_verification.txt" | cut -d= -f2)
  python3 -I -S verify_cubic12_witness.py "${B}_witness.txt" "${N%/*}" "${N#*/}" > "$T/${B}_wit.txt"
  cmp "$T/${B}_wit.txt" "${B}_witness_verification.txt"
  echo "$B Zhou witness (-I -S, exact Fraction): byte-identical, strictly copositive"
done

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Challenge/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Challenge/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 49 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
