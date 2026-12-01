#!/bin/sh
# Portable end-to-end verification for the Odd Antiprisms A5 = C10(1,2) & A7 = C14(1,2)
# CAT(0) CN4 graph-tensor certificates and exact strictly-copositive Zhou witnesses:
#   A5 = C10(1,2) (n=10, 20 edges, 4-regular):
#     E <= 74/5 = 14.8 < 14875632637352507/1000000000000000 (~14.875633) (1,804 leaves, depth 29)
#   A7 = C14(1,2) (n=14, 28 edges, 4-regular):
#     E <= 209/10 = 20.9 < 10499989911000989/500000000000000 (~20.999980) (1,393 leaves, depth 16)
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

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_q1014_cert.cpp -o "$T/vcpp"

for w in A5 A7; do
  echo "=== $w ==="
  gzip -dc "${w}_cert_data.txt.gz" > "$T/${w}_cert.txt"
  python3 -I -S verify_q1014_cert.py "$T/${w}_cert.txt" --mutate > "$T/${w}_py.txt" 2> "$T/${w}_py.err"
  grep -q '^mutants survived: 0$' "$T/${w}_py.err"
  cmp "$T/${w}_py.txt" "${w}_verification.txt"
  echo "$w python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

  "$T/vcpp" "$T/${w}_cert.txt" --mutate > "$T/${w}_cpp.txt" 2> "$T/${w}_cpp.err"
  grep -q '^mutants survived: 0$' "$T/${w}_cpp.err"
  cmp "$T/${w}_cpp.txt" "${w}_verification.txt"
  cmp "$T/${w}_py.txt" "$T/${w}_cpp.txt"
  echo "$w C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

  N=$(grep '^target=' "${w}_verification.txt" | cut -d= -f2)
  python3 -I -S verify_q1014_witness.py "${w}_witness.txt" "${N%/*}" "${N#*/}" > "$T/${w}_wit.txt"
  cmp "$T/${w}_wit.txt" "${w}_witness_verification.txt"
  echo "$w Zhou witness (-I -S, exact Fraction): byte-identical, strictly copositive"
done

for w in A6 Cubocta; do
  echo "=== $w (Zhou witness only) ==="
  python3 -I -S verify_q1014_witness.py "${w}_witness.txt" 17999 1000 > "$T/${w}_wit.txt"
  cmp "$T/${w}_wit.txt" "${w}_witness_verification.txt"
  echo "$w Zhou witness (-I -S, exact Fraction): byte-identical, strictly copositive (Zhou >= 17.999)"
done

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Antiprisms/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Antiprisms/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 36 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
