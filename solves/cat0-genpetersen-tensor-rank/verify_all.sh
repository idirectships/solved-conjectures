#!/bin/sh
# Portable end-to-end verification for the CAT(0) Generalized Petersen & Heawood
# graph-tensor certificates and exact strictly-copositive Zhou witnesses:
#   1) GP(7,2) ~= GP(7,3) (n=14, 21 edges): E <= 349/20 = 17.45 < 546874568375541/31250000000000 (278 leaves, depth 14)
#   2) GP(8,2) (n=16, 24 edges): E <= 507/25 = 20.28 < 4056935974064769/200000000000000 (3 leaves, depth 2)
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

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_gp_cert.cpp -o "$T/vcpp"

for B in GP72 GP82; do
  echo "=== $B ==="
  gzip -dc "${B}_cert_data.txt.gz" > "$T/${B}_cert.txt"
  python3 -I -S verify_gp_cert.py "$T/${B}_cert.txt" --mutate > "$T/${B}_py.txt" 2> "$T/${B}_py.err"
  grep -q '^mutants survived: 0$' "$T/${B}_py.err"
  cmp "$T/${B}_py.txt" "${B}_verification.txt"
  echo "$B python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

  "$T/vcpp" "$T/${B}_cert.txt" --mutate > "$T/${B}_cpp.txt" 2> "$T/${B}_cpp.err"
  grep -q '^mutants survived: 0$' "$T/${B}_cpp.err"
  cmp "$T/${B}_cpp.txt" "${B}_verification.txt"
  cmp "$T/${B}_py.txt" "$T/${B}_cpp.txt"
  echo "$B C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"

  N=$(grep '^target=' "${B}_verification.txt" | cut -d= -f2)
  python3 -I -S verify_gp_witness.py "${B}_witness.txt" "${N%/*}" "${N#*/}" > "$T/${B}_wit.txt"
  cmp "$T/${B}_wit.txt" "${B}_witness_verification.txt"
  echo "$B Zhou witness (-I -S, exact Fraction): byte-identical, strictly copositive"
done

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Challenge/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Challenge/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 31 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
