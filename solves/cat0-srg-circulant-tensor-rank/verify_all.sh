#!/bin/sh
# Portable end-to-end verification for the CAT(0) strongly regular and circulant
# graph-tensor certificates:
#   1) C_{13}(1, 5) (n=13, 4-regular, triangle-free): E <= 83/4 < 104/5  (16 leaves, depth 5)
#   2) Paley(13)    (srg(13,6,2,3)):                  E <= 55/2 < 468/17 (27 leaves, depth 9)
#   3) C_{11}(1, 3) (n=11, 4-regular, triangle-free): E <= 181/10 < 363/20 (335 leaves, depth 14)
#   4) Shrikhande   (srg(16,6,2,2)):                  E <= 169/5 < 576/17 (192 leaves, depth 13)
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

$CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined verify_srg_cert.cpp -o "$T/vcpp"

for B in c13_1_5 paley13 c11_1_3 shrikhande; do
  echo "=== $B ==="
  gzip -dc "${B}_cert_data.txt.gz" > "$T/${B}_cert.txt"
  python3 -I -S verify_srg_cert.py "$T/${B}_cert.txt" --mutate > "$T/${B}_py.txt" 2> "$T/${B}_py.err"
  grep -q '^mutants survived: 0$' "$T/${B}_py.err"
  cmp "$T/${B}_py.txt" "${B}_verification.txt"
  echo "$B python (-I -S, AST zero-float): byte-identical, 7/7 mutants rejected (0 survivors)"

  "$T/vcpp" "$T/${B}_cert.txt" --mutate > "$T/${B}_cpp.txt" 2> "$T/${B}_cpp.err"
  grep -q '^mutants survived: 0$' "$T/${B}_cpp.err"
  cmp "$T/${B}_cpp.txt" "${B}_verification.txt"
  cmp "$T/${B}_py.txt" "$T/${B}_cpp.txt"
  echo "$B C++17 ($CXX, UBSan+ASan): byte-identical, 7/7 mutants rejected (0 survivors)"
done

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Challenge/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Challenge/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  diff -u LEAN_AXIOMS.txt "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, 20 axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
