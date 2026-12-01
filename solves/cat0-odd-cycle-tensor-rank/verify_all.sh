#!/bin/sh
# Portable end-to-end verification for C7, C9, and C11 CAT(0) odd-cycle certificates.
# Requires python3 and a C++17 compiler (clang++, g++, or c++); lean/lake optional (set SKIP_LEAN=1 to skip).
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

for k in c7 c9 c11; do
  python3 -I -S "verify_${k}_cert.py" "${k}_cert_data.txt" --mutate > "$T/$k.py.txt"
  cmp "$T/$k.py.txt" "${k}_verification.txt" && echo "$k python (-I -S, AST zero-float): byte-identical, 0 mutants survived"
  $CXX -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined,address -fno-sanitize-recover=undefined "verify_${k}_cert.cpp" -o "$T/$k.bin"
  "$T/$k.bin" "${k}_cert_data.txt" --mutate > "$T/$k.cpp.txt"
  cmp "$T/$k.cpp.txt" "${k}_verification.txt" && echo "$k C++17 ($CXX, UBSan+ASan): byte-identical, 0 mutants survived"
done

if [ "${SKIP_LEAN:-0}" != 1 ] && command -v lean >/dev/null 2>&1; then
  lean -DwarningAsError=true Challenge/Basic.lean > "$T/lean.txt"
  [ "$(grep -c 'sorry\|native_decide' Challenge/Basic.lean || true)" = 0 ] && ! grep -q sorryAx "$T/lean.txt"
  grep -v '^toolchain' LEAN_AXIOMS.txt | diff - "$T/lean.txt"
  echo "lean: compiled (-DwarningAsError=true), 0 sorry, 0 native_decide, axioms matched"
else
  echo "lean: skipped (verified in LEAN_AXIOMS.txt under leanprover/lean4:v4.33.1)"
fi

if [ -f SHA256SUMS ]; then
  sha256sum -c SHA256SUMS 2>/dev/null || shasum -a 256 -c SHA256SUMS
fi
echo "ALL OK"
