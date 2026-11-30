#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for program in rex42_gate verify; do
  "${CXX:-c++}" -std=c++17 -pedantic-errors -O2 -Wall -Wextra -Werror \
      -fsanitize=undefined -fno-sanitize-recover=all "$program.cpp" -o "$work/$program"
  "$work/$program" >> "$work/cpp.txt"
  PYTHONDONTWRITEBYTECODE=1 python3 "$program.py" >> "$work/python.txt"
done
cmp "$work/python.txt" "$work/cpp.txt"
cp "$work/python.txt" verification.txt
cat verification.txt
