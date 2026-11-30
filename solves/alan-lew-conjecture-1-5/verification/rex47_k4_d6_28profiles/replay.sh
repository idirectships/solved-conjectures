#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmpbase=${TMPDIR:-/tmp}
stage=$(mktemp -d "$tmpbase/rex47.XXXXXXXX")
trap 'rm -rf "$stage"' EXIT
"${CXX:-c++}" -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined \
  -fno-sanitize-recover=all verify.cpp -o "$stage/verify"
python3 -B verify.py > "$stage/python.txt"
"$stage/verify" > "$stage/cpp.txt"
cp verification.txt "$stage/reference.txt"
(
  cd "$stage"
  cmp python.txt cpp.txt
  cmp python.txt reference.txt
  cat python.txt
)
