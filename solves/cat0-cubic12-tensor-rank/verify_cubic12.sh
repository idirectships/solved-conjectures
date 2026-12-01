#!/bin/sh
# Usage: ./verify_cubic12.sh [Tietze|Durer|TruncTetra ...]  (default: all). Certificates ship gzipped.
set -e
cd "$(dirname "$0")"; T=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined verify_cubic12_cert.cpp -o "$T/vc12"
for w in ${@:-Tietze Durer TruncTetra}; do
  gzip -dc ${w}_cert_data.txt.gz > "$T/${w}.txt"
  python3 -I -S verify_cubic12_cert.py "$T/${w}.txt" --mutate > "$T/${w}_py.txt"
  "$T/vc12" "$T/${w}.txt" --mutate > "$T/${w}_cpp.txt"
  cmp "$T/${w}_py.txt" "$T/${w}_cpp.txt"; cmp "$T/${w}_py.txt" ${w}_verification.txt
  N=$(grep '^target=' ${w}_verification.txt | cut -d= -f2)
  python3 -I -S verify_cubic12_witness.py ${w}_witness.txt ${N%/*} ${N#*/} | cmp - ${w}_witness_verification.txt
  echo "OK $w: Python == C++17 UBSan == ${w}_verification.txt (0 mutant survivors); Zhou witness verified"
done
