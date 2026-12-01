#!/bin/sh
# Usage: ./verify_q1014.sh [A5 A7 Cubocta ...]  (default: every *_cert_data.txt.gz present). Certificates ship gzipped.
set -e
cd "$(dirname "$0")"; T=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined verify_q1014_cert.cpp -o "$T/vq"
LIST=${@:-$(ls *_cert_data.txt.gz | sed 's/_cert_data.txt.gz//')}
for w in $LIST; do
  gzip -dc ${w}_cert_data.txt.gz > "$T/${w}.txt"
  python3 -I -S verify_q1014_cert.py "$T/${w}.txt" --mutate > "$T/${w}_py.txt"
  "$T/vq" "$T/${w}.txt" --mutate > "$T/${w}_cpp.txt"
  cmp "$T/${w}_py.txt" "$T/${w}_cpp.txt"; cmp "$T/${w}_py.txt" ${w}_verification.txt
  N=$(grep '^target=' ${w}_verification.txt | cut -d= -f2)
  python3 -I -S verify_q1014_witness.py ${w}_witness.txt ${N%/*} ${N#*/} | cmp - ${w}_witness_verification.txt
  echo "OK $w: Python == C++17 UBSan == ${w}_verification.txt (0 mutant survivors); Zhou witness verified"
done
# Zhou-only witnesses (no CN4 certificate): sum_E P must exceed 17.999
for w in Cubocta A6; do
  python3 -I -S verify_q1014_witness.py ${w}_witness.txt 17999 1000 | cmp - ${w}_witness_verification.txt
  echo "OK $w: Zhou witness verified (Zhou_true >= 17.999)"
done
