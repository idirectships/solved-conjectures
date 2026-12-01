#!/bin/sh
# Usage: ./verify_srg.sh [c13_1_5|paley13|c11_1_3|shrikhande ...]  (default: all four). Certificates ship gzipped.
set -e
cd "$(dirname "$0")"
T=$(mktemp -d)
c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined verify_srg_cert.cpp -o $T/vcpp
for B in ${@:-c13_1_5 paley13 c11_1_3 shrikhande}; do
  gzip -dc ${B}_cert_data.txt.gz > $T/${B}_cert.txt
  python3 -I -S verify_srg_cert.py $T/${B}_cert.txt --mutate > $T/${B}_py.txt
  $T/vcpp $T/${B}_cert.txt --mutate > $T/${B}_cpp.txt
  cmp $T/${B}_py.txt $T/${B}_cpp.txt
  cmp $T/${B}_py.txt ${B}_verification.txt
  echo "OK $B: python and C++ byte-identical to ${B}_verification.txt (0 mutant survivors)"
done
rm -rf $T
