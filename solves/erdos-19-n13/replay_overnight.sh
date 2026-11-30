#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export OMP_NUM_THREADS=2 OMP_THREAD_LIMIT=2
TMPDIR=$(mktemp -d -- "$PWD/replay-work.XXXXXXXX")
export TMPDIR
trap 'rm -r -- "$TMPDIR"' EXIT
flags=(-O3 -std=c++17 -march=native -Wall -Wextra -pedantic)
for b in 6 5; do
    "${CXX:-g++}" "${flags[@]}" -DANCHORS="$b" marked_line.cpp -o "$TMPDIR/color"
    echo "marked line $b" >> "$TMPDIR/report"
    "$TMPDIR/color" > "$TMPDIR/rows-$b"
    cat "$TMPDIR/rows-$b" >> "$TMPDIR/report"
    awk -v b="$b" 'NR>1 {print b, $1, $4}' "$TMPDIR/rows-$b" >> "$TMPDIR/weights"
done
"${CXX:-g++}" "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=all marked_count.cpp -o "$TMPDIR/count"
"$TMPDIR/count" > "$TMPDIR/totals"
tail -n +2 "$TMPDIR/totals" | cmp - "$TMPDIR/weights"
cat "$TMPDIR/totals" >> "$TMPDIR/report"
cmp marked_verification.txt "$TMPDIR/report"
cat "$TMPDIR/report"
python3 -B verify_plane_indices.py > "$TMPDIR/plane-indices"
cmp plane_split_verification.txt "$TMPDIR/plane-indices"
cat "$TMPDIR/plane-indices"
"${CXX:-g++}" "${flags[@]}" plane_refinements.cpp -o "$TMPDIR/plane"
"$TMPDIR/plane" > "$TMPDIR/refinements"
cmp plane_refinement_verification.txt "$TMPDIR/refinements"
cat "$TMPDIR/refinements"
gzip -dc seven.txt.gz > "$TMPDIR/seven"
python3 -B seven.py "$TMPDIR/seven" > "$TMPDIR/seven-python"
"${CXX:-g++}" "${flags[@]}" -fsanitize=undefined -fno-sanitize-recover=all seven.cpp -o "$TMPDIR/check-seven"
"$TMPDIR/check-seven" "$TMPDIR/seven" > "$TMPDIR/seven-cpp"
cmp "$TMPDIR/seven-python" "$TMPDIR/seven-cpp"
cmp seven_verification.txt "$TMPDIR/seven-python"
cat "$TMPDIR/seven-python"
python3 -B one_line.py > "$TMPDIR/one-line"
cmp one_line_verification.txt "$TMPDIR/one-line"
cat "$TMPDIR/one-line"
