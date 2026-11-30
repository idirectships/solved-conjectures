"""Convert short primal/dual and archived-geometry primal/dual fits to certificate text."""
from fractions import Fraction
from math import ceil
from pathlib import Path
import runpy
import sys

Profile = runpy.run_path(str(Path(__file__).with_name("verify_erdos_170_v2.py")))["Profile"]


def polish(path, short, dual):
    rows = [list(map(int, line.split())) for line in Path(path).read_text().splitlines()]
    profile = Profile(iter(rows))
    count, scale = rows[0][3], rows[0][-1]
    if not dual:
        increments = [3]*count
        for i, coeffs in profile.intervals(False):
            increments[i] = max(increments[i], ceil((1-min(coeffs))*scale)+3)
        for row, inc in zip(rows[1:count+1], increments):
            row[2:] = [x+inc for x in row[2:]]
            if short and max(row[2:]) < 1000:
                row[2:] = [0]*3
    merged = [rows[0]]
    for row in rows[1:count+1]:
        if (len(merged) > 1 and row[0] != profile.start and min(row[2:]) == max(row[2:])
                and row[2:] == merged[-1][2:]):
            merged[-1][1] = row[1]
        else:
            merged.append(row)
    merged[0][3] = len(merged)-1
    merged.extend(rows[count+1:])
    if not dual:
        bound, _ = Profile(iter(merged)).coefficient_bound(False)
        if bound <= 1:
            factor = Fraction(1+Fraction(10,scale),bound)
            for row in merged[1:1+merged[0][3]]:
                row[2:] = [ceil(x*factor) for x in row[2:]]
            if merged[0][4]:
                merged[-1][-1] = ceil(merged[-1][-1]*factor)
        if Profile(iter(merged)).coefficient_bound(False)[0] <= 1:
            raise ValueError("missing strict margin")
    for row in merged:
        print(*row)


if __name__ == "__main__":
    if len(sys.argv) != 5:
        raise SystemExit("supply four raw profiles in short primal/dual, archived primal/dual order")
    for i,path in enumerate(sys.argv[1:]):
        polish(path, short=i < 2, dual=bool(i%2))
