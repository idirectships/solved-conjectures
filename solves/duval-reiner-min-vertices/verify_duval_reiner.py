#!/usr/bin/env python3
"""Exact certificates for the Duval–Reiner search. Python 3, standard library."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def gram(facets):
    """Signed facet Gram from oriented boundary columns."""
    cols = [{f[:i] + f[i + 1 :]: (-1) ** i for i in range(len(f))} for f in facets]
    return [
        [sum(s * b.get(face, 0) for face, s in a.items()) for b in cols] for a in cols
    ]


def charpoly(a):
    """Schur bordering at infinity, with monic coefficients in descending order."""
    p = [1]
    for j, row in enumerate(a):
        # At this step A is the leading j-by-j minor, b is its border.
        b = row[:j]
        v = b
        moments = []
        for h in range(j):
            moments.append(sum(x * y for x, y in zip(b, v)))
            if h + 1 < j:
                v = [sum(x * y for x, y in zip(r, v)) for r in a[:j]]
        q = [1] + [p[i + 1] - row[j] * p[i] for i in range(j)] + [-row[j] * p[j]]
        for i in range(j):
            q[i + 2] -= sum(p[h] * moments[i - h] for h in range(i + 1))
        p = q
    return tuple(p)


def divide_linear(p, x):
    q = [p[0]]
    for c in p[1:-1]:
        q.append(c + q[-1] * x)
    return q, p[-1] + q[-1] * x


def value(p, x, den):
    """den**deg(p) * p(x/den), an integer."""
    y, power = p[0], 1
    for c in p[1:]:
        power *= den
        y = y * x + c * power
    return y


@lru_cache(maxsize=16000)
def root_boxes(poly, n, den):
    """Sorted closed root enclosures, in units of 1/den, with multiplicity."""
    p = poly
    boxes = []
    for i in range(n + 1):
        while len(p) > 1:
            q, rem = divide_linear(p, i)
            if rem:
                break
            boxes.append((i * den, i * den))
            p = q
    if len(p) > 1:
        # Real-rootedness makes Descartes exact on p(t+x). Signs are those
        # of successive derivatives. A monic integer polynomial has no
        # nonintegral rational roots, so none of these endpoints is a root.
        derivatives = [p]
        while len(derivatives[-1]) > 1:
            d = derivatives[-1]
            derivatives.append([c * (len(d) - 1 - i) for i, c in enumerate(d[:-1])])

        def above(x):
            signs = [value(d, x, den) for d in derivatives]
            signs = [s > 0 for s in signs if s]
            return sum(sign != signs[i - 1] for i, sign in enumerate(signs) if i)

        def split(lo, hi, left, right):
            if left == right:
                return
            if hi - lo == 1:
                boxes.extend([(lo, hi)] * (left - right))
                return
            mid = (lo + hi) // 2
            middle = above(mid)
            require(right <= middle <= left, "inconsistent root counts")
            split(lo, mid, left, middle)
            split(mid, hi, middle, right)

        left, right = above(0), above(n * den)
        require((left, right) == (len(p) - 1, 0), "spectrum outside vertex bound")
        split(0, n * den, left, right)
    require(len(boxes) == len(poly) - 1, "root count")
    return tuple(sorted(boxes, reverse=True))


def failures(p, degrees, n):
    """Certify every index. Use the known trace to bound the opposite tail."""
    m = len(p) - 1
    if not m:
        return ()
    total = -p[1]
    require(sum(degrees) == total, "trace disagrees with vertex degrees")
    bounds = [sum(min(k, d) for d in degrees) for k in range(1, m + 1)]
    for den in (1, 16, 256, 16384, 1 << 24):
        boxes = root_boxes(p, n, den)
        total_lo = sum(lo for lo, _ in boxes)
        total_hi = sum(hi for _, hi in boxes)
        lo = hi = 0
        bad = []
        for k, ((low, high), bound) in enumerate(zip(boxes, bounds), 1):
            lo += low
            hi += high
            if min(hi, total * den - total_lo + lo) <= bound * den:
                continue
            if max(lo, total * den - total_hi + hi) > bound * den:
                bad.append(k)
            else:
                break
        else:
            return tuple(bad)
    raise ArithmeticError(f"unresolved comparison at k={k}: {p}, {degrees}")


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def inspect_family(facets, g, mask, n):
    ids = list(indices(mask))
    a = [[g[i][j] for j in ids] for i in ids]
    degrees = Counter(v for i in ids for v in facets[i])
    return failures(charpoly(a), tuple(degrees.values()), n)


def orbit_reps(n, facets):
    """Enumerate all subsets up to vertex relabeling (also for mixed-size patterns)."""
    pos = {f: i for i, f in enumerate(facets)}
    cut = len(facets) // 2

    def table(images):
        out = [0]
        for image in images:
            out += [x | (1 << image) for x in out]
        return out

    # Adjacent transpositions generate the symmetric group. Split the bitmask
    # in two to apply each permutation in constant time.
    actions = []
    for vertex in range(n - 1):
        perm = list(range(n))
        perm[vertex], perm[vertex + 1] = perm[vertex + 1], perm[vertex]
        images = [pos[tuple(sorted(perm[v] for v in f))] for f in facets]
        actions.append((table(images[:cut]), table(images[cut:])))
    seen = bytearray(1 << len(facets))
    low_mask = (1 << cut) - 1
    for mask in range(len(seen)):
        if seen[mask]:
            continue
        seen[mask] = 1
        stack = [mask]
        while stack:
            current = stack.pop()
            low, high = current & low_mask, current >> cut
            for left, right in actions:
                image = left[low] | right[high]
                if not seen[image]:
                    seen[image] = 1
                    stack.append(image)
        yield mask
    require(all(seen), "incomplete orbit cover")


# Huang's F15, in the order used for the two set-complement witnesses.
SEED = [
    (0, 2, 3),
    (0, 2, 5),
    (0, 2, 6),
    (0, 3, 5),
    (0, 3, 6),
    (1, 2, 3),
    (1, 2, 5),
    (1, 2, 6),
    (1, 3, 5),
    (1, 3, 6),
    (2, 3, 4),
    (2, 3, 5),
    (2, 3, 6),
    (2, 5, 6),
    (3, 4, 5),
]


QUINTIC = (1, -16, 91, -224, 233, -84)


def degree_list(facets, n):
    counts = Counter(v for f in facets for v in f)
    return tuple(counts[i] for i in range(n))


def verify_witnesses(mutate):
    g = gram(SEED)
    p = charpoly(g)
    for root in (0, 0, 0, 0, 2, 4, 4, 6, 6, 7):
        p, rem = divide_linear(p, root)
        require(rem == 0, f"missing factor x-{root}")
    require(tuple(p) == QUINTIC, "quintic factor")
    require(
        [value(p, x, 1) for x in range(8)] == [-84, 1, -10, 3, 16, -19, -54, 175],
        "root locations",
    )
    require(
        value(p, 46, 55) == 1392346 and value(p, 64, 55) == -14156,
        "short rational certificate",
    )

    cases = [
        (2, 7, (5, 5, 10, 10, 2, 7, 6), (8, 9), (41, 43)),
        (3, 7, (10, 10, 5, 5, 13, 8, 9), (6, 7), (40, 45)),
        (4, 8, (10, 10, 5, 5, 13, 8, 9, 15), (6, 7), (46, 52)),
    ]
    den = 1 << 20
    smallest = root_boxes(QUINTIC, 7, den)[-2:]
    require(smallest == ((1220158, 1220159), (876787, 876788)), "two smallest roots")
    seed_degrees = degree_list(SEED, 7)
    conjugate = tuple(
        sum(d >= j for d in seed_degrees) for j in range(1, max(seed_degrees) + 1)
    )
    require(conjugate == (7, 7, 6, 6, 6, 4, 3, 2, 2, 2), "conjugate degree sequence")
    for r, n, expected_deg, expected_bad, expected_bounds in cases:
        if r == 2:
            facets = SEED
        else:
            facets = [tuple(v for v in range(n) if v not in f) for f in SEED]
        require(
            len(set(facets)) == 15 and all(len(f) == r + 1 for f in facets),
            "facet count or dimension",
        )
        degrees = degree_list(facets, n)
        require(degrees == expected_deg and min(degrees) > 0, "vertex support")
        matrix = gram(facets)
        if r > 2:
            signs = [(-1) ** sum(f) for f in SEED]
            for i, row in enumerate(matrix):
                for j, entry in enumerate(row):
                    require(
                        entry == signs[i] * signs[j] * (n * (i == j) - g[i][j]),
                        "signed facet complement identity",
                    )
        pol = charpoly(matrix)
        bad = failures(pol, degrees, n)
        require(bad == expected_bad, "failed indices")
        boxes = root_boxes(pol, n, den)
        for k, expected in zip(bad, expected_bounds):
            degree_bound = sum(min(k, d) for d in degrees)
            require(degree_bound == expected, "degree partial sum")
            # Use whichever endpoint (top sum or trace minus bottom) is tighter.
            trace = sum(degrees)
            lower = max(
                sum(low for low, _ in boxes[:k]),
                trace * den - sum(h for _, h in boxes[k:]),
            )
            upper = min(
                sum(h for _, h in boxes[:k]),
                trace * den - sum(low for low, _ in boxes[k:]),
            )
            require(
                Fraction(lower, den) - expected > Fraction(1, 5200)
                and Fraction(upper, den) - expected < Fraction(1, 5000),
                "defect enclosure",
            )
        print(
            f"r={r}, n={n}, m=15: failures {bad}, bounds {expected_bounds}, "
            "1/5200 < defect < 1/5000",
            flush=True,
        )

        verify_deletions(facets, matrix, r, n, mutate and r == 3)


def verify_vertex_minima():
    for r, n, expected in [(2, 6, 2136), (3, 6, 156), (4, 7, 1044)]:
        facets = list(combinations(range(n), r + 1))
        g = gram(facets)
        count = 0
        for mask in orbit_reps(n, facets):
            require(not inspect_family(facets, g, mask, n), f"failure {r, n, mask}")
            count += 1
        require(count == expected, "orbit count")
        print(
            f"r={r}, n={n}: {1 << len(facets):,} labeled families, "
            f"{count:,} orbits, zero violations",
            flush=True,
        )


def verify_deletions(facets, matrix, r, n, include_full):
    full = (1 << len(facets)) - 1
    # The negative control extends the loop by one known violating family.
    for mask in range(full + int(include_full)):
        bad = inspect_family(facets, matrix, mask, n)
        require(not bad, f"r={r}, n={n}, deletion mask {mask}: failures {bad}")
    print(f"r={r}, n={n}: {full:,} proper subfamilies, zero violations", flush=True)


def verify_twin_search():
    # 5,6 are interchangeable and no triangle contains both. On vertices
    # 0,...,4 choose the common link (pairs) and the core triangles freely.
    patterns = list(combinations(range(5), 2)) + list(combinations(range(5), 3))
    facets = []
    expansions = []
    for f in patterns:
        start = len(facets)
        facets.extend([f + (5,), f + (6,)] if len(f) == 2 else [f])
        expansions.append((1 << len(facets)) - (1 << start))
    g = gram(facets)
    count = 0
    hits = []
    for mask in orbit_reps(5, patterns):
        count += 1
        sub = sum(expansions[i] for i in indices(mask))
        bad = inspect_family(facets, g, sub, 7)
        if bad:
            hits.append(([facets[i] for i in indices(sub)], bad))
    require(count == 10688 and len(hits) == 1, "twin search tally")
    winner, bad = hits[0]
    require(bad == (8, 9), "twin search indices")
    # Match the result discovered on five core labels to the cited seed.
    seed = set(SEED)
    for core in permutations(range(2, 7)):
        perm = core + (0, 1)
        if {tuple(sorted(perm[v] for v in f)) for f in winner} == seed:
            break
    else:
        raise ArithmeticError("twin search winner differs from the seed")
    print(
        f"Twin search: {1 << len(patterns):,} choices, {count:,} core orbits, "
        "one violating orbit (Huang F15)",
        flush=True,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="include the full dimension-3 witness in its deletion scan")
    args = parser.parse_args()
    try:
        verify_witnesses(args.mutate)
        verify_vertex_minima()
        verify_twin_search()
    except ArithmeticError as error:
        sys.exit(f"FAIL: {error}")
    print("PASS")
