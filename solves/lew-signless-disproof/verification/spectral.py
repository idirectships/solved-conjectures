"""Exact Ky Fan comparison for a simple graph's adjacency matrix."""
from itertools import combinations
from math import comb
from functools import cache


@cache
def undecided(m, twice_edges, k):
    # Subtract c*(J-I) and apply the trace-zero Frobenius bound.
    t = m-k+comb(k, 2)
    for c in range(17):
        residual = twice_edges*(256-32*c) + m*(m-1)*c*c
        margin = 16*t-c*(m-k)
        if margin >= 0 and m*margin**2 >= k*(m-k)*residual:
            return False
    return True


def psd(b):
    # Fraction-free symmetric elimination. Each trailing block is a
    # positive multiple of the Schur complement of the eliminated block.
    prev = 1
    for i in range(len(b)):
        pivot = b[i][i]
        if pivot < 0:
            return False
        if pivot == 0:
            if any(b[i][i+1:]):
                return False
            continue
        for j in range(i+1, len(b)):
            left = b[i][j]
            for h in range(j, len(b)):
                value = pivot*b[j][h]-left*b[i][h]
                b[j][h], remainder = divmod(value, prev)
                if remainder:
                    raise ArithmeticError("nonexact Bareiss division")
        prev = pivot
    return True


def compound_pass(g, k):
    m = len(g)
    subsets = list(combinations(range(m), k))
    index = {s:i for i,s in enumerate(subsets)}
    b = [[0]*len(subsets) for _ in subsets]
    for i, s in enumerate(subsets):
        b[i][i] = m-k+comb(k, 2)
        for p, u in enumerate(s):
            for v in range(u+1, m):
                if v in s or not (g[u] >> v & 1):
                    continue
                w = list(s)
                w[p] = v
                q = sum(u < x < v for x in s)
                j = index[tuple(sorted(w))]
                b[i][j] = 1 if q % 2 else -1
    return psd(b)


def bad_ranks(g):
    m = len(g)
    e2 = sum(row.bit_count() for row in g)
    return [k for k in range(2, m+1) if undecided(m, e2, k) and not compound_pass(g, k)]
