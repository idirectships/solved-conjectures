#!/usr/bin/env python3
"""Zero-float exact verification for Cazenave's Featured Section-7 Conjectures (#501193, #112951, Mined (i), and #20829)."""
import math
from fractions import Fraction as F
from itertools import combinations

import networkx as nx
import sympy as sp


def diamond_path(n: int) -> nx.Graph:
    """Two K4-e diamonds on 0..3 and 4..7 joined by a path through 8..n-1."""
    if n < 11:
        raise ValueError("The family certificate requires n >= 11")
    g = nx.Graph()
    for offset in (0, 4):
        g.add_edges_from(combinations(range(offset, offset + 4), 2))
        g.remove_edge(offset, offset + 1)
    nx.add_path(g, [0, *range(8, n), 4])
    return g


def matrices(g: nx.Graph):
    order = sorted(g)
    a = sp.Matrix([[int(g.has_edge(i, j)) for j in order] for i in order])
    return a, sp.diag(*(g.degree(i) for i in order)) - a


def root_intervals(matrix: sp.Matrix):
    """Isolate the real spectrum over Q, with multiplicity, in ascending order."""
    p = matrix.charpoly().as_poly()
    roots = []
    for bounds, multiplicity in p.intervals(eps=sp.Rational(1, 10**10)):
        roots.extend([bounds] * multiplicity)
    assert len(roots) == matrix.rows
    return roots


def negative_pivots(g: nx.Graph, shift: int, scale: int, laplacian: bool) -> int:
    """Exact inertia count of shift*I - scale*M via sparse symmetric Schur elimination over Q."""
    rows = {}
    for i in g:
        row = {j: F(scale if laplacian else -scale) for j in g[i]}
        row[i] = F(shift - (scale * g.degree(i) if laplacian else 0))
        rows[i] = row
    count = 0
    for i in sorted(g):
        row = rows.pop(i)
        pivot = row.pop(i)
        assert pivot != 0
        count += int(pivot < 0)
        for j, b in row.items():
            del rows[j][i]
            for k, c in row.items():
                rows[j][k] = rows[j].get(k, 0) - b * c / pivot
    return count


def exact_counterexamples_20829() -> None:
    print("========================================================================")
    print("PART 1: Exact All-Order Refutation Certificate for #20829 (n >= 11)")
    print("========================================================================")
    g = diamond_path(11)
    end = g.subgraph([0, 1, 2, 3, 8])
    a, l = matrices(end)
    w = sp.Matrix([3, 3, 4, 4, 1])
    assert (w.T * a * w)[0] == 134 and w.dot(w) == 51
    h = sp.Rational(37, 8) * sp.eye(5) - l - sp.diag(0, 0, 0, 0, sp.Rational(9, 5))
    minors = [h[:k, :k].det() for k in range(1, 6)]
    assert all(x > 0 for x in minors)
    assert F(134, 51) + 2 - F(37, 8) == F(1, 408) > 0
    assert F(134, 51) + 2 - F(578, 125) == F(22, 6375) > 0
    print("  Exact 5x5 end-block Sylvester minors:", *minors)
    for n in (11, 12, 40, 2001):
        gn = diamond_path(n)
        assert nx.is_connected(gn) and len(gn) == n and gn.number_of_edges() == n + 3
        assert max(dict(gn.degree()).values()) == 3
        c_adj = negative_pivots(gn, 21, 8, False)
        c_lap = negative_pivots(gn, 37, 8, True)
        assert (c_adj, c_lap) == (2, 0)
        print(f"  n = {n:4d} (m = {n+3:4d}): #eig(A) > 21/8 is {c_adj}, #eig(L) > 37/8 is {c_lap} [PASS]")
    print("  [PASS] #20829 refuted at orders 11, 12, 40, 2001 and algebraically for all n >= 11.")


def exact_atlas_suite() -> None:
    print("\n========================================================================")
    print("PART 2: Exhaustive Zero-Float Atlas Check (#501193, #112951, Mined (i))")
    print("========================================================================")
    checked = 0
    scale = 10**10
    for g in nx.graph_atlas_g():
        n, m = len(g), g.number_of_edges()
        if n < 2 or not nx.is_connected(g):
            continue
        a, l = matrices(g)
        spectrum, lap = root_intervals(a), root_intervals(l)
        rho, t = spectrum[-1], spectrum[-2]
        mu1, mu2 = lap[-1], lap[-2]
        low = high = sp.S.Zero
        for u, v in g.edges():
            product = g.degree(u) * g.degree(v)
            numerator = math.isqrt(scale**2 // product)
            low += sp.Rational(numerator, scale)
            high += sp.Rational(numerator + int(numerator**2 * product != scale**2), scale)
        rank = n - spectrum.count((0, 0))
        assert all(lo > 0 or hi < 0 or lo == hi == 0 for lo, hi in spectrum)
        # Small-order check: #20829 holds strictly on 2 <= n <= 7 (explaining why n<=9 search missed n=11!)
        assert mu1[0] > t[1] + 2
        # Check #501193 + equality iff complete bipartite
        if nx.is_bipartite(g):
            parts = nx.bipartite.color(g)
            b = sum(parts.values())
            complete_bipartite = m == b * (n - b)
        else:
            complete_bipartite = False
        if complete_bipartite:
            x = a.charpoly().as_poly().gen
            assert a.charpoly(x).as_expr().expand() == (x ** (n - 2) * (x**2 - m)).expand()
            assert rank == 2 and all(g.degree(i) * g.degree(j) == m for i, j in g.edges())
        else:
            assert rank * rho[0] > 2 * high
        # Check #112951 and Mined Conjecture (i) + equality iff K_2
        if n == 2:
            assert rho == (1, 1) and low == high == 1 and mu2 == (0, 0)
            assert 2 * low**2 == sp.Integer(m + 1)
        else:
            assert low + mu2[0] > rho[1]
            assert 2 * low**2 > sp.Integer(m + 1)
        checked += 1
    assert checked == 995
    print(f"  Verified all 995 non-isomorphic connected graphs on 2 <= n <= 7 with ZERO floats.")
    print("  Equality in #501193 verified iff G = K_{a,b}; equality in #112951 & Mined (i) iff G = K_2.")
    print("\nALL GATE 4 EXACT-ARITHMETIC CHECKS PASSED.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that exact assertions are enabled.")
    exact_counterexamples_20829()
    exact_atlas_suite()
