#!/usr/bin/env python3
"""Classify all connected cubic graphs on n<=10 vertices: max-cut vs Zhou copositive LP.

Stage 1 (this file): enumerate (closure under 2-switches, dedupe by isomorphism, count check
1,2,5,19), exact max-cut, Zhou LP (triangle rows + copositive cuts a^T(J-2P)a>=0, with EXACT
copositivity separation over all supports, plus a {0..3}^n warm start).
Run:  python -I classify_cubic10.py [--json out.json]     (needs numpy, scipy, networkx)
"""
import itertools, json, sys, time, argparse
import numpy as np
import networkx as nx
from scipy.optimize import linprog

EXPECT = {4: 1, 6: 2, 8: 5, 10: 19}

def cubic_graphs(n):
    """All cubic graphs on n vertices (incl. disconnected) via 2-switch closure from a seed."""
    seed = nx.circulant_graph(n, [1, n // 2]) if n % 2 == 0 else None   # Moebius ladder is cubic
    seen = [seed]; frontier = [seed]
    while frontier:
        nxt = []
        for G in frontier:
            E = list(G.edges())
            for (a, b), (c, d) in itertools.combinations(E, 2):
                for (x, y, z, w) in ((a, c, b, d), (a, d, b, c)):  # swap to edges x-y, z-w
                    if len({a, b, c, d}) < 4 or G.has_edge(x, y) or G.has_edge(z, w): continue
                    H = G.copy(); H.remove_edges_from([(a, b), (c, d)]); H.add_edges_from([(x, y), (z, w)])
                    if not any(nx.faster_could_be_isomorphic(H, S) and nx.is_isomorphic(H, S) for S in seen):
                        seen.append(H); nxt.append(H)
        frontier = nxt
    return seen

def connected_cubic(n):
    return [G for G in cubic_graphs(n) if nx.is_connected(G)]

def maxcut(n, E):
    best = 0
    for mask in range(1 << (n - 1)):
        best = max(best, sum(((mask >> i) & 1) != ((mask >> j) & 1) for i, j in E))
    return best

class Idx:
    def __init__(s, n):
        s.n = n; s.pairs = list(itertools.combinations(range(n), 2))
        s.ix = {p: k for k, p in enumerate(s.pairs)}; s.m = len(s.pairs)
    def __call__(s, i, j): return s.ix[(i, j) if i < j else (j, i)]

def metric_rows(I):
    rows = []
    for i, j, k in itertools.combinations(range(I.n), 3):
        for a, b, c in ((i, j, k), (j, i, k), (k, i, j)):
            r = np.zeros(I.m); r[I(b, c)] = 1; r[I(a, b)] -= 1; r[I(a, c)] -= 1; rows.append(r)
    return np.array(rows)

def grid_vectors(n, top=3):
    V = np.array(list(itertools.product(range(top + 1), repeat=n)), dtype=np.float64)
    return V[V.sum(1) > 0]

def separate(P, I, supports, tol=1e-9):
    """Exact copositivity test of M=J-2P (diag 1). Return list of (violation, a>=0) for negative-min supports."""
    n = I.n; M = np.ones((n, n)) - 2 * np.eye(n) * 0
    for (i, j), k in I.ix.items(): M[i, j] = M[j, i] = 1 - 2 * P[k]
    out = []
    for S in supports:
        MS = M[np.ix_(S, S)]
        try: y = np.linalg.solve(MS, np.ones(len(S)))
        except np.linalg.LinAlgError: continue
        if (y < -1e-12).all():                       # a=-y>0 gives a^T M a = 1/sum(y) < 0
            a = np.zeros(n); a[list(S)] = -y / (-y).sum()
            out.append((float(a @ M @ a), a))
    out.sort(key=lambda t: t[0])
    return out

def int_cut(a, K=12):
    """Round direction a>=0 to an integer vector (any a>=0 is a VALID cut; rounding only changes strength)."""
    b = np.rint(a / a.max() * K).astype(int)
    return b if b.sum() > 0 else None

def zhou(n, E, rounds=600, tol=1e-9, full=False):
    I = Idx(n); Es = {tuple(sorted(e)) for e in E}
    c = -np.array([1.0 if p in Es else 0.0 for p in I.pairs]); Mr = metric_rows(I)
    V = grid_vectors(n); S2 = V.sum(1) ** 2
    pm = np.stack([V[:, i] * V[:, j] for (i, j) in I.pairs], axis=1)
    supports = [S for k in range(2, n + 1) for S in itertools.combinations(range(n), k)]
    cuts = []; seen = set()
    for rd in range(rounds):
        A = np.vstack([Mr] + [np.array([4.0 * a[i] * a[j] for (i, j) in I.pairs])[None] for a in cuts])
        b = np.concatenate([np.zeros(len(Mr)), [float(a.sum() ** 2) for a in cuts]])
        r = linprog(c, A_ub=A, b_ub=b, bounds=[(0, 1)] * I.m, method="highs"); P = r.x
        viol = S2 - 4 * pm @ P; order = np.argsort(viol)[:20]
        new = [V[k].astype(int) for k in order if viol[k] < -tol]
        if not new:
            for v, a in separate(P, I, supports)[:20]:
                if v < -tol:
                    new.append(a)
        new = [a for a in new if tuple(np.round(a / a.max(), 7)) not in seen]
        if not new: break
        for a in new: seen.add(tuple(np.round(a / a.max(), 7))); cuts.append(np.asarray(a, float))
    # certify final: exact separation finds nothing violated beyond tol
    resid = min([v for v, _ in separate(P, I, supports)[:1]] + [0.0])
    if full: return -r.fun, resid, len(cuts), rd + 1, I, A, b, cuts
    return -r.fun, resid, len(cuts), rd + 1

def main():
    ap = argparse.ArgumentParser(); ap.add_argument("--json"); ap.add_argument("--only-n", type=int)
    a = ap.parse_args(); rows = []
    for n in (4, 6, 8, 10):
        if a.only_n and a.only_n != n: continue
        Gs = connected_cubic(n)
        assert len(Gs) == EXPECT[n], (n, len(Gs))
        for gi, G in enumerate(Gs):
            E = sorted(tuple(sorted(e)) for e in G.edges()); t = time.time()
            mc = maxcut(n, E); z, resid, nc, nr = zhou(n, E)
            rows.append(dict(n=n, idx=gi, edges=E, girth=nx.girth(G), maxcut=mc, zhou=z, resid=resid, cuts=nc,
                             gap=z - mc, strict=bool(z > mc + 1e-7)))
            print(f"n={n} #{gi} girth={rows[-1]['girth']} maxcut={mc} Zhou={z:.9f} gap={z-mc:+.3e} "
                  f"cuts={nc} resid={resid:.1e} ({time.time()-t:.0f}s)", flush=True)
    print("totals:", {n: sum(r['n'] == n for r in rows) for n in (4, 6, 8, 10)}, "strict:", sum(r['strict'] for r in rows))
    if a.json: json.dump(rows, open(a.json, "w"), indent=1)

if __name__ == "__main__": main()
