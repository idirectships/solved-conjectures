#!/usr/bin/env python3
# Exact-rational verifier: max of sum_{graph edges} P_ij over n-point CAT(0) data <= TARGET < ROOT (Zhou bound).
# Graph, TARGET and ROOT are read from the certificate header.
# Run: python3 -I -S verify_quartic9_cert.py CERT.txt [--mutate] > verification.txt
# Zero floats (AST-checked). Pure integer/Fraction arithmetic.
import sys, ast, itertools
from fractions import Fraction as F
M = 0
PAIRS = []
IDX = {}
def E(i, j): return IDX[(min(i, j), max(i, j))]
CYC = []
NV = 0
TRI = []
EU = []
NAME = ''
YD = 100000000
SPLITD = 1024
TARGET = F(0)
ROOT = F(0)

def setup(name, n, edges, target, root):
    global M, PAIRS, IDX, CYC, NV, TRI, EU, NAME, TARGET, ROOT
    M = n; NAME = name; TARGET = target; ROOT = root
    PAIRS = list(itertools.combinations(range(M), 2))
    IDX = {p: k for k, p in enumerate(PAIRS)}
    NV = len(PAIRS)
    CYC = [E(i, j) for i, j in edges]
    TRI = [(i, j, k) for i, j, k in itertools.permutations(range(M), 3) if j < k]
    EU = []
    for q in itertools.combinations(range(M), 4):
        for a, b, c, d in [(q[0], q[1], q[2], q[3]), (q[0], q[2], q[1], q[3]), (q[0], q[1], q[3], q[2])]:
            EU.append(([E(a, b), E(b, c), E(c, d), E(d, a)], [E(a, c), E(b, d)]))

def ast_check(path):
    t = ast.parse(open(path).read())
    for n in ast.walk(t):
        if isinstance(n, ast.Constant) and type(n.value).__name__ == 'float': raise SystemExit("float literal")
        if isinstance(n, ast.Div): raise SystemExit("true division")
        if isinstance(n, ast.Name) and n.id == 'fl' + 'oat': raise SystemExit("float()")

def row(key, lo, hi, cuts):
    """returns (coeff dict over NP+NP vars (156 for n=13), rhs) for  A z <= b. P_k = k, D_k = NP+k (78+k for n=13)."""
    t = key[0]
    if t == 't':
        i, j, k = TRI[key[1]]
        return {E(i, j): F(-1), E(i, k): F(-1), E(j, k): F(1)}, F(0)
    if t == 'c':
        a = cuts[key[1]]
        r = {}
        for (i, j), k in IDX.items():
            v = 4 * a[i] * a[j]
            if v: r[k] = F(v)
        return r, F(sum(a) ** 2)
    if t == 'g':
        k, s = key[1], key[2]
        tt = lo[k] + (hi[k] - lo[k]) * F(s, 4)
        return {k: 2 * tt, NV + k: F(-1)}, tt * tt
    if t == 'h':
        k = key[1]
        return {NV + k: F(1), k: -(lo[k] + hi[k])}, -lo[k] * hi[k]
    if t == 'e':
        sides, diag = EU[key[1]]
        r = {}
        for k in diag: r[NV + k] = r.get(NV + k, F(0)) + 1
        for k in sides: r[NV + k] = r.get(NV + k, F(0)) - 1
        return r, F(0)
    raise SystemExit("bad key")

def leaf_bound(lo, hi, mult, cuts):
    r = {k: F(0) for k in range(2 * NV)}
    for k in CYC: r[k] += 1
    yb = F(0)
    for key, y in mult:
        if y < 0: raise SystemExit("negative multiplier")
        co, b = row(key, lo, hi, cuts)
        for v, c in co.items(): r[v] -= y * c
        yb += y * b
    tot = yb
    for k in range(NV):
        tot += max(r[k] * lo[k], r[k] * hi[k])
        tot += max(r[NV + k] * lo[k] * lo[k], r[NV + k] * hi[k] * hi[k])
    return tot

def check_key(key, ncut):
    t = key[0]
    n = {'t': 1, 'c': 1, 'g': 2, 'h': 1, 'e': 1}.get(t)
    if n is None or len(key) != n + 1 or min(key[1:]) < 0: raise SystemExit("bad key")
    lim = {'t': len(TRI), 'c': ncut, 'g': NV, 'h': NV, 'e': len(EU)}[t]
    if key[1] >= lim: raise SystemExit("key index out of range")
    if t == 'g' and key[2] > 4: raise SystemExit("bad grid index")

def parse(path):
    L = open(path).read().split('\n')
    p = 0
    w = L[p].split(); p += 1
    if len(w) != 4 or w[0] != 'GRAPH': raise SystemExit("bad graph header")
    name, n, ne = w[1], int(w[2]), int(w[3])
    if not 2 <= n <= 40 or ne < 0: raise SystemExit("bad graph header")
    edges = []
    for _ in range(ne):
        u = L[p].split(); p += 1
        i, j = int(u[0]), int(u[1])
        if not (0 <= i < j < n) or (i, j) in edges: raise SystemExit("bad edge")
        edges.append((i, j))
    w = L[p].split(); p += 1
    if len(w) != 5 or w[0] != 'BOUNDS': raise SystemExit("bad bounds header")
    tg, rt = F(int(w[1]), int(w[2])), F(int(w[3]), int(w[4]))
    if not 0 < tg < rt: raise SystemExit("target must be below root")
    setup(name, n, edges, tg, rt)
    hdr = L[p].split()
    if len(hdr) != 2 or hdr[0] != 'CUTS' or int(hdr[1]) < 0: raise SystemExit("bad header")
    ncut = int(hdr[1]); p += 1
    cuts = []
    for _ in range(ncut):
        a = [int(x) for x in L[p].split()]; p += 1
        if len(a) != M or min(a) < 0: raise SystemExit("bad cut")
        cuts.append(a)
    nodes = []
    while p < len(L) and L[p].strip():
        w = L[p].split(); p += 1
        if w[0] == 'S':
            if len(w) != 3 or not 0 <= int(w[1]) < NV or not 0 < int(w[2]) < SPLITD: raise SystemExit("bad split line")
            nodes.append(('S', int(w[1]), F(int(w[2]), SPLITD)))
        else:
            if w[0] != 'L' or len(w) != 2 or int(w[1]) < 0: raise SystemExit("bad node line")
            n = int(w[1]); mult = []
            if p + n > len(L): raise SystemExit("truncated leaf")
            for _ in range(n):
                u = L[p].split(); p += 1
                key = (u[0],) + tuple(int(x) for x in u[1:-1])
                check_key(key, ncut)
                mult.append((key, F(int(u[-1]), YD)))
            nodes.append(('L', mult))
    return cuts, nodes, edges

def run(cuts, nodes, target=None, report=True):
    if target is None: target = TARGET
    for a in cuts:
        if len(a) != M or min(a) < 0: raise SystemExit('bad cut')
    pos = [0]; stats = {'leaves': 0, 'splits': 0, 'maxb': F(0), 'maxdepth': 0}
    def rec(lo, hi, depth):
        if pos[0] >= len(nodes): raise SystemExit("tree truncated")
        nd = nodes[pos[0]]; pos[0] += 1
        if nd[0] == 'S':
            k, m = nd[1], nd[2]
            if not (0 <= k < NV and lo[k] < m < hi[k]): raise SystemExit("bad split")
            stats['splits'] += 1
            h2 = list(hi); h2[k] = m; l2 = list(lo); l2[k] = m
            rec(lo, h2, depth + 1); rec(l2, hi, depth + 1)
        else:
            b = leaf_bound(lo, hi, nd[1], cuts)
            if b > target: raise SystemExit("LEAF BOUND %s > target" % b)
            stats['leaves'] += 1; stats['maxdepth'] = max(stats['maxdepth'], depth)
            if b > stats['maxb']: stats['maxb'] = b
    rec([F(0)] * NV, [F(1)] * NV, 0)
    if pos[0] != len(nodes): raise SystemExit("trailing nodes")
    return stats

def main():
    ast_check(__file__)
    if len(sys.argv) < 2: raise SystemExit('usage: verify_quartic9_cert.py CERT.txt [--mutate]')
    path = sys.argv[1]
    cuts, nodes, edges = parse(path)
    st = run(cuts, nodes)
    out = ["%s CAT(0) certificate verification (n=%d, edges=%d)" % (NAME, M, len(edges)),
           "cuts=%d splits=%d leaves=%d maxdepth=%d" % (len(cuts), st['splits'], st['leaves'], st['maxdepth']),
           "max_leaf_bound=%d/%d" % (st['maxb'].numerator, st['maxb'].denominator),
           "target=%d/%d" % (TARGET.numerator, TARGET.denominator),
           "root_zhou=%d/%d" % (ROOT.numerator, ROOT.denominator),
           "VERIFIED: max sum_edges P <= %d/%d < %d/%d" % (TARGET.numerator, TARGET.denominator, ROOT.numerator, ROOT.denominator)]
    print("\n".join(out))
    if '--mutate' in sys.argv:
        bad = 0
        def attempt(name, c2, n2, tg=None):
            nonlocal bad
            try: run(c2, n2, tg)
            except SystemExit: return
            bad += 1; sys.stderr.write("MUTANT SURVIVED: %s\n" % name)
        li = [i for i, n in enumerate(nodes) if n[0] == 'L']
        # M1: tighter target
        attempt("target-1/1000", cuts, nodes, TARGET - F(1, 1000) if st['maxb'] > TARGET - F(1, 1000) else st['maxb'] - F(1, 10 ** 9))
        # M2: zero out all multipliers on one leaf
        n2 = list(nodes); n2[li[0]] = ('L', []); attempt("zero-leaf", cuts, n2)
        # M3: drop euler multipliers on a leaf that uses them
        for i in li:
            m = [x for x in nodes[i][1] if x[0][0] != 'e']
            if len(m) != len(nodes[i][1]):
                n2 = list(nodes); n2[i] = ('L', m); attempt("drop-euler", cuts, n2); break
        # M4: move a split point (tree geometry no longer matches multipliers) -> must be rejected or still sound
        n2 = list(nodes)
        for i, n in enumerate(nodes):
            if n[0] == 'S':
                n2[i] = ('S', n[1], F(1, SPLITD) if n[2] != F(1, SPLITD) else F(2, SPLITD)); break
        attempt("move-split", cuts, n2)
        # M5: truncate tree
        attempt("truncate", cuts, nodes[:-1])
        # M6: negative multiplier
        n2 = list(nodes); k0 = nodes[li[0]][1]
        if k0: n2[li[0]] = ('L', [(k0[0][0], -k0[0][1])] + k0[1:]); attempt("neg-mult", cuts, n2)
        # M7: break cut validity
        c2 = [list(c) for c in cuts]; c2[0][0] = -1; attempt("neg-cut", c2, nodes)
        sys.stderr.write("mutants survived: %d\n" % bad)
        if bad: raise SystemExit(1)
if __name__ == '__main__': main()
