"""Spatial B&B certificate generator (HiGHS duals rounded to integers, exact leaf re-check). usage: gen_q1014_cert.py GRAPH TARGET_NUM TARGET_DEN OUT [split_depth]"""
import sys, os, time, itertools, numpy as np
from fractions import Fraction as F
from multiprocessing import Pool
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
sys.path.insert(0, '.')
import verify_q1014_cert as V
import srg_engine as EN

name = sys.argv[1]; TP, TQ = int(sys.argv[2]), int(sys.argv[3]); OUT = sys.argv[4]
import json
_R = {r['name']: r for r in json.load(open('classify_results.json'))}[name]
n = _R['n']; edges = [tuple(e) for e in _R['edges']]; mdl = EN.Model(n, edges)
import zhou3
zhou3.zhou_sand(mdl, dtol=1e-6, maxit=400, per=60)
root = F(_R['zhou_rat'])
TARGET = F(TP, TQ)
V.setup(name, n, edges, TARGET, root)
NV = V.NV
CUTS = [[int(round(x)) for x in a] for a in mdl.cuts]
# integer cuts only (rational-valid); scale float cuts
def tointcut(a):
    ai = [int(round(x * 1000)) for x in a]
    return ai if sum(ai) > 0 else None
CUTS = [c for c in (tointcut(a) for a in mdl.cuts) if c]
TRI, EU = V.TRI, V.EU
cvec = np.zeros(2 * NV); cvec[V.CYC] = -1

def static_rows():
    rows = []; keys = []
    for r, (i, j, k) in enumerate(TRI):
        keys.append(('t', r)); rows.append(({V.E(i, j): -1.0, V.E(i, k): -1.0, V.E(j, k): 1.0}, 0.0))
    for r, (sd, dg) in enumerate(EU):
        co = {}
        for k in dg: co[NV + k] = co.get(NV + k, 0.0) + 1.0
        for k in sd: co[NV + k] = co.get(NV + k, 0.0) - 1.0
        keys.append(('e', r)); rows.append((co, 0.0))
    return keys, rows
SK, SR = static_rows()
def mk(rows):
    import scipy.sparse as sp
    ri, ci, vv, b = [], [], [], []
    for r, (co, rhs) in enumerate(rows):
        for c, v in co.items(): ri.append(r); ci.append(c); vv.append(v)
        b.append(rhs)
    return sp.csr_matrix((vv, (ri, ci)), shape=(len(rows), 2 * NV)), np.array(b)
SA, SB = mk(SR)

def cutrows(cuts, start=0):
    rows = []; keys = []
    for j in range(start, len(cuts)):
        a = cuts[j]; co = {}
        for (i, k), v in V.IDX.items():
            w = 4 * a[i] * a[k]
            if w: co[v] = float(w)
        keys.append(('c', j)); rows.append((co, float(sum(a) ** 2)))
    return keys, rows

def boxrows(lo, hi):
    keys = []; ri = []; ci = []; vv = []; b = []
    r = 0
    for k in range(NV):
        for s in range(5):
            t = float(lo[k] + (hi[k] - lo[k]) * F(s, 4))
            keys.append(('g', k, s)); ri += [r, r]; ci += [k, NV + k]; vv += [2 * t, -1.0]; b.append(t * t); r += 1
    for k in range(NV):
        keys.append(('h', k)); ri += [r, r]; ci += [NV + k, k]; vv += [1.0, -float(lo[k] + hi[k])]; b.append(-float(lo[k] * hi[k])); r += 1
    import scipy.sparse as sp
    return keys, sp.csr_matrix((vv, (ri, ci)), shape=(r, 2 * NV)), np.array(b)

DBG = []
class Worker:
    def __init__(s, cuts):
        s.cuts = [list(c) for c in cuts]; s.base = len(cuts)
        s.ck, s.cr = cutrows(s.cuts); s.CA, s.CB = mk(s.cr) if s.cr else (None, None)
    def addcuts(s, new):
        st = len(s.cuts); s.cuts += new
        k, r = cutrows(s.cuts, st); s.ck += k; s.cr += r; s.CA, s.CB = mk(s.cr)
    def lp(s, lo, hi):
        bk, BA, BB = boxrows(lo, hi)
        keys = SK + s.ck + bk
        A = vstack([SA, s.CA, BA]); b = np.concatenate([SB, s.CB, BB])
        bnds = [(float(lo[k]), float(hi[k])) for k in range(NV)] + [(float(lo[k] ** 2), float(hi[k] ** 2)) for k in range(NV)]
        res = linprog(cvec, A_ub=A, b_ub=b, bounds=bnds, method='highs')
        if res.status == 2:
            import scipy.sparse as sp
            A1 = sp.hstack([A, sp.csr_matrix(-np.ones((A.shape[0], 1)))]).tocsr()
            c1 = np.zeros(2 * NV + 1); c1[-1] = 1
            r1 = linprog(c1, A_ub=A1, b_ub=b, bounds=bnds + [(0, None)], method='highs')
            res = r1; res.infeas = True
        return res, keys
    def solve(s, lo, hi, target):
        for it in range(3):
            res, keys = s.lp(lo, hi)
            if getattr(res, 'infeas', False): return res, -1e9, keys
            v = -res.fun
            if v <= float(target) - 1e-7 or it == 2: return res, v, keys
            P = mdl.Pmat(res.x[:NV]); cs = mdl.sep(P)
            new = []
            for a in cs[:20]:
                ai = tointcut(a)
                if ai and ai not in s.cuts and ai not in new: new.append(ai)
            if not new: return res, v, keys
            s.addcuts(new)
    def rec(s, lo, hi, depth):
        res, v, keys = s.solve(lo, hi, TARGET)
        if res is None: raise RuntimeError('infeasible box (should not happen)')
        if v <= float(TARGET) - 1e-7:
            infe = getattr(res, 'infeas', False)
            mult = []
            for lam in ([1, 10, 100, 1000, 10000, 100000] if infe else [1]):
                mult = []
                for key, m in zip(keys, res.ineqlin.marginals):
                    y = int(round(-m * V.YD * lam))
                    if y > 0: mult.append((key, y))
                eb = V.leaf_bound(lo, hi, [(kk, F(y, V.YD)) for kk, y in mult], s.cuts)
                if eb <= TARGET: return ('L', mult)
            DBG.append((float(v), float(eb)))
            if infe:
                k = max(range(NV), key=lambda q: hi[q] - lo[q]); m = (lo[k] + hi[k]) / 2
                m = F(int(m * V.SPLITD), V.SPLITD)
                if not (lo[k] < m < hi[k]): raise RuntimeError('infeasible box certificate failed')
                h2 = list(hi); h2[k] = m; l2 = list(lo); l2[k] = m
                return ('S', k, m, s.rec(lo, h2, depth + 1), s.rec(l2, hi, depth + 1))
        P = res.x[:NV]; D = res.x[NV:2 * NV]
        gap = np.abs(D - P * P) * np.array([float(h - l) for l, h in zip(lo, hi)])
        k = int(np.argmax(gap))
        m = F(int(round(P[k] * V.SPLITD)), V.SPLITD)
        if not (lo[k] < m < hi[k]): m = F(int((lo[k] + hi[k]) / 2 * V.SPLITD), V.SPLITD)
        if not (lo[k] < m < hi[k]): raise RuntimeError('box too fine')
        h2 = list(hi); h2[k] = m; l2 = list(lo); l2[k] = m
        a = s.rec(lo, h2, depth + 1); b = s.rec(l2, hi, depth + 1)
        return ('S', k, m, a, b)

def job(args):
    path, base = args  # path: list of (k, m, side)
    lo = [F(0)] * NV; hi = [F(1)] * NV
    for k, m, side in path:
        if side == 0: hi[k] = m
        else: lo[k] = m
    w = Worker(base); t = time.time()
    tree = w.rec(lo, hi, len(path))
    return tree, w.cuts[w.base:], time.time() - t

def remap(tree, B, off):
    if tree[0] == 'S': return ('S', tree[1], tree[2], remap(tree[3], B, off), remap(tree[4], B, off))
    return ('L', [((('c', key[1] + off - B) if key[0] == 'c' and key[1] >= B else key), y) for key, y in tree[1]])

if __name__ == '__main__':
    t0 = time.time(); PD = int(sys.argv[5]) if len(sys.argv) > 5 else 4
    base = CUTS; B = len(base)
    # serial top: expand frontier PD levels, using a Worker at each node
    w = Worker(base); frontier = [([], [F(0)] * NV, [F(1)] * NV)]; skel = {}
    def top(path, lo, hi, depth):
        res, v, keys = w.solve(lo, hi, TARGET)
        return res, v
    # build skeleton recursively: node = ('J', path) job or ('S',...) or ('L',...)
    def build(path, lo, hi, depth):
        res, v, keys = w.solve(lo, hi, TARGET)
        if v <= float(TARGET) - 1e-7:
            infe = getattr(res, 'infeas', False)
            for lam in ([1, 10, 100, 1000, 10000, 100000] if infe else [1]):
                mult = [(key, int(round(-m * V.YD * lam))) for key, m in zip(keys, res.ineqlin.marginals) if int(round(-m * V.YD * lam)) > 0]
                if V.leaf_bound(lo, hi, [(kk, F(y, V.YD)) for kk, y in mult], w.cuts) <= TARGET: return ('L', mult)
        if depth >= PD: return ('J', path)
        P = res.x[:NV]; D = res.x[NV:2 * NV]
        gap = np.abs(D - P * P) * np.array([float(h - l) for l, h in zip(lo, hi)])
        k = int(np.argmax(gap)); m = F(int(round(P[k] * V.SPLITD)), V.SPLITD)
        if not (lo[k] < m < hi[k]): m = F(int((lo[k] + hi[k]) / 2 * V.SPLITD), V.SPLITD)
        h2 = list(hi); h2[k] = m; l2 = list(lo); l2[k] = m
        return ('S', k, m, build(path + [(k, m, 0)], lo, h2, depth + 1), build(path + [(k, m, 1)], l2, hi, depth + 1))
    sk = build([], [F(0)] * NV, [F(1)] * NV, 0)
    base = w.cuts; B = len(base)  # top-level cuts become base
    # NOTE: leaves built before later cuts were added index cuts < B: fine
    jobs = []
    def collect(t):
        if t[0] == 'S': collect(t[3]); collect(t[4])
        elif t[0] == 'J': jobs.append(t[1])
    collect(sk); print('top nodes done', time.time() - t0, 'jobs', len(jobs), 'base cuts', B, flush=True)
    with Pool(min(16, max(1, len(jobs)))) as p:
        print('dbg top', DBG[:5], flush=True)
        outs = p.map(job, [(j, base) for j in jobs], chunksize=1)
    allcuts = [list(c) for c in base]; sub = {}
    for j, (tree, newc, tm) in zip(jobs, outs):
        off = len(allcuts); allcuts += newc; sub[tuple(j)] = remap(tree, B, off)
    def fill(t, path=()):
        raise NotImplementedError
    def sub_in(t):
        if t[0] == 'S': return ('S', t[1], t[2], sub_in(t[3]), sub_in(t[4]))
        if t[0] == 'J': return sub[tuple(t[1])]
        return t
    full = sub_in(sk)
    lines = []
    def emit(t):
        if t[0] == 'S': lines.append('S %d %d' % (t[1], t[2] * V.SPLITD)); emit(t[3]); emit(t[4])
        else:
            lines.append('L %d' % len(t[1]))
            for key, y in t[1]: lines.append(' '.join(str(x) for x in key) + ' %d' % y)
    emit(full)
    with open(OUT, 'w') as f:
        f.write('GRAPH %s %d %d\n' % (name.replace('(', '_').replace(')', '').replace(',', '_'), n, len(edges)))
        for i, j in edges: f.write('%d %d\n' % (i, j))
        f.write('BOUNDS %d %d %d %d\n' % (TARGET.numerator, TARGET.denominator, root.numerator, root.denominator))
        f.write('CUTS %d\n' % len(allcuts))
        for a in allcuts: f.write(' '.join(map(str, a)) + '\n')
        f.write('\n'.join(lines) + '\n')
    print('wrote', OUT, 'cuts', len(allcuts), 'lines', len(lines), 'time', time.time() - t0)
