"""Generic graph engine: max-cut, Zhou copositive LP, CAT(0) CN/Euler 4-point root LP, NLP lower search."""
import itertools, sys, time
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import lil_matrix, csr_matrix

# ---------- graphs ----------
def circulant(n, S):
    E = set()
    for i in range(n):
        for s in S:
            E.add(tuple(sorted((i, (i + s) % n))))
    return n, sorted(E)

def paley(q):
    if q == 9:  # K3 box K3
        V = [(a, b) for a in range(3) for b in range(3)]
        E = [(i, j) for i in range(9) for j in range(i + 1, 9)
             if (V[i][0] == V[j][0]) != (V[i][1] == V[j][1])]
        return 9, E
    sq = {(x * x) % q for x in range(1, q)}
    return circulant(q, sorted(sq))

def clebsch():  # folded 5-cube: vertices F2^4, x~y iff x^y in {e1..e4, 1111}
    gens = [1, 2, 4, 8, 15]
    return 16, [(i, j) for i in range(16) for j in range(i + 1, 16) if (i ^ j) in gens]

def shrikhande():  # Cayley graph Z4xZ4, connection {±(1,0),±(0,1),±(1,1)}
    V = [(a, b) for a in range(4) for b in range(4)]
    C = {(1, 0), (3, 0), (0, 1), (0, 3), (1, 1), (3, 3)}
    return 16, [(i, j) for i in range(16) for j in range(i + 1, 16)
                if ((V[i][0] - V[j][0]) % 4, (V[i][1] - V[j][1]) % 4) in C]

def petersen():
    E = [(i, (i + 1) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)] + \
        [(5 + i, 5 + (i + 2) % 5) for i in range(5)]
    return 10, sorted({tuple(sorted(e)) for e in E})

def cycle(n): return circulant(n, [1])

GRAPHS = {
    'C7': lambda: cycle(7), 'C9': lambda: cycle(9), 'C11': lambda: cycle(11),
    'Petersen': petersen,
    'Paley9': lambda: paley(9), 'Paley13': lambda: paley(13),
    'Clebsch': clebsch, 'Shrikhande': shrikhande,
    'C11(1,3)': lambda: circulant(11, [1, 3]), 'C13(1,5)': lambda: circulant(13, [1, 5]),
}

def maxcut(n, E):
    best = 0
    Ea = np.array(E)
    masks = np.arange(1 << (n - 1), dtype=np.int64)
    cnt = np.zeros(len(masks), dtype=np.int64)
    for i, j in E:
        bi = (masks >> i) & 1 if i < n - 1 else 0
        bj = (masks >> j) & 1 if j < n - 1 else 0
        cnt += (bi ^ bj)
    return int(cnt.max())

# ---------- model ----------
class Model:
    def __init__(s, n, E):
        s.n, s.E = n, E
        s.pairs = list(itertools.combinations(range(n), 2))
        s.idx = {p: k for k, p in enumerate(s.pairs)}
        s.NP = len(s.pairs)
        s.c = np.zeros(s.NP)
        for i, j in E: s.c[s.e(i, j)] = 1
        s.tri = []
        for i, j, k in itertools.combinations(range(n), 3):
            a, b, c = s.e(i, j), s.e(i, k), s.e(j, k)
            s.tri += [(a, b, c), (a, c, b), (b, c, a)]  # x_a + x_b - x_c >= 0 pattern: (a,b | c)
        s.eu = []
        for q in itertools.combinations(range(n), 4):
            for a, b, c, d in [(q[0], q[1], q[2], q[3]), (q[0], q[2], q[1], q[3]), (q[0], q[1], q[3], q[2])]:
                s.eu.append(([s.e(a, b), s.e(b, c), s.e(c, d), s.e(d, a)], [s.e(a, c), s.e(b, d)]))
        s.cuts = [np.ones(n)] + [np.eye(n)[i] + np.eye(n)[j] for i, j in s.pairs]

    def e(s, i, j): return s.idx[(i, j) if i < j else (j, i)]

    def Pmat(s, x):
        P = np.zeros((s.n, s.n))
        for (i, j), k in s.idx.items(): P[i, j] = P[j, i] = x[k]
        return P

    def cutrow(s, a):
        r = np.zeros(s.NP)
        for (i, j), k in s.idx.items(): r[k] = 4 * a[i] * a[j]
        return r, a.sum() ** 2

    def sep(s, P, tol=1e-9, maxs=None):
        n = s.n; M = 1 - 2 * P; out = []
        for sz in range(1, (maxs or n) + 1):
            for S in itertools.combinations(range(n), sz):
                MS = M[np.ix_(S, S)]
                try: v = np.linalg.solve(MS, np.ones(sz))
                except np.linalg.LinAlgError: continue
                if (v < -1e-12).all():
                    a = np.zeros(n); a[list(S)] = v / v.sum()
                    if a @ M @ a < -tol: out.append((a @ M @ a, a))
        out.sort(key=lambda t: t[0])
        return [a for _, a in out]

    def tri_rows(s):
        A = lil_matrix((len(s.tri), s.NP))
        for r, (a, b, c) in enumerate(s.tri):
            A[r, a] = -1; A[r, b] = -1; A[r, c] = 1   # -(xa+xb-xc) <= 0
        return csr_matrix(A)

    def zhou(s, maxit=200, verbose=False):
        A0 = s.tri_rows()
        for it in range(maxit):
            C = np.array([s.cutrow(a)[0] for a in s.cuts]); R = np.array([s.cutrow(a)[1] for a in s.cuts])
            from scipy.sparse import vstack
            A = vstack([A0, csr_matrix(C)]); b = np.concatenate([np.zeros(A0.shape[0]), R])
            res = linprog(-s.c, A_ub=A, b_ub=b, bounds=[(0, 1)] * s.NP, method='highs')
            cs = s.sep(s.Pmat(res.x))
            if verbose: print(' zhou it', it, -res.fun, len(cs), flush=True)
            if not cs: return -res.fun, res.x
            s.cuts += cs[:40]
        return -res.fun, res.x

    def cat0_lp(s, tgrid=17, maxit=60, verbose=False):
        NP = s.NP; A0 = s.tri_rows()
        from scipy.sparse import vstack, hstack, identity, csr_matrix as C_
        rows = []; b = []
        # variables [P, D]; triangles on P
        rows.append(hstack([A0, C_((A0.shape[0], NP))])); b.append(np.zeros(A0.shape[0]))
        # tangent: D >= 2tP - t^2  ->  2tP - D <= t^2
        for t in np.linspace(0, 1, tgrid):
            rows.append(hstack([2 * t * identity(NP), -identity(NP)])); b.append(np.full(NP, t * t))
        # chord: D <= P
        rows.append(hstack([-identity(NP), identity(NP)])); b.append(np.zeros(NP))
        # Euler: D_diag - D_side <= 0
        Eu = lil_matrix((len(s.eu), NP))
        for r, (sd, dg) in enumerate(s.eu):
            for k in sd: Eu[r, k] = -1
            for k in dg: Eu[r, k] = 1
        rows.append(hstack([C_((len(s.eu), NP)), csr_matrix(Eu)])); b.append(np.zeros(len(s.eu)))
        base = vstack(rows); bb = np.concatenate(b)
        cobj = np.concatenate([-s.c, np.zeros(NP)])
        for it in range(maxit):
            C = np.array([s.cutrow(a)[0] for a in s.cuts]); R = np.array([s.cutrow(a)[1] for a in s.cuts])
            A = vstack([base, hstack([csr_matrix(C), C_((len(C), NP))])]); bv = np.concatenate([bb, R])
            res = linprog(cobj, A_ub=A, b_ub=bv, bounds=[(0, 1)] * NP + [(0, 1)] * NP, method='highs')
            cs = s.sep(s.Pmat(res.x[:NP]))
            if verbose: print(' cat0 it', it, -res.fun, len(cs), flush=True)
            if not cs: return -res.fun, res.x[:NP]
            s.cuts += cs[:40]
        return -res.fun, res.x[:NP]

    def nlp(s, seeds=4, starts=6, verbose=False):
        NP = s.NP; tri = np.zeros((len(s.tri), NP))
        for r, (a, b, c) in enumerate(s.tri): tri[r, a] = 1; tri[r, b] = 1; tri[r, c] = -1
        SD = np.zeros((len(s.eu), NP))
        for r, (sd, dg) in enumerate(s.eu):
            for k in sd: SD[r, k] = 1
            for k in dg: SD[r, k] = -1
        best = 0; bx = None
        for seed in range(seeds):
            rng = np.random.default_rng(seed)
            for _ in range(starts):
                x = rng.random(NP)
                for it in range(25):
                    C = np.array([s.cutrow(a)[0] for a in s.cuts]); R = np.array([s.cutrow(a)[1] for a in s.cuts])
                    cons = [{'type': 'ineq', 'fun': lambda x: tri @ x, 'jac': lambda x: tri},
                            {'type': 'ineq', 'fun': lambda x: R - C @ x, 'jac': lambda x: -C},
                            {'type': 'ineq', 'fun': lambda x: SD @ (x * x), 'jac': lambda x: SD * (2 * x)[None, :]}]
                    r = minimize(lambda x: -s.c @ x, x, jac=lambda x: -s.c, bounds=[(0, 1)] * NP,
                                 constraints=cons, method='SLSQP', options={'maxiter': 200, 'ftol': 1e-11})
                    x = r.x; cs = s.sep(s.Pmat(x), tol=1e-8)
                    if not cs: break
                    s.cuts += cs[:30]
                ok = (SD @ (x * x)).min() > -1e-6 and (tri @ x).min() > -1e-6 and not s.sep(s.Pmat(x), tol=1e-6)
                v = s.c @ x
                if ok and v > best: best, bx = v, x.copy()
                if verbose: print('  nlp', seed, round(v, 5), ok, 'best', round(best, 5), flush=True)
        return best, bx

if __name__ == '__main__':
    name = sys.argv[1]; mode = sys.argv[2] if len(sys.argv) > 2 else 'zhou'
    n, E = GRAPHS[name](); m = Model(n, E)
    t = time.time()
    if mode == 'info': print(name, n, len(E), 'maxcut', maxcut(n, E))
    elif mode == 'zhou': print(name, 'zhou', repr(m.zhou(verbose=True)[0]), time.time() - t)
    elif mode == 'cat0': print(name, 'zhou', m.zhou()[0], 'cat0root', repr(m.cat0_lp(verbose=True)[0]), time.time() - t)
    elif mode == 'nlp':
        m.zhou(); print(name, 'nlp', m.nlp(int(sys.argv[3]) if len(sys.argv) > 3 else 2, 4, True)[0], time.time() - t)
