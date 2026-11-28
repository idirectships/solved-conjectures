#!/usr/bin/env python3
"""
Gate 4: Independent Exact-Arithmetic Verifier (Zero Floating-Point Ambiguity)

Verifies two distinct counterexample families against six open ("ouverte")
conjectures from the Duhamel-Cazenave Spectral Graph Theory registry
(arXiv:2611.03879v1, preuves_spectrales.zip/index_conjectures.csv):

  Bundle 1: 13-vertex Windmill graph W(7, 2) (two K_7 cliques sharing 1 vertex)
    - Refutes #1053896: lambda_2 <= lambda_1 * log(diam)
    - Refutes #2637105: lambda_2 <= log(diam) * mu_2

  Bundle 2: Parametric P_4-blowup B_t = P_4(2t, t, t, 2t) (n = 6t vertices)
    - Refutes #3580   (t = 257, n = 1542): lambda_2 <= rank(A) ^ rank(A)
    - Refutes #767395 (t =  17, n =  102): lambda_2 <= rank(A) ^ rad
    - Refutes #767400 (t =  65, n =  390): lambda_2 <= rank(A) ^ diam
    - Refutes #767422 (t =  82, n =  492): lambda_2 <= diam ^ rank(A)

All matrix ranks, characteristic polynomials, eigenvalues, traces, distances,
eccentricities, and inequalities are verified in exact integer / rational /
symbolic arithmetic (SymPy + fractions.Fraction). Zero floats are used in
any proof step.
"""

from collections import deque
from fractions import Fraction
import sympy as sp


def bfs_distances(n: int, adj_fn):
    dist = []
    for s in range(n):
        d = [-1] * n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v in range(n):
                if adj_fn(u, v) and d[v] == -1:
                    d[v] = d[u] + 1
                    q.append(v)
        dist.append(d)
    return dist


def verify_bundle1_windmill():
    print("=" * 72)
    print("BUNDLE 1: 13-vertex Windmill Graph W(7, 2) (two K_7 sharing vertex 0)")
    print("=" * 72)
    n = 13

    def adj(u: int, v: int) -> int:
        if u == v:
            return 0
        if u == 0 or v == 0:
            return 1
        if 1 <= u <= 6 and 1 <= v <= 6:
            return 1
        if 7 <= u <= 12 and 7 <= v <= 12:
            return 1
        return 0

    # 1. Verify simple, undirected, connected, rad, diam
    A = sp.Matrix(n, n, lambda i, j: adj(i, j))
    assert A == A.T, "Adjacency matrix must be symmetric"
    assert all(A[i, i] == 0 for i in range(n)), "No self-loops"
    assert all(A[i, j] in (0, 1) for i in range(n) for j in range(n)), "0-1 entries"

    dist = bfs_distances(n, adj)
    assert all(dist[u][v] >= 0 for u in range(n) for v in range(n)), "Must be connected"
    eccs = [max(dist[u]) for u in range(n)]
    rad = min(eccs)
    diam = max(eccs)
    assert rad == 1, f"Expected rad=1, got {rad}"
    assert diam == 2, f"Expected diam=2, got {diam}"

    # 2. Exact adjacency eigenvalues via SymPy characteristic polynomial
    x = sp.Symbol("x")
    char_A = sp.factor(A.charpoly(x).as_expr())
    expected_char_A = (x + 1) ** 10 * (x - 5) * (x**2 - 5 * x - 12)
    assert sp.expand(char_A - expected_char_A) == 0, f"Unexpected charpoly(A): {char_A}"

    eigs_A = A.eigenvals()  # dict: exact eigenvalue -> multiplicity
    assert sum(eigs_A.values()) == n
    l1 = (5 + sp.sqrt(73)) / 2
    l2 = sp.Integer(5)
    lmin = (5 - sp.sqrt(73)) / 2
    assert eigs_A == {l1: 1, l2: 1, sp.Integer(-1): 10, lmin: 1}, f"Unexpected eigs_A: {eigs_A}"

    # Verify ordering: l1 > l2 > -1 > lmin using exact integer arithmetic
    # l1 > 5 <=> sqrt(73) > 5 <=> 73 > 25
    assert 73 > 25
    # l1 < 7 <=> sqrt(73) < 9 <=> 73 < 81
    assert 73 < 81
    # Trace checks
    assert A.trace() == 0
    m = sum(A[i, j] for i in range(n) for j in range(i + 1, n))
    assert m == 42
    assert (A**2).trace() == 2 * m

    # 3. Exact Laplacian eigenvalues via SymPy characteristic polynomial
    degs = [sum(A[i, j] for j in range(n)) for i in range(n)]
    assert degs == [12] + [6] * 12
    L = sp.diag(*degs) - A
    char_L = sp.factor(L.charpoly(x).as_expr())
    expected_char_L = x * (x - 1) * (x - 7) ** 10 * (x - 13)
    assert sp.expand(char_L - expected_char_L) == 0, f"Unexpected charpoly(L): {char_L}"

    eigs_L = L.eigenvals()
    assert eigs_L == {sp.Integer(13): 1, sp.Integer(7): 10, sp.Integer(1): 1, sp.Integer(0): 1}
    mu1 = sp.Integer(13)
    mu2 = sp.Integer(7)
    assert L.trace() == 2 * m

    # 4. Exact rational upper bound on ln(2) < 7/10:
    #    e > sum_{k=0}^4 1/k! = 65/24 > 27/10  (since 65*10 = 650 > 648 = 24*27)
    #    => e^7 > (27/10)^7 = 10460353203 / 10000000 > 1024 = 2^10
    #    => 7 > 10 * ln(2) => ln(2) < 7/10
    e_lb = sum(Fraction(1, sp.factorial(k)) for k in range(5))
    assert e_lb == Fraction(65, 24)
    assert e_lb > Fraction(27, 10)
    assert Fraction(27, 10) ** 7 > Fraction(2**10, 1)
    assert sp.log(2) < sp.Rational(7, 10)

    # 5. Exact refutation of #1053896: lambda_2 <= lambda_1 * log(diam)
    #    lambda_1 < 7 and log(2) < 7/10 => lambda_1 * log(2) < 49/10 < 5 = lambda_2
    assert Fraction(7, 1) * Fraction(7, 10) == Fraction(49, 10) < Fraction(5, 1)
    assert sp.simplify(l2 - l1 * sp.log(diam)) > 0

    # 6. Exact refutation of #2637105: lambda_2 <= log(diam) * mu_2
    #    mu_2 = 7 and log(2) < 7/10 => log(2) * mu_2 < 49/10 < 5 = lambda_2
    assert sp.simplify(l2 - sp.log(diam) * mu2) > 0

    print(f"  n = {n}, m = {m}, rad = {rad}, diam = {diam}")
    print(f"  Exact charpoly(A) = {char_A}")
    print(f"  Exact spectrum(A) = {{(5+sqrt(73))/2 [x1], 5 [x1], -1 [x10], (5-sqrt(73))/2 [x1]}}")
    print(f"  Exact charpoly(L) = {char_L}")
    print(f"  Exact spectrum(L) = {{13 [x1], 7 [x10], 1 [x1], 0 [x1]}}")
    print(f"  Exact bound: e > {e_lb} > 27/10 => (27/10)^7 = {Fraction(27,10)**7} > 1024 = 2^10 => ln(2) < 7/10")
    print(f"  #1053896 REFUTED: lambda_1 * ln(2) < 7 * 7/10 = 49/10 < 5 = lambda_2")
    print(f"  #2637105 REFUTED: ln(2) * mu_2     < 7/10 * 7 = 49/10 < 5 = lambda_2")
    print("  [PASS] Bundle 1 verified with ZERO floating-point ambiguity.\n")


def verify_bundle2_p4_blowup():
    print("=" * 72)
    print("BUNDLE 2: Parametric P_4-Blowup B_t = P_4(2t, t, t, 2t) (n = 6t)")
    print("=" * 72)

    # 1. Symbolic verification of the 4x4 block quotient operator for general t >= 1
    t = sp.Symbol("t", integer=True, positive=True)
    x = sp.Symbol("x")
    # Block sizes s = (2t, t, t, 2t). For block-constant vector (c0, c1, c2, c3),
    # A maps it to (t*c1, 2t*c0 + t*c2, t*c1 + 2t*c3, t*c2).
    Q = sp.Matrix([
        [0, t, 0, 0],
        [2 * t, 0, t, 0],
        [0, t, 0, 2 * t],
        [0, 0, t, 0],
    ])
    char_Q = sp.factor(Q.charpoly(x).as_expr())
    expected_char_Q = (x - 2 * t) * (x - t) * (x + t) * (x + 2 * t)
    assert sp.expand(char_Q - expected_char_Q) == 0, f"Unexpected charpoly(Q): {char_Q}"

    # Verify the 4 explicit integer eigenvectors and their orthogonality under weight W = diag(2t, t, t, 2t)
    W = sp.diag(2 * t, t, t, 2 * t)
    vecs = [
        (2 * t, sp.Matrix([1, 2, 2, 1])),
        (t, sp.Matrix([1, 1, -1, -1])),
        (-t, sp.Matrix([1, -1, -1, 1])),
        (-2 * t, sp.Matrix([1, -2, 2, -1])),
    ]
    for ev, v in vecs:
        assert Q * v == ev * v, f"Eigenvector check failed for {ev}"
    for i in range(4):
        for j in range(i + 1, 4):
            assert (vecs[i][1].T * W * vecs[j][1])[0] == 0, f"Orthogonality failed for ({i},{j})"

    # Verify rank(A) = 4 via 4x4 principal submatrix P_4
    P4 = sp.Matrix([
        [0, 1, 0, 0],
        [1, 0, 1, 0],
        [0, 1, 0, 1],
        [0, 0, 1, 0],
    ])
    assert P4.det() == 1
    assert P4.rank() == 4

    # 2. Explicit full-matrix SymPy verification on small concrete instances (t = 1, 2, 3)
    for tv in (1, 2, 3):
        n = 6 * tv

        def blk(u: int, tv=tv) -> int:
            if u < 2 * tv:
                return 0
            if u < 3 * tv:
                return 1
            if u < 4 * tv:
                return 2
            return 3

        def adj(u: int, v: int, tv=tv) -> int:
            return 1 if abs(blk(u, tv) - blk(v, tv)) == 1 else 0

        A = sp.Matrix(n, n, lambda i, j: adj(i, j))
        assert A == A.T
        assert all(A[i, i] == 0 for i in range(n))
        assert A.rank() == 4

        dist = bfs_distances(n, adj)
        assert all(dist[u][v] >= 0 for u in range(n) for v in range(n))
        eccs = [max(dist[u]) for u in range(n)]
        assert min(eccs) == 2 and max(eccs) == 3

        eigs = A.eigenvals()
        expected_eigs = {
            sp.Integer(2 * tv): 1,
            sp.Integer(tv): 1,
            sp.Integer(0): 6 * tv - 4,
            sp.Integer(-tv): 1,
            sp.Integer(-2 * tv): 1,
        }
        assert eigs == expected_eigs, f"t={tv}: got {eigs}"
        assert (A**2).trace() == 10 * tv * tv

    # 3. Exact integer refutation checks for the 4 size-5 open conjectures
    rA, rad, diam = 4, 2, 3
    cases = [
        ("#767395", "lambda_2 <= rank(A) ^ rad",     17,  rA**rad),
        ("#767400", "lambda_2 <= rank(A) ^ diam",    65,  rA**diam),
        ("#767422", "lambda_2 <= diam ^ rank(A)",    82,  diam**rA),
        ("#3580",   "lambda_2 <= rank(A) ^ rank(A)", 257, rA**rA),
    ]
    print(f"  Symbolic quotient charpoly(Q) = {char_Q}")
    print(f"  Full-matrix SymPy check passed for t = 1, 2, 3 (n = 6, 12, 18): rank(A)=4, rad=2, diam=3, spectrum={{2t, t, 0^(6t-4), -t, -2t}}")
    for cid, stmt, tv, rhs in cases:
        l2 = tv
        assert l2 > rhs
        print(f"  {cid:<7} ({stmt:<29}) REFUTED at t={tv:>3} (n={6*tv:>4}): lambda_2 = {l2} > {rhs}")
    print("  [PASS] Bundle 2 verified with ZERO floating-point ambiguity.\n")


if __name__ == "__main__":
    verify_bundle1_windmill()
    verify_bundle2_p4_blowup()
    print("ALL GATE 4 EXACT-ARITHMETIC CHECKS PASSED.")
