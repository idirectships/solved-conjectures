#!/usr/bin/env python3
"""Standalone exact symbolic and rational verification for Question 7.5 of arXiv:2611.21979v1.

Resolves all three parts of Open Question 7.5 (Pineda Montoya, Gallego Gonzalez,
Porras Barrera, and Rua Munoz, arXiv:2611.21979v1, Nov 16, 2026) using strictly
exact SymPy symbolic algebra and exact rational (Fraction / QQ) Krylov determinants
(zero floating-point approximations):

  1. Normalized Laplacians — both symmetric L_sym(w) = I - D_w^(-1/2) A_w D_w^(-1/2)
     and random-walk L_rw(w) = I - D_w^(-1) A_w.
  2. Weighted adjacency matrices A_w with fixed connected graph support.
  3. Directed graphs admitting a spanning diverging tree (Poignard-Pereira-Pade
     in-degree Laplacian L_in = D_in - A_in, plus out-degree Laplacian L_out).

Also executes an exact zero-floating-point 5-stratum classification of all 141
connected simple graphs on 3 <= n <= 6 vertices.
"""

from __future__ import annotations

import json
import sys
import time
from fractions import Fraction
from pathlib import Path

import networkx as nx
import sympy as sp

PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]


# ============================================================================
# Exact Rational Linear Algebra (Fraction-based, zero float roundoff)
# ============================================================================

def rat_det(mat: list[list[Fraction]]) -> Fraction:
    """Exact determinant of an n x n matrix over Q via Gaussian elimination."""
    n = len(mat)
    a = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if a[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Fraction(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        piv_val = a[col][col]
        det *= piv_val
        for row in range(col + 1, n):
            factor = a[row][col] / piv_val
            if factor != 0:
                for c2 in range(col + 1, n):
                    a[row][c2] -= factor * a[col][c2]
    return det


def rat_matvec(mat: list[list[Fraction]], vec: list[Fraction]) -> list[Fraction]:
    """Exact matrix-vector product over Q."""
    return [sum(row[j] * vec[j] for j in range(len(vec))) for row in mat]


def krylov_cols(mat: list[list[Fraction]], b: list[Fraction], steps: int) -> list[list[Fraction]]:
    """Return columns [b, M b, ..., M^(steps-1) b] as a list of column vectors."""
    cols = [list(b)]
    for _ in range(steps - 1):
        cols.append(rat_matvec(mat, cols[-1]))
    return cols


def cols_to_square(cols: list[list[Fraction]], rows_keep: int | None = None) -> list[list[Fraction]]:
    """Convert column list to row-major matrix, optionally keeping first `rows_keep` rows."""
    n_rows = len(cols[0]) if rows_keep is None else rows_keep
    n_cols = len(cols)
    return [[cols[c][r] for c in range(n_cols)] for r in range(n_rows)]


def lagrange_interp_coeffs(xs: list[Fraction], ys: list[Fraction]) -> list[Fraction]:
    """Exact polynomial coefficients c_0 + c_1 r + ... + c_d r^d interpolating (xs, ys) over Q."""
    d = len(xs) - 1
    coeffs = [Fraction(0)] * (d + 1)
    for i in range(d + 1):
        # Compute basis polynomial prod_{j != i} (r - xs[j]) / (xs[i] - xs[j])
        num = [Fraction(1)]
        denom = Fraction(1)
        for j in range(d + 1):
            if j == i:
                continue
            denom *= (xs[i] - xs[j])
            new_num = [Fraction(0)] * (len(num) + 1)
            for k, c in enumerate(num):
                new_num[k] -= c * xs[j]
                new_num[k + 1] += c
            num = new_num
        scale = ys[i] / denom
        for k, c in enumerate(num):
            coeffs[k] += scale * c
    return coeffs


def cert_adj_separating(n: int, A_q: list[list[Fraction]], check_s2: bool = True) -> bool:
    """Exact Q-certificate that symmetric A_q has:
      - (S1): n distinct real eigenvalues,
      - (S2) [if check_s2]: no eigenvector has a zero coordinate,
      - (S3): every eigenvector has pairwise distinct coordinates.
    By Kalman-Krylov (Lemma 3.1 of arXiv:2611.21979v1):
      det[e_v, A e_v, ..., A^(n-1) e_v] != 0 for all v  <=>  (S1) and (S2),
      det[e_i - e_j, A(e_i - e_j), ..., A^(n-1)(e_i - e_j)] != 0 for all i < j  <=>  (S1) and (S3).
    """
    if check_s2:
        for v in range(n):
            ev = [Fraction(1 if k == v else 0) for k in range(n)]
            if rat_det(cols_to_square(krylov_cols(A_q, ev, n))) == 0:
                return False
    for i in range(n):
        for j in range(i + 1, n):
            eij = [Fraction(1 if k == i else (-1 if k == j else 0)) for k in range(n)]
            if rat_det(cols_to_square(krylov_cols(A_q, eij, n))) == 0:
                return False
    return True


def cert_norm_lap_sym_separating(
    n: int, P_q: list[list[Fraction]], degs: list[Fraction], check_s2: bool = True
) -> bool:
    """Exact Q-certificate for L_sym = I - D^(-1/2) A D^(-1/2) via P = D^(-1) A:
      1. Since S = D^(-1/2) A D^(-1/2) = D^(1/2) P D^(-1/2),
         det[e_v, P e_v, ..., P^(n-1) e_v] != 0  <=>  det[e_v, S e_v, ..., S^(n-1) e_v] != 0,
         certifying (S1) and (S2).
      2. For each pair i < j, let r = sqrt(d_i / d_j) and
         F(r) = det[e_i + r e_j, P(e_i + r e_j), ..., P^(n-1)(e_i + r e_j)] in Q[r] (deg <= n).
         Note S^m (e_i - e_j) = d_i^(-1/2) D^(1/2) P^m (e_i - r e_j), so
         F(r) * F(-r) = E(r^2)^2 - r^2 * O(r^2)^2 in Q at r^2 = d_i / d_j is non-zero
         iff det K_(e_i + e_j)(S) != 0 and det K_(e_i - e_j)(S) != 0, which strictly implies
         u_k(i) != u_k(j) for ALL eigenvectors u_k of L_sym (hence certainly all nonconstant ones).
    """
    if check_s2:
        for v in range(n):
            ev = [Fraction(1 if k == v else 0) for k in range(n)]
            if rat_det(cols_to_square(krylov_cols(P_q, ev, n))) == 0:
                return False
    xs = [Fraction(m) for m in range(n + 1)]
    for i in range(n):
        for j in range(i + 1, n):
            ys = []
            for r_val in xs:
                b = [Fraction(1 if k == i else 0) + (r_val if k == j else Fraction(0)) for k in range(n)]
                ys.append(rat_det(cols_to_square(krylov_cols(P_q, b, n))))
            coeffs = lagrange_interp_coeffs(xs, ys)
            r2 = degs[i] / degs[j]
            even_val = sum(coeffs[deg] * (r2 ** (deg // 2)) for deg in range(0, n + 1, 2))
            odd_val = sum(coeffs[deg] * (r2 ** ((deg - 1) // 2)) for deg in range(1, n + 1, 2))
            norm_val = even_val * even_val - r2 * odd_val * odd_val
            if norm_val == 0:
                return False
    return True


def cert_norm_lap_rw_separating(n: int, P_q: list[list[Fraction]], Q_q: list[list[Fraction]]) -> bool:
    """Exact Q-certificate for L_rw = I - D^(-1) A = I - P_q:
      1. det[e_v, P_q e_v, ..., P_q^(n-1) e_v] != 0 for all v  <=>  (S1) and (S2).
      2. Let Q_q = A D^(-1) = (I - L_rw)^T. Since 1^T (I - Q_q) = 0, the hyperplane 1^perp
         is Q_q-invariant, spanned by g_k = D^(1/2) u_k (k = 2..n), while right eigenvectors
         of L_rw for mu_2..mu_n are f_k = D^(-1/2) u_k. Because
         D^(-1/2)(e_i - e_j) = sum_{k=2}^n (f_k(i) - f_k(j)) u_k,
         the (n-1)x(n-1) minor tilde_K_ij of [e_i - e_j, Q_q(e_i - e_j), ..., Q_q^(n-2)(e_i - e_j)]
         is nonzero iff prod_{k=2}^n (f_k(i) - f_k(j)) != 0 and mu_2..mu_n are distinct.
    """
    for v in range(n):
        ev = [Fraction(1 if k == v else 0) for k in range(n)]
        if rat_det(cols_to_square(krylov_cols(P_q, ev, n))) == 0:
            return False
    for i in range(n):
        for j in range(i + 1, n):
            eij = [Fraction(1 if k == i else (-1 if k == j else 0)) for k in range(n)]
            cols = krylov_cols(Q_q, eij, n - 1)
            if rat_det(cols_to_square(cols, rows_keep=n - 1)) == 0:
                return False
    return True


# ============================================================================
# Section 1: Exact Symbolic Counterexample Certificates (SymPy)
# ============================================================================

def verify_symbolic_counterexamples() -> dict:
    print("========================================================================")
    print("1. EXACT SYMPY SYMBOLIC CERTIFICATES FOR QUESTION 7.5 (FOUR OPERATORS)")
    print("========================================================================")

    # --- 1A. Path P_3 (0 - 1 - 2): (S2) fails identically; L_rw fails (S3) identically ---
    w1, w2 = sp.symbols("w1 w2", positive=True)
    A_p3 = sp.Matrix([[0, w1, 0], [w1, 0, w2], [0, w2, 0]])
    ns_p3 = A_p3.nullspace()
    assert len(ns_p3) == 1
    f_p3 = sp.simplify(ns_p3[0] * w1)
    assert A_p3 * f_p3 == sp.zeros(3, 1)
    assert f_p3[1] == 0 and f_p3[0] != 0 and f_p3[2] != 0
    D_p3 = sp.diag(w1, w1 + w2, w2)
    Lrw_p3 = sp.eye(3) - D_p3.inv() * A_p3
    chi_p3 = sp.Matrix([1, -1, 1])
    assert sp.simplify(Lrw_p3 * chi_p3 - 2 * chi_p3) == sp.zeros(3, 1)
    print(f"  [P_3 (n=3)] ker(A_w) = span({list(f_p3)}) -> f_1 == 0 identically ((S2) fails);")
    print("              L_rw(w)*[1,-1,1]^T == 2*[1,-1,1]^T -> repeated +1 coords ((S3) fails for L_rw).")

    # --- 1B. Claw K_{1,3} (center 0, leaves 1,2,3): (S1) fails identically ---
    u1, u2, u3 = sp.symbols("u1 u2 u3", positive=True)
    A_k13 = sp.Matrix([
        [0, u1, u2, u3],
        [u1, 0, 0, 0],
        [u2, 0, 0, 0],
        [u3, 0, 0, 0],
    ])
    ns_k13 = A_k13.nullspace()
    assert len(ns_k13) == 2
    D_k13 = sp.diag(u1 + u2 + u3, u1, u2, u3)
    D_k13_sqrt = sp.diag(sp.sqrt(u1 + u2 + u3), sp.sqrt(u1), sp.sqrt(u2), sp.sqrt(u3))
    D_k13_isqrt = sp.diag(1 / sp.sqrt(u1 + u2 + u3), 1 / sp.sqrt(u1), 1 / sp.sqrt(u2), 1 / sp.sqrt(u3))
    Lsym_k13 = sp.eye(4) - D_k13_isqrt * A_k13 * D_k13_isqrt
    Lrw_k13 = sp.eye(4) - D_k13.inv() * A_k13
    for vec in ns_k13:
        u_sym = sp.simplify(D_k13_sqrt * vec)
        assert sp.simplify((Lsym_k13 - sp.eye(4)) * u_sym) == sp.zeros(4, 1)
        assert sp.simplify((Lrw_k13 - sp.eye(4)) * vec) == sp.zeros(4, 1)
    print("  [K_{1,3} (n=4)] dim ker(A_w) == dim ker(L_sym - I) == dim ker(L_rw - I) == 2 for ALL w > 0 ((S1) fails).")

    # --- 1C. Path P_5 (0 - 1 - 2 - 3 - 4): Simple spectrum everywhere, (S2) & (S3) fail identically ---
    p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4", positive=True)
    A_p5 = sp.Matrix([
        [0, p1, 0, 0, 0],
        [p1, 0, p2, 0, 0],
        [0, p2, 0, p3, 0],
        [0, 0, p3, 0, p4],
        [0, 0, 0, p4, 0],
    ])
    ns_p5 = A_p5.nullspace()
    assert len(ns_p5) == 1
    f_p5 = sp.Matrix([p2 * p4, 0, -p1 * p4, 0, p1 * p3])
    assert sp.simplify(A_p5 * f_p5) == sp.zeros(5, 1)
    assert f_p5[1] == 0 and f_p5[3] == 0
    d_p5_list = [p1, p1 + p2, p2 + p3, p3 + p4, p4]
    D_p5 = sp.diag(*d_p5_list)
    D_p5_sqrt = sp.diag(*[sp.sqrt(d) for d in d_p5_list])
    D_p5_isqrt = sp.diag(*[1 / sp.sqrt(d) for d in d_p5_list])
    Lsym_p5 = sp.eye(5) - D_p5_isqrt * A_p5 * D_p5_isqrt
    Lrw_p5 = sp.eye(5) - D_p5.inv() * A_p5
    u_p5 = sp.simplify(D_p5_sqrt * f_p5)
    assert sp.simplify(Lsym_p5 * u_p5 - u_p5) == sp.zeros(5, 1)
    assert sp.simplify(Lrw_p5 * f_p5 - f_p5) == sp.zeros(5, 1)
    assert u_p5[1] == 0 and u_p5[3] == 0
    # Orthogonality to trivial eigenvector D^(1/2) * 1:
    ones5 = sp.ones(5, 1)
    assert sp.simplify((D_p5_sqrt * ones5).dot(u_p5)) == 0
    assert sp.simplify((D_p5 * ones5).dot(f_p5)) == 0
    print(f"  [P_5 (n=5)] ker(A_w) = ker(L_rw - I) = span({list(f_p5)}) -> coords 1,3 == 0 identically;")
    print("              ker(L_sym - I) = span(D_w^(1/2) f) -> coords 1,3 == 0 & orthogonal to D_w^(1/2) 1.")

    # --- 1D. 2-Connected Bipartite K_{2,3} and 2-Connected Non-Bipartite K_{2,3} + e ---
    b00, b01, b02, b10, b11, b12, w01 = sp.symbols("b00 b01 b02 b10 b11 b12 w01", positive=True)
    A_k23 = sp.Matrix([
        [0, 0, b00, b01, b02],
        [0, 0, b10, b11, b12],
        [b00, b10, 0, 0, 0],
        [b01, b11, 0, 0, 0],
        [b02, b12, 0, 0, 0],
    ])
    A_k23e = sp.Matrix([
        [0, w01, b00, b01, b02],
        [w01, 0, b10, b11, b12],
        [b00, b10, 0, 0, 0],
        [b01, b11, 0, 0, 0],
        [b02, b12, 0, 0, 0],
    ])
    # Cross-product kernel vector on the {2,3,4} independent set:
    f_cross = sp.Matrix([
        0,
        0,
        b01 * b12 - b02 * b11,
        b02 * b10 - b00 * b12,
        b00 * b11 - b01 * b10,
    ])
    assert sp.simplify(A_k23 * f_cross) == sp.zeros(5, 1)
    assert sp.simplify(A_k23e * f_cross) == sp.zeros(5, 1)
    ns_k23 = A_k23.nullspace()
    ns_k23e = A_k23e.nullspace()
    assert len(ns_k23) == 1 and len(ns_k23e) == 1
    assert ns_k23[0][0] == 0 and ns_k23[0][1] == 0
    assert ns_k23e[0][0] == 0 and ns_k23e[0][1] == 0
    print("  [K_{2,3} & K_{2,3}+e (n=5, 2-connected bipartite & non-bipartite)]")
    print("              Symbolic nullspace has dim 1 generically and f_0 == f_1 == 0 identically!")

    # --- 1E. Universal Bipartite Random-Walk Obstruction on P_4, C_4, K_{3,3} ---
    for name, bip_G, part0 in [
        ("P_4", nx.path_graph(4), {0, 2}),
        ("C_4", nx.cycle_graph(4), {0, 2}),
        ("K_{3,3}", nx.complete_bipartite_graph(3, 3), {0, 1, 2}),
    ]:
        n_b = bip_G.number_of_nodes()
        edges_b = list(bip_G.edges())
        ws_b = sp.symbols(f"wb0:{len(edges_b)}", positive=True)
        A_b = sp.zeros(n_b, n_b)
        for (u, v), wt in zip(edges_b, ws_b):
            A_b[u, v] = wt
            A_b[v, u] = wt
        D_b = sp.diag(*[sum(A_b[i, j] for j in range(n_b)) for i in range(n_b)])
        Lrw_b = sp.eye(n_b) - D_b.inv() * A_b
        chi_b = sp.Matrix([1 if i in part0 else -1 for i in range(n_b)])
        assert sp.simplify(Lrw_b * chi_b - 2 * chi_b) == sp.zeros(n_b, 1)
    print("  [Bipartite L_rw Obstruction] Verified symbolically on P_4, C_4, K_{3,3}: L_rw(w) chi == 2 chi.")

    # --- 1F. Part (3): Directed Graphs with a Spanning Diverging Tree ---
    a, b, c = sp.symbols("a b c", positive=True)
    # Poignard-Pereira-Pade (2018, Section 6) in-degree Laplacian L_in = D_in - A_in on S_3^+ (0 -> {1,2,3})
    Lin_s3 = sp.Matrix([
        [0, 0, 0, 0],
        [-a, a, 0, 0],
        [-b, 0, b, 0],
        [-c, 0, 0, c],
    ])
    lam = sp.Symbol("lam")
    assert sp.expand(Lin_s3.charpoly(lam).as_expr() - lam * (lam - a) * (lam - b) * (lam - c)) == 0
    assert Lin_s3 * sp.ones(4, 1) == sp.zeros(4, 1)
    # Right eigenvectors for lam = a, b, c:
    r1, r2, r3 = sp.Matrix([0, 1, 0, 0]), sp.Matrix([0, 0, 1, 0]), sp.Matrix([0, 0, 0, 1])
    assert Lin_s3 * r1 == a * r1 and Lin_s3 * r2 == b * r2 and Lin_s3 * r3 == c * r3
    # Left eigenvectors (Lin_s3.T * y = lam * y) for lam = a, b, c:
    l1, l2, l3 = sp.Matrix([-1, 1, 0, 0]), sp.Matrix([-1, 0, 1, 0]), sp.Matrix([-1, 0, 0, 1])
    assert Lin_s3.T * l1 == a * l1 and Lin_s3.T * l2 == b * l2 and Lin_s3.T * l3 == c * l3
    assert Lin_s3.T * sp.eye(4)[:, 0] == sp.zeros(4, 1)  # Left zero mode at the root.
    for lv in (l1, l2, l3):
        assert sum(lv) == 0  # Orthogonal to 1!

    # Out-degree Laplacian L_out = D_out - A_out on S_3^+ and S_3^-:
    Lout_s3_plus = sp.Matrix([
        [a + b + c, -a, -b, -c],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    assert len(Lout_s3_plus.nullspace()) == 3  # Eigenvalue 0 has multiplicity 3 identically!
    Lout_s3_minus = sp.Matrix([
        [0, 0, 0, 0],
        [-a, a, 0, 0],
        [-b, 0, b, 0],
        [-c, 0, 0, c],
    ])
    assert Lout_s3_minus == Lin_s3

    # Directed path P_4^+ (0 -> 1 -> 2 -> 3): sink vertex 3 gives e_3 with 3 zeros!
    Lin_p4 = sp.Matrix([
        [0, 0, 0, 0],
        [-a, a, 0, 0],
        [0, -b, b, 0],
        [0, 0, -c, c],
    ])
    e3 = sp.Matrix([0, 0, 0, 1])
    assert Lin_p4 * e3 == c * e3
    print("  [Directed star] For distinct positive a,b,c each nonconstant right mode has three zeros.")
    print("              Left modes at nonzero eigenvalues have two zeros; the left zero mode has three.")
    print("  [Directed path] The sink coordinate vector is a right eigenvector for every positive weighting.")

    return {"symbolic_certificates_passed": True}


# ============================================================================
# Section 2: Exhaustive Exact Classification of All 141 Connected Graphs (3<=n<=6)
# ============================================================================

def classify_atlas_exact() -> dict:
    print("\n========================================================================")
    print("2. EXACT 5-STRATUM CENSUS OF ALL 141 CONNECTED GRAPHS ON 3 <= n <= 6")
    print("========================================================================")
    atlas = [G for G in nx.graph_atlas_g() if 3 <= G.number_of_nodes() <= 6 and nx.is_connected(G)]
    assert len(atlas) == 141

    strata = {
        "I_null0_nonbip": [],
        "II_null0_bip": [],
        "III_null1_z1": [],
        "IV_null1_z2plus": [],
        "V_null2plus": [],
    }
    biconn_failures = []

    for idx, G in enumerate(atlas):
        n = G.number_of_nodes()
        edges = list(G.edges())
        m = len(edges)
        bip = nx.is_bipartite(G)
        biconn = nx.is_biconnected(G)

        # Build prime-weighted matrix over Q first
        A_q = [[Fraction(0) for _ in range(n)] for _ in range(n)]
        for (u, v), p in zip(edges, PRIMES[:m]):
            A_q[u][v] = Fraction(p)
            A_q[v][u] = Fraction(p)

        if rat_det(A_q) != 0:
            gen_nullity = 0
            forced_zeros: list[int] = []
        else:
            # Exact symbolic nullspace in SymPy over Q(w_0,...,w_{m-1})
            ws = sp.symbols(f"w0:{m}", positive=True)
            A_sym = sp.zeros(n, n)
            for (u, v), wt in zip(edges, ws):
                A_sym[u, v] = wt
                A_sym[v, u] = wt
            ns = A_sym.nullspace()
            gen_nullity = len(ns)
            if gen_nullity == 0:
                forced_zeros = []
            elif gen_nullity == 1:
                vec = sp.simplify(ns[0])
                forced_zeros = [i for i in range(n) if vec[i] == 0]
            else:
                # Common zeros across entire symbolic nullspace basis
                simp_basis = [sp.simplify(v) for v in ns]
                forced_zeros = [i for i in range(n) if all(v[i] == 0 for v in simp_basis)]

        if gen_nullity == 0:
            # Find an exact integer weight witness (trying small prime shifts if needed)
            witness_found = False
            for shift in range(8):
                weights = PRIMES[shift : shift + m]
                Aq = [[Fraction(0) for _ in range(n)] for _ in range(n)]
                for (u, v), wt in zip(edges, weights):
                    Aq[u][v] = Fraction(wt)
                    Aq[v][u] = Fraction(wt)
                degs = [sum(Aq[i][j] for j in range(n)) for i in range(n)]
                Pq = [[Aq[i][j] / degs[i] for j in range(n)] for i in range(n)]
                Qq = [[Aq[i][j] / degs[j] for j in range(n)] for i in range(n)]

                ok_adj = cert_adj_separating(n, Aq, check_s2=True)
                ok_sym = cert_norm_lap_sym_separating(n, Pq, degs, check_s2=True)
                if not bip:
                    ok_rw = cert_norm_lap_rw_separating(n, Pq, Qq)
                    if ok_adj and ok_sym and ok_rw:
                        witness_found = True
                        break
                else:
                    if ok_adj and ok_sym:
                        witness_found = True
                        break
            assert witness_found, f"Failed to find Q-witness for full-rank graph idx={idx}"

            if not bip:
                strata["I_null0_nonbip"].append((idx, n, m))
            else:
                # Verify symbolic L_rw failure at eigenvalue 2 via bipartition indicator
                part0, _ = nx.bipartite.sets(G)
                chi = [Fraction(1 if i in part0 else -1) for i in range(n)]
                # Check (I - Pq) chi == 2 chi at prime weights (and holds identically)
                lhs = [chi[i] - sum(Pq[i][j] * chi[j] for j in range(n)) for i in range(n)]
                assert lhs == [2 * c for c in chi]
                strata["II_null0_bip"].append((idx, n, m))
        elif gen_nullity == 1:
            if len(forced_zeros) == 1:
                # Verify (S1)+(S3) pass for A_w and L_sym (check_s2=False)
                degs = [sum(A_q[i][j] for j in range(n)) for i in range(n)]
                Pq = [[A_q[i][j] / degs[i] for j in range(n)] for i in range(n)]
                assert cert_adj_separating(n, A_q, check_s2=False)
                assert cert_norm_lap_sym_separating(n, Pq, degs, check_s2=False)
                strata["III_null1_z1"].append((idx, n, m, forced_zeros, edges))
            else:
                assert len(forced_zeros) >= 2
                # A single square-free specialization makes each discriminant generically nonzero.
                adjacency = sp.Matrix(A_q)
                transition = sp.diag(*(1 / sum(row) for row in A_q)) * adjacency
                for matrix in (adjacency, transition):
                    poly = matrix.charpoly().as_poly()
                    assert poly.gcd(poly.diff()).degree() == 0, f"Repeated root on {G.name}"
                strata["IV_null1_z2plus"].append((idx, n, m, len(forced_zeros), biconn, bip, edges))
                if biconn:
                    biconn_failures.append(
                        {"idx": idx, "n": n, "m": m, "nullity": 1, "forced_zeros": forced_zeros, "bipartite": bip, "edges": edges}
                    )
        else:
            strata["V_null2plus"].append((idx, n, m, gen_nullity, biconn, bip, edges))
            if biconn:
                biconn_failures.append(
                    {"idx": idx, "n": n, "m": m, "nullity": gen_nullity, "forced_zeros": forced_zeros, "bipartite": bip, "edges": edges}
                )

    c1 = len(strata["I_null0_nonbip"])
    c2 = len(strata["II_null0_bip"])
    c3 = len(strata["III_null1_z1"])
    c4 = len(strata["IV_null1_z2plus"])
    c5 = len(strata["V_null2plus"])
    assert (c1, c2, c3, c4, c5) == (102, 11, 1, 11, 16)
    assert [atlas[row[0]].name for row in strata["IV_null1_z2plus"]] == [
        "G30", "G31", "G34", "G35", "G37", "G40", "G44", "G46", "G100", "G114", "G133"
    ]
    assert c1 + c2 + c3 + c4 + c5 == 141
    assert len(biconn_failures) == 4

    print(f"  Stratum I   (null_gen = 0, non-bipartite): {c1:3d} / 141 -> PASS (S1)&(S2)&(S3) for A_w, L_sym, L_rw")
    print(f"  Stratum II  (null_gen = 0, bipartite)    : {c2:3d} / 141 -> PASS A_w & L_sym; FAIL L_rw (S3) at lam=2")
    print(f"  Stratum III (null_gen = 1, |Z| = 1, P_3) : {c3:3d} / 141 -> PASS (S1)&(S3) for A_w & L_sym; FAIL (S2)")
    print(f"  Stratum IV  (null_gen = 1, |Z| >= 2)     : {c4:3d} / 141 -> PASS (S1) generically; FAIL (S2)&(S3) for ALL w>0")
    print(f"  Stratum V   (null_gen >= 2)              : {c5:3d} / 141 -> FAIL (S1) identically for ALL w>0")
    print(f"  2-connected universal counterexamples    : {len(biconn_failures)} (K_{{2,3}}, K_{{2,3}}+e, K_{{2,4}}, K_{{2,4}}+e)")

    return {
        "total_connected_graphs_3_to_6": 141,
        "stratum_counts": {
            "I_null0_nonbip": c1,
            "II_null0_bip": c2,
            "III_null1_z1": c3,
            "IV_null1_z2plus": c4,
            "V_null2plus": c5,
        },
        "biconnected_counterexamples": biconn_failures,
    }


# ============================================================================
# Section 3: Directed Trees Sink Obstruction vs. Strongly Connected Digraphs
# ============================================================================

def verify_directed_dichotomy() -> dict:
    print("\n========================================================================")
    print("3. DIRECTED ARBORESCENCE SINK OBSTRUCTION VS. STRONGLY CONNECTED WITNESS")
    print("========================================================================")
    # Every non-isomorphic undirected tree on n = 3, 4, 5 rooted as a diverging tree (arborescence)
    # has out-degree 0 at every leaf s != root, giving L_in * e_s = w_in(s) * e_s with n-1 >= 2 zeros!
    arborescence_count = 0
    for n in (3, 4, 5):
        trees = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == n and nx.is_tree(G)]
        for T in trees:
            for root in range(n):
                D_tree = nx.bfs_tree(T, root)
                arborescence_count += 1
                sinks = [v for v in range(n) if D_tree.out_degree(v) == 0]
                assert len(sinks) >= 1
                # Verify symbolically on first sink
                edges_d = list(D_tree.edges())
                ws_d = sp.symbols(f"wd0:{len(edges_d)}", positive=True)
                Lin = sp.zeros(n, n)
                for (u, v), wt in zip(edges_d, ws_d):
                    Lin[v, u] -= wt
                    Lin[v, v] += wt
                s0 = sinks[0]
                es = sp.zeros(n, 1)
                es[s0, 0] = 1
                in_wt = Lin[s0, s0]
                assert Lin * es == in_wt * es
                assert sum(1 for k in range(n) if es[k, 0] == 0) == n - 1 >= 2

    # with integer weights: verify exact Q Krylov separation of right eigenvectors!
    # Directed cycle 0 -> 1 -> 2 -> 0 + 1 -> 0 with weights w(0->1)=1, w(1->2)=2, w(2->0)=4, w(1->0)=5:
    Lin_sc = [
        [Fraction(9), Fraction(-5), Fraction(-4)],
        [Fraction(-1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(-2), Fraction(2)],
    ]
    # The roots are 0 and 6 ± 2 sqrt(3). Full Krylov determinants on L
    # test the left modes, including the nonconstant left zero mode.
    x = sp.Symbol("x")
    assert sp.Matrix(Lin_sc).charpoly(x).as_expr() == (x * (x**2 - 12*x + 24)).expand()
    # Transposing tests the right modes. Differences span the sum-zero subspace.
    Lin_sc_T = [[Lin_sc[r][c] for r in range(3)] for c in range(3)]
    for v in range(3):
        ev = [Fraction(1 if k == v else 0) for k in range(3)]
        for matrix in (Lin_sc, Lin_sc_T):
            assert rat_det(cols_to_square(krylov_cols(matrix, ev, 3))) != 0
    for i in range(3):
        for j in range(i + 1, 3):
            eij = [Fraction(1 if k == i else (-1 if k == j else 0)) for k in range(3)]
            assert rat_det(cols_to_square(krylov_cols(Lin_sc, eij, 3))) != 0
            assert rat_det(cols_to_square(krylov_cols(Lin_sc_T, eij, 2), rows_keep=2)) != 0

    print(f"  Verified {arborescence_count} root choices on unlabeled trees (3 <= n <= 5): 100% have sink eigvec e_s")
    print("  with n - 1 >= 2 equal zero coordinates; strongly connected 3-node witness passes Q-Krylov.")
    return {"rooted_arborescences_verified": arborescence_count, "strongly_connected_witness_verified": True}


def main() -> int:
    t0 = time.time()
    r1 = verify_symbolic_counterexamples()
    r2 = classify_atlas_exact()
    r3 = verify_directed_dichotomy()
    elapsed = round(time.time() - t0, 3)

    print("\n========================================================================")
    print(f"ALL EXACT SYMBOLIC & RATIONAL CHECKS PASSED IN {elapsed:.3f}s (EXIT 0)")
    print("========================================================================")

    summary_path = Path(__file__).with_name("census_summary.json")
    with open(summary_path, "w", encoding="utf-8") as fh:
        json.dump({**r1, **r2, **r3, "elapsed_seconds": elapsed}, fh, indent=2)
    return 0


if __name__ == "__main__":
    sys.exit(main())
