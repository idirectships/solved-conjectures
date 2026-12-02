"""Search radial +1 Laguerre spaces; certify all accepted candidates over Q."""

import argparse
import json
from functools import lru_cache
from math import factorial

import numpy as np
import sympy as S
from scipy.optimize import linprog, minimize_scalar
from scipy.special import binom, eval_genlaguerre

U = S.Symbol("u")
DIMS = (1, 2, 3, 4, 5, 6, 7, 8, 12)


@lru_cache(None)
def basis(d, j):
    """Coefficients of L_(2j)(u) / L_(2j)(0) - 1 in increasing powers."""
    n = 2 * j
    a = S.Rational(d, 2) - 1
    return [S.S.Zero] + [
        (-1) ** i * S.binomial(n + a, n - i) / (factorial(i) * S.binomial(n + a, n))
        for i in range(1, n + 1)
    ]


def polynomial(d, coeff):
    terms = [S.S.Zero] * (2 * len(coeff) + 1)
    for j, weight in enumerate(coeff, 1):
        for i, val in enumerate(basis(d, j)):
            terms[i] += val * weight
    return S.Poly.from_list(terms[::-1], U, domain=S.QQ)


def certificate(poly):
    """Exact Descartes real-root isolation, retaining only odd multiplicities."""
    assert poly.LC() > 0 and poly.eval(0) == 0
    roots = poly.intervals(eps=S.Rational(1, 10**11), inf=0)
    (lo, hi) = max(ab for ab, mult in roots if mult % 2 and ab[1] > 0)
    assert lo > 0
    return lo, hi


def sample_values(matrix, weights):
    # Some BLAS implementations raise spurious FP flags for bounded dot products.
    with np.errstate(all="ignore"):
        values = matrix @ weights
    if not np.isfinite(values).all():
        raise ArithmeticError("Nonfinite sample evaluation")
    return values


def search(d, m, previous):
    a = d / 2 - 1
    idx = 2 * np.arange(1, m + 1)
    normal = binom(idx + a, idx)

    def rows(x):
        vals = eval_genlaguerre(idx, a, np.asarray(x)[..., None]) / normal - 1
        return vals / np.max(np.abs(vals), axis=-1, keepdims=True)

    # A dense grid guides separation. Only exact root isolation licenses a result.
    grid = np.linspace(0.25, 10 * m + d + 20, 75 * m + 200)
    matrix = rows(grid)
    cuts = []
    bounds = [(-1, 1)] * (m - 1) + [(0, 1), (None, None)]

    def feasible(t):
        for _ in range(25):
            extra = [t] + [x for x in cuts if x > t]
            mat = np.vstack((rows(extra), matrix[grid > t]))
            res = linprog(
                [0] * m + [-1],
                A_ub=np.column_stack((-mat, np.ones(len(mat)))),
                b_ub=np.zeros(len(mat)),
                bounds=bounds,
                method="highs",
                options={
                    "primal_feasibility_tolerance": 1e-10,
                    "dual_feasibility_tolerance": 1e-10,
                },
            )
            if not res.success or res.x[-1] < 2e-9:
                return None
            c = res.x[:-1]
            vals = sample_values(matrix, c)
            minima = (
                np.where((vals[1:-1] < vals[:-2]) & (vals[1:-1] <= vals[2:]))[0] + 1
            )
            failures = []
            for i in minima:
                if grid[i + 1] <= t:
                    continue
                opt = minimize_scalar(
                    lambda x, weights=c: rows(x) @ weights,
                    bounds=(max(t, grid[i - 1]), grid[i + 1]),
                    method="bounded",
                )
                if opt.fun < 1e-10:
                    failures.append(opt.x)
            if not failures:
                return c
            cuts.extend(failures)
        return None

    low, high = max(0.1, previous * 0.70), previous + 0.003
    best = feasible(high)
    for _ in range(20):
        t = (low + high) / 2
        c = feasible(t)
        if c is None:
            low = t
        else:
            best, high = c, t
    if best is None:
        return None
    coeff = [S.Rational(round(v * 10**14), 10**14) for v in best]
    if coeff[-1] <= 0:
        return None
    return coeff


def record(d, coeff):
    lo, hi = certificate(polynomial(d, coeff))
    return {
        "d": d,
        "m": len(coeff),
        "c": list(map(str, coeff)),
        "lo": str(lo),
        "hi": str(hi),
    }


def exclusion(d, m, cutoff, coeff):
    """Exclude radii with 2*pi*r^2 <= cutoff by a positive quadrature."""
    idx = 2 * np.arange(1, m + 1)
    alpha = d / 2 - 1
    normal = binom(idx + alpha, idx)

    def rows(x):
        vals = eval_genlaguerre(idx, alpha, np.asarray(x)[..., None]) / normal - 1
        return vals / np.max(np.abs(vals), axis=-1, keepdims=True)

    t = float(cutoff)
    grid = np.linspace(t, 12 * m + d + 50, 80 * m + 100)
    c = np.zeros(m)
    c[: len(coeff)] = [float(v) for v in coeff]
    vals = sample_values(rows(grid), c)
    minima = np.where((vals[1:-1] < vals[:-2]) & (vals[1:-1] < vals[2:]))[0] + 1
    nodes = list(grid[1:]) + list(np.geomspace(grid[-1], 5000, 30))
    offsets = [0, 0.00001, 0.0001, 0.001, 0.003, 0.01, 0.03, 0.1, 0.3, 1]
    for i in minima:
        opt = minimize_scalar(
            lambda x, weights=c: rows(x) @ weights,
            bounds=(grid[i - 1], grid[i + 1]),
            method="bounded",
        )
        nodes.extend(opt.x + s * h for h in offsets for s in (-1, 1))
    nums = sorted({round(v * 10**7) for v in nodes if v > t + 1e-6})
    A = np.vstack((rows(np.array(nums) / 1e7), np.eye(1, m, m - 1)))
    res = linprog(
        np.ones(len(A)),
        A_eq=A.T,
        b_eq=-rows(t),
        bounds=(0, None),
        method="highs",
        options={
            "dual_feasibility_tolerance": 1e-10,
            "primal_feasibility_tolerance": 1e-10,
        },
    )
    if not res.success:
        return None
    support = np.flatnonzero(res.x > 0)
    if len(support) != m:
        return None
    chosen = [S.Rational(nums[i], 10**7) if i < len(nums) else None for i in support]
    return chosen if verify_exclusion(d, m, cutoff, chosen) else None


def verify_exclusion(d, m, cutoff, nodes):
    from sympy.polys.matrices import DomainMatrix

    def column(x):
        if x is None:
            return [0] * (m - 1) + [1]
        # Positive column scaling by a common denominator controls coefficient growth.
        vals = [
            S.Poly.from_list(basis(d, j)[::-1], U, domain=S.QQ).eval(x)
            for j in range(1, m + 1)
        ]
        den = S.ilcm(1, *(v.q for v in vals))
        return [int(v * den) for v in vals]

    if len(nodes) != m or any(x is not None and x < cutoff for x in nodes):
        return False
    mat = DomainMatrix.from_Matrix(S.Matrix([column(x) for x in nodes]).T)
    rhs = DomainMatrix.from_Matrix(-S.Matrix(column(cutoff)))
    num, den = mat.solve_den(rhs, method="rref")
    return all(v * den > 0 for v in num.to_Matrix())


# Parameters for the monic quartic and sextic identities in the report.
SMALL = {
    1: ("5/2 23/4 71/16", "9/4 5 -43/8 24289/448 475/14"),
    2: ("4 6 0", "9/2 4 -31/4 2521/112 1024"),
    3: ("6 6 9", "6 14 23/2 81/16 749/16"),
    4: ("7 13/2 95/4", "59/10 21 479/20 3772081/111600 73886/15"),
    5: ("8 7 42", "34/5 23 269/10 44089/1100 100718/55"),
    6: ("9 15/2 255/4", "31/4 22 191/8 6557/192 23492/3"),
    7: ("10 8 89", "26/3 27 197/6 9511/180 48606/5"),
    8: ("11 17/2 471/4", "19/2 22 87/4 25421/816 6684/17"),
    12: ("15 21/2 1071/4", "13 26 51/2 5059/116 4712/29"),
}


def verify_small(d):
    """Exact triangular basis recovery from each displayed factorization."""
    t, b, h = map(S.Rational, SMALL[d][0].split())
    assert h >= 0
    quartic = U * (U - t) * ((U - b) ** 2 + h)
    t, b, j, v, z = map(S.Rational, SMALL[d][1].split())
    assert v >= 0 and z >= 0
    sextic = U * (U - t) * ((U - b) ** 2 * ((U - b + j) ** 2 + v) + z)
    for m, expr in enumerate([U * (U - d - 2) / 2, quartic, sextic], 1):
        rem = S.Poly(expr, U, domain=S.QQ)
        for j in range(m, 0, -1):
            term = S.Poly.from_list(basis(d, j)[::-1], U, domain=S.QQ)
            rem -= term * (rem.nth(2 * j) / term.LC())
        assert rem.is_zero


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--dims", type=int, nargs="+", default=DIMS)
    parser.add_argument("--max-m", type=int, default=20)
    args = parser.parse_args()
    for d in args.dims:
        if d in SMALL:
            verify_small(d)
        best = record(d, [S.Integer(1)])
        for m in range(1, args.max_m + 1):
            if m > 1:
                coeff = search(d, m, float(S.Rational(best["hi"])))
                if coeff is not None:
                    candidate = record(d, coeff)
                    if S.Rational(candidate["hi"]) < S.Rational(best["hi"]):
                        best = candidate
            result = dict(best, cap=m)
            if m > 1:
                for gap in (
                    S.Rational(1, 10**5),
                    S.Rational(1, 1000),
                    S.Rational(1, 100),
                ):
                    t = S.floor(10**6 * (S.Rational(best["lo"]) - gap)) / 10**6
                    nodes = exclusion(d, m, t, list(map(S.Rational, best["c"])))
                    if nodes is not None:
                        result.update(
                            lower=str(t),
                            nodes=[None if x is None else str(x) for x in nodes],
                        )
                        break
            print(json.dumps(result), flush=True)


if __name__ == "__main__":
    main()
