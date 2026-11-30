"""Exact zero-float certificates for the Erdos 170 variational problem.

    I* = inf { mu([0,1])^2 : mu >= 0 on [0,1], mu * mu~ >= Lebesgue on [-1,1] }

PRIMAL (upper bound on I*): the explicit measure in autocorrelation_v2.txt,
    mu = (c/S) delta_0 + (w/S) dx, with w piecewise linear on n equal cells,
is checked to satisfy  density(mu * mu~)(t) >= 1  for every t in [0,1]
(t < 0 by symmetry).  On each lag cell the density is an exact cubic
(atom*density term is linear, density*density term is cubic), so it is
recovered from four exact samples and its Bernstein coefficients are checked.

DUAL (lower bound on I*): for any omega > 0,
    int_{-1}^{1} (1 - cos(omega t)) d(mu*mu~)(t) = m^2 - |mu^(omega)|^2 <= m^2
and the same integral is >= int_{-1}^{1} (1 - cos(omega t)) dt = 2 - 2 sin(omega)/omega
because 1 - cos >= 0 and mu*mu~ >= Lebesgue.  Hence I* >= 2 - 2 sin(omega)/omega.
sin(omega) is bounded above with an exact rational alternating-series bound.

Usage:  python3 -I -S verify_erdos_170_variational.py [--mutate]
Exit 0: both claims certified.  Exit 1: a claim failed (or, with --mutate,
every corrupted claim was rejected).  Exit 3 (--mutate only): a corrupted
claim was wrongly accepted, i.e. the verifier itself is broken.
"""
import ast
import os
import sys
from fractions import Fraction as Q

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "autocorrelation_v2.txt")


def exact_source_gate(path):
    """Reject floats, true division, float()/sqrt()/round() and negative powers."""
    with open(path) as handle:
        tree = ast.parse(handle.read(), filename=path)
    for node in ast.walk(tree):
        why = None
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            why = "float/complex literal"
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            why = "true division"
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow) \
                and isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub):
            why = "negative power"
        elif isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            if name in ("float", "complex", "round", "sqrt", "exp", "sin", "cos", "log"):
                why = "forbidden call " + str(name)
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] + [getattr(node, "module", None) or ""]
            if any(m.split(".")[0] in ("math", "cmath", "decimal", "numpy", "scipy", "mpmath")
                   for m in mods):
                why = "forbidden import"
        if why:
            raise SystemExit("FAIL (AST gate): %s:%d: %s" % (os.path.basename(path), node.lineno, why))


exact_source_gate(__file__)  # runs before any certificate code below

# ---------------------------------------------------------------- claims
SCALE = 10 ** 12
PRIMAL_CLAIM = Q(1559537252199946255651135943121, 640000000000000000000000000000)
OMEGA = Q(44934094579, 10 ** 10)          # near the root of tan(w) = w (4.4934094579...)
DUAL_CLAIM = Q(2434467256, 10 ** 9)       # Leech 1956: 2.434467256...


def load(path):
    with open(path) as handle:
        tok = handle.read().split()
    return int(tok[0]), int(tok[1]), [int(x) for x in tok[2:]]


def _cell(P, B, C, D, k, lo, hi):
    """162 * int_{lo}^{hi} (P+B y)(Qc + D y) dy / 27, with y = 3x and Qc = 3C + D k."""
    Qc = 3 * C + D * k
    return (6 * P * Qc * (hi - lo) + 3 * (P * D + B * Qc) * (hi * hi - lo * lo)
            + 2 * B * D * (hi ** 3 - lo ** 3))


def primal_check(n, c, W):
    """Return (ok, message, cost).  Pure integer arithmetic."""
    if n < 1 or len(W) != n + 1 or c < 0 or min(W) < 0:
        return False, "malformed data", None
    norm = 486 * n * SCALE * SCALE            # 486 * n * S^2 : the target density 1
    V = []                                    # V[i] = [f(i), f(i+1/3), f(i+2/3)] (scaled by 486 n S^2)
    for i in range(n + 1):
        row = []
        for k in range(3):
            if i == n and k > 0:
                break
            tot = 0
            for j in range(n - i):
                A = W[j]
                B = W[j + 1] - A
                C = W[j + i]
                D = W[j + i + 1] - C
                last = (j == n - i - 1)
                tot += _cell(3 * A, B, C, D, k, 0, 3 - k if k else 3)
                if k and not last:
                    C2 = W[j + i + 1]
                    D2 = W[j + i + 2] - C2
                    tot += _cell(3 * A, B, C2, D2, k - 3, 3 - k, 3)
            wt3 = 3 * W[i] + (W[i + 1] - W[i]) * k if i < n else 3 * W[n]
            row.append(486 * n * c * wt3 // 3 + 3 * tot)   # 486*n*c*w(tau) + 3*I; 162*3 = 486
        V.append(row)
        if i > 0:   # check the previous cell as soon as its far end is known
            a, b, d = V[i - 1]
            e = row[0]
            b1 = -5 * a + 18 * b - 9 * d + 2 * e   # 6 * Bernstein coefficient
            b2 = 2 * a - 9 * b + 18 * d - 5 * e
            if min(6 * a, b1, b2, 6 * e) < 6 * norm:
                return False, "density < 1 on lag cell %d" % (i - 1), None
    cost = Q(2 * n * c + sum(W[:-1]) + sum(W[1:]), 2 * n * SCALE) ** 2
    return True, "density(mu*mu~) >= 1 on every lag cell (Bernstein)", cost


def sin_upper(omega, terms=30):
    """Rational upper bound for sin(omega), omega rational, 0 < omega < 7."""
    inv = Q(omega.denominator, omega.numerator)
    term = omega
    total = Q(0)
    for k in range(terms):
        total += term if k % 2 == 0 else -term
        term = term * omega * omega * Q(1, (2 * k + 2) * (2 * k + 3))
    # term is now t_terms; the alternating tail is bounded by it (ratios < 1 beyond k = 2)
    return total + term, inv


def dual_bound(omega):
    s_hi, inv = sin_upper(omega)
    return 2 - 2 * s_hi * inv      # rigorous lower bound for 2 - 2 sin(omega)/omega


def run_primal(n, c, W, claim):
    ok, msg, cost = primal_check(n, c, W)
    if not ok:
        return False, msg
    if cost != claim:
        return False, "cost %s != claim" % (cost,)
    return True, "squared mass == claim exactly"


def run_dual(omega, claim):
    lb = dual_bound(omega)
    if lb < claim:
        return False, "certified lower bound below claim"
    return True, "certified lower bound >= claim"


def decimal12(x):
    whole = x.numerator // x.denominator
    frac = (x.numerator - whole * x.denominator) * 10 ** 12 // x.denominator
    return "%d.%012d" % (whole, frac)


def main():
    mutate = "--mutate" in sys.argv[1:]
    n, c, W = load(DATA)
    if not mutate:
        ok1, m1 = run_primal(n, c, W, PRIMAL_CLAIM)
        print("PRIMAL:", "OK" if ok1 else "FAIL", "-", m1)
        ok2, m2 = run_dual(OMEGA, DUAL_CLAIM)
        print("DUAL:  ", "OK" if ok2 else "FAIL", "-", m2)
        if not (ok1 and ok2):
            return 1
        print("Certified: I* <= %s (exactly %s)" % (decimal12(PRIMAL_CLAIM), PRIMAL_CLAIM))
        print("Certified: I* >= %s (Leech cosine kernel, omega=%s)" % (decimal12(dual_bound(OMEGA)), OMEGA))
        print("Certified gap < %s" % decimal12(PRIMAL_CLAIM - dual_bound(OMEGA)))
        return 0
    W1 = list(W); W1[1000] -= 10 ** 9                       # perturb one density knot
    c2 = c - 1             # atom shrunk by one unit
    mutants = [
        ("primal: density knot lowered by 1e-3", lambda: run_primal(n, c, W1, PRIMAL_CLAIM)),
        ("primal: atom lowered by 1 unit", lambda: run_primal(n, c2, W, PRIMAL_CLAIM)),
        ("primal: claimed cost lowered", lambda: run_primal(n, c, W, PRIMAL_CLAIM - Q(1, 10 ** 12))),
        ("dual: claimed bound raised by 1e-6", lambda: run_dual(OMEGA, DUAL_CLAIM + Q(1, 10 ** 6))),
        ("dual: omega moved to 4", lambda: run_dual(Q(4), DUAL_CLAIM)),
    ]
    survived = 0
    for name, fn in mutants:
        ok, msg = fn()
        print("MUTANT", "ACCEPTED (BAD)" if ok else "rejected", "-", name, "(%s)" % msg)
        survived += ok
    if survived:
        return 3
    return 1


if __name__ == "__main__":
    sys.exit(main())
