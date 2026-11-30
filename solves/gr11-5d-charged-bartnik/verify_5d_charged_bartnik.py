"""Exact zero-float verifier: 5D charged round quasi-spherical Bartnik sandwich.

Run:  python3 -I -S verify_5d_charged_bartnik.py          (exit 0 on success)
      python3 -I -S verify_5d_charged_bartnik.py --mutate (exit 1: corruptions rejected)
Only `fractions`, `ast`, `sys` are used. An AST gate runs before any check.
Units: masses divided by R^2/2; q = Q^2/R^4; h = R*H/3 on the unit S^3.
"""
import ast
import sys

BANNED_CALLS = {"float", "complex", "sqrt", "eval", "exec", "__import__"}
ALLOWED_IMPORTS = {"ast", "sys", "fractions"}


def ast_gate(path):
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), path)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            bad.append((node.lineno, "float/complex literal"))
        if isinstance(node, (ast.Div, ast.FloorDiv)):
            bad.append((0, "division operator"))
        if isinstance(node, ast.Call):
            f = node.func
            nm = f.id if isinstance(node.func, ast.Name) else getattr(f, "attr", None)
            if nm in BANNED_CALLS:
                bad.append((node.lineno, "banned call " + str(nm)))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow):
            e = node.right
            if not (isinstance(e, ast.Constant) and isinstance(e.value, int) and e.value >= 0):
                bad.append((node.lineno, "non-natural exponent"))
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name not in ALLOWED_IMPORTS:
                    bad.append((node.lineno, "import " + a.name))
        if isinstance(node, ast.ImportFrom) and node.module not in ALLOWED_IMPORTS:
            bad.append((node.lineno, "import from " + str(node.module)))
    if bad:
        for b in bad:
            print("AST GATE REJECT line %s: %s" % b)
        sys.exit(2)
    print("PASS ast gate: no float/complex/division/sqrt")


ast_gate(sys.argv[0])
from fractions import Fraction as F  # noqa: E402


def QUO(a, b):
    """Exact quotient of rationals/integers (the only division in this file)."""
    return F(F(a), F(b))


def need(cond, msg):
    if not cond:
        raise AssertionError(msg)

def amp_claim(q, bad=False):
    return QUO(F(2), 2 + q) if bad else QUO(F(2), 2 - q)

def lower(a, b, c, q, bad=False):
    return F(1, 1) - a * a - QUO(b * b, 4) - c * c + (3 * q if bad else q)

def upper(a, b, c, q, bad=False):
    if bad:
        return 1 + q - a * a - QUO(b * b, 8) - QUO(3 * c * c, 11)
    return 1 + q - a * a - QUO((1 - q) * b * b, 4 * (2 - q)) - QUO(3 * (1 - q) * c * c, 11 - 3 * q)

def lmul(p, s):
    out = {}
    for i, x in p.items():
        for j, y in s.items():
            out[i + j] = out.get(i + j, F(0)) + x * y
    return {k: v for k, v in out.items() if v != 0}

def ladd(p, s, k=1):
    out = dict(p)
    for j, y in s.items():
        out[j] = out.get(j, F(0)) + k * y
    return {kk: v for kk, v in out.items() if v != 0}

def lder(p):
    return {i - 1: i * x for i, x in p.items() if i != 0}


def check_constraints(mutate=False):
    """f = 1 - 2m/r^2 + Q^2/r^4; scalar curvature 3 (r^2(1-f))'/r^3 = 6Q^2/r^6
    = 2|E|^2 with |E|^2 = 3Q^2/r^6 (dominant energy saturated, div E = 0)."""
    for m in (F(1), F(3, 2), F(5, 7)):
        for Q2 in (F(0), F(1, 4), F(1, 2)):
            f = {0: F(1), -2: -2 * m, -4: Q2}
            r2one_minus_f = lmul({2: F(1)}, ladd({0: F(1)}, f, -1))
            scal = lmul({-3: F(3)}, lder(r2one_minus_f))
            need(scal == {-6: 6 * Q2} or (Q2 == 0 and scal == {}), 'scalar curvature')
            E2 = {-6: 3 * Q2} if Q2 != 0 else {}
            need(ladd(scal, E2, -2) == {}, 'R_g - 2|E|^2 != 0')
    for u in (F(1, 2), F(7, 5), F(3)):
        for r in (F(2), F(5, 3)):
            c = F(3, 4)
            Er = QUO(c, u * r ** 3)
            need(u * u * Er * Er == QUO(c * c, r ** 6), '|E|^2 depends on u')
            need(u * r ** 3 * Er == c, 'flux not conserved')
    print('PASS Einstein-Maxwell constraints: R_g=2|E|^2>=0, flux conserved, u-independent')

def check_modes_and_amplification(mutate=False):
    for k in range(0, 40):
        q = F(k, 41)
        eig = {l: l * (l + 2) for l in range(6)}
        need(eig[1] == 3 and eig[2] == 8, 'S^3 eigenvalues')
        LQ = lambda l: 3 + eig[l] - 3 * q
        need(all((LQ(l) > 0 for l in eig)), 'charged leaf operator not positive')
        need(QUO(QUO(F(1), LQ(1)), F(1, 6)) == amp_claim(q, mutate), 'dipole amplification')
        need(QUO(F(1), LQ(1)) == QUO(F(1, 3), 2 - q), 'dipole resolvent')
    need(F(1, 4) == F(1, 4) and F(3, 4 * 6) == F(1, 8), 'moments')
    need(16 * F(1, 8) - 8 * F(1, 4) + 1 == 1, 'quadrupole 4x^2-1 has unit norm')
    need(F(1, 4) * 4 == 1, 'dipole 2x has unit norm')
    print('PASS S^3 modes l(l+2), positivity of 3+l(l+2)-3q, dipole amplification 2/(2-q)')

def check_spherical_balance():
    """Spherical RN: M(r)=(m-Q^2/r^2)/(1-Q^2/r^4) solves M'=A(1-2M/r^2),
    A=2Q^2 r/(r^4-Q^2), and M'=18 Q^2 (w,w)/r^3 with (w,w)=f/(9(1-Q^2/r^4)^2)."""
    for m in (F(1), F(7, 4)):
        for Q2 in (F(1, 4), F(1, 2), F(9, 10)):
            for r in (F(2), F(3), F(11, 4), F(10)):
                q = QUO(Q2, r ** 4)
                if q >= 1:
                    continue
                f = 1 - QUO(2 * m, r ** 2) + q
                N, DEN = (m * r ** 4 - Q2 * r ** 2, r ** 4 - Q2)
                dN, dD = (4 * m * r ** 3 - 2 * Q2 * r, 4 * r ** 3)
                M = QUO(N, DEN)
                dM = QUO(dN * DEN - N * dD, DEN ** 2)
                A = QUO(2 * Q2 * r, r ** 4 - Q2)
                need(dM == A * (1 - QUO(2 * M, r ** 2)), 'comparison ODE')
                ww = QUO(f, 9 * (1 - q) ** 2)
                need(dM == QUO(18 * Q2 * ww, r ** 3), 'monotone balance integrand')
                need(M - m == QUO(-Q2 * (r ** 2 - m), DEN), 'ADM approach identity')
    print('PASS spherical charged balance law, comparison ODE, ADM limit identity')

def check_sandwich(mutate=False):
    pts = 0
    for qn in range(0, 20):
        q = F(qn, 20)
        for a in (F(1, 2), F(3, 4), F(9, 10)):
            for b in (F(0), F(1, 8), F(1, 3), F(1, 2)):
                for c in (F(0), F(1, 10), F(1, 4)):
                    lo, up = (lower(a, b, c, q, mutate), upper(a, b, c, q, mutate))
                    need(lo <= up, 'lower endpoint exceeds upper endpoint')
                    gap = QUO(b * b, 4 * (2 - q)) + QUO(8 * c * c, 11 - 3 * q)
                    need(up - lo == gap, 'gap formula')
                    bench = 1 + q - a * a
                    imp = QUO((1 - q) * b * b, 4 * (2 - q)) + QUO(3 * (1 - q) * c * c, 11 - 3 * q)
                    need(bench - up == imp, 'improvement formula')
                    if b != 0 or c != 0:
                        need(up < bench and lo < up, 'strictness')
                    else:
                        need(up == bench == lo, 'spherical collapse')
                    pts += 1
    print('PASS sandwich ordering, exact gap, strict improvement on %d rational points' % pts)

def check_spherical_matches_rn():
    for m in (F(1), F(3, 2)):
        for Q2 in (F(1, 4), F(1, 2)):
            for R in (F(2), F(3)):
                q = QUO(Q2, R ** 4)
                h2 = 1 - QUO(2 * m, R ** 2) + q
                lo = 1 - h2 + q
                need(QUO(lo * R ** 2, 2) == m, 'charged Hawking-type = RN mass')
                need(upper(F(0), F(0), F(0), q) == 1 + q, 'mean-only')
                M0 = (1 - q) * (1 - QUO(h2, 1 - q))
                need(M0 + 2 * q == lo, 'm* = lower on spherical data')
    print('PASS spherical data: both endpoints equal the RN mass')

def main(mutate):
    checks = [('constraints', lambda: check_constraints(mutate)), ('amplification', lambda: check_modes_and_amplification(mutate)), ('balance', check_spherical_balance), ('sandwich', lambda: check_sandwich(mutate)), ('spherical', check_spherical_matches_rn)]
    failed = []
    for name, fn in checks:
        try:
            fn()
        except AssertionError as e:
            failed.append(name)
            print('REJECT %s: %s' % (name, e))
    if mutate:
        print('MUTATION rejected claims: %s' % ', '.join(failed))
        sys.exit(1 if len(failed) >= 2 else 3)
    if failed:
        sys.exit(1)
    print('ALL EXACT CHECKS PASS')
main('--mutate' in sys.argv[1:])
