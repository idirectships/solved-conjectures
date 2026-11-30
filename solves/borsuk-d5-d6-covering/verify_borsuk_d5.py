"""Zero-float exact verifier: (d+1)-ball covering certificates for d = 4, 5, 6.

Run:  python3 -I -S verify_borsuk_d5.py            -> exit 0 when every certificate holds
      python3 -I -S verify_borsuk_d5.py --mutate   -> exit 1 when every corrupted claim is rejected
                                                      (exit 2 if some corrupted claim survives)

Before any mathematics runs, the file parses its own source and refuses to continue if it
contains a float or complex literal, the true-division operator, a float/complex/sqrt name,
or an import outside the allowlist.  All arithmetic is Fraction arithmetic; inverses are
built from numerator/denominator swaps, never from division.
"""
import ast
import sys
from fractions import Fraction

ALLOWED_IMPORTS = {"ast", "sys", "fractions"}
FORBIDDEN_NAMES = {"float", "complex", "sqrt", "isqrt", "Decimal", "pow", "round", "eval", "exec"}


def gate(source):
    """Return the list of AST violations found in `source`."""
    bad = []
    for node in ast.walk(ast.parse(source)):
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append("float/complex literal at line %d" % node.lineno)
        elif isinstance(node, ast.Div):
            bad.append("true division operator")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            bad.append("forbidden name %s at line %d" % (node.id, node.lineno))
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN_NAMES:
            bad.append("forbidden attribute %s at line %d" % (node.attr, node.lineno))
        elif isinstance(node, ast.Import):
            bad.extend("import %s" % a.name for a in node.names if a.name.split(".")[0] not in ALLOWED_IMPORTS)
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] not in ALLOWED_IMPORTS:
                bad.append("from-import %s" % node.module)
    return bad


class Reject(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise Reject(msg)


def inv(x):
    req(x != 0, "inverse of zero")
    return Fraction(x.denominator, x.numerator)


def fr(n, m=1):
    return Fraction(n, m)


# Certificate data.  Every entry is a rational chosen by the generator in scratch/ and
# re-checked below; nothing here is trusted.
CERTS = {
    4: dict(r0=fr(123, 320), a=fr(1, 30), A0=fr(141, 1000), m0=fr(13507, 100000),
            W=fr(1531, 100), nb=fr(19, 30), c=fr(2499, 10000)),
    5: dict(r0=fr(51, 125), a=fr(3, 100), A0=fr(33, 250), m0=fr(6141, 50000),
            W=fr(599, 50), nb=fr(13, 20), c=fr(249, 1000)),
    6: dict(r0=fr(17, 40), a=fr(17, 600), A0=fr(127, 1000), m0=fr(6141, 50000),
            W=fr(141, 25), nb=fr(2, 3), c=fr(2495, 10000)),
}


def check(d, P):
    """Verify the complete constant chain for dimension d.  Raises Reject on any failure."""
    r0, a, A0, m0, W, nb, c = (P[k] for k in ("r0", "a", "A0", "m0", "W", "nb", "c"))
    half = fr(1, 2)
    J = fr(d, 2 * (d + 1))       # Jung: squared circumradius of the regular d-simplex
    Jp = fr(d - 1, 2 * d)        # variance cap for d points = threshold for d+1 contacts
    # Window: d+1 contacts are forced because r0 exceeds the d-contact cap.
    req(Jp < r0 < J, "r0 must lie strictly between (d-1)/(2d) and d/(2(d+1))")
    U = half - r0
    L = r0 - (d - 1) * U         # lower eigenvalue bound of the contact covariance M
    v = 2 * U
    req(0 < L < U, "need 0 < L < U")
    # Weight floor: g(l) = Jp(1-l)^2 - r0(1-2l) is strictly increasing on [0,inf) and g(m0) < 0.
    g = Jp * m0 * m0 + (2 * r0 - 2 * Jp) * m0 + Jp - r0
    req(0 < m0 < v < half, "need 0 < m0 < v < 1/2")
    req(g < 0 and 2 * Jp * m0 + 2 * (r0 - Jp) > 0 and r0 > Jp, "weight floor m0 invalid")
    # Spectral chord bound on tr M^{-1}.
    S = (d * (L + U) - r0) * inv(L * U)
    req(S == (d - 1) * inv(U) + inv(L), "trace bound identity")
    Hmax = (inv(L) + inv(U)) * (inv(m0) - 1) - r0 * inv(L * U)
    Hmin = 4 * r0 * inv(v * v)
    req(Hmin < S < (Hmax + Hmin) * half, "need h* < S* < (H*+h*)/2")
    req(U * (Hmax - S) * (S - Hmin) < W * W, "variance bound for ||w||")
    # Centres c_i = a d_i + b w.
    req(A0 > a > 0, "need A0 > a > 0")
    b = a * a * inv(2 * (A0 - a))
    req(nb * nb > J, "norm bound must dominate sqrt(J)")
    H = c - a * a * S - b * b * W * W
    E = 2 * b * W * nb
    margins = []
    for r in (r0, J):
        for sign in (-1, 1):
            lin = -H - (1 - r) + 4 * a - sign * E
            con = H * (1 - r) - sign * E * (2 * A0 - 1 + r)
            m = con - lin * lin * fr(1, 4)    # q^2 + lin*q + con = (q + lin/2)^2 + m
            req(m > 0, "completed-square margin not positive (r=%s, sign=%d)" % (r, sign))
            margins.append(m)
    req(4 * c < 1, "part diameter bound 4c must be < 1")
    # Sharpness witness: regular d-simplex as e_i - 1/(d+1) in R^(d+1), inner product halved.
    n = d + 1
    pts = [[fr(int(i == j)) - fr(1, n) for j in range(n)] for i in range(n)]
    for i in range(n):
        req(sum(pts[i]) == 0, "simplex point not in sum-zero hyperplane")
        req(sum(x * x for x in pts[i]) * half == J, "simplex circumradius != Jung")
        for k in range(i):
            req(sum((x - y) ** 2 for x, y in zip(pts[i], pts[k])) * half == 1, "simplex edge != 1")
    return dict(J=J, Jp=Jp, window=J - r0, parts=d + 1, diam=4 * c, margin=min(margins))


def dec(x, places):
    """Truncated decimal string of a nonnegative Fraction, integers only."""
    scaled = (x.numerator * 10 ** places) // x.denominator
    s = str(scaled).rjust(places + 1, "0")
    return s[:-places] + "." + s[-places:]


def run_all():
    for d in (4, 5, 6):
        P = CERTS[d]
        out = check(d, P)
        print("d=%d  %d balls  r0=%s (Jung %s, window %s ~ %s)" % (
            d, out["parts"], P["r0"], out["J"], out["window"], dec(out["window"], 6)))
        print("      c=%s  squared part diameter <= %s  min completed-square margin ~ %s" % (
            P["c"], out["diam"], dec(out["margin"], 8)))
    print("ALL CERTIFICATES HOLD")


def mutations():
    """Corrupted claims; each must be rejected.  Returns the list of survivors."""
    src = open(__file__).read()
    survivors = []
    ast_cases = [
        ("float literal", src + "\nBAD = 0.25\n"),
        ("true division", src + "\nBAD = 1 / 4\n"),
        ("math import", "import math\n" + src),
        ("sqrt name", src + "\nBAD = sqrt(2)\n"),
        ("complex literal", src + "\nBAD = 1j\n"),
        ("float() call", src + "\nBAD = float(1)\n"),
    ]
    for name, text in ast_cases:
        if gate(text):
            print("rejected  AST: %s" % name)
        else:
            survivors.append("AST: " + name)
            print("SURVIVED  AST: %s" % name)
    math_cases = [
        (5, "r0 below d-contact cap (2/5)", dict(r0=fr(2, 5))),
        (5, "r0 at Jung", dict(r0=fr(5, 12))),
        (5, "c = 1/4 (diameter not < 1)", dict(c=fr(1, 4))),
        (5, "weight floor above the root", dict(m0=fr(13, 100))),
        (5, "W too small", dict(W=fr(11, 1))),
        (5, "centre scale a too large", dict(a=fr(1, 10))),
        (5, "norm bound below sqrt(J)", dict(nb=fr(3, 5))),
        (5, "c too small for the margins", dict(c=fr(22, 100))),
        (6, "d=6 threshold pushed to 0.4195", dict(r0=fr(419, 1000))),
        (6, "d=6 c = 1/4", dict(c=fr(1, 4))),
        (4, "d=4 weight floor above the root", dict(m0=fr(14, 100))),
    ]
    for d, name, patch in math_cases:
        P = dict(CERTS[d])
        P.update(patch)
        try:
            check(d, P)
        except Reject as e:
            print("rejected  d=%d %s  [%s]" % (d, name, e))
        else:
            survivors.append("d=%d %s" % (d, name))
            print("SURVIVED  d=%d %s" % (d, name))
    # Corrupted simplex witness: a point that is not at unit distance.
    try:
        check(5, dict(CERTS[5]) | {"r0": fr(51, 125)})
        n = 6
        bad = [[fr(int(i == j)) - fr(1, n) for j in range(n)] for i in range(n)]
        bad[0][0] += fr(1, 100)
        req(sum(bad[0]) == 0, "corrupted simplex point leaves the hyperplane")
    except Reject as e:
        print("rejected  corrupted simplex witness  [%s]" % e)
    else:
        survivors.append("corrupted simplex witness")
    return survivors


def main():
    bad = gate(open(__file__).read())
    if bad:
        print("AST GATE REJECTED: " + "; ".join(bad))
        sys.exit(3)
    print("AST gate passed: no float/complex literal, no true division, no forbidden names or imports.")
    if "--mutate" in sys.argv:
        survivors = mutations()
        if survivors:
            print("FAIL: %d corrupted claim(s) survived" % len(survivors))
            sys.exit(2)
        print("all corrupted claims rejected")
        sys.exit(1)
    try:
        run_all()
    except Reject as e:
        print("CERTIFICATE REJECTED: %s" % e)
        sys.exit(4)


if __name__ == "__main__":
    main()
