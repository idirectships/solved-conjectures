"""Exact (zero-float) verifier for the n-dimensional multi-horizon charged
Penrose bound.  Run:   python3 -I -S verify_nd_charged_penrose.py [--mutate]

Exit codes
  normal  : 0 all checks pass, 2 a check or the AST gate failed
  --mutate: 1 every corrupted claim was rejected (expected), 3 some survived

Only int and fractions.Fraction arithmetic is used.  The AST self-gate runs
first and refuses to continue if this file contains a float or complex literal,
a division operator, a power operator, a float/complex/sqrt/pow call, or a
numeric-library import.  Roots are certified by integer bisection brackets.
"""
import ast
import hashlib
import sys
from fractions import Fraction

BANNED_NAMES = {"float", "complex", "sqrt", "pow", "eval", "exec", "compile",
                "__import__", "Decimal", "math", "cmath", "numpy", "sympy",
                "mpmath", "random", "statistics"}
BANNED_ATTRS = BANNED_NAMES | {"__truediv__", "__rtruediv__", "__pow__",
                               "__rpow__", "__itruediv__"}
BANNED_IMPORTS = {"math", "cmath", "decimal", "numpy", "sympy", "mpmath",
                  "random", "statistics"}


def gate(src, name="<src>"):
    """Return a list of violations found in the Python source text."""
    tree = ast.parse(src, name)
    bad = []
    for node in ast.walk(tree):
        line = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append((line, "float/complex literal " + repr(node.value)))
        elif isinstance(node, ast.Div):
            bad.append((line, "division operator"))
        elif isinstance(node, ast.Pow):
            bad.append((line, "power operator (use ipow)"))
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            bad.append((line, "banned name " + node.id))
        elif isinstance(node, ast.Attribute) and node.attr in BANNED_ATTRS:
            bad.append((line, "banned attribute " + node.attr))
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in BANNED_IMPORTS:
                    bad.append((line, "banned import " + a.name))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in BANNED_IMPORTS:
                bad.append((line, "banned import from " + str(node.module)))
    return bad


def read_self():
    with open(__file__, "r", encoding="utf-8") as fh:
        return fh.read()


SRC = read_self()
_VIOLATIONS = gate(SRC, __file__)
if _VIOLATIONS:
    for ln, why in _VIOLATIONS:
        print("GATE FAIL line " + str(ln) + ": " + why)
    sys.exit(2)

# ---------------------------------------------------------------- exact helpers


class Fail(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise Fail(msg)


def ipow(a, k):
    r = 1
    for _ in range(k):
        r = r * a
    return r


def inv(a):
    a = Fraction(a)
    return Fraction(a.denominator, a.numerator)


def iroot_floor(M, k):
    """Largest integer v with v^k <= M."""
    lo, hi = 0, 1
    while ipow(hi, k) <= M:
        hi = hi << 1
    while hi - lo > 1:
        mid = (lo + hi) >> 1
        if ipow(mid, k) <= M:
            lo = mid
        else:
            hi = mid
    return lo


BITS = 64


def s_bracket(N, k):
    """Rational lo <= N^(1/k) <= hi (equal when N is a perfect k-th power)."""
    v = iroot_floor(N << (k * BITS), k)
    lo = Fraction(v, 1 << BITS)
    if ipow(v, k) == (N << (k * BITS)):
        return lo, lo
    return lo, Fraction(v + 1, 1 << BITS)


def b_true(s):
    return (2 * s - 1) * inv(s * s)


def b_wrong(s):
    return (2 * s - 1) * inv(s)


def profile(x):
    return 1 + x * x if x <= 1 else 2 * x


# default (claimed) formulas; mutants replace entries
CLAIMS = {
    "root_exponent": lambda n: n - 1,      # s = N^(1/(n-1))
    "bfun": b_true,                        # b = (2s-1)/s^2
    "holder_const": lambda N: N,           # (sum rho^(n-2))^(n-1) <= N (sum rho^(n-1))^(n-2)
    "throat": lambda e, w: e * w,          # RN throat y = e w
    "witnesses": None,                     # filled below
}

# n, h, x, tau0, m, naive-minus-m
WITNESSES = [
    (3, Fraction(9, 10), Fraction(5, 4), Fraction(1, 4), Fraction(181, 144), Fraction(7, 288)),
    (4, Fraction(19, 20), Fraction(23, 20), Fraction(1, 2), Fraction(17503, 15200), Fraction(37, 3800)),
    (5, Fraction(19, 20), Fraction(11, 10), Fraction(1, 2), Fraction(8371, 7600), Fraction(27, 7600)),
]
CLAIMS["witnesses"] = WITNESSES

EGRID = [Fraction(1, 19), Fraction(1, 3), Fraction(2, 5), Fraction(7, 9), Fraction(1, 39)]
WGRID = [Fraction(1), Fraction(3, 7), Fraction(5, 2), Fraction(11, 3)]
NS = (3, 4, 5, 6, 7, 8)

# ---------------------------------------------------------------- checks


def check_gate_negative_controls(c):
    cases = {
        "float literal": "x = 0.5\n",
        "scientific float": "x = 1e-3\n",
        "complex literal": "x = 1j\n",
        "division": "x = 1 / 2\n",
        "augmented division": "x = 1\nx /= 2\n",
        "float call": "x = float(1)\n",
        "complex call": "x = complex(1)\n",
        "sqrt call": "y = sqrt(2)\n",
        "math import": "import math\nz = math.sqrt(2)\n",
        "power operator": "x = 2 ** 3\n",
    }
    for label, text in cases.items():
        need(len(gate(text)) > 0, "gate failed to reject: " + label)
    need(gate("x = Fraction(1, 2) * 3 + 4 // 1\n") == [], "gate rejected clean code")
    return "gate rejects " + str(len(cases)) + " forbidden constructs, accepts clean exact code"


def check_harmonic(c):
    for n in range(3, 13):
        j = n - 2
        need(j * (j + 2 - n) == 0, "r^-(n-2) not harmonic for n=" + str(n))
        if n > 3:
            j2 = n - 3
            need(j2 * (j2 + 2 - n) != 0, "control: r^-(n-3) should not be harmonic")
    return "r^-(n-2) harmonic in R^n for n=3..12 (j(j+2-n)=0), r^-(n-3) is not"


def check_ode_and_masscharge(c):
    for e in EGRID:
        for H in (Fraction(0), Fraction(1, 5), Fraction(2), Fraction(17, 3)):
            P = (1 + H) * (1 + e * e * H)
            P1 = (1 + e * e) + 2 * e * e * H
            P2 = 2 * e * e
            need(2 * P * P2 - P1 * P1 == -ipow(1 - e * e, 2),
                 "psi'' = -k psi^-3 identity failed")
    return "psi=sqrt(UV): 2PP''-P'^2 = -(1-e^2)^2, so psi''=-k/psi^3 with k=(1-e^2)^2/4 (n-independent)"


def check_throat_and_rn(c):
    for e in EGRID:
        for w in WGRID:
            y = c["throat"](e, w)
            Fy = (y + w) * (y + e * e * w) * inv(y)
            R = w * ipow(1 + e, 2)
            need(Fy == R, "F(throat) != w(1+e)^2")
            # F(y)=y+(1+e^2)w+e^2 w^2/y ; F'(y)=1-e^2 w^2/y^2
            need(1 - e * e * w * w * inv(y * y) == 0, "F'(throat) != 0")
            for y2 in (Fraction(1, 2), Fraction(2), Fraction(7, 3)):
                need(y2 * ((y2 + w) * (y2 + e * e * w) * inv(y2) - R) == ipow(y2 - e * w, 2),
                     "y(F-R)=(y-ew)^2 failed")
            m = (1 + e * e) * w
            Q = (1 - e * e) * w
            need(2 * m == R + Q * Q * inv(R), "isolated RN: 2m != R + Q^2/R")
            need(m >= Q, "m >= Q failed")
            need(Q * inv(R) == (1 - e) * inv(1 + e), "Q/R != (1-e)/(1+e)")
    return "isolated n-dim RN: R=rho^(n-2)=w(1+e)^2, 2m=R+Q^2/R, Q/R=(1-e)/(1+e), throat minimizes area radius"


def check_holder(c):
    tuples = {
        2: [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(1, 3)), (Fraction(5), Fraction(2, 7))],
        3: [(Fraction(1), Fraction(1), Fraction(1)), (Fraction(2), Fraction(1), Fraction(1, 2))],
        4: [(Fraction(3), Fraction(3), Fraction(3), Fraction(3)),
            (Fraction(1), Fraction(2), Fraction(3), Fraction(1, 5))],
    }
    for n in NS:
        for N, tl in tuples.items():
            const = c["holder_const"](N)
            for t in tl:
                lhs = ipow(sum(ipow(r, n - 2) for r in t), n - 1)
                rhs = ipow(sum(ipow(r, n - 1) for r in t), n - 2)
                need(lhs <= N * rhs, "Holder bound violated (true constant N)")
                if len(set(t)) == 1:
                    need(lhs == const * rhs, "Holder equality case: claimed constant wrong")
    return "(sum rho_i^(n-2))^(n-1) <= N (sum rho_i^(n-1))^(n-2), equality iff equal, n=3..8, N=2..4"


def intervals(n, N, c):
    k = c["root_exponent"](n)
    lo, hi = s_bracket(N, k)
    bfun = c["bfun"]
    return (lo, hi), (bfun(hi), bfun(lo))


def check_formula_and_n3(c):
    for n in NS:
        for N in range(1, 41):
            (slo, shi), (blo, bhi) = intervals(n, N, c)
            need(ipow(slo, n - 1) <= N <= ipow(shi, n - 1), "s^(n-1)=N bracket failed n=" + str(n) + " N=" + str(N))
            need(blo <= bhi, "b interval inverted")
            need(bhi - blo < Fraction(1, 1 << 50), "b interval too wide")
            if N == 1:
                need(blo == 1 and bhi == 1, "b_{1,n} != 1")
    # n = 3 recovery: b N = 2 sqrt(N) - 1  <=>  (bN+1)^2 = 4N
    for N in range(1, 61):
        _, (blo, bhi) = intervals(3, N, c)
        need(ipow(blo * N + 1, 2) <= 4 * N <= ipow(bhi * N + 1, 2),
             "n=3 recovery failed: b_{N,3} != (2 sqrt N - 1)/N at N=" + str(N))
        r = iroot_floor(N, 2)
        if r * r == N:
            need(blo == bhi == Fraction(2 * r - 1, N), "perfect-square N: b != (2r-1)/r^2")
    return "b_{N,n}=(2s-1)/s^2, s^(n-1)=N bracketed to 2^-64; n=3 gives (b N+1)^2=4N for N<=60"


def check_sharpness(c):
    bfun = c["bfun"]
    for n in (3, 4, 5, 6):
        for r in (Fraction(2), Fraction(3), Fraction(3, 2), Fraction(5, 4)):
            s = r
            N = ipow(s, n - 1)       # exact rational power; need not be an integer here
            b = bfun(s)
            xs = [Fraction(i, 12) * s for i in range(0, 13)] + [Fraction(1), Fraction(1, 2), Fraction(17, 16)]
            for x in xs:
                if x > s:
                    continue
                need(1 + b * x * x <= profile(x),
                     "claimed b not admissible at x=" + str(x) + " (n=" + str(n) + ", s=" + str(s) + ")")
                # exact factorization identities with c=(2s-1)/s^2
                cc = (2 * s - 1) * inv(s * s)
                lhs = s * s * (profile(x) - 1 - cc * x * x)
                rhs = ipow(s - 1, 2) * x * x if x <= 1 else (s - x) * ((s - 1) + (2 * s - 1) * (x - 1))
                need(lhs == rhs and rhs >= 0, "factorization identity failed")
            need(1 + b * s * s == profile(s), "no saturation at x=s for claimed b")
            bigger = b + Fraction(1, 1000)
            need(not (1 + bigger * s * s <= profile(s)), "b+1/1000 should violate at x=s")
            del N
    # classification iff on a grid of (a, b)
    for s in (Fraction(3, 2), Fraction(2), Fraction(7, 4)):
        for a in (Fraction(-1), Fraction(0), Fraction(1, 2), Fraction(1), Fraction(11, 10)):
            for b in (Fraction(-1, 2), Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(3, 4), Fraction(1)):
                claim = (a <= 1) and (a + b * s * s <= 2 * s)
                grid = [Fraction(i, 24) * s for i in range(25)] + [Fraction(1)]
                real = all(a + b * x * x <= profile(x) for x in grid)
                if claim:
                    need(real, "classification: claimed admissible but grid violates")
                else:
                    need(not (a + b * Fraction(0) <= profile(Fraction(0))) or
                         not (a + b * s * s <= profile(s)),
                         "classification: non-admissible pair has no witness at x=0 or x=s")
    return "F(x)>=1+b x^2 on [0,s] with equality only at endpoints; any larger b fails at x=s; (a,b) classification"


def check_monotone(c):
    for n in (3, 4, 5, 6, 7):
        for N in range(1, 40):
            _, (b1lo, b1hi) = intervals(n, N, c)
            _, (b2lo, b2hi) = intervals(n, N + 1, c)
            need(b2hi < b1lo, "b not strictly decreasing in N at n=" + str(n) + " N=" + str(N))
            if N >= 2:
                need(b1hi < 1, "b_{N,n} < 1 failed")
        for N in range(2, 30):
            _, (clo, chi) = intervals(n, N, c)
            _, (dlo, dhi) = intervals(n + 1, N, c)
            need(chi < dlo, "b not strictly increasing in n at N=" + str(N) + " n=" + str(n))
    return "b_{N,n} strictly decreasing in N, strictly increasing in n, <1 for N>=2 (certified brackets)"


def Spow(n, tau):
    """S(tau)^(n-1) for N=2 weights: (1+tau^(n-2))^(n-1) / (1+tau^(n-1))^(n-2)."""
    return Fraction(ipow(1 + ipow(tau, n - 2), n - 1), ipow(1 + ipow(tau, n - 1), n - 2))


def check_witnesses(c):
    out = []
    for (n, h, x, tau0, m_claim, gap_claim) in c["witnesses"]:
        need(0 < h < 1 and h < x and x * h > 1, "witness n=" + str(n) + ": need h<x, xh>1")
        ratio = ipow(x * inv(h), n - 1)
        need(Spow(n, tau0) < ratio < 2, "witness n=" + str(n) + ": bracket S(tau0)^(n-1) < (x/h)^(n-1) < 2 failed")
        need(2 * ipow(h * h, n - 1) > 1, "witness window h^2 s > 1 failed")
        e = (1 - h) * inv(1 + h)
        need(0 < e < 1 and (1 - e) * inv(1 + e) == h, "e<->h relation failed")
        need((1 + e * e) * inv(1 - e * e) == (h + inv(h)) * inv(2), "m/Q != (h+1/h)/2")
        m = x * (h + inv(h)) * inv(2)
        need(m == m_claim, "witness n=" + str(n) + ": mass claim wrong (computed " + str(m) + ")")
        naive = (1 + x * x) * inv(2)
        need(naive - m == gap_claim and gap_claim > 0, "witness n=" + str(n) + ": naive gap claim wrong")
        need(m < naive, "naive inequality not violated")
        need(m >= x, "charged PMT m>=Q violated")
        need(1 + x * x - x * (h + inv(h)) == (x - h) * (x * h - 1) * inv(h), "violation identity failed")
        # consistency with the sharp bound 2m >= 1 + b x^2 (b upper-bracketed)
        (slo, shi), (blo, bhi) = intervals(n, 2, c)
        need(2 * m >= 1 + bhi * x * x, "witness contradicts sharp bound b_{2,n}")
        need(x < slo, "witness charge exceeds ceiling s")
        out.append("n=" + str(n) + " x=" + str(x) + " m=" + str(m) + " gap=" + str(naive - m))
    return "N=2 witnesses ok: " + "; ".join(out)


def check_separated_profile(c):
    for n in (3, 4, 5, 6):
        need(Spow(n, Fraction(1)) == 2, "S(1)^(n-1) != 2")
        prev = Fraction(1)
        for i in range(1, 17):
            tau = Fraction(i, 16)
            cur = Spow(n, tau)
            need(cur > prev, "S not increasing on grid at n=" + str(n))
            need(cur > 1, "S>1 failed")
            prev = cur
        need(Spow(n, Fraction(1, 1 << 20)) < 1 + Fraction(1, 1 << 10), "S(0+) != 1")
    return "S(tau)^(n-1) strictly increases from 1 to 2 on a 1/16 grid, n=3..6 (grid check, not a proof)"


def check_saturation(c):
    for s in (Fraction(3, 2), Fraction(2), Fraction(7, 5)):
        b = b_true(s)
        for j in range(1, 21):
            h = 1 - Fraction(1, 1 << j)
            gap = h * s * (h + inv(h)) - (1 + b * ipow(h * s, 2))
            need(gap == (s - 1) * (1 - h * h), "saturation gap identity failed")
            need(gap > 0, "gap must be positive")
        need(gap < Fraction(1, 1 << 17), "gap does not tend to 0")
    return "equal weights x=hs: gap to sharp bound is exactly (s-1)(1-h^2) -> 0 as e->0"


CHECKS = [
    ("gate negative controls", check_gate_negative_controls),
    ("harmonic r^-(n-2)", check_harmonic),
    ("psi ODE / n-independence", check_ode_and_masscharge),
    ("isolated RN throat, mass, charge", check_throat_and_rn),
    ("Holder charge ceiling s=N^(1/(n-1))", check_holder),
    ("formula b_{N,n} and n=3 recovery", check_formula_and_n3),
    ("sharpness / classification", check_sharpness),
    ("strict monotonicity", check_monotone),
    ("separated-limit profile S", check_separated_profile),
    ("N=2 witnesses n=3,4,5", check_witnesses),
    ("approach to sharp bound", check_saturation),
]


def run_all(c):
    notes = []
    for label, fn in CHECKS:
        notes.append((label, fn(c)))
    return notes


def mutants():
    def with_(**kw):
        d = dict(CLAIMS)
        d.update(kw)
        return d
    bad_w = list(WITNESSES)
    bad_w[1] = (4, Fraction(19, 20), Fraction(23, 20), Fraction(1, 2),
                Fraction(17503, 15200) + Fraction(1, 1000), Fraction(37, 3800))
    out_w = list(WITNESSES)
    out_w[2] = (5, Fraction(19, 20), Fraction(6, 5), Fraction(1, 2), Fraction(8371, 7600), Fraction(27, 7600))
    return [
        ("M1 exponent 1/n instead of 1/(n-1)", with_(root_exponent=lambda n: n)),
        ("M2 b=(2s-1)/s instead of (2s-1)/s^2", with_(bfun=b_wrong)),
        ("M3 Holder constant N-1", with_(holder_const=lambda N: N - 1)),
        ("M4 RN throat at y=w", with_(throat=lambda e, w: w)),
        ("M5 n=4 witness mass off by 1/1000", with_(witnesses=bad_w)),
        ("M6 n=5 witness charge 6/5 outside window", with_(witnesses=out_w)),
    ]


def main():
    if not (sys.flags.isolated and sys.flags.no_site):
        print("note: run as `python3 -I -S verify_nd_charged_penrose.py`")
    print("AST gate: PASS (no float/complex literal, no / or **, no float/complex/sqrt/pow, no math imports)")
    print("source sha256 " + hashlib.sha256(SRC.encode("utf-8")).hexdigest())
    if "--mutate" in sys.argv[1:]:
        rejected = 0
        survived = 0
        for label, claims in mutants():
            try:
                run_all(claims)
            except Fail as ex:
                rejected += 1
                print("REJECTED  " + label + "  <- " + str(ex))
            else:
                survived += 1
                print("SURVIVED  " + label)
        for label, extra in (("M7 injected float literal", "\nbad = 0.5\n"),
                             ("M8 injected division", "\nbad = 1 / 2\n"),
                             ("M9 injected sqrt via math", "\nimport math\nbad = math.sqrt(2)\n")):
            v = gate(SRC + extra, "<mutated>")
            if v:
                rejected += 1
                print("REJECTED  " + label + "  <- " + v[0][1])
            else:
                survived += 1
                print("SURVIVED  " + label)
        print("mutation summary: " + str(rejected) + " rejected, " + str(survived) + " survived")
        return 1 if survived == 0 and rejected >= 2 else 3
    try:
        for label, note in run_all(CLAIMS):
            print("PASS " + label + ": " + note)
    except Fail as ex:
        print("FAIL " + str(ex))
        return 2
    print("ALL CHECKS PASSED (exact rational arithmetic only)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
