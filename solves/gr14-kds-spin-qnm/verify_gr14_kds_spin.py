#!/usr/bin/env python3
"""GR #14 certificate: Kerr-de Sitter Teukolsky quasinormal modes, spin weights s=-2..2.

Pure integer / Fraction arithmetic. No float or complex literals, no true division,
no square-root or numeric-library imports (enforced by the AST gate below, which runs
on this very file BEFORE anything else is executed).

    python3 -I -S verify_gr14_kds_spin.py            exit 0 on a full certificate
    python3 -I -S verify_gr14_kds_spin.py --alt      independent box/radii/matching points
    python3 -I -S verify_gr14_kds_spin.py --mutate   exit 1 when every corrupted claim and
                                                     every AST probe is rejected (exit 2 if
                                                     any corruption is wrongly accepted)

See BLACKBOARD.md for the equations and GR14_KDS_SPIN_REPORT.md for the proof sketch.
"""
import ast
import sys

BANNED_NAMES = ("float", "complex", "sqrt", "eval", "exec", "compile", "__import__")
BANNED_IMPORTS = ("math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy",
                  "statistics", "random")


def zero_float_gate(source, label):
    """Violations of the zero-float policy found in `source` (list of tuples)."""
    tree = ast.parse(source)
    bad = []
    for node in ast.walk(tree):
        where = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in ("float", "complex"):
            bad.append((label, where, "float/complex literal"))
        elif isinstance(node, ast.Div):
            bad.append((label, where, "true division"))
        elif isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            bad.append((label, where, "banned name " + node.id))
        elif isinstance(node, ast.Attribute) and node.attr in BANNED_NAMES:
            bad.append((label, where, "banned attribute " + node.attr))
        elif isinstance(node, ast.Import):
            for item in node.names:
                if item.name.split(".")[0] in BANNED_IMPORTS:
                    bad.append((label, where, "numeric import " + item.name))
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in BANNED_IMPORTS:
                bad.append((label, where, "numeric import " + str(node.module)))
            for item in node.names:
                if item.name in BANNED_NAMES:
                    bad.append((label, where, "banned import name " + item.name))
        elif (isinstance(node, ast.BinOp) and isinstance(node.op, ast.Pow)
              and isinstance(node.right, ast.UnaryOp) and isinstance(node.right.op, ast.USub)):
            bad.append((label, where, "negative exponent (float result)"))
    return bad


if __name__ == "__main__":
    with open(__file__, encoding="utf-8") as _handle:
        _violations = zero_float_gate(_handle.read(), "self")
    if _violations:
        for _v in _violations:
            print("GATE-REJECT", *_v, file=sys.stderr)
        sys.exit(3)

from fractions import Fraction as F

GRID = 1 << 120
TOL = F(1, 1 << 90)


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


def fd(a, b):
    """Exact Fraction quotient without the true-division operator."""
    b = F(b)
    check(b != 0, "division by zero")
    return F(a) * F(b.denominator, b.numerator)


def isqrt(n):
    check(n >= 0, "negative isqrt")
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            return x
        x = y


def lo_grid(x):
    return F(x) * GRID // 1


def hi_grid(x):
    return -((-F(x) * GRID) // 1)


class Iv:
    """Closed real interval, integer endpoints in units of 2^-120, directed rounding."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(lo <= hi, "reversed interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __add__(self, o):
        o = pt(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __sub__(self, o):
        return self + (-pt(o))

    def __rsub__(self, o):
        return pt(o) + (-self)

    def __mul__(self, o):
        o = pt(o)
        ends = (self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi)
        return Iv(min(ends) // GRID, -((-max(ends)) // GRID))

    __rmul__ = __mul__

    def inv(self):
        check(self.lo * self.hi > 0, "interval denominator contains zero")
        return Iv(GRID * GRID // self.hi, -((-GRID * GRID) // self.lo))

    def div(self, o):
        return self * pt(o).inv()

    def ub(self):
        return F(max(-self.lo, self.hi), GRID)


def pt(x):
    if isinstance(x, Iv):
        return x
    return Iv(lo_grid(x), hi_grid(x))


class CB:
    """Complex box: pair of real intervals."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=None):
        self.re = pt(re)
        self.im = pt(0) if im is None else pt(im)

    def __neg__(self):
        return CB(-self.re, -self.im)

    def __add__(self, o):
        o = cb(o)
        return CB(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        return self + (-cb(o))

    def __rsub__(self, o):
        return cb(o) + (-self)

    def __mul__(self, o):
        o = cb(o)
        return CB(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __pow__(self, n):
        out = CB(1)
        for _ in range(n):
            out = out * self
        return out

    def timesI(self):
        return CB(-self.im, self.re)

    def inv(self):
        den = self.re * self.re + self.im * self.im
        check(den.lo > 0, "complex denominator contains zero")
        rd = den.inv()
        return CB(self.re * rd, -(self.im * rd))

    def absub(self):
        r = max(-self.re.lo, self.re.hi)
        i = max(-self.im.lo, self.im.hi)
        n2 = r * r + i * i
        k = isqrt(n2)
        if k * k < n2:
            k += 1
        return F(k, GRID)


def cb(x):
    return x if isinstance(x, CB) else CB(x)


class Poly:
    """Polynomial in x with complex-box coefficients."""

    def __init__(self, coefs):
        self.c = [cb(z) for z in coefs]

    def deg(self):
        return len(self.c)

    def co(self, i):
        return self.c[i] if i < len(self.c) else CB(0)

    def __add__(self, o):
        o = poly(o)
        n = max(len(self.c), len(o.c))
        return Poly([self.co(i) + o.co(i) for i in range(n)])

    __radd__ = __add__

    def __neg__(self):
        return Poly([-z for z in self.c])

    def __sub__(self, o):
        return self + (-poly(o))

    def __rsub__(self, o):
        return poly(o) + (-self)

    def __mul__(self, o):
        if not isinstance(o, Poly):
            return Poly([z * o for z in self.c])
        out = [CB(0) for _ in range(len(self.c) + len(o.c) - 1)]
        for i, zi in enumerate(self.c):
            for j, zj in enumerate(o.c):
                out[i + j] = out[i + j] + zi * zj
        return Poly(out)

    def __rmul__(self, o):
        return self.__mul__(o)

    def timesI(self):
        return Poly([z.timesI() for z in self.c])

    def der(self):
        return Poly([self.c[i] * i for i in range(1, len(self.c))] or [CB(0)])

    def at(self, x):
        out = CB(0)
        for z in reversed(self.c):
            out = out * x + z
        return out

    def norm(self, rho):
        return sum((z.absub() * rho ** i for i, z in enumerate(self.c)), F(0))

    def drop0(self):
        return Poly([CB(0)] + self.c[1:])


def poly(x):
    return x if isinstance(x, Poly) else Poly([x])


X = Poly([0, 1])


# ---------------------------------------------------------------- geometry

def geometry(e, a):
    p = pt(1) - e * e
    h = (pt(1) - (a * a).div(p)).div(pt(4) - p + a * a)
    al = h * a * a
    check(p.lo > 0 and h.lo > 0, "positive Lambda and horizon product")
    return p, h, al, pt(1) + al


def check_horizons(e, a):
    """Target box only: e>0, a>0, remaining quadratic root lies below the event horizon."""
    p, h, al, xi = geometry(e, a)
    b_abs = (a * a).div(p * h)
    event = pt(1) - e
    check(e.lo > 0 and a.lo > 0, "rotating subextremal target box")
    check((event * event + event * 2 - b_abs).lo > 0, "inner root must lie below r_+")
    return p, h, al, xi


# ---------------------------------------------------------------- radial chart

def radial_polys(s, mu, e, a, m, v0, delta, lam, lam0):
    """Radial chart with v = v0 + delta. Returns full polys and v-cancelled deviation polys."""
    v = v0 + delta
    p, h, al, xi = geometry(e, a)
    one_a2 = pt(1) + a * a
    w = (cb(e) * v + CB(xi * a * m)) * CB(one_a2.inv())
    g = Poly([CB(3 * h - (a * a).div(p)), CB(h * e * 4), CB(h * e * e)])
    gp = g.der()
    ud = Poly([0, w * 2, w * e])          # U - v
    u = Poly([v]) + ud
    up = ud.der()
    one_ex = Poly([1, cb(e)])
    omx2 = Poly([1, 0, -1])
    a_ch = omx2 * g
    b_ch = Poly([-2 * s, -2]) * g + (X * u).timesI() * 2 + omx2 * gp * (s + 1)
    cpoly = ((g + (X - 1) * gp) * (s + s * s) + (u + X * up).timesI()
             + one_ex * w.timesI() * (4 * s) - one_ex * one_ex * (cb(h) * (2 * mu))
             + Poly([CB(pt(1) - al) * (2 * s)]) - Poly([lam]))
    p1 = u * u + ((X - 1) * gp * u).timesI() * s
    # deviations from the Nariai base; v cancels algebraically (no interval-correlation loss)
    gm1 = g - 1
    cdev1 = ((gm1 + (X - 1) * gp) * (s + s * s) + (ud + X * up).timesI()
             + one_ex * w.timesI() * (4 * s)
             - (one_ex * one_ex * cb(h) - F(1, 3)) * (2 * mu)
             - Poly([al * (2 * s)]) - Poly([lam - lam0]))
    n2 = ((Poly([1]) - g) * (v * v) + ud * (v * 2) + ud * ud
          + ((X - 1) * gp * (Poly([v]) + ud)).timesI() * s)
    b_dev = (X + s) * gm1 * (-2) + (X * (ud + delta)).timesI() * 2 + omx2 * gp * (s + 1)
    a_dev = omx2 * gm1
    return dict(A=a_ch, B=b_ch, Cp=cpoly, P1=p1, G=g, Gp=gp, U=u, W=w, h=h, al=al,
                cdev1=cdev1, n2=n2, b_dev=b_dev, a_dev=a_dev)


def radial_eval_C(rp, x):
    return rp["Cp"].at(x) + rp["P1"].at(x) * rp["G"].at(x).inv()


# ---------------------------------------------------------------- angular chart

def angular_polys(s, m, p, q, kap, al, xi, lam):
    cp0 = (-2*al**2*m**2 + 4*al**2*m*xi - 2*al**2*xi**2 - 4*al*m**2 + 8*al*m*xi + 2*al*s
           - 4*al*xi**2 + 2*lam - m**2 + 4*m*xi - 4*p*q - 2*p - 2*q + s**2 - 2*s - 2*xi**2)
    cp1 = 4*al**2*m*s - 4*al**2*s*xi - 4*al*p + 4*al*q - 8*al*s*xi - 4*s*xi
    cp2 = (-2*al**2*m**2 - 2*al**2*s**2 + 2*al**2*s + 2*al**2*xi**2 - 4*al*kap + 2*al*lam
           - 2*al*m**2 - 8*al*p*q - 8*al*p - 8*al*q - 2*al*s**2 - 2*al*s + 4*al*xi**2 + 2*xi**2)
    cp3 = -4*al**2*m*s - 4*al**2*p + 4*al**2*q
    cp4 = (-4*al**2*kap - al**2*m**2 - 4*al**2*p*q - 6*al**2*p - 6*al**2*q - al**2*s**2)
    cp = Poly([cb(z) * F(1, 2) for z in (cp0, cp1, cp2, cp3, cp4)])
    d = Poly([1, 0, al])
    a_ch = d * Poly([1, 0, -1])
    b_ch = Poly([-2 * (p - q), -2 * (p + q + 1) + al * 2, al * (-2 * (p - q)), al * (-2 * (p + q + 2))])
    return dict(A=a_ch, B=b_ch, Cp=cp, D=d)


# ---------------------------------------------------------------- Schur machinery

def sup_ratio(c_a, c_b, c_c, rho, k, dlow, nmax, tails):
    best = F(0)
    for n in range(nmax + 1):
        if n == k:
            continue
        val = fd(c_a * n * (n - 1), rho * rho) + fd(c_b * n, rho) + F(c_c)
        best = max(best, fd(val, dlow(n)))
    t1, t2, t3 = tails
    tail = fd(c_a * t1, rho * rho) + fd(c_b * t2, rho) + c_c * t3
    return max(best, tail)


def schur_eps(rho, k, beta, dlow, tails, d_a, d_b, d_c, pi_c, nmax=64):
    """Return (q, eps) for the pivot-k Schur scalar; see the report, Lemma 2."""
    q_b = sup_ratio(F(1), abs(beta), F(0), rho, k, dlow, nmax, tails)
    q_p = sup_ratio(d_a, d_b, d_c, rho, k, dlow, nmax, tails)
    q = q_b + q_p
    check(q < 1, "complement norm q >= 1")
    b_phi = max(fd(abs(beta) * (k + 1), rho * dlow(k + 1)),
                fd((k + 2) * (k + 1), rho * rho * dlow(k + 2)))
    b_n = fd(k * (k - 1), rho * rho) + fd(abs(beta) * k, rho)
    pi_k = fd(d_a * k * (k - 1), rho * rho) + fd(d_b * k, rho) + pi_c
    z_hi = fd(pi_k, 1 - q) + fd(q_p * b_n, (1 - q) * (1 - q_b))
    z_all = fd(b_n + pi_k, 1 - q)
    return q, b_phi * z_hi + q_p * z_all


def frac_up(x, den=1024):
    return (x * den // 1) + 1


# ---------------------------------------------------------------- certificate pieces

class Cfg:
    def __init__(self, **kw):
        self.e0, self.de = F(1, 1 << 24), F(1, 1 << 37)
        self.a0, self.da = F(1, 1 << 27), F(1, 1 << 38)
        self.H, self.L = F(1, 1 << 17), F(1, 1 << 42)
        self.rho_ang, self.rho_rad = 4, 8
        self.mut = ()
        self.__dict__.update(kw)


def modes():
    out = []
    for l in (1, 2):
        for s in range(-2, 3):
            if abs(s) <= l:
                for m in (1, -1):
                    out.append((s, l, m))
    return out


def nariai_c(s, l):
    if s == 0:
        return l * (l + 1)
    c = l * (l + 1) - F(2, 3) * (s * s - 1)
    check(c.denominator == 1, "Nariai constant must be an integer")
    return int(c)


def mu_of(s, cfg):
    if s == 0:
        return 1 if "conformal" in cfg.mut else 0
    return (s + 1) * (2 * s + 1)


def kap_of(s):
    return 0 if s == 0 else 1


def lam0_of(s, l, cfg):
    return l * (l + 1) - s * (s - 1) + (1 if "lam0" in cfg.mut else 0)


def disk_box(center_re, center_im, rad):
    g = hi_grid(rad)
    return CB(Iv(lo_grid(center_re) - g, hi_grid(center_re) + g), Iv(lo_grid(center_im) - g, hi_grid(center_im) + g))


def radial_base_check(s, l, mu, cfg):
    """Nariai limit (a=e=0): the chart must collapse to A=1-x^2, B=-2(s+x)+2ixv, C=F(v)."""
    c = nariai_c(s, l)
    v = CB(F(5, 4), F(-3, 7))
    lam = CB(lam0_of(s, l, cfg))
    rp = radial_polys(s, mu, pt(0), pt(0), 1, v, CB(0), lam, lam0_of(s, l, cfg))
    f_v = v * v + v.timesI() - c
    for xs in (F(1, 3), F(-2, 5), F(0)):
        x = CB(xs)
        check((radial_eval_C(rp, x) - f_v).absub() < TOL,
              "Nariai C != v^2 + i v - c (s=%d l=%d)" % (s, l))
        check((rp["A"].at(x) - (1 - xs * xs)).absub() < TOL, "Nariai A")
        check((rp["B"].at(x) - (-2 * (s + xs) + (v * xs).timesI() * 2)).absub() < TOL, "Nariai B")


def cert_radial(s, l, m, lim_e, lim_a, cfg, quiet=False):
    c = nariai_c(s, l)
    mu = mu_of(s, cfg)
    rho = cfg.rho_rad
    disc = 4 * c - 1 + (F(1, 1 << 16) if "disc" in cfg.mut else 0)
    disc = F(disc)
    r0 = F(isqrt(disc.numerator * GRID * GRID // disc.denominator), GRID)
    v0c = CB(fd(r0, 2), F(-1, 2))
    resid = (v0c * v0c + v0c.timesI() - c).absub()
    check(resid < TOL, "Nariai radial dispersion residual = %s" % resid)
    hg = hi_grid(cfg.H)
    delta = CB(Iv(-hg, hg), Iv(-hg, hg))
    lam0 = lam0_of(s, l, cfg)
    lam = disk_box(lam0, 0, cfg.L)
    rp = radial_polys(s, mu, lim_e, lim_a, m, v0c, delta, lam, lam0)
    g, u = rp["G"], rp["U"]
    k_g = (g - 1).norm(rho)
    check(k_g < 1, "radial denominator ||G-1|| >= 1")
    for xs in (1, -1):
        check(g.at(CB(xs)).re.lo > 0 and u.at(CB(xs)).re.lo > 0,
              "nonreal horizon index fails (Re U, G > 0 at x=%d)" % xs)
    v = v0c + delta
    f_max = (v * v + v.timesI() - c).absub()
    d_a = rp["a_dev"].norm(rho)
    d_b = rp["b_dev"].norm(rho)
    cdev1, n2 = rp["cdev1"], rp["n2"]
    n2_0 = n2.c[0].absub()
    one_m = 1 - k_g
    d_c = cdev1.norm(rho) + fd(n2.norm(rho), one_m) + f_max
    pi_c = cdev1.drop0().norm(rho) + fd(n2.drop0().norm(rho) + n2_0 * k_g, one_m)
    f0 = resid
    dlow = lambda n: F(n * n) - f0
    tails = (fd(1, 1 - f0), fd(1, 65 * (1 - f0)), fd(1, 65 * 65 * (1 - f0)))
    q, eps = schur_eps(rho, 0, -2 * s, dlow, tails, d_a, d_b, d_c, pi_c)
    c0dev = (cdev1.c[0] + n2.c[0] * g.c[0].inv()).absub()
    f_min = (cfg.H - F(1, GRID)) * (r0 - cfg.H - F(1, GRID))
    check(c0dev + eps < f_min, "radial Rouche inequality (s=%d l=%d m=%d)" % (s, l, m))
    if not quiet:
        print("PASS radial  s=%+d l=%d m=%+d: q<%d/1024, (|C(0)-F|+eps)/min|F| < %d/1024"
              % (s, l, m, frac_up(q), frac_up(fd(c0dev + eps, f_min))))
    return v0c


def angular_cert(s, l, m, lim_e, lim_a, v0c, cfg, quiet=False):
    rho = cfg.rho_ang
    m0 = max(abs(m), abs(s))
    k = l - m0 + (1 if "pivot" in cfg.mut else 0)
    p, q_ = F(abs(m + s), 2), F(abs(m - s), 2)
    kap = kap_of(s)
    lam0 = lam0_of(s, l, cfg)
    c0 = k * (k + 2 * m0 + 1)
    base = angular_polys(s, m, p, q_, kap, CB(0), CB(0), CB(lam0))
    check((base["Cp"].c[0] - c0).absub() < TOL,
          "angular base dispersion: C(0) != k(k+2M+1)=%d (s=%d l=%d m=%d)" % (c0, s, l, m))
    for i in (1, 2, 3, 4):
        check(base["Cp"].c[i].absub() < TOL, "angular base C not constant")
    _, _, al, xi_c = geometry(lim_e, lim_a)
    one_a2 = pt(1) + lim_a * lim_a
    g = hi_grid(cfg.H)
    v = v0c + CB(Iv(-g, g), Iv(-g, g))
    om = (cb(lim_e) * v * CB(xi_c.inv()) + CB(lim_a * m)) * CB(one_a2.inv())
    xi = CB(lim_a) * om
    lam = disk_box(lam0, 0, cfg.L)
    ap = angular_polys(s, m, p, q_, kap, CB(al), xi, lam)
    ap0 = angular_polys(s, m, p, q_, kap, CB(al), xi, CB(lam0))
    d = ap["D"]
    k_d = (d - 1).norm(rho)
    check(k_d < 1, "angular denominator ||D-1|| >= 1")
    d_a = (ap["A"] - Poly([1, 0, -1])).norm(rho)
    beta = -2 * (p - q_)
    b0 = Poly([beta, -2 * (p + q_ + 1)])
    d_b = (ap["B"] - b0).norm(rho)
    nn = ap["Cp"] - d * c0
    one_m = 1 - k_d
    d_c = fd(nn.norm(rho), one_m)
    n0 = nn.c[0].absub()
    pi_c = fd(nn.drop0().norm(rho) + n0 * k_d, one_m)
    dlow = lambda n: F(abs(n - k) * (n + k + 2 * m0 + 1))
    tails = (fd(65, 65 - k), fd(1, 65 - k), fd(1, (65 - k) * 65))
    q, eps = schur_eps(rho, k, beta, dlow, tails, d_a, d_b, d_c, pi_c)
    rest = (ap0["A"].c[2] * (k * (k - 1)) + ap0["B"].c[1] * k + ap0["Cp"].c[0]).absub()
    check(rest + eps < cfg.L, "angular Rouche inequality (s=%d l=%d m=%d)" % (s, l, m))
    if not quiet:
        print("PASS angular s=%+d l=%d m=%+d k=%d: q<%d/1024, (|rest|+eps)/L < %d/1024"
              % (s, l, m, k, frac_up(q), frac_up(fd(rest + eps, cfg.L))))


# ---------------------------------------------------------------- matching-point identities

class Q:
    """Exact complex rational (Gaussian rational) for first-principles reference values."""

    def __init__(self, re, im=0):
        self.re, self.im = F(re), F(im)

    def __add__(self, o):
        o = qq(o)
        return Q(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-qq(o))

    def __rsub__(self, o):
        return qq(o) + (-self)

    def __mul__(self, o):
        o = qq(o)
        return Q(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def inv(self):
        n = self.re * self.re + self.im * self.im
        return Q(fd(self.re, n), fd(-self.im, n))

    def div(self, o):
        return self * qq(o).inv()


def qq(x):
    return x if isinstance(x, Q) else Q(x)


I_ = Q(0, 1)


def boxdiff(chart_val, ref):
    return (chart_val - CB(ref.re, ref.im)).absub()


def matching_radial(s, mu, e, a, m, v, lam, xs):
    """Chart coefficients vs. first-principles Teukolsky radial equation (exact reference)."""
    p = 1 - e * e
    h = fd(1 - fd(a * a, p), 4 - p + a * a)
    al = h * a * a
    xi = 1 + al
    om = (Q(e) * v).div(xi) + a * m
    om = om * fd(1, 1 + a * a)
    w = om * xi
    x = F(xs)
    g_ = h * (3 + 4 * e * x + e * e * x * x) - fd(a * a, p)
    gp_ = h * (4 * e + 2 * e * e * x)
    u = v + w * (2 * x + e * x * x)
    up = w * (2 + 2 * e * x)
    g = (1 - x * x) * g_
    gpr = -2 * x * g_ + (1 - x * x) * gp_
    n = -s * (1 - x) * g_ + I_ * u * x
    npr = s * g_ - s * (1 - x) * gp_ + I_ * (u + up * x)
    ell = n.div(g)
    ellp = npr.div(g) - (n * gpr).div(g * g)
    qv = ((u * u - I_ * s * u * gpr).div(g) + I_ * 4 * s * w * (1 + e * x)
          - 2 * h * mu * (1 + e * x) ** 2 + 2 * s * (1 - al) - lam)
    a_ref = Q(g)
    b_ref = 2 * g * ell + (s + 1) * gpr
    c_ref = g * (ellp + ell * ell) + (s + 1) * gpr * ell + qv
    return a_ref, b_ref, c_ref


def matching_angular(s, m, kap, e, a, v, lam, xs):
    p = 1 - e * e
    h = fd(1 - fd(a * a, p), 4 - p + a * a)
    al = h * a * a
    xi_big = 1 + al
    om = ((Q(e) * v).div(xi_big) + a * m) * fd(1, 1 + a * a)
    xi = om * a
    x = F(xs)
    d = 1 + al * x * x
    pp, qh = F(abs(m + s), 2), F(abs(m - s), 2)
    big = (xi * xi) * fd(xi_big * xi_big, al)
    pot = (lam - s * (1 - al) + big - 2 * al * kap * x * x
           + (2 * s * (al * m - xi * xi_big) * x - big + 2 * m * xi_big * xi + s * s) * fd(xi_big, d)
           - Q(fd(xi_big * xi_big * m * m, d * (1 - x * x))) - Q(fd(xi_big * (s * s + 2 * s * m * x), 1 - x * x)))
    aa = d * (1 - x * x)
    ap = 2 * al * x * (1 - x * x) - 2 * x * d
    ell = fd(-pp, 1 - x) + fd(qh, 1 + x)
    ellp = fd(-pp, (1 - x) ** 2) + fd(-qh, (1 + x) ** 2)
    b_ref = Q(ap + 2 * aa * ell)
    c_ref = pot + aa * (ellp + ell * ell) + ap * ell
    return Q(aa), b_ref, c_ref


def check_matching(cfg):
    pts = (F(1, 3), F(-2, 7), F(5, 4))
    e, a = F(1, 37), F(1, 101)
    v = Q(F(5, 4), F(-3, 7))
    lam = Q(F(17, 5), F(1, 9))
    for s in range(-2, 3):
        mu = mu_of(s, cfg)
        kap = kap_of(s)
        for m in (1, -1):
            rp = radial_polys(s, mu, pt(e), pt(a), m, CB(v.re, v.im), CB(0), CB(lam.re, lam.im), 0)
            p, h, al, xi_c = geometry(pt(e), pt(a))
            one_a2 = pt(1) + pt(a) * pt(a)
            om = (CB(e) * CB(v.re, v.im) * CB(xi_c.inv()) + CB(a * m)) * CB(one_a2.inv())
            ang = angular_polys(s, m, F(abs(m + s), 2), F(abs(m - s), 2), kap, CB(al),
                                CB(a) * om, CB(lam.re, lam.im))
            for xs in pts:
                x = CB(xs)
                ra, rb, rc = matching_radial(s, mu, e, a, m, v, lam, xs)
                check(boxdiff(rp["A"].at(x), ra) < TOL, "radial A matching point")
                check(boxdiff(rp["B"].at(x), rb) < TOL, "radial B matching point (s=%d)" % s)
                check(boxdiff(radial_eval_C(rp, x), rc) < TOL, "radial C matching point (s=%d)" % s)
                aa, ab, ac = matching_angular(s, m, kap, e, a, v, lam, xs)
                check(boxdiff(ang["A"].at(x), aa) < TOL, "angular A matching point")
                check(boxdiff(ang["B"].at(x), ab) < TOL, "angular B matching point (s=%d m=%d)" % (s, m))
                check(boxdiff(ang["Cp"].at(x) * ang["D"].at(x).inv(), ac) < TOL,
                      "angular C matching point (s=%d m=%d)" % (s, m))
    print("PASS matching points: radial and angular charts equal the first-principles "
          "Teukolsky forms (s=-2..2, m=+-1, 3 points each, exact rational reference)")


# ---------------------------------------------------------------- observables and hierarchy

def scaled48(iv):
    return iv.lo // (1 << 72), -((-iv.hi) // (1 << 72))


def observables(s, l, m, v0c, cfg, e, a):
    p, h, al, xi = check_horizons(e, a)
    one_a2 = pt(1) + a * a
    spin_shift = a.div(one_a2)
    t = e.div(xi * one_a2)
    g = hi_grid(cfg.H)
    unc = Iv(-g, g)
    re_w = t * (v0c.re + unc) + spin_shift * m
    im_w = t * (v0c.im + unc)
    return re_w, -im_w, spin_shift, t, unc


def verify(cfg, alt=False):
    check_matching(cfg)
    for s in range(-2, 3):
        for l in (1, 2):
            if abs(s) <= l:
                radial_base_check(s, l, mu_of(s, cfg), cfg)
    print("PASS Nariai base: radial chart collapses to v^2+iv-c with c(s,l); +-s isospectral")
    e1 = Iv(0, hi_grid(cfg.e0 + cfg.de))
    a1 = Iv(0, hi_grid(cfg.a0 + cfg.da))
    e_t = Iv(lo_grid(cfg.e0), hi_grid(cfg.e0 + cfg.de))
    a_t = Iv(lo_grid(cfg.a0), hi_grid(cfg.a0 + cfg.da))
    check_horizons(e_t, a_t)
    print("PASS geometry: distinct simple exterior horizons on the target box")
    table = {}
    for (s, l, m) in modes():
        v0c = cert_radial(s, l, m, e1, a1, cfg)
        angular_cert(s, l, m, e1, a1, v0c, cfg)
        table[(s, l, m)] = observables(s, l, m, v0c, cfg, e_t, a_t)
    print("PASS one simple coupled (lambda, omega) root per mode on the entire limit rectangle")
    rows = {}
    for (s, l, m), (re_w, damp, shift, t, unc) in sorted(table.items()):
        lo, hi = scaled48(re_w)
        dlo, dhi = scaled48(damp)
        rows[(s, l, m)] = (lo, hi, dlo, dhi)
        print("s=%+d l=%d m=%+d: Re w in [%d, %d]/2^48   -Im w in [%d, %d]/2^48"
              % (s, l, m, lo, hi, dlo, dhi))
        check(dlo > 0, "damping must be positive")
        check(hi - lo < (1 << 24), "reported width")
    # Zeeman splitting (same metric: cancel the shared centre before rounding)
    split = None
    for l in (1, 2):
        for s in range(-2, 3):
            if abs(s) > l:
                continue
            _, _, shift, t, unc = table[(s, l, 1)]
            diff = shift * 2 + t * unc * 2
            lo, hi = scaled48(diff)
            check(lo > 0, "split must be positive")
            if split is None:
                split = (lo, hi)
            check((lo, hi) == split, "split enclosure must be spin- and l-independent here")
    print("Re(w(+1)-w(-1)) in [%d, %d]/2^48 for every certified (s,l)" % split)
    # hierarchy
    def below(k1, k2):
        return rows[k1][1] < rows[k2][0]

    hier_ok = True
    for m in (1, -1):
        for lo_key, hi_key in (((0, 1, m), (2, 2, m)), ((1, 1, m), (-2, 2, m))):
            hier_ok = hier_ok and below(lo_key, hi_key)
        for s_a in (0, 1, -1):
            for s_b in (2, -2):
                if "order" in cfg.mut:
                    hier_ok = hier_ok and below((s_a, 2, m), (s_b, 2, m))
                else:
                    hier_ok = hier_ok and below((s_b, 2, m), (s_a, 2, m))
    check(hier_ok, "spin-weight ordering claim")
    print("PASS Re w ordering (each m): l=1 {s=0,+-1} < l=2 s=+-2 < l=2 {s=0,+-1}")
    for l in (1, 2):
        for m in (1, -1):
            keys = [(s, l, m) for s in (-1, 0, 1) if abs(s) <= l]
            ov = all(not (below(a_, b_) or below(b_, a_)) for a_ in keys for b_ in keys)
            check(ov, "equal-ell spin-0/+-1 enclosures must overlap (unresolved)")
    print("NOTE unresolved: s=0,+1,-1 at equal l share one disk centre; s and -s likewise")
    print("NOTE unresolved: m=+1 vs m=-1 damping order (enclosures overlap)")
    print("PASS rotating KdS spin-weight QNM theorem on the stated box")


def alt_cfg():
    return Cfg(e0=F(3, 1 << 26), de=F(1, 1 << 38), a0=F(5, 1 << 29), da=F(1, 1 << 39),
               H=F(1, 1 << 16), L=F(1, 1 << 40), rho_ang=3, rho_rad=9)


# ---------------------------------------------------------------- negative controls

def mutate():
    base = Cfg()
    probes = [
        ("float literal", "x = 1.5"),
        ("complex literal", "z = 2j"),
        ("true division", "y = a / b"),
        ("augmented division", "y /= 2"),
        ("float call", "y = float(3)"),
        ("sqrt import", "from math import sqrt"),
        ("numeric import", "import numpy as np"),
        ("negative exponent", "y = 2 ** -3"),
    ]
    rejected = 0
    for label, src in probes:
        if not zero_float_gate(src, label):
            print("ACCEPTED (BAD) AST probe:", label, file=sys.stderr)
            return 2
        print("REJECT AST probe:", label, file=sys.stderr)
        rejected += 1
    mutants = [
        ("disc", "radial discriminant 4c-1 -> +2^-16"),
        ("lam0", "angular separation constant lambda_0 shifted by 1"),
        ("conformal", "s=0 treated as the conformally coupled Teukolsky scalar"),
        ("pivot", "Jacobi pivot degree k shifted by 1"),
        ("order", "claimed spin ordering reversed (s=+-2 above s=0,+-1 at l=2)"),
        ("rho", "radial weight rho=1 (contraction must fail for s=+-2)"),
        ("tinyH", "frequency disk H = 2^-30 (Rouche margin must fail)"),
    ]
    for key, label in mutants:
        cfg = Cfg(mut=(key,))
        if key == "rho":
            cfg.rho_rad = 1
        if key == "tinyH":
            cfg.H = F(1, 1 << 30)
        try:
            verify_quiet(cfg)
        except ArithmeticError as exc:
            print("REJECT mutant %-9s %s -> %s" % (key, label, exc), file=sys.stderr)
            rejected += 1
            continue
        print("ACCEPTED (BAD) mutant:", key, label, file=sys.stderr)
        return 2
    # corrupt a chart coefficient: flip the sign of the 4*m*xi term in cp0 via a bad reference
    global angular_polys
    good = angular_polys

    def bad(s, m, p, q, kap, al, xi, lam):
        out = good(s, m, p, q, kap, al, xi, lam)
        out["Cp"] = Poly([out["Cp"].c[0] + xi * (m * 4), out["Cp"].c[1], out["Cp"].c[2],
                          out["Cp"].c[3], out["Cp"].c[4]])
        return out

    angular_polys = bad
    try:
        check_matching(base)
        print("ACCEPTED (BAD) corrupted angular chart", file=sys.stderr)
        return 2
    except ArithmeticError as exc:
        print("REJECT mutant chart-sign (printed-eq. typo class) -> %s" % exc, file=sys.stderr)
        rejected += 1
    finally:
        angular_polys = good
    print("negative controls rejected: %d" % rejected, file=sys.stderr)
    return 1


def verify_quiet(cfg):
    import io
    old = sys.stdout
    sys.stdout = io.StringIO()
    try:
        verify(cfg)
    finally:
        sys.stdout = old


if __name__ == "__main__":
    argv = sys.argv[1:]
    try:
        if "--mutate" in argv:
            sys.exit(mutate())
        verify(alt_cfg() if "--alt" in argv else Cfg(), alt="--alt" in argv)
    except ArithmeticError as exc:
        print("FAIL", exc, file=sys.stderr)
        sys.exit(1)
