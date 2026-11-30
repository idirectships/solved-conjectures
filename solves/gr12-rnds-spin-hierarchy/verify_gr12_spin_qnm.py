"""Exact zero-float certificate core for RNdS spin-hierarchy purely damped modes.

Standard library only. No float or complex literals, no true division, no sqrt.
All arithmetic: Python ints / Fractions / outward-rounded intervals on a 2^-120 grid.
See BLACKBOARD.md and GR12_SPIN_QNM_REPORT.md.
"""
import ast
import sys


def zero_float_gate(source, label):
    """Return a list of violations of the zero-float policy found in `source`."""
    tree = ast.parse(source)
    banned_names = ("float", "complex", "sqrt")
    bad = []
    for node in ast.walk(tree):
        where = getattr(node, "lineno", 0)
        if isinstance(node, ast.Constant) and type(node.value).__name__ in banned_names:
            bad.append((label, where, "float/complex literal"))
        elif isinstance(node, ast.Div):
            bad.append((label, where, "true division"))
        elif isinstance(node, ast.Name) and node.id in banned_names:
            bad.append((label, where, "banned name " + node.id))
        elif isinstance(node, ast.Attribute) and node.attr in banned_names:
            bad.append((label, where, "banned attribute " + node.attr))
    return bad


if __name__ == "__main__":
    with open(__file__, encoding="utf-8") as handle:
        _violations = zero_float_gate(handle.read(), "self")
    if _violations:
        for _v in _violations:
            print("GATE-REJECT", *_v, file=sys.stderr)
        sys.exit(3)

from fractions import Fraction as F

UNIT = 1 << 120


class TailError(ArithmeticError):
    """A chart failed the infinite-tail induction hypotheses (step too coarse)."""


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


class I:
    """Closed interval [lo, hi]/UNIT with integer numerators."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        check(lo <= hi, "reversed grid interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        products = (self.lo * other.lo, self.lo * other.hi,
                    self.hi * other.lo, self.hi * other.hi)
        return I(min(products) // UNIT, -((-max(products)) // UNIT))

    __rmul__ = __mul__

    def inv(self):
        check(self.lo * self.hi > 0, "interval denominator contains zero")
        return I(UNIT * UNIT // self.hi, -((-UNIT * UNIT) // self.lo))

    def div(self, other):
        return self * interval(other).inv()

    def norm(self):
        return max(-self.lo, self.hi)

    def within(self, lo, hi):
        return lo * UNIT < self.lo <= self.hi < hi * UNIT

    def display(self, scale):
        return "[%d, %d]/%d" % (self.lo * scale // UNIT, -((-self.hi * scale) // UNIT), scale)


class Jet:
    """First-order dual interval. tangent encloses 2^-16 times d/ds."""
    __slots__ = ("value", "tangent")

    def __init__(self, value, tangent):
        self.value, self.tangent = interval(value), interval(tangent)

    @property
    def lo(self):
        return self.value.lo

    @property
    def hi(self):
        return self.value.hi

    def __neg__(self):
        return Jet(-self.value, -self.tangent)

    def __add__(self, other):
        if isinstance(other, Jet):
            return Jet(self.value + other.value, self.tangent + other.tangent)
        return Jet(self.value + other, self.tangent)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return Jet(self.value * other.value,
                       self.tangent * other.value + self.value * other.tangent)
        return Jet(self.value * other, self.tangent * other)

    __rmul__ = __mul__

    def inv(self):
        reciprocal = self.value.inv()
        return Jet(reciprocal, -(reciprocal * reciprocal) * self.tangent)

    def div(self, other):
        if isinstance(other, Jet):
            return self * other.inv()
        return self * interval(other).inv()

    def norm(self):
        return self.value.norm() + self.tangent.norm()


SCALE = F(1, 1 << 16)
ZERO_FRAC = F(0)


def value(number):
    return number.value if isinstance(number, Jet) else number


def tangent(number):
    return number.tangent if isinstance(number, Jet) else ZERO


def box(lo, hi):
    lo, hi = F(lo), F(hi)
    check(lo <= hi, "reversed interval")
    return I((lo.numerator * UNIT) // lo.denominator,
             -((-hi.numerator * UNIT) // hi.denominator))


def interval(x):
    if isinstance(x, (I, Jet)):
        return x
    return box(x, x)


ZERO, ONE = interval(0), interval(1)


def absval(x):
    v = value(x)
    check(v.lo * v.hi > 0, "sign undetermined")
    return x if v.lo > 0 else -x


def ipow(x, n):
    result = ONE
    for _ in range(n):
        result = result * x
    return result


# ---------------------------------------------------------------- polynomials
def padd(a, b):
    n = max(len(a), len(b))
    return [(a[i] if i < len(a) else ZERO) + (b[i] if i < len(b) else ZERO) for i in range(n)]


def pmul(a, b):
    out = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] = out[i + j] + x * y
    return out


def pscale(a, c):
    return [c * x for x in a]


def pscale_steps(a, rho):
    out, power = [], ONE
    for coefficient in a:
        out.append(coefficient * power)
        power = power * rho
    return out


# ------------------------------------------------------------------ the models
class Model:
    """Static RNdS background (a = 0) and one radial master equation.

    kind 'Z': Kodama-Ishibashi axial gravito-electromagnetic master field, equation
              (f d/dr)^2 Phi = (s^2 + V) Phi,  V = f/r^2 [L + 4Q^2/r^2 - q/r],
              solved in the variable u = 1/r; q is a root of q^2 - 6Mq - 4 mu2 Q^2.
    kind 'S': neutral massless scalar, (Delta phi')' = (r^4 s^2/Delta + L) phi, variable r.
    Parameters: x = r_-, y = r_+, z = r_c as intervals.
    """

    def __init__(self, kind, x, y, z, ell, qrange=None):
        self.kind, self.ell = kind, ell
        self.L = ell * (ell + 1)
        self.mu2 = (ell - 1) * (ell + 2)
        total = x + y + z
        pairs = x * y + y * z + x * z
        triple = x * y * z
        self.h = (total * total - pairs).inv()
        self.mass = self.h * (total * pairs - triple) * F(1, 2)
        self.charge2 = self.h * triple * total
        check(self.h.lo > 0 and self.mass.lo > 0 and self.charge2.lo > 0 and x.lo > 0
              and x.hi < y.lo and y.hi < z.lo, "physical subextremal parameters")
        h = self.h
        self.kappa = [h * (z - x) * (z - y) * (z + total) * F(1, 2) * (z * z).inv(),
                      h * (y - x) * (z - y) * (y + total) * F(1, 2) * (y * y).inv(),
                      h * (y - x) * (z - x) * (x + total) * F(1, 2) * (x * x).inv()]
        for kap in self.kappa:
            check(kap.lo > 0, "positive surface gravities")
        if kind == "Z":
            self.roots = [z.inv(), y.inv(), x.inv(), -(total.inv())]
            self.lead = -self.charge2
            qlo, qhi = qrange
            m, c2 = self.mass, self.charge2
            plo = box(qlo, qlo) * box(qlo, qlo) - 6 * m * box(qlo, qlo) - 4 * self.mu2 * c2
            phi_ = box(qhi, qhi) * box(qhi, qhi) - 6 * m * box(qhi, qhi) - 4 * self.mu2 * c2
            check((plo.hi < 0 < phi_.lo) or (plo.lo > 0 > phi_.hi), "q bracket sign change")
            check(box(qlo, qhi).lo > (3 * m).hi or box(qlo, qhi).hi < (3 * m).lo,
                  "q bracket on one side of 3M")
            self.q = box(qlo, qhi)
        else:
            self.roots = [z, y, x, -total]
            self.lead = -h

    def region(self, first, second):
        a, b = self.roots[first], self.roots[second]
        width = b - a
        others = [i for i in range(4) if i not in (first, second)]
        return Region(self, a, b, width, [(self.roots[i] - a).div(width) for i in others],
                      first, second)


class Region:
    def __init__(self, model, a, b, width, rho, first, second):
        self.model, self.a, self.b, self.width = model, a, b, width
        self.rho = rho                     # the two other roots in xi coordinates
        self.first, self.second = first, second
        self.xi_roots = [ZERO, ONE] + rho

    def kfac(self, xi_end):
        if self.model.kind == "Z":
            return ONE
        v = self.a if xi_end == 0 else self.b
        return v * v

    def chart_polys(self, center, s, lam=F(1)):
        """(D, E12, E21) as polynomials in the local variable w = xi - center."""
        m, W = self.model, self.width
        c = interval(center)
        d = [m.lead * ipow(W, 4)]
        for root in self.xi_roots:
            delta = c - root
            d = padd([delta * x for x in d + [ZERO]], [ZERO] + d)
        v = [self.a + W * c, W]
        if m.kind == "Z":
            v2 = pmul(v, v)
            g = padd(padd([interval(m.mu2 + 2)], pscale(v, -m.q)), pscale(v2, 4 * m.charge2))
            e21 = pscale(padd([s * s], pscale(pmul(d, g), -ONE)), W * interval(lam).inv())
        else:
            v4 = pmul(pmul(v, v), pmul(v, v))
            e21 = pscale(padd(pscale(v4, s * s), pscale(d, interval(m.L))), W * interval(lam).inv())
        return d, [W * interval(lam)], e21


def scaled(poly, rho):
    return pscale_steps(poly, rho)


def tail_bound(streams, window, order):
    err = 0
    for i in window:
        norm = max(v.norm() for v in streams[i])
        err = max(err, -((-norm) // (1 << (order - i))))
    return err


def chart_columns(region, center, step, s, order, horizon_end, lam=F(1)):
    """Transfer data of one chart at t = 1.

    horizon_end None: ordinary chart, returns the two images of (1,0), (0,1).
    horizon_end 0 or 1: Frobenius solution selected by e = -s k |W| / |D'|, returns [vector].
    """
    d, e12, e21 = region.chart_polys(center, s, lam)
    rho = interval(step)
    W = region.width
    u_stream, l_stream = [], []
    if horizon_end is None:
        d0 = d[0]
        dt = [ZERO] + [(d[j] * ipow(rho, j)).div(d0) for j in range(1, len(d))]
        bu = [(e12[0] * rho).div(d0)]
        bl = [(e21[j] * ipow(rho, j + 1)).div(d0) for j in range(len(e21))]
        du = sum((dt[j].norm() << j for j in range(1, len(dt))), 0)
        wp = sum((max(bu[j].norm() if j < len(bu) else 0, bl[j].norm()) << j
                  for j in range(len(bl))), 0)
        if not (du < UNIT and (order + 1) * (UNIT - du) >= 2 * wp):
            raise TailError("ordinary tail induction")
        ku = max(len(bl), len(dt))
        streams = []
        for init in ((ONE, ZERO), (ZERO, ONE)):
            vs = [init]
            for m in range(1, order + 1):
                a = b = ZERO
                for j in range(len(bl)):
                    if m - 1 - j >= 0:
                        left, right = vs[m - 1 - j]
                        if j < len(bu):
                            a = a + bu[j] * right
                        b = b + bl[j] * left
                for j in range(1, len(dt)):
                    if m - j >= 0:
                        left, right = vs[m - j]
                        a = a - dt[j] * (m - j) * left
                        b = b - dt[j] * (m - j) * right
                inv_m = F(1, m)
                vs.append((a * inv_m, b * inv_m))
            streams.append(vs)
        window = range(order - ku + 1, order + 1)
        out = []
        for vs in streams:
            err = tail_bound(vs, window, order)
            tail = I(-err, err)
            if isinstance(s, Jet):
                tail = Jet(tail, tail)
            out.append(tuple(sum((v[k] for v in vs), tail) for k in (0, 1)))
        return out
    # horizon chart
    d1 = d[1]
    check(d[0].lo == d[0].hi == 0, "exact horizon zero")
    h_ = [ONE] + [(d[j + 1] * ipow(rho, j)).div(d1) for j in range(1, 4)]
    bu0 = e12[0].div(d1)
    bl = [(e21[j] * ipow(rho, j)).div(d1) for j in range(len(e21))]
    e = -(s * region.kfac(horizon_end) * absval(W)).div(absval(d1))
    kdeg = max(len(bl) - 1, 3)
    du = sum((h_[j].norm() << j for j in range(1, 4)), 0)
    bs = sum((bl[j].norm() << j for j in range(1, len(bl))), 0)
    b0 = max(bu0.norm(), bl[0].norm())
    en = e.norm()
    if not (du < UNIT and (order + 1) * UNIT > en + b0 and
            (order + 1) * (UNIT - du) * UNIT >= en * (UNIT + du) + (b0 + bs) * UNIT):
        raise TailError("horizon tail induction")
    vs = [(ONE, (e * d1).div(e12[0]))]
    for n in range(1, order + 1):
        k = e + n
        det = k * k - bu0 * bl[0]
        a = b = ZERO
        for j in range(1, min(kdeg, n) + 1):
            left, right = vs[n - j]
            coeff = (e + (n - j)) * h_[j] if j < 4 else ZERO
            if j < len(bl):
                a_part_l = bl[j]
            else:
                a_part_l = ZERO
            # B_j has only the lower-left entry for j >= 1
            a = a - coeff * left
            b = b + a_part_l * left - coeff * right
        # a collects the first row rhs, b the second row rhs
        vs.append(((k * a + bu0 * b).div(det), (bl[0] * a + k * b).div(det)))
    err = tail_bound(vs, range(order - kdeg + 1, order + 1), order)
    tail = I(-err, err)
    if isinstance(s, Jet) or isinstance(e, Jet):
        tail = Jet(tail, tail)
    return [tuple(sum((v[k] for v in vs), tail) for k in (0, 1))]


# ------------------------------------------------------------------- shooting
def nominal_xi(nominal_roots, pair):
    """Nominal xi positions of the four roots (Fractions) for chart planning."""
    first, second = pair
    a, b = nominal_roots[first], nominal_roots[second]
    others = [i for i in range(4) if i not in pair]
    return [F(0), F(1)] + [(nominal_roots[i] - a) * (b - a) ** -1 for i in others]


def chart_plan(xi_roots, start, match, divisor):
    center = F(start)
    direction = 1 if start < match else -1
    plan = []
    while center != match:
        distance = min(abs(center - z) for z in xi_roots if center != z)
        limit = min(distance * F(1, divisor), abs(match - center))
        step = F(1)
        while step > limit:
            step = step * F(1, 2)
        plan.append((center, direction * step))
        center = center + direction * step
    return plan


def shoot(region, nominal_xi_roots, start, s, order, divisor, match=F(1, 2)):
    """Selected horizon solution at xi = start continued to xi = match.

    The step is the planned dyadic step, halved until the tail hypotheses hold."""
    state = None
    mid = value(s)
    kf = region.kfac(int(start))
    lam_num = ((mid.lo + mid.hi) // 2) * ((kf.lo + kf.hi) // 2) // UNIT
    lam = F(max(lam_num >> 90, 1), 1 << 30)
    center = F(start)
    direction = 1 if start < match else -1
    while center != match:
        distance = min(abs(center - z) for z in nominal_xi_roots if center != z)
        step = F(1)
        limit = min(distance * F(1, divisor), abs(match - center))
        while step > limit:
            step = step * F(1, 2)
        while True:
            try:
                if state is None:
                    new = chart_columns(region, center, direction * step, s, order, int(start), lam)[0]
                else:
                    c0, c1 = chart_columns(region, center, direction * step, s, order, None, lam)
                    new = tuple(c0[k] * state[0] + c1[k] * state[1] for k in (0, 1))
                break
            except TailError:
                step = step * F(1, 2)
                check(step > F(1, 1 << 30), "step underflow")
        state = new
        center = center + direction * step
    return (state[0], state[1] * interval(lam))


def wronskian(left, right):
    return left[0] * right[1] - left[1] * right[0]


def exterior_det(model, nominal_roots, s, order, divisor):
    reg = model.region(0, 1)                      # xi = 0 cosmological, xi = 1 event
    nom = nominal_xi(nominal_roots, (0, 1))
    event = shoot(reg, nom, 1, s, order, divisor)
    cosmo = shoot(reg, nom, 0, s, order, divisor)
    return wronskian(event, cosmo)


def interior_det(model, nominal_roots, s, order, divisor):
    reg = model.region(1, 2)                      # xi = 0 event, xi = 1 inner
    nom = nominal_xi(nominal_roots, (1, 2))
    event = shoot(reg, nom, 0, s, order, divisor)
    inner = shoot(reg, nom, 1, s, order, divisor)
    return wronskian(event, inner)


# --------------------------------------------------------------------- claims
RAD = F(1, 1 << 24)                   # parameter box radius for r_- and r_c
X0, Y0, Z0 = F(57, 64), F(1), F(30)   # nominal r_-, r_+, r_c (units: r_+ = 1)
GRID = 1 << 20                        # frequency bracket grid: s = n / 2^20
HALF = 12                             # bracket half-width in grid cells
QEPS = F(1, 1 << 20)
# (label, kind, ell, bracket centre numerator, q enclosure centre)
MODES = [
    ("scalar s=0, l=2", "S", 2, 67706, None),
    ("Phi+ gravito-EM, l=2", "Z", 2, 101560, F(-2022342119, 1 << 30)),
    ("Phi- gravito-EM, l=2", "Z", 2, 101653, F(8101088508, 1 << 30)),
]


def build(kind, ell, qcentre):
    x, y, z = box(X0 - RAD, X0 + RAD), ONE, box(Z0 - RAD, Z0 + RAD)
    s0 = X0 + Y0 + Z0
    if kind == "Z":
        model = Model("Z", x, y, z, ell, (qcentre - QEPS, qcentre + QEPS))
        nominal = [Z0 ** -1, Y0 ** -1, X0 ** -1, -(s0 ** -1)]
    else:
        model = Model("S", x, y, z, ell)
        nominal = [Z0, Y0, X0, -s0]
    return model, nominal


def evidence_for_mode(mode, order, divisor):
    label, kind, ell, centre, qcentre = mode
    model, nominal = build(kind, ell, qcentre)
    lo, hi = F(centre - HALF, GRID), F(centre + HALF, GRID)
    d_lo = exterior_det(model, nominal, box(lo, lo), order, divisor)
    d_hi = exterior_det(model, nominal, box(hi, hi), order, divisor)
    jet = exterior_det(model, nominal, Jet(box(lo, hi), SCALE), order, divisor)
    slope = jet.tangent * interval(F(1 << 16))
    inner = interior_det(model, nominal, box(lo, hi), order, divisor)
    beta = box(lo, hi) * model.kappa[2].inv()
    return {"label": label, "lo": d_lo, "hi": d_hi, "slope": slope, "inner": inner,
            "beta": beta, "model": model, "nominal": nominal, "brk": (lo, hi)}


def match_consistency(ev, order, divisor):
    """Same determinant at two different matching points: enclosures must overlap."""
    model, nominal = ev["model"], ev["nominal"]
    lo = ev["brk"][0]
    s = box(lo, lo)
    region = model.region(0, 1)
    xi = nominal_xi(nominal, (0, 1))
    values = []
    for point in (F(1, 2), F(3, 4)):
        event = shoot(region, xi, 1, s, order, divisor, point)
        cosmo = shoot(region, xi, 0, s, order, divisor, point)
        values.append(wronskian(event, cosmo))
    a, b = values
    return a, b


def overlaps(a, b):
    return a.lo <= b.hi and b.lo <= a.hi


def sign_change(d_lo, d_hi, direction):
    """direction +1: increasing through zero, -1: decreasing."""
    if direction > 0:
        return d_lo.hi < 0 < d_hi.lo
    return d_lo.lo > 0 > d_hi.hi


def verify(order, divisor, mutate):
    rejected = 0
    evs = []
    for mode in MODES:
        ev = evidence_for_mode(mode, order, divisor)
        evs.append(ev)
        print("mode", ev["label"])
        print("  D(s_lo), D(s_hi) =", ev["lo"].display(10 ** 9), ev["hi"].display(10 ** 9))
        print("  dD/ds           =", ev["slope"].display(1))
        print("  interior J      =", ev["inner"].display(10 ** 15))
        print("  beta = s/kappa- in", ev["beta"].display(10 ** 6))
        slope_sign = 1 if ev["slope"].lo > 0 else -1
        check(ev["slope"].lo * ev["slope"].hi > 0, ev["label"] + ": derivative sign")
        check(sign_change(ev["lo"], ev["hi"], slope_sign), ev["label"] + ": frequency bracket signs")
        check(ev["inner"].lo * ev["inner"].hi > 0, ev["label"] + ": interior Wronskian nonzero")
        check(ev["beta"].lo > UNIT // 2, ev["label"] + ": beta above 1/2")
        a, b = match_consistency(ev, order, divisor)
        check(overlaps(a, b), ev["label"] + ": matching-point consistency")
        print("  matching point 1/2 vs 3/4 consistent:", a.display(10 ** 9), b.display(10 ** 9))
    s_ev, p_ev, m_ev = evs
    gap_sp = p_ev["beta"].lo - s_ev["beta"].hi
    gap_pm = m_ev["beta"].lo - p_ev["beta"].hi
    print("gap beta(Phi+) - beta(scalar) >=", "%d/1000000" % (gap_sp * 10 ** 6 // UNIT), "(lower bound)")
    check(s_ev["beta"].hi < p_ev["beta"].lo, "scalar below Phi+")
    check(p_ev["beta"].hi < m_ev["beta"].lo, "Phi+ below Phi-")
    check(5 * gap_sp > 2 * UNIT, "spin gap above 2/5")
    if not mutate:
        print("PASS RNdS l=2: unique purely damped modes, beta_scalar < beta_Phi+ < beta_Phi-, all > 1/2")
        return 0
    # ---------------------------------------------------------------- negative controls
    controls = []
    controls.append(("scalar bracket signs swapped",
                     lambda: sign_change(s_ev["hi"], s_ev["lo"], 1 if s_ev["slope"].lo > 0 else -1)))
    controls.append(("scalar beta claimed below 1/2", lambda: s_ev["beta"].hi < UNIT // 2))
    controls.append(("order reversed: Phi+ below scalar", lambda: p_ev["beta"].hi < s_ev["beta"].lo))
    controls.append(("Phi+ and Phi- claimed to share one bracket",
                     lambda: overlaps(p_ev["beta"], m_ev["beta"])))
    controls.append(("derivative sign reversed for Phi-",
                     lambda: sign_change(m_ev["lo"], m_ev["hi"], -1 if m_ev["slope"].lo > 0 else 1)))
    controls.append(("spin gap claimed above 1/2", lambda: 2 * gap_sp > UNIT))
    # shifted bracket: evaluate the scalar determinant three half-widths to the right
    shifted = MODES[0][:3] + (MODES[0][3] + 3 * HALF,) + MODES[0][4:]
    ev_sh = evidence_for_mode(shifted, order, divisor)
    controls.append(("scalar bracket shifted off the root",
                     lambda: sign_change(ev_sh["lo"], ev_sh["hi"], 1 if ev_sh["slope"].lo > 0 else -1)))
    snippets = [("float literal", "x = 0.5"), ("true division", "y = a / b"),
                ("float call", "z = float(3)"), ("sqrt call", "import math\nw = math.sqrt(2)"),
                ("complex literal", "c = 1j")]
    for name, code in snippets:
        controls.append(("AST gate on " + name, lambda code=code: not zero_float_gate(code, "probe")))
    for name, accepted in controls:
        if accepted():
            print("NEGATIVE CONTROL ACCEPTED:", name)
            return 2
        rejected += 1
        print("REJECTED", name)
    print("FAIL (expected): all %d corrupted claims rejected" % rejected)
    return 1


def main(argv):
    mutate = "--mutate" in argv
    alt = "--alt" in argv
    order, divisor = (24, 16) if alt else (18, 12)
    print("series order %d, chart divisor %d" % (order, divisor))
    try:
        return verify(order, divisor, mutate)
    except ArithmeticError as exc:
        print("FAIL", exc, file=sys.stderr)
        return 2 if mutate else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
