"""Axisymmetric neutral massless scalar KNdS mode certificate. Standard library only.

The fixed-point interval operations and Frobenius recurrence are adapted from
prior_papers/scc/verify.py. See KNDS_SCC_REPORT.md for the operator and proof.
"""
import argparse
import sys

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


UNIT = 1 << 120


class I:
    """Closed interval [lo, hi]/UNIT."""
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
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return I(min(products) // UNIT, -((-max(products)) // UNIT))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        other = interval(other)
        check(other.lo * other.hi > 0, "interval denominator contains zero")
        reciprocal = I(UNIT**2 // other.hi, -((-UNIT**2) // other.lo))
        return self * reciprocal

    def norm(self):
        return max(-self.lo, self.hi)  # integer numerator of upper bound

    def within(self, lo, hi):
        return lo*UNIT < self.lo <= self.hi < hi*UNIT

    def display(self, scale):
        return f"[{self.lo*scale // UNIT}, {-((-self.hi*scale) // UNIT)}]/{scale}"


class Jet:
    """First-order interval jet. tangent encloses 2^-16 times a derivative."""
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
            return Jet(self.value+other.value, self.tangent+other.tangent)
        return Jet(self.value+other, self.tangent)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __mul__(self, other):
        if isinstance(other, Jet):
            return Jet(self.value*other.value, self.tangent*other.value+self.value*other.tangent)
        return Jet(self.value*other, self.tangent*other)

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, Jet):
            quotient = self.value/other.value
            return Jet(quotient, (self.tangent-quotient*other.tangent)/other.value)
        return Jet(self.value/other, self.tangent/other)

    def __rtruediv__(self, other):
        quotient = interval(other)/self.value
        return Jet(quotient, -quotient*self.tangent/self.value)

    def norm(self):
        return self.value.norm() + self.tangent.norm()


SCALE = F(1, 1 << 16)


def value(number):
    return number.value if isinstance(number, Jet) else number


def tangent(number):
    return number.tangent if isinstance(number, Jet) else ZERO


@lru_cache(None)
def box(lo, hi):
    check(lo <= hi, "reversed interval")
    return I(floor(lo*UNIT), ceil(hi*UNIT))


def interval(value):
    return value if isinstance(value, (I, Jet)) else box(value, value)


ZERO, ONE = interval(0), interval(1)
INNER = F(57, 64)
MATCH = F(8)
ORDER = 18


class Geometry:
    def __init__(self, spin, inner, offset):
        self.spin, self.offset = spin, offset
        self.jets = isinstance(spin, Jet)
        event, cosmo = 1+offset, 30+offset
        inner_r = inner + offset
        self.roots = (inner, ONE, interval(30), -31-inner-4*offset)
        # The physical quartic is (r^2+a^2)(1-h r^2)-2 M r+Q^2.
        total = inner_r + event + cosmo
        pairs = inner_r*event + event*cosmo + inner_r*cosmo
        triple = inner_r*event*cosmo
        self.spin2 = spin*spin
        h = ONE/(total*total-pairs+self.spin2)
        self.leading = -h
        self.xi = 1+h*self.spin2
        self.charge2 = h*triple*total-self.spin2
        mass = h*(total*pairs-triple)/2
        check(0 < inner_r.lo and inner.hi < UNIT and spin.lo > 0
              and self.charge2.lo > 0 and mass.lo > 0 and h.lo > 0,
              "physical subextremal parameters")
        self.derivatives = []
        self.kappa = []
        for i, root in enumerate(self.roots[:3]):
            slope = self.leading
            for j, other in enumerate(self.roots):
                if i != j:
                    slope = slope * (root-other)
            self.derivatives.append(slope)
            r = root + self.offset
            sign = 1 if i == 1 else -1
            g = sign*slope/(2*self.xi*(r*r+self.spin2))
            check(g.lo > 0, "simple ordered horizons")
            self.kappa.append(g)

    def charts(self, h, interior):
        """Deterministic dyadic partition in x, chosen using nominal roots."""
        match = (1+INNER)/2 if interior else MATCH
        direction = 1 if h < match else -1
        center = F(h)
        while center != match:
            distance = min(abs(center-z) for z in (INNER, 1, 30, -31-INNER) if center != z)
            limit = min(distance/12, abs(match-center))
            step = F(1)
            while step > limit:
                step /= 2
            yield center, direction*step
            center += direction*step

    def chart_data(self, x, step, interior):
        """Physical center, step and factored polynomial in the local coordinate."""
        if interior:
            # Affine image of the nominal [INNER,1] onto [r_-,r_+].
            # Keep exact zeros at both moving endpoints.
            width = 1-self.roots[0]
            f = (x-INNER)/(1-INNER)
            event_offset = (f-1)*width
            shifted = 1+event_offset
            distances = (f*width, event_offset, shifted-30, shifted-self.roots[3])
            center = shifted+self.offset
            step = (step/(1-INNER))*width
        else:
            distances = tuple(x-root for root in self.roots)
            center = x+self.offset
        p = [self.leading]
        for distance in distances:
            p = [distance*v + step*w for v, w in zip(p+[ZERO], [ZERO]+p)]
        return center, step, p


def coefficients(geometry, center, step, p, s, horizon_index, angular):
    radial = center*center + geometry.spin2
    radial_sq = [radial*radial, 4*step*center*radial,
                 (step*step)*(6*center*center+2*geometry.spin2),
                 4*(step*step*step)*center, interval(step*step*step*step)]
    upper = [step*center] + [ZERO]*4
    xs = geometry.xi*s
    lower = [step*(xs*xs*z+angular*w)/center for z, w in zip(radial_sq, p)]
    if horizon_index is not None:
        check(p[0].lo == p[0].hi == 0, "unexpected horizon constant")
        d = p[1:] + [ZERO]
        k = horizon_index
        e = -s / (2*geometry.kappa[k])
        initial = [(ONE, e*geometry.derivatives[k]/center)]
    else:
        d = p + [ZERO]
        upper, lower = [ZERO]+upper, [ZERO]+lower
        e = ZERO
        initial = [(ONE, ZERO), (ZERO, ONE)]
    d0 = d[0]
    return ([ONE]+[v/d0 for v in d[1:]], [v/d0 for v in upper],
            [v/d0 for v in lower], e, initial)


def columns(geometry, center, step, polynomial, s, horizon_index, angular):
    """Enclose normalized horizon data or both transfer columns at t=1."""
    d, u, l, e, initial = coefficients(geometry, center, step, polynomial, s, horizon_index, angular)
    degree = len(d)-1
    check(ORDER >= degree and degree == len(u)-1 == len(l)-1, "degree")
    # All norm sums below are integer numerators in units of 1/UNIT.
    ds = sum(d[j].norm() << j for j in range(1, degree+1))
    bs = sum(max(u[j].norm(), l[j].norm()) << j for j in range(1, degree+1))
    b0 = max(u[0].norm(), l[0].norm())
    check(ds < UNIT and (ORDER+1)*UNIT > e.norm()+b0 and
          (ORDER+1)*(UNIT-ds)*UNIT >= e.norm()*(UNIT+ds) + (b0+bs)*UNIT,
          "infinite-tail induction")
    streams = [[v] for v in initial]
    for n in range(1, ORDER+1):
        k = n+e
        det = k*k-u[0]*l[0]
        multipliers = [-(k-j)*d[j] for j in range(1, min(n, degree)+1)]
        for vs in streams:
            a = b = ZERO
            for j, m in enumerate(multipliers, 1):
                left, right = vs[n-j]
                a += m*left + u[j]*right
                b += m*right + l[j]*left
            vs.append(((k*a+u[0]*b)/det, (l[0]*a+k*b)/det))

    result = []
    for vs in streams:
        last = range(ORDER-degree+1, ORDER+1)
        err = max(-((-max(v.norm() for v in vs[j])) // (1 << (ORDER-j))) for j in last)
        tail = I(-err, err)
        if geometry.jets or isinstance(s, Jet):
            tail = Jet(tail, tail)
        result.append(tuple(sum(component, tail) for component in zip(*vs)))
    return result


def shoot(geometry, h, s, angular, interior):
    state = None
    index = (INNER, 1, 30).index(h)
    for x, nominal_step in geometry.charts(h, interior):
        center, step, polynomial = geometry.chart_data(x, nominal_step, interior)
        matrix = columns(geometry, center, step, polynomial, s,
                         index if state is None else None, angular)
        if state is None:
            state = matrix[0]
        else:
            state = tuple(matrix[0][j]*state[0] + matrix[1][j]*state[1] for j in (0, 1))
        # The second component is P y'/center in every local chart.
        state = state[0], state[1]*center/(center+step)
    return state


def angular_eigenvalue(geometry, s):
    """Temple inequality for the lowest odd angular eigenfunction, trial z."""
    d = -geometry.leading*geometry.spin2
    aw = geometry.xi*geometry.spin*s
    potential = aw*aw
    dv, pv = value(d), value(potential)
    base = 2 + F(2, 5)*dv
    mu_lo = base-F(2, 5)*pv
    mu_hi = base-F(2, 5)*pv/(1+dv)
    residual = 2*dv + pv
    gap = 12-pv-mu_hi
    check(gap.lo > 0, "Temple denominator")
    lam = I((mu_lo-residual*residual/gap).lo, mu_hi.hi)
    if not (geometry.jets or isinstance(s, Jet)):
        return lam
    # Hellmann-Feynman. Integral (1-z^2)|Y'|^2 <= lambda + potential.
    bound = (tangent(d).norm()*(lam.hi+pv.hi)+UNIT-1)//UNIT
    bound += tangent(potential).norm() + (pv.hi*tangent(d).norm()+UNIT-1)//UNIT
    return Jet(lam, I(-bound, bound))


def determinant(geometry, s, interior=False):
    s = interval(s)
    angular = angular_eigenvalue(geometry, s)
    horizons = (1, INNER) if interior else (1, 30)
    left, right = (shoot(geometry, h, s, angular, interior) for h in horizons)
    return left[0]*right[1]-left[1]*right[0]


def check_claim(predicate, actual, reason, corrupt):
    """Apply the same certificate predicate to the evidence and its negative control."""
    check(predicate(*actual), reason)
    if corrupt is not None:
        if predicate(*corrupt(*actual)):
            raise ArithmeticError(f"negative control accepted: {reason}")
        print("REJECTED", reason)


def on_side(beta, side):
    return beta.hi < UNIT//2 if side < 0 else beta.lo > UNIT//2


def reverse_side(beta, side):
    return beta, -side


def verify_family(mutate):
    """Follow one simple transmitted mode on the larger spin and horizon box."""
    radius = F(1, 1 << 20)
    inner, offset = box(INNER-radius, INNER+radius), box(-radius, radius)
    g = Geometry(box(F(3, 16), F(1, 4)), inner, offset)
    lo, hi = F(2109, 65536), F(2122, 65536)
    freq = box(lo, hi)
    for i, limits in enumerate(((0, 1), (0, 1), (1, 2))):
        check((freq/g.kappa[i]).within(*limits), "large box Frobenius indices")
    low, high = (determinant(g, s) for s in (lo, hi))
    ds = determinant(g, Jet(freq, SCALE)).tangent/SCALE
    transmission = determinant(g, freq, interior=True)
    print("large box D(s_lo), D(s_hi), D_s", *(v.display(1) for v in (low, high, ds)))
    print("large box interior determinant", transmission.display(1 << 20))
    check_claim(lambda left, right: left.lo > 0 > right.hi, (low, high),
                "large box frequency signs", (lambda left, right: (right, left)) if mutate else None)
    check(ds.hi < 0, "large box unique frequency")
    check(transmission.hi < 0, "large box transmission")

    # Outside the middle three cells, direct division decides the entire slab.
    for first, last in ((24, 27), (30, 32)):
        face = Geometry(box(F(first, 128), F(last, 128)), inner, offset)
        beta = freq/face.kappa[0]
        print(f"dipole beta on [{first},{last}]/128", beta.display(1 << 20))
        check_claim(on_side, (beta, -1 if first == 24 else 1),
                    f"large box slab [{first},{last}]/128", reverse_side if mutate else None)
    for first in (27, 28, 29):
        spin = box(F(first, 128), F(first+1, 128))
        cell = Geometry(Jet(spin, SCALE), inner, offset)
        threshold = cell.kappa[0]/2
        for i, limits in enumerate(((0, 1), (0, 1), (1, 2))):
            check((value(threshold)/value(cell.kappa[i])).within(*limits),
                  "crossing scan Frobenius indices")
        derivative = determinant(cell, threshold).tangent/SCALE
        print(f"threshold derivative on [{first},{first+1}]/128", derivative.display(1))
        check(derivative.lo > 0, "large box unique crossing")
    for n, sign in ((453, -1), (455, 1)):
        face = Geometry(interval(F(n, 2048)), inner, offset)
        residual = determinant(face, face.kappa[0]/2)
        print(f"threshold determinant at {n}/2048", residual.display(1024))
        check_claim(lambda d, side: d.hi < 0 if side < 0 else d.lo > 0,
                    (residual, sign), f"large box crossing sign at {n}/2048",
                    reverse_side if mutate else None)


def verify(mutate):
    verify_family(mutate)
    radius = F(1, 1 << 41)
    inner, offset = box(INNER-radius, INNER+radius), box(-radius, radius)
    spin = box(F(232500, 1 << 20), F(232522, 1 << 20))
    g = Geometry(spin, inner, offset)
    freq_lo, freq_hi = F(33846, 1 << 20), F(33855, 1 << 20)
    freq = box(freq_lo, freq_hi)
    threshold = g.kappa[0]/2
    check(freq.lo < threshold.lo <= threshold.hi < freq.hi, "threshold inside frequency bracket")
    for i, (lo, hi) in enumerate(((0, 1), (0, 1), (1, 2))):
        check((freq/g.kappa[i]).within(lo, hi), "resonant Frobenius indices")
    print("kappa_-", g.kappa[0].display(1 << 36))
    print("Q^2", g.charge2.display(1 << 24))
    low, high = (determinant(g, v) for v in (freq_lo, freq_hi))
    print("D(s_lo), D(s_hi)", low.display(1 << 16), high.display(1 << 16))
    check(low.lo > 0 > high.hi, "frequency bracket signs")
    freq_slope = determinant(g, Jet(freq, SCALE)).tangent/SCALE
    print("partial D / partial s", freq_slope.display(1))
    check(freq_slope.hi < 0, "frequency root simplicity")

    spin_jet = Geometry(Jet(spin, SCALE), inner, offset)
    slope = determinant(spin_jet, spin_jet.kappa[0]/2).tangent/SCALE
    print("d D(kappa_-/2) / da", slope.display(1))
    check(slope.lo > 0, "transverse crossing")
    lower = 14880698

    def face_sign(n):
        face = Geometry(interval(F(n, 1 << 26)), inner, offset)
        return determinant(face, face.kappa[0]/2)

    signs = (face_sign(lower), face_sign(lower+1))
    print("D at claimed spin faces", *(d.display(1 << 24) for d in signs))
    check_claim(lambda left, right: left.hi < 0 < right.lo, signs,
                "threshold determinant face signs (one cell left)",
                (lambda left, right: (face_sign(lower-1), left)) if mutate else None)
    transmission = determinant(g, freq, interior=True)
    print("interior matching determinant", transmission.display(1 << 24))
    check(transmission.lo*transmission.hi > 0, "inner regular-branch Wronskian")
    # Two applications of the mean value theorem on the same horizon fiber.
    critical = box(F(lower, 1 << 26), F(lower+1, 1 << 26))
    secant = slope/((-freq_slope)*g.kappa[0])
    check_claim(secant.within, (F(1, 4), F(7, 25)), "crossing secant window",
                (lambda lo, hi: (hi, hi+(hi-lo))) if mutate else None)
    for lo, hi, side in ((232500, 232505, -1), (232517, 232522, 1)):
        slab = box(F(lo, 1 << 20), F(hi, 1 << 20))
        beta = F(1, 2) + (slab-critical)*secant
        bounds = beta.display(1 << 32)
        print(f"dipole beta on [{lo},{hi}]/2^20", bounds)
        check_claim(on_side, (beta, side), f"fine slab [{lo},{hi}]/2^20",
                    reverse_side if mutate else None)
    if mutate:
        print("FAIL all corrupted claims rejected")
        return 1
    print("PASS unique transmitted dipole crossing in (14880698,14880699)/2^26")
    return 0


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="test corrupted determinant signs, slab comparisons and secant bounds")
    parser.add_argument("--alt", action="store_true",
                        help="replay with exterior match 10 and series order 24")
    args = parser.parse_args()
    if args.alt:
        MATCH, ORDER = F(10), 24
    print(f"exterior match {MATCH}, series order {ORDER}")
    try:
        status = verify(args.mutate)
    except ArithmeticError as exc:
        print("FAIL", exc, file=sys.stderr)
        sys.exit(2 if args.mutate else 1)
    sys.exit(status)
