"""Rigorous finite-l scalar RNdS resonance enclosure (Python standard library).

Intervals are pairs of integers in units of 2^-120. Every operation rounds
outwards. Coordinates in this file use x=r-offset; horizon x values are
a, 1, 30, -31-a-4*offset. See REPORT.md for the ODE and majorant proof.
"""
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
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __add__(self, other):
        other = interval(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-interval(other))

    def __rsub__(self, other):
        return interval(other) + (-self)

    def __mul__(self, other):
        other = interval(other)
        products = (self.lo*other.lo, self.lo*other.hi,
                    self.hi*other.lo, self.hi*other.hi)
        return I(min(products) // UNIT, -((-max(products)) // UNIT))

    __rmul__ = __mul__

    def __truediv__(self, other):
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


@lru_cache(None)
def box(lo, hi):
    check(lo <= hi, "reversed interval")
    return I(floor(lo*UNIT), ceil(hi*UNIT))


def interval(value):
    return value if isinstance(value, I) else box(value, value)


ZERO, ONE = interval(0), interval(1)
A0 = F(17, 20)
MATCH = F(8)
ORDER = 18


class Geometry:
    def __init__(self, radius):
        # x=r-offset. Independent parameters form a closed rectangle.
        self.a = box(A0-radius, A0+radius)
        self.offset = box(-radius, radius)
        inner, event, cosmo = (h+self.offset for h in (self.a, 1, 30))
        self.roots = (self.a, ONE, interval(30), -31-self.a-4*self.offset)
        # 3/Lambda from the coefficient of physical r^2 in the monic quartic.
        denom = inner*inner + event*event + cosmo*cosmo + inner*event + inner*cosmo + event*cosmo
        self.leading = -ONE / denom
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
            g = sign*slope/(2*r*r)
            check(g.lo > 0, "simple ordered horizons")
            self.kappa.append(g)

    def charts(self, h):
        """Deterministic dyadic partition in x, chosen using nominal roots."""
        direction = 1 if h == 1 else -1
        center = F(h)
        while center != MATCH:
            distance = min(abs(center-z) for z in (A0, 1, 30, -31-A0) if center != z)
            limit = min(distance/12, abs(MATCH-center))
            step = F(1)
            while step > limit:
                step /= 2
            yield center, direction*step
            center += direction*step

    def polynomial(self, center, step):
        # Coefficients of P(center+step*t), in increasing powers of t.
        p = [self.leading]
        for root in self.roots:
            constant = center-root
            p = [constant*v + step*w for v, w in zip(p+[ZERO], [ZERO]+p)]
        return p


def coefficients(geometry, x, step, s, horizon):
    center = x + geometry.offset  # physical radius
    p = geometry.polynomial(x, step)
    r4 = [center*center*center*center, 4*step*center*center*center,
          6*step**2*center*center, 4*step**3*center, interval(step**4)]
    upper = [step*center] + [ZERO]*4
    lower = [step*(s*s*z+2*w)/center for z, w in zip(r4, p)]
    if horizon:
        check(p[0].lo == p[0].hi == 0, "unexpected horizon constant")
        d = p[1:] + [ZERO]
        k = 1 if x == 1 else 2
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


def columns(geometry, x, step, s, horizon):
    """Enclose normalized horizon data or both transfer columns at t=1."""
    d, u, l, e, initial = coefficients(geometry, x, step, s, horizon)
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
        result.append(tuple(sum(component, tail) for component in zip(*vs)))
    return result


def shoot(geometry, h, s):
    state = None
    for x, step in geometry.charts(h):
        matrix = columns(geometry, x, step, s, state is None)
        if state is None:
            state = matrix[0]
        else:
            state = tuple(matrix[0][j]*state[0] + matrix[1][j]*state[1] for j in (0, 1))
        # The second component is P y'/center in every local chart.
        state = state[0], state[1]*(x+geometry.offset)/(x+step+geometry.offset)
    return state


def determinant(geometry, s):
    left, right = (shoot(geometry, h, interval(s)) for h in (1, 30))
    return left[0]*right[1]-left[1]*right[0]


def photon_comparison(g):
    # P in physical r evaluated as a polynomial around r=0.
    q2, linear, *_ = g.polynomial(-g.offset, 1)
    mass = -linear/2
    lo, hi = F(9, 5), F(39, 20)
    def circular_orbit(r):
        return r*r-3*mass*r+2*q2

    check(circular_orbit(lo).hi < 0 < circular_orbit(hi).lo,
          "outer photon orbit bracket")
    rho = box(lo, hi)
    p = g.polynomial(rho-g.offset, 1)[0]
    rho2 = rho*rho
    lyapunov2 = p*(1-2*q2/rho2)/(rho2*rho2)
    kappa2 = g.kappa[0]*g.kappa[0]
    check(lyapunov2.lo > kappa2.hi, "photon Lyapunov comparison")
    print(f"  lambda_ph^2 in {lyapunov2.display(10000)}; kappa_-^2 in {kappa2.display(10000)}")


def certificate(radius, lo, hi):
    g = Geometry(radius)
    s = box(lo, hi)
    check((s/g.kappa[1]).within(0, 1) and (s/g.kappa[2]).within(1, 2),
          "Frobenius resonance in bracket")
    a, b = (determinant(g, v) for v in (lo, hi))
    print(f"parameter radius {radius}; s in ({lo}, {hi})", flush=True)
    print(f"  D(lo) in {a.display(10**12)}; D(hi) in {b.display(10**12)}", flush=True)
    check(a.lo > 0 and b.hi < 0, "failed determinant sign change")
    upper = interval(hi)/g.kappa[0]
    check(upper.hi*3 < UNIT, "failed beta bound")
    print(f"  beta < 1/3; hi/kappa_- in {upper.display(10**7)}")
    return g


if __name__ == "__main__":
    rectangle = certificate(F(1, 500), F(159, 5000), F(67, 2000))
    photon_comparison(rectangle)
    certificate(F(0), F(323072840151, 10**13), F(323072840152, 10**13))
    print("PASS")
