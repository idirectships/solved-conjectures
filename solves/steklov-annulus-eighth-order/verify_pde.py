#!/usr/bin/env python3
"""Exact dyadic certificates for the eccentric-annulus Steklov doublet."""
import argparse
import sys
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

BITS = 128
SCALE = 1 << BITS


class Failure(Exception):
    pass


def require(test, message):
    if not test:
        raise Failure(message)


@dataclass(frozen=True)
class I:
    """Endpoints are integer multiples of 2**-BITS."""
    lo: int
    hi: int

    def __add__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        y = interval(other)
        return I(self.lo + y.lo, self.hi + y.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        y = interval(other)
        p = [x * z for x in (self.lo, self.hi) for z in (y.lo, y.hi)]
        return I(min(p) // SCALE, -(-max(p) // SCALE))

    __rmul__ = __mul__

    def reciprocal(self):
        require(self.hi < 0 or self.lo > 0, "interval division by zero")
        return I(SCALE**2 // self.hi, -(-SCALE**2 // self.lo))

    def __truediv__(self, other):
        if isinstance(other, Jet):
            return NotImplemented
        return self * interval(other).reciprocal()

    def __rtruediv__(self, other):
        return other * self.reciprocal()

    def sqrt(self):
        require(self.lo >= 0, "negative square root")
        return I(isqrt(self.lo * SCALE), isqrt(self.hi * SCALE) + 1)


def interval(value):
    if isinstance(value, I):
        return value
    x = Q(value) * SCALE
    return I(x.numerator // x.denominator, -(-x.numerator // x.denominator))


def box(left, right):
    return I(interval(left).lo, interval(right).hi)


def power(x, n):
    result = 1
    for _ in range(n):
        result = result * x
    return result


@dataclass(frozen=True)
class Jet:
    """Value and one partial derivative, both enclosed."""
    v: I
    d: I

    def __add__(self, other):
        y = jet(other)
        return Jet(self.v + y.v, self.d + y.d)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.v, -self.d)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = jet(other)
        return Jet(self.v * y.v, self.d * y.v + self.v * y.d)

    __rmul__ = __mul__

    def reciprocal(self):
        r = self.v.reciprocal()
        return Jet(r, -self.d * r * r)

    def __truediv__(self, other):
        return self * jet(other).reciprocal()

    def __rtruediv__(self, other):
        return self.reciprocal() * other


def jet(v, d=0):
    return v if isinstance(v, Jet) else Jet(interval(v), interval(d))


def exceptional_x():
    return ((interval(33).sqrt()-1)/16).sqrt()


def block(j, q, t, z):
    h = (1 + 1/q + t*(1+q))/2
    b = (1 - 1/q + t*(1-q))/2
    p = power(q, j)
    T = (1+p)/(1-p)
    return h-z*T/j, b, h-z/(j*T)


def inverse(m):
    a, b, d = m
    det = a*d-b*b
    return d/det, -b/det, a/det


def subtract(m, t, n):
    return tuple(x-t*y for x, y in zip(m, n))


def reductions(q, t, z, tail):
    left = inverse(block(1, q, t, z))
    E = subtract(subtract(block(2, q, t, z), t, left), t, tail)
    A, B, D = E
    u = -B/D
    return A+B*u, left[1]+left[2]*u, D, left[2]


def log_inverse(q):
    # 2 atanh(x) with a geometric majorant for every omitted denominator.
    x = (1-q)/(1+q)
    require(x.lo > 0 and x.hi < SCALE, "log series domain")
    term, total = x, interval(0)
    for n in range(96):
        total += 2*term/(2*n+1)
        term *= x*x
    bound = 2*term/(193*(1-x*x))
    return total + I(0, bound.hi)


def certify_bin(value, numerator, bits, label):
    l, r = Q(numerator, 1 << bits), Q(numerator+1, 1 << bits)
    require(interval(l).hi < value.lo and value.hi < interval(r).lo, label)
    return f"{label} in ({numerator}, {numerator+1})/2^{bits}"


def local_certificate(mutate=False):
    x = exceptional_x()
    q = (1-x)/(1+x)
    h = (1+1/q)/2
    z = 2*h*x*(1+x*x)/(1+2*x*x)
    A, B, D = block(1, q, interval(0), z)
    require(z.lo > 0 and (A*D-B*B).hi < 0, "local mode one inertia")
    require(block(2, q, interval(0), z)[2].lo > 0, "local mode two pivot")
    q3 = power(q, 3)
    require((1-z*(1+q3)/(3*(1-q3))).lo > 0, "local infinite tail")
    partials = []
    for i in range(3):
        args = [jet(v, int(i == k)) for k, v in enumerate((q, 0, z))]
        # The derivative of t R_33 at zero uses precisely K_3^{-1}.
        tail = (0, 0, 0) if mutate else inverse(block(3, *args))
        f, g, _, _ = reductions(*args, tail)
        require(f.v.lo <= 0 <= f.v.hi and g.v.lo <= 0 <= g.v.hi,
                "exceptional point residual")
        partials.append((f.d, g.d))
    (fq, gq), (ft, gt), (fz, gz) = partials
    require(fz.hi < 0, "odd eigenvalue transversality")
    Gq, Gt = gq-gz*fq/fz, gt-gz*ft/fz
    require(Gq.lo > 0, "radius transversality")
    slope = -Gt/Gq
    s = 1-q*q
    curvature = (slope-q*s)/(s*s)
    radial = h-z*log_inverse(q)/2
    require(radial.lo > 0, "radial Schur sign")
    amplitude = 2*Gq*Gq/(radial*(-fz)*power(s, 4))
    octic = amplitude*curvature*curvature
    return [
        certify_bin(q, 79154951, 28, "exceptional radius"),
        certify_bin(curvature, 1585576, 28, "physical curvature"),
        certify_bin(amplitude, 18350, 8, "transverse gap coefficient"),
        certify_bin(octic, 671354, 28, "octic coefficient"),
    ]


def eccentric_geometry(q):
    e = Q(1, 64)
    s = 1-q*q
    a = 2*e/(s+(s*s+4*e*e*q*q).sqrt())
    return a, q*(1-a*a)/(1-a*a*q*q)


def tail_inverse(q, t, z):
    # Tail starting at j=13 has inverse norm <=5 by the form bound.
    R = box(0, 5), box(-5, 5), box(0, 5)
    for j in range(12, 2, -1):
        R = inverse(subtract(block(j, q, t, z), t, R))
    return R


def bisect_decreasing(residual, bounds, steps):
    l, r = bounds.lo, bounds.hi
    require(residual(I(l, l)).lo > 0 and residual(I(r, r)).hi < 0,
            "bisection endpoint signs")
    for _ in range(steps):
        m = (l+r)//2
        value = residual(I(m, m))
        if value.lo > 0:
            l = m
        elif value.hi < 0:
            r = m
        else:
            break
    return I(l, r)


def check_complement(q, a, z):
    t = a*a
    q3 = power(q, 3)
    lower = 1-2*a-z*(1+q3)/(3*(1-q3))
    require(lower.lo > interval(Q(1, 5)).hi, "infinite tail coercivity")
    A, B, D = block(1, q, t, z)
    require((A*D-B*B).hi < 0, "mode one inertia")
    _, _, Edd, Ldd = reductions(q, t, z, tail_inverse(q, t, z))
    require(Edd.lo > 0, "mode two complementary pivot")
    k0 = (1+1/q+t*(1+q)-z*log_inverse(q))/2
    require((k0-2*t*(Ldd+t*Ldd*Ldd/Edd)).lo > 0, "even complementary pivot")


def finite_certificate():
    ql, qr = (Q(i, 1 << 36) for i in (20269185745, 20269185746))
    q = box(ql, qr)
    a, radius = eccentric_geometry(q)
    t = a*a
    sl, sr = (Q(i, 1 << 28) for i in (522334489, 522334491))
    zl, zr = sl*(1-t), sr*(1-t)
    z = I(zl.lo, zr.hi)
    check_complement(q, a, z)
    for zz, sign in ((zl, 1), (zr, -1)):
        f = reductions(q, t, zz, tail_inverse(q, t, zz))[0]
        require((sign*f).lo > 0, "odd root bracket")

    for endpoint, sign in ((ql, -1), (qr, 1)):
        p = interval(endpoint)
        ap, _ = eccentric_geometry(p)
        tp = ap*ap
        def odd(zz):
            return reductions(p, tp, zz, tail_inverse(p, tp, zz))[0]

        zz = bisect_decreasing(odd, z, 45)
        G = reductions(p, tp, zz, tail_inverse(p, tp, zz))[1]
        require((sign*G).lo > 0, "radial coupling sign at endpoint")
    return [certify_bin(radius, 79155335, 28, "radius at displacement 1/64"),
            "double eigenvalue at displacement 1/64 in (522334489, 522334491)/2^28"]


def fixed_radius_certificate():
    x = exceptional_x()
    rho = (1-x)/(1+x)
    e = Q(1, 64)
    b = 1+rho*rho-e*e
    q = 2*rho/(b+(b*b-4*rho*rho).sqrt())
    a, _ = eccentric_geometry(q)
    t = a*a
    bounds = box(Q(19, 10), 2)
    check_complement(q, a, bounds)
    L = log_inverse(q)

    def residual(z, even):
        F, G, D, m = reductions(q, t, z, tail_inverse(q, t, z))
        if not even:
            return F
        radial = (1+1/q+t*(1+q)-z*L)/2 - 2*t*(m+t*m*m/D)
        return F-2*t*t*G*G/radial

    zo = bisect_decreasing(lambda z: residual(z, False), bounds, 100)
    ze = bisect_decreasing(lambda z: residual(z, True), bounds, 100)
    scaled_gap = (zo-ze)/((1-t)*e**8)
    return [certify_bin(scaled_gap, 658029, 28, "fixed-radius gap divided by e^8 at 1/64")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="omit the mode-three inverse in the shape derivative")
    args = parser.parse_args()
    try:
        for line in local_certificate(args.mutate) + finite_certificate() + fixed_radius_certificate():
            print(line)
        try:
            local_certificate(mutate=True)
        except Failure as exc:
            require(str(exc) == "physical curvature", "unexpected mutation failure")
            print("PASS negative control: omitted mode three rejected at physical curvature")
        else:
            raise Failure("negative control survived")
    except Failure as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
