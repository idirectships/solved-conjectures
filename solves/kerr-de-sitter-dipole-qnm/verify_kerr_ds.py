#!/usr/bin/env python3
"""Two separated massless-scalar Kerr–de Sitter resonances. Python 3.8+."""
import argparse
import sys
from fractions import Fraction as F
from math import ceil, floor, isqrt


def check(test, reason):
    if not test:
        raise ArithmeticError(reason)


GRID = 1 << 120
S = F(2)                        # Taylor l1 weight in each independent variable
H = F(1, 1 << 18)               # rescaled frequency disk
L = F(1, 1 << 42)               # separation constant disk about 2


class Interval:
    """Paper #6 fixed-point arithmetic. Endpoints are integers in grid units."""
    def __init__(self, lo, hi):
        check(lo <= hi, "reversed interval")
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __add__(self, other):
        other = point(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-point(other))

    def __rsub__(self, other):
        return point(other) + (-self)

    def __mul__(self, other):
        other = point(other)
        ends = (self.lo * other.lo, self.lo * other.hi,
                self.hi * other.lo, self.hi * other.hi)
        return Interval(min(ends) // GRID, -((-max(ends)) // GRID))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = point(other)
        check(other.lo * other.hi > 0, "division across zero")
        reciprocal = Interval(GRID**2 // other.hi, -((-GRID**2) // other.lo))
        return self * reciprocal

    def norm(self):
        return F(max(-self.lo, self.hi), GRID)

    def scaled(self, bits):
        divisor = 1 << (120 - bits)
        return self.lo // divisor, -((-self.hi) // divisor)


def box(lo, hi):
    return Interval(floor(lo * GRID), ceil(hi * GRID))


def point(value):
    return value if isinstance(value, Interval) else box(value, value)


def sqrt_box(value):
    k = isqrt((value.numerator * GRID**2) // value.denominator)
    result = Interval(k, k if k*k == value * GRID**2 else k + 1)
    check(result.lo**2 <= value * GRID**2 <= result.hi**2, "square root")
    return result


def geometry(e, a):
    p = 1 - e*e
    spin2 = a*a
    h = (1 - spin2/p) / (4 - p + spin2)    # Lambda/3
    b_abs = spin2/(p*h)                     # remaining factor r^2+2r-|b|
    check(h.lo > 0 and p.lo > 0, "positive Lambda and horizon product")
    event = 1 - e
    check(event.lo > 0 and (event*event + 2*event - b_abs).lo > 0,
          "remaining positive root must lie below the event horizon")
    return p, h, h*spin2


def schur_test(name, delta_a, delta_b, defect, base_max, boundary_min):
    """All columns after right-preconditioning, including their constant row."""
    q = (1 + delta_a)/S**2 + delta_b/S + base_max + defect
    check(q < 1, name + " complement norm")
    error = defect/(1-q)
    check(error < boundary_min, name + " Rouche inequality")
    print(f"PASS {name}: q < {floor(q*1024)+1}/1024, "
          f"boundary error/modulus < {floor(error/boundary_min*1024)+1}/1024")


def certify_disks(e, a, sqrt_disc):
    p, h, d_box = geometry(e, a)
    d = d_box.norm()
    xi = 1 + d
    v_abs = F(3, 2) + H                 # |v0| = sqrt(2) < 3/2
    omega = a.norm() + e.norm()*v_abs  # Xi and 1+a^2 are >= 1
    aw = a.norm()*omega
    den_delta = d*S**2                  # D = 1 + d*z^2
    check(den_delta < 1, "angular denominator")
    d_prime = 2*d*S
    ang_a = (1 + S**2)*den_delta
    ang_b = (1 + S**2)*d_prime + 4*S*den_delta
    ang_c = 2*den_delta + S*d_prime
    ang_c += (d + xi*aw)*(1 + den_delta + xi*(1 + aw*(1 + S**2)))/(1-den_delta)
    schur_test("angular", ang_a, ang_b, ang_c, L, L)

    # G = 3h-a^2/p + 4he*x + he^2*x^2; U = v + Xi*omega*(2x+e*x^2).
    g0 = 3*h - a*a/p
    g1, g2 = (4*h*e).norm(), (h*e*e).norm()
    g_err = (g0-1).norm() + g1*S + g2*S**2
    g_prime = g1 + 2*g2*S
    check(g_err < 1, "radial denominator")
    u_err = xi*omega*(2*S + e.norm()*S**2)
    u_prime = xi*omega*(2 + 2*e.norm()*S)
    check(F(sqrt_disc.lo, 2*GRID) - H > u_err, "nonreal horizon index")
    rad_a = (1 + S**2)*g_err
    rad_b = 2*S*g_err + (1 + S**2)*g_prime + 2*S*(H + u_err)
    rad_c = u_err + S*u_prime + L
    rad_c += (u_err*(2*v_abs + u_err) + v_abs**2*g_err)/(1-g_err)
    f_max = H*(F(sqrt_disc.hi, GRID) + H)
    f_min = H*(F(sqrt_disc.lo, GRID) - H)
    schur_test("radial", rad_a, rad_b, rad_c, f_max, f_min)


def verify(mutate):
    # Alter the discriminant used for the actual disk and its observables.
    discriminant = F(7) + (F(1, 65536) if mutate else 0)
    # For v0=(sqrt(discriminant)-i)/2, evaluate v0^2+i*v0-l(l+1).
    residual = (discriminant + 1)/4 - 2
    check(residual == 0, f"Nariai radial dispersion residual = {residual}")
    sqrt_disc = sqrt_box(discriminant)
    e0, a0 = F(1, 1 << 24), F(1, 1 << 27)
    e1, a1 = e0 + F(1, 1 << 37), a0 + F(1, 1 << 38)
    # Include the limiting operator and the paths to the spherical harmonics.
    certify_disks(box(0, e1), box(0, a1), sqrt_disc)

    e, a = box(e0, e1), box(a0, a1)
    _, _, d = geometry(e, a)
    check(a.lo > 0 and e.lo > 0, "rotating subextremal target box")
    spin_shift = a/(1 + a*a)
    scale = e/((1 + d)*(1 + a*a))
    uncertainty = box(-H, H)
    carrier = scale*(sqrt_disc/2 + uncertainty)
    damping = scale*(point(F(1, 2)) + uncertainty)
    plus, minus = carrier + spin_shift, carrier - spin_shift
    # On one metric the shared center cancels in the signed difference.
    differential = 2*scale*uncertainty
    splitting = 2*spin_shift + differential
    check(0 < minus.lo <= minus.hi < plus.lo and damping.lo > 0
          and splitting.lo > 0, "positive damping and disjoint positive frequencies")
    rows = (("Re omega(+1)", plus), ("Re omega(-1)", minus),
            ("-Im omega (each)", damping), ("Re(omega(+1)-omega(-1))", splitting),
            ("Im(omega(+1)-omega(-1))", differential))
    for name, enclosure in rows:
        lo, hi = enclosure.scaled(48)
        check(hi-lo < 1 << 16, "reported width >= 2^-32")
        print(f"{name}: [{lo}, {hi}] / 2^48")
    print("PASS one simple separated root per dipole branch on the entire spin box")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true", help="perturb the frequency discriminant")
    try:
        verify(parser.parse_args().mutate)
    except ArithmeticError as exc:
        print("FAIL", exc, file=sys.stderr)
        sys.exit(1)
