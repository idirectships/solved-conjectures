#!/usr/bin/env python3
"""Exact certificate for a quadrupole Regge-Wheeler resonance. Standard library only."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Field:
    """a + b*w0, where w0=(1+i*sqrt(15))/2."""
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        return Field(self.a + other.a, self.b + other.b)

    def __neg__(self):
        return Field(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Field(self.a*other.a - 4*self.b*other.b,
                     self.a*other.b + self.b*other.a + self.b*other.b)

    def conjugate(self):
        return Field(self.a + self.b, -self.b)

    def norm2(self):
        return self.a**2 + self.a*self.b + 4*self.b**2

    def __truediv__(self, other):
        p = self * other.conjugate()
        return Field(p.a / other.norm2(), p.b / other.norm2())

    def upper(self):
        return sqrt_bounds(self.norm2())[1]


def sqrt_bounds(x, bits=80):
    require(x >= 0, "negative radicand")
    scale = 1 << bits
    k = isqrt((x.numerator * scale**2) // x.denominator)
    lo = F(k, scale)
    hi = lo if lo*lo == x else F(k+1, scale)
    require(lo*lo <= x <= hi*hi, "sqrt rounding")
    return lo, hi


ZERO = Field()
ONE = Field(F(1))
W0 = Field(F(0), F(1))


class Poly(dict):
    """Sparse polynomials in (e,t) over the quadratic field."""
    def __add__(self, other):
        result = Poly(self)
        for key, value in poly(other).items():
            result[key] = result.get(key, ZERO) + value
            if result[key] == ZERO:
                del result[key]
        return result

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.items()})

    def __sub__(self, other):
        return self + (-poly(other))

    def __rsub__(self, other):
        return poly(other) + (-self)

    def __mul__(self, other):
        result = Poly()
        for (i, j), a in self.items():
            for (k, m), b in poly(other).items():
                key = i+k, j+m
                result[key] = result.get(key, ZERO) + a*b
        return Poly({k: v for k, v in result.items() if v != ZERO})

    __rmul__ = __mul__

    def __pow__(self, n):
        result = poly(1)
        for _ in range(n):
            result = result*self
        return result

    def dt(self):
        return Poly({(i, j-1): Field(F(j))*a
                     for (i, j), a in self.items() if j})

    def at_t(self, point):
        result = Poly()
        for (i, j), value in self.items():
            result += Poly({(i, 0): value*Field(F(point)**j)})
        return result

    def norm(self, e_radius, t_radius, omit=0):
        require(all(i >= omit for i, j in self), "unproved residual order")
        return sum((a.upper()*e_radius**(i-omit)*t_radius**j
                    for (i, j), a in self.items()), F(0))


def poly(v):
    if isinstance(v, Poly):
        return v
    a = v if isinstance(v, Field) else Field(F(v))
    return Poly({(0, 0): a}) if a != ZERO else Poly()


e = Poly({(1, 0): ONE})
t = Poly({(0, 1): ONE})
S = F(7, 4)                   # Taylor coefficient norm radius in t
E = F(1, 16)               # maximum horizon asymmetry
H = F(1, 16)               # frequency isolation radius
ORDER = 11
RADIUS_FACTOR = 2**16
D = 3 + e**2
r = 1 + e*t
g_numerator = r**2*(r+2)**2
A = (1-t**2)*g_numerator*F(1, 9)
B0 = (-2*t*g_numerator - 2*e*(1-t**2)*r*(r+2))*F(1, 9)
B1 = F(2, 3)*t*r**3*(r+2)
C0 = -F(2, 3)*(D*r-1+e**2)*(r+2)
C1 = F(1, 3)*r**3*(r+2)
C2 = -(r**4)
slope = ONE - Field(F(2))*W0


def operator(w):
    return A, B0+B1*w, C0+C1*w+C2*w**2


def apply(coeffs, y):
    a, b, c = coeffs
    return a*y.dt().dt() + b*y.dt() + c*y


def diagonal(n):
    return Field(F(-n*(n+1))) + Field(F(2*n))*W0


def approximant():
    """Kill each residual coefficient in e by a descending triangular solve."""
    w, y = poly(W0), poly(1)
    for k in range(1, ORDER+1):
        residual = apply(operator(w), y)
        row = {j: -a for (i, j), a in residual.items() if i == k}
        for j in range(max(row, default=0), 0, -1):
            value = row.get(j, ZERO) / diagonal(j)
            if value != ZERO:
                y += Poly({(k, j): value})
                if j >= 2:
                    row[j-2] = row.get(j-2, ZERO) - Field(F(j*(j-1)))*value
        shift = row.get(0, ZERO)/slope
        if shift != ZERO:
            w += Poly({(k, 0): shift})
    return w, y


def cap(p):
    return p.norm(E, S)


def check_equation():
    """Cross-multiply the metric and conjugated Regge-Wheeler equations."""
    numerator = (1-t**2)*(r+2)  # g = numerator/r
    require(D*r - 2*(1-e**2) - r**3 == e**2*numerator, "lapse")
    require(D**3-27*(1-e**2)**2 == e**2*(9-e**2)**2, "subextremality")
    require(0 < E < 1 and 1 < S and E*S < 1, "horizon and ODE domains")
    require((1+E)/(1-E) == F(17, 15), "horizon ratio")
    # Multiply (g u')'+[-9w^2/g-DV]u=0 by the outgoing factor's inverse,
    # then by m=r^3(r+2)/9.  Check after clearing the remaining denominators.
    m = r**3*(r+2)*F(1, 9)
    require(r*A == m*numerator, "principal coefficient")
    for w_test in (-1, 0, 1):  # polynomial identities of degree at most two in w
        _, b, c = operator(poly(w_test))
        velocity = 3*w_test*t   # g h', where u=exp(h)y
        require(r**2*b == m*(numerator.dt()*r-numerator*r.dt()
                                + 2*velocity*r**2), "transport coefficient")
        potential_num = 6*(D*r-1+e**2)
        require(numerator*r**3*c == m*(velocity.dt()*numerator*r**3
                + (velocity**2-9*w_test**2)*r**4 - potential_num*numerator),
                "potential coefficient")
        for end in (-1, 1):
            rho = r.at_t(end)
            # The second indicial root after conjugation is 1-B/A' at the end.
            deriv = A.dt().at_t(end)
            require((deriv-b.at_t(end))*(rho+2) == 3*w_test*rho*deriv,
                    "horizon index")
    # t plays the part of the arbitrary integer n in this polynomial identity.
    d = -t*(t+1) + 2*t*poly(W0)
    dbar = -t*(t+1) + 2*t*poly(W0.conjugate())
    require(d*dbar == t**2*(t**2+15), "diagonal modulus")


def check_observables(w):
    table = [
        (0, 0, 1, 1),
        (2, -296, 2752, 2565),
        (4, -3262856, 3872141812, 3875163525),
        (6, -2314263440890544, 104098076955833338, 99527161743991125),
        (8, -523921573157957103397756, 8372989869117388521659657,
         8077561764935853339389475),
        (10, -1048635373907148144124506428492404532,
         19300732624890847013660114983500598189, 18847632485821586137201978500873543750),
    ]
    expected = Poly({(k, 0): Field(F(a, d), F(b, d)) for k, a, b, d in table})
    require(w == expected, "published polynomial")
    radius = RADIUS_FACTOR*E**(ORDER+1)
    require(radius == F(1, 2**32) < H, "Rouche radii")
    root_lo, root_hi = sqrt_bounds(F(15))
    require(cap(w-poly(W0)) + H < min(F(1, 2), root_lo/2), "first quadrant")
    re = {k: z.a+z.b/2 for (k, _), z in w.items()}
    require(re[0] == F(1, 2) and re[2] == F(8, 19), "damping coefficients")
    require(all(x >= 0 for x in re.values()), "real parts")
    spread = RADIUS_FACTOR*E**(ORDER+1-4)
    upper = sum(x*E**(k-4) for k, x in re.items() if k >= 4) + spread
    require(F(249, 500) < re[4]-spread and upper < F(501, 1000), "quartic bracket")

    endpoint = sum((z*Field(E**k) for (k, _), z in w.items()), ZERO)
    require(endpoint.b > 0, "orientation of imaginary interval")
    real = endpoint.a + endpoint.b/2
    imag_lo, imag_hi = endpoint.b*root_lo/2, endpoint.b*root_hi/2
    for lo, hi, lower_num, upper_num in [
        (real, real, 2154580553, 2154580556),
        (imag_lo, imag_hi, 8352153263, 8352153266),
    ]:
        require(F(lower_num, 2**32) < lo-radius and hi+radius < F(upper_num, 2**32),
                "endpoint dyadic enclosure")


def verify():
    require(W0*W0-W0+Field(F(4)) == ZERO and slope.norm2() == 15, "field")
    check_equation()
    w, y = approximant()
    check_observables(w)
    a, b, c = operator(w)
    require(all(i % 2 == 0 and j == 0 for i, j in w), "frequency parity")
    require(all((i+j) % 2 == 0 for i, j in y), "reflection parity")
    require(all(j or i == 0 for i, j in y) and y[0, 0] == ONE, "normalization")
    db = b + 2*t*(1-poly(W0))
    da = a - (1-t**2)
    dc1 = C1 + 2*C2*w
    # Bound the preconditioned operator by its weighted column sums.
    cutoff = 16
    q = 1/S**2 + cap(da)/S**2 + (cap(db)+H*cap(B1))/(cutoff*S)
    q += (cap(c)+H*cap(dc1)+H**2*cap(C2))/cutoff**2
    coupling = F(0)
    for n in range(1, cutoff):
        basis = t**n
        columns = (apply((a, b, c), basis) - basis*diagonal(n),
                   B1*basis.dt() + dc1*basis, C2*basis)
        scale = S**n * sqrt_bounds(diagonal(n).norm2())[0]
        projected, constant = F(0), F(0)
        for j, column in enumerate(columns):
            row0 = Poly({k: v for k, v in column.items() if k[1] == 0})
            projected += H**j * cap(column-row0)/scale
            constant += H**j * cap(row0)/scale
        q = max(q, projected)
        coupling = max(coupling, constant)
    require(q < 1, "complement inverse")
    transfer = max(F(1), coupling/(1-q))
    residual = apply((a, b, c), y)
    defect = residual.norm(E, S, omit=ORDER+1)
    linear_error = cap(B1*y.dt() + dc1*y - poly(slope))
    quadratic = cap(C2*y)
    gain = sqrt_bounds(F(15))[0] - transfer*(linear_error+H*quadratic)
    require(gain > 0, "Rouche slope")
    error = transfer*defect/gain
    require(q < F(7, 8)+F(1, 2**16) and coupling < F(3, 40), "operator budgets")
    require(transfer == 1 and defect < 72000, "residual budgets")
    require(linear_error < F(19, 8) and quadratic < F(7, 4), "frequency variation")
    require(gain > F(11, 8) and error < RADIUS_FACTOR, "enclosure budget")
    print("PASS  metric, outgoing equation, and published polynomial identities")
    print("PASS  all radial Taylor degrees, Neumann inverse and scalar Rouche count")
    print("PASS  one simple radial root; |w-p(e)| < 65536 e^12 for 0 < e <= 1/16")
    print("PASS  damping bracket and endpoint dyadic enclosures")



if __name__ == "__main__":
    verify()
