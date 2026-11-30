#!/usr/bin/env python3
"""Exact local geometry checks and a numerical scalar-flat evolution (NumPy)."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


class Poly(dict):
    """Sparse Laurent polynomial. Keys are sorted tuples of (symbol, exponent)."""

    def __init__(self, terms=0):
        if isinstance(terms, (int, F)):
            terms = {(): F(terms)}
        super().__init__((key, val) for key, val in terms.items() if val)

    def __add__(self, other):
        out = defaultdict(F, self)
        for key, val in Poly(other).items():
            out[key] += val
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({key: -val for key, val in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __mul__(self, other):
        out = defaultdict(F)
        for ka, a in self.items():
            for kb, b in Poly(other).items():
                exps = defaultdict(int, ka)
                for name, power in kb:
                    exps[name] += power
                key = tuple(sorted((n, p) for n, p in exps.items() if p))
                out[key] += a * b
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, power):
        if power < 0:
            if len(self) != 1:
                raise ValueError("Only a monomial can have a negative exponent")
            (key, value), = self.items()
            return Poly({tuple((n, power*p) for n, p in key): value**power})
        out = Poly(1)
        for _ in range(power):
            out *= self
        return out

    def partial(self, variable):
        out = {}
        for key, value in self.items():
            powers = dict(key)
            power = powers.get(variable, 0)
            if power:
                powers[variable] -= 1
                new_key = tuple((n, p) for n, p in powers.items() if p)
                out[new_key] = value * power
        return Poly(out)

    def sub(self, **values):
        out = Poly()
        for key, value in self.items():
            term = Poly(value)
            for name, power in key:
                term *= Poly(values.get(name, sym(name))) ** power
            out += term
        return out


def sym(name):
    return Poly({((name, 1),): F(1)})


def same(left, right, description):
    error = Poly(left) - right
    if error:
        raise AssertionError(f"{description}: residual {error}")


def require(condition, description):
    if not condition:
        raise AssertionError(description)


r, u, x, s = map(sym, ('r', 'u', 'x', 's'))
half = F(1, 2)
axes = range(3)


def jet_derivative(f, axis):
    """Coordinates (r,x,phi), x=cos(theta), s=1-x*x. u and w are free fields."""
    directions = ({'r': 1}, {'x': 1, 's': -2*x}, {})[axis]
    out = sum((f.partial(n)*p for n, p in directions.items()), Poly())
    for name in {n for key in f for n, _ in key}:
        if name[0] in ('u', 'w') and all(k in '012' for k in name[1:]):
            suffix = ''.join(sorted(name[1:] + str(axis)))
            out += f.partial(name)*sym(name[0] + suffix)
    return out


def diagonal_geometry(metric, derivative):
    """Compute Christoffels and trace(Ric) from a diagonal metric in 3D."""
    inverse = [g**-1 for g in metric]

    @lru_cache(None)
    def gamma(k, i, j):
        dg = Poly()
        if j == k:
            dg += derivative(metric[k], i)
        if i == k:
            dg += derivative(metric[k], j)
        if i == j:
            dg -= derivative(metric[i], k)
        return half*inverse[k]*dg

    scalar = Poly()
    for i, k in product(axes, repeat=2):
        part = derivative(gamma(k, i, i), k) - derivative(gamma(k, i, k), i)
        for j in axes:
            part += gamma(k, i, i)*gamma(j, k, j) - gamma(j, i, k)*gamma(k, i, j)
        scalar += inverse[i]*part
    return gamma, scalar


def sphere_div(a, b):
    # Unit sphere area measure dx dphi. Arguments are contravariant components.
    return jet_derivative(a, 1) + jet_derivative(b, 2)


def grad(f):
    return s*jet_derivative(f, 1), s**-1*jet_derivative(f, 2)


def lap(f):
    return sphere_div(*grad(f))


def L(f):
    return f - lap(f)


def sphere_identity(lhs, rhs, label):
    # Clear the only denominators involving s before substituting s=1-x^2.
    diff = Poly(lhs) - rhs
    power = max([0] + [-dict(k).get('s', 0) for k in diff])
    same((diff*s**power).sub(s=1-x**2), 0, label)


def exterior_geometry():
    metric = (u**2, r**2*s**-1, r**2*s)
    gamma, curvature = diagonal_geometry(metric, jet_derivative)
    mean = -u*sum(metric[i]**-1*gamma(0, i, i) for i in (1, 2))
    same(mean, 2*r**-1*u**-1, 'outward mean curvature')
    same(metric[1]*metric[2], r**4, 'leaf area density squared')
    v = u**-1
    # Check the reciprocal-lapse equation with unrestricted angular and radial jets.
    pde = L(u) - v - 2*r*jet_derivative(v, 0)
    sphere_identity(half*r**2*u*curvature, pde, 'full Ricci contraction')
    u_r_flat = half*r**-1*(u**2*lap(u) + u - u**3)
    sphere_identity(curvature.sub(u0=u_r_flat), 0, 'scalar-flat evolution')
    R, d, p, q, h = map(sym, ('R', 'd', 'p', 'q', 'h'))
    # In an orthonormal frame the calibrated area squared is (R/r)^4 h^2.
    # p,q,h are the three components of a simple tangent area bivector.
    slack = (r**4*(p**2+q**2+h**2) - R**4*h**2).sub(r=R+d)
    square_sum = (R+d)**4*(p**2+q**2) + d*(2*R+d)*((R+d)**2+R**2)*h**2
    same(slack, square_sum, 'outer-minimizing calibration, d=r-R>=0')
    same(-sum(gamma(0, i, i)*metric[i]**-1 for i in (1, 2)),
         2*r**-1*u**-2, 'minimal surface maximum of r')
    print('PASS  metric curvature, boundary geometry and calibrated area inequality')


def mass_balance():
    w = sym('w')
    v = u**-1
    # Green's identity with arbitrary jets, including both angular directions.
    flux = [w*du-u*dw for du, dw in zip(grad(u), grad(w))]
    same(sphere_div(*flux), u*L(w)-w*L(u), 'self-adjoint Green identity')
    # The integrated derivative of r(1-<v,w>)/2 uses self-adjointness.
    # Write its twice-density as a curvature term plus a divergence.
    twice_density = 1-v*w-2*r*w*jet_derivative(v, 0)
    wr = jet_derivative(w, 0)
    same(jet_derivative(L(w), 0), L(wr), 'radial differentiation commutes with L')
    same(jet_derivative(r*(1-v*w), 0)-twice_density,
         r*(w*jet_derivative(v, 0)-v*wr), 'product rule for the leaf functional')
    radial_flux = [wr*dw-w*drw for dw, drw in zip(grad(w), grad(wr))]
    same(w*L(wr)-wr*L(w), sphere_div(*radial_flux),
         'two radial derivative terms agree after integration')
    curvature_term = w*(L(u)-v-2*r*jet_derivative(v, 0))
    same(twice_density-curvature_term-sphere_div(*flux), u*(v-L(w)),
         'balance modulo the defining equation Lw=v')
    print('PASS  local Green identities used in the integrated balance law')


def adm_flux():
    # Rotate an arbitrary point so its Euclidean radial normal is e_3.
    # Differentiate h_ij=f n_i n_j with f and its full gradient independent.
    n = (0, 0, 1)
    df = list(map(sym, ('f0', 'f1', 'f2')))
    f = sym('f')

    def dn(i, j):
        return (int(i == j)-n[i]*n[j])*r**-1

    def dh(i, j, k):
        return df[k]*n[i]*n[j] + f*(dn(i,k)*n[j]+n[i]*dn(j,k))

    flux = sum(n[i]*(dh(i,j,j)-dh(j,j,i)) for i, j in product(axes, repeat=2))
    same(flux, 2*f*r**-1, 'Cartesian ADM integrand')
    same(F(4,16)*r**2*flux, half*r*f, 'ADM normalization after angular averaging')
    # With v=1+e, f=u^2-1. Clear (1+e)^2 in f+2e=O(e^2).
    e = sym('e')
    same(1-(1+e)**2+2*e*(1+e)**2, e**2*(3+2*e), 'ADM remainder')
    print('PASS  Cartesian ADM flux and quadratic asymptotic remainder')


def angular_mean(poly):
    # dx/2 on [-1,1], exact with arbitrary coefficients in all other symbols.
    out = Poly()
    for key, val in poly.items():
        power = dict(key).get('x', 0)
        require(power >= 0, 'polynomial angular moment')
        if power % 2 == 0:
            out += Poly({tuple((n,p) for n,p in key if n != 'x'): val/F(power+1)})
    return out


def dipole():
    a, b, R = map(sym, ('a', 'b', 'R'))
    data, potential = a+b*x, a+F(1,3)*b*x
    sphere_identity(L(potential), data, 'elliptic solution for dipole')
    sphere_identity(L(x), 3*x, 'degree one eigenvalue')
    lower = half*R*(1-angular_mean(data**2))
    upper = half*R*(1-angular_mean(data*potential))
    old = half*R*(1-angular_mean(data)**2)
    same(lower, half*R*(1-a**2-F(1,3)*b**2), 'Hawking endpoint')
    same(upper, half*R*(1-a**2-F(1,9)*b**2), 'ADM endpoint')
    same(old-upper, F(1,18)*R*b**2, 'strict improvement')
    same(upper-lower, F(1,9)*R*b**2, 'interval width')
    same(upper.sub(b=0), lower.sub(b=0), 'CMC equality')
    # In the radial vacuum equation, y=v^2 obeys r*y_r=1-y.
    m = sym('m')
    y = 1-2*m*r**-1
    same(r*y.partial('r'), 1-y, 'Schwarzschild radial vacuum equation')
    same(half*r*(1-y), m, 'Schwarzschild mass')
    values = dict(R=1, a=F(3,4), b=F(1,8))
    for expression, value in zip((lower,upper,old), (F(83,384),F(251,1152),F(7,32))):
        same(expression.sub(**values), value, 'normalized example')
    print('PASS  dipole family: both endpoints, both gaps and rational example')


def compact_example():
    coords = list(map(sym, ('X','Y','Z')))
    Z = coords[2]
    rho2 = sum(t**2 for t in coords)
    psi = 1+F(1,32)*(1-rho2)*(2-Z)
    flat_lap = sum(psi.partial(n).partial(n) for n in ('X','Y','Z'))
    same(-16*flat_lap, 6-5*Z, 'fill-in Laplacian')
    # Ricci calculation for R^2 u^4 delta with free Euclidean u-jets.
    R = sym('R')
    metric = (R**2*u**4,)*3
    _, scalar = diagonal_geometry(metric, jet_derivative)
    same(scalar, -8*R**-2*u**-5*sum(sym('u'+2*str(i)) for i in axes),
         'conformal scalar curvature')
    # Differentiate the outward unit normal via div_g in polar coordinates.
    t, z = sym('t'), sym('z')
    profile = 1+F(1,32)*(1-t**2)*(2-t*z)
    same(profile.sub(t=1), 1, 'boundary metric matching')
    # Volume density ~ R^3 u^6 t^2, radial unit normal 1/(R u^2).
    numerator = (t**2*profile**4).partial('t').sub(t=1)
    same(numerator, F(3,2)+F(1,4)*z, 'fill-in outward mean curvature times R')
    print('PASS  compact positive-scalar-curvature fill-in and matching data')


def numerical_evolution():
    """Evolve u in log radius. The mass formula enters only in diagnostics."""
    import numpy as np
    from numpy.polynomial.legendre import leggauss, legvander

    order = 40
    nodes, weights = leggauss(order)
    basis = legvander(nodes, order - 1)
    degree = np.arange(order)
    eigenvalue = degree * (degree + 1)
    project = (2 * degree[:, None] + 1) * basis.T * weights / 2
    laplacian = (basis * -eigenvalue) @ project

    def rhs(lapse):
        # Apply the Laplacian to the deviation to reduce roundoff at infinity.
        return 0.5 * (lapse**2 * (laplacian @ (lapse - 1))
                      + lapse * (1 - lapse) * (1 + lapse))

    for a, b in [(0.75, 0.125), (0.6, 0.5), (0.55, 0.5), (1.2, 0.3)]:
        lapse = 1 / (a + b * nodes)
        predicted = (1 - a*a - b*b/9) / 2
        time = 0.0
        drift = 0.0
        errors = []
        for radius in (1, 2, 4, 16, 64, 250, 1000, 4000):
            end = np.log(radius)
            while time < end:
                step = min(end - time, 2 / (order**2 * max(1, lapse.max()**2)))
                k1 = rhs(lapse)
                k2 = rhs(lapse + step*k1/2)
                k3 = rhs(lapse + step*k2/2)
                k4 = rhs(lapse + step*k3)
                lapse += step * (k1 + 2*k2 + 2*k3 + k4) / 6
                time += step
            require(np.all(np.isfinite(lapse) & (lapse > 0)), 'positive finite lapse')
            coeff = project @ (1 / lapse)
            energy = np.sum(coeff**2 / ((2*degree + 1) * (1 + eigenvalue)))
            mass = radius * (1 - energy) / 2
            flux = radius * np.dot(weights, (lapse - 1)*(lapse + 1)) / 4
            drift = max(drift, abs(mass - predicted))
            errors.append(abs(flux - predicted))
        require(drift < 2e-6, 'sampled conservation of the leaf mass')
        require(errors[-1] < 1e-4 and errors[-1] < 0.3 * errors[-2]
                and errors[-2] < 0.3 * errors[-3], 'large-radius ADM convergence')
        print(f'PASS  PDE a={a:g} b={b:g}  max mass error={drift:.2e}'
              f'  F(4000)={flux:.8f}  flux error={errors[-1]:.2e}')


if __name__ == '__main__':
    exterior_geometry()
    mass_balance()
    adm_flux()
    dipole()
    compact_example()
    numerical_evolution()
    print('All exact and numerical checks passed.')
