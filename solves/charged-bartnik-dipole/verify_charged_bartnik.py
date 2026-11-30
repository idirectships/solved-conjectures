#!/usr/bin/env python3
"""Exact certificates for the charged dipole theorem. Python standard library only."""
import argparse
import sys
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


# Laurent algebra and coordinate curvature engine adapted from the neutral verifier.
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
    for i, j in product((1, 2), repeat=2):
        leaf_component = metric[i] if i == j else Poly()
        same(-u*gamma(0, i, j), r**-1*u**-1*leaf_component, 'leaf second fundamental form')
    mean = -u*sum(metric[i]**-1*gamma(0, i, i) for i in (1, 2))
    same(mean, 2*r**-1*u**-1, 'outward mean curvature')
    same(metric[1]*metric[2], r**4, 'leaf area density squared')
    v = u**-1
    # Check the reciprocal-lapse equation with unrestricted angular and radial jets.
    pde = L(u) - v - 2*r*jet_derivative(v, 0)
    sphere_identity(half*r**2*u*curvature, pde, 'full Ricci contraction')
    Q = sym('Q')
    density = u*r**2  # sqrt(det g) in (r, cos(theta), phi).
    field = Q*u**-1*r**-2
    same(density**2, metric[0]*metric[1]*metric[2], 'volume form')
    same(jet_derivative(density*field, 0), 0, 'source-free Maxwell constraint')
    same(r**2*u*field, Q, 'signed normalized electric flux')
    norm = metric[0]*field**2
    same(norm, Q**2*r**-4, 'electric energy')
    excess = sym('D')  # scalar curvature minus twice the field norm
    c = 1-Q**2*r**-2
    rate = half*r**-1*(u**2*lap(u)+u-c*u**3+half*r**2*excess*u**3)
    sphere_identity(curvature.sub(u0=rate), 2*norm+excess, 'charged DEC and evolution')
    sphere_identity((-2*r*u**-2*rate).sub(D=0), c*u-lap(u)-v,
                    'electrovac reciprocal equation')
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


def balance_laws():
    Q, w, lam, k, z = map(sym, ('Q', 'w', 'lam', 'k', 'z'))
    c = 1-Q**2*r**-2
    v = u**-1
    # In the following identity w stands for S v. Transfer A=-Delta
    # from u to w under the angular integral, for arbitrary angular jets.
    green_flux = [w*du-u*dw for du, dw in zip(grad(u), grad(w))]
    same(sphere_div(*green_flux), u*(c*w-lap(w))-w*(c*u-lap(u)),
         'Green identity for the resolvent pairings')
    same(1+(Q**2*r**-1).partial('r'), c, 'derivative of the boundary terms')
    twice_density = c-v*w-w*(c*u-lap(u)-v)
    same(twice_density-sphere_div(*green_flux), c-u*(c*w-lap(w)),
         'mass derivative modulo the moving operator term')
    # Differentiate the quadratic form mode by mode, allowing both multiplier
    # and coefficient to change. No eigenvalue or harmonic cutoff is used.
    j, jp, zp = map(sym, ('j', 'jp', 'zp'))
    term = r*j*z**2
    dt = term.partial('r')+term.partial('j')*jp+term.partial('z')*zp
    same(dt, j*z**2+2*r*j*z*zp+r*jp*z**2, 'moving self-adjoint multiplier')
    # k stands for c+lambda. Keep its inverse as a Laurent monomial.
    C = sym('C')
    numerator = C*k**-1
    dot = numerator.partial('C')+numerator.partial('k')
    same((dot*k**2).sub(k=C+lam), lam, 'derivative of c/(c+lambda)')
    same(((C+lam)*C-C*k).sub(k=C+lam), 0, 'moving resolvent cancellation')
    same(c.partial('r')*r*half, Q**2*r**-2, 'moving defect weight')
    # Fixed resolvent (1+A)w=v gives (c+A)w=v+(c-1)w.
    same(c-u*(v+(c-1)*w), Q**2*r**-2*(u*w-1), 'fixed defect weight, twice mass')
    p, t = map(sym, ('p', 't'))
    same((p*t**-1+t*p**-1-2)*p*t, (p-t)**2, 'symmetric kernel positivity')
    same(half*(p-t)**2, half*p**2+half*t**2-p*t, 'Dirichlet form numerator')
    avg_u, avg_v = map(sym, ('avg_u','avg_v'))
    same(c-avg_u*c*avg_v, c*(1-avg_u*avg_v), 'charged Miao derivative, twice mass')
    # For lambda>=2, c>=0 the nonconstant derivative multiplier is <=1/2.
    n = sym('n')
    same(((C+lam)**2-2*lam).sub(lam=2+n),
         C**2+2*C*(2+n)+(2+n)*n, 'nonnegative spectral slack')
    print('PASS  fixed and moving ADM defect identities, signs and spectral weights')


def dipole(gap_factor):
    R, Q, a, b, k = map(sym, ('R', 'Q', 'a', 'b', 'k'))
    c = 1-Q**2*R**-2
    h = a+b*x
    sphere_identity(-lap(x), 2*x, 'dipole eigenvalue')
    hawking = half*R*(1-angular_mean(h**2))+half*Q**2*R**-1
    reference = half*R*(1-angular_mean(h)**2)+half*Q**2*R**-1
    fixed = half*R*(1-angular_mean(h*(a+b*x*F(1,3))))+half*Q**2*R**-1
    # k=c+2. Compute the moving-resolvent mass independently of the
    # claimed Hawking gap. Clearing k also works at c=0.
    kw = k*a+c*b*x
    sphere_identity(((c*kw-lap(kw))-k*c*h).sub(k=c+2), 0, 'scaled resolvent')
    k_upper = half*R*(k-angular_mean(h*kw))+half*k*Q**2*R**-1
    same((k_upper-k*hawking-R*b**2*gap_factor).sub(k=c+2), 0,
         'main sharp upper Hawking-gap coefficient')
    same(reference-hawking, R*b**2*F(1,6), 'charged Hawking moment')
    same(fixed-hawking, R*b**2*F(1,9), 'sharp lower Hawking gap')
    same(fixed.sub(Q=0), half*R*(1-a**2-b**2*F(1,9)), 'neutral predecessor mass')
    same((k*reference-k_upper).sub(k=c+2), R*b**2*c*F(1,6), 'Miao comparison')
    same((k_upper-k*fixed).sub(k=c+2), R*b**2*(1-c)*F(1,9), 'envelope width')
    same((k_upper-k*fixed).sub(k=3,Q=0), 0, 'neutral exact ADM mass')
    same((k_upper-k*hawking).sub(b=0), 0, 'CMC collapse')
    # Nonnegative defects partition a boundary-only budget.
    defect = sym('defect')
    same((k_upper-k*(fixed+defect)+k*defect).sub(k=c+2),
         R*b**2*(1-c)*F(1,9), 'exact sum of the two defects')
    same((k_upper-k*reference).sub(Q=R,k=2), 0, 'critical radius mean projection')
    # The Geroch scalar-curvature term is sqrt(area)/(16*pi)^(3/2)
    # times 2*(4*pi*Q)^2/area. Write area=4*pi*r^2 and cancel pi.
    geroch = F(2,64)*r*2*4*Q**2*r**-2
    same(geroch, -half*r*(half*Q**2*r**-1).partial('r'), 'weak-flow charge cancellation')
    d = dict(R=1,Q=F(1,2),a=F(3,4),b=F(1,8),k=F(11,4))
    for expr, target in ((hawking,F(131,384)),(fixed,F(395,1152)),
                         (k_upper*k**-1,F(483,1408)),(reference,F(11,32))):
        same(expr.sub(**d), target, 'rational charged dipole')
    same((k_upper*k**-1-fixed).sub(**d), F(1,6336), 'exact rational bracket width')
    print('PASS  dipole endpoints, optimal gap coefficients and rational witness')


def sharpness():
    R, d, Q, a, b = map(sym, ('R', 'd', 'Q', 'a', 'b'))
    m = half*R*(1+Q**2*R**-2-d**2)
    y = 1-2*m*r**-1+Q**2*r**-2
    same(y.sub(r=R), d**2, 'radial initial value')
    same((r*y).partial('r'), 1-Q**2*r**-2, 'radial RN equation')
    t = sym('t')  # r=R+t and |Q|/R<=1
    same(((r*y-R*d**2)*r).sub(r=R+t), t*(R+t-Q**2*R**-1),
         'lower barrier slack for r>=R>=|Q|')
    same(R*d**2+r-R-r*y, (r-R)*Q**2*(R*r)**-1, 'upper barrier slack')
    same(half*r*(1-y)+half*Q**2*r**-1, m, 'radial ADM mass')
    same(r*y, R*d**2+(r-R)*(1-Q**2*(R*r)**-1), 'positive radial barriers')
    # Variance production is obtained by subtracting the derivative of
    # r <v>^2 from that of r <v^2>, using the mean reciprocal PDE.
    # For |Q|/R=t>1 this upper barrier for the reciprocal lapse obstructs a positive global solution if d<t-1.
    same((r*y).sub(r=t*R,Q=t*R), R*(d**2-(t-1)**2), 'supercritical obstruction')
    same(y.sub(r=2,R=1,Q=2,d=F(3,4)), -F(7,32), 'supercritical dipole witness')
    c, avg_v, avg_u = map(sym, ('c','avg_v','avg_u'))
    v = u**-1
    flux = [v*component for component in grad(u)]
    grad_log_sq = s*u**-2*sym('u1')**2+s**-1*u**-2*sym('u2')**2
    same(sphere_div(*flux)-v*lap(u), -grad_log_sq, 'variance integration by parts')
    same(v**2+v*(c*u-lap(u)-v) - (avg_v**2+avg_v*(c*avg_u-avg_v))
         +sphere_div(*flux), c*(1-avg_v*avg_u)-grad_log_sq, 'variance ODE')
    # Integrating factor t^2, t=R e^2+r-R, and primitive of (R e^2/t)^2.
    t, e = map(sym, ('t','e'))
    same((t**2).partial('t'), 2*t, 'variance integrating factor')
    prim = -(R*e**2)**2*t**-1
    same(prim.partial('t'), (R*e**2*t**-1)**2, 'integrated damping majorant')
    same(-prim.sub(t=R*e**2), R*e**2, 'majorant integral from R to infinity')
    V0 = b**2*F(1,3)
    same((Q**2*r**-1).partial('r'), -Q**2*r**-2, 'charge weight primitive')
    same(half*Q**2*R**-1*(R*V0*r**-1)*(R*d**2*r**-1)**-1,
         Q**2*b**2*R**-1*d**-2*F(1,6), 'large-mean sharpness error')
    same(half*Q**2*R**-2*V0*R*e**2, Q**2*b**2*R**-1*e**2*F(1,6),
         'small-mean sharpness error')
    print('PASS  RN barriers, variance dissipation and both sharpness limits')


def horizon_comparison():
    # s=sqrt(N), rho=total horizon area radius, k=c+2.
    sN, rho, R, Q, c, k, a, b = map(sym, ('sN','rho','R','Q','c','k','a','b'))
    beta = (2*sN-1)*sN**-2
    same(1+beta*sN**2, 2*sN, 'multi-horizon endpoint normalization')
    upper2 = R*(1+Q**2*R**-2-a**2-c*b**2*F(1,3)*k**-1)
    horizon2 = rho+beta*Q**2*rho**-1
    same((upper2-horizon2)*R**-1,
         1+Q**2*R**-2-rho*R**-1-beta*Q**2*(R*rho)**-1-a**2-c*b**2*F(1,3)*k**-1,
         'conditional smooth fill-in obstruction')
    print('PASS  multi-horizon comparison and radius normalization')


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--mutate', action='store_true',
                     help='replace the sharp numerator 1/3 by 1/4 in the upper gap')
    opts = cli.parse_args()
    exterior_geometry()
    adm_flux()
    balance_laws()
    dipole(F(1,4) if opts.mutate else F(1,3))
    sharpness()
    horizon_comparison()
    print('All exact certificates passed.')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as exc:
        print(f'FAIL  {exc}', file=sys.stderr)
        sys.exit(1)
