"""Exact enclosure of the sharp spin-2 radial Teukolsky-Starobinsky floor.

Normalization: Casals & Teixeira da Costa, CQG 38 (2021) 165016,
(2.1), (2.3), (2.10), (3.5). Run with python3 verify_kerr.py.
The analytic reductions are explained in REPORT.md.
"""
from math import comb, lcm

import sympy as sp

c, x, z, h = sp.symbols("c x z h")
Q = sp.Rational
cut = Q(33, 32)
lower = Q(1505725059, 10**7)
upper = Q(1505725061, 10**7)
derivative_bound = 24000


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def extremal_polynomial(t, m, L):
    return (L**2 * (L + 2)**2 + 40*t*L**2*(m - t)
            + 48*t*L*(m + t) + 144*t**2*(m - t)**2 + 144*t**2)


def positive_on_interval(poly, left_endpoint=0, right_endpoint=cut):
    """Certify p>0 on a closed rational interval by exact Bernstein bisection."""
    require(left_endpoint < right_endpoint, "empty Bernstein interval")
    p = sp.Poly(poly, c, domain=sp.QQ).shift(left_endpoint)
    require(not p.is_zero, "zero polynomial in strict positivity check")
    n = p.degree()
    width = right_endpoint-left_endpoint
    powers = [p.nth(i)*width**i / comb(n, i) for i in range(n+1)]
    scale = lcm(*(int(v.q) for v in powers))
    integers = [int(v*scale) for v in powers]
    coeffs = [sum(comb(k, i)*integers[i] for i in range(k+1))
              for k in range(n+1)]
    stack = [(coeffs, 0)]
    leaves = 0
    while stack:
        row, depth = stack.pop()
        if min(row) > 0:
            leaves += 1
            continue
        require(depth < 40 and min(row[0], row[-1]) > 0,
                "Bernstein certificate failed")
        # de Casteljau at 1/2; both new rows scaled by a common 2**n.
        left, right = [], []
        for j in range(n, -1, -1):
            left.append(row[0] << j)
            right.append(row[-1] << j)
            row = [v+w for v, w in zip(row, row[1:])]
        stack.extend([(left, depth+1), (right[::-1], depth+1)])
    return leaves


def check_ground_transform():
    # alpha=|m+s|, beta=|m-s|, j=(alpha+beta)/2,
    # k=(alpha-beta)/2. Then jk=ms and j^2+k^2=m^2+s^2.
    j, k, s, m = sp.symbols("j k s m", real=True)
    wlog = -(k+j*x)/(1-x*x)  # derivative of log w
    potential = (m+s*x)**2/(1-x*x)
    zeroth = -sp.diff((1-x*x)*wlog, x)-(1-x*x)*wlog**2+potential
    remainder = sp.cancel((zeroth-(j*(j+1)-s**2))*(1-x*x))
    require(sp.expand(remainder-(m*m+s*s-j*j-k*k+2*(m*s-j*k)*x)) == 0,
            "spherical ground state")
    drift = sp.cancel(2*x-2*(1-x*x)*wlog)
    require(sp.expand(drift-(2*k+(2*j+2)*x)) == 0, "ground state drift")
    d = -s*c/(j+1)
    quotient_shift = drift*d-(1-x*x)*d*d + 2*s*c*x+c*c*(1-x*x)
    claimed = 2*k*d + (1-s*s/(j+1)**2)*c*c*(1-x*x)
    require(sp.cancel(quotient_shift-claimed) == 0, "all-spin enclosure")


def check_axisymmetric_multiplier():
    R, b, H = sp.symbols("R b H")
    H0 = 1+sp.sqrt(2)
    potential = (R**2-2*R+b)/(R**2+b)**2
    cubic = R**3-3*R**2+b*(R+1)
    require(sp.cancel(-sp.diff(potential, R)*(R**2+b)**3-2*cubic) == 0,
            "principal potential derivative")
    require(sp.simplify(cubic.subs(R, H0)-(b-1)*(H0+1)) == 0 and
            cubic.subs(R, 3) == 4*b, "bracket for trapping radius")
    divisor = R**2+(H-3)*R-b/H
    require(sp.cancel(cubic-(R-H)*divisor-R*cubic.subs(R, H)/H) == 0,
            "trapping factorization")
    sharp = (R-1)*(R+1/H0)
    # The difference is a sum of nonnegative terms for H>=H0, 0<=b<=1.
    surplus = (H-H0)*R+(H-H0)/(H*H0)+(1-b)/H
    require(sp.simplify(divisor-sharp-surplus) == 0, "uniform sharp factor")
    print("axisymmetric principal Morawetz coefficient: sharp extremal factor")


def check_higher_degrees():
    # Min-max gives L >= ell(ell+1)-2-(4+2m)c in our sign convention.
    leaves = 0
    for ell in range(3, 6):
        for m in range(-ell, ell+1):
            base = ell*(ell+1)-2-(4+2*m)*c
            poly = sp.Poly(extremal_polynomial(c, m, base+z)-151, z)
            for coeff in poly.all_coeffs():
                leaves += positive_on_interval(coeff)
    ell = 6+h
    base = ell*(ell+1)-2-cut*(4+2*ell)
    require(min(sp.Poly(base, h).all_coeffs()) > 0, "large-degree L sign")
    L = base+z
    crude = L**2*(L+2)**2-40*cut*(ell+cut)*L**2-48*cut*(ell+cut)*L
    require(min(sp.Poly(crude-151, h, z).coeffs()) > 0 and
            (crude-151).subs({h: 0, z: 0}) > 0, "large-degree orthant")
    print(f"ell=3..5: {leaves} Bernstein leaves; ell>=6: orthant certificate")


def ground_quasimode(m, order):
    """Return polynomial P(c) and K with |L-P| <= K*c**(order+1).

    For w=(1-x)**((2+m)/2)*(1+x)**((2-m)/2), use positive test w*exp(F).
    Write F' = sum_k d_k(x)c**k. Cancel the x-dependence in each of the
    first 'order' coefficients of the local quotient by descending degree.
    """
    d = [sp.Poly(0, x, domain=sp.QQ)]
    eigen = [sp.Integer(4)]
    p = sp.Poly(1-x*x, x, domain=sp.QQ)
    drift = sp.Poly(2*m+6*x, x, domain=sp.QQ)
    for k in range(1, order+1):
        source = -p*sum((d[j]*d[k-j] for j in range(1,k)), start=d[0])
        if k == 1:
            source += sp.Poly(4*x-2*m, x)
        if k == 2:
            source += p
        remainder = source
        derivative = d[0]
        # D(x^n) has leading coefficient n(n+5).
        for n in range(k, 0, -1):
            v = -remainder.nth(n)/(n*(n+5))
            term = sp.Poly(n*v*x**(n-1), x, domain=sp.QQ)
            derivative += term
            remainder += drift*term-p*term.diff()
        require(remainder.degree() <= 0, "uncancelled local quotient")
        require(source+drift*derivative-p*derivative.diff() == remainder,
                "logarithmic derivative recurrence")
        eigen.append(remainder.nth(0))
        d.append(derivative)
    norms = [sum(abs(v) for v in f.all_coeffs()) for f in d]
    K = sum(norms[i]*norms[j]*cut**(i+j-order-1)
            for i in range(1,order+1) for j in range(1,order+1) if i+j>order)
    return sp.Poly.from_list(eigen[::-1], c, domain=sp.QQ), K


def check_lowest_degree():
    # On this interval min-max gives |L| <= 4+8*cut+cut^2.
    # The quasimode error is <1, so every point between L and P has |.|<15.
    require(4+8*cut+cut**2+1 < 15, "L enclosure")
    derivative_majorant = (4*15**3+12*15**2+8*15
                           +80*cut*15*(2+cut)+48*cut*(2+cut))
    require(derivative_majorant < derivative_bound, "L derivative bound")
    t_poly = sp.Poly(c, c, domain=sp.QQ)
    for m in range(-2, 3):
        order = 20 if m == 2 else 10
        P, K = ground_quasimode(m, order)
        require(K*cut**(order+1) < 1, "quasimode error")
        center = extremal_polynomial(t_poly, m, P)
        error = derivative_bound*K*t_poly**(order+1)
        target = lower if m == 2 else 151
        leaves = positive_on_interval(center-error-target)
        print(f"ell=2, m={m}: order {order}, {leaves} Bernstein leaves, C2>{target}")
        if m == 2:
            left = Q(7386, 10000)
            right = Q(7387, 10000)
            positive_on_interval(center-error-upper, 0, left)
            positive_on_interval(center-error-upper, right, cut)
            print(f"all minimizing c>=0 lie in ({left}, {right})")
            t = Q(92331, 125000)
            u = t+Q(1,10**12)  # M omega. Then a/M=t/u is strictly subextremal.
            require(0 < t < u and t < cut, "witness domain")
            delta = K*t**(order+1)
            require(Q(-8023981101,10**10) < P.eval(t)-delta and
                    P.eval(t)+delta < Q(-8023981100,10**10), "angular witness")
            bound = (center+error).eval(t) + 144*(u*u-t*t)
            require(bound < upper, "strictly subextremal upper witness")
            print(f"subextremal witness: c={t}, M*omega=c+1/10^12, C2<{upper}")


def main():
    L, m, u = sp.symbols("L m u")
    d = c*(m-c)
    factored = (((L+2)**2+4*d)*(L**2+36*d)
                +(2*L+3)*(96*c*c-48*m*c)+144*(u*u-c*c))
    require(sp.expand(factored-extremal_polynomial(c, m, L)-144*(u*u-c*c)) == 0,
            "independent product form of the spin-2 constant")
    check_ground_transform()
    check_axisymmetric_multiplier()
    require(144*cut**2 > 151 > lower and upper < 151, "frequency split")
    check_higher_degrees()
    check_lowest_degree()
    print(f"PASS: {lower} < sharp floor < {upper} (exact rationals)")


if __name__ == "__main__":
    main()
