#!/usr/bin/env python3
"""Exact certificates for WCC_ASTRA_REPORT.md. Requires SymPy."""
import sympy as sp

checks = 0


def require(label, condition):
    global checks
    if condition != True:
        raise ArithmeticError(f"Failed certificate: {label}")
    checks += 1


def equal(label, left, right):
    difference = sp.factor(sp.together(left - right))
    if difference != 0:
        difference = sp.simplify(difference)
    require(label, difference == 0)


def positive(label, expression):
    require(label, expression.is_positive is True or sp.factor(expression).is_positive is True)


q, y, v, w, lam = sp.symbols("q y v w lambda", real=True)
z, t = sp.symbols("z t", nonnegative=True)
d, k = 1 + z, 1 + 2*z + t
s = sp.sqrt(k)
z0, t0 = q**2, q**4 + y**2
background = {z: z0, t: t0}
s0 = sp.sqrt((1 + q**2)**2 + y**2)
d0 = 1 + q**2
m = s0 / 2  # M/R
U = d0*v - 2*q*y*w
H = U**2 / s0**3 + 2*d0*w**2 / s0
h = y*v + 2*q**3*w
N = (t - z**2)*k*d + 2*z*(t + z)**2
B = s*N/d**3


def geometry_and_comparison():
    # X denotes a horizon area divided by 4 pi, in units of background R^2.
    X, mass, spin, charge = sp.symbols("X mass spin charge", real=True)
    F = (X + charge**2)**2 + 4*spin**2 - 4*mass**2*X
    state = {mass: m, spin: y/2, charge: q}
    equal("both area roots, with multiplicity", F.subs(state), (X - 1)*(X - t0))
    equal("positive mass normalization", s.subs(background), s0)
    r_plus = d0/s0
    r_minus = 2*m - r_plus
    a = y/(2*m)
    equal("Boyer-Lindquist horizon equation", r_plus*r_minus, a**2 + q**2)
    equal("outer area", r_plus**2 + a**2, 1)
    equal("inner area", r_minus**2 + a**2, t0)
    kappa = (r_plus - r_minus)/2  # kappa_H R
    equal("surface gravity gap", 4*m*kappa, 1 - t0)
    equal("ADM subextremality discriminant", m**2 - q**2 - a**2, (1-t0)**2/(16*m**2))
    omega = a  # Omega_H R on unit area radius
    phi = q*r_plus
    dm = (s0.diff(y)*v + s0.diff(q)*w)/2
    equal("optimal first law", dm, omega*v/2 + phi*w)
    radius, J, Q = sp.symbols("R J Q", positive=True)
    mass_squared = ((radius**2 + Q**2)**2 + 4*J**2)/(4*radius**2)
    scaling = {Q: radius*q, J: radius**2*y/2}
    equal("restoring length units", mass_squared.subs(scaling), radius**2*m**2)
    equal("radial first-law coefficient",
          mass_squared.diff(radius).subs(scaling)/(2*radius*m), kappa)
    shifted = {y: y + lam*v, q: q + lam*w}
    equal("rate of area ratio", t0.subs(shifted, simultaneous=True).diff(lam).subs(lam, 0), 2*h)
    actual = s0.subs(shifted, simultaneous=True).diff(lam, 2).subs(lam, 0)
    equal("fixed-area mass curve Hessian and equality witness", actual, H)

    # Independent route: affine ADM parameters in Eq. (115), letting area vary.
    # At X'=0, implicit differentiation gives X''=-F_ll/F_X.
    affine = {mass: m + lam*dm, spin: (y + lam*v)/2, charge: q + lam*w, X: 1}
    residual = F.subs(affine)
    equal("vanishing linear area change on comparison", residual.diff(lam).subs(lam, 0), 0)
    slope = F.diff(X).subs(state).subs(X, 1)
    equal("simple outer root", slope, 1 - t0)
    acceleration = -residual.diff(lam, 2).subs(lam, 0)/slope
    equal("Eq. (115) comparison cost in units of R", -kappa*acceleration/2, H/2)
    # Arbitrary second derivatives cancel from the generator energy at fixed area.
    v2, w2 = sp.symbols("v2 w2", real=True)
    curve = {y: shifted[y] + lam**2*v2/2, q: shifted[q] + lam**2*w2/2}
    m2 = m.subs(curve, simultaneous=True).diff(lam, 2).subs(lam, 0)
    equal("cancellation of second-order ADM spin and charge", m2 - omega*v2/2 - phi*w2, H/2)


def printed_sw_comparison():
    """Compare the full quadratic form at three rational subextremal states."""
    dJ, dQ = sp.symbols("dJ dQ", real=True)
    # Entries are (M, J/M^2, Q/M, epsilon). Both charge and spin are nonzero.
    rat = sp.Rational
    states = [(2, rat(2, 3), rat(2, 3), rat(1, 3)),
              (3, rat(-4, 9), rat(4, 9), rat(7, 9)),
              (5, rat(2, 7), rat(-3, 7), rat(6, 7))]
    for mass, spin_ratio, charge_ratio, expected_eps in states:
        M = sp.Integer(mass)
        J, Q = M**2 * spin_ratio, M * charge_ratio
        eps = sp.sqrt(M**2 - Q**2 - (J/M)**2)/M  # (114)
        equal(f"SW (114) at M={M}", eps, expected_eps)
        r_plus = M*(1 + eps)
        R2 = r_plus**2 + (J/M)**2
        R = sp.sqrt(R2)
        dM = ((J/M)*dJ + Q*r_plus*dQ)/R2
        # Six terms of the bracket in (113), in printed order.
        bracket = (
            dM**2 * (J**4 + (2 + eps**2)*J**2*M**4
                     - M**8*(1 + eps)*(-1 + eps + 2*eps**2))
            + dQ**2 * (M**6*Q**2 + M**8*(1 + eps)*eps**2)
            + dJ**2 * (J**2*M**2 + M**6*eps**2)
            + dM*dJ * (-2*J**3*M - 2*J*M**5*(1 + eps**2))
            + dJ*dQ * (2*J*M**4*Q)
            + dM*dQ * (-2*J**2*M**3*Q + 2*M**7*Q*(-1 + eps**2))
        )
        area_second = -8*sp.pi*bracket/(M**8*eps**3)
        kappa = M**3*eps/(M**4*(1 + eps)**2 + J**2)  # (116)
        comparison = R*H.subs({y: 2*J/R2, q: Q/R, v: 2*dJ/R2, w: dQ/R})/2
        equal(f"SW (113)-(116) comparison at M={M}",
              -kappa*area_second/(8*sp.pi), comparison)


def constrained_minimum():
    b, c = y/d0, 2*q*(t0 + z0)/d0
    p, r = 1/s0**3, 2*d0/s0
    positive("first square weight", p)
    positive("second square weight", r)
    positive("invertible direction transformation", d0)
    equal("constraint in diagonal coordinates", b*U + c*w, h)
    equal("inverse quadratic form", B.subs(background), b**2/p + c**2/r)
    # Independent linear algebra: differentiate the mass norm, then solve via
    # the adjugate. No use of the diagonal-coordinate inverse in this check.
    G = sp.hessian(s0, (y, q))
    g = sp.Matrix([y, 2*q**3])
    det = sp.factor(G.det())
    equal("direct Hessian determinant", det, 2*d0**3/s0**4)
    equal("direct dual norm", (g.T*G.adjugate()*g)[0]/det, B.subs(background))
    P, W, L = sp.symbols("U W L", real=True)
    # L is arbitrary. Multiplying out the Cauchy-Schwarz remainder also
    # certifies its sign and the equality condition for all real directions.
    dual = b**2/p + c**2/r
    equal("weighted Cauchy-Schwarz remainder",
          dual*(p*P**2 + r*W**2) - (b*P + c*W)**2,
          (p*c*P - r*b*W)**2/(p*r))
    opt_U, opt_w = L*b/p, L*c/r
    opt_v = (opt_U + 2*q*y*opt_w)/d0
    equal("optimizer pulls back to original spin", U.subs({v: opt_v, w: opt_w}), opt_U)
    equal("optimizer achieves prescribed h for L=h/B", b*opt_U + c*opt_w, L*dual)
    equal("optimizer cost for L=h/B", p*opt_U**2 + r*opt_w**2, L**2*dual)
    equal("equality cost in physical normalization",
          (p*opt_U**2 + r*opt_w**2)/2, (2*(b*opt_U + c*opt_w))**2/(8*dual))


def optimize_background():
    e, gap = sp.symbols("e gap", positive=True)
    positive("positive k", k)
    positive("positive d", d)
    # gap models t-z^2 in the mixed/Kerr interior, and gap=0 is the RN edge.
    positive("N positive when spin is nonzero", N.subs(t, z**2 + gap))
    positive("N positive on nonzero charge axis", N.subs({t: e**2, z: e}))
    equal("numerator derivative on fixed composition coordinate",
          N.diff(t), k*d + (t-z**2)*d + 4*z*(t+z))
    equal("t derivative of dual norm", 2*s*d**3*B.diff(t), N + 2*k*N.diff(t))
    positive("N strictly increases with t at fixed z", N.diff(t).subs(t, z**2 + gap))
    positive("positive one-sided derivative on RN edge", N.diff(t).subs(t, z**2))
    D = sp.expand(d*(N + k*N.diff(z)) - 3*k*N)
    equal("z derivative sign polynomial", s*d**4*B.diff(z), D)
    equal("quintic coefficients", D,
          t*(1+t) + (-6*t**3 + 2*t**2 + 6*t - 2)*z
          - (17*t**2 - 6*t + 7)*z**2 - (20*t + 14)*z**3
          - (3*t + 21)*z**4 - 6*z**5)
    equal("positive constant coefficient", D.subs(z, 0), t*(1+t))
    positive("constant coefficient away from Schwarzschild", D.subs({z: 0, t: e**2}))
    equal("quadratic sign certificate", 17*t**2 - 6*t + 7, ((17*t - 3)**2 + 110)/17)
    positive("quadratic sign for all t", ((17*t - 3)**2 + 110)/17)
    for i in range(3, 6):
        positive(f"negative coefficient of degree {i}", -D.coeff(z, i))
    endpoint = -2*e*(1+e)**3*(3*e**3 + e**2 + 1)
    equal("derivative sign at RN endpoint", D.subs({t: e**2, z: e}), endpoint)
    positive("strict endpoint sign", -endpoint)
    equal("extremal factorization", D.subs(t, 1), -2*(1+z)**3*(3*z**2 + 3*z - 1))
    extreme_B = 2*sp.sqrt(2)*(1 + z - z**2)/sp.sqrt(1 + z)
    equal("extremal dual norm", B.subs(t, 1), extreme_B)
    star = (sp.sqrt(21) - 3)/6
    equal("unique positive critical root", 3*star**2 + 3*star, 1)
    positive("mixed optimizer has charge", star)
    positive("mixed optimizer has spin", 1 - star)
    C = sp.sqrt(81 + 21*sp.sqrt(21))/320
    positive("positive sharp coefficient", C)
    positive("positive extremal dual norm", extreme_B.subs(z, star))
    equal("closed universal constant", (8*C*extreme_B.subs(z, star))**2, 1)
    positive("lower decimal enclosure", C - sp.Rational(41602, 10**6))
    positive("upper decimal enclosure", sp.Rational(41603, 10**6) - C)
    positive("pure Kerr limiting cost strictly exceeds mixed cost", 1/(16*sp.sqrt(2)) - C)
    positive("pure RN limiting cost strictly exceeds mixed cost", sp.Rational(1, 16) - C)
    # n=1+e>1 indexes an explicit path with z fixed and t increasing to one.
    path = 1 - (1 - star**2)/(1 + e)
    positive("sharpness path is strictly subextremal", 1 - path)
    positive("sharpness path has real nonzero spin", sp.factor(path - star**2))
    equal("sharpness limit with prescribed nonzero rate",
          sp.limit(1/(8*B.subs({z: star, t: path})), e, sp.oo), C)


def boundary_cases():
    e = sp.symbols("e", positive=True)
    equal("Schwarzschild rate", h.subs({q: 0, y: 0}), 0)
    equal("Schwarzschild Hessian", H.subs({q: 0, y: 0}), v**2 + 2*w**2)
    equal("Schwarzschild dual norm", B.subs({z: 0, t: 0}), 0)
    equal("Kerr cost", B.subs(z, 0), t*(1+t)**sp.Rational(3, 2))
    equal("RN cost", sp.factor(B.subs({t: e**2, z: e})), 2*e**3)
    equal("Kerr optimal direction has zero charge", (2*q*(t0 + z0)/d0).subs(q, 0), 0)
    equal("RN optimal direction has zero spin", (y/d0).subs(y, 0), 0)
    equal("extremal Kerr coefficient", 1/(8*B.subs({t: 1, z: 0})), 1/(16*sp.sqrt(2)))
    equal("extremal RN coefficient", 1/(8*B.subs({t: 1, z: 1})), sp.Rational(1, 16))
    for substitutions in ({q: -q, w: -w}, {y: -y, v: -v}):
        equal("sign symmetry of cost", H.subs(substitutions, simultaneous=True), H)
        equal("sign symmetry of rate", h.subs(substitutions, simultaneous=True), h)
    equal("zero direction has zero cost", H.subs({v: 0, w: 0}), 0)


if __name__ == "__main__":
    for group in (geometry_and_comparison, printed_sw_comparison, constrained_minimum,
                  optimize_background, boundary_cases):
        group()
        print(f"PASS {group.__name__}")
    print(f"PASS {checks} exact certificates")
