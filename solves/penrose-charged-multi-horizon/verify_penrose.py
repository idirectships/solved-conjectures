"""Exact algebra for the fixed-component charged Penrose mass profile.

Localization, the elliptic implicit function theorem, and the geometric
inequalities used in the proof are documented in REPORT.md.
"""
import platform

import sympy as sp


def equal(left, right):
    left, right = map(sp.sympify, (left, right))
    if left.has(sp.Float) or right.has(sp.Float):
        raise ValueError("inexact input")
    if sp.cancel(left - right) != 0:
        raise ArithmeticError(f"failed identity: {left} = {right}")


def nonnegative_polynomial(expr, *variables):
    """All variables here are independent nonnegative interval slacks."""
    poly = sp.Poly(sp.cancel(expr), *variables, domain=sp.QQ)
    if any(c < 0 for c in poly.coeffs()):
        raise ArithmeticError(f"negative coefficient in {poly}")


def check_coefficients():
    s, x, a, b = sp.symbols("s x a b", real=True)
    n, T, P, q = sp.symbols("n T P q", real=True)
    # T=sum(q_i^2), P=sum(q_i). Induction adds sum_i (q_i-q)^2.
    equal((n+1)*(T+q**2)-(P+q)**2 - (n*T-P**2), T-2*q*P+n*q**2)
    c = (2*s - 1)/s**2
    low = s**2 * (1 + x**2 - (1 + c*x**2))
    high = s**2 * (2*x - (1 + c*x**2))
    equal(low, (s-1)**2*x**2)
    equal(high, (s-x)*((s-1) + (2*s-1)*(x-1)))
    u, v = sp.symbols("u v", nonnegative=True)
    nonnegative_polynomial(low.subs(s, 1+u), u, x)
    nonnegative_polynomial(high.subs(s, x+v).subs(x, 1+u), u, v)
    equal(s**2*(1 + c*x**2 - a - b*x**2),
          (s**2-x**2)*(1-a) + x**2*(2*s-a-b*s**2))
    equal(s**2-x**2, (s-x)*(s+x))
    equal((1+c*x**2).subs(x, s), 2*s)
    print("PASS branch signs and full two-coefficient classification")


def check_initial_data():
    # H harmonic, U=1+H, V=1+e^2 H, g=phi^4 delta, E-flat=d log(V/U).
    H, e, W, z = sp.symbols("H e W z", positive=True)
    U, V = 1+H, 1+e**2*H
    phi = sp.sqrt(U*V)
    potential = sp.log(V/U)
    # Common factor |grad H|^2 removed in the Hamiltonian equation.
    equal(-8*phi.diff(H, 2), 2*phi*potential.diff(H)**2)
    flux = U*V*potential.diff(H)
    equal(flux, e**2-1)
    equal(flux.diff(H), 0)
    # z=1/r. ADM mass is half the first-order coefficient of g_ii
    # (one diagonal entry). Charge is the outward radial flux / (4 pi).
    metric_entry = (U*V)**2
    equal(metric_entry.subs(H, W*z).diff(z).subs(z, 0)/2, W*(1+e**2))
    equal(-flux*W, W*(1-e**2))
    print("PASS source-free electric and scalar constraints, ADM mass and charge")


def check_horizon_model():
    rho, w, e = sp.symbols("rho w e", positive=True)
    F = (rho+w)*(rho+e**2*w)/rho
    throat = e*w
    R = w*(1+e)**2
    equal(F-R, (rho-throat)**2/rho)
    equal(F.subs(rho, throat), R)
    equal(F.diff(rho).subs(rho, throat), 0)
    # Jacobi potential at the totally geodesic sphere in dl^2+F(l)^2 dOmega^2.
    dF_dl = rho*F.diff(rho)/F
    d2F_dl2 = rho*dF_dl.diff(rho)/F
    equal((2*d2F_dl2/F).subs(rho, throat), 4*e*w/R**3)
    print("PASS isolated RN throat radius and positive Jacobi eigenvalue")


def check_fixed_ratio():
    k, t, e, x, h = sp.symbols("k t e x h", positive=True)
    shape = (1+k*t)/sp.sqrt(1+k*t**2)
    equal(shape.diff(t)*(1+k*t**2)**sp.Rational(3, 2), k*(1-t))
    equal(shape.subs(t, 0), 1)
    equal(shape.subs(t, 1)**2, k+1)
    h_e = (1-e)/(1+e)
    equal((1-e**2)/(1+e)**2, h_e)
    equal((h_e + 1/h_e)/2, (1+e**2)/(1-e**2))
    equal(1+x**2 - x*(h+1/h), (x-h)*(x*h-1)/h)
    equal(x*(h+1/h) - 2*x, x*(1-h)**2/h)
    equal((x*(h+1/h)).subs(h, x), 1+x**2)
    equal((x*(h+1/h)).subs(h, 1), 2*x)
    print("PASS weight interpolation, mass limits and RN violation criterion")


def check_witness():
    x, h = sp.Rational(5, 4), sp.Rational(9, 10)
    if not (0 < h < 1 and h < x and x**2 < 2*h**2):
        raise ArithmeticError("two-hole bracketing failed")
    t = sp.Rational(1, 4)
    if not (h**2*(1+t)**2/(1+t**2) < x**2 < 2*h**2):
        raise ArithmeticError("finite positive weight interval failed")
    mass = x*(h+1/h)/2  # scale R to 1
    equal((1-h)/(1+h), sp.Rational(1, 19))
    equal(mass, sp.Rational(181, 144))
    equal((1+x**2)/2-mass, sp.Rational(7, 288))
    print("PASS N=2, R=1, Q=5/4, m=181/144, RN mass excess over m=7/288")


if __name__ == "__main__":
    print(f"Python {platform.python_version()} | SymPy {sp.__version__}")
    check_coefficients()
    check_initial_data()
    check_horizon_model()
    check_fixed_ratio()
    check_witness()
