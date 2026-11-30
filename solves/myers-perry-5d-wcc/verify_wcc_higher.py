#!/usr/bin/env python3
"""Exact algebra certificates for the 5D Myers–Perry comparison bounds."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import hypot, sqrt


def equal(label, left, right):
    residual = left - right
    if residual:
        raise ValueError(f"{label}: residual = {residual}")


def require(label, condition):
    if not condition:
        raise ValueError(label)


def kernel(x, y, diagonal_constant=3):
    """Entries (11, 12, 22) of (9/2) times the area-normalized Hessian."""
    u, v = x*x, y*y
    return ((diagonal_constant-u)/(1+u)**2, 2*x*y/((1+u)*(1+v)), (diagonal_constant-v)/(1+v)**2)


def verify_affine_comparison(mass_slope=Q(2, 3)):
    # Independent checks from the two square roots of the outer horizon radius.
    # In background units M=K=1 their sum divided by two is the reference area.
    for x, y in ((Q(0), Q(0)), (Q(3), Q(0)), (Q(2, 3), Q(2, 3)),
                 (Q(2), Q(-1, 3)), (Q(2), Q(499, 1000))):
        f = (1+x*x)*(1+y*y)
        for h, k in ((1, 0), (0, 1), (1, 1)):
            m = mass_slope*(x*h/(1+x*x)+y*k/(1+y*y))
            first = second = Q(0)
            for sign in (-1, 1):
                spin, step = x+sign*y, h+sign*k
                root = 1-sign*x*y
                equal("outer horizon radical", root**2, f-spin**2)
                # Radicand along the affine family is F*(1+m*t)^3-(spin+step*t)^2.
                slope = 3*f*m-2*spin*step
                curvature = 6*f*m*m-2*step*step
                first += slope/(4*root)
                second += curvature/(4*root)-slope**2/(8*root**3)
            equal("first-order optimal area variation", first, 0)
            mass_area_slope = Q(2, 3)*(1-(x*y)**2)/f
            a, b, d = kernel(x, y)
            equal("affine-area second variation", -mass_area_slope*second,
                  Q(2, 9)*(a*h*h+2*b*h*k+d*k*k))


def verify_hessian_and_bounds(diagonal_constant=3):
    # Multiply the Hessian identities by 2F² and the upper minors by
    # F². All differences are polynomials of degree at most 8 per variable.
    # The ADM determinant identity below clears with F and has the same bound.
    nodes = tuple(map(Q, range(9)))
    for x, y in product(nodes, repeat=2):
        u, v = x*x, y*y
        f = (1+u)*(1+v)
        fx, fy = 2*x*(1+v), 2*y*(1+u)
        a, b, d = kernel(x, y, diagonal_constant)
        for entry, first, second, mixed in (
            (a, fx, fx, 2*(1+v)), (b, fx, fy, 4*x*y), (d, fy, fy, 2*(1+u))
        ):
            equal("cube-root Hessian", 2*f*f*entry, 3*f*mixed-2*first*second)

        equal("determinant in the unit square", (a*d-b*b)*f*f, 3*(3-u-v-u*v))
        equal("upper diagonal minor", (3-a)*(1+u)**2, u*(7+3*u))
        equal("upper determinant", ((3-a)*(3-d)-b*b)*f*f,
              u*v*((7+3*u)*(7+3*v)-4))

        p, s = u*v, u+v
        equal("ADM lower diagonal minor", (1+f*a)*(1+u), 4+3*v-p)
        equal("ADM lower determinant", ((1+f*a)*(1+f*d)-(f*b)**2)*f,
              10+5*s+(1-p)*(6+3*p+7*s))

    # On x=y the common diagonal and absolute off-diagonal give the two
    # eigenvalues. On y=0 the bound follows from one square. After clearing
    # denominators all three identities have degree at most 4 in x.
    for x in nodes:
        u = x*x
        a, b, d = kernel(x, x)
        equal("equal-spin diagonals", a, d)
        equal("equal-spin smaller eigenvalue", (a-b)*(1+u)**2, 3*(1-u))
        a, _, d = kernel(x, Q(0))
        equal("single-spin minimum", (16*a+1)*(1+u)**2, (u-7)**2)
        equal("single-spin transverse eigenvalue", d, 3)
        equal("ADM longitudinal sharp sequence", (1+u)*a, -1+4/(1+u))
        equal("ADM transverse divergent sequence", (1+u)*d, 3*(1+u))

    # On xy=1, multiplying the trace and determinant identities by
    # (1+x²)^4 clears denominators and gives degree at most 8.
    for x in map(Q, range(1, 10)):
        u = x*x
        w = u/(1+u)**2
        a, b, d = kernel(x, 1/x)
        equal("boundary trace", a+d, 3-8*w)
        equal("boundary determinant", a*d-b*b, -3*w*(1-4*w))


def verify_extremizer(radicand):
    # Completing the square in w gives a global determinant certificate.
    # Each variable has degree at most two, so this grid proves the identity.
    for w, ell in product(map(Q, range(3)), repeat=2):
        char = ell*ell-(3-8*w)*ell-3*w*(1-4*w)
        equal("completed characteristic polynomial", 48*char,
              (24*w+8*ell-3)**2-(16*ell*ell+96*ell+9))

    # s is a formal variable. These degree <= 2 identities permit exact
    # substitution s=sqrt(radicand) without floating point or root finding.
    for s in map(Q, range(3)):
        c = (4-s)/6
        ell = -9*c/2
        w_star = (9-2*s)/8
        equal("constant eliminant", 36*c*c-48*c+1, s*s-15)
        equal("eigenvalue eliminant", 16*ell*ell+96*ell+9, 9*(s*s-15))
        equal("double root in w", 24*w_star+8*ell-3, 0)

    # Evaluate 36*C²-48*C+1 in Q[s]/(s²-radicand) at the actual
    # candidate C = rational + radical*s. Check both field components.
    rational, radical = Q(2, 3), Q(-1, 6)
    square_rational = rational**2 + radicand*radical**2
    square_radical = 2*rational*radical
    equal("sharp constant radical part", 36*square_radical-48*radical, 0)
    equal("sharp constant eliminant", 36*square_rational-48*rational+1, 0)
    # 7/2 < s < 47/12 < 4 proves 0<w_star<1/4 and C>1/72.
    require("root isolation", Q(7, 2)**2 < radicand < Q(47, 12)**2 < 16)



def verify_witness(h=9, k=-1):
    x, y = Q(2), Q(1, 3)
    a, b, d = kernel(x, y)
    rayleigh = Q(2, 9)*(a*h*h+2*b*h*k+d*k*k)/(h*h+k*k)
    equal("regular mixed witness", rayleigh, Q(-29, 2050))
    require("strict improvement at regular horizon", x*y < 1 and rayleigh < Q(-1, 72))


def verify_sample():
    # Compactify x as x=z/(1-z); sample 0 <= y <= min(x,1/x).
    # Exclude xy=1. Include a separate near-extremal point at the sharp ratio.
    lower = 3*(sqrt(15)-4)/4
    w = (9-2*sqrt(15))/8
    x_star = (1+sqrt(1-4*w))/(2*sqrt(w))

    def smaller(x, y):
        a, b, d = kernel(x, y)
        return (a+d-hypot(a-d, 2*b))/2

    near_limit = smaller(x_star*(1-1e-9), (1-1e-9)/x_star)
    minimum = near_limit
    for i in range(257):
        x = i/(257-i)
        ymax = x if x <= 1 else 1/x
        for j in range(256):
            minimum = min(minimum, smaller(x, ymax*j/256))
    require("sampled spectral lower bound", minimum >= lower-1e-12)
    require("near-extremal sharpness regression", abs(near_limit-lower) < 1e-8)


def test_mutations():
    cases = (
        ("sqrt(15) -> sqrt(14)", verify_extremizer, (14,), "sharp constant eliminant"),
        ("3-t -> 2-t", verify_hessian_and_bounds, (2,), "cube-root Hessian"),
        ("(9,-1) -> (9,1)", verify_witness, (9, 1), "regular mixed witness"),
        ("2/3 -> 3/5", verify_affine_comparison, (Q(3, 5),), "first-order optimal area variation"),
    )
    detected = 0
    for name, check, args, target in cases:
        try:
            check(*args)
        except ValueError as error:
            if str(error).startswith(target + ": residual = "):
                print(f"DETECTED {name}: {error}")
                detected += 1
            else:
                print(f"UNEXPECTED {name}: {error}")
        else:
            print(f"MISSED {name}")
    print(f"{detected}/{len(cases)} mutations detected")
    return 1 if detected == len(cases) else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="run independent negative controls after checking the baseline")
    args = parser.parse_args()
    try:
        verify_affine_comparison()
        verify_hessian_and_bounds()
        verify_extremizer(15)
        verify_witness()
        verify_sample()
    except ValueError as error:
        print(f"FAIL {error}")
        return 2 if args.mutate else 1
    if args.mutate:
        return test_mutations()
    print("PASS area-normalized lower deficit = (4-sqrt(15))/6; upper bound = 2/3")
    print("PASS regular mixed quotient = -29/2050 < -1/72 < 0")
    print("PASS ADM-normalized lower deficit = 2/9; supremum = +infinity")
    print("PASS deterministic spectral grid and near-extremal limit")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
