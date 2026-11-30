"""Exact scalar certificate for the five dual-simplex covering balls.

Run with ordinary Python 3 (assertions enabled). The geometric reduction
and all definitions are in FRONTIER_OVERNIGHT_REPORT.md.
"""
from fractions import Fraction as F
from itertools import product


def verify():
    r0, jung = F(123, 320), F(2, 5)
    old = F(83, 209)
    assert F(3, 8) < r0 < old < jung
    U = F(1, 2) - r0
    L = r0 - 3 * U
    v = 2 * U
    assert 0 < L < U and 2 - 8 * v > 0

    # The positive root bounds all barycentric weights from below.
    m = F(13507, 100000)
    assert 0 < m < v and 3*m*m + (2-8*v)*m + 4*v-1 < 0

    # Spectral chord upper bounds on trace and individual dual lengths.
    trace_bound = (4*(L+U)-r0)/(L*U)
    assert trace_bound == 1/L + 3/U
    high = (1/L + 1/U) * (1/m - 1) - r0/(L*U)
    low = 4*r0/v**2
    assert low < trace_bound < (high+low)/2
    variance = (high-trace_bound)*(trace_bound-low)
    W = F(1531, 100)
    assert U*variance < W**2

    a, A0 = F(1, 30), F(141, 1000)
    b = a*a / (2*(A0-a))
    norm_bound = F(19, 30)
    assert norm_bound**2 > jung and A0 > a > 0
    c = F(2499, 10000)
    H = c - a*a*trace_bound - b*b*W*W
    E = 2*b*W*norm_bound
    # P(q) = (H-q)(1-r-q) + 4a q - sign*E*(2A0-1+r+q).
    # For fixed q, P is affine in r. At the endpoints it is a monic
    # quadratic in q, positive on the entire real line.
    margins = []
    for r, sign in product((r0, jung), (-1, 1)):
        linear = -H-(1-r)+4*a-sign*E
        constant = H*(1-r)-sign*E*(2*A0-1+r)
        margin = constant-linear**2/4
        assert margin > 0, (r, sign, margin)
        margins.append(margin)
    assert 4*c == F(2499, 2500) < 1
    # Regular-simplex lower witness in sum(x_i)=0 in R^5, with the
    # Euclidean inner product scaled by 1/2. This space is isometric to R^4.
    simplex = [[F(i == j)-F(1,5) for j in range(5)] for i in range(5)]
    assert all(sum(row) == 0 for row in simplex)
    assert all(sum(column) == 0 for column in zip(*simplex))
    assert all(sum(x*x for x in row)/2 == jung for row in simplex)
    assert all(sum((x-y)**2 for x,y in zip(simplex[i], simplex[j]))/2 == 1
               for i in range(5) for j in range(i))
    print(f"Five balls for {r0} <= R^2 <= {jung}.")
    print(f"Squared part diameter <= {4*c}. Threshold gain {old-r0}.")
    print(f"Four completed-square minima positive; smallest = {min(margins)}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the certificate.")
    verify()
