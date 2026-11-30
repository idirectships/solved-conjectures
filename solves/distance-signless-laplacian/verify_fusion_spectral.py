#!/usr/bin/env python3
"""Exact certificates for the two rank transitions of the distance signless Laplacian."""

import argparse
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import comb
import sys


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def discriminant(b, mutate):
    return 9 + 18*b - (2 if mutate else 3)*b*b


def profile(a, b, outer_shell):
    if outer_shell:
        return (b-a)*(a*a + (b+3)*a + b*b - 3*b)/12
    return -(a-b)*(2*a*a + 2*a*b - b*b)/12


def integrated_mass(x, b):
    """Integral of x^2 + (1-b)x + b^2/4 from 0 to x, with x >= 0."""
    return x**3/3 + (1-b)*x*x/2 + b*b*x/4


def algebra(mutate):
    # Completing the square at the claimed root gives its exact residual
    # without approximating the radical. This is the polynomial in the first branch.
    b = F(1, 2)
    residual = (discriminant(b, mutate) - (b+3)**2)/4 + b*b - 3*b
    require(residual == 0, f"lower transition at b=1/2: exact polynomial residual = {residual}")

    # Formal polynomials of degree <= 3 in each variable. The antiderivative
    # may be evaluated outside its geometric domain for the interpolation test.
    grid = [F(i, 3) for i in range(4)]
    for a, b in product(grid, repeat=2):
        end = b/2
        atom = b*b/4
        spine = 2*integrated_mass(end, b)
        w = (spine + (1-b)*atom)/2
        require(w == b*b*(3-b)/12, "Wiener integral")
        tails = spine - 2*integrated_mass((b-a)/2, b)
        all_spine = spine + (a-b)*atom
        for first, mass in ((True, tails), (False, all_spine)):
            require(mass-w-a**3/6 == profile(a, b, first), "rank integral factorization")
        require(discriminant(b, mutate) == (b+3)**2 - 4*(b*b-3*b), "discriminant identity")
        require(profile(a, F(1), True) == (1-a)*(a*a+4*a-2)/12, "path limit")
    require(discriminant(F(1), mutate) == 24 and discriminant(F(1, 2), mutate) == F(69, 4),
            "endpoint radicals")
    print("PASS  both cubic profiles, Wiener integral, and exact transition radicals")


def line_models():
    # Doubled positions keep the half-edge midpoint integral for even s.
    for s, extra in product(range(2, 25), (0, 1, 7, 24)):
        n = s+extra
        points = [2*i-s+1 for i in range(s)] + [0]*extra
        levels = sorted(set(points))
        cuts = list(zip(levels, levels[1:]))
        twice_t = []
        for x in points:
            row = [abs(x-y) for y in points]
            for y, d in zip(points, row):
                cut_sum = sum(right-left for left, right in cuts if (x <= left) != (y <= left))
                require(d == cut_sum, "weighted line cuts")
            twice_t.append(sum(row))
        w = F(sum(twice_t), 4)
        h = 0
        b = F(s, n)
        for r, t in enumerate(sorted(twice_t, reverse=True), 1):
            h += F(t, 2)
            a = F(r, n)
            continuous = n**3*(profile(a, b, a <= b) + a**3/6)
            require(abs(h-w-continuous) <= F(s*n, 4), "discrete-to-continuous estimate")
    print("PASS  weighted cuts and all diagonal ranks on 92 collapsed line models")


def book_distances(s, pages):
    """Even spine on range(s), plus a central book with two page tips joined."""
    n = s + pages
    mid = s//2
    edges = [(i, i+1) for i in range(s-1)]
    edges.extend((i, j) for i in (mid-1, mid) for j in range(s, n))
    edges.append((s, s+1))
    neighbors = [[] for _ in range(n)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    result = []
    for i in range(n):
        row = [-1]*n
        row[i] = 0
        queue = deque([i])
        while queue:
            v = queue.popleft()
            for u in neighbors[v]:
                if row[u] == -1:
                    row[u] = row[v]+1
                    queue.append(u)
        require(-1 not in row, "disconnected book")
        result.append(row)
    return result


def characteristic(matrix):
    """Integer Faddeev–LeVerrier recurrence as in the Paper 10 certificate."""
    n = len(matrix)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coeffs = [1]
    for k in range(1, n+1):
        columns = list(zip(*b))
        b = [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in matrix]
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        require(rem == 0, "nonintegral characteristic coefficient")
        coeffs.append(c)
        for i in range(n):
            b[i][i] += c
    require(all(x == 0 for row in b for x in row), "Cayley-Hamilton identity")
    return coeffs


def spectral_boxes(matrix, scale):
    """Return bounds in integer units of 1/scale for a real, nonnegative spectrum."""
    p = characteristic(matrix)
    n = len(matrix)
    scaled = [c*scale**(n-j) for j, c in enumerate(reversed(p))]
    counts = {}

    def above(t):
        if t not in counts:
            # Taylor shift computes coefficients of scale^n p((x+t)/scale).
            coeff = scaled.copy()
            for start in range(n):
                for j in range(n-1, start-1, -1):
                    coeff[j] += t*coeff[j+1]
            signs = [c > 0 for c in coeff if c]
            counts[t] = sum(a != b for a, b in zip(signs, signs[1:]))
        return counts[t]

    upper = scale * max(sum(abs(v) for v in row) for row in matrix)
    result = []
    for r in range(1, n+1):
        lo, hi = -1, upper
        while hi-lo > 1:
            mid = (lo+hi)//2
            if above(mid) >= r:
                lo = mid
            else:
                hi = mid
        result.append((lo, hi))
    return result


def book_spectrum(matrix, s, scale):
    """Split into cell-constant vectors and the two zero-sum page spaces."""
    n = len(matrix)
    cells = [[i] for i in range(s)] + [[s, s+1], list(range(s+2, n))]
    quotient = []
    boxes = []
    for cell in cells:
        row = [sum(matrix[cell[0]][j] for j in group) for group in cells]
        quotient.append(row)
        for k in cell[1:]:
            require(row == [sum(matrix[k][j] for j in group) for group in cells],
                    "cell-constant subspace")
            v = matrix[k][k]-matrix[k][cell[0]]
            require(all(matrix[i][k]-matrix[i][cell[0]] == v*((i == k)-(i == cell[0]))
                        for i in range(n)), "page-difference eigenvector")
            boxes.append((v*scale, v*scale))
    return boxes + spectral_boxes(quotient, scale)


def finite_book():
    s = 62
    n = 2*s
    d = book_distances(s, n-s)
    t = list(map(sum, d))
    w = sum(t)//2
    q = [[t[i] if i == j else x for j, x in enumerate(row)] for i, row in enumerate(d)]
    require(all(d[i][j] == abs(i-j) for i in range(s) for j in range(s)), "book spine")
    radius_sum = sum(min(row[s//2-1], row[s//2])+F(1, 2) for row in d[s:])
    require(radius_sum == 93, "midpoint distance sum")

    # Project onto the zero-sum vectors on the outer 50 spine vertices and
    # the line spanned by 3*1_S + 1_C. The two spaces are perpendicular.
    selected = list(range(25)) + list(range(s-25, s))
    r = len(selected)
    rest = sorted(set(range(n))-set(selected))
    h = sum(t[i] for i in selected)
    aa = sum(q[i][j] for i in selected for j in selected)
    ab = sum(q[i][j] for i in selected for j in rest)
    bb = sum(q[i][j] for i in rest for j in rest)
    trace = h-F(aa, r)+F(9*aa+6*ab+bb, 9*r+len(rest))
    rhs = w+comb(r+2, 3)
    require(h == sum(sorted(t, reverse=True)[:r]) < rhs, "coordinate projection")
    require((w, h, aa, ab, bb) == (104996, 126650, 183300, 70000, 96684), "book sums")
    require(trace-rhs == F(2924, 131), "rational projection margin")
    print(f"PASS  book n={n}, rank {r}: projection excess = {trace-rhs}")

    scale = 128
    boxes = book_spectrum(q, s, scale)
    require(len(boxes) == n, "spectral dimension")
    lower = sorted((lo for lo, _ in boxes), reverse=True)
    upper = sorted((hi for _, hi in boxes), reverse=True)
    require(sum(lower) <= 2*w*scale <= sum(upper), "trace enclosure")
    lo = hi = 0
    violating = []
    for r, (low, high) in enumerate(zip(lower, upper), 1):
        lo += low
        hi += high
        rhs = w+comb(r+2, 3)
        if lo > rhs*scale:
            violating.append(r)
        else:
            require(hi <= rhs*scale, f"unresolved sign at rank {r}")
        a, b = F(r, n), F(s, n)
        center = n**3*profile(a, b, a <= b)
        radius = n*n + (n-1)*radius_sum
        require(center-radius <= F(lo, scale)-rhs <= F(hi, scale)-rhs <= center+radius,
                f"finite profile at rank {r}")
    require(violating == [50, 51, 52], "book violation interval")
    print(f"PASS  all {n} spectral sums: strict violations exactly at ranks "
          f"{min(violating)} through {max(violating)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="change -3b^2 to -2b^2 in the transition discriminant")
    args = parser.parse_args()
    try:
        algebra(args.mutate)
        line_models()
        finite_book()
    except ArithmeticError as error:
        print(f"FAIL  {error}")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
