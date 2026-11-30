#!/usr/bin/env python3
"""Exact certificates for the distance-Laplacian rank profile. Standard library only."""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
from math import comb


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def path_edges(n):
    return [(i, i + 1) for i in range(n - 1)]


def distances(n, edges):
    adjacent = [[] for _ in range(n)]
    for i, j in edges:
        adjacent[i].append(j)
        adjacent[j].append(i)
    result = []
    for i in range(n):
        row = [-1] * n
        row[i] = 0
        queue = deque([i])
        while queue:
            u = queue.popleft()
            for v in adjacent[u]:
                if row[v] == -1:
                    row[v] = row[u] + 1
                    queue.append(v)
        if -1 in row:
            return None
        result.append(row)
    return result


def distance_laplacian(d):
    return [[sum(row) if i == j else -w for j, w in enumerate(row)]
            for i, row in enumerate(d)]


def characteristic(matrix):
    """Faddeev–LeVerrier over the integers, coefficients in descending order."""
    n = len(matrix)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients = [1]
    for k in range(1, n + 1):
        columns = list(zip(*b))
        b = [[sum(x * y for x, y in zip(row, col)) for col in columns]
             for row in matrix]
        c, remainder = divmod(-sum(b[i][i] for i in range(n)), k)
        check(remainder == 0, "nonintegral characteristic coefficient")
        coefficients.append(c)
        for i in range(n):
            b[i][i] += c
    check(all(x == 0 for row in b for x in row), "Cayley–Hamilton residual")
    return coefficients


def spectral_boxes(matrix, scale=128):
    """Dyadic boxes. Descartes counts strictly positive roots exactly for real-rooted p."""
    p = characteristic(matrix)
    n = len(matrix)
    # Coefficients in ascending order for scale^n p(x/scale).
    a = [c * scale**(n - i) for i, c in enumerate(reversed(p))]
    upper = scale * max(sum(abs(x) for x in row) for row in matrix)
    cache = {}

    def above(t):
        if t not in cache:
            # Taylor shift in place: after triangular synthetic divisions,
            # b[j] is the coefficient of x^j at the new origin t.
            b = a.copy()
            for start in range(n):
                for j in range(n - 1, start - 1, -1):
                    b[j] += t * b[j + 1]
            signs = [v > 0 for v in b if v]
            cache[t] = sum(x != y for x, y in zip(signs, signs[1:]))
        return cache[t]

    result = []
    for rank in range(1, n + 1):
        lo, hi = -1, upper
        while hi - lo > 1:
            mid = (hi + lo) // 2
            if above(mid) >= rank:
                lo = mid
            else:
                hi = mid
        result.append((Fraction(lo, scale), Fraction(hi, scale)))
    return result


def profile12(n, r):
    """12 n^3 F(r/n)."""
    return (n - r) * (r*r + 4*n*r - 2*n*n)


def diagonal12(n, r, parity):
    """12 times the proposed exact path diagonal sum, extended polynomially."""
    return 6*n*n*r - 3*n*r*r + r**3 - 4*r - 3*parity*(n-r)


def symbolic_certificates():
    # For each parity both sides of every identity have degree <= 3 in
    # each indeterminate. A 4-by-4 integer grid is an exact identity test.
    for n, q, parity in product(range(4), range(4), range(2)):
        r = 2*q + parity
        h = diagonal12(n, r, parity)
        next_h = diagonal12(n, r+1, 1-parity)
        # The next vertex is q steps in from an end.
        twice_transmission = q*(q+1) + (n-q-1)*(n-q)
        check(next_h-h == 6*twice_transmission, "parity recurrence")
        w12 = 2*(n**3-n)
        binomial12 = 2*r*(r+1)*(r+2)
        error12 = -6*r*r - 8*r + 2*n - 3*parity*(n-r)
        check(h-w12-binomial12 == profile12(n, r)+error12, "excess polynomial")
    # Certify the error inequalities under 0 <= r <= n, n >= 1.
    # With p in {0,1}, each displayed decomposition is nonnegative.
    for r, b, p in product(range(4), range(4), range(2)):
        n = r+b
        e = -6*r*r - 8*r + 2*n - 3*p*b
        check(e+6*n*(n+1) == 6*b*(n+r) + (8-3*p)*b, "lower error")
        check(6*n*n-e-6*n*(n-1) == 6*r*r+8*r+4*n+3*p*b, "upper error")
    # Symbolic statements at the critical root and the unique maximizer.
    # Represent a+b*sqrt(d) by the integer pair (a,b).
    def polynomial_at(coefficients, x, d):
        u, v = 0, 0
        for c in coefficients:
            u, v = u*x[0] + d*v*x[1] + c, u*x[1] + v*x[0]
        return u, v

    check(polynomial_at([1, 4, -2], (-2, 1), 6) == (0, 0), "transition")
    check(polynomial_at([1, 2, -2], (-1, 1), 3) == (0, 0), "maximizer")
    check(polynomial_at([-1, -3, 6, -2], (-1, 1), 3) == (-10, 6), "maximum")
    check(profile12(2, 1) == 1, "half rank")
    check(2**2 < 6 and 4*6 < 5**2, "root separation for the rank-count bound")
    # Attaching the j-th central leaf. Test the formal polynomial identity,
    # including grid values outside the graph domain for interpolation.
    for m, j in product(range(4), repeat=2):
        core = 2*m+1
        path_gain2 = (core+j)*(core+j-1)
        broom_gain = m*(m+1)+core+2*(j-1)
        check(path_gain2-2*broom_gain ==
              2*m*m+(j-1)*(2*core+j-4), "sharp error example")
        check(profile12(m, m-1) == 3*m*m-6*m+1, "endpoint profile")
    print("PASS  polynomial identities for both parities, error bounds and sharp constants")


def cut_certificates():
    # Two vertex signs exhaust all entries of every path cut in every dimension.
    for s, t in product((-1, 1), repeat=2):
        check(2*int(s != t) == 1-s*t, "cut factor")
    for n in range(2, 31):
        d = distances(n, path_edges(n))
        for i, j in combinations(range(n), 2):
            separated = sum((i < cut) != (j < cut) for cut in range(1, n))
            check(separated == d[i][j], "cut count")
        running = 0
        for r, value in enumerate(sorted(map(sum, d), reverse=True), 1):
            running += value
            check(12*running == diagonal12(n, r, r % 2), "path diagonal from BFS")
    print("PASS  cut factors and path diagonal sums reconstructed from distances")


def check_graph(d):
    n = len(d)
    defect = n - 1 - max(map(max, d))
    transmissions = sorted(map(sum, d), reverse=True)
    w = sum(transmissions) // 2
    boxes = spectral_boxes(distance_laplacian(d))
    lo = hi = h = 0
    for r, ((left, right), value) in enumerate(zip(boxes, transmissions), 1):
        lo += left
        hi += right
        h += value
        target = w + comb(r+2, 3)
        center = Fraction(profile12(n, r), 12)
        radius = (defect+1)*n*n
        check(center-radius <= lo-target and hi-target <= center+radius,
              f"profile enclosure at n={n}, r={r}")
        if defect == 0:
            # Handle equality at full trace without an interval-width loss.
            if r == n:
                check(hi >= h == 2*w >= lo, "path trace")
            else:
                check(lo >= h and hi <= h+comb(n, 2), "path spectral sandwich")
    return boxes


def finite_audit():
    witness = distances(16, path_edges(15) + [(13, 15)])
    t = list(map(sum, witness))
    w = sum(t) // 2
    chosen = [0, 1, 2, 3, 12, 13, 14, 15]
    h = sum(t[i] for i in chosen)
    check((w, h, max(map(max, witness))) == (667, 790, 14), "branching witness")
    boxes = check_graph(witness)
    lo, hi = (sum(b[j] for b in boxes[:8]) for j in (0, 1))
    check(787 < h < lo <= hi, "witness spectrum and coordinate certificate")
    print(f"PASS  branching tree: W={w}, bound=787, diagonal sum={h}, "
          f"direct spectrum gives {lo} < U_8 <= {hi}")

    count = 0
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [edge for j, edge in enumerate(pairs) if mask & (1 << j)]
            d = distances(n, edges)
            if d is not None:
                check_graph(d)
                count += 1
    check(count == 1+4+38+728, "connected labelled graph count")
    for n in (8, 13, 20):
        check_graph(distances(n, path_edges(n)))
        check_graph(distances(n, path_edges(n) + [(0, 2), (1, 3)]))
    for m, leaves in ((2, 0), (3, 1), (4, 3), (5, 4)):
        core = 2*m+1
        n = core+leaves
        d = distances(n, path_edges(core) + [(m, i) for i in range(core, n)])
        w = sum(map(sum, d))//2
        check(max(map(max, d)) == 2*m and comb(n+1, 3)-w >= leaves*m*m,
              "endpoint Wiener deficit")
        boxes = check_graph(d)
        check(sum(lo for lo, _ in boxes[:-1]) < 2*w <= sum(hi for _, hi in boxes[:-1]),
              "full positive spectrum")
    print(f"PASS  exact spectral enclosures at every rank of {count} connected labelled "
          "graphs of orders 2–5, six path/chorded-path instances and four central-leaf trees")


if __name__ == "__main__":
    symbolic_certificates()
    cut_certificates()
    finite_audit()
