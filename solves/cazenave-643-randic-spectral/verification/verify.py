"""Exact finite certificates for the three proofs in CAZENAVE_SEC7_REPORT.md."""
import argparse
from itertools import product


def require(condition, name):
    if not condition:
        raise ValueError(name)


def matrix(edges, laplacian):
    n = 1 + max(max(e) for e in edges)
    a = [[0] * n for _ in range(n)]
    for u, v in edges:
        require(u != v and a[u][v] == 0, "simple graph")
        a[u][v] = a[v][u] = -1 if laplacian else 1
        if laplacian:
            a[u][u] += 1
            a[v][v] += 1
    return a


def multiply(a, b):
    columns = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in columns] for row in a]


def characteristic(a):
    # Faddeev-LeVerrier. Coefficients are returned in descending degree.
    n = len(a)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coefficients = [1]
    for k in range(1, n + 1):
        b = multiply(a, b)
        c, remainder = divmod(-sum(b[i][i] for i in range(n)), k)
        require(remainder == 0, "inexact characteristic coefficient")
        coefficients.append(c)
        for i in range(n):
            b[i][i] += c
    return coefficients


def spectral(name, edges, laplacian, scale, offset, positive, zero):
    a = matrix(edges, laplacian)
    if laplacian:
        a = multiply(a, a)
    shifted = [[scale*x - (offset if i == j else 0) for j, x in enumerate(row)]
               for i, row in enumerate(a)]
    c = characteristic(shifted)
    nz = [x for x in c if x]
    pos = sum(x*y < 0 for x, y in zip(nz, nz[1:]))
    null = next(i for i, x in enumerate(reversed(c)) if x)
    require((pos, null) == (positive, zero), name)
    print(name, pos, null, *c)


def grow_bull(edges, history=""):
    n = max(max(e) for e in edges) + 1
    if n == 7:
        spectral("bull-" + history, edges, True, 1, 19, 1, 0)
        return
    for v in range(n):
        if sum(v in edge for edge in edges) < 3:
            grow_bull(edges + [(v, n)], history + str(v))


def radical_sign(a, b, d):
    # Exact sign of a + b sqrt(d), d positive.
    if a*b >= 0:
        return (a+b > 0) - (a+b < 0)
    diff = a*a - b*b*d
    return ((diff > 0) - (diff < 0)) * (1 if a > 0 else -1)


def barbell(k, constant):
    # z = R - (constant-1) = (a + 2 sqrt(d))/k.
    d = k*(k-1)
    a = k*(k-2-(constant-1)) + 1
    linear = k*(k-1)
    u = a*a + 4*d - linear*a - linear*k
    v = 4*a - 2*linear
    require(radical_sign(a, 2, d) > 0 and radical_sign(u, v, d) >= 0,
            "barbell-" + str(k))
    print("barbell", k, u, v, d)


def run(mutation):
    path = [(0, 1), (1, 2), (2, 3)]
    claw = [(0, 1), (0, 2), (0, 3)]
    fork = claw + [(1, 4)]
    diamond = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    diamond_tail = diamond + [(2, 4)]
    x = [-4, -4, 7, 3, -2]
    energy = sum((x[u]-x[v])**2 for u, v in diamond_tail)
    norm = sum(t*t for t in x)
    margin = energy**2 - 20*norm**2
    require(margin > 0, "diamond quotient")
    print("diamond-energy", energy, norm, margin)

    # The two fixtures also detect a false additive constant at equality.
    spectral("star-A", claw, False, 1, 0, 1, 2)
    spectral("star-L2", claw, True, 1, 2 if mutation == "ii" else 1, 1, 2)
    spectral("P5-L2", path + [(3, 4)], True, 1, 5, 2, 0)
    spectral("fork-L2", fork, True, 1, 5, 2, 0)
    spectral("P4-A", path, False, 4, 3, 1, 0)
    spectral("P4-L2", path, True, 1, 4, 1, 1)
    spectral("K2-A", [(0, 1)], False, 1, -1, 1, 1)
    spectral("K2-L2", [(0, 1)], True, 1, 5 if mutation == "iii" else 4, 0, 1)

    spectral("double-star", claw + [(1, 4), (1, 5)], True, 1, 20, 1, 0)
    spectral("diamond-tail", diamond_tail, True, 1, 20, 1, 0)
    # Two disjoint diamonds connected by four edges between degree-two corners.
    g11 = diamond + [(u+7, v+7) for u, v in diamond]
    g11 += [(2, 4), (4, 5), (5, 6), (6, 9)]
    spectral("G11", g11, True, 1, 20, 2, 0)
    grow_bull([(0, 1), (0, 2), (1, 2), (0, 3), (1, 4)])
    spectral("two-long-arms", fork + [(2, 5)], True, 1, 18, 1, 0)
    spectral("meeting-arms", fork + [(2, 4)], True, 1, 18, 1, 0)
    spectral("one-long-arm", fork, True, 3, 52, 1, 0)

    # Polynomial identity of degree at most 2 in each variable. Three distinct
    # values in each coordinate are an exact interpolation certificate.
    count = 0
    for m, r, t, s, n in product(range(3), repeat=5):
        total = (2*m-r*r-t*t-s) + (s-n+1) + (n-2-2*t) + (r-t-1)**2
        require(total == 2*(m-r*(t+1)), "energy identity")
        count += 1
    print("energy-identity", count)
    for k in [3, 4, 20, 80, 1000]:
        barbell(k, 2 if mutation == "643" else 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mutate", choices=["ii", "iii", "643"])
    try:
        run(parser.parse_args().mutate)
    except ValueError as error:
        raise SystemExit("REJECT " + str(error))
