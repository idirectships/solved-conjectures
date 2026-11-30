#!/usr/bin/env python3
"""Exact certificates for OPEN_NET_REPORT.md. Run with --mutate for the negative control."""

import argparse
import sys
from fractions import Fraction as F
from itertools import product


MAIN_CONSTANT = F(4)


class CertificateError(Exception):
    pass


def check(condition, message):
    if not condition:
        raise CertificateError(message)


def identity(name, degrees, residual):
    """Polynomial identity testing by a full interpolation grid over Q.

    degrees bounds the degree in each variable separately. A polynomial of
    degree <= d in one variable vanishing at d+1 distinct points is zero.
    Apply this successively in all variables. The proof uses no random points.
    """
    grid = (range(-1, degree) for degree in degrees)
    for point in product(*grid):
        check(residual(*map(F, point)) == 0, f"{name} at {point}")


def algebra(c):
    # Diagonal and off-diagonal entries of M + Mbar.
    identity("complement diagonal", (1, 1, 1), lambda a, n, d:
             a*d + a*(n-1-d) - ((a*n-1) + (1-a)))
    identity("complement edge", (1, 1), lambda a, e:
             (1-a)*e + (1-a)*(1-e) - (1-a))
    identity("sum of compression gaps", (1, 1, 1, 1), lambda a, n, d, h:
             (d-h) + ((n-1-d) - (a*n-1-h)) - (1-a)*n)
    identity("restricted quadratic form", (2, 1, 1, 1, 1), lambda t, x, v, d, h:
             (d+x)*(t*t+v)-(d*t*t+2*t*v+h*v)
             -(x*t*t-2*v*t+v*(x+d-h)))

    # Quadratic form of rho I - M on t*1 + w, divided by n.
    identity("completed square", (2, 1, 2, 2), lambda x, g, v, t:
             x*(x*t*t - 2*v*t + v*(x+g))
             - ((x*t-v)**2 + v*(x*(x+g)-v)))

    def sos(x, y, k, g, v):
        total = x+y
        det_g = x*(x+g)-v
        det_comp = y*(y+k-g)-v
        return (x*y*(total*(total+k)-c*v)
                - total*(y*det_g+x*det_comp) - v*(x-y)**2)

    identity("universal determinant certificate", (3, 3, 1, 1, 1), sos)
    # If p=0 then V=x(x+g). Compute (rho I-M)(w+(x+g)*1)
    # coordinatewise and compare with the claimed eigenvector equation.
    identity("kernel equation", (2, 1, 1, 1, 1), lambda x, g, d, w, mw:
             (d+x)*w-mw+(x+g)*(x-w)
             - (x*(x+g)+(d-g)*w-mw))
    # Express the same criterion in degrees with M=D-(1-alpha)L.
    identity("local equality equation", (1, 2, 1, 1, 1, 1), lambda d, w, b, l, n, v:
             (d+w)*w-b*l-v-(d-b*n/2)*w
             - (w*w-v-b*(l-n*w/2)))
    identity("equal determinants force equal gaps", (2, 1, 1, 1), lambda x, g, k, v:
             (x*(x+g)-v) - (x*(x+k-g)-v) - x*(2*g-k))
    identity("restricted characteristic polynomial", (2, 2, 1, 2), lambda z, d, k, t:
             ((d+z)-d)*((d+z)-(d-k/2))-t*t - (z*(z+k/2)-t*t))
    identity("quadratic root and radical bound", (2, 2, 1), lambda s, k, v:
             (2*s+k)**2-(k*k+16*v)-4*(s*(s+k)-4*v))
    identity("common root gives equality", (2, 1), lambda x, k:
             (2*x)*(2*x+k)-c*x*(x+k/2))
    identity("two distinct parameters", (1, 1, 1, 1), lambda a, b, u, v:
             (u-(1-a)*v)-(u-(1-b)*v)-(a-b)*v)

    # Persistent case, for a signed centered degree w=+h or -h.
    identity("balanced degree classes", (1, 1, 1), lambda h, a, b:
             a*h+b*(-h)-(a-b)*h)
    identity("cross-degree condition", (1, 1, 1), lambda h, j, n:
             j*(h-(-h))-n*h/2-h*(4*j-n)/2)

    # Singleton construction. q=p+r, p>=0, r>=1. Polynomials below
    # have individual degrees at most two in p,r and one in alpha.
    for high in (False, True):
        def family(p, r, a):
            q = p+r
            dh, dl = 2*q+8*r+q, 3*q
            mean = (3*dh+dl)/4
            wh, wl = dh-mean, dl-mean
            v = (3*wh**2+wl**2)/4
            w = wh if high else wl
            lw = q*(wh-wl) if high else 3*q*(wl-wh)
            defect = w*w-v-(1-a)*(lw-8*q*w)
            return defect - (-8 if high else 24)*r*(a*q-p)
        identity("singleton degree equation", (2, 2, 1), family)
    # k/2=q+4r < (12q)/2; p>=0, r>=1 makes the gap positive.
    identity("circulant distance margin", (1, 1), lambda p, r:
             6*(p+r)-((p+r)+4*r)-(5*p+r))

    # Variance about the midrange and the comparison with Huang--Lin--Xue.
    # The centered coordinate w has mean zero when this identity is averaged.
    identity("variance range", (2, 2, 2, 2), lambda w, d, lo, hi:
             (hi-lo)**2/4-w*w - ((d-(hi+lo)/2)**2
             + (d+w-lo)*(hi-d-w) + (2*d-hi-lo)*w))
    identity("degree range margin", (1, 1), lambda b, n:
             (n-1)*(1+b) - (b*n+n-2) - (1-b))
    identity("weighted Cauchy inequality", (2, 2), lambda a, b:
             3*(a*a+2*b*b)-(a+2*b)**2-2*(a-b)**2)
    identity("comparison denominator", (2, 2, 3), lambda a, b, n:
             a*a*n*(n-1)**2+2*b*b*n*(n-1)
             -(n-1)**2*(a*a+2*b*b) - (a*a*(n-1)**3+2*b*b*(n-1)))


def graph(n, edges):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        check(i != j and 0 <= i < n and 0 <= j < n, "invalid edge")
        adj[i].add(j)
        adj[j].add(i)
    return adj


def complement(adj):
    vertices = set(range(len(adj)))
    return [vertices - row - {i} for i, row in enumerate(adj)]


def connected(adj):
    seen = {0}
    todo = [0]
    while todo:
        for j in adj[todo.pop()] - seen:
            seen.add(j)
            todo.append(j)
    return len(seen) == len(adj)


def centered_degrees(adj):
    degrees = list(map(len, adj))
    mean = F(sum(degrees), len(adj))
    w = [d-mean for d in degrees]
    return mean, w, sum(x*x for x in w)/len(adj)


ALPHAS = (F(0), F(1, 4), F(1, 2), F(5, 8), F(1))


def spectral_polynomial(adj, alpha):
    """Return the coefficients of det((mean + z)I - Q), Q the equitable quotient.

    The class-constant subspace contains the all-ones vector. Projection of
    a nonnegative Perron vector onto it is nonzero, even for a diagonal M.
    Thus the larger quotient root is the spectral radius minus the mean.
    """
    degrees = sorted(set(map(len, adj)))
    check(len(degrees) == 2, "expected two degree classes")
    quotient = {}
    for neighbors in adj:
        degree = len(neighbors)
        row = tuple((1-alpha)*sum(len(adj[j]) == target for j in neighbors)
                    + (alpha*degree if degree == target else 0)
                    for target in degrees)
        check(quotient.setdefault(degree, row) == row, "partition is not equitable")
    (a, b), (c, d) = (quotient[degree] for degree in degrees)
    mean, _, _ = centered_degrees(adj)
    return 2*mean-a-d, (mean-a)*(mean-d)-b*c


def full_characteristic_polynomial(adj, alpha):
    """Compute det(tI - qM) by integer traces and Newton identities (alpha=p/q)."""
    n = len(adj)
    p, q = alpha.numerator, alpha.denominator
    degrees = list(map(len, adj))
    classes = [[i for i, degree in enumerate(degrees) if degree == value]
               for value in sorted(set(degrees))]
    # For these cyclic constructions (reflection for P4), this permutation
    # makes each class a single orbit. Check it against the actual edges.
    shift = dict(pair for cell in classes for pair in zip(cell, cell[1:] + cell[:1]))
    check(all({shift[j] for j in row} == adj[shift[i]] for i, row in enumerate(adj)),
          "class rotation does not preserve edges")
    traces = [0]*(n+1)
    for cell in classes:
        start = cell[0]
        column = [0]*n
        column[start] = 1
        for k in range(1, n+1):
            column = [p*degrees[i]*column[i] + (q-p)*sum(column[j] for j in row)
                      for i, row in enumerate(adj)]
            traces[k] += len(cell)*column[start]
    coefficients = [1]
    for k in range(1, n+1):
        numerator = -sum(coefficients[k-j]*traces[j] for j in range(1, k+1))
        coefficient, remainder = divmod(numerator, k)
        check(remainder == 0, "nonintegral characteristic coefficient")
        coefficients.append(coefficient)
    return coefficients


def verify_full_factor(adj, alpha, linear, constant):
    # Convert the centered quotient polynomial to the same variable t=q*rho.
    mean, _, _ = centered_degrees(adj)
    q = alpha.denominator
    first = q*(linear-2*mean)
    second = q*q*(mean*mean-linear*mean+constant)
    coefficients = full_characteristic_polynomial(adj, alpha)
    for i in range(len(coefficients)-2):
        coefficients[i+1] -= coefficients[i]*first
        coefficients[i+2] -= coefficients[i]*second
    check(coefficients[-2:] == [0, 0], "spectral quadratic does not divide full polynomial")


def verify_spectra(adj, alpha, coefficient):
    _, _, variance = centered_degrees(adj)
    k = (1-alpha)*len(adj)
    for member in (adj, complement(adj)):
        linear, constant = spectral_polynomial(member, alpha)
        verify_full_factor(member, alpha, linear, constant)
        check((linear, constant) == (k/2, -variance), "wrong spectral polynomial")
    # The two excesses equal the larger root z, so S(S+K)=4(z^2+Kz/2).
    lhs = -4*constant
    check(lhs == coefficient*variance, f"spectral sharpness failed at alpha={alpha}")


def sharpness_witness(c):
    adj = graph(4, [(0, 1), (1, 2), (2, 3)])
    a = F(5, 8)
    radii = []
    for g in (adj, complement(adj)):
        # Positive vector, so its eigenvalue attains the maximum row sum
        # after diagonal similarity. Compute the eigenvalue from the edges.
        u = [2*len(row)-1 for row in g]
        check(min(u) > 0, "P4 positivity")
        ratios = [(a*len(row)*u[i]+(1-a)*sum(u[j] for j in row))/u[i]
                  for i, row in enumerate(g)]
        check(len(set(ratios)) == 1, "P4 Perron equations")
        radii.append(ratios[0])
    n = len(adj)
    _, _, v = centered_degrees(adj)
    s = sum(radii)-(n-1)
    lhs = s*(s+(1-a)*n)
    check(v > 0, "nonregular sharpness witness")
    check(lhs >= c*v, f"P4 violates mutated bound: {lhs} < {c*v}")
    check(lhs == c*v, f"P4 sharpness failed: {lhs} != {c*v}")
    for alpha in ALPHAS:
        verify_spectra(adj, alpha, c)
    return radii, s, v


def equality_set(adj):
    """Solve all rational affine equality equations, including alpha=1."""
    _, w, v = centered_degrees(adj)
    n = len(adj)
    candidate = None
    for i, row in enumerate(adj):
        u = w[i]**2-v
        b = sum(w[i]-w[j] for j in row)-n*w[i]/2
        if not b:
            if u:
                return "empty"
            continue
        root = 1-u/b
        if not 0 <= root <= 1 or (candidate is not None and root != candidate):
            return "empty"
        candidate = root
    return "all" if candidate is None else candidate


def split_example(size, cross_degree):
    # A clique and an independent set of the same size, with a cyclic cut.
    edges = [(i, j) for i in range(size) for j in range(i)]
    edges += [(i, size+(i+j) % size) for i in range(size) for j in range(cross_degree)]
    return graph(2*size, edges)


def singleton_example(p, q):
    r = q-p
    high, low = 12*q, 4*q
    edges = [(i, (i+j) % high) for i in range(high) for j in range(1, q+4*r+1)]
    edges += [(i, high+(i+j) % low) for i in range(high) for j in range(q)]
    return graph(high+low, edges)


def constructions():
    def verify_pair(adj, expected):
        for g in (adj, complement(adj)):
            check(connected(g), "disconnected construction")
            check(equality_set(g) == expected, f"wrong equality set, expected {expected}")
        if expected != "empty":
            for alpha in ALPHAS if expected == "all" else (expected,):
                verify_spectra(adj, alpha, MAIN_CONSTANT)

    verify_pair(graph(5, [(i, i+1) for i in range(4)]), "empty")
    verify_pair(split_example(4, 1), F(1))
    for j in range(1, 5):
        verify_pair(split_example(2*j, j), "all")
    for q in range(1, 9):
        for p in range(q):
            verify_pair(singleton_example(p, q), F(p, q))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true", help="increase the sharp coefficient by 1/1024")
    args = parser.parse_args()
    c = MAIN_CONSTANT + (F(1, 1024) if args.mutate else 0)
    try:
        radii, s, v = sharpness_witness(c)
        algebra(c)
        constructions()
    except CertificateError as exc:
        print(f"FAIL {exc}", file=sys.stderr)
        return 1
    print(f"PASS coefficient {c}; P4 radii {radii[0]}, {radii[1]}; excess {s}; variance {v}")
    print("PASS exact characteristic polynomials for graph and complement: P4 at 0, 1/4, 1/2, 5/8, 1")
    print("PASS split families and rational singletons for 1 <= q <= 8")
    print("PASS universal polynomial identities and equality-family certificates")
    return 0


if __name__ == "__main__":
    sys.exit(main())
