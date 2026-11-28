"""Exact checks for LEW_HIGH_INDICES.md. Run with python3 and SymPy."""
from collections import deque
from itertools import combinations
from math import comb

import sympy as s


def subsets(n, j):
    return list(combinations(range(n), j))


def incidence(lower, upper, oriented):
    index = {face: i for i, face in enumerate(lower)}
    matrix = s.zeros(len(lower), len(upper))
    for col, face in enumerate(upper):
        for j in range(len(face)):
            matrix[index[face[:j] + face[j + 1:]], col] = (-1)**j if oriented else 1
    return matrix


def frame_checks(n):
    edges, triples = subsets(n, 2), subsets(n, 3)
    b = incidence(edges, triples, True)
    d = incidence(subsets(n, 1), edges, True)
    r, count = comb(n - 1, 2), len(triples)
    w = b * b.T / n
    assert d * b == s.zeros(n, count)
    assert b * b.T + d.T * d == n * s.eye(len(edges))
    assert w * w == w and w.T == w and w.trace() == r
    assert 3 * count == n * r
    star_cols = [i for i, t in enumerate(triples) if 0 in t]
    star = b[:, star_cols]
    base_edges = [e for e in edges if 0 not in e]
    link = incidence([(v,) for v in range(1,n)], base_edges, True)
    assert star.T*star == s.eye(r) + link.T*link
    assert link*link.T == (n-1)*s.eye(n-1) - s.ones(n-1)
    gram = b.T * b
    kernel = gram.multiply_elementwise(gram)
    for j in range(4):
        faces = subsets(n, j)
        u = s.Matrix([[int(set(a) <= set(t)) for a in faces] for t in triples])
        a = 9 + (3-j)*(n-3) - j*(4-j)
        assert a == (3*n, 2*n, n+2, 6)[j]
        if j == 0:
            assert kernel * u == a * u
        else:
            inclusion = incidence(smaller, faces, False)
            assert kernel*u == a*u + (4-j)*previous*inclusion
            assert u*inclusion.T == (4-j)*previous
        previous, smaller = u, faces
    # A rational, non-orthonormal cycle basis and a reproducible change of basis.
    basis = b[:, [i for i,t in enumerate(triples) if 0 in t]]
    mix = s.eye(r)
    for i in range(r-1):
        mix[i+1, i] = (i % 3) + 1
    mixed = basis * mix
    for k in sorted({1, n-2, max(1, r-1), r}):
        cols = mixed[:, :k]
        p = cols*(cols.T*cols).inv()*cols.T
        x = (b.T*p*b).diagonal()
        z = p - s.Rational(k, r)*w
        assert p*p == p and w*p == p and p.trace() == k
        assert (z*z).trace() == k - s.Rational(k*k, r)
        assert sum(x) == n*k and min(x) >= 0
        centered = x.T - s.ones(count, 1)*s.Rational(3*k, r)
        norm_sq = centered.dot(centered)
        assert sum(centered) == 0
        a_star_y = b*s.diag(*centered)*b.T
        assert (z*a_star_y).trace() == norm_sq
        rayleigh = centered.dot(kernel*centered)
        assert (a_star_y*a_star_y).trace() == rayleigh
        assert norm_sq**2 <= (z*z).trace()*rayleigh
        assert rayleigh <= 2*n*norm_sq
        c = 2 + s.Rational(k, r)
        assert sum(y*y for y in x) <= n*k*c
        for y in x:
            majorant = y*y/c**2 + (1-2/c)*y
            assert majorant >= max(y-1, 0)
        assert sum(max(y-1, 0) for y in x) <= n*k*(1-1/c)
    apex = w[:, [i for i,e in enumerate(edges) if 0 in e][:-1]]
    p = apex*(apex.T*apex).inv()*apex.T
    c = 2 + s.Rational(n-2, r)
    assert list((b.T*p*b).diagonal()) == [c if 0 in t else 0 for t in triples]


def orbit_representatives(n, triples):
    # Generate S_n by adjacent swaps. Two lookup tables permute a bit mask.
    length = len(triples)
    split = length // 2
    def table(bits):
        data = [0]
        for bit in bits:
            data += [x | (1 << bit) for x in data]
        return data
    maps = []
    for i in range(n-1):
        perm = list(range(n))
        perm[i], perm[i+1] = perm[i+1], perm[i]
        bits = [triples.index(tuple(sorted(perm[v] for v in t))) for t in triples]
        maps.append((table(bits[:split]), table(bits[split:])))
    seen = bytearray(1 << length)
    low = (1 << split) - 1
    for mask in range(len(seen)):
        if seen[mask]:
            continue
        orbit = deque([mask])
        seen[mask] = 1
        size = 0
        while orbit:
            x = orbit.popleft()
            size += 1
            for left, right in maps:
                y = left[x & low] | right[x >> split]
                if not seen[y]:
                    orbit.append(y)
                    seen[y] = 1
        yield mask, size


def exhaustive(n):
    triples, edges = subsets(n, 3), subsets(n, 2)
    b = incidence(edges, triples, True)
    r = comb(n-1, 2)
    basis = b[:, [i for i,t in enumerate(triples) if 0 in t]]
    coord = b[[i for i,e in enumerate(edges) if 0 not in e], :]
    assert basis*coord == b
    metric = basis.T*basis
    eps = s.Rational(1, 10**12)
    labeled = orbits = equalities = 0
    for mask, size in orbit_representatives(n, triples):
        labeled += size
        orbits += 1
        cols = [i for i in range(len(triples)) if mask & (1 << i)]
        a = coord[:, cols]
        poly = (a*a.T*metric).charpoly().as_poly()
        intervals = sorted([pair for pair,mult in poly.intervals(eps=eps)
                            for _ in range(mult)], reverse=True)
        assert len(intervals) == r
        upper = lower = 0
        is_star = any(cols == [i for i,t in enumerate(triples) if v in t]
                      for v in range(n))
        for k in range(1, len(edges)+1):
            if k <= r:
                lo, hi = intervals[k-1]
                lower += lo
                upper += hi
                bound = n*k*(1 - 1/(2 + s.Rational(k,r)))
                assert upper <= len(cols) + bound
            if k >= n-2:
                rhs = len(cols) + k*(k+3)//2
                if k == n-2 and is_star:
                    assert lower == upper == rhs
                    equalities += size
                else:
                    assert upper < rhs
    assert labeled == 1 << len(triples)
    assert equalities == (1 if n == 3 else n)
    return orbits, labeled, equalities


def algebra_and_obstruction():
    n,k,c,y = s.symbols('n k c y')
    r = (n-1)*(n-2)/2
    assert s.expand((k+3)*(2*r+k) - 2*n*(r+k)
                    - (k-n+2)*(k+(n-1)*(n-3))) == 0
    assert s.expand(y*y + (c*c-2*c)*y - c*c*(y-1) - (y-c)**2) == 0
    old = [(0,1,2),(0,1,3),(0,2,4),(1,2,4)]
    new = old + [(0,2,5),(1,2,5)]
    x = s.symbols('x')
    cubic = x**3-8*x**2+18*x-10
    for facets, expected in [(old,(x-4)*cubic),
                             (new,(x-5)*(x-3)**2*(x-1)*(x**2-6*x+4))]:
        b = incidence(subsets(6,2), facets, True)
        assert (b.T*b).charpoly(x).as_expr().expand() == expected.expand()
        degrees = [sum(v in t for t in facets) for v in range(6)]
        assert [v for v,d in enumerate(degrees) if d>=3] == [0,1,2]
    assert s.Poly(cubic,x).count_roots(-s.oo,s.Rational(4,5)) == 0
    assert s.Poly(cubic,x).count_roots(s.Rational(4,5),1) == 1
    assert s.Rational(11,5)**2 < 5


if __name__ == '__main__':
    algebra_and_obstruction()
    for n in range(3,9):
        frame_checks(n)
    print('Exact scalar, fringe, frame, inclusion-space, moment and projector checks passed.', flush=True)
    for n in range(3,7):
        orbits, labeled, equalities = exhaustive(n)
        print(f'n={n}: {orbits} orbits, {labeled} labeled families, {equalities} endpoint equalities', flush=True)
