"""Exact checks for low-index simplicial Laplacian sums. Run with python3 verify.py."""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations
from math import comb

import sympy as sp


def boundary(faces, ridges=None):
    rows = (sorted({face[:i] + face[i+1:] for face in faces for i in range(len(face))})
            if ridges is None else ridges)
    index = {face: i for i, face in enumerate(rows)}
    b = sp.zeros(len(rows), len(faces))
    for j, face in enumerate(faces):
        for i in range(len(face)):
            b[index[face[:i] + face[i+1:]], j] = (-1)**i
    return b


def faces_of(n, q):
    return list(combinations(range(n), q))


def orbit_reps(n, faces):
    # Adjacent transpositions generate all vertex relabelings. Traverse each
    # orbit of facet masks once and retain its labeled multiplicity.
    index = {f:j for j,f in enumerate(faces)}
    split = len(faces)//2
    mask_low = (1 << split)-1
    moves = []
    for v in range(n-1):
        perm = list(range(n))
        perm[v],perm[v+1] = perm[v+1],perm[v]
        bits = [index[tuple(sorted(perm[x] for x in f))] for f in faces]
        def lookup(part):
            out = [0]
            for j in part:
                out += [x | (1<<j) for x in out]
            return out
        moves.append((lookup(bits[:split]),lookup(bits[split:])))
    seen = bytearray(1<<len(faces))
    for mask in range(len(seen)):
        if seen[mask]:
            continue
        queue = deque([mask])
        seen[mask] = 1
        count = 0
        while queue:
            x = queue.popleft()
            count += 1
            for lo,hi in moves:
                z = lo[x & mask_low] | hi[x >> split]
                if not seen[z]:
                    seen[z] = 1
                    queue.append(z)
        yield mask,count


@lru_cache(None)
def root_bounds(coeffs):
    t = sp.Symbol('t')
    p = sp.Poly.from_list(coeffs, gens=t)
    roots = [ab for ab,mult in p.intervals(eps=sp.Rational(1,10**10))
             for _ in range(mult)]
    assert len(roots) == p.degree()
    return sorted(roots, reverse=True)


def verify_counting_reduction(f, r):
    # Test the minimal-counterexample degree and support conditions directly.
    m = len(f)
    vertex_degrees = Counter(v for face in f for v in face)
    n = len(vertex_degrees)
    if m > 2*(n-r-1) or min(vertex_degrees.values()) < 2:
        return False
    ridges = Counter(e for face in f for e in combinations(face,r))
    deg = [sum(ridges[e]-1 for e in combinations(face,r)) for face in f]
    if min(deg)+max(deg) < m or min(deg) <= m-n+r:
        return False
    root = set(f[deg.index(max(deg))])
    exterior = set(vertex_degrees)-root
    exceptions = [set(t) for t in f if len(set(t)-root) >= 2]
    t = len(exceptions)
    excess = {v: vertex_degrees[v]-2 for v in exterior}
    assert all(len(u-root)==2 for u in exceptions)
    assert sum(excess.values()) == m-1+t-2*len(exterior) <= t-1
    assert t >= 1
    for u in exceptions:
        y, z = u-root
        adjacent = sum(len(u.intersection(s)) == r for s in f)
        assert t+1 == min(deg) == adjacent == 2+excess[y]+excess[z]
    assert min(deg) == max(deg) == len(exterior)
    assert len(exceptions)+1 == len(exterior)
    assert set.union(*(u-root for u in exceptions)) == exterior
    assert m == 2*len(exterior)
    core = set.intersection(*map(set, f))
    assert len(core) == r-1
    edges = {frozenset(set(face)-core) for face in f}
    vertices = set(vertex_degrees)-core
    assert any(edges == {frozenset((x,y)) for x in part for y in vertices-set(part)}
               for part in combinations(vertices, 2))
    assert sum(deg)*2 == m*m
    return True


def ridge_schur_checks():
    # Include a full book, duplicate exterior pairs with different omitted
    # ridge vertices, inactive exterior columns and a partial book.
    for r in range(2,6):
        n = r+4
        ridge = tuple(range(r))
        book = [ridge+(x,) for x in range(r,n)]
        other = [f for f in faces_of(n,r+1) if f not in book]
        for outside in (other,other[::2],other[:1],[]):
            for pages in (book,book[::2],[]):
                old = pages+outside
                if not old:
                    continue
                b = boundary(old)
                h = b.T*b-r*sp.eye(len(old))
                d,t = len(pages),len(outside)
                a = sp.Matrix([1]*d+[0]*t)
                slack = (t+1)*sp.eye(len(old))-h+a*a.T
                # A symmetric matrix has nonnegative spectrum iff all
                # coefficients of det(xI+slack) are nonnegative.
                assert all(c >= 0 for c in (-slack).charpoly().all_coeffs())
                if t:
                    cross = h[:d,d:]
                    adj = h[d:,d:]-sp.eye(t)
                    effective = adj + (cross.T*cross)/(t+1)
                    assert all(effective[i,i]+sum(abs(effective[i,j])
                               for j in range(t) if j!=i) <= t for i in range(t))


def rotation_check():
    c, s, p, q, W, Y, d, m = sp.symbols("c s p q W Y d m", real=True)
    trace = c**2 + 2*c*s*p + s**2*W + Y
    certificate = (s**2*(m-W-Y) + c**2*(m-d+q**2-Y)
                   + c**2*(d-p**2-q**2) + (s-c*p)**2)
    assert sp.expand(certificate - (m+1-trace)
                     - (c**2+s**2-1)*(m+1-Y)) == 0


def examples():
    for r in range(2, 6):
        core = tuple(range(r-1))
        for vertices in range(3, 9):
            # Two adjacent universal vertices, with independent remaining vertices.
            edges = [edge for edge in combinations(range(vertices), 2) if edge[0] < 2]
            b = boundary([core + tuple(x+r-1 for x in edge) for edge in edges])
            m = len(edges)
            intervals = root_bounds(tuple((b.T*b).charpoly().all_coeffs()))
            assert sum(lo for lo, _ in intervals[:2]) == m+2*r+1
            assert sum(hi for _, hi in intervals[:2]) == m+2*r+1
    tetra = faces_of(4, 3)
    b = boundary(tetra)
    assert (b.T*b).eigenvals() == {4: 3, 0: 1}
    # Include unused ridge coordinates and compare the two characteristic polynomials.
    padded = boundary(tetra, faces_of(6, 2))
    variable = sp.Symbol('z')
    assert sp.expand((padded*padded.T).charpoly(variable).as_expr()
                     - variable**(padded.rows-b.rows)*(b*b.T).charpoly(variable).as_expr()) == 0
    octa = [(a,b,c) for a in range(2) for b in range(2,4) for c in range(4,6)]
    for f in (tetra, tetra[:-1], octa, octa[:-1], tetra + [tuple(x+4 for x in t) for t in tetra]):
        ridges = Counter(e for t in f for e in combinations(t, 2))
        assert max(ridges.values()) <= 2
        b = boundary(f)
        roots = root_bounds(tuple((b.T*b).charpoly().all_coeffs()))
        for k in range(1, len(ridges)+3):
            assert sum(hi for _, hi in roots[:k]) <= len(f)+2*k+comb(k,2)


def census(r, n, expected):
    faces = faces_of(n,r+1)
    b = boundary(faces)
    gram = b.T*b
    orbits = labeled = equalities = terminals = surfaces = 0
    for mask, weight in orbit_reps(n, faces):
        orbits += 1
        labeled += weight
        indices = [i for i in range(len(faces)) if mask >> i & 1]
        if not indices:
            assert weight == 1 and mask == 0
            assert gram.extract([], []).charpoly().as_expr() == 1
            continue
        f = [faces[i] for i in indices]
        m = len(f)
        terminals += verify_counting_reduction(f,r)
        ridges = Counter(e for t in f for e in combinations(t,r))
        twice_e = sum(d*(d-1) for d in ridges.values())
        adj = gram.extract(indices,indices) - (r+1)*sp.eye(m)
        assert sum(x*x for x in adj) == twice_e
        surface = r == 2 and max(ridges.values()) <= 2
        surfaces += surface
        if surface:
            assert twice_e <= 3*m
        roots = root_bounds(tuple((adj + (r+1)*sp.eye(m)).charpoly().all_coeffs()))
        assert min(lo for lo,_ in roots) >= 0
        upper = lower = 0
        for k,(lo,hi) in enumerate(roots,1):
            upper += hi
            lower += lo
            target = m-k+comb(k,2)
            bound = target + k*(r+1)
            moment = twice_e*k*(m-k) <= m*target**2
            if 2*m*(k-1) >= twice_e:
                assert moment
            if k <= 2 or moment or surface:
                assert upper <= bound, (r,n,f,k,upper,bound)
            if k == 2 and upper == bound:
                assert lower == bound
                equalities += weight
    assert (orbits,labeled,equalities) == (expected[0],2**len(faces),expected[1])
    print(f"r={r} n={n}: {orbits} orbits, {labeled} labeled, {equalities} sharp;"
          f" {terminals} terminal and {surfaces} surface orbits", flush=True)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so assertions remain active")
    rotation_check()
    examples()
    ridge_schur_checks()
    print("Rotation identity, single-ridge blocks, zero padding, 24 sharp joins and five surface families passed.", flush=True)
    for r,n,classes,sharp in [(2,4,5,4),(2,5,34,110),(2,6,2136,1200),
                               (3,5,6,10),(3,6,156,330),(4,6,7,20),
                               (4,7,1044,770),(5,7,8,35)]:
        census(r,n,(classes,sharp))
    print("All exact checks passed.")
