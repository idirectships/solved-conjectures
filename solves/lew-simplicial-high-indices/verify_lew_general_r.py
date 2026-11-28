"""Exact checks for the all-dimension (r >= 2) results. Run with python3 and SymPy."""
from math import comb

import sympy as sp

try:
    from verify_lew_high_indices import incidence, subsets
except ImportError:
    from verify import incidence, subsets


def moment(n, r, rank, k):
    return n * k * (1 - 1 / (r + sp.Rational(k, rank)))


def lew(r, k):
    return k * (k - 1) // 2 + r * k


def symbolic_checks():
    n, r, R, k, d, q, c, u = sp.symbols("n r R k d q c u")
    a = r * R + 2*r - 1 - 2*n
    b = R * (r * (2*r - 1) - 2*n*(r - 1))
    delta = k*(k + 2*r - 1)/2 - n*k*((r - 1)*R + k)/(r*R + k)
    assert sp.cancel(2 * (r*R + k) * delta / k - (k**2 + a*k + b)) == 0
    assert sp.expand(b.subs(n, r + 1 + q) - R*(2 - r - 2*q*(r-1))) == 0
    second = r*n*(k - k**2/R) + n*R/(r+1)*((r+1)*k/R)**2
    assert sp.cancel(second - n*k*(r + k/R)) == 0
    assert sp.expand(u**2 + (c**2 - 2*c)*u - c**2*(u-1) - (u-c)**2) == 0
    cone_gap = delta.subs({k: d, R: (n-1)*d/r}, simultaneous=True)
    assert sp.cancel(2*cone_gap.subs(n, r+1+q)/d - (d-1-2*q*(r-1)/r)) == 0
    assert sp.expand((k**2+a*k+b).subs({r: 2, R: (n-1)*(n-2)/2})
                     - (k-n+2)*(k+(n-1)*(n-3))) == 0


def centered_top(kernel, facets, n, r):
    """Compute on distance classes. Relabeling the first facet gives every column."""
    N = len(facets)
    s = r + 1
    base = set(facets[0])
    distances = [s - len(base.intersection(t)) for t in facets]
    count = max(distances) + 1
    indicators = sp.zeros(N, count)
    for i, dist in enumerate(distances):
        indicators[i, dist] = 1
    image = kernel * indicators
    quotient = image[[distances.index(j) for j in range(count)], :]
    assert image == indicators * quotient
    spectrum = sorted(quotient.eigenvals(), reverse=True)
    assert spectrum[0] == s*n
    # Constants have multiplicity one (the swap graph is connected).
    # The invariant subspace contains e_0, hence its translates span the space.
    if N == 1:
        assert spectrum == [s*n]
        return None
    assert spectrum[1] == r*n
    return spectrum[1]


def check_frame_and_cone(n, r, R, d):
    s = r + 1
    faces, facets = subsets(n, r), subsets(n, s)
    B = incidence(faces, facets, True)
    lower = incidence(subsets(n, r-1), faces, True)
    assert lower * B == sp.zeros(lower.rows, B.cols)
    assert B*B.T + lower.T*lower == n*sp.eye(B.rows)
    gram = B.T*B
    assert gram*gram == n*gram and gram.trace() == n*R
    assert gram.trace() - len(facets) == moment(n, r, R, R) == r * comb(n, r + 1)
    kernel = gram.multiply_elementwise(gram)
    abs_incidence = incidence(faces, facets, False)
    assert kernel == r*s*sp.eye(B.cols) + abs_incidence.T*abs_incidence
    for j in range(s, 1, -1):
        smaller = incidence(subsets(n, j-2), subsets(n, j-1), False)
        assert (abs_incidence*abs_incidence.T ==
                (n-2*j+2)*sp.eye(abs_incidence.rows) + smaller.T*smaller)
        abs_incidence = smaller
    top = centered_top(kernel, facets, n, r)

    star = [i for i, t in enumerate(facets) if 0 in t]
    star_gram = gram.extract(star, star)
    assert len(star) == R
    Q = (star_gram - sp.eye(R))/(n-1)
    assert Q == Q.T and Q*Q == Q and Q.trace() == d
    # P = B_star Q B_star^T / n projects onto the star's n-eigenspace.
    cross = gram[star, :]
    x_cone = (cross.T*Q*cross).diagonal()/n
    cone_c = r + sp.Rational(d, R)
    assert list(x_cone) == [cone_c if 0 in t else 0 for t in facets]
    assert moment(n, r, R, d) == n*d-R

    # Explicit projectors onto one boundary, its orthocomplement in E,
    # the full space E, and the cone top eigenspace.
    x_one = kernel[0, :]/s
    full = s*sp.ones(1, len(facets))
    for k, x in [(1, x_one), (R-1, full - x_one), (R, full), (d, x_cone)]:
        assert sum(x) == n*k and min(x) >= 0
        assert x.dot(x) <= n*k*(r + sp.Rational(k, R))
        assert sum(max(u-1, 0) for u in x) <= moment(n, r, R, k)
    return top


def check_case(n, r):
    R, d = comb(n-1, r), comb(n-2, r-1)
    top = check_frame_and_cone(n, r, R, d)
    a = r*R + 2*r - 1 - 2*n
    b = R*(r*(2*r-1) - 2*n*(r-1))
    root = (-a + sp.sqrt(a*a-4*b))/2
    k0 = int(sp.ceiling(root))
    assert 1 <= k0 <= d <= R
    for k in range(1, comb(n, r)+1):
        bound = moment(n, r, R, min(k, R))
        assert (bound <= lew(r, k)) == (k >= k0)
        if k <= R:
            assert (bound < lew(r, k)) == (k > root)
        cone_sum = n*min(k, d) + max(0, min(k, R)-d)
        assert cone_sum-R <= bound
    assert (k0 == d) == (r == 2 or n == r+1 or (r, n) == (3, 5))
    return top, k0, d


if __name__ == "__main__":
    symbolic_checks()
    print("r  n   N   R  centered_top  k0  cone")
    for r in (2, 3, 4):
        for n in range(4, 10):
            if n < r+1:
                print(f"{r}  {n}   inapplicable")
                continue
            top, k0, d = check_case(n, r)
            print(f"{r}  {n} {comb(n,r+1):3} {comb(n-1,r):3} "
                  f"{str(top):>13} {k0:3} {d:5}", flush=True)
    print("All exact checks passed.")
