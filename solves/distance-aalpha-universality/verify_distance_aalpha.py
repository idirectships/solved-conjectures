#!/usr/bin/env python3
"""Exact zero-float certificate for the alpha-parameterised rank transitions of
the distance A_alpha matrix  D_a(G) = a*Tr(G) + (1-a)*D(G),  0 < a < 1.

Normalisation (fixed once, see BLACKBOARD.md section 1):  D_a / a = T + th*D with
th = (1-a)/a, and the Brouwer-type excess is
    E_r(a) = [sum of r largest eigenvalues of D_a]/a - W - C(r+2,3).
At a = 1/2 this is exactly the distance signless Laplacian excess of Paper 18.

Run:  python3 -I -S verify_distance_aalpha.py            -> exit 0 when all checks pass
      python3 -I -S verify_distance_aalpha.py --mutate   -> exit 1 when every corrupted
                                                            claim is rejected
Before any computation the file parses its own source and rejects float or complex
literals, true division, and calls to float/complex/sqrt (and friends).
"""

import ast
import sys

_BANNED_CALLS = {"float", "complex", "sqrt", "cbrt", "eval", "exec", "compile",
                 "__import__", "Decimal"}
_BANNED_MODULES = {"numpy", "scipy", "mpmath", "cmath", "decimal", "sympy", "statistics"}


def gate_source(text, name):
    """Return a list of violations found in the given Python source."""
    problems = []
    tree = ast.parse(text, filename=name)
    for node in ast.walk(tree):
        where = f"{name}:{getattr(node, 'lineno', '?')}"
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            problems.append(f"{where} float/complex literal")
        elif isinstance(node, ast.Div):
            problems.append(f"{where} true division")
        elif isinstance(node, ast.Call):
            f = node.func
            called = f.id if isinstance(f, ast.Name) else (
                f.attr if isinstance(f, ast.Attribute) else None)
            if called in _BANNED_CALLS:
                problems.append(f"{where} call to {called}")
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in _BANNED_MODULES:
                    problems.append(f"{where} import {a.name}")
        elif isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0] in _BANNED_MODULES:
                problems.append(f"{where} import from {node.module}")
    return problems


def self_gate():
    with open(__file__, encoding="utf-8") as handle:
        text = handle.read()
    problems = gate_source(text, "verify_distance_aalpha.py")
    if problems:
        for line in problems:
            print("GATE-FAIL  " + line)
        sys.exit(2)


self_gate()  # runs before anything below is executed

from collections import deque  # noqa: E402
from fractions import Fraction as F  # noqa: E402
from itertools import product  # noqa: E402
from math import comb, isqrt  # noqa: E402


class VerifyError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise VerifyError(message)


MUT = set()  # names of active mutations (only populated by --mutate)


def fdiv(x, y):
    """Exact quotient of two Fractions or ints without the division operator."""
    x, y = F(x), F(y)
    require(y != 0, "division by zero")
    return F(x.numerator * y.denominator, x.denominator * y.numerator)


# ---------------------------------------------------------------------------
# 1. Closed-form algebra
# ---------------------------------------------------------------------------

ALPHAS = [F(1, 10), F(1, 4), F(1, 3), F(1, 2), F(2, 3), F(3, 4), F(9, 10)]


def theta_of(alpha):
    """D_a / a = T + theta*D."""
    if "swap_theta" in MUT:
        return fdiv(alpha, 1 - alpha)
    return fdiv(1 - alpha, alpha)


def big_theta(alpha):
    """Error multiplier max(1,|theta|) of the extended uniform estimate."""
    if "no_theta_growth" in MUT:
        return F(1)
    return max(F(1), abs(theta_of(alpha)))


def profile(a, b, outer_shell):
    """F_b(a); the two cubic branches of Paper 18."""
    if outer_shell:
        return fdiv((b - a) * (a * a + (b + 3) * a + b * b - 3 * b), 12)
    sign = 1 if "flip_branch" in MUT else -1
    return fdiv(sign * (a - b) * (2 * a * a + 2 * a * b - b * b), 12)


def profile_at(a, b):
    return profile(a, b, a <= b)


def discriminant(b):
    return 9 + 18 * b - (2 if "disc" in MUT else 3) * b * b


def quad(a, b):
    """Quadratic factor of the first branch; c(b) is its positive root."""
    return a * a + (b + 3) * a + b * b - 3 * b


def root_enclosure(b, digits=10 ** 6):
    """Rational enclosure (lo, hi) of c(b) = (sqrt(disc) - (3+b))/2 using isqrt only."""
    disc = F(discriminant(b))
    num, den = disc.numerator, disc.denominator
    root_lo = F(isqrt(num * den * digits * digits), den * digits)
    root_hi = root_lo + F(1, den * digits)
    return fdiv(root_lo - (3 + b), 2), fdiv(root_hi - (3 + b), 2)


def certify_root(b):
    lo, hi = root_enclosure(b)
    require(quad(lo, b) < 0 < quad(hi, b),
            f"c(b) is not the root of the first-branch quadratic at b={b}: "
            f"q(lo)={float_free(quad(lo, b))}, q(hi)={float_free(quad(hi, b))}")
    require(0 < lo and hi < b, f"0 < c(b) < b fails at b={b}")
    return lo, hi


def float_free(x):
    return f"{x.numerator}/{x.denominator}"


def algebra():
    grid = [F(i, 3) for i in range(4)]
    for a, b in product(grid, repeat=2):
        w = fdiv(b * b * (3 - b), 12)
        h_first = fdiv(b * a, 2) - fdiv(a * a, 4) + fdiv(a ** 3, 12)
        h_second = 2 * w - fdiv((1 - a) * b * b, 4)
        require(h_first - w - fdiv(a ** 3, 6) == profile(a, b, True),
                "first-branch rank integral")
        require(h_second - w - fdiv(a ** 3, 6) == profile(a, b, False),
                "second-branch rank integral")
        require(discriminant(b) == (b + 3) ** 2 - 4 * (b * b - 3 * b), "discriminant identity")
    for b in (F(1, 7), F(1, 2), F(1)):  # branches agree (both vanish) at a = b
        require(profile(b, b, True) == 0 == profile(b, b, False), "continuity at a=b")
    print("PASS  rank-integral factorisations of both cubic branches, discriminant identity")

    # c(b) enclosures and exact positivity set of F_b
    for b in [F(i, 12) for i in range(1, 13)]:
        lo, hi = certify_root(b)
        for k in range(1, 60):
            a = F(k, 60)
            if abs(a - lo) < F(1, 1000) or a == b:
                continue
            want_positive = lo < a < b
            got = profile_at(a, b)
            require((got > 0) == want_positive and (got != 0),
                    f"sign of F_b(a) wrong at b={b}, a={a}")
    print("PASS  c(b) root enclosures (12 values of b) and sign pattern of F_b: positive exactly on (c(b), b)")

    # the two limits of Paper 18, as radicals, certified by integer minimal polynomials
    lo1, hi1 = certify_root(F(1))
    require((lo1 + 2) ** 2 < 6 < (hi1 + 2) ** 2, "c(1) = sqrt6 - 2")
    x_lo, x_hi = 1 - hi1, 1 - lo1
    require(x_lo * x_lo - 6 * x_lo + 3 > 0 > x_hi * x_hi - 6 * x_hi + 3,
            "fraction 1 - c(1) is the root of x^2 - 6x + 3 (= 3 - sqrt6)")
    half = F(1, 2)
    lo2, hi2 = certify_root(half)
    require((4 * lo2 + 7) ** 2 < 69 < (4 * hi2 + 7) ** 2, "c(1/2) = (sqrt69 - 7)/4")
    y_lo, y_hi = half - hi2, half - lo2
    require(4 * y_lo * y_lo - 18 * y_lo + 3 > 0 > 4 * y_hi * y_hi - 18 * y_hi + 3,
            "fraction 1/2 - c(1/2) is the root of 4x^2 - 18x + 3 (= (9 - sqrt69)/4)")
    print("PASS  limits 3-sqrt6 (b=1) and (9-sqrt69)/4 (b=1/2) via minimal polynomials")


def alpha_algebra():
    """theta(a), the factor 1+theta = 1/a, the alpha = 1/2 recovery, and D_a = a(T+theta D)."""
    for alpha in ALPHAS:
        th = theta_of(alpha)
        require(1 + th == fdiv(1, alpha), f"1+theta != 1/alpha at alpha={alpha}")
        require((th <= 1) == (alpha >= F(1, 2)), f"theta<=1 iff alpha>=1/2 fails at {alpha}")
        require(big_theta(alpha) == max(F(1), fdiv(1 - alpha, alpha)), "big theta")
    require(theta_of(F(1, 2)) == 1 and big_theta(F(1, 2)) == 1, "alpha = 1/2 gives theta = 1")
    # theta must be strictly decreasing in alpha (the swap mutation breaks this and the matrix identity)
    thetas = [theta_of(a) for a in ALPHAS]
    require(all(x > y for x, y in zip(thetas, thetas[1:])), "theta decreasing in alpha")
    # matrix identity on a small connected graph, several alphas
    d = distance_matrix(path_edges(6), 6)
    t = [sum(r) for r in d]
    for alpha in ALPHAS:
        th = theta_of(alpha)
        for i in range(6):
            for j in range(6):
                tr = t[i] if i == j else 0
                direct = alpha * tr + (1 - alpha) * d[i][j]
                require(direct == alpha * ((t[i] if i == j else 0) + th * d[i][j]),
                        f"D_a = a(T + theta D) fails at alpha={alpha}")
    print("PASS  theta(a)=(1-a)/a, 1+theta=1/a, theta<=1 iff a>=1/2, D_a = a(T+theta D) entrywise")


# ---------------------------------------------------------------------------
# 2. Graphs
# ---------------------------------------------------------------------------

def distance_matrix(edges, n):
    nb = [[] for _ in range(n)]
    for i, j in edges:
        nb[i].append(j)
        nb[j].append(i)
    out = []
    for i in range(n):
        row = [-1] * n
        row[i] = 0
        queue = deque([i])
        while queue:
            v = queue.popleft()
            for u in nb[v]:
                if row[u] == -1:
                    row[u] = row[v] + 1
                    queue.append(u)
        require(-1 not in row, "disconnected graph")
        out.append(row)
    return out


def path_edges(n):
    return [(i, i + 1) for i in range(n - 1)]


def book_edges(s, pages):
    """Paper 18: even spine, central book on the middle edge, two page tips joined."""
    n = s + pages
    mid = s // 2
    edges = path_edges(s)
    edges.extend((i, j) for i in (mid - 1, mid) for j in range(s, n))
    edges.append((s, s + 1))
    return edges, n


def comet_edges(s, m):
    """Tree: path on s (odd) vertices with m pendant leaves at its centre vertex."""
    edges = path_edges(s)
    centre = (s - 1) // 2
    edges.extend((centre, s + k) for k in range(m))
    return edges, s + m


def midpoint_radius_sum(d, s):
    """R = sum over off-path vertices of d(v, o), o the midpoint of the path 0..s-1."""
    n = len(d)
    require(all(d[i][j] == abs(i - j) for i in range(s) for j in range(s)),
            "the designated path is not a shortest path")
    total = F(0)
    for v in range(s, n):
        if s % 2 == 1:
            total += d[v][(s - 1) // 2]
        else:
            total += min(d[v][s // 2 - 1], d[v][s // 2]) + F(1, 2)
    return total


# ---------------------------------------------------------------------------
# 3. Exact spectral enclosures (Faddeev-LeVerrier + Descartes, cross-checked by inertia)
# ---------------------------------------------------------------------------

def characteristic(matrix):
    n = len(matrix)
    b = [[int(i == j) for j in range(n)] for i in range(n)]
    coeffs = [1]
    for k in range(1, n + 1):
        columns = list(zip(*b))
        b = [[sum(x * y for x, y in zip(row, col)) for col in columns] for row in matrix]
        c, rem = divmod(-sum(b[i][i] for i in range(n)), k)
        require(rem == 0, "nonintegral characteristic coefficient")
        coeffs.append(c)
        for i in range(n):
            b[i][i] += c
    require(all(x == 0 for row in b for x in row), "Cayley-Hamilton identity")
    return coeffs


class Quotient:
    """Twin reduction of an integer symmetric matrix A with a spectral enclosure engine."""

    def __init__(self, a, cells):
        self.a = a
        self.cells = cells
        self.sizes = [len(c) for c in cells]
        n = len(a)
        self.fixed = []  # exact eigenvalues from twin differences
        rows = []
        for cell in cells:
            rep = cell[0]
            row = [sum(a[rep][j] for j in group) for group in cells]
            rows.append(row)
            for k in cell[1:]:
                require(row == [sum(a[k][j] for j in group) for group in cells],
                        "cell-constant subspace")
                v = a[k][k] - a[k][rep]
                require(all(a[i][k] - a[i][rep] == v * ((i == k) - (i == rep)) for i in range(n)),
                        "twin-difference eigenvector")
                self.fixed.append(v)
        self.q = rows
        self.gram = [[self.sizes[i] * rows[i][j] for j in range(len(cells))]
                     for i in range(len(cells))]
        require(all(self.gram[i][j] == self.gram[j][i]
                    for i in range(len(cells)) for j in range(len(cells))), "symmetric pencil")
        self.poly = characteristic(rows)
        self._counts = {}

    def above(self, t, scale):
        """Number of quotient eigenvalues strictly above t/scale (real-rooted: Descartes exact)."""
        key = (t, scale)
        if key not in self._counts:
            n = len(self.q)
            coeff = [c * scale ** (n - j) for j, c in enumerate(reversed(self.poly))]
            for start in range(n):
                for j in range(n - 1, start - 1, -1):
                    coeff[j] += t * coeff[j + 1]
            signs = [c > 0 for c in coeff if c]
            self._counts[key] = sum(x != y for x, y in zip(signs, signs[1:]))
        return self._counts[key]

    def inertia_above(self, t, scale):
        """Independent count via Sylvester inertia of (scale*G - t*N); None on a zero pivot."""
        m = len(self.q)
        mat = [[F(scale * self.gram[i][j] - (t if i == j else 0) * self.sizes[i])
                for j in range(m)] for i in range(m)]
        positives = 0
        for k in range(m):
            pivot = mat[k][k]
            if pivot == 0:
                return None
            positives += pivot > 0
            for i in range(k + 1, m):
                if mat[i][k] != 0:
                    factor = fdiv(mat[i][k], pivot)
                    for j in range(k + 1, m):
                        mat[i][j] -= factor * mat[k][j]
        return positives + 0  # twin eigenvalues are handled separately

    def boxes(self, scale):
        """Integer enclosures (lo, hi] in units 1/scale for all n eigenvalues, sorted descending."""
        bound = scale * max(sum(abs(v) for v in row) for row in self.a) + 1
        result = [(v * scale, v * scale) for v in self.fixed]
        for r in range(1, len(self.q) + 1):
            lo, hi = -bound, bound
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if self.above(mid, scale) >= r:
                    lo = mid
                else:
                    hi = mid
            result.append((lo, hi))
        result.sort(key=lambda box: (box[1], box[0]), reverse=True)
        return result


def is_twin(d, u, v):
    return all(d[u][k] == d[v][k] for k in range(len(d)) if k not in (u, v))


def twin_cells(d):
    """Partition into twin classes: same distances to all outside vertices, constant mutual distance."""
    cells = []
    for v in range(len(d)):
        for cell in cells:
            if all(is_twin(d, u, v) for u in cell):
                cell.append(v)
                break
        else:
            cells.append([v])
    for cell in cells:
        if len(cell) > 1:
            require(len({d[x][y] for x in cell for y in cell if x != y}) == 1,
                    "twin class with non-constant mutual distance")
    return cells


class Witness:
    def __init__(self, name, edges, n, path_len, is_tree):
        self.name = name
        self.n = n
        self.s = path_len
        self.d = distance_matrix(edges, n)
        self.t = [sum(r) for r in self.d]
        self.w = sum(self.t) // 2
        require(len(edges) == n - 1 or not is_tree, "claimed tree is not a tree")
        self.is_tree = is_tree
        self.r_sum = midpoint_radius_sum(self.d, path_len)
        self.cells = twin_cells(self.d)
        self._spec = {}

    def matrix(self, alpha):
        p, q = alpha.numerator, alpha.denominator
        return [[(p * self.t[i] if i == j else (q - p) * self.d[i][j]) for j in range(self.n)]
                for i in range(self.n)]

    def spectrum(self, alpha, scale=64):
        key = (alpha, scale)
        if key not in self._spec:
            quo = Quotient(self.matrix(alpha), self.cells)
            boxes = quo.boxes(scale)
            require(len(boxes) == self.n, "spectral dimension")
            self._spec[key] = (quo, boxes)
        return self._spec[key]

    def analyse(self, alpha, scale=64):
        """Per-rank enclosures of E_r(alpha); returns violating ranks and error-bound check."""
        p = alpha.numerator
        quo, boxes = self.spectrum(alpha, scale)
        lower = sorted((lo for lo, _ in boxes), reverse=True)
        upper = sorted((hi for _, hi in boxes), reverse=True)
        total = 2 * self.w * p * scale
        require(sum(lower) <= total <= sum(upper), "trace enclosure")
        lo = hi = 0
        violating, rows = [], []
        for r, (low, high) in enumerate(zip(lower, upper), 1):
            lo += low
            hi += high
            rhs = (self.w + comb(r + 2, 3)) * p * scale
            if lo > rhs:
                violating.append(r)
            else:
                require(hi <= rhs, f"unresolved sign at rank {r} ({self.name}, alpha={alpha})")
            rows.append((r, F(lo, p * scale) - (self.w + comb(r + 2, 3)),
                         F(hi, p * scale) - (self.w + comb(r + 2, 3))))
        return violating, rows


def error_bound(alpha, n, r_sum):
    return big_theta(alpha) * (n * n + (n - 1) * r_sum)


def check_profile_estimate(wit, alpha, rows):
    """Extended Theorem: |E_r - n^3 F_b(r/n)| <= Theta (n^2 + (n-1) R), all ranks."""
    n, b = wit.n, F(wit.s, wit.n)
    bound = error_bound(alpha, n, wit.r_sum)
    worst = F(0)
    for r, e_lo, e_hi in rows:
        centre = n ** 3 * profile_at(F(r, n), b)
        require(centre - bound <= e_lo and e_hi <= centre + bound,
                f"profile estimate fails: {wit.name}, alpha={alpha}, rank {r}")
        worst = max(worst, abs(e_lo - centre), abs(e_hi - centre))
    return worst, bound


def interval(ranks):
    return None if not ranks else (ranks[0], ranks[-1])


def crosscheck_counts(wit, alpha, scale=64):
    """Descartes counts must equal Sylvester-inertia counts at sample points."""
    quo, boxes = wit.spectrum(alpha, scale)
    pts = sorted({boxes[i][0] + 1 for i in (3, len(boxes) // 3, len(boxes) // 2, len(boxes) - 5)})
    agree = 0
    for t in pts:
        for shift in range(0, 7):
            inert = quo.inertia_above(t + shift, scale)
            if inert is not None:
                require(quo.above(t + shift, scale) == inert,
                        f"Descartes vs inertia mismatch ({wit.name}, alpha={alpha}, t={t + shift})")
                agree += 1
                break
    require(agree >= 2, "too few inertia cross-checks")
    return agree


# Claimed violation sets (the thing the --mutate run corrupts).
CLAIMED_BOOK_HALF = [50, 51, 52]


_WITNESS_CACHE = []


def build_witnesses():
    """Witnesses (and their cached exact spectra) are independent of every mutation flag."""
    if not _WITNESS_CACHE:
        book_edges_, book_n = book_edges(62, 62)
        comet_edges_, comet_n = comet_edges(61, 61)
        _WITNESS_CACHE.extend([
            Witness("book124", book_edges_, book_n, 62, False),
            Witness("comet122", comet_edges_, comet_n, 61, True),
            Witness("path64", path_edges(64), 64, 64, True),
        ])
    return _WITNESS_CACHE


def witnesses_section(store):
    wits = build_witnesses()
    require(wits[1].is_tree and wits[2].is_tree, "tree witnesses")
    for wit in wits:
        sets = {}
        for alpha in ALPHAS:
            viol, rows = wit.analyse(alpha)
            worst, bound = check_profile_estimate(wit, alpha, rows)
            sets[alpha] = viol
            agree = crosscheck_counts(wit, alpha)
            iv = interval(viol)
            shown = "empty" if iv is None else f"ranks {iv[0]}..{iv[1]} (count {len(viol)})"
            print(f"      {wit.name:9s} alpha={float_free(alpha):>5s}  theta={float_free(theta_of(alpha)):>5s}  "
                  f"violating: {shown};  worst |E-n^3F|={worst.numerator // worst.denominator} "
                  f"<= bound {bound.numerator // bound.denominator};  inertia agrees at {agree} points")
            if iv is not None:
                require(viol == list(range(iv[0], iv[1] + 1)), "violation set is an integer interval")
        store[wit.name] = sets
    print("PASS  exact enclosures: all 3 witnesses x 7 alphas satisfy the extended profile estimate "
          "(Theta = max(1,(1-a)/a)), violation sets are integer intervals, Descartes = inertia")
    return wits


def check_claims(store):
    sets = store["book124"]
    claimed = list(CLAIMED_BOOK_HALF)
    if "drop_rank" in MUT:
        claimed = [50, 51]
    require(sets[F(1, 2)] == claimed,
            f"alpha=1/2 book violation set {sets[F(1, 2)]} != claimed {claimed} (Paper 18 recovery)")
    print("PASS  alpha = 1/2 recovers Paper 18 exactly: book n=124 violating ranks are 50, 51, 52")
    # nesting: V(alpha) subset V(alpha') whenever alpha' < alpha  (coordinate projection + convexity)
    ascending = ALPHAS if "reverse_nesting" not in MUT else list(reversed(ALPHAS))
    for name, per in store.items():
        for small, big in zip(ascending, ascending[1:]):  # small < big (normally)
            require(set(per[big]) <= set(per[small]),
                    f"nesting fails on {name}: V({big}) not inside V({small})")
    print("PASS  monotonicity: violation sets are nested, V(a) inside V(a') for a' < a, on every witness")


def trees_and_sharpness():
    for n in range(2, 40):
        d = distance_matrix(path_edges(n), n)
        w = sum(map(sum, d)) // 2
        require(w - comb(n + 2, 3) == -(n * (n + 1)) // 2, f"path full-rank excess at n={n}")
        require(2 * w == sum(sum(r) for r in d), "trace")
    print("PASS  sharpness of the n^2 term: full-rank excess of the path is exactly -n(n+1)/2 "
          "for every alpha (trace of D_a/a is 2W), n = 2..39")


# ---------------------------------------------------------------------------
# 4. Large-n certified windows (integer arithmetic on the proved estimate)
# ---------------------------------------------------------------------------

def n3_profile_12(r, s, n):
    """12 * n^3 * F_b(r/n) with b = s/n, as an exact integer."""
    if r <= s:
        return (s - r) * (r * r + (s + 3 * n) * r + s * s - 3 * n * s)
    sign = 1 if "flip_branch" in MUT else -1
    return sign * (r - s) * (2 * r * r + 2 * r * s - s * s)


def window(n, s, r_sum, alpha):
    bound12 = 12 * error_bound(alpha, n, r_sum)
    first = last = None
    for r in range(1, n + 1):
        if n3_profile_12(r, s, n) > bound12:
            if first is None:
                first = r
            last = r
    return first, last


def limit_windows():
    cases = [("path (tree, b=1)", lambda n: (n, 0)), ("comet tree (b=1/2)", lambda n: (n // 2, n // 2))]
    for label, geometry in cases:
        b = F(1) if "b=1)" in label else F(1, 2)
        lo, hi = certify_root(b)
        print(f"      {label}")
        for alpha in (F(1, 2), F(1, 4)):
            for n in (10002, 100002, 1000002):
                s, r_sum = geometry(n)
                first, last = window(n, s, F(r_sum), alpha)
                require(first is not None, f"empty certified window at n={n}")
                theta = big_theta(alpha)
                # first certified violating rank is within K = 8*Theta*(1+R/n)/(b-c) + 1 of c(b)*n
                gap = b - hi
                slack = fdiv(8 * theta * (1 + fdiv(r_sum, n)), gap) + 1
                require(first - lo * n <= slack, f"lower endpoint beyond O(1) at n={n}, alpha={alpha}")
                require(b * n - last <= slack, f"upper endpoint beyond O(1) at n={n}, alpha={alpha}")
                require(last <= b * n, "certified violations cannot lie above the zero of F at a = b")
                ppm_lo, ppm_hi = (first * 10 ** 6) // n, (last * 10 ** 6) // n
                print(f"        alpha={float_free(alpha):>4s} n={n:>6d}: certified violating ranks "
                      f"[{first}, {last}]  = [{ppm_lo}, {ppm_hi}] ppm of n;  c(b)={int(lo * 10 ** 6)} ppm, b={int(b * 10 ** 6)} ppm")
    print("PASS  certified windows converge to [c(b), b]*n with O(Theta(1+R/n)) slack, alpha in {1/2, 1/4}")


# ---------------------------------------------------------------------------
# 5. Gate self-test, driver, mutations
# ---------------------------------------------------------------------------

def gate_selftest():
    bad = {"float literal": "x = 1.5", "true division": "y = a / b", "augmented division": "y /= 2",
           "float call": "z = float(3)", "sqrt call": "import math\nz = math.sqrt(2)",
           "complex literal": "z = 1j", "numpy import": "import numpy"}
    for label, src in bad.items():
        require(gate_source(src, "<probe>"), f"gate failed to reject: {label}")
    require(not gate_source("x = 3 // 2 + isqrt(5)", "<probe>"), "gate rejects clean integer code")
    print("PASS  AST gate: this file is clean; 7 probe snippets (float, complex, /, /=, float(), sqrt(), numpy) rejected")


def run_all():
    gate_selftest()
    algebra()
    alpha_algebra()
    store = {}
    witnesses_section(store)
    check_claims(store)
    trees_and_sharpness()
    limit_windows()


MUTATIONS = [
    ("disc", "discriminant -3b^2 replaced by -2b^2 (wrong transition curve)"),
    ("swap_theta", "theta = a/(1-a) instead of (1-a)/a (wrong alpha parameterisation)"),
    ("drop_rank", "claim that alpha=1/2 violates only ranks 50, 51 on the book"),
    ("reverse_nesting", "claim V(a') inside V(a) for a' < a (reversed monotonicity)"),
    ("flip_branch", "second cubic branch with the wrong sign"),
    ("no_theta_growth", "error multiplier Theta fixed at 1 for all alpha (ignores 1/a growth)"),
]


def mutation_run():
    detected = escaped = 0
    for name, text in MUTATIONS:
        MUT.clear()
        MUT.add(name)
        try:
            run_all()
        except VerifyError as error:
            print(f"FAIL  [{name}] {text}\n        rejected: {error}")
            detected += 1
        else:
            print(f"ESCAPED  [{name}] {text}")
            escaped += 1
    MUT.clear()
    print(f"mutations rejected: {detected}, escaped: {escaped}")
    return 1 if (detected >= 2 and escaped == 0) else 3


def main():
    if "--mutate" in sys.argv[1:]:
        return mutation_run()
    try:
        run_all()
    except VerifyError as error:
        print(f"FAIL  {error}")
        return 1
    print("ALL CHECKS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
