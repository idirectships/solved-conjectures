#!/usr/bin/env python3
"""Replay the projector-Gram relaxation and the uniform partial-MUB certificate."""

import argparse
import ast
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import perm
from pathlib import Path


D = 10
PRIME = 101
IMAG = 10  # image of i in the finite field
AXES = range(D)
DUAL_COLUMNS = (2, 3, 4, 5, 6, 8)
DUAL_BOUNDS = (13, 19, 15, 15, 13, 16, 19, 16, 14, 16, 13, 13, 14, 14, 16, 14)
# Upper triangles of sixteen Hermitian Gaussian integer matrices, in lexicographic
# order. Rows correspond to the fixed coordinate tests, then the Hadamard tests.
DUAL_TRIANGLES = """
78,0 -164,-58 57,151 151,90 58,-23 -58,-127 -163,0 138,-204 116,-127 -42,127 -43,184 98,0 -52,-15 292,-28 181,-89 88,0 -24,-80 -235,194 66,0 -192,73 -89,0
-67,0 -67,-270 203,-126 274,52 10,-139 -195,-107 7,0 163,-336 284,57 10,24 -67,-20 21,0 -25,233 41,242 237,-76 240,0 13,-198 -270,240 -52,0 -80,-4 -18,0
107,0 -31,-75 87,83 -55,43 139,-148 -161,-226 118,0 115,-171 320,-7 70,68 104,318 76,0 69,43 118,7 222,30 -143,0 65,-259 -349,105 53,0 -172,164 25,0
53,0 -172,-164 -65,259 118,7 -139,148 -70,-68 25,0 349,-105 222,30 161,226 -104,-318 -143,0 -69,-43 -55,43 320,-7 76,0 -87,-83 -115,171 107,0 -31,75 118,0
66,0 -192,-73 24,80 292,-28 -58,23 42,-127 -89,0 235,-194 181,-89 58,127 43,-184 88,0 52,15 151,90 116,-127 98,0 -57,-151 -138,204 78,0 -164,58 -163,0
-16,0 -215,-358 -125,18 88,81 11,-159 -20,-4 -16,0 2,-178 -22,266 -113,-27 -134,51 -22,0 -121,187 -36,147 231,111 79,0 -60,-207 -192,148 -58,0 -223,189 -65,0
-52,0 -80,4 -13,198 41,242 -10,139 -10,-24 -18,0 270,-240 237,-76 195,107 67,20 240,0 25,-233 274,52 284,57 21,0 -203,126 -163,336 -67,0 -67,270 7,0
-58,0 -223,-189 60,207 -36,147 -11,159 113,27 -65,0 192,-148 231,111 20,4 134,-51 79,0 121,-187 88,81 -22,266 -22,0 125,-18 -2,178 -16,0 -215,358 -16,0
-13,0 -179,158 -23,162 119,140 -20,30 74,100 4,0 202,66 200,-46 138,177 26,-150 172,0 -82,-192 220,-110 129,-97 56,0 15,-97 128,143 196,0 7,-27 51,0
23,0 -92,-145 -15,197 -181,-30 96,-53 -85,67 -16,0 104,94 -174,142 62,-59 85,364 110,0 85,-227 79,-125 347,95 -48,0 95,-75 -296,-14 16,0 11,151 163,0
12,0 -27,-206 82,36 79,125 -4,28 -23,51 -80,0 219,-191 124,164 56,-37 -40,99 198,0 14,-40 160,49 88,85 148,0 -52,-77 -150,203 19,0 7,243 -41,0
19,0 7,-243 52,77 160,49 4,-28 -56,37 -41,0 150,-203 88,85 23,-51 40,-99 148,0 -14,40 79,125 124,164 198,0 -82,-36 -219,191 12,0 -27,206 -80,0
196,0 7,27 -15,97 220,-110 20,-30 -138,-177 51,0 -128,-143 129,-97 -74,-100 -26,150 56,0 82,192 119,140 200,-46 172,0 23,-162 -202,-66 -13,0 -179,-158 4,0
-126,0 109,-333 -4,75 -70,82 -30,-134 37,84 -142,0 305,80 6,5 137,210 -53,-181 26,0 -250,-181 193,-61 22,-2 31,0 -180,-124 -28,238 166,0 -80,88 59,0
16,0 11,-151 -95,75 79,-125 -96,53 -62,59 163,0 296,14 347,95 85,-67 -85,-364 -48,0 -85,227 -181,-30 -174,142 110,0 15,-197 -104,-94 23,0 -92,145 -16,0
166,0 -80,-88 180,124 193,-61 30,134 -137,-210 59,0 28,-238 22,-2 -37,-84 53,181 31,0 250,181 -70,82 6,5 26,0 4,-75 -305,-80 -126,0 109,333 -142,0
""".strip().splitlines()

MOVING = (0, 1)
FIXED = range(2, D)
ROOTS = ((1, 0), (0, 1), (-1, 0), (0, -1))
ZERO = (0, 0)

# Each string is a COLUMN. Digit k stands for i**k.
H_CODES = (
    "0111331331", "1013133131", "1103313311", "1330111331", "3131013131",
    "3311103311", "1331330111", "3133131011", "3313311101", "1111111110",
)
ANCHORS = ("0000002231", "0010323023", "0212011122", "0221202320")
FULL_THIRD = (
    "0000332110", "0012233333", "0213220121", "0301310301", "0320013023",
    "0202001133", "0121212102", "0133022331", "0033100212", "0221131310",
)


class CertificateError(Exception):
    pass


class RankDeficiency(CertificateError):
    pass


class NonpositiveMinor(CertificateError):
    pass


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def sub(a, b):
    return a[0] - b[0], a[1] - b[1]


def mul(a, b):
    return a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def conj(a):
    return a[0], -a[1]


def scale(k, a):
    return k*a[0], k*a[1]


def dot(u, v):
    terms = [mul(conj(a), b) for a, b in zip(u, v, strict=True)]
    return sum(a for a, _ in terms), sum(b for _, b in terms)


def norm2(a):
    return a[0]**2 + a[1]**2


def decode(codes):
    require(all(len(v) == D and set(v) <= set("0123") for v in codes),
            "malformed phase column")
    return [tuple(ROOTS[int(c)] for c in v) for v in codes]


def orthogonal_frame(columns):
    for j, v in enumerate(columns):
        for k, w in enumerate(columns[:j+1]):
            require(dot(v, w) == (D*int(j == k), 0), "orthogonal frame failed")


def common_frame(h, s):
    orthogonal_frame(s)
    require(all(norm2(dot(v, w)) == D for v in h for w in s),
            "incorrect cross-basis probability")


def family_checks(h, s):
    # The two by two corner commutes with U(t). Every affected two-vector
    # on the margins is a (+) or (-) eigenvector of U(t).
    require(h[0][0] == h[1][1] and h[0][1] == h[1][0], "corner commutator")
    def sign(a, b):
        require(a == b or a == scale(-1, b), "invalid phase switching pair")
        return int(a != b)

    powers = [[0]*D for _ in AXES]  # [row][column]
    for j in FIXED:
        for k in MOVING:
            powers[k][j] = sign(h[j][0], h[j][1])
            powers[j][k] = -sign(h[0][j], h[1][j])
    for v in s:
        sign(v[0], v[1])
        sign(dot(h[0], v), dot(h[1], v))

    def cross(a, b, c, d):
        phase = (int(H_CODES[c][a]) + int(H_CODES[d][b])
                 - int(H_CODES[d][a]) - int(H_CODES[c][b])) % 4
        power = powers[a][c] + powers[b][d] - powers[a][d] - powers[b][c]
        return phase, power

    for a, b in combinations(AXES, 2):
        require(any(cross(a, b, c, d) in ((1, 0), (3, 0))
                    for c, d in combinations(AXES, 2)), "tensor exclusion failed")
    # Two fixed rows with the same parameter exponents have quaternary
    # quotients in every column. Five such roots cannot sum to zero.
    for selected in combinations(AXES, 5):
        require(any(powers[a] == powers[b] for a, b in combinations(selected, 2)),
                "five-row parity witness missing")
    require(cross(0, 2, 3, 5) == (0, 1), "parameter invariant failed")


def residue(z):
    return (z[0] + IMAG*z[1]) % PRIME


def pivot_columns(rows):
    """Column indices of a nonsingular maximal minor over F_101."""
    rows = [list(row) for row in rows]
    pivots = []
    for j in range(len(rows[0])):
        r = len(pivots)
        pivot = next((k for k in range(r, len(rows)) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        inverse = pow(rows[r][j], -1, PRIME)
        tail = rows[r][j+1:]
        for k in range(r+1, len(rows)):
            if rows[k][j]:
                factor = rows[k][j]*inverse % PRIME
                rows[k][j:] = [0] + [(x-factor*y) % PRIME
                                      for x, y in zip(rows[k][j+1:], tail)]
        pivots.append(j)
        if len(pivots) == len(rows):
            break
    return pivots


def complement(s, selected=None):
    # Q = 10 I - S S*. Its independent columns span the complex complement.
    q = []
    for j in AXES:
        col = []
        for k in AXES:
            entry = (D*int(k == j), 0)
            for v in s:
                entry = sub(entry, mul(v[k], conj(v[j])))
            col.append(entry)
        q.append(col)
    indices = pivot_columns([[residue(col[k]) for col in q] for k in AXES])
    if selected is not None:
        indices = list(selected)
        require(len(pivot_columns([[residue(q[j][k]) for j in indices] for k in AXES]))
                == len(indices), "dual chart is singular")
    b = [q[j] for j in indices]
    require(len(b) == D-len(s) and all(dot(v, w) == ZERO for v in s for w in b),
            "incorrect orthogonal complement")
    return b, indices


def measurement_forms(h, b):
    # Coefficients in conjugate(z_a) z_b of 10 times each centered probability
    # for an unnormalized vector y = B z.
    gram = [[dot(v, w) for w in b] for v in b]
    forms = []
    for frame in ("coordinate", "hadamard"):
        for k in FIXED:
            if frame == "coordinate":
                readings = [v[k] for v in b]
                weight = D
            else:
                readings = [dot(h[k], v) for v in b]
                weight = 1
            forms.append([[sub(scale(weight, mul(conj(x), y)), gram[a][c])
                           for c, y in enumerate(readings)]
                          for a, x in enumerate(readings)])
    return forms


def macaulay(forms):
    # Multiply each form by every conjugate(z_u) z_v. Columns index the
    # independent monomials of bidegree (2,2) in formal conjugate variables.
    n = len(forms[0])
    pairs = list(combinations_with_replacement(range(n), 2))
    index = {p: j for j, p in enumerate(pairs)}
    slots = [[index[tuple(sorted((u, a)))] for a in range(n)] for u in range(n)]
    width = len(pairs)**2
    rows = []
    for form in forms:
        for u, v in product(range(n), repeat=2):
            row = [0]*width
            for a, c in product(range(n), repeat=2):
                col = slots[u][a]*len(pairs) + slots[v][c]
                row[col] = residue(form[a][c])
            rows.append(row)
    return rows


def partial_certificate(h, s):
    b, indices = complement(s)
    forms = measurement_forms(h, b)
    rows = macaulay(forms)
    rank = len(pivot_columns(rows))
    width = len(rows[0])
    print(f"Partial frame: B columns {indices}, Macaulay {len(rows)} x {width}, rank {rank}")
    require(len(rows) == 576 and width == 441, "unexpected Macaulay dimensions")
    if rank < width:
        raise RankDeficiency(f"bidegree (2,2) rank {rank} < {width}")


def positive_definite(matrix):
    """Sylvester's criterion by fraction-free Hermitian elimination."""
    n = len(matrix)
    m = [row[:] for row in matrix]
    require(all(m[a][b] == conj(m[b][a]) for a, b in product(range(n), repeat=2)),
            "non-Hermitian PSD witness")
    previous = 1
    for k in range(n):
        pivot, imaginary = m[k][k]
        require(imaginary == 0, "nonreal leading principal minor")
        if pivot <= 0:
            raise NonpositiveMinor(f"nonpositive leading principal minor of order {k+1}")
        for a in range(k+1, n):
            for b in range(a, n):
                x, y = sub(scale(pivot, m[a][b]), mul(m[a][k], m[k][b]))
                require(x % previous == 0 and y % previous == 0, "inexact Bareiss step")
                m[a][b] = x//previous, y//previous
                m[b][a] = conj(m[a][b])
        previous = pivot


def combine(a, left, b, right):
    return [[add(scale(a, x), scale(b, y)) for x, y in zip(u, v, strict=True)]
            for u, v in zip(left, right, strict=True)]


def lifted_product(left, right, pairs):
    """Gram on the holomorphic monomials z_a z_b of two multiplied forms."""
    n = len(left)
    index = {p: j for j, p in enumerate(pairs)}
    out = [[ZERO]*len(pairs) for _ in pairs]
    for a, b, c, d in product(range(n), repeat=4):
        row = index[tuple(sorted((a, c)))]
        col = index[tuple(sorted((b, d)))]
        out[row][col] = add(out[row][col], mul(left[a][b], right[c][d]))
    return out


def quantitative_certificate(h, s):
    b, _ = complement(s, DUAL_COLUMNS)
    gram = [[dot(v, w) for w in b] for v in b]
    pairs = list(combinations_with_replacement(range(len(b)), 2))
    target = lifted_product(gram, gram, pairs)
    total = [[ZERO]*len(pairs) for _ in pairs]
    for form, bound, triangle in zip(measurement_forms(h, b), DUAL_BOUNDS,
                                     DUAL_TRIANGLES, strict=True):
        dual = [[ZERO]*len(b) for _ in b]
        for (a, c), entry in zip(pairs, triangle.split(), strict=True):
            x, y = map(int, entry.split(","))
            require(a != c or y == 0, "imaginary diagonal in dual")
            dual[a][c], dual[c][a] = (x, y), (x, -y)
        positive_definite(combine(bound, gram, 1, dual))
        positive_definite(combine(bound, gram, -1, dual))
        total = combine(1, total, 1, lifted_product(form, dual, pairs))
    positive_definite(combine(4, total, -3, target))
    gap = Fraction(3, 4*D*sum(DUAL_BOUNDS))
    radius = Fraction(1, 10000)
    require(gap == Fraction(1, 3200) and 3*radius < gap and 2*radius < 1,
            "incorrect gap or neighborhood radius")
    print(f"Uniform probability gap > {gap}; ray perturbation radius {radius}")


def projector_relaxation():
    # A block-constant matrix with diagonal a, within-basis b and cross c
    # has three invariant subspaces in the order used below.
    d = D
    bases = d+1
    size = d*bases
    sym_dim = d*(d+1)//2

    def spectrum(a, b, c):
        within = a+(d-1)*b
        return (a-b, within-d*c, within+(bases-1)*d*c)

    def blocks(p):
        centered = p-Fraction(1, d)
        # L(A) = symmetric compression of A ⊗ I for A traceless.
        # Remove the scalar part of P⊗2 and take its Gram with L(P-I/d).
        return (Fraction(d+2, 4)*centered, centered, p*p-Fraction(1, sym_dim))

    entries = [blocks(p) for p in (Fraction(1), Fraction(0), Fraction(1, d))]
    ll, lq, qq = [spectrum(*v) for v in zip(*entries)]
    modes = list(zip(ll, lq, qq))
    for a, b, c in modes:
        require(a >= 0 and c >= 0 and a*c >= b*b, "projector Gram is indefinite")
    require(modes == [(3, 1, 1), (0, 0, Fraction(9, 10)), (0, 0, 0)],
            "incorrect orbit reduction")
    dimensions = (bases*(d-1), bases-1, 1)
    require(sum(dimensions) == size and Fraction(size, sym_dim) == 2,
            "incorrect second design moment")
    frame3 = Fraction(1, size) * (1 + (size-d)*Fraction(1, d**3))
    haar3 = Fraction(6, d*(d+1)*(d+2))
    require(frame3 == Fraction(1, 100) and haar3 == Fraction(1, 220),
            "incorrect degree-three frame potential")
    print("11-basis mixed projector Gram: PSD on modes of dimensions 99, 10, 1")


@lru_cache(maxsize=None)
def injective_root_sum(powers):
    """Sum products of distinct tenth roots raised to the indicated powers."""
    if not powers:
        return 1
    *first, last = powers
    total = (D if last % D == 0 else 0)*injective_root_sum(tuple(first))
    for j in range(len(first)):
        # Subtract assignments in which the last root repeats the j-th root.
        merged = first[:]
        merged[j] += last
        total -= injective_root_sum(tuple(sorted(merged)))
    return total


def phase_relaxation():
    charges = [(0,)*D] + [tuple(int(k == i)-int(k == j) for k in AXES)
                          for i, j in permutations(AXES, 2)]
    orbits = set()
    for i, a in enumerate(charges):
        degree = 0
        for j, b in enumerate(charges):
            orbit = tuple(sorted(x-y for x, y in zip(a, b) if x != y))
            orbits.add(orbit)
            same = Fraction(injective_root_sum(orbit), perm(D, len(orbit)))
            # Weights 1:9:90 for equal columns, distinct in one basis, or
            # columns in different bases, conditional on both columns flat.
            cross = Fraction(100*int(i == j) - 1 - 9*same, 90)
            if i == j:
                require(cross == 1, "phase SDP diagonal")
            elif min(i, j) == 0:
                require(cross == 0, "phase SDP constant coupling")
            else:
                require(cross in (0, Fraction(-1, 72)), "phase SDP edge weight")
                degree += int(cross != 0)
        require(degree == (72 if i else 0), "phase Laplacian degree")
    print(f"11-basis phase SDP: {len(charges)} charges, {len(orbits)} difference orbits;"
          " cross Gram = [1] plus a graph Laplacian divided by 72")


def verify(mutate):
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            require(not isinstance(node.value, (float, complex)), "inexact numeric literal")
        if isinstance(node, ast.Call):
            func = node.func
            name = getattr(func, "id", None) or getattr(func, "attr", None)
            require(name not in {"float", "complex", "round"}, f"forbidden call: {name}")
        require(not isinstance(node, ast.Div), "true division is forbidden")
    require(all(PRIME % k for k in range(2, 11)) and (IMAG**2+1) % PRIME == 0,
            "invalid residue field")
    projector_relaxation()
    phase_relaxation()
    h, s, full = map(decode, (H_CODES, ANCHORS, FULL_THIRD))
    require((len(h), len(s), len(full)) == (D, 4, D), "wrong number of columns")
    orthogonal_frame(h)
    common_frame(h, s)
    common_frame(h, full)
    family_checks(h, s)
    if mutate:
        print("Mutation: substituting columns 0..3 of the verified full third basis at t=1")
        mutant = full[:4]
        accepted = []
        for label, check, rejection in (
            ("Macaulay rank", partial_certificate, RankDeficiency),
            ("33-matrix PD", quantitative_certificate, NonpositiveMinor),
        ):
            try:
                check(h, mutant)
            except rejection as error:
                print(f"{label} rejected mutant: {error}", flush=True)
            else:
                accepted.append(label)
        if accepted:
            print("ERROR: mutant accepted by " + ", ".join(accepted), file=sys.stderr)
            return 2
        return 1
    quantitative_certificate(h, s)
    partial_certificate(h, s)
    print("PASS")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true",
                        help="substitute four rays with a known fifth at parameter one")
    args = parser.parse_args()
    try:
        return verify(args.mutate)
    except CertificateError as error:
        print(f"FAIL: {error}", file=sys.stderr, flush=True)
        return 2 if args.mutate else 1


if __name__ == "__main__":
    sys.exit(main())
