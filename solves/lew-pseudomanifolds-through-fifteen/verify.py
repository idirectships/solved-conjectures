"""Independent integer checks for Lew's bound on ridge-degree-two families.

Usage: python3 verify.py [path/to/LewAllDimensions.lean]
Uses only the Python standard library.
"""

import hashlib
import re
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, isqrt
from pathlib import Path


def declaration(source, name):
    start = re.search(
        rb"^(?:private |noncomputable )?(?:abbrev|def|lemma) "
        + name.encode("ascii")
        + rb"\b",
        source,
        re.MULTILINE,
    )
    assert start, name
    return source[start.start() :].split(b"\n\n", 1)[0]


HASHES = {
    "KSub": "e94be8e32dbbf0b9c24bd2618c4002cb0b29e91f38aca5ed1ce6c644f332016a",
    "posIn": "1dfffe56912db86a8b799d317a62cabfa77c1adbd70957cb4074ce21a2d57697",
    "Cmat": "abb82cb6c8f5923d37c2ab3959d1da529942283ebc86634a3a9c5994f74b6282",
    "Bmat": "e77f641bdf80ed0eda1903f4bfaaf805c2152cb682927e37b3f3589d94072ab8",
    "lapSimp": "7046fbb138adc171dba5283e90a990f111d6a26ce44652d70efd577a1e32311d",
    "lapSimp_isHermitian": "ec9c8df041ccf5168d90b679b3c61cdd54a991380a456cdb7cfb9788d3a3b75b",
    "lapSimp_posSemidef": "1a218f81030de8c0ef97b8387500e02cbd4ab1fec06c118e4b9b9ac49160eb78",
    "sumTopEigs": "11c61f28174e6f658752bd8edfc1b342cdab88acd41ef6a2b2550120b8640bb7",
}


def definitions():
    directory = Path(__file__).resolve().parent
    reference = (
        directory.parent / "lew-simplicial-high-indices" / "LewAllDimensions.lean"
    )
    if len(sys.argv) == 2:
        reference = Path(sys.argv[1])
        assert reference.is_file()
    proof = (directory / "Proof.lean").read_bytes()
    canonical = reference.read_bytes() if reference.is_file() else None
    for name, expected in HASHES.items():
        source = declaration(proof, name)
        assert hashlib.sha256(source).hexdigest() == expected, name
        if canonical is not None:
            assert source == declaration(canonical, name), name
        print(name, expected)


@cache
def path_cap(m, c):
    """Largest possible ordered edge count under the walk and complete bounds."""
    if m < 2:
        return 0
    b = m * (c - 3)
    root = (b + isqrt(b * b + 8 * m * m * (m - 1))) // 2
    return min(m * (m - 1), root)


@cache
def ordered_edges(m, maximum, depth):
    """Hereditary envelope when the maximum simplex size is at most maximum."""
    if not depth:
        return path_cap(m, maximum)
    return max(
        (at_size(m, b, depth) for b in range(min(m, maximum) + 1)),
        default=0,
    )


def at_size(m, c, depth):
    """Here the largest simplex contains exactly c of the selected facets."""
    bound = path_cap(m, c)
    if depth:
        q = m - c
        bound = min(bound, c * (c - 1) + 2 * q + ordered_edges(q, c, depth - 1))
    return bound


def spectral_pass(m, k, c, edges):
    target = m - k + comb(k, 2)
    if edges * k * (m - k) <= m * target**2:
        return True
    q, lower = m - k - 1, c - 1
    return (
        q > 0 and c > 0 and lower <= target <= lower * (m - k)
        and edges * k * q <= q * target**2 + k * q * lower**2 + k * (target - lower)**2
    )


def spectral_scan(r, depth, even=False):
    width = r + 1
    checked, gaps = 0, []
    for k in range(3, (r + 4) // 2):
        for m in range(k + 1, k * width):
            for c in range(min(m, width + 1) + 1):
                edges = min(width * m, at_size(m, c, depth))
                if even:
                    edges -= edges % 2
                checked += 1
                if not spectral_pass(m, k, c, edges):
                    gaps.append((k, m, c, edges))
    return checked, gaps


@cache
def clique_partitions(m, cap):
    """Greedy simplex cliques of size >=3, followed by a triangle-free tail."""
    out = [((), m)]
    for c in range(3, min(cap, m) + 1):
        for remaining, tail in clique_partitions(m - c, c):
            out.append(((c,) + remaining, tail))
    return out


def geometric_scan(r):
    """Necessary scalar conditions for a connected facet-minimal failure."""
    width = r + 1
    gaps = []
    for k in range(3, (r + 4) // 2):
        for m in range(k + 1, k * width):
            target = m - k + comb(k, 2)
            need = m * target**2 // (2 * k * (m - k)) + 1
            if need > min(m * width // 2, comb(m, 2)):
                continue
            for blocks, tail in clique_partitions(m, min(m, width + 1)):
                if blocks and m > blocks[0]:
                    if blocks[0] == width + 1 or m - blocks[0] < k:
                        continue
                tail_edges = min(tail * tail // 4, path_cap(tail, 2) // 2)
                edges, remaining = tail_edges, m
                for c in blocks:
                    remaining -= c
                    edges += comb(c, 2) + min(remaining, c * (width + 1 - c))
                if edges < need:
                    continue
                b = len(blocks)
                if b and k * (2 * b - 1 + tail) <= target:
                    continue
                few_cross = sum(comb(c, 2) for c in blocks) + comb(b, 2) + b * tail + tail_edges
                if b >= 2 and few_cross < need and k * (2 * b - 2 + tail) <= target:
                    continue
                gaps.append((k, m, blocks, tail))
    return gaps


def check_geometry():
    # With minimum degree three, disconnected graphs here have two components
    # of at least four vertices. A complete graph bounds each component.
    minimum_edges = []
    for m in range(6, 11):
        need = m**3 // (6 * (m - 3)) + 1
        minimum_edges.append(need)
        assert all(comb(a, 2) + comb(m-a, 2) < need for a in range(4, m-3))
    assert minimum_edges == [13, 15, 18, 21, 24]
    print("4D facet counts 6..10, minimum required edges", minimum_edges)
    for r in (4, 5, 6):
        gaps = geometric_scan(r)
        print(f"Geometric partition test r={r}: {len(gaps)} residual patterns", gaps[:2])
        if r <= 5:
            assert not gaps
        else:
            assert gaps == [(3, 10, (7,), 3), (3, 11, (7,), 4)]


def check_spectra():
    total = 0
    for r in range(4, 16):
        count, gaps = spectral_scan(r, 2)
        assert not gaps, (r, gaps)
        total += count
        print(f"Signed two-peel test r={r}: {count} scalar triples, 0 gaps")
    for depth, last in ((0, 9), (1, 13), (2, 15)):
        assert all(not spectral_scan(r, depth)[1] for r in range(4, last+1))
        _, gaps = spectral_scan(last+1, depth, even=True)
        assert gaps
        print(f"{depth} clique removals: first residual dimension {last+1}; "
              f"(k,m,c,E) = {gaps[0]}")
    assert (6, 48, 16, 816) in spectral_scan(16, 2, even=True)[1]
    print(f"Two-peel checks for dimensions 4..15: {total} triples")


def witness(name, faces, expected_degrees, expected_gram):
    rows = {}
    for j, face in enumerate(faces):
        for i in range(len(face)):
            ridge = face[:i] + face[i+1:]
            rows.setdefault(ridge, [0] * len(faces))[j] = (-1)**i
    degrees = Counter(sum(bool(x) for x in row) for row in rows.values())
    assert degrees == expected_degrees
    gram = [[sum(row[i]*row[j] for row in rows.values()) for j in range(len(faces))]
            for i in range(len(faces))]
    assert gram == expected_gram
    print(f"{name}: verified integer Gram matrix; ridge degree counts {dict(sorted(degrees.items()))}")


def check_witnesses():
    # The full simplex boundary has Gram 6I-ss^T. Its eigenvalues are 6
    # on the five-dimensional orthogonal complement of s, and 0 along s.
    faces = list(combinations(range(6), 5))
    signs = [(-1)**next(v for v in range(6) if v not in f) for f in faces]
    witness("Boundary of the 5-simplex", faces, {2: 15},
            [[6*(i == j)-signs[i]*signs[j] for j in range(6)] for i in range(6)])
    witness("Glued 4-balls", faces[:2], {1: 8, 2: 1}, [[5, 1], [1, 5]])
    print("Spectra: (6,6,6,6,6,0) and (6,4). Glued first-index equality: 6 = 2 + 4.")


if __name__ == "__main__":
    definitions()
    check_geometry()
    check_spectra()
    check_witnesses()
