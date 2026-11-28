"""Exact arithmetic for triple junctions and equal-link suspensions."""

import hashlib
import re
import sys
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path

import sympy as sp


def boundary(faces, ridges=None):
    rows = (
        sorted({face[:i] + face[i + 1 :] for face in faces for i in range(len(face))})
        if ridges is None
        else ridges
    )
    index = {face: i for i, face in enumerate(rows)}
    b = sp.zeros(len(rows), len(faces))
    for j, face in enumerate(faces):
        for i in range(len(face)):
            b[index[face[:i] + face[i + 1 :]], j] = (-1) ** i
    return b


def faces_of(n, q):
    return list(combinations(range(n), q))


def orbit_reps(n, faces):
    # Adjacent transpositions generate all vertex relabelings. Traverse each
    # orbit of facet masks once and retain its labeled multiplicity.
    index = {f: j for j, f in enumerate(faces)}
    split = len(faces) // 2
    mask_low = (1 << split) - 1
    moves = []
    for v in range(n - 1):
        perm = list(range(n))
        perm[v], perm[v + 1] = perm[v + 1], perm[v]
        bits = [index[tuple(sorted(perm[x] for x in f))] for f in faces]

        def lookup(part):
            out = [0]
            for j in part:
                out += [x | (1 << j) for x in out]
            return out

        moves.append((lookup(bits[:split]), lookup(bits[split:])))
    seen = bytearray(1 << len(faces))
    for mask in range(len(seen)):
        if seen[mask]:
            continue
        queue = deque([mask])
        seen[mask] = 1
        count = 0
        while queue:
            x = queue.popleft()
            count += 1
            for lo, hi in moves:
                z = lo[x & mask_low] | hi[x >> split]
                if not seen[z]:
                    seen[z] = 1
                    queue.append(z)
        yield mask, count


@lru_cache(None)
def root_bounds(coeffs):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(coeffs, gens=t)
    roots = [
        ab for ab, mult in p.intervals(eps=sp.Rational(1, 10**10)) for _ in range(mult)
    ]
    assert len(roots) == p.degree()
    return sorted(roots, reverse=True)


def link_defects():
    """Minimum count of unsaturated positive link-vertex degrees, six possible vertices."""
    out = {}
    pairs = tuple(combinations(range(6), 2))
    for g in range(2, 10):
        best = 6
        for edges in combinations(pairs, g):
            d = Counter(x for edge in edges for x in edge)
            if max(d.values()) <= 3:
                best = min(best, sum(v < 3 for v in d.values()))
        out[g] = best
    return out


def realize(residual, start, family, ridge):
    if not any(residual):
        yield tuple(family)
        return
    if start >= 5:
        return
    later = range(start + 1, 7)
    pairs = [
        p
        for p in combinations(later, 2)
        if all(residual[i] > 0 for i in p) and ridge[p] < 3
    ]
    amount = residual[start]
    if amount > len(pairs):
        return
    remaining_facets = sum(residual) // 3 - amount
    for chosen in combinations(pairs, amount):
        degree = Counter(i for pair in chosen for i in pair)
        if any(
            degree[i] + ridge[start, i] > 3
            or not 0 <= residual[i] - degree[i] <= remaining_facets
            for i in later
        ):
            continue
        next_residual = [0] * (start + 1) + [residual[i] - degree[i] for i in later]
        next_ridge = ridge.copy()
        next_ridge.update(chosen)
        next_ridge.update({(start, i): v for i, v in degree.items()})
        yield from realize(
            next_residual,
            start + 1,
            family + [(start,) + p for p in chosen],
            next_ridge,
        )


def seven_vertex_window():
    defects = link_defects()
    print("local link minima", defects, flush=True)
    for m in (9, 10, 11):
        L = 3 * m - m**3 // (6 * (m - 3)) - 1
        totals = Counter()
        for seq in combinations_with_replacement(defects, 7):
            if sum(seq) != 3 * m or sum(defects[g] for g in seq) > 2 * L:
                continue
            totals["lists"] += 1
            for family in realize(seq, 0, [], Counter()):
                totals["families"] += 1
                ridge = Counter(e for f in family for e in combinations(f, 2))
                assert (
                    max(ridge.values()) <= 3
                    and tuple(
                        Counter(x for f in family for x in f)[i] for i in range(7)
                    )
                    == seq
                )
                e = sum(comb(d, 2) for d in ridge.values())
                if 6 * e * (m - 3) <= m**3:
                    continue
                totals["dense"] += 1
        expected = {9: 6, 10: 5727, 11: 22716}
        assert totals["families"] == expected[m] and totals["dense"] == 0
        print(
            f"n=7 m={m}: {totals['lists']} admissible sorted lists, "
            f"{totals['families']} labeled realizations, {totals['dense']} variance survivors"
        )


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


def census():
    for n, expected in [(4, 5), (5, 34), (6, 2136)]:
        faces = faces_of(n, 3)
        full = boundary(faces)
        gram = full.T * full
        count = labeled = 0
        for mask, weight in orbit_reps(n, faces):
            selected = [i for i in range(len(faces)) if mask >> i & 1]
            poly = gram.extract(selected, selected).charpoly()
            roots = root_bounds(tuple(poly.all_coeffs()))
            for k in range(1, 11):
                assert sum(b for _, b in roots[:k]) <= len(selected) + 2 * k + comb(
                    k, 2
                ), (n, mask, k)
            count += 1
            labeled += weight
        assert count == expected and labeled == 2 ** len(faces)
        print(
            f"n={n}: {count} orbits ({count - 1} nonempty), {labeled} labeled, k=1..10"
        )


def suspensions():
    z = sp.Symbol("z")
    # Cover base facet sizes 1 through 4 (base dimensions 0 through 3).
    for r in (1, 2, 3, 4):
        faces = faces_of(r + 2, r)[1:]
        d = boundary(faces)
        g = d.T * d
        s = len(faces)
        poly = g.charpoly(z).as_poly()
        for h in (2, 3, 4):
            suspended = [(a,) + f for a in range(-h, 0) for f in faces]
            b = boundary(suspended)
            block = sp.kronecker_product(sp.eye(h), g) + sp.kronecker_product(
                sp.ones(h), sp.eye(s)
            )
            assert b.T * b == block
            assert block.charpoly(z).as_poly() == poly.shift(-h) * poly ** (h - 1)
    print(
        "Suspension Gram identity and characteristic polynomial: 12 parameter pairs (base facet sizes 1..4, h=2..4)"
    )


def witnesses():
    book = [(0, 1, i) for i in (2, 3, 4)]
    diamond = [(0,) + e for e in combinations(range(1, 5), 2) if e != (3, 4)]
    for f, sums in [(book, (5, 7, 9)), (diamond, (5, 10))]:
        degrees = Counter(e for t in f for e in combinations(t, 2))
        assert max(degrees.values()) == 3
        b = boundary(f)
        roots = root_bounds(tuple((b.T * b).charpoly().all_coeffs()))
        for k, total in enumerate(sums, 1):
            assert (
                sum(lo for lo, _ in roots[:k])
                == sum(hi for _, hi in roots[:k])
                == total
            )
    print(
        "Three-page book: 5, 7, 9. Diamond cone: 5, 10. Both have maximum edge degree 3."
    )
    for missing in [
        ((1, 4), (2, 4), (3, 4)),
        ((1, 4), (2, 4), (4, 5)),
        ((1, 4), (1, 5), (4, 5)),
    ]:
        f = [(0,) + e for e in combinations(range(1, 6), 2) if e not in missing] + [
            (1, 2, 3)
        ]
        b = boundary(f)
        adj = b.T * b - 3 * sp.eye(8)
        for sign in (1, -1):
            roots = root_bounds(tuple((sign * adj).charpoly().all_coeffs()))
            assert sum(a for a, _ in roots[:3]) == sum(b for _, b in roots[:3]) == 7
    print("Three exceptional families: both signed third sums equal 7.")


def three_pseudomanifolds():
    # Check all 3-pseudomanifold orbits on n=5, 6 vertices (including S^3 = d(Delta^4),
    # 600-cell/bipyramid caps, solid 3-balls) across k=1..12.
    checked = 0
    for n in (5, 6):
        faces = faces_of(n, 4)
        full = boundary(faces)
        gram = full.T * full
        for mask, _ in orbit_reps(n, faces):
            selected = [i for i in range(len(faces)) if mask >> i & 1]
            if not selected:
                continue
            fam = [faces[i] for i in selected]
            rdeg = Counter(r for f in fam for r in combinations(f, 3))
            if max(rdeg.values()) > 2:
                continue
            checked += 1
            roots = root_bounds(tuple(gram.extract(selected, selected).charpoly().all_coeffs()))
            for k in range(1, 13):
                assert sum(b for _, b in roots[:k]) <= len(selected) + 3 * k + comb(k, 2), (n, mask, k)
    assert checked > 0
    print(f"3-pseudomanifold orbits on n=5,6: {checked} nonempty orbits passed all k=1..12")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled")
    definitions()
    witnesses()
    suspensions()
    three_pseudomanifolds()
    census()
    seven_vertex_window()
    print("All exact checks passed.")
