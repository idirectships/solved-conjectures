"""Direct Gram-matrix certificate and exact Pauli tests for tensor deformations."""
from collections import Counter
from itertools import combinations, product

SITES = tuple(range(8))
FOURS = list(combinations(SITES, 4))
# GF(4) = F2[t]/(t^2+t+1), encoded in the polynomial basis 1,t.
MUL = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
EDGES = (1,3,0,1,0,2,0, 1,3,0,0,1,0, 1,2,2,3,1, 0,3,0,3, 1,2,0, 3,1, 1)
G = [[0]*8 for _ in SITES]
for (i,j), weight in zip(combinations(SITES, 2), EDGES, strict=True):
    G[i][j] = G[j][i] = weight


def pack(values):
    return sum(v << (2*i) for i,v in enumerate(values))


def field_and_signs():
    for a,b,c in product(range(4), repeat=3):
        assert MUL[a][b^c] == MUL[a][b] ^ MUL[a][c]
        assert MUL[MUL[a][b]][c] == MUL[a][MUL[b][c]]
        assert MUL[a][b] == MUL[b][a]
    assert all(set(row) == set(range(4)) for row in MUL[1:])
    trace = [u ^ MUL[u][u] for u in range(4)]
    assert trace == [0,0,1,1]
    signs = bytearray(4**8)
    for x in product(range(4), repeat=8):
        exponent = 0
        for i,j in combinations(SITES, 2):
            exponent ^= MUL[x[i]][MUL[G[i][j]][x[j]]]
        signs[pack(x)] = trace[exponent]
    return signs


def embeddings(sites):
    return [sum(v << (2*i) for i,v in zip(sites, word))
            for word in product(range(4), repeat=len(sites))]


def verify_witness():
    signs = field_and_signs()
    histogram, failed = Counter(), []
    for A in FOURS:
        if 0 not in A:
            continue
        B = tuple(i for i in SITES if i not in A)
        col = embeddings(B)
        rows = [sum(signs[x|y] << j for j,y in enumerate(col)) for x in embeddings(A)]
        # Each row encodes its 256 real signs. The signed inner product is
        # 256 minus twice the Hamming distance. All other overlaps vanish.
        classes = Counter(min(row, row ^ ((1 << 256)-1)) for row in rows)
        assert all((p^q).bit_count() == 128 for p,q in combinations(classes, 2))
        assert len(set(classes.values())) == 1
        rank = len(classes)
        histogram[rank] += 1
        if rank != 256:
            failed.append((A,B,rank))
    assert histogram == {256:34, 16:1}
    assert failed == [((0,1,5,7), (2,3,4,6), 16)]
    print(f"Direct sign Gram check: {dict(histogram)} (Schmidt rank: cut count).")
    print(f"Failed cut (zero-based): {failed[0][0]} | {failed[0][1]}.")


def physical_errors():
    # Conjugating X(x)Z(y) by the graph phase sends y to y+Gx.
    # For error support in U, x is supported in U, y is free there.
    rows = [[pack(MUL[w][t] for w in G[i]) for t in range(4)] for i in SITES]
    regions = []
    for U in FOURS:
        mask = sum(3 << (2*i) for i in U)
        data = []
        for x in embeddings(U):
            z = 0
            for i in U:
                z ^= rows[i][(x >> (2*i)) & 3]
            data.append((x, z & ~mask))
        regions.append((mask, data))
    return regions


def initial_spectra(active, regions):
    side = 4**len(active)
    mask = sum(3 << (2*i) for i in active)
    restrict = {v: pack((v >> (2*i)) & 3 for i in active) for v in embeddings(active)}
    blocked = [0]*side
    for U, data in regions:
        free = restrict[U & mask]
        frequencies = 1
        subset = free
        while subset:
            frequencies |= 1 << subset
            subset = (subset-1) & free
        for x,z in data:
            if z & ~mask:
                continue
            d = restrict[x & mask]
            if x and not (d or z):
                return None
            # For nonzero d the physical Pauli is automatically nonidentity.
            if d:
                blocked[d] |= frequencies << restrict[z]
    full = (1 << side)-1
    return [1] + [full ^ banned for banned in blocked[1:]]


def trace_hyperplanes(k):
    side = 4**k
    # Trace Gram matrix in the basis (1,t) sends digit 0,1,2,3 to
    # binary dot-product masks 0,2,3,1 respectively.
    masks = [pack((0,2,3,1)[(e >> (2*i)) & 3] for i in range(k)) for e in range(side)]
    return [sum(1 << h for h in range(side) if (h & m).bit_count() % 2 == 0)
            for m in masks]


def members(mask):
    while mask:
        least = mask & -mask
        yield least.bit_length()-1
        mask ^= least


def close_spectra(initial, planes):
    if initial is None:
        return "identity"
    allowed = initial.copy()
    side = len(allowed)
    if 0 in allowed:
        return "empty spectrum"
    while True:
        previous = allowed.copy()
        for d in range(1, side):
            for e in range(1, side):
                # Constant derivative under e implies the reciprocal
                # derivative under d has the same sign.
                if not allowed[d] & ~planes[e]:
                    allowed[e] &= planes[d]
                elif not allowed[d] & planes[e]:
                    allowed[e] &= ~planes[d]
                if not allowed[e]:
                    return "mixed difference"
        if allowed != previous:
            continue
        for d in range(1, side):
            for e in range(d+1, side):
                # Skipping large sumsets only weakens this necessary test.
                if allowed[d].bit_count()*allowed[e].bit_count() > 1500:
                    continue
                a, b = tuple(members(allowed[d])), tuple(members(allowed[e]))
                possible = 0
                for u in a:
                    for v in b:
                        possible |= 1 << (u^v)
                allowed[d^e] &= possible
                if not allowed[d^e]:
                    return "sumset"
        if allowed == previous:
            return allowed


def second_difference_spectra(allowed, planes):
    # d and e below are nonzero shifts on a single active ququart.
    side = len(allowed)
    directions = [v << (2*i) for i in range(4) for v in (1,2,3)]
    pairs = {}
    for d in directions:
        by_sum = [0]*side
        for h,k in combinations(members(allowed[d]), 2):
            by_sum[h^k] |= (1 << h) | (1 << k)
        pairs[d] = by_sum

    def both_parities(mask, e):
        return bool(mask & planes[e]) and bool(mask & ~planes[e])

    spectra = {}
    for d,e in combinations(directions, 2):
        # The second difference is invariant under translation by d+e.
        possible = 1
        for u in members(planes[d^e] & ~1):
            left, right = pairs[d][u], pairs[e][u]
            if not left or not right:
                continue
            # For u != 0 the u coefficient of |g_d|^2 is zero.
            # Constant signs in the translated autocorrelation cancel it.
            if not both_parities(left, e) or not both_parities(right, d):
                continue
            possible |= 1 << u
        spectra[d,e] = possible

    while True:
        previous = spectra.copy()
        for d,e,t in combinations(directions, 3):
            terms = (((d,e),t), ((d,t),e), ((e,t),d))
            # All three orders give the same third multiplicative
            # difference. If one is 1, each second difference is invariant
            # under the remaining shift.
            if any(not spectra[key] & ~planes[shift] for key,shift in terms):
                for key,shift in terms:
                    spectra[key] &= planes[shift]
        if spectra == previous:
            break
    return spectra


def exact_phase_controls():
    # Independent positive controls. Amplitudes are powers of i, so each
    # Fourier sum takes only integer additions of real and imaginary parts.
    def spectrum(values, planes):
        result = 0
        group = max(planes)
        masks = [sum(1 << u for u,v in enumerate(values) if v == k) for k in range(4)]
        totals = [m.bit_count() for m in masks]
        for h,even in enumerate(planes):
            signed = [2*(m & even).bit_count()-count for m,count in zip(masks, totals)]
            if signed[0] != signed[2] or signed[1] != signed[3]:
                result |= 1 << h
        assert result and not result & ~group
        return result

    def difference(values, d):
        return [(values[x^d]-v) % 4 for x,v in enumerate(values)]

    planes = trace_hyperplanes(1)
    for values in product(range(4), repeat=4):
        actual = [spectrum(difference(values, d), planes) for d in range(4)]
        assert close_spectra(actual, planes) == actual

    planes = trace_hyperplanes(4)
    # A nonquadratic phase with interactions involving all four sites.
    values = []
    for x in range(256):
        bits = [(x >> i) & 1 for i in range(8)]
        values.append((bits[0]*bits[2]*bits[5] + 2*bits[1]*bits[4]*bits[7]
                       + bits[3]*bits[6] + bits[7]) % 4)
    first = [difference(values, d) for d in range(256)]
    actual = [spectrum(g, planes) for g in first]
    assert close_spectra(actual, planes) == actual
    for (d,e), upper in second_difference_spectra(actual, planes).items():
        assert not spectrum(difference(first[d], e), planes) & ~upper
    print("Positive controls passed for 256 one-ququart phases and one four-site nonquadratic phase.")


def verify_deformations():
    regions = physical_errors()
    triples = sum(initial_spectra(I, regions) is None for I in combinations(SITES, 3))
    assert triples == 56
    print("All 56 three-site complex deformations have an inherited low-weight Pauli.")
    planes = trace_hyperplanes(4)
    targets = {(0,1,3,6):(1,4), (2,3,5,7):(1,128)}
    counts, branched = Counter(), set()
    for I in FOURS:
        result = close_spectra(initial_spectra(I, regions), planes)
        if isinstance(result, str):
            counts[result] += 1
            continue
        d,e = targets[I]
        assert second_difference_spectra(result, planes)[d,e] == 1
        # A constant second difference is real since its translate by d
        # is its conjugate. Exhaust both signs, with no discretization of f.
        for positive in (True, False):
            branch = result.copy()
            branch[d] &= planes[e] if positive else ~planes[e]
            branch[e] &= planes[d] if positive else ~planes[d]
            assert isinstance(close_spectra(branch, planes), str)
        branched.add(I)
        counts["second difference"] += 1
    assert branched == set(targets)
    assert counts == {"identity":40, "empty spectrum":4, "mixed difference":23,
                      "sumset":1, "second difference":2}
    print(f"Four-site complex multipliers: {dict(counts)}.")
    print("All 70 choices excluded, including unrestricted continuous phases.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the certificate.")
    verify_witness()
    exact_phase_controls()
    verify_deformations()
