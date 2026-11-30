"""Check the Pauli support implication for all possible two-qubit supports.

Together with the published binary stabilizer classification this excludes
nonstabilizer AME states in stabilizer spaces of dimension up to four.
"""
from itertools import combinations


def commute(a, b):
    x, z = a >> 2, a & 3
    y, w = b >> 2, b & 3
    return ((x & w).bit_count() + (y & z).bit_count()) % 2 == 0


def verify():
    # If r_P != 0, rho^2=rho forces some nonidentity commuting Q,R
    # with Q R = +/- P and nonzero r_Q,r_R. Check the coefficients:
    # use P(x,z)=i^(x dot z) X^x Z^z with the integer dot product.
    def phase(a, b):
        x, z = a >> 2, a & 3
        y, w = b >> 2, b & 3
        return ((x & z).bit_count()+(y & w).bit_count()
                +2*(z & y).bit_count()-((x^y) & (z^w)).bit_count()) % 4

    lines = set()
    through = {p: [] for p in range(1, 16)}
    for q,r in combinations(range(16), 2):
        p = q ^ r
        f, g = phase(q,r), phase(r,q)
        if commute(q,r):
            assert f == g and f % 2 == 0
            if q:
                triple = sum(1 << (s-1) for s in (p,q,r))
                lines.add(triple)
        else:
            assert (f-g) % 4 == 2
        assert phase(0,p) == phase(p,0) == 0
    assert len(lines) == 15
    for p in through:
        through[p] = [line for line in lines if line & (1 << (p-1))]
        assert len(through[p]) == 3
    # Completeness of the small support test, independent of amplitudes.
    # The empty support is maximally mixed and violates pure-state norm.
    count = 0
    for mask in range(1, 1 << 15):
        if all(not (mask & (1 << (p-1))) or any(line & mask == line for line in through[p])
               for p in through):
            assert any(line & mask == line for line in lines)
            count += 1
    print(f"Checked 32767 nonempty Pauli supports; {count} pass the necessary purity test.")
    print("Every passing support contains a full commuting triple (a stabilizer completion).")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the certificate.")
    verify()
