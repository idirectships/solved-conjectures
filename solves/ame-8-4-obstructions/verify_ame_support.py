"""Necessary support and affine-span bounds for any complex AME(8,4)."""
from fractions import Fraction as F
from itertools import combinations
from math import comb


def span(basis):
    elements = {0}
    for v in basis:
        elements |= {x ^ v for x in elements}
    return elements


def atom_bound():
    # Six outcomes after conditioning on two fixed sites. These remaining
    # outcomes are pairwise uniform. T counts matches with a target word.
    # Compute E[(T-1)(T-2)] from its falling-factorial coefficients.
    values = [(t-1)*(t-2) for t in range(7)]
    assert values == [2, 0, 0, 2, 6, 12, 20]
    expectation = F(6*5, 4**2) - 2*F(6, 4) + 2
    independent_check = sum(F(comb(6,t)*3**(6-t), 4**6)*v
                            for t,v in enumerate(values))
    assert independent_check == expectation == F(7, 8)
    bound = F(1, 16)*expectation/values[6]
    assert bound == F(7, 2560) < F(1, 256)
    assert 2*256 == 512
    print(f"Product probability <= {bound}; at least two entries per four-site fibre, support >= 512.")


def first_six_lines():
    # Six maps F2^3 -> F2^2 with the six specified, distinct 1D kernels.
    columns = []
    for kernel in range(1, 7):
        orthogonal = [u for u in range(1, 8) if (u & kernel).bit_count() % 2 == 0]
        columns.extend(orthogonal[:2])
    relations = [sum(((u >> i) & 1) << j for j,u in enumerate(columns)) for i in range(3)]
    K = span(relations)
    assert len(K) == 8
    assert all(sum(bool(x & (3 << (2*i))) for i in range(6)) >= 5 for x in K-{0})

    # The least binary integer in each coset implements a linear section
    # (equivalently, clearing the leading bits of an echelon basis).
    quotient = {min(x ^ k for k in K) for x in range(1 << 12)}
    assert len(quotient) == 512
    vectors = [min((1 << i) ^ k for k in K) for i in range(12)]
    assert span(vectors) == quotient
    lines = [tuple(vectors[2*i:2*i+2]) for i in range(6)]
    assert all(len(span(sum(four, ()))) == 256 for four in combinations(lines, 4))
    return quotient, lines


def extensions(space, lines):
    # A further line works iff every nonzero point lies outside the span
    # of every old triple. Enumerate each binary line by two smallest points.
    banned = set().union(*(span(sum(triple, ())) for triple in combinations(lines, 3)))
    allowed = space - banned
    pairs = [(a,b) for a,b in combinations(sorted(allowed), 2)
             if b < (a ^ b) and (a ^ b) in allowed]
    return len(allowed), pairs


def affine_bound():
    # If the first six site lines spanned only eight dimensions, the
    # relation space would be 4D. Six disjoint kernels of dimension >=2
    # cannot fit. In the 9D case one kernel of dimension >=2 also fails.
    assert 6*(2**2-1) > 2**4-1
    assert (2**2-1) + 5 > 2**3-1
    space, lines = first_six_lines()
    points, seventh = extensions(space, lines)
    eighth_data = [extensions(space, lines+[line]) for line in seventh]
    assert (points, len(seventh)) == (45, 8)
    assert all(count == 0 and not possible for count, possible in eighth_data)
    print(f"Six sites: {points} extendible points, {len(seventh)} possible seventh lines.")
    print("Each seventh line leaves zero possible eighth points. Binary affine dimension >= 10.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to check the certificate.")
    atom_bound()
    affine_bound()
