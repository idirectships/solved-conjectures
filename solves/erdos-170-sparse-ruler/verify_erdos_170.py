"""Exact certificate and constructive all-span family for Erdős problem 170."""

import argparse
import ast
from fractions import Fraction
from functools import lru_cache
from itertools import pairwise, product
from math import isqrt
from pathlib import Path


class CertificateError(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CertificateError(message)


def weights():
    data = (Path(__file__).with_name("weights.txt")).read_text().split()
    mesh, start, scale, atom, *bins = map(int, data)
    return mesh, start, scale, atom, bins


def check_weights():
    mesh, start, scale, atom, knots = weights()
    height = 2 * start + mesh
    require(min(start, mesh, scale) > 0 and len(knots) == height + 2, "geometry")
    require(min(atom, *knots) >= 0, "negative density")
    # Two values at the jump. Each pair gives the endpoints of one affine cell.
    cells = []
    for i in range(height):
        k = i + (i >= start)
        cells.append((knots[k], knots[k + 1]))
    prefix = [0]
    for left, right in cells:
        prefix.append(prefix[-1] + 4 * (left + right))

    def integral(x):
        """8 * mesh * scale times the integral up to x/(2*mesh), clipped."""
        if x <= 0:
            return 0
        if x >= 2 * height:
            return prefix[-1]
        cell, half = divmod(x, 2)
        left, right = cells[cell]
        return prefix[cell] + 4 * half * left + (right - left) * half**2

    threshold = 16 * mesh * scale
    certificate = []
    for i, (left, right) in enumerate(cells):
        values = []
        for half in (0, 1, 2):
            d = 2 * i + half
            point = (2 - half) * left + half * right + 2 * atom * (i >= start)
            up = integral(2 * height - d) - integral(2 * start - d)
            down = integral(2 * height + d) - integral(2 * start + d)
            values.append(4 * mesh * point + up + down)
        lo, mid, hi = values
        coefficients = (2 * lo, 4 * mid - lo - hi, 2 * hi)
        smallest = min(coefficients)
        require(smallest > threshold, f"Bernstein certificate failed at cell {i}")
        certificate.append(coefficients)

    total = (2 * (mesh + height - start) * scale + 2 * mesh * atom
             + sum(left + right for left, right in cells))
    ratio = Fraction(total**2, 8 * mesh * height * scale**2)
    require(ratio == FAMILY_LIMIT < Fraction(291731, 100000) < Fraction(73, 25), "cost")
    minimum = min(map(min, certificate))
    require(minimum == threshold + 20936, "Bernstein margin")
    print(f"{3 * height} Bernstein coefficients; minimum {minimum} > {threshold}")
    print(f"squared cost {ratio}")
    return certificate


def check_actual_minimum(certificate):
    # Independent half-cell trapezoids followed by exact quadratic minimization.
    mesh, start, scale, atom, knots = weights()
    height = 2 * start + mesh
    half_mass = []
    samples = []
    # Read the two continuous runs separately. Pair adjacent knots only
    # within a run, carrying the atom along with the right-hand run.
    for run, bonus in ((knots[:start + 1], 0), (knots[start + 1:], atom)):
        for left, right in pairwise(run):
            half_mass.extend((3 * left + right, left + 3 * right))
            samples.append((2 * left + 2 * bonus, left + right + 2 * bonus,
                            2 * right + 2 * bonus))
    best = None
    for i, points in enumerate(samples):
        values = []
        for k, point in enumerate(points):
            d = 2 * i + k
            area = sum(mass * ((2 * start <= u + d < 2 * height)
                               + (2 * start <= u - d < 2 * height))
                       for u, mass in enumerate(half_mass))
            values.append(Fraction(4 * mesh * point + area,
                                   8 * mesh * scale))
        lo, mid, hi = values
        quadratic = 2 * (lo - 2 * mid + hi)
        linear = hi - lo - quadratic
        # The middle Bernstein coefficient follows from the slope at zero.
        coefficients = (lo, lo + Fraction(linear, 2), hi)
        require(tuple(16 * mesh * scale * b for b in coefficients) == certificate[i],
                f"independent Bernstein mismatch at cell {i}")
        least = min(lo, hi)
        if quadratic > 0 and 0 < -linear < 2 * quadratic:
            least = min(least, lo - Fraction(linear**2, 4 * quadratic))
        require(least >= 1 + Fraction(2617, 512000000000), f"witness bound at cell {i}")
        best = least if best is None else min(best, least)
    require(best - 1 == Fraction(78055007, 13686272000000000), "quadratic minimum")
    print(f"independent exact minimum witness surplus {best - 1}")


def ceil_root(n):
    return 1 + isqrt(n - 1) if n else 0


def prime_factors(n):
    factors = []
    trial = 2
    while trial * trial <= n:
        if n % trial == 0:
            factors.append(trial)
            while n % trial == 0:
                n //= trial
        trial += 1
    if n > 1:
        factors.append(n)
    return factors


def block_prime(capacity):
    p = (1 + isqrt(1 + 4 * capacity)) // 2
    while p >= 2 and prime_factors(p) != [p]:
        p -= 1
    return p


def axis_digits(modulus):
    step = ceil_root(modulus)
    return set(range(step)) | {j % modulus for j in range(0, modulus + step, step)}


@lru_cache(maxsize=32)
def cyclic_digits(p):
    factors = prime_factors(p - 1)
    generator = next(g for g in range(1, p)
                     if all(pow(g, (p - 1) // f, p) != 1 for f in factors))

    def crt(a, b):
        return b + p * ((a - b) % (p - 1))

    digits = {crt(i, pow(generator, i, p)) for i in range(p - 1)}
    digits.update(crt(a, 0) for a in axis_digits(p - 1))
    digits.update(crt(0, b) for b in axis_digits(p))
    return frozenset(digits)


CARRIES = (0, 1)


def bernstein_certificate():
    # Verify the change of basis on 1,u,u². Linearity gives every quadratic.
    for power in range(3):
        start = int(power == 0)
        mid = Fraction(1, 2)**power
        end = 1
        middle = 2 * mid - Fraction(start + end, 2)
        monomials = (start, 2 * (middle - start), start - 2 * middle + end)
        require(monomials == tuple(int(i == power) for i in range(3)), "Bernstein basis")


def coefficient_certificate():
    # Symbols ordered as (j*v, r, v).  For fine difference r-c*v the
    # required coarse difference is j+c.  Coefficients prove the identities.
    require(set(CARRIES) == {0, 1}, "carry alternatives")
    for carry in CARRIES:
        coarse = (1, 0, carry)
        fine = (0, 1, -carry)
        require(tuple(a + b for a, b in zip(coarse, fine)) == (1, 1, 0), "carry")
    # Inductive digit identity. The two sides below have coefficients on
    # (low residue, initial carry, current carry * place, digit * place,
    # next carry * base * place). This cancellation works at every place.
    previous = (1, 1, -1, 0, 0)
    digit = (0, 0, 1, 1, -1)
    require(tuple(a + b for a, b in zip(previous, digit)) == (1, 1, 0, 1, -1),
            "fold telescoping")
    # A patched cell [b,b+s-1] ends at e=b+s-1. For d=b+i, 0<=i<s,
    # the lower mark is s-1-i. These are coefficients of (b,s,1,i).
    end, lower = (1, 1, -1, 0), (0, 1, -1, -1)
    require(tuple(a - b for a, b in zip(end, lower)) == (1, 0, 0, 1), "patch")
    # Logical exhaustiveness for every band. j+1 exists exactly when nonterminal.
    for terminal, current, following in product((False, True), repeat=3):
        patched = terminal or not (current and following)
        for carry in CARRIES:
            available = (current, following)[carry]
            require(patched or (not terminal and available), "uncovered branch")


def coarse_differences(mask):
    differences = 0
    bits = mask
    while bits:
        bit = bits & -bits
        differences |= mask >> (bit.bit_length() - 1)
        bits -= bit
    return differences


def bad_bands(t, differences):
    full = (1 << (t - 1)) - 1
    good = full
    for carry in CARRIES:
        good &= differences >> carry
    return full ^ good


def best_template(n):
    best = None
    for t in range(2 if n >= 3 else 1, (n + 1).bit_length()):
        p = block_prime((n + 1) // t)
        if p < 2:
            continue
        v = p * (p - 1)
        digits = len(cyclic_digits(p))
        tail = n + 1 - (t - 1) * v
        for mask in range((1 << (t - 1)) | 1, 1 << t, 2):
            bad = bad_bands(t, coarse_differences(mask))
            count = bad.bit_count()
            if t > 1 and count == t - 1:
                continue
            width = count * v + tail
            score = mask.bit_count() * digits + 2 * ceil_root(width) + count + 1
            if best is None or score < best[0]:
                best = (score, t, mask, bad, p, ceil_root(width))
    return best


def ruler(n):
    """Return the specified A_n, including the cardinality padding."""
    if n < 1:
        raise ValueError("span must be positive")
    score, t, mask, bad, p, step = best_template(n)
    v = p * (p - 1)
    marks = {j * v + c for j in range(t) if mask >> j & 1 for c in cyclic_digits(p)}
    marks.update(range(step))
    bands = [(j * v, (j + 1) * v - 1) for j in range(t - 1) if bad >> j & 1]
    bands.append(((t - 1) * v, n))
    for lo, hi in bands:
        marks.update(range(lo + step - 1, hi + 1, step))
        marks.add(hi)
    require(len(marks) <= score, "template score undercounts marks")
    target = isqrt(FAMILY_LIMIT.numerator * n // FAMILY_LIMIT.denominator)
    for j in range(n + 1):
        if len(marks) >= target:
            break
        marks.add(j)
    return marks


def brute(n, marks):
    require(all(0 <= a <= n for a in marks), f"mark outside span {n}")
    diffs = {a - b for a in marks for b in marks if a >= b}
    missing = next((d for d in range(n + 1) if d not in diffs), None)
    require(missing is None, f"span {n}, uncovered distance {missing}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true")
    options = parser.parse_args()
    tree = ast.parse(Path(__file__).read_text())
    require(not any(isinstance(x, ast.Constant) and isinstance(x.value, (float, complex))
                    for x in ast.walk(tree)), "noninteger numeric literal")
    require(not any(isinstance(x, ast.Div) for x in ast.walk(tree)), "inexact division")
    bernstein_certificate()
    certificate = check_weights()
    check_actual_minimum(certificate)
    coefficient_certificate()
    for p in (2, 3, 5, 7, 11, 17, 31):
        digits = cyclic_digits(p)
        v = p * (p - 1)
        require({(x-y) % v for x in digits for y in digits} == set(range(v)), "CRT digits")
    for n in (*range(1, 27), 94, *range(997, 1023), 65535):
        marks = ruler(n)
        if options.mutate and n == 997:
            marks.remove(1)
        brute(n, marks)
    print("Universal carry and patch certificates passed. Direct differences passed for 54 spans.")


FAMILY_LIMIT = Fraction(149366098869817523990409, 51200000000000000000000)

if __name__ == "__main__":
    try:
        main()
    except CertificateError as error:
        print(f"FAIL: {error}")
        raise SystemExit(1)
