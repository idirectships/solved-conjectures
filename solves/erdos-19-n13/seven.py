"""Exhaust the exceptional seven-point-line cases, with outside point 0 fixed."""
import sys
from itertools import combinations, permutations
from functools import cache
from collections import Counter
from math import factorial


def check(ok):
    if not ok:
        raise ValueError("invalid seven-point-line certificate")


def positions(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


PAIRS = list(combinations(range(1, 6), 2))
FULL = (1 << len(PAIRS))-1
BLOCKS = {s: sum(1 << i for i, (x, y) in enumerate(PAIRS) if s >> x & s >> y & 1)
          for s in range(2, 64, 2) if s.bit_count() >= 2}


def initial(case):
    if case == 0:  # Five outside-only pairs
        return [3, 5, 9, 17, 33], []
    if case == 1:  # The pair 05 is anchored
        return [3, 5, 9, 17], [33]
    if case == 2:  # Outside-only triple 012
        return [7, 9, 17, 33], []
    raise ValueError("case")


@cache
def maps(case):
    result = []
    for p in permutations(range(1, 6)):
        if case == 1 and p[4] != 5:
            continue
        if case == 2 and set(p[:2]) != {1, 2}:
            continue
        perm = (0, *p)
        result.append(tuple(sum(1 << perm[i] for i in positions(s)) for s in range(64)))
    return result


def orbit(key, case):
    traces = [tuple(positions(signature)) for signature in key]
    images = set()
    for p in maps(case):
        signatures = [sum(1 << p[t] for t in group) for group in traces]
        images.add((signatures[0], *sorted(signatures[1:])))
    return images


def reps(case):
    outside, attached = initial(case)
    active = [attached[:]] if attached else []
    masks = [33] if attached else []
    seen = set()
    choices = [list(s for s, ps in BLOCKS.items() if ps >> i & 1) for i in range(10)]

    def visit(left):
        if not left:
            signatures = [sum(1 << t for t in blocks) for blocks in active]
            signatures += [0]*(7-len(active))
            key = (sum(1 << t for t in outside), *sorted(signatures))
            if key not in seen:
                images = orbit(key, case)
                seen.update(images)
                yield min(images)
            return
        i = (left & -left).bit_length()-1
        for s in choices[i]:
            ps = BLOCKS[s]
            if ps & left != ps:
                continue
            rest = left ^ ps
            outside.append(s)
            yield from visit(rest)
            outside.pop()
            for j, mask in enumerate(masks):
                if mask & s:
                    continue
                masks[j] |= s
                active[j].append(s)
                yield from visit(rest)
                active[j].pop()
                masks[j] ^= s
            if len(active) < 7:
                active.append([s])
                masks.append(s)
                yield from visit(rest)
                active.pop()
                masks.pop()

    yield from visit(FULL ^ (1 if case == 2 else 0))


def expand(case, key):
    check(len(key) == 8 and all(0 <= v < 1 << 64 for v in key))
    check(list(key[1:]) == sorted(key[1:]))
    edges = [sum(1 << i for i in range(6, 13))]
    for j, group in enumerate(key):
        at_anchor = 0
        for s in positions(group):
            check(s.bit_count() >= 2)
            if j:
                check(not at_anchor & s)
                at_anchor |= s
            edges.append(s | (1 << (j+5) if j else 0))
    outside, anchored = initial(case)
    check({t for t in positions(key[0]) if t & 1} == set(outside))
    check(sorted(t for sig in key[1:] for t in positions(sig) if t & 1) == anchored)
    covered = set()
    for e in edges:
        ps = set(combinations(positions(e), 2))
        check(covered.isdisjoint(ps))
        covered.update(ps)
    check(all((x, y) in covered for x, y in combinations(range(6), 2)))
    for x in range(6):
        for y in range(6, 13):
            if (x, y) not in covered:
                edges.append((1 << x) | (1 << y))
    return sorted(edges)


def labeled_total(case):
    # Count all assignments to seven NAMED anchors. For each anchor choose a
    # disjoint collection of traces of size >=2 on the five remaining points.
    @cache
    def options(available, start=0):
        ans = [0]
        for s, ps in BLOCKS.items():
            if s >= start and s & available == s:
                ans.extend(ps | tail for tail in options(available ^ s, s+1))
        return tuple(ans)

    @cache
    def partitions(left):
        if not left:
            return 1
        pair = left & -left
        return sum(partitions(left ^ ps) for ps in BLOCKS.values()
                   if ps & pair and ps & left == ps)

    dp = {FULL ^ (1 if case == 2 else 0): 1}
    for anchor in range(7):
        after = Counter()
        available = 30 if case == 1 and anchor == 0 else 62
        for left, count in dp.items():
            for p in options(available):
                if p & left == p:
                    after[left ^ p] += count
        dp = after
    total = sum(count * partitions(left) for left, count in dp.items())
    return total * (7 if case == 1 else 1)


def verify(path):
    distinct = [set() for _ in range(3)]
    weights = [0]*3
    with open(path) as data:
        for line in data:
            case, *numbers = map(int, line.split())
            check(0 <= case < 3)
            key = tuple(numbers[:8])
            edges = expand(case, key)
            colors = numbers[8:]
            check(len(edges) == len(colors))
            classes = [0]*13
            for e, c in zip(edges, colors):
                check(0 <= c < 13 and not classes[c] & e)
                classes[c] |= e
            images = orbit(key, case)
            check(key == min(images) and key not in distinct[case])
            distinct[case].add(key)
            # Nonempty signatures are distinct because outer pairs are unique.
            weights[case] += len(images)*factorial(7)//factorial(key[1:].count(0))
    for case in range(3):
        check(weights[case] == labeled_total(case))
        print(f"seven case {case} representatives {len(distinct[case])} labeled {weights[case]}")


if __name__ == "__main__":
    if sys.argv[1:] == ["generate"]:
        for case in range(3):
            for key in reps(case):
                print(case, *key, "|", *expand(case, key))
    else:
        verify(sys.argv[1])
