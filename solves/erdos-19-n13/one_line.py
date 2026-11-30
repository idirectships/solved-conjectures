"""Verify optimal one-line colorings and the cyclic interval construction."""
from collections import Counter
from itertools import combinations


def require(ok):
    if not ok:
        raise ValueError('invalid one-line construction')


def optimum(n, b):
    s = n-b
    if not s:
        return 1
    if s % 2 or b*s > (n-2)*(2*(b//2)):
        return n
    return n-1


def balanced_matchings(rounds):
    while True:
        small = min(rounds, key=len)
        large = max(rounds, key=len)
        if len(large) <= len(small)+1:
            return
        # Each component of the union alternates between the two matchings.
        remaining = small | large
        while remaining:
            component = {min(remaining)}
            while True:
                vertices = set().union(*component)
                adjacent = {e for e in remaining if vertices.intersection(e)}
                if adjacent == component:
                    break
                component = adjacent
            if len(component & large) > len(component & small):
                small.symmetric_difference_update(component)
                large.symmetric_difference_update(component)
                break
            remaining -= component
        else:
            raise ValueError('missing alternating path')


def match_anchors(holes, b):
    # Pad the outside-point / palette-color graph to a b-regular bipartite multigraph.
    s = len(holes)
    k = s+b-2
    rows = [Counter(row) for row in holes]
    deficits = [c for c in range(k) for _ in range(b-sum(c in row for row in holes))]
    require(len(deficits) == (k-s)*b)
    rows.extend(Counter(deficits[i:i+b]) for i in range(0, len(deficits), b))
    for anchor in range(b):
        owner = [-1]*k

        def augment(u, visited):
            for c in rows[u]:
                if rows[u][c] and c not in visited:
                    visited.add(c)
                    if owner[c] == -1 or augment(owner[c], visited):
                        owner[c] = u
                        return True
            return False

        for u in range(k):
            require(augment(u, set()))
        for c, u in enumerate(owner):
            rows[u][c] -= 1
            if u < s:
                yield u, anchor, c


def construct(n, b):
    s = n-b
    k = optimum(n, b)
    if not s:
        return [(tuple(range(b)), 0)]
    if k == n:
        # B = [0,b). Its reflection in b-1 preserves both B and the complement.
        return [(tuple(range(b)), b-1)] + [
            ((x, y), (x+y) % n) for x, y in combinations(range(n), 2) if y >= b]
    # Here outside points have labels 0,...,s-1 and B has labels s,...,n-1.
    rounds = []
    for r in range(s-1):
        match = {(r, s-1)}
        for j in range(1, s//2):
            match.add(tuple(sorted(((r-j) % (s-1), (r+j) % (s-1)))))
        rounds.append(match)
    reserved = rounds.pop(0)
    rounds.extend(set() for _ in range((n-2)-len(rounds)))
    balanced_matchings(rounds)
    result = [(tuple(range(s, n)), n-2)] + [(e, n-2) for e in sorted(reserved)]
    holes = [list(range(n-2)) for _ in range(s)]
    for c, match in enumerate(rounds):
        for edge in sorted(match):
            result.append((edge, c))
            for u in edge:
                holes[u].remove(c)
    for u, anchor, c in match_anchors(holes, b):
        result.append(((u, s+anchor), c))
    return result


def check(n, b):
    assignment = construct(n, b)
    line = set(assignment[0][0])
    require(len(line) == b)
    expected = {tuple(sorted(line))} | {
        e for e in combinations(range(n), 2) if not line.issuperset(e)}
    k = optimum(n, b)
    used = [set() for _ in range(k)]
    for edge, c in assignment:
        require(edge in expected and 0 <= c < k and used[c].isdisjoint(edge))
        expected.remove(edge)
        used[c].update(edge)
    require(not expected and all(used))
    return k


def check_circular_intervals(n):
    # Any compatible pair of potential edges may coexist in a linear hypergraph.
    colors = {1 << x | 1 << y: (x+y) % n for x, y in combinations(range(n), 2)}
    for length in range(3, n):
        for start in range(n):
            edge = sum(1 << ((start+j) % n) for j in range(length))
            colors[edge] = (2*start+length-1) % n
    if n > 2:
        colors[(1<<n)-1] = 0
    classes = [[] for _ in range(n)]
    for edge, c in colors.items():
        require(all((edge & other).bit_count() != 1 for other in classes[c]))
        classes[c].append(edge)


if __name__ == '__main__':
    cases = 0
    for n in range(2, 33):
        for b in range(2, n+1):
            index = check(n, b)
            cases += 1
            if n == 13:
                print(f'n 13 line {b} exact_index {index}')
    print(f'constructed_and_checked {cases} largest_order 32')
    for n in range(2, 33):
        check_circular_intervals(n)
    print('circular_interval_templates_checked orders 2 through 32')
