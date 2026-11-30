"""Facet-count minimality by orderly enumeration of possible overlap graphs."""
from itertools import combinations
from math import comb
from spectral import bad_ranks, undecided, compound_pass


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def canonical(rows):
    """Individualize and refine; skip only vertices interchanged by a transposition."""
    def refine(cells):
        while True:
            refined = []
            for cell in cells:
                if cell & (cell - 1) == 0:
                    refined.append(cell)
                    continue
                groups = {}
                for i in bits(cell):
                    key = tuple((rows[i] & c).bit_count() for c in cells)
                    groups[key] = groups.get(key, 0) | 1 << i
                refined.extend(groups[key] for key in sorted(groups))
            if len(refined) == len(cells):
                break
            cells = refined
        for j, cell in enumerate(cells):
            if cell & (cell - 1):
                options = []
                seen = []
                for i in bits(cell):
                    if any((rows[i] ^ rows[h]) & ~(1 << i | 1 << h) == 0 for h in seen):
                        continue
                    seen.append(i)
                    options.append(refine(cells[:j] + [1 << i, cell ^ (1 << i)] + cells[j+1:]))
                return min(options)
        order = [c.bit_length() - 1 for c in cells]
        return tuple(sum(1 << j for j, v in enumerate(order) if rows[u] & (1 << v)) for u in order)
    return refine([(1 << len(rows)) - 1])


def possible(rows, nine_vertices):
    # Common neighbors of an adjacent pair induce two disjoint cliques,
    # one of order at most two. For a nonedge they induce a subgraph of C4.
    for i, row in enumerate(rows):
        for j in range(i):
            common = rows[j] & row
            count = common.bit_count()
            if count < 3:
                continue
            if row >> j & 1:
                a = common & -common
                part = a | (common & rows[a.bit_length() - 1])
                other = common ^ part
                if nine_vertices and max(part.bit_count(), other.bit_count()) + 2 > 7:
                    return False
                if min(part.bit_count(), other.bit_count()) > 2:
                    return False
                for block in (part, other):
                    if any((rows[v] & common) != block ^ (1 << v) for v in bits(block)):
                        return False
            else:
                if count > 4:
                    return False
                degrees = [(rows[v] & common).bit_count() for v in bits(common)]
                if count == 4 and degrees != [2]*4:
                    return False
                if count == 3 and sorted(degrees) != [1,1,2]:
                    return False
    return True


def extensions(graphs, size, lower, upper):
    result = set()
    for g in graphs:
        edges = sum(row.bit_count() for row in g)//2
        minimum = min(map(int.bit_count, g), default=-1)
        for d in range(max(0, lower-edges), min(size-1, minimum+1, upper-edges)+1):
            forced = sum(1 << i for i, row in enumerate(g) if row.bit_count() < d)
            if forced.bit_count() > d:
                continue
            available = ((1 << (size-1)) - 1) ^ forced
            for more in combinations(bits(available), d-forced.bit_count()):
                mask = forced | sum(1 << i for i in more)
                h = tuple(row | ((mask >> i & 1) << (size-1)) for i, row in enumerate(g)) + (mask,)
                if possible(h, size > 10):
                    result.add(canonical(h))
    return result


def shifted_maxima():
    triples = list(combinations(range(9), 3))
    predecessors, neighbors = [], []
    for i, v in enumerate(triples):
        parents = [v[:j]+(v[j]-1,)+v[j+1:] for j in range(3) if v[j] > (v[j-1]+1 if j else 0)]
        predecessors.append(sum(1 << triples.index(w) for w in parents))
        neighbors.append(sum(1 << j for j, w in enumerate(triples[:i]) if len(set(w) & set(v)) == 2))
    maxima = [0]*(len(triples)+1)

    def visit(i, chosen, facets, edges):
        if i == len(triples):
            maxima[facets] = max(maxima[facets], edges)
            return
        visit(i+1, chosen, facets, edges)
        if chosen & predecessors[i] == predecessors[i]:
            visit(i+1, chosen | (1 << i), facets+1, edges+(chosen & neighbors[i]).bit_count())
    visit(0, 0, 0, 0)
    return maxima


def verify_minimum(witness):
    maxima = shifted_maxima()
    upper = [comb(m,2) if m<=10 else e for m,e in enumerate(maxima)]
    infinity = 10**6
    lower = [infinity]*len(upper)
    for m in range(2, len(upper)):
        ranks = range(2, m+1) if m<=10 else [2]
        lower[m] = next((e for e in range(upper[m]+1) if any(undecided(m,2*e,k) for k in ranks)), infinity)
    last = max(m for m in range(len(lower)) if lower[m] < infinity)
    for m in range(last, 1, -1):
        if lower[m] < infinity:
            lower[m-1] = min(lower[m-1], lower[m] - 2*lower[m]//m)
    graphs = {()}
    target = canonical(witness)
    for m in range(1, last+1):
        graphs = extensions(graphs, m, lower[m], upper[m])
        violations = []
        for g in graphs:
            if m<=10:
                ranks = bad_ranks(g)
            else:
                hard = undecided(m, sum(x.bit_count() for x in g), 2)
                ranks = [2] if hard and not compound_pass(g,2) else []
            if ranks:
                violations.append((g,ranks))
        expected = [(target,[2])] if m==10 else []
        if violations != expected:
            raise ArithmeticError((m, violations))
        print(f"census m={m} candidates={len(graphs)} violating={len(violations)}")
    print(f"rank2 n<=9 last_unresolved_size_before_census={last}")
