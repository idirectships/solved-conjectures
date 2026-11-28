"""Exhaustive comparison of three exact recognizers. Requires NetworkX."""
from functools import cache
import networkx as nx


def rooted(adj, v, parent=-1):
    return tuple(sorted(rooted(adj, u, v) for u in adj[v] if u != parent))


def canonical(adj):
    return min(rooted(adj, v) for v in range(len(adj)))


def grow(nmax, singles):
    """Store rooted isomorphism types, retaining the last label as root."""
    states = [set() for _ in range(nmax + 1)]
    accepted = [set() for _ in states]
    for n in range(1, nmax + 1):
        for size in range(1 if singles else 2, n + 1):
            for entry in range(size):
                for end in range(size):
                    if end == entry and size > 1:
                        continue
                    for prev in states[n-size] if size < n else [None]:
                        def build(v, parent):
                            kids = [build(w, v) for w in (v-1, v+1)
                                    if 0 <= w < size and w != parent]
                            if v == entry and prev is not None:
                                kids.append(prev)
                            return tuple(sorted(kids))
                        states[n].add(build(end, -1))
        for tree in states[n]:
            adj = []

            def unpack(node, parent):
                v = len(adj)
                adj.append([])
                if parent >= 0:
                    adj[parent].append(v)
                    adj[v].append(parent)
                for child in node:
                    unpack(child, v)
            unpack(tree, -1)
            accepted[n].add(canonical(adj))
    return accepted


def by_cut(adj, singles):
    """Peel a terminal path component, preserving the incoming port."""
    n = len(adj)
    full = (1 << n) - 1
    neighbors = [sum(1 << w for w in row) for row in adj]

    def component(v, parent):
        return (1 << v) | sum(component(w, v) for w in adj[v] if w != parent)

    cuts = [(a, b, component(a, b)) for a, row in enumerate(adj) for b in row]

    @cache
    def is_path(mask):
        return (singles or bin(mask).count("1") >= 2) and all(
            bin(mask & ns).count("1") <= 2 for v, ns in enumerate(neighbors)
            if (mask >> v) & 1)

    @cache
    def peel(mask, entry):
        if is_path(mask):
            return True
        for a, b, side in cuts:
            if mask & (1 << a) and mask & (1 << b):
                left = mask & side
                if entry >= 0 and not left & (1 << entry):
                    continue
                if entry == a and bin(left).count("1") > 1:
                    continue
                if is_path(left) and peel(mask ^ left, b):
                    return True
        return False
    return peel(full, -1)


def replay(g, spine, groups):
    """Build the source's numeric graph, then transport it back to vertex names."""
    on_spine = set(spine)

    def arm(v):
        trail = []
        prev = v
        candidates = [w for w in g[v] if w not in on_spine]
        while candidates:
            w, = candidates
            trail.append(w)
            candidates = [u for u in g[w] if u != prev]
            prev = w
        return trail

    names = []
    numbered_edges = []
    for group in groups:
        a, b = group[0], group[-1]
        if a == b:
            assert len(group) == 1 and not arm(a)
            path = labels = [a]
        else:
            assert all(not arm(v) for v in group[1:-1])
            path = list(reversed(arm(a))) + group + arm(b)
            labels = [a] + [v for v in path if v not in (a, b)] + [b]
        shift = len(names)
        number = {v: shift + j for j, v in enumerate(labels, 1)}
        if shift:
            numbered_edges.append((shift, shift + 1))
        numbered_edges.extend((number[u], number[v]) for u, v in zip(path, path[1:]))
        names.extend(labels)
    assert len(names) == len(g) and set(names) == set(g)
    actual = sorted(tuple(sorted((names[i-1], names[j-1]))) for i, j in numbered_edges)
    assert actual == sorted(tuple(sorted(edge)) for edge in g.edges)


def by_spine(g, singles):
    """Try simple spines and replay a numeric-label certificate on success."""
    if max(dict(g.degree()).values()) > 3:
        return False
    for start in g:
        for end, path in nx.single_source_shortest_path(g, start, cutoff=len(g)-1).items():
            if end < start:
                continue
            seen = set(path)
            if any(g.degree(v) > 2 for v in g if v not in seen):
                continue
            arms = [sum(w not in seen for w in g[v]) for v in path]
            if max(arms) > 1:
                continue
            groups = []
            stop = len(path)
            if stop % 2:
                i = next((i for i, count in enumerate(arms)
                          if count == 0 and (i % 2 == 1 or singles)), None)
                if i is None:
                    continue
                lo, hi = (i-1, i+2) if i % 2 else (i, i+1)
                groups.extend(path[j:j+2] for j in range(0, lo, 2))
                groups.append(path[lo:hi])
                start_pair = hi
            else:
                start_pair = 0
            groups.extend(path[j:j+2] for j in range(start_pair, stop, 2))
            assert singles or all(len(group) >= 2 for group in groups)
            replay(g, path, groups)
            return True
    return False


def avoids_obstructions(g):
    """K1,4 or a branch with a further cubic vertex in each direction."""
    if any(g.degree(v) > 3 for v in g):
        return False
    def contains_fork(v, prev):
        return g.degree(v) == 3 or any(contains_fork(w, v) for w in g[v] if w != prev)
    return all(not all(contains_fork(w, v) for w in g[v])
               for v in g if g.degree(v) == 3)


def determinant(matrix):
    """Fraction-free elimination with row pivoting."""
    m = [row.copy() for row in matrix]
    prev = sign = 1
    for k in range(len(m) - 1):
        if m[k][k] == 0:
            swap = next((j for j in range(k+1, len(m)) if m[j][k]), None)
            if swap is None:
                return 0
            m[k], m[swap] = m[swap], m[k]
            sign = -sign
        pivot = m[k][k]
        for i in range(k+1, len(m)):
            for j in range(k+1, len(m)):
                num = m[i][j] * pivot - m[i][k] * m[k][j]
                assert num % prev == 0
                m[i][j] = num // prev
        prev = pivot
    return sign * m[-1][-1] if m else 1


def author_example():
    g = nx.Graph()
    nx.add_path(g, [1,2,4,3])
    nx.add_path(g, [8,5,6,7,9])
    g.add_edge(4,5)
    def minor(drop):
        vs = [v for v in range(1,10) if v not in drop]
        return determinant([[int(g.has_edge(i,j)) for j in vs] for i in vs])
    assert [minor(s) for s in ([], [9], [1], [1,9])] == [0,1,0,0]
    print("Author join on nine vertices: phi = [[0,1],[0,0]]")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    author_example()
    counts = [1,1,1,2,3,6,11,23,47,106,235,551,1301,3159]
    nmax = len(counts)
    generated = [grow(nmax, mode) for mode in (False, True)]
    print("order  trees  strict  singleton-extended")
    for n, total in enumerate(counts, 1):
        stream = nx.nonisomorphic_trees(n) if n >= 2 else [nx.empty_graph(1)]
        seen = set()
        for g in stream:
            adj = [tuple(g[v]) for v in range(n)]
            key = canonical(adj)
            assert key not in seen
            seen.add(key)
            for single, family in enumerate(generated):
                cut = by_cut(adj, bool(single))
                spine = by_spine(g, bool(single))
                assert (key in family[n]) == cut == spine, (n, single, key)
                if single:
                    assert spine == avoids_obstructions(g)
        assert len(seen) == total
        assert all(family[n] <= seen for family in generated)
        print(n, total, *(len(f[n]) for f in generated), flush=True)
    print("Trees checked under both conventions:", sum(counts))


if __name__ == "__main__":
    main()
