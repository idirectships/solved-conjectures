"""Independent integer verifier. Run with python3 -B verify.py."""
from functools import cache
from itertools import combinations, permutations
from math import comb
from census import verify_minimum
from spectral import compound_pass, undecided


def require(condition):
    if not condition:
        raise ArithmeticError("certificate failed")


def graph(triangles):
    return tuple(sum(1 << j for j,u in enumerate(triangles) if (v & u).bit_count() == 2) for v in triangles)


def triples(n):
    return [sum(1<<v for v in s) for s in combinations(range(n), 3)]


def ridge_matrix(n, faces, signed=False):
    pairs = [sum(1<<v for v in s) for s in combinations(range(n),2)]
    index = {p:i for i,p in enumerate(pairs)}
    q = [[0]*len(pairs) for _ in pairs]
    for f in faces:
        vertices = [v for v in range(n) if f >> v & 1]
        column = [(index[f ^ (1<<v)], (-1)**j if signed else 1) for j,v in enumerate(vertices)]
        for i,a in column:
            for j,b in column:
                q[i][j] += a*b
    return q


def verify_spectrum(q, values):
    require(len(q) == len(values))
    # Check the annihilating polynomial and enough traces to recover multiplicities.
    rows = [[(j,x) for j,x in enumerate(r) if x] for r in q]
    p = [[int(i==j) for j in range(len(q))] for i in range(len(q))]
    expected = [1]*len(values)
    for root in sorted(set(values)):
        p = [[sum(x*p[h][j] for h,x in row) - root*p[i][j] for j in range(len(q))]
             for i,row in enumerate(rows)]
        expected = [a*(x-root) for a,x in zip(expected, values)]
        require(sum(p[i][i] for i in range(len(q))) == sum(expected))
    require(all(not any(row) for row in p))


def target(m,k):
    return m+2*k+comb(k,2)


def named(n, name, faces, positive_and_zeros):
    d = comb(n,2)
    spectrum = sorted(positive_and_zeros+[0]*(d-len(positive_and_zeros)), reverse=True)
    verify_spectrum(ridge_matrix(n,faces), spectrum)
    total, slacks = 0, []
    for k, value in enumerate(spectrum,1):
        total += value
        slacks.append(target(len(faces),k)-total)
    require(min(slacks) >= 0)
    print(f"family n={n} name={name} m={len(faces)} perron={spectrum[0]} min_slack={min(slacks)}")


def families():
    for n in range(4,13):
        t, d = triples(n), comb(n,2)
        named(n,"complete",t,[3*(n-2)]+[2*(n-3)]*(n-1)+[n-4]*(d-n))
        rank = comb(n-1,2)
        verify_spectrum(ridge_matrix(n,t,True),[n]*rank+[0]*(d-rank))
        star = [v for v in t if v & 1]
        named(n,"star",star,[2*n-3]+[n-2]*(n-2)+[1]*(len(star)-(n-1)))
        book = [v for v in t if v & 3 == 3]
        named(n,"book",book,[n]+[2]*(len(book)-1))
        if n==7:
            sts = [v for v in t if xor_labels(v) == 0]
        elif n==9:
            points = list(combinations(range(n),3))
            sts = [v for v,p in zip(t,points) if sum(i//3 for i in p)%3==0 and sum(i%3 for i in p)%3==0]
        else:
            continue
        require(all(sum(f&p == p for f in sts)==1 for p in (a|b for a,b in combinations([1<<i for i in range(n)],2))))
        named(n,"STS",sts,[3]*len(sts))


def xor_labels(mask):
    x = 0
    while mask:
        b = mask & -mask
        x ^= b.bit_length()
        mask ^= b
    return x


def witness():
    for t in range(9):
        faces = [3 | (1<<i) for i in range(4,4+t)] + [7,11,13,14]
        g = graph(faces)
        # B = I+A is 1 on the two overlapping clique blocks and zero elsewhere.
        groups = [0]*t+[1,1,2,2]
        require(all(((g[i] >> j & 1) + int(i==j)) == int(abs(u-v)<=1)
                    for i,u in enumerate(groups) for j,v in enumerate(groups)))
        require(compound_pass(g,2) == (t<=5))
        print(f"tetra_pages n={4+t} m={4+t} k=2 outcome={'pass' if t<=5 else 'violation'}")
        if t==6:
            x = [-2]*t+[7,7,-5,-5]
            norm = sum(a*a for a in x)
            quadratic = sum(x[i]*x[j]*(2*int(i==j)+(row>>j&1)) for i,row in enumerate(g) for j in range(len(g)))
            require((norm,quadratic)==(172,-4))
            certificate = g
    print("witness k=2 S2>=646/43 bound=15")
    return certificate


@cache
def unresolved(n,m,e2):
    # Compress the positive part of the full facet Gram matrix at each spectral breakpoint.
    N, d = comb(n,3), comb(n,2)
    levels = [(3*(n-2),1),(2*(n-3),n-1),(n-4,d-n)]
    remaining = []
    for k in range(2,min(m,d)+1):
        if not undecided(m,e2,k):
            continue
        bound = target(m,k)
        if any(k*t*N + m*sum(a*max(x-t,0) for x,a in levels) <= N*bound for t in [0]+[x for x,_ in levels]):
            continue
        remaining.append(k)
    return remaining


def charpoly(g):
    # Trace powers and Newton identities, using the facet adjacency matrix.
    m = len(g)
    neighbors = [[h for h in range(m) if row>>h&1] for row in g]
    p = [[int(i==j) for j in range(m)] for i in range(m)]
    traces, coeff = [0], [1]
    for j in range(1,m+1):
        p = [[sum(p[h][v] for h in row) for v in range(m)] for row in neighbors]
        traces.append(sum(p[i][i] for i in range(m)))
        value = -sum(coeff[j-h]*traces[h] for h in range(1,j+1))
        require(value%j==0)
        coeff.append(value//j)
    return coeff


def upper_grid(g, ranks):
    coeff = charpoly(g)
    # Count roots strictly above a dyadic point by signs of the shifted polynomial.
    # All roots are real, so Descartes' count is exact, including multiplicities.
    scale = 64
    scaled = [c*scale**i for i,c in enumerate(coeff)]
    @cache
    def above(t):
        shifted = scaled.copy()
        for i in range(1,len(shifted)):
            for j in range(len(shifted)-1,i-1,-1):
                shifted[j] += t*shifted[j-1]
        signs = [a>0 for a in shifted if a]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    upper = [0]
    for i in range(1,max(ranks)+1):
        lo,hi = -3*scale-1, (len(g)-1)*scale
        while hi-lo>1:
            mid = (lo+hi)//2
            if above(mid) >= i:
                lo = mid
            else:
                hi = mid
        upper.append(upper[-1]+hi)
    for k in ranks:
        if upper[k] > (len(g)-k+comb(k,2))*scale:
            require(compound_pass(g,k))


def check_graph(n,faces):
    g = graph(faces)
    ranks = unresolved(n,len(g),sum(x.bit_count() for x in g))
    if ranks:
        upper_grid(g,ranks)


def small():
    # Mark the entire orbit of each representative under permutations of the ground vertices.
    for n in range(4,7):
        faces = triples(n)
        index = {v:i for i,v in enumerate(faces)}
        maps = []
        for p in permutations(range(n)):
            images = [1<<index[sum(1<<p[j] for j in range(n) if v>>j&1)] for v in faces]
            chunks = []
            for start in range(0,len(faces),5):
                block = images[start:start+5]
                chunks.append([sum(v for j,v in enumerate(block) if mask>>j&1) for mask in range(1<<len(block))])
            maps.append(chunks)
        seen = bytearray(1<<len(faces))
        count = 0
        for mask in range(len(seen)):
            if seen[mask]:
                continue
            count += 1
            check_graph(n,[v for j,v in enumerate(faces) if mask>>j&1])
            pieces = [(mask>>i)&31 for i in range(0,len(faces),5)]
            for chunks in maps:
                seen[sum(chunk[b] for chunk,b in zip(chunks,pieces))] = 1
        require(all(seen))
        print(f"exhaustive n={n} labeled={len(seen)} orbits={count}")
    state = 20261130
    for n in range(7,13):
        faces = triples(n)
        for case in range(32):
            sample = []
            for v in faces:
                state = (1664525*state+1013904223) & 0xffffffff
                if state>>24 < 4+8*case:
                    sample.append(v)
            check_graph(n,sample)
        print(f"sample n={n} cases=32")


if __name__ == "__main__":
    families()
    g = witness()
    verify_minimum(g)
    small()
    for m in range(6,21):
        require(all(not undecided(m,2*e,6) for e in range(comb(m,2)+1)))
    print("n<=9 k>=6 certified by full Gram compression and small trace bounds")
    print("[WHOLE PROBLEM SOLVED] literal universal bound is false")
