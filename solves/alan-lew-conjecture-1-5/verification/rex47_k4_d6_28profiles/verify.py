#!/usr/bin/env python3
"""Integer spectral bounds for the dimension-six REX-46 residual."""
from functools import cache
from itertools import accumulate, combinations, product
from math import isqrt

S = 256


def require(test):
    if not test:
        raise ArithmeticError("certificate failed")


def up(x, y):
    return -(-x // y)


def root(x):
    n = isqrt(x)
    return n + (n*n < x)


def bonus(j):
    return j*(j-1)//2


@cache
def tilt(g, energy):
    """Four-plane occupation estimate. Both gaps and trial slopes are scaled."""
    slopes = []
    for lo, hi in zip(g, g[1:]):
        rise, width = hi-lo, 1
        while slopes and slopes[-1][0]*width < rise*slopes[-1][1]:
            prev, count = slopes.pop()
            rise += prev
            width += count
        slopes.append((rise, width))
    best = max(g) + root((len(g)-1)*energy)
    for z in range(S//2, 20*S+1, S//2):
        bound = g[0] + up(energy, z)
        for rise, width in slopes:
            v = width*z
            if rise >= v:
                bound += rise
            elif rise > -v:
                bound += up((rise+v)**2, 4*v)
        best = min(best, bound)
    return best


def border(x, y, energy):
    return up(x+y+root((x-y)**2+4*energy), 2)


def suffix(n):
    # Largest remaining book <= 4. Interlace after each coordinate deletion.
    radii = [2*S+root((2*(n-i)-1)*S*S) for i in range(4)]
    return (0,)+tuple(min(v, (n+bonus(j))*S)
                      for j, v in enumerate(accumulate(radii), 1))


@cache
def book(a, n, w):
    sub = suffix(n)
    best = [0]*5
    for singles in range(w+1):
        mean = up(singles*S*S, a)
        energy = (2*w-singles)*S*S - singles*S*S//a
        contrast = [tilt(sub[:j+1], energy) for j in range(5)]
        for j in range(1, 5):
            best[j] = max(best[j], border(contrast[j], a*S+contrast[j-1], mean))
    return tuple(best)


def composition(n):
    if not n:
        yield ()
    for i in range(1,n+1):
        for tail in composition(n-i):
            yield (i,)+tail


@cache
def near(a, q, w, r):
    return tuple(min(x,(a+q-r+bonus(j))*S) for j,x in enumerate(book(a,q-r,w)))


def cut(a,q,w,r,e,small):
    pre = near(a,q,w,r)
    return tilt(tuple(pre[4-i]+v for i,v in enumerate(small)),e*S*S) <= (a+q+6)*S


@cache
def pair_types(w, l, e):
    # Common ridge, two private endpoints, then the other first-spine labels.
    ridge = 63
    first, second = ridge | 64, ridge | 128
    found = set()
    for c in range(7):
        for flags in range(4):
            outside = 6-c-flags.bit_count()
            if outside < 0:
                continue
            spine = (1 << c)-1 | flags << 6 | ((1 << outside)-1) << 8
            def misses(f):
                return (spine & ~f).bit_count()
            if max(misses(first),misses(second)) > 3:
                continue
            # At most two additional positive pages since the suffix cap is four.
            positive = [ridge | (1 << i) for i in (*range(8,8+outside),14,15)]
            negative = [(first | second) ^ (1 << i) for i in range(6)]
            positive = [f for f in positive if 1 <= misses(f) <= 2]
            negative = [f for f in negative if 1 <= misses(f) <= 2]
            for common in range(max(0,e-l),e//2+1):
                for p in range(min(2,common)+1):
                    h = common-p
                    for plus in combinations(positive,p):
                        for minus in combinations(negative,h):
                            used = (first,second)+plus+minus
                            deficit = sum(max(0,4-sum(not f & (1 << i) for f in used))
                                          for i in range(14) if spine & (1 << i))
                            if deficit <= w+2*(l-common):
                                found.add((p,h))
    return tuple(sorted(found))


def pair_cut(a,q,w,l,e):
    # Nonadjacent terminals have both levels one.
    require(cut(a,q,w,2,e,(0,S,2*S)))
    require(not pair_types(w,l,e))


def signed_triples():
    # Sylvester's criterion at 5/2. Switches preserve the edge-sign product.
    checked = 0
    for x,y,z in product((-1,0,1),repeat=3):
        if x*y*z == 1:
            continue
        require(9-4*x*x > 0 and 27-12*(x*x+y*y+z*z)-16*x*y*z > 0)
        checked += 1
    return checked


def finish(a,q,w,l,r):
    # Try the unrestricted cut for every possible number of crossings.
    small = tuple([0]+[(r+bonus(i))*S for i in range(1,r+1)])
    counts = [0]*4
    for e in range(l*r+1):
        if cut(a,q,w,r,e,small):
            counts[0] += 1
        elif r == 1:
            require(l == e)
            for m in range(1,4):
                # Every gateway is adjacent to this terminal facet.
                extra = min(1,2-(m-1))
                require(w+2*l+m < 24 or w+l*extra < 4*(6-m))
            counts[1] += 1
        elif r == 2:
            pair_cut(a,q,w,l,e)
            counts[2] += 1
        else:
            require(r == 3 and e > 2*l+1)
            require(cut(a,q,w,r,e,(0,5*S//2,4*S,6*S)))
            counts[3] += 1
    return counts


def profile(a,q):
    routes = [0]*6
    for w in range(q+1):
        if book(a,q,w)[4] <= (a+q+6)*S:
            routes[0] += 1
            continue
        for layers in composition(q-w):
            if any(n<2 for n in layers[:-1]):
                continue
            if len(layers)>=2 and layers[-2]+layers[-1]<5:
                continue
            if q+sum(i*n for i,n in enumerate(layers,1))<24:
                continue
            require(len(layers)==2)
            l,r = layers
            routes[1] += 1
            for i,amount in enumerate(finish(a,q,w,l,r),2):
                routes[i] += amount
    return routes


def run():
    print("dimension 6 rank 4 scale 256")
    print("non-book signed triple matrices", signed_triples())
    print("columns t b a u g f | book-widths layer-shapes ordinary singleton pair triple")
    total = 0
    for t,b,g,lo,hi in ((5,2,4,8,18),(6,3,3,7,7),(6,3,4,7,22)):
        for a in range(lo,hi+1):
            q = 4+g+3+t
            print(t,b,a,4,g,3,"|",*profile(a,q))
            total += 1
    require(total==28)
    print("profiles 28 excluded 28 remaining 0")
    print("[WHOLE d=6 k=4 CLOSED]")


if __name__ == '__main__':
    run()
