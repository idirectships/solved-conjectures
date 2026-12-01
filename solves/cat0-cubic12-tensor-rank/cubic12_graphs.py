"""The 8 connected cubic graphs on 12 vertices tested (edge lists, 0-indexed)."""
def _norm(E): return sorted({tuple(sorted(e)) for e in E})
def gp(n, k):  # generalized Petersen GP(n,k): outer 0..n-1, inner n..2n-1
    return _norm([(i, (i+1) % n) for i in range(n)] + [(i, n+i) for i in range(n)] +
                 [(n+i, n+(i+k) % n) for i in range(n)])
def flower_snark_j3():  # J_3: centres c_i=i, a_i=3+i, b_i=6+i, d_i=9+i
    E = []
    for i in range(3):
        E += [(i, 3+i), (i, 6+i), (i, 9+i), (3+i, 3+(i+1) % 3)]
    E += [(6, 7), (7, 8), (9, 10), (10, 11), (8, 9), (11, 6)]  # b/d joined in one 6-cycle (twist)
    return 12, _norm(E)
def tietze():  # Petersen graph with one vertex replaced by a triangle
    # Petersen: outer 0-4 cycle, spokes, inner pentagram 5-9; replace vertex 0 by triangle x,y,z=10,11,0
    P = [(i, (i+1) % 5) for i in range(5)] + [(i, i+5) for i in range(5)] + [(5+i, 5+(i+2) % 5) for i in range(5)]
    E = [e for e in P if 0 not in e]
    E += [(10, 1), (11, 4), (0, 5), (10, 11), (11, 0), (0, 10)]
    return 12, _norm(E)
def durer(): return 12, gp(6, 2)
def prism6(): return 12, gp(6, 1)
def frucht():  # LCF [-5,-2,-4,2,5,-2,2,5,-2,-5,4,2]
    L = [-5, -2, -4, 2, 5, -2, 2, 5, -2, -5, 4, 2]
    return 12, _norm([(i, (i+1) % 12) for i in range(12)] + [(i, (i+L[i]) % 12) for i in range(12)])
def trunc_tetra():
    # vertices (v,w): v in 0..3, w != v ; (v,w) adjacent to (w,v) and to (v,w') for the other two w'
    V = [(v, w) for v in range(4) for w in range(4) if v != w]; ix = {p: i for i, p in enumerate(V)}
    E = [(ix[(v, w)], ix[(w, v)]) for v, w in V] + \
        [(ix[(v, w)], ix[(v, u)]) for v, w in V for u in range(4) if u not in (v, w) and w < u]
    return 12, _norm(E)
def franklin():
    # LCF [5,-5]^6 on a 12-cycle
    E = [(i, (i+1) % 12) for i in range(12)] + [(i, (i + (5 if i % 2 == 0 else -5)) % 12) for i in range(12)]
    return 12, _norm(E)
def bidiakis():
    # 12-cycle with chords 0-6, 1-5? use standard: cycle + (1,5),(2,10),(3,7),(4,8),(6,0)... via LCF [6,4,-4]^4
    L = [6, 4, -4]; E = [(i, (i+1) % 12) for i in range(12)] + [(i, (i + L[i % 3]) % 12) for i in range(12)]
    return 12, _norm(E)
GRAPHS = {'FlowerSnarkJ3': flower_snark_j3, 'Tietze': tietze, 'Durer': durer, 'Frucht': frucht,
          'TruncTetra': trunc_tetra, 'Franklin': franklin, 'Prism6': prism6, 'Bidiakis': bidiakis}
