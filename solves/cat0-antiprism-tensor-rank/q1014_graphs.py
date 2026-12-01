import itertools
def _norm(E): return sorted({tuple(sorted(e)) for e in E})
def circ(n, S): return n, _norm([(i,(i+s)%n) for i in range(n) for s in S])
def cubocta():
    V=sorted({p for a in itertools.product([-1,0,1],repeat=3) if sorted(map(abs,a))==[0,1,1] for p in [a]})
    E=[(i,j) for i in range(12) for j in range(i+1,12) if sum(x*y for x,y in zip(V[i],V[j]))==1]
    return 12,E
GRAPHS={'A5':lambda:circ(10,[1,2]),'C10_13':lambda:circ(10,[1,3]),'Cubocta':cubocta,
        'A6':lambda:circ(12,[1,2]),'C14_13':lambda:circ(14,[1,3]),'A7':lambda:circ(14,[1,2])}
