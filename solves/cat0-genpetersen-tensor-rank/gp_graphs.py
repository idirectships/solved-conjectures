def _norm(E): return sorted({tuple(sorted(e)) for e in E})
def gp(n, k):
    return _norm([(i,(i+1)%n) for i in range(n)]+[(i,n+i) for i in range(n)]+[(n+i,n+(i+k)%n) for i in range(n)])
def heawood():
    return 14, _norm([(i,(i+1)%14) for i in range(14)]+[(i,(i+(5 if i%2==0 else -5))%14) for i in range(14)])
GRAPHS={'GP72':lambda:(14,gp(7,2)),'GP73':lambda:(14,gp(7,3)),'GP82':lambda:(16,gp(8,2)),
        'GP83':lambda:(16,gp(8,3)),'Heawood':heawood}
