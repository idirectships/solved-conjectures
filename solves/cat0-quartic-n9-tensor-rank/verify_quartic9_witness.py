#!/usr/bin/env python3
# Exact check that a rational P is (a) in [0,1], symmetric, zero diagonal, (b) triangle-feasible, (c) STRICTLY copositive M=J-2P
# (no support S with nonsingular M_S whose solution of M_S v=1 is all negative; no singular M_S), and prints sum_E P.
# usage: python3 -I -S verify_quartic9_witness.py WITNESS.txt BOUND_NUM BOUND_DEN   (zero floats)
import sys, itertools
from fractions import Fraction as F
def solve(A, b):
    n=len(A); M=[r[:]+[b[i]] for i,r in enumerate(A)]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; pv=M[c][c]; M[c]=[x/pv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
L=open(sys.argv[1]).read().split('\n'); h=L[0].split(); name=h[1]; n=int(h[2]); m=int(h[3])
E=[tuple(map(int,L[1+k].split())) for k in range(m)]
P=[[F(x) for x in L[1+m+i].split()] for i in range(n)]
ok=True
for i in range(n):
    assert P[i][i]==0
    for j in range(n):
        assert P[i][j]==P[j][i] and 0<=P[i][j]<=1
for i,j,k in itertools.permutations(range(n),3):
    if j<k: assert P[i][j]+P[i][k]>=P[j][k]
Mx=[[1-2*P[i][j] for j in range(n)] for i in range(n)]
chk=sing=bad=0
for sz in range(1,n+1):
    for S in itertools.combinations(range(n),sz):
        chk+=1; v=solve([[Mx[i][j] for j in S] for i in S],[F(1)]*sz)
        if v is None: sing+=1
        elif all(x<0 for x in v): bad+=1
val=sum(P[i][j] for i,j in E); B=F(int(sys.argv[2]),int(sys.argv[3]))
print('%s Zhou witness: n=%d supports=%d singular=%d violated=%d'%(name,n,chk,sing,bad))
print('triangle rows OK, entries in [0,1], symmetric')
print('sum_E P = %s > bound %s : %s'%(val,B,val>B))
print('STRICTLY COPOSITIVE WITNESS VERIFIED' if (bad==0 and sing==0 and val>B) else 'FAILED')
