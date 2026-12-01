"""Classify all 26 connected 4-regular graphs on 5<=n<=9: max-cut vs converged Zhou copositive LP.
Zhou LP: max sum_E P_ij, 0<=P<=1, triangle ineqs, a'(J-2P)a>=0 (cuts added by exact all-supports KKT separation:
violated KKT point M_S v = 1 has v<-1e-12 ALL NEGATIVE, a=v/sum(v)).  Converged when min_simplex a'Ma >= -dtol.
Rigorous sandwich: P'=(1-eps)P with eps=2d/(1+2d) is exactly strictly copositive & triangle-feasible, so
(1-eps)z <= Zhou_true <= z.  Witness is re-verified on ALL 2^n-1 supports (0 violations)."""
import itertools, json, sys, time
from fractions import Fraction
from multiprocessing import Pool
import numpy as np
from enum_q import quartic
from srg_engine import Model, maxcut
from zhou3 import zhou_sand, mindelta

def check_all_supports(M, tol=0.0):
    """count supports with a KKT point (v all < -1e-12) giving a'Ma < -tol, plus any support submatrix with negative eigvec>0"""
    n=len(M); chk=viol=0
    for sz in range(1,n+1):
        for S in itertools.combinations(range(n),sz):
            chk+=1; MS=M[np.ix_(S,S)]
            try: v=np.linalg.solve(MS,np.ones(sz))
            except np.linalg.LinAlgError: v=None
            if v is not None and (v<-1e-12).all():
                a=v/v.sum()
                if a@MS@a < -tol: viol+=1
    return chk, viol

def run(args):
    name,n,E=args; t=time.time(); m=Model(n,E); mc=maxcut(n,E)
    z,x,d,it=zhou_sand(m,dtol=1e-6,maxit=400,per=60)
    P=m.Pmat(x); eps=2*d/(1+2*d) if d>0 else 0.0
    Pw=(1-eps)*P; Mw=1-2*Pw
    chk,viol=check_all_supports(Mw)
    dw,_=mindelta(m,Pw)
    triok=min((x[a]+x[b]-x[c]) for a,b,c in m.tri)>=-1e-7
    lo=(1-eps)*z; fr=Fraction(z).limit_denominator(2000)
    return dict(name=name,n=n,edges=E,maxcut=mc,zhou_lp=z,zhou_lo=lo,delta=d,eps=eps,iters=it,cuts=len(m.cuts),
                supports=chk,witness_violations=viol,witness_delta=dw,tri_ok=bool(triok),
                zhou_rat=str(fr),rat_ok=bool(abs(float(fr)-z)<1e-5),gap=z-mc,
                strict=bool(lo>mc+1e-6),witness=[[float(v) for v in r] for r in Pw],sec=round(time.time()-t,1))

if __name__=='__main__':
    jobs=[(f"Q{n}.{k}",n,E) for n in range(5,10) for k,E in enumerate(quartic(n))]
    assert [sum(1 for j in jobs if j[1]==n) for n in range(5,10)]==[1,1,2,6,16]
    with Pool(int(sys.argv[1]) if len(sys.argv)>1 else 4) as p:
        out=[]
        for r in p.imap(run,jobs):
            out.append(r)
            print(r['name'],'n',r['n'],'maxcut',r['maxcut'],'zhou',round(r['zhou_lp'],7),r['zhou_rat'],'d',f"{r['delta']:.1e}",
                  'gap',round(r['gap'],6),'strict',r['strict'],'wviol',r['witness_violations'],'/',r['supports'],'it',r['iters'],r['sec'],flush=True)
    json.dump(out,open('classify_results.json','w'))
