import numpy as np, itertools, sys, time
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack
from srg_engine import Model
def mindelta(m, P):
    """exact min over simplex of a'Ma, M=J-2P, via all-supports KKT; returns (delta=max(0,-min), cuts sorted)"""
    n=m.n; M=1-2*P; out=[]
    for sz in range(1,n+1):
        for S in itertools.combinations(range(n),sz):
            MS=M[np.ix_(S,S)]
            try: v=np.linalg.solve(MS,np.ones(sz))
            except np.linalg.LinAlgError: continue
            if (v<-1e-12).all():
                a=np.zeros(n); a[list(S)]=v/v.sum(); q=a@M@a
                if q<0: out.append((q,a))
    out.sort(key=lambda t:t[0]); return (-out[0][0] if out else 0.0), [a for _,a in out]
def zhou_sand(m, dtol=1e-8, maxit=2000, per=60, verbose=False):
    A0=m.tri_rows()
    for it in range(maxit):
        C=np.array([m.cutrow(a)[0] for a in m.cuts]); R=np.array([m.cutrow(a)[1] for a in m.cuts])
        A=vstack([A0,csr_matrix(C)]); b=np.concatenate([np.zeros(A0.shape[0]),R])
        res=linprog(-m.c,A_ub=A,b_ub=b,bounds=[(0,1)]*m.NP,method='highs-ds')
        P=m.Pmat(res.x); d,cs=mindelta(m,P)
        if verbose and it%10==0: print(it,-res.fun,d,len(m.cuts),flush=True)
        if d<=dtol: return -res.fun, res.x, d, it
        m.cuts+=cs[:per]
    return -res.fun,res.x,d,-1
if __name__=='__main__':
    from enum_q import quartic
    n=int(sys.argv[1]); k=int(sys.argv[2]); t=time.time()
    m=Model(n,quartic(n)[k]); print(zhou_sand(m,verbose=True)[::2], time.time()-t)
