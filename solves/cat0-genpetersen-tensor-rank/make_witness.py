"""Build rational Zhou witness: P''=(1-eps)*round(P,1e-6)+tau*(J-I) from the converged Zhou LP point. usage: make_witness.py NAME OUT"""
import json, sys
from fractions import Fraction as F
R={r['name']:r for r in json.load(open('classify_results.json'))}[sys.argv[1]]
n=R['n']; D=10**9; eps=F(1,int(sys.argv[3]) if len(sys.argv)>3 else 10**6); tau=F(1,int(sys.argv[4]) if len(sys.argv)>4 else 10**6)
P=R['witness']  # already (1-eps0)*P_lp
W=[[ (F(round(P[i][j]*D),D)*(1-eps)+tau) if i!=j else F(0) for j in range(n)] for i in range(n)]
with open(sys.argv[2],'w') as f:
    f.write('WITNESS %s %d %d\n'%(sys.argv[1],n,len(R['edges'])))
    for i,j in R['edges']: f.write('%d %d\n'%(i,j))
    for i in range(n):
        f.write(' '.join('%d/%d'%(W[i][j].numerator,W[i][j].denominator) for j in range(n))+'\n')
