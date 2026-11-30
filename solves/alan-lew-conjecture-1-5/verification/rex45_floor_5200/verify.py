#!/usr/bin/env python3
"""Exact interval certificates for the REX-45 bounds."""
from functools import lru_cache
from math import comb, isqrt

S = 10**8
K = 5200
COEFF = 37
OLD = 8300
ALPHA = 7*S//100
FLAGS = range(5, 28)
CUTS = (24, 48, 96, 192, 384, 768)

def check(value):
    if not value:
        raise ArithmeticError("unproved comparison")

def up(n, d):
    check(d>0)
    return (n+d-1)//d

def mul(a, b):
    return up(a*b, S)

def root(x):
    a = isqrt(x*S)
    return a + (a*a < x*S)

@lru_cache(None)
def flags(bits, inv, tail, jhi):
    rows = []
    for a in FLAGS:
        # Bounded outward paths in a family covered by jhi books and a tail.
        b = 1
        while comb(a+1+b,a+1) <= tail+jhi*(a+b+2):
            b += 1
        lost = up(b*bits,2)
        for _ in range(5):
            size = tail + up(2*jhi*tail,lost+1)
            alt = up(b*max(1,size.bit_length()),2)
            # The candidate must pass its own minimum-degree size test.
            size = tail + up(2*jhi*tail,alt+1)
            if 2*alt >= b*max(1,size.bit_length()):
                lost = min(lost,alt)
        orient = 2*a*b+lost
        rows.append((a,b,orient,root((3*b-1)*S),root(a*S)+(a-1)*inv))
    return rows

def energy(lo, rho, z, inv, rows, start, refine=False):
    best = None
    for a,b,orient,covered,gram in rows:
        cross2 = mul((4*b-2)*S,mul(z,z))+mul(z,root(mul(2*b*orient*S,mul(z,rho))))
        cc = mul(covered,z)
        coupled = up(cc+root(mul(cc,cc)+4*cross2),2)
        facet_error = root(mul(z,2*orient*rho+4*S+min(2*a*S,6*a*inv)))
        if refine:
            couple_max=0
            R=4*S+min(2*a*S,6*a*inv)
            tail=2*orient*rho
            for i in range(16):
                yl=i*S//16
                y=(i+1)*S//16
                mid=max(yl,min(y,S//2))
                vv=mul(mid,S-mid)
                q=min(S,y+vv)
                charge=facet_error
                if q*(tail+R)<tail*S:
                    charge=min(charge,mul(root(z),root(mul(tail,q))+root(mul(R,S-q))))
                couple_max=max(couple_max,mul(cc,S-yl)+2*root(mul(cross2,vv))+charge)
            coupled=min(coupled+facet_error,couple_max)
            facet_error=0
        gram_error = root(mul(z,a*(a-1)*rho+4*(a-1)*S))
        total = coupled+mul(gram,z)+facet_error+gram_error
        candidate = start+mul(inv,total)+up((a*a+3*a)*z,lo)
        best = candidate if best is None else min(best,candidate)
    return best

def pencil(theta, k, rows=S):
    # rows bounds the number of considered spines divided by j.
    n=theta*theta*k
    extra=n-rows*S
    if extra<=0:
        return 10*S
    excess=up(up(S*n,extra)*rows*S,2*extra)
    large=mul(theta,mul(rows,S+excess))
    small=up(root(up(3*S,k))+root(up(19*S,k)),4)
    return large+mul(small,mul(rows,root(rows)))

PATCHES=((2,8),(6,9),(10,10),(16,11),(20,12),(24,13),(32,15))

def theta_uniform(t):
    return next((h*S//100 for b,h in PATCHES if 16*t<=b*S),0)

def chord(l,h,gl,gh,V):
    # The affine margin on [l,h] must dominate 2 sqrt(V w).
    if min(gl,gh)<0 or gl*gl<4*V*l or gh*gh<4*V*h:
        return False
    dm=gh-gl
    span=h-l
    if span==0 or dm<=0 or not gl*dm<2*V*span<gh*dm:
        return True
    return dm*(gl*span-dm*l)>=V*span*span

def patch_sweep(k,t,th):
    u=up(S,k)
    inv=root(u)
    V=mul(S+u,u)
    count=0
    for step in range(7,100):
        xl=step*S//100
        xh=(step+1)*S//100
        top=S-xl
        half=top//2
        nodes=sorted({0,half,min(th,top),top})
        for i in range(24):
            al=top*i//24
            ah=up(top*(i+1),24)
            cr=2*mul(inv,min(root(mul(6*ah+3*t,xh)),
                             root(mul(6*ah,xh))+root(mul(3*t,min(xh,ah)))))
            for rate in (0,1,2,3,4,5,6,8,10,12,15,18,22,26,30,35,40):
                mu=rate*S//100
                base=2*u+cr-mu*al//S
                def gap(w):
                    bonus=2*th*max(0,th-w)//S
                    return w*(S-w)//(2*S)+bonus-base-mul(mu,w)
                ok=True
                for l,h in zip(nodes,nodes[1:]):
                    gl,gh=gap(l),gap(h)
                    if l>=half:
                        l,h,gl,gh=top-h,top-l,gh,gl
                    if not chord(l,h,gl,gh,V):
                        ok=False
                        break
                if ok:break
            else:raise ArithmeticError(("overlap",k,t,th,step,i))
            count+=1
    return count

def triangle(z):
    return up(8*mul(z,root(z)),3)

def density_for_cap(lo,hi,coef):
    u=up(S,lo)
    B=(S-u)//2
    cut=eta=S//30
    v=up(max(0,up(hi*S,coef*coef)-B),lo)
    d=mul(v,up(3*S*S,B-cut)+up(2*u*S,cut*eta//S))
    m=(S//2-u)//2
    check(m*m>=12*S*(v+mul(m,u)))
    slope=B-S//4-eta
    for n in range(1,50):
        th=n*S//200
        if 2*th*th>=d*S and th*slope>=d*S:
            return th
    raise ArithmeticError("cap patch")

def certify_band(lo,hi,coef=0,nu=0, refine=False):
    u=up(S,lo)
    inv=root(u)
    budget=(S-u)//2
    cap=up(hi*S,coef*coef) if coef else 0
    th_cap=density_for_cap(lo,hi,coef) if coef else 0

    def cell(left,right):
        t=up(right*hi*hi,S)
        rows=flags((1+(1+2*hi)*t).bit_length(),inv,t,hi)
        th=th_cap or theta_uniform(right)
        packing=pencil(th,lo) if th else 2*S
        cache={}
        def error(z):
            if z not in cache:
                cache[z]=energy(lo,right,z,inv,rows,0,refine)
            return cache[z]
        def passes(E,zl,z):
            if E<=left or E-left+packing<=budget:return True
            if not coef:return False
            tail_surplus=min(up(mul(z,z),2),right+mul(inv,mul(z,root(z))))
            short=right+min(z+tail_surplus,pencil(th,lo,S+z))
            return mul(S-zl,cap)+short+E<=nu+budget

        for c in CUTS:
            base=u+mul(inv,S//2+up(7*root(2*S+2*c*inv),6)+root(c*right))
            z=S
            for _ in range(32):
                E=error(z)+base+up(z,c)
                if passes(E,0,z):return True
                nz=min(z,root(u+2*(E+mul(inv,triangle(z)))))
                if nz==z:break
                z=nz
        for c in (12,18,24,9,36,48,6,72,96):
            norm=root(2*S+c*right)
            for i in range(64):
                zl=i*S//64
                z=up((i+1)*S,64)
                mass=min(S,S-zl+u)
                occ=root(4*mass-3*mass*mass//S) if 3*mass<=2*S else up(7*S,6)
                base=u+mul(inv,S//2+mul(occ,norm))+up(S-zl,c)
                E=error(z)+base
                if passes(E,zl,z) or zl*zl>S*(u+2*(E+mul(inv,triangle(z)))): continue
                break
            else:return True
        return False

    stack=[(0,7*S)]
    count=0
    while stack:
        l,h=stack.pop()
        count+=1
        if cell(l,h):continue
        if h-l<=128:raise ArithmeticError(("purchase",lo,hi,coef,l,h))
        mid=(l+h)//2
        stack.extend(((mid,h),(l,mid)))
    return count

def small_cut(lo,hi):
    bits=(3*hi*hi).bit_length()
    a=next(i for i in range(1,128) if comb(2*i+1,i+1)>1<<bits)
    A=a*S+root((5*a*a+bits*a)*S)
    ai=mul(A,root(up(S,lo)))
    u=up(S,lo)
    check(3*ALPHA+up(7*S,128)+112*u+root(u)<63*S//192)
    check(max(up(S,3)+S//8,up(S,3)+up(3*mul(ai,ai),4)+(a+6)*u)<S-up(ALPHA,2)-u)

def bands(lo,hi,rate):
    while lo<=hi:
        end=min(hi,lo+max(1,lo//rate))
        yield lo,end
        lo=end+1
def ratio(a,b):
    return up(a*S,b)

def power_gap(lo,hi,coef,delta):
    # REX-42 distance-two certificate, retaining N/(kj) separately from (C-B)/k.
    u=up(S,lo)
    B=(S-u)//2
    cap=up(hi*S,coef*coef)
    dc=cap-B
    cut=eta=S//30
    v=up(delta,lo)
    m=(S//2-u)//2
    if m*m<12*S*(up(dc,lo)+mul(m,u)):return S
    reserve=mul(v,ratio(3*S,B-cut)+ratio(2*u,cut*eta//S))
    i=ratio(reserve,B-S//4-eta)+u
    dual=ratio(3*delta,B-3*u)
    neg=ratio(2*delta,B-2*u)
    ep=tau=S//40
    bb=(S-ep)*(B-u)//S
    outer=ratio(cap,(S-tau)*bb//S)
    coeff=mul(outer,ratio(4*S,B-u-cut)+ratio(2*u,ep*(B-u)*cut//(S*S)))
    offset=mul(outer,ratio(mul(u,cap),4*tau*bb//S))
    deg=up(cap+neg+root(mul(cap+neg,cap+neg)+16*delta),2)
    if 2*mul(coeff,u)>=S:return S
    graph=None
    for permille in (150,180,210,240,270,300,340,380,430,500,600):
        p=permille*S//1000
        l1=(S-p-u)//2
        l2=(p-u)//2
        if lo*l2*l2<12*S*(dc+l2):continue
        val=mul(ratio(dc+l1,l1-eta),ratio(3*delta,B-cut)+ratio(2*mul(delta,u),cut*eta//S))
        graph=val if graph is None else min(graph,val)
    if graph is None:return S
    t2=ratio(graph+dual+4*offset+2*mul(coeff,delta),S-2*mul(coeff,u))
    t3=max(9*cap+ratio(4*delta,B-4*u),36*u)
    lin=up(mul(delta,t2),lo)
    const=up(mul(mul(mul(delta,delta),delta),u+deg+t3),lo)
    z=min(mul(delta,delta),up(lin+root(mul(lin,lin)+4*const),2))
    Z=up(z,lo)
    best=S
    for n in range(9,40):
        w=n*S//100
        g=i+ratio(2*(root(2*mul(i,v))+reserve),w-i) if w>i else 2*S
        for gs in range(1,n):
            gg=gs*S//100
            length=min(w-gg-u,(S-i-u)//2-eta-gg-u)
            if length>0 and gg*length>=reserve*S:
                g=min(g,gg)
                break
        gn=up(ratio(2*dual,w),lo)
        if w<=up(max(g,gn),2):continue
        pos=ratio(root(Z),w-up(g,2))
        ng=ratio(root(Z),w-up(gn,2))
        repair=up(root(v)+root(v+4*(mul(pos,pos)+mul(ng,ng))),2)
        rho=w+u
        rv=mul(rho,v)
        dl=rv+root(mul(rv,rv)+4*mul(v,Z))
        light=root(mul(rho,rho)+root(8*Z+mul(6*rho+2*u,dl))+2*root(Z))
        extra=up(g+root(mul(g,g)+16*u),4)
        best=min(best,u+pos+repair+light+extra-B)
    return best

def capped_band(lo,hi,coef):
    dc=up(hi*S,coef*coef)-(S-up(S,lo))//2
    if dc<=0 or power_gap(lo,hi,coef,dc)<=0:return 0
    low,high=0,dc
    for _ in range(12):
        mid=(low+high)//2
        if power_gap(lo,hi,coef,mid)<=0:low=mid
        else:high=mid
    return certify_band(lo,hi,coef,low)

def geometry():
    # All partial masks on the four exchange paths, and on the two paths
    # through a specified final page in the positive row Gram.
    from itertools import combinations
    def sign(f,r):
        return 1-2*((f & ((f^r)-1)).bit_count()%2)
    def adj(f,g):
        return sign(f,f&g)*sign(g,f&g) if (f^g).bit_count()==2 else 0
    path_tests=gram_tests=0
    for n in range(4,9):
        for m in range(2,n):
            rows=[sum(1<<v for v in f) for f in combinations(range(n),m)]
            f=rows[0]
            for g in rows:
                if (f^g).bit_count()!=4:continue
                paths=[adj(f,h)*adj(h,g) for h in rows if adj(f,h) and adj(h,g)]
                check(sorted(paths)==[-1,-1,1,1])
                for mask in range(16):
                    check(abs(sum(p for i,p in enumerate(paths) if mask>>i&1))<=2)
                    path_tests+=1
            for pg in range(1<<n):
                if pg.bit_count()!=m+1 or (f & ~pg).bit_count()!=1:continue
                on=[r for r in rows if r&pg==r]
                for g in on:
                    paths=[adj(f,h)*adj(h,g) for h in on if adj(f,h) and adj(h,g)]
                    for mask in range(1<<len(paths)):
                        check(abs(sum(p for i,p in enumerate(paths) if mask>>i&1))<=1)
                        gram_tests+=1
    # Exhaustively check compression at one label pair in the 3-sets on five labels.
    rows=[i for i in range(32) if i.bit_count()==3]
    pages=[i for i in range(32) if i.bit_count()==4]
    def excess(fam):
        return sum(max(0,sum((f&g)==f for f in fam)-2) for g in pages)
    for mask in range(1<<len(rows)):
        fam={f for i,f in enumerate(rows) if mask>>i&1}
        shifted={f^3 if f&3==2 and f^3 not in fam else f for f in fam}
        check(excess(shifted)>=excess(fam))
    print("local sign masks",path_tests,gram_tests,"shift families",1<<len(rows))

def legacy_zero(k):
    # Specialization of REX-42 purchase(k,k,tail=0), in its original scale.
    q=10**9
    def m(a,b):return up(a*b,q)
    def r(a):
        v=isqrt(a*q)
        return v+(v*v<a*q)
    u=up(q,k)
    f=r(u)
    L=(k-1).bit_length()
    z=q
    for _ in range(32):
        E=None
        for a in range(max(3,4*L//5-2),4*L//5+3):
            h=1
            while comb(a+h+1,a+1)<=2*k*(a+h+2):h+=1
            D=2*a*h+h
            cc=r((4*a*h+h*L)*q)
            bulk=0
            for i in range(32):
                l=i*q//32
                y=up((i+1)*q,32)
                mid=max(l,min(q//2,y))
                op=m(m(f,z),m(cc,q-l)+2*m(r(2*D*q),r(m(mid,q-mid))))
                rare=m(r((4+2*a)*q),r(m(m(u,z),q-l)))
                bulk=max(bulk,op+rare)
            gram=m(r(a*(a-1)*q),m(f,z))+r(m(m(4*a*q,z),u))
            cost=u+up(7*f,2)+q//2500+f+bulk+gram+(a*a+2*a)*m(u,z)
            E=cost if E is None else min(E,cost)
        nz=min(z,r(m(z,u)+2*E+m(27*z+9*m(z,r(z)),f)))
        if nz==z:break
        z=nz
    return E

def main():
    geometry()
    gates=[legacy_zero(i) for i in (9999,95999,96000)]
    check(gates==[618142822,148005051,148005051])
    check(1600*10000>2000*6831)
    print("REX42 zero-miss purchase",*gates,"scale",10**9)
    k=2000
    t=k*k//8
    inv=root(up(S,k))
    residual=energy(k,S//8,S,inv,flags((1+(1+2*k)*t).bit_length(),inv,t,k),0,True)
    gap=power_gap(1000,1000,25,110050000)
    check(residual==75204942 and gap==15549114)
    print("smaller-target diagnostics",residual,gap,"scale",S)
    rectangles=sum(patch_sweep(K,b*S//16,h*S//100) for b,h in PATCHES)
    print("tilted overlap",K,len(PATCHES),rectangles)
    small_cut(K,OLD-1)
    nu=boxes=0
    for lo,hi in bands(K,OLD-1,128):
        boxes+=certify_band(lo,hi,refine=lo<5500)
        nu+=1
    print("uniform",K,OLD-1,nu,boxes)
    np=nc=boxes=0
    for lo,hi in bands(COEFF*COEFF//2+1,K-1,128):
        count=capped_band(lo,hi,COEFF)
        if count:nc+=1
        else:np+=1
        boxes+=count
    print("coefficient",COEFF,"power bands",np,"hybrid bands",nc,"miss intervals",boxes)
    print("PASS")

if __name__=="__main__":main()
