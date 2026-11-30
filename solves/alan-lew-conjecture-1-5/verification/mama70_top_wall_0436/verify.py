"""Rational interval certificate for the signed-book induction."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import sys
from itertools import combinations

ROOT = Path(__file__).resolve().parent
# Columns: case, T, D, theta, seed endpoint, minimum curvature,
# minimum derivative of q(x)/x, first diagonal contact.
def specifications():
    cases = []
    for line in (ROOT/"cases.tsv").read_text().splitlines():
        name, floor, shift, theta, seed, curvature, mean, contact = line.split()
        cases.append((name,int(floor),int(shift),theta,seed,curvature,mean,contact))
    check([c[0] for c in cases]==["primary","half","unit"], "certificate cases")
    return cases


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def root_up(x):
    scale=10**10
    n=x.numerator*scale**2
    v=isqrt(n//x.denominator)
    return F(v+(v*v*x.denominator<n),scale)


def minimum(a,b,c,width):
    if a>0 and 0 < -b < 2*a*width:
        return c-b*b/(4*a)
    return min(c,c+width*(b+width*a))


def structure():
    # M <= 4 L^2, cutoff 3 L, L >= 12, 16 Z < L.
    last=F(42,5)
    check((last-3)**2>=29, "residual adjacency")
    unit=F(1,12)
    private=F(4,3)
    early=unit+2*private+8
    check((16-early)*(16-last)>=2*private*(unit+last)+16, "private roof")
    groups=private+F(1,4)
    early=unit+2*groups+F(34,3)
    check(F(34,3)**2>=128 and 19>early and
          (19-early)*(19-last)>=2*groups*(unit+last)+16,"clipped roof")


class Profile:
    def __init__(self,path,a,kappa,mean,contact):
        rows=[tuple(map(F,line.split())) for line in path.read_text().splitlines()]
        check(rows[0][0]==0 and rows[-2:]==[(contact,contact),(2,2)],"endpoints")
        self.cells=[]
        area=F(0)
        for (x,u),(y,v) in zip(rows,rows[1:]):
            w=y-x
            check(w>0 and 0<=u<=v<=2,"knots")
            slope=(v-u)/w
            check(slope>=kappa,"curvature")
            cr=2*area-x*u
            rate=u-x*slope
            check(min(cr,cr+w*rate)>=0,"scale derivative")
            check(minimum((slope-1)/2,u-x,area-x*x/2,w)>=0,"target")
            check(minimum(slope/2-mean,x*(slope-2*mean),x*u-area-mean*x*x,w)>=0,
                  "derivative of mean slope")
            if x<a:
                g=F(29,8)
                check(minimum(slope/2-g,u-2*g*x,area-g*x*x,min(y,a)-x)>=0,"global seed")
            if x==contact:
                check(2*area==x*x and slope==1,"contact")
            self.cells.append((x,y,u,slope,area,cr,rate))
            area+=w*(u+v)/2
        check(area==2,"area")

    def at(self,p):
        for x,y,u,m,q,_,_ in self.cells:
            if x<=p<=y:
                return q+(p-x)*(u+(p-x)*m/2),u+(p-x)*m
        raise ValueError("abscissa")


def verify(case,path=None):
    name,T,D,theta,a,kappa,mean,contact=case
    theta=F(theta)
    a,kappa,mean,contact=map(F,(a,kappa,mean,contact))
    prof=Profile(path or ROOT/(name+".tsv"),a,kappa,mean,contact)
    check(0<=D<=T and 0<theta<=1 and a*T>=208 and 0<a<contact,"initial order")
    # Low unit ranks see the steeper initial part of the mean-slope curve.
    splits=[(a,F(1,4),F(7,50)),(F(1,4),F(2),mean)] if name=="unit" else [(a,F(2),mean)]
    for lo,hi,rate in splits:
        for x,y,u,slope,q,_,_ in prof.cells:
            if x>=hi:
                break
            check(minimum(slope/2-rate,x*(slope-2*rate),x*u-q-rate*x*x,min(y,hi)-x)>=0,
                  "localized mean slope")
        trace=1+F(17,2)/rate
        for _ in range(4):
            extra=4*(trace+1)
            check((extra+2)/(lo*T)<F(1,2),"apex denominator")
            trace=min(trace,2+(1+2*extra/(lo*T))/(F(1,2)-(extra+2)/(lo*T)))
        check(trace<5,"apex trace")
    qa=prof.at(a)[0]
    bands=[]
    for b in range(40):
        yl=a/2+(1-a/2)*b/40
        yh=a/2+(1-a/2)*(b+1)/40
        dt=min(F(1,T),(1-theta*yl)/D) if D else F(1,T)
        inv=root_up(dt)
        far=2*dt+root_up(10*(yh+24*dt)*dt/kappa)
        rising=D==T or theta*(yl-F(1,T))>1-F(D,T)
        bands.append((yl,yh,dt,inv,far,rising))
    for x,y,u,slope,q,cr,rate in prof.cells:
        bins=max(1,-(-(y-x)*500//1),-(-(y-x)*slope*600//1))
        bins=int(bins)*(4 if name=="primary" and x<contact else 1)
        for i in range(bins):
            left=x+(y-x)*i/bins
            right=x+(y-x)*(i+1)/bins
            avg=prof.at(max(a,left))[0]/max(a,left)
            for yl,yh,dt,inv,far,rising in bands:
                rank=min(2*yh,right+far,F(2))
                if rank<max(a,left):
                    continue
                if right<a:
                    start=min(a,right+2*dt)
                    qs,us=prof.at(start)
                    if qa-qs-(a-start)*us>=5*(yh+24*dt)*dt:
                        continue
                # Only close indices reach here. Far indices paid the whole exterior.
                z=min(F(5),rank/yl+(1+24*dt/yl)*rank/(avg-26*dt))
                check(avg>26*dt,"refined price denominator")
                length=max(12*dt,(8*z+1)*dt+root_up(z*(yh+dt)*dt+64*(z*dt)**2))
                joint=yl>=3*length
                delta=(16 if joint else 19)*length
                price=u+(left-x)*slope-2*dt
                gap=price-delta
                check(gap>0,"price gap")
                omega=min((yl+delta)/(yl-dt),
                          1+(12*z*dt+4*(1+root_up(z))*length)/(yl-dt))
                if joint:
                    omega=min(omega,1+4*(1+root_up(z))*length/(yl-dt))
                beta=1-(yh+dt)**2/(4*(yh+price)*gap)
                check(beta>0,f"face {name} v={left} y={yh}")
                if z<=beta:
                    continue
                rank0=min(F(2),2*yh,right)
                slope_cost=omega*(yh*yh/(4*(yh+price))+inv*yh)/gap
                slot=slope_cost*rank0+omega*(inv*yh+5*dt*(yh+price))/gap
                loss=dt*(slope_cost+5*(slope_cost+kappa/10)**2/(2*kappa))
                credit=F(0)
                if rising and right+4*dt<=2:
                    end=right+4*dt
                    if end<=y:
                        low_credit=min(cr+(left-x)*rate,cr+(end-x)*rate)
                    else:
                        points=[left,end]+[cell[1] for cell in prof.cells if left<cell[1]<end]
                        low_credit=min(2*prof.at(w)[0]-w*prof.at(w)[1] for w in points)
                    credit=theta*(1-dt)*low_credit
                spare=gap+credit/z-slot-loss
                noise2=4*dt*(yh+2+dt)*omega
                if gap**2*beta>noise2 and spare>0 and spare**2*beta>noise2:
                    continue
                gamma=1-beta
                weight=(1+(omega-1)/gamma)/omega
                low_slot=slope_cost*max(a,left)/omega
                fine=weight*slot+dt*(2+(yh+2+dt)*gamma/(beta*low_slot))
                fine_slope=weight*slope_cost
                fine+=dt*(fine_slope+5*(fine_slope+kappa/10)**2/(2*kappa))
                if gap+credit/z>=fine:
                    continue
                # Among n active heads, each squared projection is at most one.
                # A linear upper bound for their total needs only the two
                # integers on either side of omega*z.
                raw=slot/omega
                height=(yh+2+dt)*dt
                paid=False
                for eps in [height*gamma/(beta*raw),inv/2,inv,2*inv,4*inv,8*inv]:
                    penalty=raw*beta/gamma-height/eps
                    debit=gap-2*dt-eps+height/eps
                    if penalty<0 or debit<0:
                        continue
                    cap=omega*z
                    count=cap.numerator//cap.denominator
                    slope_b=raw/gamma-debit/omega
                    bill=max(F(0),slope_b*count-penalty*count,
                             slope_b*cap-penalty*(count+1))
                    if bill+z*loss<=credit:
                        paid=True
                        break
                check(paid,f"packed head charge {name} v={left} y={yh}")
    if name=="primary":
        check(contact<F(2009,4075), "strict asymptotic improvement")
        return f"limsup K(r)/(r+1) <= {contact}"
    m=2 if name=="half" else 1
    ceil=lambda q: -(-q.numerator//q.denominator)
    check(m*contact<1, "finite slope")
    first=[]
    for rem in range(m):
        boundary=max(m*contact*T+rem,(m*contact*D+rem)/(1-m*contact*theta),
                     rem/(1-m*contact))
        start=rem+m*ceil((boundary-rem)/m)
        check(start-m<boundary<=start, "residue rounding")
        first.append(start)
    threshold=max(104,1+max(first)-m)
    return f"K(r) <= (r+1)/{m} for r >= {threshold-1}"


def incidence_checks():
    total=0
    for order in range(2,7):
        vertices=range(order+3)
        faces=list(combinations(vertices,order))
        boundaries=[{f[:i]+f[i+1:]: (-1)**i for i in range(order)} for f in faces]
        adjacent=[{j for j,other in enumerate(boundaries) if j!=i and face.keys() & other.keys()}
                  for i,face in enumerate(boundaries)]
        groups=[]
        for ridge in combinations(vertices,order-1):
            groups.append(({i:b[ridge] for i,b in enumerate(boundaries) if ridge in b},1))
        for top in combinations(vertices,order+1):
            groups.append(({faces.index(top[:i]+top[i+1:]):(-1)**i for i in range(order+1)},-1))
        for signs,kind in groups:
            members=set(signs)
            for i in range(len(faces)):
                if i not in members:
                    check(len(adjacent[i]&members)<=2,"clique cross degree")
                else:
                    for j in members-{i}:
                        dot=sum(v*boundaries[j].get(key,0) for key,v in boundaries[i].items())
                        check(dot==kind*signs[i]*signs[j],"constant exceptional row")
            total+=len(members)
        for i,j in combinations(range(len(groups)),2):
            check(len(groups[i][0].keys() & groups[j][0].keys())<=2,"clique intersections")
        for i,j in combinations(range(len(faces)),2):
            if j not in adjacent[i]:
                check(len(adjacent[i]&adjacent[j])<=4,"nonadjacent codegree")
    return total


def payment_barrier():
    low=F(2071,10000)
    check(4*low*(1+low)<1 and 29*F(9284,10000)**2<25 and
          low*(1+F(9284,10000))>F(399,1000),"scalar obstruction")
    return "seeded uniform face-payment barrier > 399/1000"


if __name__=="__main__":
    structure()
    print(f"signed clique memberships {incidence_checks()}")
    print(payment_barrier())
    cases=specifications()
    check(len(sys.argv)<=3 and (len(sys.argv)==1 or sys.argv[1] in [c[0] for c in cases]), "case selection")
    for case in cases:
        if len(sys.argv)==1 or sys.argv[1]==case[0]:
            print(verify(case,Path(sys.argv[2]) if len(sys.argv)>2 else None),flush=True)
