#include "rational.hpp"
#include "audit.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <string>

using std::min;
using std::max;
const Q zero(0), one(1), half(1,2), bend(3,8), M(3197,20000), I(2,47);
Q D=bend, T(311,12500);
bool overnight=false;
bool use_path = true;

// Check the vertex or the nearer endpoint without using the Python clipping formula.
bool nonnegative(Q a, Q b, Q c, Q left, Q right) {
    if (2*a*left+b >= 0) return (a*left+b)*left+c >= 0;
    if (2*a*right+b <= 0) return (a*right+b)*right+c >= 0;
    return 4*a*c >= sq(b);
}

bool larger_side(Q l, Q r, Q j) {
    const Q cl=half/(1-l), cr=half/(1-r), p0=8*T, p=8*sq(cr)*j;
    if (p<=p0) return true;
    if (cr==one) return false;
    const Q h=(p-p0)/2, a=1-cr, k=sq(p0)-sq(p-p0);
    return nonnegative(1+4*T,2*(h-p0),k-h,0,1-cl)
        && nonnegative(1,4*T*a-h*(1/a-2)-2*p0,k,a,1);
}

struct SwitchBox {
    Q l, r, variance, qmin;
    bool accepts(Q jl, Q ju) const {
        const Q yl=1-r, yr=1-l, a=(half-l)/yr, al=(half-r)/yl;
        const Q area_lo=l*yr, area_hi=r*yl, p=2*jl/sq(yr), pu=2*ju/sq(yl), ph=D/yl;
        Q vd=variance;
        if (p>a) {
            Q lambda=((pu/2-4*T)/al+4*T*a)/(4*(p-a));
            if (lambda<1) {
                Q excess=pu*(half-al)-4*T*sq(1-a);
                if (excess<=0) return true;
                vd=min(vd,pu*excess/(al*(1-lambda)));
            }
        }
        const Q sd=upper_root(vd), K=sq(half-l)/(yl*(yl-D)), qu=I-jl;
        Q ql=qmin, bl=max(zero,(T-qu-sq(a)*ju)/a), bu=M-ql-jl, deficit=1;
        Q zl,zu,ss,vs,err,ze;
        for (int pass=0;pass<10;++pass) {
            zl=bl/area_hi;
            zu=bu/area_lo;
            if (zl>=1 || zl>zu || ql>qu) return true;
            const Q slack=I-jl+a*(M-I)-T;
            vs=(max((1-zl)*slack,(1-zu)*slack)+K*ju*deficit)/((half-r)*l);
            if (vs<=0) return true;
            ss=upper_root(vs);
            err=ss*sd/p;
            ze=max(zero,zl-err);
            if (ze>half) return true;
            deficit=min(deficit,1-2*ze);
            if (zu>=1) return false;
            const Q pen=K*ju*deficit/(1-zu);
            ql=max(ql,(T-a*(M-jl)-pen)/(1-a));
            bl=max(bl,(T-qu-pen)/a);
            bu=min(bu,M-jl-ql);
        }
        if (overnight) {
            const Q pxmax=2*qu/sq(l), pxmin=2*ql/sq(r);
            const Q cost=zu*sq(r)*upper_root(max(zero,pxmax*(half-pxmin)));
            const Q mixed=ss*sd;
            const Q signal=max(zero,sq(p*ze)/(1-zl)
                -(zu*(sq(pu)+vd)+(pu+ph)*mixed)/2);
            const Q norm=(pu*sq(pu)+(2*pu+ph)*vd);
            const Q saved=use_path?2*sq(signal)/norm:zero;
            const Q loss=area_hi*max(zero,(2*sq(zu)+vs-2*p*sq(ze))/4-saved);
            const Q gain=2*(ql+jl)*sq(zl)-sq(yr)*zu*mixed-qu*ss/2;
            return 8*jl*(gain-loss)>sq(cost+sq(yr)*sd/2);
        }
        const Q full=(2*zu*min(half,zu+err)+(1+ph/p)*vs)/4;
        const Q low=use_path?max(zero,5*zl/2-1):zero;
        const Q high=use_path?max(zero,5*zu/2-1):zero;
        const Q corr=pu*err+ph*ss*sd/p;
        const Q save=p*(sq(zl)/2+2*sq(low))-(zu+10*high)*corr;
        const Q gamma=min(one,D/yl+sd/(2*p)), cap=D/yr;
        const Q recovered=max(zero,ql*cap-sq(r*(D/yl-zl))/(4*cap));
        const Q gain=max(zero,zl*recovered-qu*((ss+zu*sd/p)/2+ss*sd/p));
        return jl*ze-ju*gamma*deficit+gain > area_hi*(full-save);
    }
    int cover(Q lo, Q hi, int depth) const {
        if (accepts(lo,hi)) return 1;
        if (depth==8) return 0;
        const Q mid=(lo+hi)/2;
        const int left=cover(lo,mid,depth+1);
        if (!left) return 0;
        const int right=cover(mid,hi,depth+1);
        return right?left+right:0;
    }
};

std::string rule(Q l,Q r,Q budget,bool mixed) {
    Q top=budget;
    if (l>=Q(1,3)) top=top-max(zero,T-(l*(half-l)+sq(max(zero,bend-l)))/2);
    if (larger_side(l,r,top)) return "profile";
    if (!mixed || l==zero || r==half) return "";
    Q lo=0, hi=top;
    for (int i=0;i<14;++i) {
        const Q m=(lo+hi)/2;
        if (larger_side(l,r,m)) lo=m;
        else hi=m;
    }
    const Q yl=1-r, yr=1-l, kl=half-r, kr=half-l, al=kl/yl, ar=kr/yr;
    const Q pl=max(8*T,2*lo/sq(yr)), pu=2*top/sq(yl);
    const Q amp=(pu/2-4*T)/al+4*T*ar, ex=pu*(half-al)-4*T*sq(1-ar);
    const Q base=max(pu/al*ex,pl/ar*ex)+amp*max(zero,ar-pl);
    const Q vmax=2*base+sq(amp)/4;
    if (vmax<=0) return "moment";
    Q var=min(sq(D)/4,sq(yr)*vmax);
    if (pl>ar) {
        const Q lambda=amp/(4*(pl-ar));
        if (lambda<1) {
            if (ex<=0) return "regular";
            var=min(var,sq(yr)*pu*ex/(al*(1-lambda)));
            lo=max(lo,T/(1-2*al));
        }
    }
    if (lo>=top) return "regular";
    const Q b=M-budget,zl=b/(r*(1-r)),zu=b/(l*(1-l));
    if (zu>=1) return "";
    const Q Klo=sq(kl)/(yr*(yr-D)), Khi=sq(kr)/(yl*(yl-D)), C=yr*kr/(4*l*(yl-D));
    if (C*var>lo || al*l*yl*sq(1-zu)<Khi*top) return "";
    const Q ratio=(1-2*zl)/(1-zl), coeff=max(Khi*ratio,Klo*ratio)-1;
    if (coeff>0) return "";
    if (budget+lo*coeff+ar*b+Khi*C*var/(1-zu)<=T) return "mixed";
    const SwitchBox box{l,r,var/sq(yl),budget-top};
    int count=box.cover(lo,top,0);
    return count?(overnight?"gram":"switch")+std::to_string(count):"";
}

void visit(Q l,Q r,int depth,bool general) {
    const std::string name=general?"general":"dense";
    const auto result=rule(l,r,general?I:Q(1,25),general);
    if (!result.empty()) {
        std::cout << name << ' ' << l << ' ' << r << ' ' << result << '\n';
        return;
    }
    if (depth==26) throw std::runtime_error("uncovered interval");
    Q mid=(l+r)/2;
    visit(l,mid,depth+1,general);
    visit(mid,r,depth+1,general);
}

int main(int argc,char **argv) {
    try {
        if (argc==2 && std::string(argv[1])=="--overnight-identities") {
            audit::identities("overnight_identities.txt");
            return 0;
        }
        if (argc==2 && (std::string(argv[1])=="--overnight" ||
            std::string(argv[1])=="--overnight-no-codegree")) {
            overnight=true;
            T=Q(12421,500000);
            D=Q(9,16)-8*T;
            if (D<Q(1,3) || D>bend || !(Q(9,128)-D/8==T))
                throw std::runtime_error("invalid degree cap");
            if (std::string(argv[1])=="--overnight-no-codegree") {
                use_path=false;
                if (rule(Q(2,5),Q(2,5),I,true).empty()) {
                    std::cerr << "uncovered general x=2/5 after removing codegree projection\n";
                    return 1;
                }
                throw std::runtime_error("missing mutation failure");
            }
            for (bool general : {false,true}) {
                visit(0,Q(1,3),0,general);
                visit(Q(1,3),bend,0,general);
                visit(bend,half,0,general);
            }
            return 0;
        }
        if (argc==2 && std::string(argv[1])=="--mutate-path") {
            use_path=false;
            if (rule(Q(2,5),Q(2,5),I,true).empty()) {
                std::cerr << "uncovered general x=2/5 after removing path square\n";
                return 1;
            }
            return 0;
        }
        if (argc!=1) return 2;
        audit::identities();
        audit::flags();
        audit::barrier();
        if (Q(1,8)>Q(1,6) || Q(1,4)+Q(1,16)>Q(1,3) ||
            D*(half-D)/2>=T || !(2*M==Q(3197,10000))) throw std::runtime_error("completion or density threshold");
        std::cout << "completion-at-3/8 " << D*(half-D)/2 << " dense-threshold " << 2*M << '\n';
        const auto anchor=rule(Q(2,5),Q(2,5),I,true);
        if (anchor.rfind("switch",0)!=0) throw std::runtime_error("missing five-position anchor");
        std::cout << "general-at-2/5 " << anchor << '\n';
        for (bool general : {false,true}) {
            visit(0,Q(1,3),0,general);
            visit(Q(1,3),D,0,general);
            visit(D,half,0,general);
        }
        std::cout << "bound " << T << '\n';
    } catch(const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
