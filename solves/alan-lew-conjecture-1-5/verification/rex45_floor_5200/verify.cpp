// C++17 implementation of the integer interval certificate.
#include <algorithm>
#include <array>
#include <stdexcept>
#include <cstdint>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using I = __int128_t;
using U = __uint128_t;
using std::min;
using std::max;
constexpr I S=100000000, K=5200, OLD=8300, COEFF=37, alpha=7*S/100;
using Pair = std::pair<I,I>;
void check(bool x) { if (!x) throw std::runtime_error("unproved comparison"); }
constexpr int cuts[]={24,48,96,192,384,768};
I up(I n,I d) { check(n>=0 && d>0); return (n+d-1)/d; }
I mul(I a,I b) {return up(a*b,S);}
int bits(I x) {
    if (!x) return 0;
    auto hi=uint64_t(U(x)>>64);
    return hi ? 128-__builtin_clzll(hi) : 64-__builtin_clzll(uint64_t(x));
}
I root(I x) {
    I n=x*S;
    if (!n) return 0;
    I v=I(1)<<((bits(n)+1)/2);
    while (true) {
        I next=(v+n/v)/2;
        if (next>=v) return v+(v*v<n);
        v=next;
    }
}
bool choose_exceeds(int n,int k,I limit) {
    k=std::min(k,n-k);
    I v=1;
    for(int i=1;i<=k;i++) {
        v=v*(n-k+i)/i;
        if(v>limit) return true;
    }
    return v>limit;
}
struct Row {I a,b,D,covered,gram;};
std::vector<Row> flags(int L,I inv,I tail,I hi) {
    std::vector<Row> rows;
    for(int a=5;a<=27;++a) {
        int b=1;
        while(!choose_exceeds(a+1+b,a+1,tail+hi*(a+b+2))) ++b;
        I lost=up(b*L,2);
        for(int it=0;it<5;it++){
            I size=tail+up(2*hi*tail,lost+1);
            I alt=up(b*max(1,bits(size)),2);
            size=tail+up(2*hi*tail,alt+1);
            if(2*alt>=b*max(1,bits(size))) lost=min(lost,alt);
        }
        rows.push_back({a,b,2*a*b+lost,root((3*b-1)*S),root(a*S)+(a-1)*inv});
    }
    return rows;
}
I energy(I lo,I rho,I z,I inv,const std::vector<Row>& rows,bool refine) {
    I best=-1;
    for(auto [a,b,D,covered,gram]:rows) {
        I cross2=mul((4*b-2)*S,mul(z,z))+mul(z,root(mul(2*b*D*S,mul(z,rho))));
        I cc=mul(covered,z);
        I coupled=up(cc+root(mul(cc,cc)+4*cross2),2);
        I facet=root(mul(z,2*D*rho+4*S+min(2*a*S,6*a*inv)));
        if (refine) {
            I joint=0, R=4*S+min(2*a*S,6*a*inv), tail=2*D*rho;
            for (int i=0;i<16;++i) {
                I yl=i*S/16, y=(i+1)*S/16, mid=std::clamp(S/2,yl,y);
                I vv=mul(mid,S-mid), q=min(S,y+vv), charge=facet;
                if(q*(tail+R)<tail*S)
                    charge=min(charge,mul(root(z),root(mul(tail,q))+root(mul(R,S-q))));
                joint=max(joint,mul(cc,S-yl)+2*root(mul(cross2,vv))+charge);
            }
            coupled=min(coupled+facet,joint);
            facet=0;
        }
        I rg=root(mul(z,a*(a-1)*rho+4*(a-1)*S));
        I total=coupled+mul(gram,z)+facet+rg;
        I candidate=mul(inv,total)+up((a*a+3*a)*z,lo);
        best=best<0?candidate:min(best,candidate);
    }
    return best;
}
I ratio(I a,I b) {return up(a*S,b);}
I pencil(I theta,I k,I rows=S) {
    I n=theta*theta*k, e=n-rows*S;
    if(e<=0) return 10*S;
    I excess=up(up(S*n,e)*rows*S,2*e);
    I small=up(root(up(3*S,k))+root(up(19*S,k)),4);
    return mul(theta,mul(rows,S+excess))+mul(small,mul(rows,root(rows)));
}
constexpr Pair patches[]={{2,8},{6,9},{10,10},{16,11},{20,12},{24,13},{32,15}};
I theta_uniform(I t) {
    for(auto [b,h]:patches) if(16*t<=b*S) return h*S/100;
    return 0;
}
bool chord(I l,I h,I gl,I gh,I V) {
    if(min(gl,gh)<0 || gl*gl<4*V*l || gh*gh<4*V*h) return false;
    I dm=gh-gl, span=h-l;
    if(span==0 || dm<=0 || 2*V*span<=gl*dm || 2*V*span>=gh*dm) return true;
    return dm*(gl*span-dm*l)>=V*span*span;
}
int patch_sweep(I k,I t,I th) {
    I u=up(S,k),inv=root(u),V=mul(S+u,u);
    int count=0;
    for(int step=7;step<100;++step) {
        I xl=step*S/100,xh=(step+1)*S/100,top=S-xl,half=top/2;
        std::array<I,4> nodes={0,half,min(th,top),top};
        std::sort(nodes.begin(),nodes.end());
        for(int i=0;i<24;++i) {
            I al=top*i/24,ah=up(top*(i+1),24);
            I cr=2*mul(inv,min(root(mul(6*ah+3*t,xh)),
                               root(mul(6*ah,xh))+root(mul(3*t,min(xh,ah)))));
            bool ok=false;
            for(int rate:{0,1,2,3,4,5,6,8,10,12,15,18,22,26,30,35,40}) {
                I mu=rate*S/100,base=2*u+cr-mu*al/S;
                auto gap=[&](I w){return w*(S-w)/(2*S)+2*th*max(I(0),th-w)/S-base-mul(mu,w);};
                ok=true;
                for(int j=0;j<3;++j) {
                    I l=nodes[j],h=nodes[j+1];
                    if(h==l) continue;
                    I gl=gap(l),gh=gap(h);
                    if(l>=half) {I tmp=top-h; h=top-l;l=tmp;std::swap(gl,gh);}
                    if(!chord(l,h,gl,gh,V)){ok=false;break;}
                }
                if(ok)break;
            }
            check(ok);++count;
        }
    }
    return count;
}
I cap_theta(I lo,I hi,I coef) {
    I u=up(S,lo), B=(S-u)/2,cut=S/30,eta=S/30;
    I v=up(max(I(0),up(hi*S,coef*coef)-B),lo);
    I d=mul(v,ratio(3*S,B-cut)+ratio(2*u,cut*eta/S)),m=(S/2-u)/2;
    check(m*m>=12*S*(v+mul(m,u)));
    for(int n=1;n<50;++n) {
        I th=n*S/200;
        if (2*th*th>=d*S && th*(B-S/4-eta)>=d*S) return th;
    }
    throw std::runtime_error("cap patch");
}
int certify_band(I lo,I hi,I coef=0,I nu=0,bool refine=false) {
    I u=up(S,lo), inv=root(u), budget=(S-u)/2;
    I cap=coef?up(hi*S,coef*coef):0, th_cap=coef?cap_theta(lo,hi,coef):0;
    auto cell=[&](I left,I right) {
        I t=up(right*hi*hi,S);
        auto rows=flags(bits(1+(1+2*hi)*t),inv,t,hi);
        I th=coef?th_cap:theta_uniform(right), packing=th?pencil(th,lo):2*S;
        std::map<I,I> cached;
        auto error=[&](I z) {
            auto found=cached.find(z);
            if(found!=cached.end())return found->second;
            return cached[z]=energy(lo,right,z,inv,rows,refine);
        };
        auto passes=[&](I E,I zl,I z){
            if(E<=left || E-left+packing<=budget)return true;
            if(!coef)return false;
            I tail=min(up(mul(z,z),2),right+mul(inv,mul(z,root(z))));
            I short_rows=right+min(z+tail,pencil(th,lo,S+z));
            return mul(S-zl,cap)+short_rows+E<=nu+budget;
        };
        auto tri=[](I z){return up(8*mul(z,root(z)),3);};
        for(int c:cuts) {
            I base=u+mul(inv,S/2+up(7*root(2*S+2*c*inv),6)+root(c*right)),z=S;
            for(int it=0;it<32;++it) {
                I E=error(z)+base+up(z,c);
                if(passes(E,0,z))return true;
                I nz=min(z,root(u+2*(E+mul(inv,tri(z)))));
                if(nz==z)break;
                z=nz;
            }
        }
        for(int c:{12,18,24,9,36,48,6,72,96}) {
            I norm=root(2*S+c*right);
            bool all=true;
            for(int i=0;i<64;++i) {
                I zl=i*S/64,z=up((i+1)*S,64),mass=min(S,S-zl+u);
                I occ=3*mass<=2*S?root(4*mass-3*mass*mass/S):up(7*S,6);
                I E=error(z)+u+mul(inv,S/2+mul(occ,norm))+up(S-zl,c);
                if(passes(E,zl,z) || zl*zl>S*(u+2*(E+mul(inv,tri(z)))))continue;
                all=false;break;
            }
            if(all)return true;
        }
        return false;
    };
    std::vector<Pair> todo={{0,7*S}}; int count=0;
    while(!todo.empty()) {
        auto [l,h]=todo.back();todo.pop_back();++count;
        if(cell(l,h))continue;
        if(h-l<=128) {
            std::cerr<<"unresolved rank "<<(int)lo<<" misses "<<(long long)l<<" "<<(long long)h<<"\n";
            throw std::runtime_error("purchase");
        }
        I mid=(l+h)/2;
        todo.push_back({mid,h});todo.push_back({l,mid});
    }
    return count;
}
void small_cut(I lo,I hi) {
    int L=bits(3*hi*hi),a=1;
    while(!choose_exceeds(2*a+1,a+1,I(1)<<L))++a;
    I u=up(S,lo),ai=mul(a*S+root((5*a*a+L*a)*S),root(u));
    check(3*alpha+up(7*S,128)+112*u+root(u)<63*S/192);
    check(max(up(S,3)+S/8,up(S,3)+up(3*mul(ai,ai),4)+(a+6)*u)<S-up(alpha,2)-u);
}
I power_gap(I lo,I hi,I coef,I delta) {
    I u=up(S,lo),B=(S-u)/2,cap=up(hi*S,coef*coef),dc=cap-B;
    I cut=S/30,eta=S/30,v=up(delta,lo),m=(S/2-u)/2;
    if(m*m<12*S*(up(dc,lo)+mul(m,u)))return S;
    I reserve=mul(v,ratio(3*S,B-cut)+ratio(2*u,cut*eta/S));
    I i=ratio(reserve,B-S/4-eta)+u;
    I dual=ratio(3*delta,B-3*u),neg=ratio(2*delta,B-2*u);
    I ep=S/40,tau=S/40,bb=(S-ep)*(B-u)/S,outer=ratio(cap,(S-tau)*bb/S);
    I coeff=mul(outer,ratio(4*S,B-u-cut)+ratio(2*u,ep*(B-u)*cut/(S*S)));
    I offset=mul(outer,ratio(mul(u,cap),4*tau*bb/S));
    I deg=up(cap+neg+root(mul(cap+neg,cap+neg)+16*delta),2);
    if(2*mul(coeff,u)>=S)return S;
    I graph=-1;
    for(int permille:{150,180,210,240,270,300,340,380,430,500,600}) {
        I p=permille*S/1000,l1=(S-p-u)/2,l2=(p-u)/2;
        if(lo*l2*l2<12*S*(dc+l2))continue;
        I val=mul(ratio(dc+l1,l1-eta),ratio(3*delta,B-cut)+ratio(2*mul(delta,u),cut*eta/S));
        graph=graph<0?val:min(graph,val);
    }
    if(graph<0)return S;
    I t2=ratio(graph+dual+4*offset+2*mul(coeff,delta),S-2*mul(coeff,u));
    I t3=max(9*cap+ratio(4*delta,B-4*u),36*u);
    I lin=up(mul(delta,t2),lo),con=up(mul(mul(mul(delta,delta),delta),u+deg+t3),lo);
    I z=min(mul(delta,delta),up(lin+root(mul(lin,lin)+4*con),2));
    I Z=up(z,lo),best=S;
    for(int n=9;n<40;++n) {
        I w=n*S/100,g=w>i?i+ratio(2*(root(2*mul(i,v))+reserve),w-i):2*S;
        for(int gs=1;gs<n;++gs) {
            I gg=gs*S/100,length=min(w-gg-u,(S-i-u)/2-eta-gg-u);
            if(length>0 && gg*length>=reserve*S){g=min(g,gg);break;}
        }
        I gn=up(ratio(2*dual,w),lo);
        if(w<=up(max(g,gn),2))continue;
        I pos=ratio(root(Z),w-up(g,2)),ng=ratio(root(Z),w-up(gn,2));
        I repair=up(root(v)+root(v+4*(mul(pos,pos)+mul(ng,ng))),2);
        I rho=w+u,rv=mul(rho,v),dl=rv+root(mul(rv,rv)+4*mul(v,Z));
        I light=root(mul(rho,rho)+root(8*Z+mul(6*rho+2*u,dl))+2*root(Z));
        I extra=up(g+root(mul(g,g)+16*u),4);
        best=min(best,u+pos+repair+light+extra-B);
    }
    return best;
}
int capped_band(I lo,I hi,I coef) {
    I dc=up(hi*S,coef*coef)-(S-up(S,lo))/2;
    if(dc<=0 || power_gap(lo,hi,coef,dc)<=0)return 0;
    I low=0,high=dc;
    for(int i=0;i<12;++i) {
        I mid=(low+high)/2;
        if(power_gap(lo,hi,coef,mid)<=0)low=mid;
        else high=mid;
    }
    return certify_band(lo,hi,coef,low);
}
int pc(int n){return __builtin_popcount(static_cast<unsigned>(n));}
int adj(int f,int g) {
    if(pc(f^g)!=2)return 0;
    int r=f&g;
    return 1-2*((pc(f&((f^r)-1))+pc(g&((g^r)-1)))%2);
}
void geometry() {
    int paths=0,grams=0;
    for(int n=4;n<=8;++n) for(int d=2;d<n;++d) {
        std::vector<int> rows;
        for(int i=0;i<(1<<n);++i)if(pc(i)==d)rows.push_back(i);
        int f=rows.front();
        auto masks=[&](const std::vector<int>& signs,int limit,int &count){
            for(unsigned mask=0;mask<(1u<<signs.size());++mask) {
                int val=0;
                for(unsigned j=0;j<signs.size();++j)if(mask&(1u<<j))val+=signs[j];
                check(-limit<=val && val<=limit);++count;
            }
        };
        for(int g:rows)if(pc(f^g)==4) {
            std::vector<int> signs;
            for(int h:rows)if(adj(f,h)&&adj(h,g))signs.push_back(adj(f,h)*adj(h,g));
            check(signs.size()==4 && std::count(signs.begin(),signs.end(),1)==2);
            masks(signs,2,paths);
        }
        for(int page=0;page<(1<<n);++page)if(pc(page)==d+1 && pc(f&~page)==1)
            for(int g:rows)if((g&page)==g) {
                std::vector<int> signs;
                for(int h:rows)if((h&page)==h && adj(f,h) && adj(h,g))
                    signs.push_back(adj(f,h)*adj(h,g));
                masks(signs,1,grams);
            }
    }
    std::vector<int> rows;
    for(int i=0;i<32;++i)if(pc(i)==3)rows.push_back(i);
    auto excess=[](uint32_t fam){
        int e=0;
        for(int g=0;g<32;++g)if(pc(g)==4) {
            int q=0;
            for(int f=0;f<32;++f)if((fam&(uint32_t(1)<<f)) && (f&g)==f)++q;
            e+=std::max(0,q-2);
        }
        return e;
    };
    for(int mask=0;mask<1024;++mask) {
        uint32_t fam=0;
        for(int i=0;i<10;++i)if(mask&(1<<i))fam|=uint32_t(1)<<rows[i];
        uint32_t shifted=fam;
        for(int f:rows)if((f&3)==2 && (fam&(uint32_t(1)<<f)) && !(fam&(uint32_t(1)<<(f^3))))
            shifted^=(uint32_t(1)<<f)|(uint32_t(1)<<(f^3));
        check(excess(shifted)>=excess(fam));
    }
    std::cout<<"local sign masks "<<paths<<" "<<grams<<" shift families 1024\n";
}
I legacy_zero(I k) {
    constexpr I q=1000000000;
    auto prod=[=](I a,I b){return up(a*b,q);};
    auto radical=[=](I a){
        I n=a*q,l=0,h=1;
        while(h*h<n)h*=2;
        while(h-l>1){I mid=(h+l)/2;if(mid*mid>=n)h=mid;else l=mid;}
        return n?h:I(0);
    };
    I u=up(q,k),f=radical(u),z=q,E=0;
    int L=bits(k-1);
    for(int it=0;it<32;++it) {
        E=-1;
        for(int a=std::max(3,4*L/5-2);a<=4*L/5+2;++a) {
            int h=1;
            while(!choose_exceeds(a+h+1,a+1,2*k*(a+h+2)))++h;
            I D=2*a*h+h,cc=radical((4*a*h+h*L)*q),bulk=0;
            for(int i=0;i<32;++i) {
                I l=i*q/32,y=up((i+1)*q,32),mid=std::clamp(q/2,l,y);
                I op=prod(prod(f,z),prod(cc,q-l)+2*prod(radical(2*D*q),radical(prod(mid,q-mid))));
                I rare=prod(radical((4+2*a)*q),radical(prod(prod(u,z),q-l)));
                bulk=max(bulk,op+rare);
            }
            I gram=prod(radical(a*(a-1)*q),prod(f,z))+radical(prod(prod(4*a*q,z),u));
            I cost=u+up(7*f,2)+q/2500+f+bulk+gram+(a*a+2*a)*prod(u,z);
            E=E<0?cost:min(E,cost);
        }
        I nz=min(z,radical(prod(z,u)+2*E+prod(27*z+9*prod(z,radical(z)),f)));
        if(nz==z)break;
        z=nz;
    }
    return E;
}
int main() {
    geometry();
    I a=legacy_zero(9999),b=legacy_zero(95999),c=legacy_zero(96000);
    check(a==618142822 && b==148005051 && c==b && 1600*10000>2000*6831);
    std::cout<<"REX42 zero-miss purchase "<<(long long)a<<" "<<(long long)b<<" "<<(long long)c<<" scale 1000000000\n";
    I k=2000,t=k*k/8,inv=root(up(S,k));
    I residual=energy(k,S/8,S,inv,flags(bits(1+(1+2*k)*t),inv,t,k),true);
    I gap=power_gap(1000,1000,25,110050000);
    check(residual==75204942 && gap==15549114);
    std::cout<<"smaller-target diagnostics "<<(long long)residual<<" "<<(long long)gap<<" scale "<<(long long)S<<"\n";
    int rect=0;
    for(auto [t,th]:patches)rect+=patch_sweep(K,t*S/16,th*S/100);
    std::cout<<"tilted overlap "<<(int)K<<" 7 "<<rect<<"\n";
    small_cut(K,OLD-1);
    int bands=0,boxes=0;
    for(I lo=K;lo<OLD;) {
        I hi=min(OLD-1,lo+max(I(1),lo/128));
        boxes+=certify_band(lo,hi,0,0,lo<5500);++bands;lo=hi+1;
    }
    std::cout<<"uniform "<<(int)K<<" "<<(int)(OLD-1)<<" "<<bands<<" "<<boxes<<"\n";
    int np=0,nc=0;
    boxes=0;
    for(I lo=COEFF*COEFF/2+1;lo<K;){
        I hi=min(K-1,lo+max(I(1),lo/128));
        int count=capped_band(lo,hi,COEFF);
        if(count)++nc;else ++np;
        boxes+=count;lo=hi+1;
    }
    std::cout<<"coefficient "<<(int)COEFF<<" power bands "<<np<<" hybrid bands "<<nc<<" miss intervals "<<boxes<<"\nPASS\n";
}
