#include <gmpxx.h>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
#include <set>

using Q = mpq_class;
using Z = mpz_class;

void require(bool ok, const std::string& message) {
    if (!ok) throw std::runtime_error(message);
}
Q smaller(Q a, Q b) { return a < b ? a : b; }
Q larger(Q a, Q b) { return a > b ? a : b; }
Q sq(Q x) { return x*x; }
Q rat(const std::string& word) {
    Q result(word, 10);
    require(result.get_den() > 0, "positive denominator");
    result.canonicalize();
    return result;
}
Z ceiling(Q x) {
    Z result;
    mpz_cdiv_q(result.get_mpz_t(), x.get_num_mpz_t(), x.get_den_mpz_t());
    return result;
}
Q sqrt_up(Q x) {
    require(x >= 0, "nonnegative radical");
    const Z scale("100000000000");
    Z scaled = x.get_num()*scale*scale;
    Z quotient = scaled/x.get_den(), root;
    mpz_sqrt(root.get_mpz_t(), quotient.get_mpz_t());
    if (root*root*x.get_den() < scaled) ++root;
    Q result(root,scale);
    result.canonicalize();
    return result;
}

struct Spec {
    std::string name;
    Q floor, shift, theta, seed, curvature, mean, contact;
};

std::vector<Spec> specifications() {
    std::ifstream in("cases.tsv");
    require(in.good(), "cases.tsv");
    std::vector<Spec> result;
    std::string line;
    while (std::getline(in,line)) {
        std::istringstream stream(line);
        std::string name,T,D,t,a,k,m,c,extra;
        require(bool(stream>>name>>T>>D>>t>>a>>k>>m>>c) && !(stream>>extra), "case fields");
        result.push_back({name,rat(T),rat(D),rat(t),rat(a),rat(k),rat(m),rat(c)});
    }
    require(result.size()==3 && result[0].name=="primary" && result[1].name=="half"
            && result[2].name=="unit", "expected three cases");
    return result;
}

// Reconstruct a quadratic on [0,1] and test its interior vertex by its discriminant.
template<class Fun> void nonnegative(Fun f) {
    Q c=f(0), end=f(1);
    require(c>=0 && end>=0, "polynomial endpoints");
    Q a=2*(c+end-2*f(Q(1,2))), b=end-c-a;
    if (a>0 && b<0 && -b<2*a) require(4*a*c>=sq(b), "polynomial interior");
}
struct Cell {
    Q x,y,u,slope,area;
    Q ordinate(Q t) const { return u+(t-x)*slope; }
    Q integral(Q t) const { return area+(t-x)*(u+ordinate(t))/2; }
    Q credit(Q t) const { return 2*integral(t)-t*ordinate(t); }
};
struct Profile {
    std::vector<Cell> cells;
    Profile(const Spec& spec, const std::string& path) {
        std::ifstream in(path);
        require(in.good(), "profile input");
        std::vector<std::pair<Q,Q>> rows;
        std::string line;
        while (std::getline(in,line)) {
            std::istringstream input(line);
            std::string x,u,extra;
            require(bool(input>>x>>u) && !(input>>extra), "profile row");
            rows.emplace_back(rat(x),rat(u));
        }
        require(rows.size()>=3 && rows.front().first==0 &&
                rows.back()==std::make_pair(Q(2),Q(2)) &&
                rows[rows.size()-2]==std::make_pair(spec.contact,spec.contact), "profile endpoints");
        Q area=0;
        for (size_t i=1;i<rows.size();++i) {
            Q x=rows[i-1].first,u=rows[i-1].second;
            Q y=rows[i].first,v=rows[i].second;
            require(y>x && u>=0 && v>=u && v<=2, "monotone knots");
            Cell cell{x,y,u,(v-u)/(y-x),area};
            require(cell.slope>=spec.curvature && cell.credit(x)>=0 && cell.credit(y)>=0,
                    "rank and order curvature");
            nonnegative([&](Q h)->Q { Q t=x+h*(y-x); return cell.integral(t)-sq(t)/2; });
            nonnegative([&](Q h)->Q { Q t=x+h*(y-x);
                return t*cell.ordinate(t)-cell.integral(t)-spec.mean*sq(t); });
            if (x<spec.seed) {
                nonnegative([&](Q h)->Q { Q t=x+h*(smaller(y,spec.seed)-x);
                    return cell.integral(t)-Q(29,8)*sq(t); });
            }
            if (x==spec.contact) require(2*area==sq(x) && cell.slope==1, "diagonal contact");
            area=cell.integral(y);
            cells.push_back(cell);
        }
        require(area==2, "final area");
    }
    const Cell& at(Q p) const {
        for (const auto& cell:cells) if (cell.x<=p && p<=cell.y) return cell;
        throw std::runtime_error("profile domain");
    }
};

void gram_constants() {
    Q last(42,5), one(1,12), groups(4,3);
    require(sq(last-3)>=29, "residual adjacency");
    Q early=one+2*groups+8;
    require((16-early)*(16-last)>=2*groups*(one+last)+16,"private blocks");
    groups+=Q(1,4);
    early=one+2*groups+Q(34,3);
    require(sq(Q(34,3))>=128 && early<19 &&
            (19-early)*(19-last)>=2*groups*(one+last)+16,"all clipped blocks");
}

struct Band { Q yl,yh,dt,inv,horizon; bool increasing; };
std::vector<Band> order_bands(const Spec& s) {
    std::vector<Band> result;
    // Use the same order cuts, with a finer square-root rounding lattice.
    for (int b=0;b<40;++b) {
        Q yl=s.seed/2+(1-s.seed/2)*b/40, yh=s.seed/2+(1-s.seed/2)*(b+1)/40;
        Q dt=1/s.floor;
        if (s.shift>0) dt=smaller(dt,(1-s.theta*yl)/s.shift);
        Q horizon=2*dt+sqrt_up(10*(yh+24*dt)*dt/s.curvature);
        bool increasing=s.floor==s.shift || s.theta*(yl-1/s.floor)>1-s.shift/s.floor;
        result.push_back({yl,yh,dt,sqrt_up(dt),horizon,increasing});
    }
    return result;
}

Q rank_loss(Q slope, Q curvature, Q dt) {
    return dt*(slope+5*sq(slope+curvature/10)/(2*curvature));
}

void rectangle(const Spec& s,const Profile& p,const Cell& c,Q left,Q right,const Band& b) {
    const auto& [yl,yh,dt,inv,horizon,increasing]=b;
    Q upper=smaller(2*yh,smaller(2,right+horizon));
    if (upper<larger(left,s.seed)) return;
    if (right<s.seed) {
        Q start=smaller(s.seed,right+2*dt);
        const auto& first=p.at(start);
        Q wedge=p.at(s.seed).integral(s.seed)-first.integral(start)
                -(s.seed-start)*first.ordinate(start);
        if (wedge>=5*(yh+24*dt)*dt) return;
    }
    Q pos=larger(s.seed,left), avg=p.at(pos).integral(pos)/pos;
    require(avg>26*dt && yl>dt, "trace denominators");
    Q z=smaller(5,upper/yl+(1+24*dt/yl)*upper/(avg-26*dt));
    Q length=larger(12*dt,(8*z+1)*dt+sqrt_up(z*(yh+dt)*dt+64*sq(z*dt)));
    bool joint=yl>=3*length;
    Q delta=(joint?16:19)*length;
    Q price=c.ordinate(left)-2*dt, gap=price-delta;
    require(gap>0, "price gap");
    Q omega=smaller((yl+delta)/(yl-dt),1+(12*z*dt+4*(1+sqrt_up(z))*length)/(yl-dt));
    if (joint) omega=smaller(omega,1+4*(1+sqrt_up(z))*length/(yl-dt));
    Q gamma=sq(yh+dt)/(4*(yh+price)*gap), beta=1-gamma;
    require(beta>0, "face price");
    if (z<=beta) return;
    Q slope=omega*(sq(yh)/(4*(yh+price))+inv*yh)/gap;
    Q base=smaller(2,smaller(2*yh,right));
    Q slot=slope*base+omega*(inv*yh+5*dt*(yh+price))/gap;
    Q credit=0;
    if (increasing && right+4*dt<=2) {
        Q end=right+4*dt;
        Q minimum=smaller(c.credit(left),p.at(end).credit(end));
        if (end>c.y) {
            for (const auto& cell:p.cells) if (left<cell.y && cell.y<end)
                minimum=smaller(minimum,cell.credit(cell.y));
        }
        credit=s.theta*(1-dt)*minimum;
    }
    Q noise=4*dt*(yh+2+dt)*omega;
    Q spare=gap+credit/z-slot-rank_loss(slope,s.curvature,dt);
    if (sq(gap)*beta>noise && spare>0 && sq(spare)*beta>noise) return;
    Q weight=(1+(omega-1)/gamma)/omega, low=slope*larger(s.seed,left)/omega;
    Q fine=weight*slot+dt*(2+(yh+2+dt)*gamma/(beta*low))+rank_loss(weight*slope,s.curvature,dt);
    if (gap+credit/z>=fine) return;
    Q raw=slot/omega, height=(yh+2+dt)*dt;
    std::vector<Q> tolerances={height*gamma/(beta*raw),inv/2,inv,2*inv,4*inv,8*inv};
    for (const Q& eps:tolerances) {
        Q penalty=raw*beta/gamma-height/eps, debit=gap-2*dt-eps+height/eps;
        if (penalty<0 || debit<0) continue;
        Q cap=omega*z, count=-ceiling(-cap), marginal=raw/gamma-debit/omega;
        Q bill=larger(0,larger((marginal-penalty)*count,marginal*cap-penalty*(count+1)));
        if (bill+z*rank_loss(slope,s.curvature,dt)<=credit) return;
    }
    require(false, "packed directional head budget");
}

void verify(const Spec& s, const std::string& path) {
    Profile p(s,path);
    require(s.shift>=0 && s.shift<=s.floor && s.theta>0 && s.theta<=1 &&
            s.seed*s.floor>=208 && s.seed>0 && s.seed<s.contact, "base");
    struct Span { Q lo,hi,rate; };
    std::vector<Span> spans={{s.seed,2,s.mean}};
    if (s.name=="unit") spans={{s.seed,Q(1,4),Q(7,50)},{Q(1,4),2,s.mean}};
    for (const auto& span:spans) {
        for (const auto& c:p.cells) {
            if (c.x>=span.hi) break;
            nonnegative([&](Q h)->Q {
                Q t=c.x+h*(smaller(c.y,span.hi)-c.x);
                return t*c.ordinate(t)-c.integral(t)-span.rate*sq(t);
            });
        }
        Q trace=1+Q(17,2)/span.rate, j=span.lo*s.floor;
        for (int i=0;i<4;++i) {
            Q e=4*(trace+1);
            require(2*(e+2)<j, "refined trace denominator");
            trace=smaller(trace,2+(1+2*e/j)/(Q(1,2)-(e+2)/j));
        }
        require(trace<5, "apex");
    }
    const auto bands=order_bands(s);
    for (const auto& c:p.cells) {
        // Refine each Python price cell into two subcells.
        Q w=c.y-c.x;
        long count=2*std::max({1L,ceiling(500*w).get_si(),ceiling(600*w*c.slope).get_si()});
        if (s.name=="primary" && c.x<s.contact) count*=4;
        require(count>0 && count<100000, "subdivision size");
        for (long i=0;i<count;++i) {
            Q left=c.x+w*i/count, right=c.x+w*(i+1)/count;
            for (const auto& band:bands) rectangle(s,p,c,left,right,band);
        }
    }
    if (s.name=="primary") {
        require(s.contact<Q(2009,4075), "strict asymptotic improvement");
        std::cout<<"limsup K(r)/(r+1) <= "<<s.contact<<'\n';
        return;
    }
    int m=s.name=="half"?2:1;
    Q a=m*s.contact;
    require(a<1, "finite slope");
    Z cutoff=104;
    for (int rem=0;rem<m;++rem) {
        Q boundary=larger(a*s.floor+rem,larger((a*s.shift+rem)/(1-a*s.theta),rem/(1-a)));
        Z start=rem+m*ceiling((boundary-rem)/m);
        require(start-m<boundary && boundary<=start,"residue rounding");
        cutoff=std::max(cutoff,Z(start-m+1));
    }
    std::cout<<"K(r) <= (r+1)/"<<m<<" for r >= "<<cutoff-1<<'\n';
}
int size_of(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
int boundary_sign(int face,int bit) { return size_of(face&(bit-1))%2 ? -1:1; }
int incidence_checks() {
    int total=0;
    for (int s=2;s<=6;++s) {
        int limit=1<<(s+3);
        std::vector<int> faces,cliques;
        for (int mask=0;mask<limit;++mask) {
            if (size_of(mask)==s) faces.push_back(mask);
            if (size_of(mask)==s-1 || size_of(mask)==s+1) cliques.push_back(mask);
        }
        std::vector<std::set<int>> lists;
        for (int clique:cliques) {
            bool book=size_of(clique)<s;
            std::set<int> members;
            for (int f:faces) if ((f&clique)==(book?clique:f)) members.insert(f);
            for (int f:faces) {
                int links=0;
                for (int g:members) {
                    if (size_of(f^g)!=2) continue;
                    ++links;
                    if (members.count(f)) {
                        int actual=boundary_sign(f,f&~g)*boundary_sign(g,g&~f);
                        int signs=boundary_sign(book?f:clique,f^clique)*
                                  boundary_sign(book?g:clique,g^clique);
                        require(actual==(book?signs:-signs), "exceptional signs");
                    }
                }
                if (!members.count(f)) require(links<=2,"cross degree");
            }
            for (const auto& prior:lists) {
                int common=0;
                for (int f:members) common+=int(prior.count(f));
                require(common<=2,"clique intersections");
            }
            total+=int(members.size());
            lists.push_back(members);
        }
        for (int f:faces) for (int g:faces) if (f<g && size_of(f^g)>2) {
            int common=0;
            for (int h:faces) common+=(size_of(h^f)==2 && size_of(h^g)==2);
            require(common<=4,"codegree");
        }
    }
    return total;
}
int main(int argc,char** argv) {
    try {
        require(argc<=3, "usage: verify [case [file]]");
        gram_constants();
        Q low(2071,10000), factor(9284,10000);
        require(4*low*(1+low)<1 && 29*sq(factor)<25 && low*(1+factor)>Q(399,1000),
                "payment obstruction");
        std::cout<<"signed clique memberships "<<incidence_checks()<<'\n'
                 <<"seeded uniform face-payment barrier > 399/1000\n";
        bool ran=false;
        for (const auto& s:specifications()) {
            if (argc>1 && argv[1]!=s.name) continue;
            verify(s,argc==3?argv[2]:s.name+".tsv");
            ran=true;
        }
        require(ran,"unknown case");
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<'\n';
        return 1;
    }
}
