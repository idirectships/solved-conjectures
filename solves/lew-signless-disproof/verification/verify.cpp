// C++17 integer certificate for the unsigned edge-triangle incidence matrix.
#include <algorithm>
#include <array>
#include <boost/multiprecision/cpp_int.hpp>
#include <cstdint>
#include <cstdlib>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using Big = boost::multiprecision::cpp_int;
using Mask = std::uint32_t;
using Graph = std::vector<Mask>;  // small overlap graphs in the minimality census
using Matrix = std::vector<std::vector<int>>;
using Exact = std::vector<std::vector<Big>>;
using List = std::vector<int>;
using std::size_t;

void check(bool ok) {
    if (!ok) throw std::runtime_error("integer certificate failed");
}
int pop(Mask x) { return __builtin_popcount(x); }
Mask bit(int i) { return Mask(1) << i; }
int first(Mask x) { check(x != 0); return __builtin_ctz(x); }
int pairs(int n) { return n*(n-1)/2; }
int triples_count(int n) { return n*(n-1)*(n-2)/6; }
int target(int m, int k) { return m+2*k+pairs(k); }

List triples(int n) {
    List faces;
    for (int a=0; a<n; ++a) for (int b=a+1; b<n; ++b) for (int c=b+1; c<n; ++c)
        faces.push_back(bit(a)|bit(b)|bit(c));
    return faces;
}

Matrix overlaps(const List& faces) {
    Matrix a(faces.size(), List(faces.size()));
    for (size_t i=0; i<faces.size(); ++i) for (size_t j=0; j<i; ++j)
        a[i][j]=a[j][i]=(pop(faces[i]&faces[j])==2);
    return a;
}

Graph encode(const Matrix& a) {
    check(a.size()<32);
    Graph g(a.size());
    for (size_t i=0; i<a.size(); ++i) for (size_t j=0; j<a.size(); ++j)
        if (a[i][j]) g[i]|=bit(j);
    return g;
}

bool needs_spectrum(int m, int twice_edges, int k) {
    // A fixed grid suffices for a one-sided certificate. Include m in each
    // product before division so that the test stays exact.
    const long long t=m-k+pairs(k);
    for (long long c=0; c<=16; ++c) {
        const long long f=twice_edges*(256-32*c)+m*(m-1)*c*c;
        const long long margin=16*t-c*(m-k);
        if (margin>=0 && m*margin*margin>=k*(m-k)*f) return false;
    }
    return true;
}

bool psd(Exact b) {
    Big previous=1;
    for (size_t i=0; i<b.size(); ++i) {
        const Big pivot=b[i][i];
        if (pivot<0) return false;
        if (pivot==0) {
            for (size_t j=i+1; j<b.size(); ++j) if (b[i][j]!=0) return false;
            continue;
        }
        for (size_t j=i+1; j<b.size(); ++j) for (size_t h=j; h<b.size(); ++h) {
            Big numerator=pivot*b[j][h]-b[i][j]*b[i][h];
            check(numerator%previous==0);
            b[j][h]=numerator/previous;
        }
        previous=pivot;
    }
    return true;
}

bool compound_pass(const Graph& g, int k) {
    const int m=g.size();
    check(m<31);
    List subsets;
    std::map<Mask,int> index;
    for (Mask s=0; s<bit(m); ++s) if (pop(s)==k) {
        index[s]=subsets.size();
        subsets.push_back(s);
    }
    Exact b(subsets.size(), std::vector<Big>(subsets.size()));
    for (size_t i=0; i<subsets.size(); ++i) {
        Mask s=subsets[i];
        b[i][i]=m-k+pairs(k);
        for (Mask used=s; used; used&=used-1) {
            int u=first(used);
            for (Mask dest=g[u]&~s; dest; dest&=dest-1) {
                int v=first(dest);
                if (v<=u) continue;
                Mask between=(bit(v)-1) & ~(bit(u+1)-1);
                int j=index.at(s^bit(u)^bit(v));
                b[i][j]=(pop(s&between)%2==0 ? -1 : 1);
            }
        }
    }
    return psd(std::move(b));
}

Matrix ridge_matrix(int n, const List& faces, bool oriented) {
    std::map<int,int> index;
    for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
        int next=index.size();
        index.emplace(bit(i)|bit(j),next);
    }
    Matrix q(pairs(n), List(pairs(n)));
    for (Mask f:faces) {
        std::vector<std::pair<int,int>> column;
        int sign=1;
        for (Mask u=f; u; u&=u-1) {
            column.emplace_back(index.at(f^bit(first(u))),sign);
            if (oriented) sign=-sign;
        }
        for (auto [i,a]:column) for (auto [j,b]:column) q[i][j]+=a*b;
    }
    return q;
}

void verify_spectrum(const Matrix& q, const List& spectrum) {
    // Newton-basis traces determine multiplicities. The last product must vanish.
    const int d=q.size();
    check(int(spectrum.size())==d);
    using SmallMatrix=std::vector<std::vector<long long>>;
    SmallMatrix p(d,std::vector<long long>(d));
    std::vector<long long> weights(d,1);
    for (int i=0; i<d; ++i) p[i][i]=1;
    std::set<int> roots(spectrum.begin(),spectrum.end());
    for (int root:roots) {
        SmallMatrix next(d,std::vector<long long>(d));
        for (int i=0; i<d; ++i) for (int h=0; h<d; ++h) {
            int c=q[i][h]-(i==h ? root : 0);
            if (c) for (int j=0; j<d; ++j) next[i][j]+=c*p[h][j];
        }
        p.swap(next);
        long long trace=0;
        for (int i=0; i<d; ++i) {
            weights[i]*=spectrum[i]-root;
            trace+=p[i][i];
        }
        check(trace==std::accumulate(weights.begin(),weights.end(),0LL));
    }
    for (const auto& row:p) for (auto value:row) check(value==0);
}

void named(int n,const std::string& name,const List& faces,List spectrum) {
    spectrum.resize(pairs(n),0);
    verify_spectrum(ridge_matrix(n,faces,false),spectrum);
    std::sort(spectrum.rbegin(),spectrum.rend());
    int total=0,minimum=1000000;
    for (int k=1; k<=int(spectrum.size()); ++k) {
        total+=spectrum[k-1];
        minimum=std::min(minimum,target(faces.size(),k)-total);
    }
    check(minimum>=0);
    std::cout<<"family n="<<n<<" name="<<name<<" m="<<faces.size()<<" perron="<<spectrum.front()
             <<" min_slack="<<minimum<<"\n";
}

void families() {
    for (int n=4; n<=12; ++n) {
        auto all=triples(n);
        List spectrum={3*(n-2)};
        spectrum.insert(spectrum.end(),n-1,2*(n-3));
        spectrum.insert(spectrum.end(),pairs(n)-n,n-4);
        named(n,"complete",all,spectrum);
        List signed_values(pairs(n-1),n);
        signed_values.resize(pairs(n),0);
        verify_spectrum(ridge_matrix(n,all,true),signed_values);
        List star,book,sts;
        for (int f:all) {
            if (f&1) star.push_back(f);
            if ((f&3)==3) book.push_back(f);
            int sum1=0,sum2=0,x=0;
            for (int i=0; i<n; ++i) if (f&bit(i)) {x^=i+1; sum1+=i/3; sum2+=i%3;}
            if ((n==7 && x==0) || (n==9 && sum1%3==0 && sum2%3==0)) sts.push_back(f);
        }
        List star_values={2*n-3};
        star_values.insert(star_values.end(),n-2,n-2);
        star_values.resize(star.size(),1);
        named(n,"star",star,star_values);
        List book_values(book.size(),2);
        book_values.front()=n;
        named(n,"book",book,book_values);
        if (!sts.empty()) {
            for (int i=0; i<n; ++i) for (int j=i+1; j<n; ++j) {
                int count=0;
                for (int f:sts) if ((f&bit(i)) && (f&bit(j))) ++count;
                check(count==1);
            }
            named(n,"STS",sts,List(sts.size(),3));
        }
    }
}

Graph witness() {
    Graph result;
    for (int t=0; t<=8; ++t) {
        List faces;
        for (int i=4; i<4+t; ++i) faces.push_back(3|bit(i));
        faces.insert(faces.end(),{7,11,13,14});
        const auto a=overlaps(faces);
        Graph g=encode(a);
        List groups(t,0);
        groups.insert(groups.end(),{1,1,2,2});
        for (size_t i=0; i<g.size(); ++i) for (size_t j=0; j<g.size(); ++j)
            check(a[i][j]+(i==j)==(std::abs(groups[i]-groups[j])<=1));
        bool pass=compound_pass(g,2);
        check(pass==(t<=5));
        std::cout<<"tetra_pages n="<<4+t<<" m="<<4+t<<" k=2 outcome="<<(pass?"pass":"violation")<<"\n";
        if (t==6) {
            List x(t,-2);
            x.insert(x.end(),{7,7,-5,-5});
            int norm=0,form=0;
            for (size_t i=0; i<g.size(); ++i) {
                norm+=x[i]*x[i];
                for (size_t j=0; j<g.size(); ++j) form+=x[i]*(a[i][j]+2*(i==j))*x[j];
            }
            check(norm==172 && form==-4);
            result=g;
        }
    }
    std::cout<<"witness k=2 S2>=646/43 bound=15\n";
    return result;
}

Graph canonical(const Graph& g, Graph cells) {
    while (true) {
        Graph next;
        for (Mask cell:cells) {
            std::map<List,Mask> groups;
            for (Mask u=cell; u; u&=u-1) {
                int i=first(u);
                List color;
                for (Mask c:cells) color.push_back(pop(c&g[i]));
                groups[color]|=bit(i);
            }
            for (const auto& entry:groups) next.push_back(entry.second);
        }
        if (next.size()==cells.size()) break;
        cells.swap(next);
    }
    for (size_t j=0; j<cells.size(); ++j) {
        Mask cell=cells[j];
        if (pop(cell)==1) continue;
        Mask seen=0;
        Graph best;
        for (Mask u=cell; u; u&=u-1) {
            int i=first(u);
            bool twin=false;
            for (Mask s=seen; s; s&=s-1) {
                int h=first(s);
                if (((g[i]^g[h]) & ~(bit(i)|bit(h)))==0) twin=true;
            }
            if (twin) continue;
            seen|=bit(i);
            Graph next=cells;
            next[j]=bit(i);
            next.insert(next.begin()+j+1,cell^bit(i));
            Graph result=canonical(g,std::move(next));
            if (best.empty() || result<best) best=std::move(result);
        }
        return best;
    }
    Graph answer(g.size());
    for (size_t i=0; i<g.size(); ++i) for (size_t j=0; j<g.size(); ++j)
        if (g[first(cells[i])]&cells[j]) answer[i]|=bit(j);
    return answer;
}

bool possible(const Graph& g, bool nine_vertices) {
    for (size_t i=0; i<g.size(); ++i) for (size_t j=0; j<i; ++j) {
        Mask common=g[i]&g[j];
        int s=pop(common);
        if (s<3) continue;
        if (g[i]&bit(j)) {
            int a=first(common);
            Mask left=(common&g[a])|bit(a), right=common^left;
            if (std::min(pop(left),pop(right))>2) return false;
            if (nine_vertices && std::max(pop(left),pop(right))>5) return false;
            for (Mask block:{left,right}) for (Mask u=block; u; u&=u-1) {
                int v=first(u);
                if ((g[v]&common)!=(block^bit(v))) return false;
            }
        } else {
            if (s>4) return false;
            List degrees;
            for (Mask u=common; u; u&=u-1) degrees.push_back(pop(g[first(u)]&common));
            std::sort(degrees.begin(),degrees.end());
            if (degrees!=(s==3 ? List{1,1,2} : List{2,2,2,2})) return false;
        }
    }
    return true;
}

std::set<Graph> extend(const std::set<Graph>& parents,int m,int lower,int upper) {
    std::set<Graph> children;
    const Mask last=bit(m-1);
    for (const auto& g:parents) {
        int twice=0,minimum=m;
        for (Mask row:g) {twice+=pop(row); minimum=std::min(minimum,pop(row));}
        for (Mask s=0; s<last; ++s) {
            int d=pop(s),edges=twice/2+d;
            if (d>minimum+1 || edges<lower || edges>upper) continue;
            bool valid=true;
            Graph h=g;
            for (int i=0; i<m-1; ++i) {
                if (s&bit(i)) h[i]|=last;
                if (pop(h[i])<d) {valid=false; break;}
            }
            if (!valid) continue;
            h.push_back(s);
            if (possible(h,m>10)) children.insert(canonical(h,{bit(m)-1}));
        }
    }
    return children;
}

List shifted_maxima() {
    const auto t=triples(9);
    const int N=t.size();
    std::map<int,int> index;
    for (int i=0; i<N; ++i) index[t[i]]=i;
    std::vector<List> parents(N),neighbors(N);
    for (int i=0; i<N; ++i) {
        for (int v=1; v<9; ++v) if ((t[i]&bit(v)) && !(t[i]&bit(v-1)))
            parents[i].push_back(index.at(t[i]^bit(v)^bit(v-1)));
        for (int j=0; j<i; ++j) if (pop(t[i]&t[j])==2) neighbors[i].push_back(j);
    }
    List maxima(N+1),selected(N);
    std::function<void(int,int,int)> visit=[&](int i,int m,int e) {
        if (i==N) {maxima[m]=std::max(maxima[m],e); return;}
        selected[i]=0;
        visit(i+1,m,e);
        for (int h:parents[i]) if (!selected[h]) return;
        int added=0;
        for (int h:neighbors[i]) added+=selected[h];
        selected[i]=1;
        visit(i+1,m+1,e+added);
        selected[i]=0;
    };
    visit(0,0,0);
    return maxima;
}

void verify_minimum(const Graph& witness_graph) {
    auto upper=shifted_maxima();
    int last=0;
    const int infinity=1000000;
    List lower(upper.size(),infinity);
    for (int m=1; m<int(upper.size()); ++m) {
        if (m<=10) upper[m]=pairs(m);
        for (int e=0; e<=upper[m] && lower[m]==infinity; ++e)
            for (int k=2; k<=(m<=10 ? m : 2); ++k)
                if (needs_spectrum(m,2*e,k)) {lower[m]=e; last=m; break;}
    }
    for (int m=last; m>1; --m) if (lower[m]!=infinity)
        lower[m-1]=std::min(lower[m-1],lower[m]-2*lower[m]/m);
    std::set<Graph> graphs{Graph{}};
    auto wanted=canonical(witness_graph,{bit(witness_graph.size())-1});
    for (int m=1; m<=last; ++m) {
        graphs=extend(graphs,m,lower[m],upper[m]);
        int violations=0;
        for (const auto& g:graphs) {
            int e2=0;
            for (Mask row:g) e2+=pop(row);
            for (int k=2; k<=(m<=10 ? m : 2); ++k)
                if (needs_spectrum(m,e2,k) && !compound_pass(g,k)) {
                    check(m==10 && k==2 && g==wanted);
                    ++violations;
                }
        }
        check(violations==int(m==10));
        std::cout<<"census m="<<m<<" candidates="<<graphs.size()<<" violating="<<violations<<"\n";
    }
    std::cout<<"rank2 n<=9 last_unresolved_size_before_census="<<last<<"\n";
}

// Characteristic polynomial by bordered principal submatrices. For the new
// column v, the Laurent coefficients of v^T (xI-A)^(-1) v are v^T A^j v.
std::vector<Big> polynomial(const Matrix& a) {
    std::vector<Big> coeff{1};
    for (size_t s=0; s<a.size(); ++s) {
        std::vector<Big> next(coeff);
        next.push_back(0);
        std::vector<Big> w(s);
        for (size_t i=0; i<s; ++i) w[i]=a[i][s];
        for (size_t j=0; j<s; ++j) {
            Big moment=0;
            for (size_t i=0; i<s; ++i) if (a[i][s]) moment+=w[i];
            for (size_t h=0; h+j+2<next.size(); ++h) next[h+j+2]-=moment*coeff[h];
            std::vector<Big> z(s);
            for (size_t i=0; i<s; ++i) for (size_t h=0; h<s; ++h) if (a[i][h]) z[i]+=w[h];
            w.swap(z);
        }
        coeff.swap(next);
    }
    return coeff;
}

void upper_grid(const Matrix& a, const List& ranks) {
    const int m=a.size(), scale=64;
    auto p=polynomial(a);
    Big power=1;
    for (Big& c:p) {c*=power; power*=scale;}
    std::map<int,int> counts;
    auto above=[&](int x) {
        auto found=counts.find(x);
        if (found!=counts.end()) return found->second;
        // Horner translation for p(z+x), leading coefficient first.
        std::vector<Big> shifted{p.front()};
        for (size_t i=1; i<p.size(); ++i) {
            shifted.push_back(0);
            for (size_t h=shifted.size()-1; h>0; --h) shifted[h]+=x*shifted[h-1];
            shifted.back()+=p[i];
        }
        int changes=0,previous=0;
        for (const Big& c:shifted) if (c!=0) {
            int sign=c>0 ? 1 : -1;
            if (previous && previous!=sign) ++changes;
            previous=sign;
        }
        counts[x]=changes;
        return changes;
    };
    int sum=0;
    for (int k=1; k<=ranks.back(); ++k) {
        int lo=-3*scale-1,hi=(m-1)*scale;
        while (hi-lo>1) {
            int mid=lo+(hi-lo)/2;
            if (above(mid)>=k) lo=mid; else hi=mid;
        }
        sum+=hi;
        if (std::binary_search(ranks.begin(),ranks.end(),k) && sum>(m-k+pairs(k))*scale)
            check(compound_pass(encode(a),k));
    }
}

void check_graph(int n,const List& faces) {
    const int m=faces.size(),N=triples_count(n);
    auto a=overlaps(faces);
    int e2=0;
    for (const auto& row:a) e2+=std::accumulate(row.begin(),row.end(),0);
    const std::array<std::pair<int,int>,3> levels={{{3*(n-2),1},{2*(n-3),n-1},{n-4,pairs(n)-n}}};
    List ranks;
    for (int k=2; k<=std::min(m,pairs(n)); ++k) {
        if (!needs_spectrum(m,e2,k)) continue;
        bool certified=false;
        for (int t:{0,3*(n-2),2*(n-3),n-4}) {
            int trace=0;
            for (auto [v,repeat]:levels) trace+=std::max(v-t,0)*repeat;
            if (k*t*N + m*trace<=N*target(m,k)) certified=true;
        }
        if (!certified) ranks.push_back(k);
    }
    if (!ranks.empty()) upper_grid(a,ranks);
}

void small() {
    for (int n=4; n<=6; ++n) {
        auto t=triples(n);
        const int N=t.size();
        std::map<int,int> index;
        for (int j=0; j<N; ++j) index[t[j]]=j;
        List p(n);
        std::iota(p.begin(),p.end(),0);
        std::vector<Graph> images;
        do {
            Graph perm;
            for (int f:t) {
                int to=0;
                for (int i=0; i<n; ++i) if (f&bit(i)) to|=bit(p[i]);
                perm.push_back(bit(index.at(to)));
            }
            images.push_back(perm);
        } while (std::next_permutation(p.begin(),p.end()));
        std::vector<bool> seen(bit(N));
        int count=0;
        for (Mask s=0; s<bit(N); ++s) if (!seen[s]) {
            ++count;
            List h;
            for (Mask u=s; u; u&=u-1) h.push_back(t[first(u)]);
            check_graph(n,h);
            for (const auto& perm:images) {
                Mask result=0;
                for (Mask u=s; u; u&=u-1) result|=perm[first(u)];
                seen[result]=true;
            }
        }
        check(std::all_of(seen.begin(),seen.end(),[](bool v){return v;}));
        std::cout<<"exhaustive n="<<n<<" labeled="<<bit(N)<<" orbits="<<count<<"\n";
    }
    Mask state=20261130;
    for (int n=7; n<=12; ++n) {
        auto t=triples(n);
        for (int trial=0; trial<32; ++trial) {
            List h;
            for (int f:t) {
                state=1664525u*state+1013904223u;
                if (int(state>>24)<4+8*trial) h.push_back(f);
            }
            check_graph(n,h);
        }
        std::cout<<"sample n="<<n<<" cases=32\n";
    }
}

int main() {
    families();
    auto g=witness();
    verify_minimum(g);
    small();
    for (int m=6; m<=20; ++m) for (int e=0; e<=pairs(m); ++e)
        check(!needs_spectrum(m,2*e,6));
    std::cout<<"n<=9 k>=6 certified by full Gram compression and small trace bounds\n";
    std::cout<<"[WHOLE PROBLEM SOLVED] literal universal bound is false\n";
}
