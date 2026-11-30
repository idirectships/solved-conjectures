// Dimension-six rank-four residual certificate. All bounds use units of 1/256.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

using I = std::int64_t;
using Row = std::vector<I>;
using Counts = std::array<int,6>;
constexpr I S = 256;

void check(bool pass) {
    if (!pass) throw std::runtime_error("certificate failed");
}
I bonus(I j) { return j*(j-1)/2; }
I ceil_div(I x, I y) {
    check(x >= 0 && y > 0);
    return x/y + (x%y != 0);
}
I ceil_root(I x) {
    check(x >= 0);
    I lo = 0, hi = 1;
    while (hi*hi < x) hi *= 2;
    while (lo < hi) {
        I mid = (lo+hi)/2;
        if (mid*mid >= x) hi = mid;
        else lo = mid+1;
    }
    return lo;
}

I tilt(const Row& g, I energy) {
    // Construct the concave majorant by longest maximizing secants.
    std::vector<std::pair<I,I>> segments;
    for (std::size_t i=0; i+1<g.size();) {
        std::size_t next=i+1;
        for (std::size_t j=next+1; j<g.size(); ++j) {
            if ((g[j]-g[i])*I(next-i) >= (g[next]-g[i])*I(j-i)) next=j;
        }
        segments.emplace_back(g[next]-g[i], I(next-i));
        i=next;
    }
    I best = *std::max_element(g.begin(),g.end()) + ceil_root(I(g.size()-1)*energy);
    for (I z=S/2; z<=20*S; z+=S/2) {
        I cost=g[0]+ceil_div(energy,z);
        for (auto [rise,width]:segments) {
            I v=width*z;
            if (rise>=v) cost+=rise;
            else if (rise > -v) cost+=ceil_div((rise+v)*(rise+v),4*v);
        }
        best=std::min(best,cost);
    }
    return best;
}

Row book(int a, int n, int w) {
    static std::map<std::tuple<int,int,int>,Row> known;
    auto key=std::make_tuple(a,n,w);
    if (auto it=known.find(key); it!=known.end()) return it->second;
    Row suffix{0};
    I prefix=0;
    for (int i=0; i<4; ++i) {
        prefix+=2*S+ceil_root((2*(n-i)-1)*S*S);
        suffix.push_back(std::min(prefix,(n+bonus(i+1))*S));
    }
    Row best(5,0);
    for (int singles=0; singles<=w; ++singles) {
        I mean=ceil_div(singles*S*S,a);
        I contrasts=(2*w-singles)*S*S-singles*S*S/a;
        I prev=0;
        for (int j=1; j<=4; ++j) {
            I x=tilt(Row(suffix.begin(),suffix.begin()+j+1),contrasts);
            I y=a*S+prev;
            best[j]=std::max(best[j],ceil_div(x+y+ceil_root((x-y)*(x-y)+4*mean),2));
            prev=x;
        }
    }
    known[key]=best;
    return best;
}

bool cut(int a,int q,int w,int r,int edges,const Row& small) {
    Row pre=book(a,q-r,w),g;
    for (int i=0; i<=r; ++i) {
        I cap=std::min(pre[4-i],(a+q-r+bonus(4-i))*S);
        g.push_back(cap+small[i]);
    }
    return tilt(g,edges*S*S)<=(a+q+6)*S;
}

int cardinality(unsigned x) {
    int n=0;
    while (x) { x &= x-1; ++n; }
    return n;
}

bool possible_pair(int w,int l,int edges) {
    // Fix the two seven-sets. Enumerate all first-spine traces on their union.
    constexpr unsigned ridge=63, u=127, v=191;
    for (unsigned trace=0; trace<256; ++trace) {
        int extra=6-cardinality(trace);
        if (extra<0) continue;
        unsigned spine=trace | (((1u<<extra)-1u)<<8);
        auto misses=[&](unsigned f){return cardinality(spine & ~f);};
        if (misses(u)>3 || misses(v)>3) continue;
        std::vector<unsigned> cand;
        for (int j=8; j<16; ++j) {
            // Use every first-spine label and two representatives of fresh labels.
            if (!(spine & (1u<<j)) && j<14) continue;
            unsigned f=ridge|(1u<<j);
            if (1<=misses(f) && misses(f)<=2) cand.push_back(f);
        }
        unsigned positives=(1u<<cand.size())-1;
        for (int j=0; j<6; ++j) {
            unsigned f=(u|v)^(1u<<j);
            if (1<=misses(f) && misses(f)<=2) cand.push_back(f);
        }
        for (unsigned set=0; set<(1u<<cand.size()); ++set) {
            int both=cardinality(set);
            if (2*both>edges || edges-both>l || cardinality(set&positives)>2) continue;
            int needed=0;
            for (unsigned bits=spine; bits; bits &= bits-1) {
                unsigned bit=bits & (0u-bits);
                int hits=!(u&bit);
                hits+=!(v&bit);
                for (std::size_t j=0; j<cand.size(); ++j)
                    if ((set&(1u<<j)) && !(cand[j]&bit)) ++hits;
                needed+=std::max(0,4-hits);
            }
            if (needed<=w+2*(l-both)) return true;
        }
    }
    return false;
}

int triples() {
    int checked=0;
    // Leading principal determinants of 5I-2M, evaluated by expansion.
    for (int x=-1; x<=1; ++x) for (int y=-1; y<=1; ++y) for (int z=-1; z<=1; ++z) {
        if (x*y*z==1) continue;
        int b=-2*x,c=-2*y,f=-2*z;
        check(9-b*b>0 && 3*(9-f*f)-b*(3*b-f*c)+c*(b*f-3*c)>0);
        ++checked;
    }
    return checked;
}

void finish(int a,int q,int w,int l,int r,Counts& counts) {
    Row small{0};
    for (int i=1; i<=r; ++i) small.push_back((r+bonus(i))*S);
    for (int edges=0; edges<=l*r; ++edges) {
        if (cut(a,q,w,r,edges,small)) {
            ++counts[2];
        } else if (r==1) {
            check(edges==l);
            for (int m=1; m<=3; ++m) {
                int off=std::min(1,3-m);
                check(w+2*l+m<24 || w+l*off<4*(6-m));
            }
            ++counts[3];
        } else if (r==2) {
            check(cut(a,q,w,2,edges,{0,S,2*S}));
            check(!possible_pair(w,l,edges));
            ++counts[4];
        } else {
            check(r==3 && edges>2*l+1);
            check(cut(a,q,w,3,edges,{0,5*S/2,4*S,6*S}));
            ++counts[5];
        }
    }
}

Counts profile(int a,int q) {
    Counts counts{};
    for (int w=0; w<=q; ++w) {
        if (book(a,q,w)[4]<=(a+q+6)*S) {
            ++counts[0];
            continue;
        }
        // A mask of separators enumerates every ordered positive composition.
        int n=q-w;
        if (!n) { check(q<24); continue; }
        for (unsigned mask=0; mask<(1u<<(n-1)); ++mask) {
            std::vector<int> layers{1};
            for (int i=0; i<n-1; ++i) {
                if (mask&(1u<<i)) layers.push_back(1);
                else ++layers.back();
            }
            if (std::find(layers.begin(),layers.end()-1,1)!=layers.end()-1) continue;
            auto h=layers.size();
            if (h>=2 && layers[h-2]+layers[h-1]<5) continue;
            int omissions=w;
            for (std::size_t i=0; i<h; ++i) omissions+=(2+int(i))*layers[i];
            if (omissions<24) continue;
            check(h==2);
            ++counts[1];
            finish(a,q,w,layers[0],layers[1],counts);
        }
    }
    return counts;
}

int main() {
    std::cout<<"dimension 6 rank 4 scale 256\nnon-book signed triple matrices "<<triples()
             <<"\ncolumns t b a u g f | book-widths layer-shapes ordinary singleton pair triple\n";
    int total=0;
    for (int t:{5,6}) for (int g:{3,4}) for (int a=7; a<=22; ++a) {
        if (t==5 && (g!=4 || a<8 || a>18)) continue;
        if (t==6 && g==3 && a!=7) continue;
        auto counts=profile(a,4+g+3+t);
        std::cout<<t<<' '<<t-3<<' '<<a<<" 4 "<<g<<" 3 |";
        for (auto count:counts) std::cout<<' '<<count;
        std::cout<<'\n';
        ++total;
    }
    check(total==28);
    std::cout<<"profiles 28 excluded 28 remaining 0\n[WHOLE d=6 k=4 CLOSED]\n";
}
