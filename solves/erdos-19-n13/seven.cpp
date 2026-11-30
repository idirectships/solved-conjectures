// Independent verifier for the exceptional six-outside-point configurations.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U64=std::uint64_t;
using Key=std::array<U64,8>;
using Perm=std::array<int,64>;
void check(bool b) { if (!b) throw std::runtime_error("invalid seven-line certificate"); }
U64 bit(int i) {return U64{1}<<i;}
int pop(int x) {return __builtin_popcount(static_cast<unsigned>(x));}

U64 specialOutside(int kind) {
    if (kind==2) return bit(7)|bit(9)|bit(17)|bit(33);
    U64 base=bit(3)|bit(5)|bit(9)|bit(17);
    return kind==0 ? base|bit(33) : base;
}
std::vector<Perm> permutations(int kind) {
    std::array<int,6> p{0,1,2,3,4,5};
    std::vector<Perm> result;
    do {
        if ((kind==1 && p[5]!=5) || (kind==2 && (p[1]>2 || p[2]>2))) continue;
        Perm m{};
        for (int x=1;x<64;++x) {
            int i=__builtin_ctz(static_cast<unsigned>(x));
            m[x]=m[x&(x-1)]|(1<<p[i]);
        }
        result.push_back(m);
    } while (std::next_permutation(p.begin()+1,p.end()));
    return result;
}

// Count models on named anchors by partitioning the remaining outside pairs
// first. Anonymous new anchors carry their number of unused label choices.
struct Count {
    struct Block {int mask, pairs;};
    std::array<std::vector<Block>,10> choices;
    std::array<int,7> anchors{};
    Count() {
        for (int trace=2;trace<64;trace+=2) if (pop(trace)>=2) {
            int ps=0, i=0;
            for (int a=1;a<=5;++a) for (int b=a+1;b<=5;++b,++i)
                if ((trace>>a)&(trace>>b)&1) ps |= 1<<i;
            for (int j=0;j<10;++j) if (ps&(1<<j)) choices[j].push_back({trace,ps});
        }
    }
    U64 visit(int left, int used) {
        if (!left) return 1;
        U64 total=0;
        for (auto [mask,pairs] : choices[__builtin_ctz(static_cast<unsigned>(left))]) {
            if ((left & pairs)!=pairs) continue;
            int next=left^pairs;
            total+=visit(next,used);
            for (int a=0;a<used;++a) if (!(anchors[a]&mask)) {
                anchors[a] |= mask;
                total+=visit(next,used);
                anchors[a] ^= mask;
            }
            if (used<7) {
                anchors[used]=mask;
                total+=(7-used)*visit(next,used+1);
                anchors[used]=0;
            }
        }
        return total;
    }
    U64 labeled(int kind) {
        if (kind==1) {anchors[0]=33; return 7*visit(1023,1);}
        return visit(kind==2 ? 1022 : 1023,0);
    }
};
struct VerifyCase {
    int kind;
    std::vector<Perm> maps;
    std::set<Key> representatives;
    U64 weight=0;
    explicit VerifyCase(int k):kind(k),maps(permutations(k)) {}
    void add(const Key& key,std::istringstream& in) {
        check(std::is_sorted(key.begin()+1,key.end()));
        check(representatives.insert(key).second);
        std::set<Key> images;
        for (auto& m : maps) {
            Key image{};
            for (int j=0;j<8;++j) for (U64 t=key[j];t;t &= t-1)
                image[j] |= bit(m[__builtin_ctzll(t)]);
            std::sort(image.begin()+1,image.end());
            images.insert(image);
        }
        check(*images.begin()==key);
        U64 labelings=1;
        int empty=std::count(key.begin()+1,key.end(),U64{0});
        for (int i=empty+1;i<=7;++i) labelings*=i;
        std::vector<int> edges{8128}; // bits 6 through 12
        U64 outsideAtZero=0, anchoredAtZero=0;
        std::array<int,13> usedPair{};
        auto insert=[&](int edge) {
            for (int i=0;i<13;++i) if (edge&(1<<i)) {
                int others=edge^(1<<i);
                check(!(usedPair[i]&others));
                usedPair[i] |= others;
            }
        };
        insert(edges.front());
        for (int j=0;j<8;++j) for (U64 t=key[j];t;t &= t-1) {
            int s=__builtin_ctzll(t);
            check(pop(s)>=2);
            if (s&1) (j ? anchoredAtZero : outsideAtZero) |= bit(s);
            int edge=s|(j ? 1<<(5+j) : 0);
            insert(edge);
            edges.push_back(edge);
        }
        check(outsideAtZero==specialOutside(kind) && anchoredAtZero==(kind==1 ? bit(33) : 0));
        for (int i=0;i<6;++i) {
            check(((usedPair[i]|(1<<i))&63)==63);
            for (int a=6;a<13;++a) if (!(usedPair[i]&(1<<a))) edges.push_back((1<<i)|(1<<a));
        }
        std::sort(edges.begin(),edges.end());
        std::array<int,13> at{};
        for (int e : edges) {
            int c;
            check(bool(in>>c) && c>=0 && c<13);
            for (int i=0;i<13;++i) if (e&(1<<i)) {
                check(!(at[i]&(1<<c))); at[i]|=1<<c;
            }
        }
        std::string extra;
        check(!(in>>extra) && in.eof());
        weight+=labelings*images.size();
    }
};

int main(int argc,char** argv) {
    try {
        check(argc==2);
        std::ifstream in(argv[1]);
        check(in.good());
        std::array<VerifyCase,3> cases{VerifyCase(0),VerifyCase(1),VerifyCase(2)};
        std::string line;
        while (std::getline(in,line)) {
            std::istringstream row(line);
            int kind;
            Key key{};
            check(bool(row>>kind) && kind>=0 && kind<3);
            for (U64& t : key) check(bool(row>>t));
            cases[kind].add(key,row);
        }
        check(in.eof());
        for (auto& c : cases) {
            check(Count().labeled(c.kind)==c.weight);
            std::cout<<"seven case "<<c.kind<<" representatives "<<c.representatives.size()
                     <<" labeled "<<c.weight<<'\n';
        }
    } catch (const std::exception& e) {std::cerr<<e.what()<<'\n'; return 1;}
}
