#pragma once
#include "rational.hpp"
#include <algorithm>
#include <array>
#include <cctype>
#include <fstream>
#include <iostream>
#include <map>
#include <string>

namespace audit {
using Poly=std::map<std::string,long>;
inline Poly sum(Poly a,const Poly& b,int sign) {
    for (const auto& [m,n]:b) {
        a[m]+=sign*n;
        if (!a[m]) a.erase(m);
    }
    return a;
}
inline Poly multiply(const Poly& a,const Poly& b) {
    Poly c;
    for (const auto& [m,u]:a) for (const auto& [n,v]:b) {
        std::string monomial=m+n;
        std::sort(monomial.begin(),monomial.end());
        c[monomial]+=u*v;
        if (!c[monomial]) c.erase(monomial);
    }
    return c;
}
class Polynomial {
    std::string text;
    size_t pos=0;
    char peek() const { return pos<text.size()?text[pos]:'\0'; }
    bool take(char c) {
        if (peek()!=c) return false;
        ++pos;
        return true;
    }
    Poly atom() {
        if (take('-')) return sum({},atom(),-1);
        if (take('S')) {
            if (!take('(')) throw std::runtime_error("bad square");
            auto p=expression();
            if (!take(')')) throw std::runtime_error("missing parenthesis");
            return multiply(p,p);
        }
        if (take('(')) {
            auto p=expression();
            if (!take(')')) throw std::runtime_error("missing parenthesis");
            return p;
        }
        if (peek()>='0' && peek()<='9') {
            long n=0;
            while (peek()>='0' && peek()<='9') n=10*n+(text[pos++]-'0');
            if (!n) return {};
            return {{"",n}};
        }
        if (peek()>='a' && peek()<='z') return {{text.substr(pos++,1),1}};
        throw std::runtime_error("invalid polynomial");
    }
    Poly term() {
        auto p=atom();
        while (take('*')) p=multiply(p,atom());
        return p;
    }
    Poly expression() {
        auto p=term();
        while (peek()=='+' || peek()=='-') {
            int sign=(text[pos++]=='+'?1:-1);
            p=sum(p,term(),sign);
        }
        return p;
    }
public:
    explicit Polynomial(std::string s):text(std::move(s)) {}
    Poly expand() {
        auto p=expression();
        if (pos!=text.size()) throw std::runtime_error("trailing input");
        return p;
    }
};

inline void identities(const char *filename = "identities.txt") {
    std::ifstream file(filename);
    if (!file) throw std::runtime_error("missing polynomial identities");
    std::string s;
    while (std::getline(file,s)) {
        if (s.empty() || s[0]=='#') continue;
        s.erase(std::remove_if(s.begin(),s.end(),[](unsigned char c){return std::isspace(c);}),s.end());
        const size_t a=s.find('|'), b=s.find('|',a+1);
        if (a==s.npos || b==s.npos) throw std::runtime_error("invalid identity");
        if (Polynomial(s.substr(a+1,b-a-1)).expand()!=Polynomial(s.substr(b+1)).expand())
            throw std::runtime_error("invalid identity "+s.substr(0,a));
        std::cout << "identity " << s.substr(0,a) << '\n';
    }
}

inline void flags() {
    int count=0;
    for (unsigned mask=0;mask<1024;++mask) {
        std::array<unsigned,5> nb{};
        unsigned bit=1;
        for (int i=0;i<5;++i) for (int j=i+1;j<5;++j,bit*=2) if (mask&bit) {
            nb[i]|=1U<<j;
            nb[j]|=1U<<i;
        }
        auto adj=[&](int i,int j){return static_cast<int>((nb[i]>>j)&1U);};
        if (!adj(2,3)) continue;
        bool triangle=false;
        for (int i=0;i<5;++i) for (int j=0;j<i;++j)
            if (adj(i,j) && (nb[i]&nb[j])) triangle=true;
        if (triangle) continue;
        std::array<int,2> mass{}, square_flag{};
        int direct=0;
        for (int u=0;u<2;++u) {
            const int i=1-u;
            if (adj(u,2) && adj(i,4) && adj(u,4)!=adj(i,2)) ++direct;
            mass[u]=adj(u,2)+adj(u,4);
            const int common=adj(u,2)&adj(u,4);
            square_flag[u]=4*common-mass[u];
            if ((adj(2,4) && common) || (adj(3,4) && common<mass[u]+adj(u,3)-1))
                throw std::runtime_error("invalid codegree inequality");
        }
        if (adj(2,4)+adj(3,4)>1) throw std::runtime_error("overlapping wedges");
        for (auto a : {std::array<int,3>{0,3,4}, std::array<int,3>{2,1,4}}) {
            if (!adj(a[1],a[2])) continue;
            int left=adj(a[0],a[1]), right=adj(a[0],a[2]);
            if (left+right!=(left^right)) throw std::runtime_error("invalid cut recovery");
        }
        const int expanded=mass[0]*mass[1]-square_flag[0]*square_flag[1];
        if (expanded!=4*direct) throw std::runtime_error("invalid switch expansion");
        std::cout << "flag5 " << mask << ' ' << direct << ' ' << expanded << '\n';
        ++count;
    }
    std::cout << "flag5-count " << count << '\n';
}

inline void barrier() {
    const Q x(2,5), y(3,5), q(7,1000), j(71,2000), b(13,125), t(23,1000);
    const Q a=(Q(1,2)-x)/y, z=b/(x*y), p=2*j/sq(y);
    const Q L=std::max(Q(0),5*z/2-1), cx=q+a*b, cy=j*(1-2*a);
    const Q left=2*(q+j)*sq(z), right=x*y*(sq(z)/2-p*(sq(z)/2+2*sq(L)));
    if (q+j>Q(2,47) || q+j+b>=Q(3197,20000) || p<a || cx<=t || cy<=t ||
        q+x*(Q(1,2)-x)/2<=t || left>right) throw std::runtime_error("barrier arithmetic");
    std::cout << "relaxation-at-23/1000 " << cx << ' ' << cy << ' ' << left << ' ' << right << '\n';
}
} // namespace audit
