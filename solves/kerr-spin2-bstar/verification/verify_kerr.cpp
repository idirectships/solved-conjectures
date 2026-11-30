// Exact spin-2 certificate. Build instructions are in KERR_BSTAR_REPORT.md.
#include "exact.hpp"
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <vector>

using Q = Rational;
using Exponents = std::array<int, 6>;
void require(bool truth, const char* message) {
    if (!truth) throw std::runtime_error(message);
}

// A sparse rational polynomial. Variables are local to each identity.
struct Poly {
    std::map<Exponents, Q> terms;
    Poly(long n = 0) : Poly(Q(n)) {}
    Poly(Q q) { if (q.sign()) terms.emplace(Exponents{}, q); }
    void add(Exponents e, const Q& q) {
        if (!q.sign()) return;
        auto [it, inserted] = terms.emplace(e, q);
        if (!inserted) {
            it->second = it->second + q;
            if (!it->second.sign()) terms.erase(it);
        }
    }
    static Poly variable(int axis) {
        Poly result;
        Exponents e{};
        e.at(axis) = 1;
        result.add(e, 1);
        return result;
    }
    Poly coeff(int axis, int degree) const {
        Poly result;
        for (auto [e, q] : terms) {
            if (e[axis] == degree) {
                auto rest = e;
                rest[axis] = 0;
                result.add(rest, q);
            }
        }
        return result;
    }
    Q scalar() const {
        if (terms.empty()) return 0;
        require(terms.size() == 1 && terms.begin()->first == Exponents{}, "expected scalar");
        return terms.begin()->second;
    }
    Poly diff(int axis) const {
        Poly result;
        for (const auto& [e, q] : terms) {
            auto d = e;
            if (d[axis]-- > 0) result.add(d, q*e[axis]);
        }
        return result;
    }
    Q eval(const Q& t) const {
        Q result;
        for (const auto& [e, q] : terms) {
            require(std::all_of(e.begin()+1, e.end(), [](int k){ return k == 0; }), "univariate eval");
            result = result + q*power(t, e[0]);
        }
        return result;
    }
    friend Poly operator+(Poly a, const Poly& b) {
        for (const auto& [e,q] : b.terms) a.add(e,q);
        return a;
    }
    friend Poly operator-(Poly a, const Poly& b) {
        for (const auto& [e,q] : b.terms) a.add(e,-q);
        return a;
    }
    friend Poly operator*(const Poly& a, const Poly& b) {
        Poly result;
        for (const auto& [e, u] : a.terms) for (const auto& [f, v] : b.terms) {
            Exponents sum{};
            for (size_t k=0; k<sum.size(); ++k) sum[k]=e[k]+f[k];
            result.add(sum,u*v);
        }
        return result;
    }
};
void identity(const Poly& difference, const char* message) {
    require(difference.terms.empty(), message);
}

const Q cut(33,32), lower(1505725059,10000000), upper(1505725061,10000000);
const Q tight(15057250605L,100000000);

Poly extremal(Poly t, Poly m, Poly L) {
    return power(L*(L+2),2) + 40*t*power(L,2)*(m-t) + 48*t*L*(m+t)
         + 144*power(t*(m-t),2) + 144*power(t,2);
}

int subdivide(std::vector<Integer> row, int depth) {
    if (std::all_of(row.begin(),row.end(),[](const Integer& a){return a.sign()>0;})) return 1;
    require(depth<40 && row.front().sign()>0 && row.back().sign()>0, "Bernstein certificate failed");
    int n = static_cast<int>(row.size())-1;
    std::vector<Integer> left(n+1), right(n+1);
    for (int j=n; j>=0; --j) {
        left[n-j]=times_pow2(row.front(),j);
        right[j]=times_pow2(row[j],j);
        for (int i=0; i<j; ++i) row[i]=row[i]+row[i+1];
    }
    return subdivide(std::move(left),depth+1) + subdivide(std::move(right),depth+1);
}

int positive(const Poly& p, Q a=0, Q b=cut) {
    require(a<b && !p.terms.empty(), "empty interval or zero polynomial");
    int n=p.terms.rbegin()->first[0];
    // Scale p(a+(b-a)y) by a common positive integer. Horner composition
    // operates on integers, with an extra factor D per multiplication.
    Integer denom(1);
    for (const auto& [e,q] : p.terms) denom=denom*exact_div(q.den,gcd(denom,q.den));
    Integer D=a.den*b.den, A=a.num*b.den, W=b.num*a.den+(-A);
    Integer Dpower(1);
    std::vector<Integer> monomials;
    for (int i=n; i>=0; --i) {
        std::vector<Integer> next(monomials.size()+1);
        for (size_t j=0; j<monomials.size(); ++j) {
            next[j]=next[j]+A*monomials[j];
            next[j+1]=next[j+1]+W*monomials[j];
        }
        Q q=p.coeff(0,i).scalar();
        next[0]=next[0]+q.num*exact_div(denom,q.den)*Dpower;
        monomials=std::move(next);
        Dpower=Dpower*D;
    }
    // Multiplying the Bernstein coefficients by n! clears binomial denominators.
    std::vector<Integer> factorial(n+1,1), row(n+1);
    for (int i=1; i<=n; ++i) factorial[i]=factorial[i-1]*i;
    for (int i=0; i<=n; ++i) {
        Integer term=monomials[i]*factorial[i]*factorial[n-i], binomial(1);
        for (int k=i; k<=n; ++k) {
            row[k]=row[k]+term*binomial;
            binomial=exact_div(binomial*(k+1), k+1-i);
        }
    }
    return subdivide(std::move(row),0);
}

void check_identities() {
    Poly c=Poly::variable(0), m=Poly::variable(1), L=Poly::variable(2), u=Poly::variable(3);
    Poly d=c*(m-c);
    identity((power(L+2,2)+4*d)*(power(L,2)+36*d)+(2*L+3)*(96*c*c-48*m*c)
        +144*(u*u-c*c) - extremal(c,m,L)-144*(u*u-c*c),"product identity");

    Poly x=c, j=L, k=u, s=Poly::variable(4), freq=Poly::variable(5);
    Poly p=1-x*x, numerator=0-k-j*x; // p*w'/w
    identity(p*(0-numerator.diff(0)-j*(j+1)+s*s)-numerator*numerator+power(m+s*x,2)
        -(m*m+s*s-j*j-k*k+2*(m*s-j*k)*x),"spherical quotient");
    Poly drift=2*x-2*numerator;
    identity(drift-(2*k+(2*j+2)*x),"drift");
    Poly J=j+1, D=0-s*freq; // logarithmic derivative D/J
    identity(drift*D*J-p*D*D+(2*s*freq*x+freq*freq*p)*J*J
        -(2*k*D*J+(J*J-s*s)*freq*freq*p),"all-spin quotient");

    Poly R=c,b=m,H=L,S=u;
    Poly N=R*R-2*R+b, Vden=R*R+b;
    auto cubic=[&](const Poly& r){return power(r,3)-3*r*r+b*(r+1);};
    identity(2*N*Vden.diff(0)-N.diff(0)*Vden-2*cubic(R),"potential derivative");
    // S = 1 + sqrt(2) satisfies S^2 - 2S - 1 = 0. Check divisibility.
    identity(cubic(S)-(b-1)*(S+1)-(S-1)*(S*S-2*S-1),"lower bracket");
    identity(cubic(3)-4*b,"upper bracket");
    Poly divisorH=H*(R*R+(H-3)*R)-b;
    identity(H*cubic(R)-(R-H)*divisorH-R*cubic(H),"trapping factorization");
    identity(S*divisorH-H*(R-1)*(S*R+1)
        -((H-S)*R*H*S+(H-S)+(1-b)*S)-H*R*(S*S-2*S-1),"sharp factor");
    std::cout << "axisymmetric principal Morawetz coefficient: sharp extremal factor\n";
}

void check_higher() {
    Poly c=Poly::variable(0), z=Poly::variable(1);
    int leaves=0;
    for (int ell=3; ell<=5; ++ell) for (int m=-ell; m<=ell; ++m) {
        Poly base=ell*(ell+1)-2-(4+2*m)*c;
        Poly certificate=extremal(c,m,base+z)-151;
        for (const auto& term : certificate.terms)
            require(term.first[1] <= 4, "unexpected shifted angular degree");
        for (int i=0; i<=4; ++i) leaves+=positive(certificate.coeff(1,i));
    }
    Poly ell=6+c, base=ell*(ell+1)-2-cut*(4+2*ell), L=base+z;
    Poly crude=power(L*(L+2),2)-40*cut*(ell+cut)*L*L-48*cut*(ell+cut)*L-151;
    for (const Poly* poly : {&base,&crude}) {
        require(poly->terms.at(Exponents{}).sign()>0,"orthant constant");
        for (const auto& term : poly->terms) require(term.second.sign()>0,"orthant coefficient");
    }
    std::cout << "ell=3..5: " << leaves << " Bernstein leaves; ell>=6: orthant certificate\n";
}

std::pair<Poly,Q> quasimode(int m, int order) {
    Poly x=Poly::variable(0), p=1-x*x, drift=2*m+6*x, eigen=4;
    std::vector<Poly> d(order+1);
    std::vector<Q> norms(order+1);
    for (int k=1; k<=order; ++k) {
        Poly convolution;
        for (int j=1; j<k; ++j) convolution=convolution+d[j]*d[k-j];
        Poly source=0-p*convolution;
        if (k==1) source=source+4*x-2*m;
        if (k==2) source=source+p;
        Poly rem=source;
        for (int n=k; n>0; --n) {
            Q coefficient=-rem.coeff(0,n).scalar()/(n+5);
            Poly term=coefficient*power(x,n-1);
            d[k]=d[k]+term;
            rem=rem+drift*term-p*term.diff(0);
        }
        identity(source+drift*d[k]-p*d[k].diff(0)-rem,"local quotient recurrence");
        eigen=eigen+rem.scalar()*power(x,k); // eigen uses the same formal axis for c
        for (const auto& term : d[k].terms)
            norms[k]=norms[k]+(term.second.sign()<0 ? -term.second : term.second);
    }
    Q K;
    for (int i=1; i<=order; ++i) for (int j=order+1-i; j<=order; ++j)
        K=K+norms[i]*norms[j]*power(cut,i+j-order-1);
    return {eigen,K};
}

void check_lowest(const Q& floor) {
    require(4+8*cut+cut*cut+1<15,"L enclosure");
    require(4*15*15*15+12*15*15+8*15+80*cut*15*(2+cut)+48*cut*(2+cut)<24000,"derivative bound");
    Poly c=Poly::variable(0);
    for (int m=-2; m<=2; ++m) {
        int order = m==2 ? 20 : 10;
        auto [P,K]=quasimode(m,order);
        require(K*power(cut,order+1)<1,"trial error");
        Poly center=extremal(c,m,P), error=24000*K*power(c,order+1);
        Q target = m==2 ? floor : Q(151);
        int leaves=positive(center-error-target);
        std::cout << "ell=2, m=" << m << ": order " << order << ", " << leaves
                  << " Bernstein leaves, C2>" << target.str() << '\n';
        if (m!=2) continue;
        Q left(7386,10000), right(7387,10000);
        positive(center-error-upper,0,left);
        positive(center-error-upper,right,cut);
        std::cout << "all minimizing c>=0 lie in (" << left.str() << ", " << right.str() << ")\n";
        Q t(92331,125000), u=t+Q(1,1000000000000L), delta=K*power(t,order+1);
        require(0<t && t<u && t<cut,"witness domain");
        Q angular=P.eval(t);
        require(Q(-8023981101L,10000000000L)<angular-delta &&
                angular+delta<Q(-8023981100L,10000000000L),"angular witness");
        Q witness=(center+error).eval(t)+144*(u*u-t*t);
        require(witness<tight && tight<upper,"subextremal upper witness and mutation counterexample");
        std::cout << "subextremal witness: c=" << t.str() << ", M*omega=c+1/10^12, C2<" << upper.str() << '\n';
    }
}

int main(int argc, char** argv) {
    try {
        require(argc==1 || (argc==2 && std::string(argv[1])=="--tight-lower"),"usage: verify_kerr [--tight-lower]");
        Q floor=argc==2 ? tight : lower;
        check_identities();
        require(151<144*cut*cut && floor<upper && upper<151,"frequency split");
        check_higher();
        check_lowest(floor);
        std::cout << "PASS: " << floor.str() << " < sharp floor < " << upper.str() << " (exact rationals)\n";
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
