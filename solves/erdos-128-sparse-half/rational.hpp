// GMP-backed exact arithmetic through isl's public, opaque C value interface.
// The runtime supplied with GCC suffices on systems without the isl headers.
#pragma once
#include <cstdlib>
#include <ostream>
#include <stdexcept>
#include <string>
#if __has_include(<isl/val.h>)
#include <isl/val.h>
#else
extern "C" {
struct isl_ctx;
struct isl_val;
isl_ctx *isl_ctx_alloc();
void isl_ctx_free(isl_ctx *);
isl_val *isl_val_int_from_si(isl_ctx *, long);
isl_val *isl_val_copy(isl_val *);
isl_val *isl_val_free(isl_val *);
isl_val *isl_val_add(isl_val *, isl_val *);
isl_val *isl_val_sub(isl_val *, isl_val *);
isl_val *isl_val_mul(isl_val *, isl_val *);
isl_val *isl_val_div(isl_val *, isl_val *);
int isl_val_lt(isl_val *, isl_val *);
int isl_val_eq(isl_val *, isl_val *);
char *isl_val_to_str(isl_val *);
}
#endif

class Q {
    struct Context {
        isl_ctx *value = isl_ctx_alloc();
        ~Context() { isl_ctx_free(value); }
    };
    static isl_ctx *context() { static Context ctx; return ctx.value; }
    isl_val *value;
    struct Adopt {};
    Q(isl_val *v, Adopt) : value(v) {
        if (!v) throw std::runtime_error("isl arithmetic failure");
    }
    isl_val *copy() const { return isl_val_copy(value); }
    static bool checked_bool(int result) {
        if (result<0) throw std::runtime_error("isl comparison failure");
        return result!=0;
    }
public:
    Q(long n = 0) : Q(isl_val_int_from_si(context(), n), Adopt{}) {}
    Q(long n, long d) : Q(Q(n)/Q(d)) {}
    Q(const Q& q) : Q(q.copy(), Adopt{}) {}
    ~Q() { isl_val_free(value); }
    Q& operator=(const Q& q) {
        auto *new_value = q.copy();
        isl_val_free(value);
        value = new_value;
        return *this;
    }
    friend Q operator+(const Q& a,const Q& b) { return Q(isl_val_add(a.copy(),b.copy()),Adopt{}); }
    friend Q operator-(const Q& a,const Q& b) { return Q(isl_val_sub(a.copy(),b.copy()),Adopt{}); }
    friend Q operator*(const Q& a,const Q& b) { return Q(isl_val_mul(a.copy(),b.copy()),Adopt{}); }
    friend Q operator/(const Q& a,const Q& b) {
        if (b == Q(0)) throw std::domain_error("division by zero");
        return Q(isl_val_div(a.copy(),b.copy()),Adopt{});
    }
    friend bool operator<(const Q& a,const Q& b) { return checked_bool(isl_val_lt(a.value,b.value)); }
    friend bool operator==(const Q& a,const Q& b) { return checked_bool(isl_val_eq(a.value,b.value)); }
    friend bool operator>(const Q& a,const Q& b) { return b<a; }
    friend bool operator<=(const Q& a,const Q& b) { return !(b<a); }
    friend bool operator>=(const Q& a,const Q& b) { return !(a<b); }
    friend std::ostream& operator<<(std::ostream& os,const Q& q) {
        char *s = isl_val_to_str(q.value);
        if (!s) throw std::runtime_error("isl formatting failure");
        os << s;
        std::free(s);
        return os;
    }
};

inline Q sq(const Q& a) { return a*a; }
inline Q upper_root(const Q& a) {
    // First grid point strictly above sqrt(a), by integer comparisons.
    const long scale = 10000000000L;
    const Q scaled = a*scale*scale;
    long lo = 0, hi = scale;
    while (sq(Q(hi)) <= scaled) {
        if (hi > (1L<<60)) throw std::overflow_error("square root search");
        hi *= 2;
    }
    while (lo+1 < hi) {
        const long mid = lo+(hi-lo)/2;
        if (sq(Q(mid)) <= scaled) lo=mid;
        else hi=mid;
    }
    return Q(hi,scale);
}
