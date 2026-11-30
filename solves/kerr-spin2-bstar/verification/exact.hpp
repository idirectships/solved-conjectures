// Small exact integer and rational value types over OpenSSL's BIGNUM.
#pragma once
#include <openssl/bn.h>
#include <memory>
#include <stdexcept>
#include <string>
#include <utility>

class Integer {
    using Pointer = std::unique_ptr<BIGNUM, decltype(&BN_free)>;
    Pointer value{BN_new(), BN_free};

    static BN_CTX* context() {
        static const std::unique_ptr<BN_CTX, decltype(&BN_CTX_free)> ctx(BN_CTX_new(), BN_CTX_free);
        if (!ctx) throw std::bad_alloc();
        return ctx.get();
    }
    static void check(int ok) {
        if (!ok) throw std::runtime_error("BIGNUM operation failed");
    }
public:
    Integer(long n = 0) {
        if (!value) throw std::bad_alloc();
        const unsigned long magnitude = n < 0 ? 0UL - static_cast<unsigned long>(n) : n;
        check(BN_set_word(value.get(), magnitude));
        BN_set_negative(value.get(), n < 0);
    }
    Integer(const Integer& other) : value(BN_dup(other.value.get()), BN_free) {
        if (!value) throw std::bad_alloc();
    }
    Integer(Integer&&) = default;
    Integer& operator=(Integer other) { value.swap(other.value); return *this; }
    bool zero() const { return BN_is_zero(value.get()); }
    bool one() const { return BN_is_one(value.get()); }
    int sign() const { return zero() ? 0 : (BN_is_negative(value.get()) ? -1 : 1); }
    std::string str() const {
        char* p = BN_bn2dec(value.get());
        if (!p) throw std::bad_alloc();
        std::string result(p);
        OPENSSL_free(p);
        return result;
    }
    friend Integer operator+(const Integer& a, const Integer& b) {
        Integer r;
        check(BN_add(r.value.get(), a.value.get(), b.value.get()));
        return r;
    }
    friend Integer operator-(const Integer& a) {
        Integer r(a);
        BN_set_negative(r.value.get(), a.sign() > 0);
        return r;
    }
    friend Integer operator*(const Integer& a, const Integer& b) {
        Integer r;
        check(BN_mul(r.value.get(), a.value.get(), b.value.get(), context()));
        return r;
    }
    friend Integer exact_div(const Integer& a, const Integer& b) {
        if (b.one()) return a;
        Integer q, rem;
        check(BN_div(q.value.get(), rem.value.get(), a.value.get(), b.value.get(), context()));
        if (!rem.zero()) throw std::logic_error("non-exact division");
        return q;
    }
    friend Integer gcd(const Integer& a, const Integer& b) {
        if (a.one() || b.one()) return 1;
        Integer r;
        check(BN_gcd(r.value.get(), a.value.get(), b.value.get(), context()));
        return r;
    }
    friend Integer times_pow2(const Integer& a, int n) {
        Integer r;
        check(BN_lshift(r.value.get(), a.value.get(), n));
        return r;
    }
};

class Rational {
public:
    Integer num, den;
    Rational(long n = 0) : num(n), den(1) {}
    Rational(Integer n, Integer d) {
        if (d.zero()) throw std::logic_error("zero denominator");
        if (d.sign() < 0) { n = -n; d = -d; }
        Integer g = gcd(n, d);
        num = exact_div(n, g);
        den = exact_div(d, g);
    }
    int sign() const { return num.sign(); }
    std::string str() const { return den.one() ? num.str() : num.str() + "/" + den.str(); }
    friend Rational operator+(const Rational& a, const Rational& b) {
        return {a.num*b.den+b.num*a.den, a.den*b.den};
    }
    friend Rational operator-(const Rational& a) { Rational r(a); r.num = -r.num; return r; }
    friend Rational operator-(const Rational& a, const Rational& b) { return a + (-b); }
    friend Rational operator*(const Rational& a, const Rational& b) {
        return {a.num*b.num, a.den*b.den};
    }
    friend Rational operator/(const Rational& a, const Rational& b) {
        return {a.num*b.den, a.den*b.num};
    }
    friend bool operator<(const Rational& a, const Rational& b) {
        return (a.num*b.den + -(b.num*a.den)).sign() < 0;
    }
};

template<class T> T power(T base, int degree) {
    T result(1);
    while (degree > 0) {
        if (degree % 2) result = result * base;
        degree /= 2;
        if (degree) base = base * base;
    }
    return result;
}
