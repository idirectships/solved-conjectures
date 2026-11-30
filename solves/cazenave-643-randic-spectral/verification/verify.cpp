#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Int = std::int64_t;
using Edges = std::vector<std::pair<int, int>>;
using Matrix = std::vector<std::vector<Int>>;
using Poly = std::vector<Int>;

static void check(bool valid, const std::string& label) {
    if (!valid) throw std::runtime_error(label);
}

static std::vector<int> degrees(const Edges& graph) {
    int n = 0;
    for (auto [u, v] : graph) n = std::max({n, u + 1, v + 1});
    std::vector<int> d(n);
    for (auto [u, v] : graph) {
        ++d[u];
        ++d[v];
    }
    return d;
}

// Expand det(xI-M) by rows. A mask specifies which columns were used by
// earlier rows. Each new column introduces one inversion per larger used one.
static Poly characteristic(const Matrix& matrix) {
    const int n = static_cast<int>(matrix.size());
    const unsigned states = 1u << n;
    std::vector<Poly> det(states, Poly(n + 1));
    det[0][0] = 1;
    for (unsigned mask = 0; mask + 1 < states; ++mask) {
        int row = 0;
        for (unsigned bits = mask; bits; bits &= bits - 1) ++row;
        int sign = 1;
        for (int col = n - 1; col >= 0; --col) {
            const unsigned bit = 1u << col;
            if (mask & bit) {
                sign = -sign;
                continue;
            }
            auto& next = det[mask | bit];
            for (int k = 0; k <= row; ++k) {
                const Int term = sign * det[mask][k];
                next[k] -= matrix[row][col] * term;
                if (row == col) next[k + 1] += term;
            }
        }
    }
    return det.back(); // ascending degree
}

static void spectral(const std::string& name, const Edges& graph, bool laplacian,
                     Int scale, Int shift, int wanted_pos, int wanted_null) {
    const auto d = degrees(graph);
    const int n = static_cast<int>(d.size());
    Matrix a(n, Poly(n));
    for (auto [u, v] : graph) {
        check(u != v && !a[u][v], "simple graph");
        a[u][v] = a[v][u] = laplacian ? -1 : 1;
    }
    if (laplacian) {
        for (int i = 0; i < n; ++i) a[i][i] = d[i];
        Matrix square(n, Poly(n));
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < n; ++j)
                for (int k = 0; k < n; ++k)
                    square[i][j] += a[i][k] * a[k][j];
        a.swap(square);
    }
    for (int i = 0; i < n; ++i) {
        for (auto& entry : a[i]) entry *= scale;
        a[i][i] -= shift;
    }
    const Poly p = characteristic(a);
    int pos = 0, last = 0, nullity = 0;
    while (p.at(nullity) == 0) ++nullity;
    for (Int x : p) {
        if (!x) continue;
        int sign = x > 0 ? 1 : -1;
        if (last && last != sign) ++pos;
        last = sign;
    }
    check(pos == wanted_pos && nullity == wanted_null, name);
    std::cout << name << ' ' << pos << ' ' << nullity;
    for (auto it = p.rbegin(); it != p.rend(); ++it) std::cout << ' ' << *it;
    std::cout << '\n';
}

static void bull_extensions() {
    const Edges bull{{0,1},{0,2},{1,2},{0,3},{1,4}};
    for (int u = 0; u < 5; ++u) {
        for (int v = 0; v < 6; ++v) {
            Edges h = bull;
            h.emplace_back(u, 5);
            h.emplace_back(v, 6);
            const auto d = degrees(h);
            if (*std::max_element(d.begin(), d.end()) > 3) continue;
            spectral("bull-" + std::to_string(u) + std::to_string(v),
                     h, true, 1, 19, 1, 0);
        }
    }
}

static bool nonnegative_surd(Int a, Int b, Int d) {
    if (b == 0) return a >= 0;
    if (b > 0) return a >= 0 || b*b*d >= a*a;
    return a >= 0 && a*a >= b*b*d;
}

static void barbell(Int k, Int constant) {
    const Int d = k*(k-1);
    const Int a = 1 + k*(k-1-constant);
    const Int u = a*(a-d) + (4-k)*d;
    const Int v = 2*(2*a-d);
    check(nonnegative_surd(a, 2, d) && nonnegative_surd(u, v, d),
          "barbell-" + std::to_string(k));
    std::cout << "barbell " << k << ' ' << u << ' ' << v << ' ' << d << '\n';
}

static void run(const std::string& mutation) {
    const Edges claw{{0,1},{0,2},{0,3}};
    const Edges fork{{0,1},{0,2},{0,3},{1,4}};
    const Edges diamond{{0,1},{0,2},{1,2},{0,3},{1,3}};
    Edges tail = diamond;
    tail.emplace_back(2,4);
    const std::vector<Int> x{-4,-4,7,3,-2};
    Int norm = 0, energy = 0;
    for (Int y : x) norm += y*y;
    for (auto [u, v] : tail) energy += (x[u]-x[v])*(x[u]-x[v]);
    const Int margin = energy*energy - 20*norm*norm;
    check(margin > 0, "diamond quotient");
    std::cout << "diamond-energy " << energy << ' ' << norm << ' ' << margin << '\n';

    spectral("star-A", claw, false, 1, 0, 1, 2);
    spectral("star-L2", claw, true, 1, mutation == "ii" ? 2 : 1, 1, 2);
    spectral("P5-L2", {{0,1},{1,2},{2,3},{3,4}}, true, 1, 5, 2, 0);
    spectral("fork-L2", fork, true, 1, 5, 2, 0);
    spectral("P4-A", {{0,1},{1,2},{2,3}}, false, 4, 3, 1, 0);
    spectral("P4-L2", {{0,1},{1,2},{2,3}}, true, 1, 4, 1, 1);
    spectral("K2-A", {{0,1}}, false, 1, -1, 1, 1);
    spectral("K2-L2", {{0,1}}, true, 1, mutation == "iii" ? 5 : 4, 0, 1);
    spectral("double-star", {{0,1},{0,2},{0,3},{1,4},{1,5}}, true, 1, 20, 1, 0);
    spectral("diamond-tail", tail, true, 1, 20, 1, 0);
    Edges g11 = diamond;
    for (auto [u, v] : diamond) g11.emplace_back(7+u, 7+v);
    for (auto edge : Edges{{2,4},{4,5},{5,6},{6,9}}) g11.push_back(edge);
    spectral("G11", g11, true, 1, 20, 2, 0);
    bull_extensions();
    spectral("two-long-arms", {{0,1},{0,2},{0,3},{1,4},{2,5}}, true, 1, 18, 1, 0);
    spectral("meeting-arms", {{0,1},{0,2},{0,3},{1,4},{2,4}}, true, 1, 18, 1, 0);
    spectral("one-long-arm", fork, true, 3, 52, 1, 0);

    for (int i = 0; i < 243; ++i) {
        const int n = i%3, s = i/3%3, t = i/9%3, r = i/27%3, m = i/81;
        const int gap = r-(t+1);
        check(2*m-2*r*(t+1) == 2*m-r*r-t*t-s + (s-n+1) + (n-2-2*t) + gap*gap,
              "energy identity");
    }
    std::cout << "energy-identity 243\n";
    for (int k : {3,4,20,80,1000}) barbell(k, mutation == "643" ? 2 : 1);
}

int main(int argc, char** argv) {
    try {
        std::string mutation;
        if (argc != 1) {
            check(argc == 3 && std::string(argv[1]) == "--mutate", "arguments");
            mutation = argv[2];
            check(mutation == "ii" || mutation == "iii" || mutation == "643", "mutation");
        }
        run(mutation);
    } catch (const std::exception& error) {
        std::cerr << "REJECT " << error.what() << '\n';
        return 1;
    }
}
