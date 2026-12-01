// Independent exact-integer verifier (C++17 twin of verify_cubic10_cert.py).
// Build: c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -o verify_cubic10_cert verify_cubic10_cert.cpp
// Run:   ./verify_cubic10_cert cubic10_cert_13.txt out.txt   |   ./verify_cubic10_cert cubic10_cert_13.txt --mutate
// Only standard headers are used.  Arithmetic is signed 128-bit integers (compiler extension, no floating point).
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

__extension__ typedef __int128 i128;

static const long SC = 4096;
static const i128 YU = static_cast<i128>(1000000000000LL);
static const int NV = 10;
static const int M = 45;
static int IXT[NV][NV];

static int ix(int i, int j) { return i < j ? IXT[i][j] : IXT[j][i]; }

static void init_pairs() {
    int k = 0;
    for (int i = 0; i < NV; i++)
        for (int j = i + 1; j < NV; j++) { IXT[i][j] = k++; }
}

typedef std::vector<std::pair<int, i128> > Coefs;
struct Row { Coefs c; i128 b; };

static void addc(Coefs &c, int v, int s) {
    for (auto &p : c) if (p.first == v) { p.second += s; return; }
    c.push_back(std::make_pair(v, static_cast<i128>(s)));
}

static std::vector<Row> static_rows(const std::vector<std::vector<long> > &cuts) {
    std::vector<Row> rows;
    for (int i = 0; i < NV; i++) for (int j = i + 1; j < NV; j++) for (int k = j + 1; k < NV; k++) {
        int a = ix(i, j), b = ix(i, k), c = ix(j, k);
        Row r1; r1.c = {{c, 1}, {a, -1}, {b, -1}}; r1.b = 0; rows.push_back(r1);
        Row r2; r2.c = {{b, 1}, {a, -1}, {c, -1}}; r2.b = 0; rows.push_back(r2);
        Row r3; r3.c = {{a, 1}, {b, -1}, {c, -1}}; r3.b = 0; rows.push_back(r3);
    }
    for (int a = 0; a < NV; a++) for (int b = a + 1; b < NV; b++) for (int c = b + 1; c < NV; c++) for (int d = c + 1; d < NV; d++) {
        int cyc[3][4] = {{a, b, c, d}, {a, c, b, d}, {a, b, d, c}};
        for (int t = 0; t < 3; t++) {
            int w = cyc[t][0], x = cyc[t][1], y = cyc[t][2], z = cyc[t][3];
            Row r; r.b = 0;
            addc(r.c, M + ix(w, y), 1); addc(r.c, M + ix(x, z), 1);
            addc(r.c, M + ix(w, x), -1); addc(r.c, M + ix(x, y), -1);
            addc(r.c, M + ix(y, z), -1); addc(r.c, M + ix(z, w), -1);
            rows.push_back(r);
        }
    }
    for (const auto &a : cuts) {
        Row r; long s = 0;
        for (int i = 0; i < NV; i++) s += a[i];
        for (int i = 0; i < NV; i++) for (int j = i + 1; j < NV; j++)
            if (a[i] * a[j] != 0) r.c.push_back(std::make_pair(ix(i, j), static_cast<i128>(4 * a[i] * a[j])));
        r.b = static_cast<i128>(s) * s * SC;
        rows.push_back(r);
    }
    return rows;
}

static Row dyn_row(int k, int i, long l, long u) {
    Row r;
    if (i < 5) {
        long t = l + static_cast<long>(i) * (u - l) / 4;
        r.c = {{M + k, -1}, {k, static_cast<i128>(2 * t)}};
        r.b = static_cast<i128>(t) * t;
    } else {
        r.c = {{M + k, 1}, {k, -static_cast<i128>(l + u)}};
        r.b = -static_cast<i128>(l) * u;
    }
    return r;
}

struct Node { char tag; int k; long s; std::vector<std::pair<long, i128> > ys; };
struct Data { std::vector<std::pair<int, int> > edges; long num, den; std::vector<std::vector<long> > cuts; std::vector<Node> nodes; };

static Data parse(const std::string &path) {
    std::ifstream f(path);
    if (!f) throw std::runtime_error("cannot open data");
    std::vector<std::string> lines; std::string ln;
    while (std::getline(f, ln)) lines.push_back(ln);
    size_t p = 0;
    if (lines.empty() || lines[p] != "CUBIC10-CERT 1") throw std::runtime_error("bad magic");
    p++;
    Data d;
    {
        std::istringstream is(lines.at(p)); std::string t; long ne; is >> t >> ne;
        if (t != "EDGES" || ne != 15) throw std::runtime_error("bad EDGES line");
        int deg[10] = {0};
        for (long q = 0; q < ne; q++) {
            int u, v; if (!(is >> u >> v)) throw std::runtime_error("bad EDGES line");
            if (!(0 <= u && u < v && v < 10)) throw std::runtime_error("bad edge");
            for (const auto &e : d.edges) if (e.first == u && e.second == v) throw std::runtime_error("duplicate edge");
            d.edges.push_back(std::make_pair(u, v)); deg[u]++; deg[v]++;
        }
        for (int q = 0; q < 10; q++) if (deg[q] != 3) throw std::runtime_error("edges are not a simple cubic graph on 10 vertices");
    }
    p++;
    { std::istringstream is(lines.at(p)); std::string t; is >> t >> d.num >> d.den; if (t != "T") throw std::runtime_error("bad T line"); }
    p++;
    long nk;
    { std::istringstream is(lines.at(p)); std::string t; is >> t >> nk; if (t != "CUTS") throw std::runtime_error("bad CUTS line"); }
    p++;
    for (long q = 0; q < nk; q++) {
        std::istringstream is(lines.at(p)); std::vector<long> a; long x;
        while (is >> x) a.push_back(x);
        if (static_cast<int>(a.size()) != NV) throw std::runtime_error("bad cut length");
        d.cuts.push_back(a); p++;
    }
    long nn;
    { std::istringstream is(lines.at(p)); std::string t; is >> t >> nn; if (t != "TREE") throw std::runtime_error("bad TREE line"); }
    p++;
    if (static_cast<long>(lines.size() - p) != nn) throw std::runtime_error("tree line count mismatch");
    for (long q = 0; q < nn; q++) {
        std::istringstream is(lines[p + q]); std::string t; is >> t; Node nd; nd.tag = 'S'; nd.k = 0; nd.s = 0;
        if (t == "S") { nd.tag = 'S'; is >> nd.k >> nd.s; }
        else if (t == "L") {
            nd.tag = 'L'; long m; is >> m;
            for (long z = 0; z < m; z++) { long r; long long y; is >> r >> y; nd.ys.push_back(std::make_pair(r, static_cast<i128>(y))); }
        } else throw std::runtime_error("bad node tag");
        d.nodes.push_back(nd);
    }
    return d;
}

struct Summary { long leaves, splits, maxdepth, cuts, static_rows, dual_entries; i128 min_slack; };

static std::string i128s(i128 x) {
    if (x == 0) return "0";
    bool neg = x < 0; if (neg) x = -x;
    std::string s;
    while (x > 0) { s.insert(s.begin(), static_cast<char>('0' + static_cast<int>(x % 10))); x /= 10; }
    return neg ? "-" + s : s;
}

struct Frame { char kind; int k; long l0, h0, s; };

static Summary verify(long num, long den, const std::vector<std::vector<long> > &cuts,
                      const std::vector<Node> &nodes, const std::vector<int> &c) {
    if (den <= 0 || num <= 0) throw std::runtime_error("bad bound");
    if (2 * num >= 25 * den) throw std::runtime_error("bound not below 25/2");
    for (const auto &a : cuts) {
        long mn = a[0], sm = 0;
        for (long v : a) { mn = std::min(mn, v); sm += v; }
        if (mn < 0 || sm <= 0) throw std::runtime_error("invalid copositive cut vector");
    }
    std::vector<Row> st = static_rows(cuts);
    long nst = static_cast<long>(st.size());
    long nrows = nst + 6 * M;
    i128 tn = static_cast<i128>(num) * SC * YU;
    std::vector<Frame> stack;
    long lo[M], hi[M];
    for (int v = 0; v < M; v++) { lo[v] = 0; hi[v] = SC; }
    bool pending = true;
    Summary sm; sm.leaves = sm.splits = sm.maxdepth = sm.dual_entries = 0; sm.cuts = static_cast<long>(cuts.size());
    sm.static_rows = nst; sm.min_slack = 0; bool have = false;
    for (const Node &nd : nodes) {
        if (!pending) throw std::runtime_error("nodes after tree closed");
        if (nd.tag == 'S') {
            int k = nd.k; long s = nd.s;
            if (!(0 <= k && k < M) || s % 4 != 0 || !(lo[k] < s && s < hi[k])) throw std::runtime_error("invalid split");
            stack.push_back(Frame{'P', k, lo[k], hi[k], s});
            hi[k] = s; sm.splits++;
            long depth = static_cast<long>(stack.size());
            if (depth > sm.maxdepth) sm.maxdepth = depth;
            if (depth > 10000) throw std::runtime_error("depth guard");
            continue;
        }
        i128 rc[2 * M];
        for (int v = 0; v < M; v++) { rc[v] = YU * c[v]; rc[M + v] = 0; }
        i128 tot = 0; long prev = -1;
        for (const auto &ry : nd.ys) {
            long rid = ry.first; i128 y = ry.second;
            if (rid <= prev || rid >= nrows) throw std::runtime_error("bad row id order");
            prev = rid;
            if (y <= 0) throw std::runtime_error("nonpositive multiplier");
            Row r;
            if (rid < nst) r = st[rid];
            else {
                long q = rid - nst;
                if (q < 5 * M) { int k = static_cast<int>(q / 5); r = dyn_row(k, static_cast<int>(q % 5), lo[k], hi[k]); }
                else { int k = static_cast<int>(q - 5 * M); r = dyn_row(k, 5, lo[k], hi[k]); }
            }
            tot += y * r.b;
            for (const auto &p : r.c) rc[p.first] -= y * p.second;
        }
        for (int v = 0; v < 2 * M; v++) {
            i128 l, u;
            if (v < M) { l = lo[v]; u = hi[v]; }
            else { l = static_cast<i128>(lo[v - M]) * lo[v - M]; u = static_cast<i128>(hi[v - M]) * hi[v - M]; }
            i128 a = rc[v] * l, b = rc[v] * u;
            tot += a > b ? a : b;
        }
        i128 slack = tn - tot * den;
        if (slack < 0) throw std::runtime_error("leaf bound exceeds target");
        if (!have || slack < sm.min_slack) { sm.min_slack = slack; have = true; }
        sm.leaves++; sm.dual_entries += static_cast<long>(nd.ys.size());
        while (!stack.empty() && stack.back().kind == 'R') {
            Frame fr = stack.back(); stack.pop_back(); lo[fr.k] = fr.l0; hi[fr.k] = fr.h0;
        }
        if (stack.empty()) { pending = false; continue; }
        Frame fr = stack.back(); stack.pop_back();
        hi[fr.k] = fr.h0; lo[fr.k] = fr.s;
        stack.push_back(Frame{'R', fr.k, fr.l0, fr.h0, 0});
    }
    if (pending) throw std::runtime_error("tree incomplete");
    return sm;
}

static std::string render(long num, long den, const Summary &s, const std::vector<std::pair<int, int> > &edges) {
    std::ostringstream o;
    o << "CUBIC10 CAT0 CN4 WEAK-DUALITY CERTIFICATE VERIFICATION\n"
      << "edges";
    for (const auto &e : edges) o << " " << e.first << "-" << e.second;
    o << "\n"
      << "target_bound " << num << "/" << den << "\n"
      << "reference_zhou_lp_unchecked 12.1356\n"
      << "root_domain [0,1]^45 no_symmetry_breaking\n"
      << "triangle_rows 360\ncn4_rows 630\n"
      << "copositive_cuts " << s.cuts << "\n"
      << "static_rows " << s.static_rows << "\n"
      << "leaves " << s.leaves << "\nsplits " << s.splits << "\n"
      << "max_depth " << s.maxdepth << "\n"
      << "dual_entries " << s.dual_entries << "\n"
      << "min_leaf_slack_scaled " << i128s(s.min_slack) << "\n"
      << "RESULT PASS\n";
    return o.str();
}

static std::vector<int> objective(const std::vector<std::pair<int, int> > &edges, int ea, int eb) {
    std::vector<int> c(M, 0);
    for (const auto &e : edges) c[ix(e.first, e.second)] = 1;
    if (ea >= 0) c[ix(ea, eb)] = 1;
    return c;
}

int main(int argc, char **argv) {
    init_pairs();
    if (argc < 3) { std::cout << "usage: verify_cubic10_cert data.txt (out.txt | --mutate)\n"; return 2; }
    Data d;
    try { d = parse(argv[1]); } catch (const std::exception &e) { std::cout << "RESULT FAIL: " << e.what() << "\n"; return 1; }
    std::string mode = argv[2];
    if (mode == "--mutate") {
        std::vector<size_t> leaf_ix, split_ix;
        for (size_t i = 0; i < d.nodes.size(); i++) (d.nodes[i].tag == 'L' ? leaf_ix : split_ix).push_back(i);
        size_t mid = leaf_ix[leaf_ix.size() / 2];
        struct Mut { std::string name; long num, den; std::vector<std::vector<long> > cuts; std::vector<Node> nodes; int ea, eb; };
        int ne_a = -1, ne_b = -1;
        for (int a = 0; a < 10 && ne_a < 0; a++) for (int b = a + 1; b < 10; b++) {
            bool isE = false; for (const auto &e : d.edges) if (e.first == a && e.second == b) isE = true;
            if (!isE) { ne_a = a; ne_b = b; break; }
        }
        std::vector<Mut> ms;
        { Mut m{"empty dual on a leaf", d.num, d.den, d.cuts, d.nodes, -1, -1}; m.nodes[mid].ys.clear(); ms.push_back(m); }
        { Mut m{"negated multiplier", d.num, d.den, d.cuts, d.nodes, -1, -1}; m.nodes[mid].ys[0].second = -m.nodes[mid].ys[0].second; ms.push_back(m); }
        { Mut m{"target lowered to 12/1", 12, 1, d.cuts, d.nodes, -1, -1}; ms.push_back(m); }
        { Mut m{"split value off the 4/4096 grid", d.num, d.den, d.cuts, d.nodes, -1, -1}; m.nodes[split_ix[0]].s += 1; ms.push_back(m); }
        { Mut m{"tree truncated by one leaf", d.num, d.den, d.cuts, d.nodes, -1, -1}; m.nodes.pop_back(); ms.push_back(m); }
        { Mut m{"negative cut coefficient", d.num, d.den, d.cuts, d.nodes, -1, -1}; m.cuts[0][0] = -1; ms.push_back(m); }
        { Mut m{"extra edge added to objective", d.num, d.den, d.cuts, d.nodes, ne_a, ne_b}; ms.push_back(m); }
        int surv = 0;
        for (size_t i = 0; i < ms.size(); i++) {
            try {
                verify(ms[i].num, ms[i].den, ms[i].cuts, ms[i].nodes, objective(d.edges, ms[i].ea, ms[i].eb));
                std::cout << "mutation " << i + 1 << " (" << ms[i].name << "): SURVIVED\n"; surv++;
            } catch (const std::exception &e) {
                std::cout << "mutation " << i + 1 << " (" << ms[i].name << "): REJECTED (" << e.what() << ")\n";
            }
        }
        std::cout << "survivors: " << surv << "\n";
        return surv ? 1 : 0;
    }
    try {
        Summary s = verify(d.num, d.den, d.cuts, d.nodes, objective(d.edges, -1, -1));
        std::string txt = render(d.num, d.den, s, d.edges);
        std::ofstream o(mode, std::ios::binary); o << txt; o.close();
        std::cout << txt;
    } catch (const std::exception &e) {
        std::cout << "RESULT FAIL: " << e.what() << "\n"; return 1;
    }
    return 0;
}
