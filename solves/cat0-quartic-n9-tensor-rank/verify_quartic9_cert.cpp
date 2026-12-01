// C++17 twin of verify_quartic9_cert.py (graph, TARGET and ROOT are read from the certificate header). Exact rationals on a 128-bit integer; no floating point.
// Build: c++ -std=c++17 -O2 -Wall -Wextra -Werror -fsanitize=undefined -fno-sanitize-recover=undefined verify_quartic9_cert.cpp -o verify_quartic9_cert_cpp
// Run:   ./verify_quartic9_cert_cpp CERT.txt [--mutate] > out.txt
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
// 128-bit integer: supported by both g++ and clang++ on 64-bit targets.
__extension__ typedef __int128 I;
static I gcdI(I a, I b) { if (a < 0) a = -a; if (b < 0) b = -b; while (b) { I t = a % b; a = b; b = t; } return a; }
struct Fail : runtime_error { explicit Fail(const string& s) : runtime_error(s) {} };
[[noreturn]] static void die(const string& s) { throw Fail(s); }
struct Q {
  I n, d;
  Q() : n(0), d(1) {}
  Q(long long x) : n(x), d(1) {}
  Q(I a, I b) { if (b == 0) die("zero denominator"); if (b < 0) { a = -a; b = -b; } I g = gcdI(a, b); if (g == 0) g = 1; n = a / g; d = b / g; }
};
static Q operator+(Q a, Q b) { return Q(a.n * b.d + b.n * a.d, a.d * b.d); }
static Q operator-(Q a, Q b) { return Q(a.n * b.d - b.n * a.d, a.d * b.d); }
static Q operator*(Q a, Q b) { I g1 = gcdI(a.n, b.d), g2 = gcdI(b.n, a.d); if (!g1) g1 = 1; if (!g2) g2 = 1; return Q((a.n / g1) * (b.n / g2), (a.d / g2) * (b.d / g1)); }
static bool operator<(Q a, Q b) { return a.n * b.d < b.n * a.d; }
static bool operator>(Q a, Q b) { return b < a; }
static Q mx(Q a, Q b) { return a < b ? b : a; }
static string str(I x) { if (x == 0) return "0"; bool neg = x < 0; if (neg) x = -x; string s; while (x) { s += char('0' + (int)(x % 10)); x /= 10; } if (neg) s += '-'; reverse(s.begin(), s.end()); return s; }

static int M = 0, NV = 0;
static string NAME;
static const long long YD = 100000000, SPLITD = 1024;
static vector<vector<int>> IDX;
static int E(int i, int j) { return IDX[(size_t)min(i, j)][(size_t)max(i, j)]; }
static vector<int> CYC;
static vector<array<int, 3>> TRI;
static vector<pair<array<int, 4>, array<int, 2>>> EU;
struct Key { char t; int a, b; };
struct Node { char t; int k; Q m; vector<pair<Key, Q>> mult; };
struct State { vector<vector<int>> cuts; vector<Node> nodes; size_t pos; int leaves, splits, maxdepth; Q maxb; Q target; };
static Q ROOT, TARGET0;
static vector<pair<int, int>> EDGES;

static void rowOf(const State& S, const Key& k, const vector<Q>& lo, const vector<Q>& hi, map<int, Q>& co, Q& rhs) {
  co.clear();
  if (k.t == 't') {
    if (k.a < 0 || (size_t)k.a >= TRI.size()) die("tri index");
    const auto& T = TRI[(size_t)k.a];
    co[E(T[0], T[1])] = Q(-1); co[E(T[0], T[2])] = Q(-1); co[E(T[1], T[2])] = Q(1); rhs = Q(0);
  } else if (k.t == 'c') {
    if (k.a < 0 || (size_t)k.a >= S.cuts.size()) die("cut index");
    const auto& a = S.cuts[(size_t)k.a]; long long s = 0;
    if (a.size() != (size_t)M) die("cut size");
    for (int i = 0; i < M; i++) s += a[(size_t)i];
    for (int i = 0; i < M; i++) for (int j = i + 1; j < M; j++) { long long v = 4LL * a[(size_t)i] * a[(size_t)j]; if (v) co[IDX[(size_t)i][(size_t)j]] = Q(v); }
    rhs = Q((I)s * s);
  } else if (k.t == 'g') {
    int kk = k.a, s = k.b;
    if (kk < 0 || kk >= NV || s < 0 || s > 4) die("grid index");
    Q tt = lo[(size_t)kk] + (hi[(size_t)kk] - lo[(size_t)kk]) * Q(s, 4);
    co[kk] = Q(2) * tt; co[NV + kk] = Q(-1); rhs = tt * tt;
  } else if (k.t == 'h') {
    int kk = k.a;
    if (kk < 0 || kk >= NV) die("h index");
    co[NV + kk] = Q(1); co[kk] = Q(0) - (lo[(size_t)kk] + hi[(size_t)kk]); rhs = Q(0) - lo[(size_t)kk] * hi[(size_t)kk];
  } else if (k.t == 'e') {
    if (k.a < 0 || (size_t)k.a >= EU.size()) die("euler index");
    const auto& e = EU[(size_t)k.a];
    for (int x : e.second) co[NV + x] = co[NV + x] + Q(1);
    for (int x : e.first) co[NV + x] = co[NV + x] - Q(1);
    rhs = Q(0);
  } else die("bad key");
}
static Q leafBound(const State& S, const vector<Q>& lo, const vector<Q>& hi, const vector<pair<Key, Q>>& mult) {
  vector<Q> r((size_t)(2 * NV)); for (int k : CYC) r[(size_t)k] = r[(size_t)k] + Q(1);
  Q yb(0);
  for (const auto& km : mult) {
    if (km.second < Q(0)) die("negative multiplier");
    map<int, Q> co; Q b; rowOf(S, km.first, lo, hi, co, b);
    for (auto& c : co) r[(size_t)c.first] = r[(size_t)c.first] - km.second * c.second;
    yb = yb + km.second * b;
  }
  Q tot = yb;
  for (size_t k = 0; k < (size_t)NV; k++) {
    tot = tot + mx(r[k] * lo[k], r[k] * hi[k]);
    tot = tot + mx(r[(size_t)NV + k] * (lo[k] * lo[k]), r[(size_t)NV + k] * (hi[k] * hi[k]));
  }
  return tot;
}
static void rec(State& S, vector<Q> lo, vector<Q> hi, int depth) {
  if (S.pos >= S.nodes.size()) die("tree truncated");
  const Node nd = S.nodes[S.pos++];
  if (nd.t == 'S') {
    int k = nd.k;
    if (!(k >= 0 && k < NV && lo[(size_t)k] < nd.m && nd.m < hi[(size_t)k])) die("bad split");
    S.splits++;
    auto h2 = hi; h2[(size_t)k] = nd.m; auto l2 = lo; l2[(size_t)k] = nd.m;
    rec(S, lo, h2, depth + 1); rec(S, l2, hi, depth + 1);
  } else {
    Q b = leafBound(S, lo, hi, nd.mult);
    if (b > S.target) die("leaf bound exceeds target");
    S.leaves++; S.maxdepth = max(S.maxdepth, depth); if (b > S.maxb) S.maxb = b;
  }
}
static State run(State S, Q target) {
  for (const auto& a : S.cuts) for (int x : a) if (x < 0) die("bad cut");
  S.pos = 0; S.leaves = S.splits = S.maxdepth = 0; S.maxb = Q(0); S.target = target;
  rec(S, vector<Q>((size_t)NV, Q(0)), vector<Q>((size_t)NV, Q(1)), 0);
  if (S.pos != S.nodes.size()) die("trailing nodes");
  return S;
}
static long long toLL(const string& s) {
  size_t used = 0; long long v;
  try { v = stoll(s, &used); } catch (const exception&) { die("parse: bad integer '" + s + "'"); }
  if (used != s.size()) die("parse: trailing characters in '" + s + "'");
  return v;
}
static bool nextLine(ifstream& f, string& line) { if (!getline(f, line)) return false; if (!line.empty() && line.back() == '\r') line.pop_back(); return true; }
static State parse(const char* path) {
  State S; S.pos = 0; S.leaves = S.splits = S.maxdepth = 0;
  ifstream f(path); if (!f) die("cannot open input");
  string line;
  if (!nextLine(f, line)) die("empty file");
  { istringstream is(line); string h, nm, a, b; if (!(is >> h >> nm >> a >> b) || h != "GRAPH") die("bad graph header");
    long long n = toLL(a), ne = toLL(b); if (n < 2 || n > 40 || ne < 0) die("bad graph header");
    NAME = nm; M = (int)n; NV = M * (M - 1) / 2;
    IDX.assign((size_t)M, vector<int>((size_t)M, 0)); int c = 0;
    for (int i = 0; i < M; i++) for (int j = i + 1; j < M; j++) IDX[(size_t)i][(size_t)j] = c++;
    for (long long e = 0; e < ne; e++) {
      if (!nextLine(f, line)) die("truncated edges");
      istringstream es(line); string x, y; if (!(es >> x >> y)) die("bad edge");
      long long i = toLL(x), j = toLL(y);
      if (!(0 <= i && i < j && j < M)) die("bad edge");
      for (auto& pr : EDGES) if (pr.first == (int)i && pr.second == (int)j) die("bad edge");
      EDGES.push_back({(int)i, (int)j});
    }
    if (!nextLine(f, line)) die("missing bounds");
    istringstream bs(line); string bw, p1, q1, p2, q2; if (!(bs >> bw >> p1 >> q1 >> p2 >> q2) || bw != "BOUNDS") die("bad bounds header");
    long long tp = toLL(p1), tq = toLL(q1), rp = toLL(p2), rq = toLL(q2);
    if (tq <= 0 || rq <= 0 || tp <= 0 || !(tp * rq < rp * tq)) die("target must be below root");
    TARGET0 = Q((I)tp, (I)tq); ROOT = Q((I)rp, (I)rq);
    if (!nextLine(f, line)) die("missing cuts"); }
  { istringstream is(line); string h, n; if (!(is >> h >> n) || h != "CUTS") die("bad header"); long long nc = toLL(n); if (nc < 0 || nc > 100000) die("bad cut count");
    for (long long i = 0; i < nc; i++) {
      if (!nextLine(f, line)) die("truncated cuts");
      istringstream cs(line); vector<int> a((size_t)M); string w; size_t j = 0;
      while (cs >> w) { if (j >= (size_t)M) die("cut too long"); long long v = toLL(w); if (v < 0 || v > 1000000) die("bad cut"); a[j++] = (int)v; }
      if (j != (size_t)M) die("cut too short");
      S.cuts.push_back(a);
    } }
  while (nextLine(f, line)) {
    if (line.empty()) continue;
    istringstream is(line); string t; is >> t; Node nd; nd.k = 0;
    if (t == "S") {
      string a, b, extra; if (!(is >> a >> b) || (is >> extra)) die("bad split line");
      long long k = toLL(a), m = toLL(b);
      if (k < 0 || k >= NV || m <= 0 || m >= SPLITD) die("split out of range");
      nd.t = 'S'; nd.k = (int)k; nd.m = Q(m, SPLITD);
    } else if (t == "L") {
      string a, extra; if (!(is >> a) || (is >> extra)) die("bad leaf line");
      long long n = toLL(a); if (n < 0 || n > 1000000) die("bad multiplier count");
      nd.t = 'L';
      for (long long i = 0; i < n; i++) {
        if (!nextLine(f, line)) die("truncated leaf");
        istringstream u(line); vector<string> w; string s; while (u >> s) w.push_back(s);
        if (w.size() < 3 || w.size() > 4 || w[0].size() != 1) die("bad multiplier line");
        Key k; k.t = w[0][0]; k.a = (int)toLL(w[1]); k.b = (w.size() == 4) ? (int)toLL(w[2]) : 0;
        size_t want = (k.t == 'g') ? 4 : 3; if (w.size() != want) die("bad multiplier arity");
        nd.mult.push_back({k, Q((I)toLL(w.back()), (I)YD)});
      }
    } else die("unknown node type");
    S.nodes.push_back(nd);
  }
  return S;
}
static bool attempt(const State& S, Q target) { try { run(S, target); } catch (const Fail&) { return false; } return true; }
int main(int argc, char** argv) {
  try {
    if (argc < 2) die("usage: verify_quartic9_cert_cpp CERT.txt [--mutate]");
    State S0 = parse(argv[1]);
    for (auto& pr : EDGES) CYC.push_back(E(pr.first, pr.second));
    for (int i = 0; i < M; i++) for (int j = 0; j < M; j++) for (int k = 0; k < M; k++) if (i != j && j != k && i != k && j < k) TRI.push_back({i, j, k});
    for (int a = 0; a < M; a++) for (int b = a + 1; b < M; b++) for (int cc = b + 1; cc < M; cc++) for (int d = cc + 1; d < M; d++) {
      int q[4] = {a, b, cc, d}; int P[3][4] = {{0, 1, 2, 3}, {0, 2, 1, 3}, {0, 1, 3, 2}};
      for (auto& p : P) { int A = q[p[0]], B = q[p[1]], C = q[p[2]], D = q[p[3]]; EU.push_back({{E(A, B), E(B, C), E(C, D), E(D, A)}, {E(A, C), E(B, D)}}); }
    }
    const Q TARGET = TARGET0;
    State S = run(S0, TARGET);
    printf("%s CAT(0) certificate verification (n=%d, edges=%d)\ncuts=%d splits=%d leaves=%d maxdepth=%d\nmax_leaf_bound=%s/%s\ntarget=%s/%s\nroot_zhou=%s/%s\nVERIFIED: max sum_edges P <= %s/%s < %s/%s\n",
      NAME.c_str(), M, (int)EDGES.size(), (int)S0.cuts.size(), S.splits, S.leaves, S.maxdepth, str(S.maxb.n).c_str(), str(S.maxb.d).c_str(), str(TARGET.n).c_str(), str(TARGET.d).c_str(), str(ROOT.n).c_str(), str(ROOT.d).c_str(),
      str(TARGET.n).c_str(), str(TARGET.d).c_str(), str(ROOT.n).c_str(), str(ROOT.d).c_str());
    if (argc > 2 && string(argv[2]) == "--mutate") {
      int bad = 0; vector<size_t> li; for (size_t i = 0; i < S0.nodes.size(); i++) if (S0.nodes[i].t == 'L') li.push_back(i);
      auto surv = [&](const char* name, const State& m, Q tg) { if (attempt(m, tg)) { bad++; fprintf(stderr, "MUTANT SURVIVED: %s\n", name); } };
      surv("tighter-target", S0, S.maxb - Q((I)1, (I)1000000000));
      { State m = S0; m.nodes[li[0]].mult.clear(); surv("zero-leaf", m, TARGET); }
      for (size_t i : li) { State m = S0; auto& mu = m.nodes[i].mult; size_t n0 = mu.size();
        mu.erase(remove_if(mu.begin(), mu.end(), [](const pair<Key, Q>& x) { return x.first.t == 'e'; }), mu.end());
        if (mu.size() != n0) { surv("drop-euler", m, TARGET); break; } }
      for (size_t i = 0; i < S0.nodes.size(); i++) if (S0.nodes[i].t == 'S') { State m = S0; m.nodes[i].m = (S0.nodes[i].m < Q(1, SPLITD) || Q(1, SPLITD) < S0.nodes[i].m) ? Q(1, SPLITD) : Q(2, SPLITD); surv("move-split", m, TARGET); break; }
      { State m = S0; m.nodes.pop_back(); surv("truncate", m, TARGET); }
      { State m = S0; auto& mu = m.nodes[li[0]].mult; if (!mu.empty()) { mu[0].second = Q(0) - mu[0].second; surv("neg-mult", m, TARGET); } }
      { State m = S0; m.cuts[0][0] = -1; surv("neg-cut", m, TARGET); }
      fprintf(stderr, "mutants survived: %d\n", bad);
      if (bad) return 1;
    }
  } catch (const exception& e) { fprintf(stderr, "FAIL: %s\n", e.what()); return 1; }
  return 0;
}
