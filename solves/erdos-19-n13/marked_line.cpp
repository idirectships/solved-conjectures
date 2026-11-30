// Exhaust completions of a marked five- or six-point line on 13 points.
#include "color13.hpp"
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
#ifndef ANCHORS
#define ANCHORS 6
#endif
constexpr int anchors = ANCHORS, s = 13 - anchors;
static_assert(anchors == 5 || anchors == 6);
constexpr int np = s*(s-1)/2;
constexpr int outside = (1<<s)-1, plane = (1 << 13) - 1, base = plane ^ outside;
constexpr int pairs = (1 << np) - 1;
using Count = std::uint64_t;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}
int size(int bits) { return __builtin_popcount(static_cast<unsigned>(bits)); }
int low(int bits) { return bits & -bits; }
int index(int bit) { return __builtin_ctz(static_cast<unsigned>(bit)); }

struct Row {
    int used;
    std::vector<int> blocks;  // Only nonsingletons. Complement determines singletons.
};
int footprint[1<<s];
std::vector<Row> rows;
using Permutation = std::array<int,s>;
using Map = std::vector<unsigned short>;
std::vector<Map> within_map, shuffle_map;
std::vector<std::pair<int,int>> factors;

Map row_map(const Permutation& permutation, const std::map<int,int>& rank) {
    int permuted[1<<s]{};
    for (int b = 1; b <= outside; ++b)
        permuted[b] = permuted[b^low(b)] | (1 << permutation[index(low(b))]);
    Map result;
    for (const auto& row : rows) {
        int used = 0;
        for (int b : row.blocks) used |= footprint[permuted[b]];
        result.push_back(rank.at(used));
    }
    return result;
}

int mapped(int p, int r) {
    auto [shuffle, within] = factors[p];
    return shuffle_map[shuffle][within_map[within][r]];
}
std::vector<std::vector<int>> to_first;
std::vector<int> first_image;
std::array<int, anchors> chosen;
Count representatives[7]{}, checked[7]{}, labeled[7]{};
std::array<std::vector<int>, np> through;
std::vector<int> lines;

void partitions(int left, int used, std::vector<int>& blocks) {
    if (!left) {
        auto sorted = blocks;
        std::sort(sorted.begin(), sorted.end());
        rows.push_back({used, sorted});
        return;
    }
    for (int b = left; b; b = (b-1) & left) if (b & low(left)) {
        if (size(b) > 1) blocks.push_back(b);
        partitions(left ^ b, used | footprint[b], blocks);
        if (size(b) > 1) blocks.pop_back();
    }
}

void tables() {
    for (int b = 0; b <= outside; ++b) {
        int bit = 1;
        for (int x = 0; x < s; ++x) for (int y = x+1; y < s; ++y, bit <<= 1)
            if ((b & (1<<x)) && (b & (1<<y))) footprint[b] |= bit;
        for (int m = footprint[b]; m; m ^= low(m)) through[index(low(m))].push_back(b);
    }
    std::vector<int> blocks;
    partitions(outside, 0, blocks);
    std::sort(rows.begin(), rows.end(), [](const Row& a, const Row& b) {
        if (size(a.used) != size(b.used)) return size(a.used) > size(b.used);
        if (a.blocks.size() != b.blocks.size()) return a.blocks.size() > b.blocks.size();
        return a.blocks > b.blocks;
    });
    require(rows.size() == (s == 7 ? 877 : 4140) && rows.back().used == 0, "partition table");
    std::map<int,int> rank;
    for (int r = 0; r < int(rows.size()); ++r)
        require(rank.emplace(rows[r].used, r).second, "duplicate partition");
    Permutation identity;
    std::iota(identity.begin(), identity.end(), 0);
    // Each permutation first reorders two halves, then shuffles them together.
    const int half = s/2;
    auto within = identity;
    do {
        do {
            within_map.push_back(row_map(within, rank));
        } while (std::next_permutation(within.begin()+half, within.end()));
    } while (std::next_permutation(within.begin(), within.begin()+half));
    for (int subset = 0; subset <= outside; ++subset) if (size(subset) == half) {
        Permutation shuffle;
        int i = 0, j = half;
        for (int x : identity) shuffle[(subset & (1<<x)) ? i++ : j++] = x;
        shuffle_map.push_back(row_map(shuffle, rank));
    }
    for (int i = 0; i < int(shuffle_map.size()); ++i)
        for (int j = 0; j < int(within_map.size()); ++j) factors.emplace_back(i,j);
    require(factors.size() == (s == 7 ? 5040 : 40320), "permutation table");
    first_image.resize(rows.size(), -1);
    to_first.resize(rows.size());
    // Rows are traversed in rank order, so the first unseen row minimizes its orbit.
    for (int r = 0; r < int(rows.size()); ++r) if (first_image[r] < 0) {
        for (int p = 0; p < int(factors.size()); ++p) first_image[mapped(p,r)] = r;
    }
    for (int p = 0; p < int(factors.size()); ++p)
        for (int r = 0; r < int(rows.size()); ++r)
            if (mapped(p,r) == first_image[r]) to_first[r].push_back(p);
}

// Return the set stabilizer order for a canonical sorted prefix, zero otherwise.
int stabilizer(int k) {
    if (!k) return factors.size();
    int equal = 0;
    for (int j = 0; j < k; ++j) {
        const int row = chosen[j];
        if (first_image[row] < chosen[0]) return 0;
        if (first_image[row] > chosen[0]) continue;
        for (int p : to_first[row]) {
            std::array<int,anchors> candidate;
            candidate.fill(int(rows.size()));
            for (int i = 0; i < k; ++i) candidate[i] = mapped(p,chosen[i]);
            std::sort(candidate.begin(), candidate.end());
            int cmp = 0;
            for (int i = 0; i < k && !cmp; ++i) cmp = candidate[i] - chosen[i];
            if (cmp < 0) return 0;
            equal += cmp == 0;
        }
    }
    require(equal > 0 && factors.size() % equal == 0, "stabilizer");
    return equal;
}

color13::Verifier verifier;

void finish(int free, int k, Count weight) {
    if (!free) {
        verifier.certify(lines);
        ++checked[k];
        labeled[k] += weight;
        return;
    }
    for (int b : through[index(low(free))]) if ((footprint[b] & free) == footprint[b]) {
        lines.push_back(b);
        finish(free ^ footprint[b], k, weight);
        lines.pop_back();
    }
}

void enumerate(int k, int start, int used, Count injections) {
    int aut = stabilizer(k);
    if (!aut) return;
    ++representatives[k];
    lines.clear();
    lines.push_back(base);
    for (int i = 0; i < anchors; ++i) {
        int singles = outside, anchor = 1<<(s+i);
        if (i < k) for (int b : rows[chosen[i]].blocks) {
            lines.push_back(anchor | b);
            singles ^= b;
        }
        for (; singles; singles ^= low(singles)) lines.push_back(anchor | low(singles));
    }
    finish(pairs ^ used, k, injections * (factors.size()/aut));
    if (k == anchors) return;
    for (int r = start; r < int(rows.size())-1; ++r) if (!(rows[r].used & used)) {
        chosen[k] = r;
        enumerate(k+1, r+1, used | rows[r].used, injections*(anchors-k));
    }
}
}

int main() {
    tables();
    enumerate(0, 0, 0, 1);
    std::cout << "active_anchors row_orbits checked_completions labeled_completions\n";
    for (int k = 0; k <= anchors; ++k)
        std::cout << k << ' ' << representatives[k] << ' ' << checked[k] << ' ' << labeled[k] << '\n';
}
