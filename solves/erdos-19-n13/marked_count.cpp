// Independent labeled count for a fixed set of five or six collinear points.
// Memoize on graphs of unused pairs, up to permutations of the first seven vertices.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Count = std::uint64_t;
using Counts = std::array<Count,7>;
constexpr int core_edges = 21, core_mask = (1<<core_edges)-1;
int pair_bit[8][8]{}, clique[256]{};
std::vector<unsigned short> graph_id(1<<core_edges), transport(1<<core_edges);
std::vector<int> graphs;
std::vector<std::array<unsigned char,128>> relabel;
int size(int m) { return __builtin_popcount(static_cast<unsigned>(m)); }

void prepare() {
    int pos = 0;
    for (int v = 0; v < 8; ++v) for (int u = 0; u < v; ++u)
        pair_bit[u][v] = pair_bit[v][u] = 1<<pos++;
    for (int b = 1; b < 256; ++b)
        for (int i = 0; i < 8; ++i) for (int j = i+1; j < 8; ++j)
            if ((b & (1<<i)) && (b & (1<<j))) clique[b] |= pair_bit[i][j];
    std::array<int,7> perm{0,1,2,3,4,5,6};
    std::vector<std::array<int,core_edges>> edge_maps;
    do {
        std::array<unsigned char,128> inverse{};
        for (int b = 0; b < 128; ++b)
            for (int v = 0; v < 7; ++v) if (b & (1<<perm[v])) inverse[b] |= 1<<v;
        relabel.push_back(inverse);
        std::array<int,core_edges> edges;
        for (int v = 0; v < 7; ++v) for (int u = 0; u < v; ++u)
            edges[__builtin_ctz(pair_bit[u][v])] = pair_bit[perm[u]][perm[v]];
        edge_maps.push_back(edges);
    } while (std::next_permutation(perm.begin(), perm.end()));
    std::fill(graph_id.begin(), graph_id.end(), 65535);
    for (int g = 0; g <= core_mask; ++g) if (graph_id[g] == 65535) {
        for (int p = 0; p < int(edge_maps.size()); ++p) {
            int im = 0;
            for (int bits = g; bits; bits &= bits-1) im |= edge_maps[p][__builtin_ctz(bits)];
            graph_id[im] = graphs.size();
            transport[im] = p; // inverse of p takes this labeled graph to its representative
        }
        graphs.push_back(g);
    }
    if (graphs.size() != 1044) throw std::runtime_error("seven-vertex graph orbit count");
}

void add(Count& sum, Count value) {
    if (value > std::numeric_limits<Count>::max()-sum) throw std::overflow_error("count");
    sum += value;
}

void count(int s) {
    const int b = 13-s, variants = s == 8 ? 128 : 1;
    auto id = [&](int g) {
        int core = g & core_mask;
        return graph_id[core]*variants + relabel[transport[core]][g>>core_edges];
    };
    std::vector<Counts> dp(graphs.size()*variants);
    std::vector<int> states;
    for (int g : graphs) for (int mask = 0; mask < variants; ++mask)
        states.push_back(g | (mask<<core_edges));
    std::sort(states.begin(), states.end(), [](int a,int b){ return size(a) < size(b); });
    // Generate each nonempty disjoint union of cliques as an unordered family.
    std::vector<int> row_masks;
    auto build = [&](auto&& self, int next, int vertices, int edges) -> void {
        if (edges) row_masks.push_back(edges);
        for (int block = next; block < (1<<s); ++block)
            if (clique[block] && !(block & vertices))
                self(self,block+1,vertices|block,edges|clique[block]);
    };
    build(build, 1, 0, 0);
    for (int g : states) {
        // Write the specific representative, even if id(g) picks an automorphic eighth neighborhood.
        Counts& value = dp[graph_id[g&core_mask]*variants + (g>>core_edges)];
        if (!g) { value[0] = 1; continue; }
        int pivot = g & -g;
        for (int block = 1; block < (1<<s); ++block) {
            int edges = clique[block];
            if ((edges & pivot) && (edges & g) == edges) add(value[0], dp[id(g^edges)][0]);
        }
        for (int edges : row_masks) if ((edges & g) == edges) {
            const auto& next = dp[id(g^edges)];
            for (int k = 1; k <= b; ++k) add(value[k], next[k-1]);
        }
    }
    const int full = (1<<(s*(s-1)/2))-1;
    Count choose = 1;
    for (int k = 0; k <= b; ++k) {
        Count ways = dp[id(full)][k];
        if (ways > std::numeric_limits<Count>::max()/choose) throw std::overflow_error("labels");
        std::cout << b << ' ' << k << ' ' << ways*choose << '\n';
        choose = choose*(b-k)/(k+1);
    }
}
}
int main() {
    prepare();
    std::cout << "line_size active_anchors labeled_completions\n";
    count(7);
    count(8);
}
