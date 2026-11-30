// Discovery only. The integer certificate is checked by verify_erdos_170.py.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <limits>
#include <vector>
#ifdef __APPLE__
#include <Accelerate/Accelerate.h>
#else
#include <cblas.h>
#endif

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "usage: search_weights M A\n";
        return 1;
    }
    const int mesh = std::stoi(argv[1]);
    const int start = std::stoi(argv[2]);
    if (mesh <= 0 || start <= 0 || mesh > 4096 || start > 4096) return 1;
    const int height = 2 * start + mesh;
    const int constraints = 3 * height;
    const int variables = height + 3;
    const int width = constraints + variables + 1;
    std::vector<double> tableau(std::size_t(variables + 1) * width);
    auto row = [&](int j) { return tableau.data() + std::size_t(j) * width; };

    // Solve the dual, starting with the feasible zero vector and slack basis.
    for (int j = 0; j < variables; ++j) {
        bool atom = (j == height + 2);
        int position = j - (j > start);
        bool left = j > 0 && j != start + 1 && !atom;
        bool right = j != start && j != height + 1 && !atom;
        auto integral = [&](int x) {
            int l = std::clamp(x - (2 * position - 2), 0, 2);
            int r = std::clamp(x - 2 * position, 0, 2);
            return (left * l * l + right * (4 * r - r * r)) / (8.0 * mesh);
        };
        for (int i = 0; i < height; ++i) {
            double value[3];
            for (int half = 0; half <= 2; ++half) {
                if (atom) {
                    value[half] = i >= start;
                    continue;
                }
                int d = 2 * i + half;
                int k = i + (i >= start);
                double point = ((j == k) * (2 - half) + (j == k + 1) * half) / 2.0;
                value[half] = point + integral(2 * height - d) - integral(2 * start - d)
                                    + integral(2 * height + d) - integral(2 * start + d);
            }
            row(j)[3 * i] = value[0];
            row(j)[3 * i + 1] = 2 * value[1] - (value[0] + value[2]) / 2;
            row(j)[3 * i + 2] = value[2];
        }
        row(j)[constraints + j] = 1;
        row(j)[width - 1] = atom ? 1.0 : (left + right) / (2.0 * mesh);
    }
    double* objective = row(variables);
    std::fill(objective, objective + constraints, -1);
    std::vector<double> column(variables + 1), pivot(width);
    for (int iteration = 0; ; ++iteration) {
        int enter = std::min_element(objective, objective + width - 1) - objective;
        if (objective[enter] > -1e-10) break;
        int leave = -1;
        double best = std::numeric_limits<double>::infinity();
        for (int j = 0; j < variables; ++j) {
            if (row(j)[enter] <= 1e-10) continue;
            double ratio = row(j)[width - 1] / row(j)[enter];
            if (ratio < best) {
                best = ratio;
                leave = j;
            }
        }
        if (leave < 0 || iteration > 200000) return 2;
        double scale = row(leave)[enter];
        for (int k = 0; k < width; ++k) pivot[k] = row(leave)[k] / scale;
        for (int j = 0; j <= variables; ++j) column[j] = j == leave ? 0 : row(j)[enter];
        cblas_dger(CblasRowMajor, variables + 1, width, -1, column.data(), 1,
                   pivot.data(), 1, tableau.data(), width);
        std::copy(pivot.begin(), pivot.end(), row(leave));
        for (int j = 0; j <= variables; ++j) row(j)[enter] = (j == leave);
    }

    const long long scale = 1000000000;
    std::vector<long long> weight(variables);
    for (int j = 0; j < variables; ++j) {
        weight[j] = std::max(0LL, static_cast<long long>(
            std::ceil(objective[constraints + j] * scale)) + 2);
    }
    std::cout << mesh << ' ' << start << ' ' << scale << ' ' << weight.back() << '\n';
    for (int j = 0; j < variables - 1; ++j) {
        std::cout << weight[j] << ((j % 10 == 9 || j == variables - 2) ? '\n' : ' ');
    }
}
