// Discovery for the two geometries in weights_v2.txt. The proof uses integers.
#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
#ifdef __APPLE__
#include <Accelerate/Accelerate.h>
#else
extern "C" void dgesv_(int*, int*, double*, int*, int*, double*, int*, int*);
#endif

using Triple = std::array<double, 3>;

class ProfileFit {
public:
    ProfileFit(double start, double contact, int grid, bool origin_atom)
        : a(start), b(contact), r(2 * a + 1), has_atom(origin_atom) {
        std::set<double> points{0, a, b, r};
        for (int pass = 0; pass < 3; ++pass) {
            const auto previous = points;
            for (double t : previous) {
                for (double x : {a-t, r-t, t-a, t+a}) {
                    if (x > 0 && x < r) points.insert(x);
                }
            }
        }
        for (int j = 1; j < grid; ++j) points.insert(j * r / grid);
        for (double x : points) {
            if (knots.empty() || x - knots.back() > 1e-10) knots.push_back(x);
        }
        for (int i = 0; i + 1 < static_cast<int>(knots.size()); ++i) {
            double mid = (knots[i] + knots[i+1]) / 2;
            if ((has_atom && mid < a) || mid > b) active.push_back(i);
        }
    }

    // At a tentative contact b, solve W=1 at endpoints and midpoints of
    // each active cell. Equalities at a shared endpoint use the local trace.
    double solve(bool dual) {
        int n = 3 * active.size();
        bool fit_atom = has_atom && !dual;
        int dim = n + fit_atom;
        std::vector<double> matrix(size_t(dim) * dim), rhs(dim, 1);
        for (int j = 0; j < int(active.size()); ++j) {
            int source = active[j];
            for (int i = 0; i < int(active.size()); ++i) {
                int target = active[i];
                for (int k = 0; k < 3; ++k) {
                    int row = 3*i + k;
                    double u = k/2., v = 1-u;
                    double x = knots[target]*v + knots[target+1]*u;
                    Triple terms = kernel(source, x, dual);
                    if (source == target) {
                        terms[0] += v*v;
                        terms[1] += 2*u*v;
                        terms[2] += u*u;
                    }
                    for (int l = 0; l < 3; ++l)
                        matrix[row + dim*(3*j+l)] = terms[l];
                    if (fit_atom) matrix[row + dim*n] = knots[target] > a+1e-10;
                }
            }
            if (fit_atom) {
                // The primal right-hand density at the contact is zero.
                Triple terms = kernel(source, b, false);
                for (int l = 0; l < 3; ++l) matrix[n + dim*(3*j+l)] = terms[l];
            }
        }
        if (fit_atom) matrix[n + dim*n] = 1;
        int columns = 1, status;
        std::vector<int> pivot(dim);
        dgesv_(&dim, &columns, matrix.data(), &dim, pivot.data(), rhs.data(), &dim, &status);
        if (status) throw std::runtime_error("singular collocation system");

        controls.assign(3*(knots.size()-1), 0);
        atom = fit_atom ? rhs[n] : 0;
        double integral_over_arc = 0;
        for (int j = 0; j < int(active.size()); ++j) {
            int cell = active[j];
            for (int l = 0; l < 3; ++l) {
                double x = rhs[3*j+l];
                controls[3*cell+l] = x;
                if (knots[cell] > a+1e-10)
                    integral_over_arc += (knots[cell+1]-knots[cell])*x/3;
            }
        }
        // With an active origin atom the dual must saturate its constraint.
        return dual || fit_atom ? integral_over_arc-1 : rhs[0];
    }

    void write(const char* path, bool dual) const {
        constexpr long long mesh = 1000000000, scale = 1000000000000;
        std::ofstream out(path);
        if (!out) throw std::runtime_error("cannot write output file");
        out << mesh << ' ' << std::llround(a*mesh) << ' ' << std::llround(r*mesh)
            << ' ' << knots.size()-1 << ' ' << int(!dual) << ' ' << scale << '\n';
        for (int i = 0; i+1 < int(knots.size()); ++i) {
            out << std::llround(knots[i]*mesh) << ' ' << std::llround(knots[i+1]*mesh);
            for (int j = 0; j < 3; ++j)
                out << ' ' << std::llround(std::max(0., controls[3*i+j])*scale);
            out << '\n';
        }
        if (!dual) out << "0 " << std::llround(atom*scale) << '\n';
    }

private:
    double a, b, r, atom = 0;
    bool has_atom;
    std::vector<double> knots, controls;
    std::vector<int> active;

    Triple primitive(int i, double x) const {
        double width = knots[i+1]-knots[i];
        double u = std::clamp((x-knots[i])/width, 0., 1.), v = 1-u;
        return {width*u*(1+v+v*v)/3, width*u*u*(1-2*u/3), width*u*u*u/3};
    }

    Triple kernel(int i, double x, bool dual) const {
        auto upper = primitive(i,r-x), lower = primitive(i,a-x);
        auto top = primitive(i,dual ? x-a : r+x), bottom = primitive(i,dual ? x-r : a+x);
        Triple values;
        for (int j = 0; j < 3; ++j) values[j] = upper[j]-lower[j]+top[j]-bottom[j];
        return values;
    }
};

int main(int argc, char** argv) {
    if (argc != 6 || (std::string(argv[1]) != "short" && std::string(argv[1]) != "archived")) {
        std::cerr << "usage: search_weights_v2 short|archived ARC_START GRID PRIMAL_FILE DUAL_FILE\n";
        return 1;
    }
    bool has_atom = std::string(argv[1]) == "archived";
    double a = std::stod(argv[2]), b = has_atom ? a+.70 : .45;
    int grid = std::stoi(argv[3]);
    if (a <= 0 || grid < 2) return 1;
    for (int i = 0; i < 8; ++i) {
        ProfileFit current(a, b, grid, has_atom);
        double residual = current.solve(has_atom);
        if (std::abs(residual) < 1e-13) break;
        ProfileFit shifted(a, b+1e-5, grid, has_atom);
        double slope = (shifted.solve(has_atom)-residual)/1e-5;
        b -= residual/slope;
    }
    ProfileFit final_fit(a, b, grid, has_atom);
    final_fit.solve(false);
    final_fit.write(argv[4], false);
    final_fit.solve(true);
    final_fit.write(argv[5], true);
}
