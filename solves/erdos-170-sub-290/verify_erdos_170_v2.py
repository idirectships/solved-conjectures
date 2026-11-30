"""Exact certificates for the Altitude-2 restricted sparse ruler family."""
import argparse
import ast
from bisect import bisect_right
from fractions import Fraction as Q
from math import comb, isqrt
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
CONTINUUM_PATH = HERE.joinpath("continuum_arc_v2.py")
ARCHIVE_PATH = HERE.joinpath("verify_erdos_170.py")


def check_exact_source(path):
    for node in ast.walk(ast.parse(path.read_text(), filename=path.name)):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            reason = "noninteger literal"
        elif isinstance(node, (ast.BinOp, ast.AugAssign)) and isinstance(node.op, ast.Div):
            reason = "inexact division"
        elif isinstance(node, ast.Call):
            name = getattr(node.func, "id", getattr(node.func, "attr", None))
            if name not in {"float", "complex", "round", "sqrt"}:
                continue
            reason = f"forbidden call to {name}"
        else:
            continue
        raise SystemExit(f"FAIL: {path.name}:{node.lineno}: {reason}")


for source_path in (Path(__file__), CONTINUUM_PATH, ARCHIVE_PATH):
    check_exact_source(source_path)

continuum = runpy.run_path(str(CONTINUUM_PATH))
archive = runpy.run_path(str(ARCHIVE_PATH))
require = archive["require"]


class Profile:
    """Piecewise quadratic Bernstein controls. Coordinates are integer mesh units."""

    def __init__(self, rows):
        self.mesh, self.start, self.end, count, atoms, scale = next(rows)
        require(self.mesh > 0 and self.start > 0 and self.end == self.mesh + 2*self.start
                and count > 0 and scale > 0 and atoms in (0, 1), "geometry")
        self.knots = [0]
        self.controls = []
        self.prefix = [Q(0)]
        for _ in range(count):
            l, r, a, b, c = next(rows)
            require(l == self.knots[-1] and r > l and min(a, b, c) >= 0, "density")
            self.knots.append(r)
            self.controls.append((Q(a, scale), Q(b, scale), Q(c, scale)))
            self.prefix.append(self.prefix[-1] + Q((r-l)*(a+b+c), 3*self.mesh*scale))
        require(self.knots[-1] == self.end and self.start in self.knots, "knot domain")
        self.atom = Q(0)
        if atoms:
            pos, mass = next(rows)
            require(pos == 0 and mass >= 0, "atom")
            self.atom = Q(mass, scale)

    def primitive(self, x):
        if x <= 0:
            return Q(0)
        if x >= self.end:
            return self.prefix[-1]
        i = bisect_right(self.knots, x) - 1
        l, r = self.knots[i:i+2]
        u = Q(x-l, r-l)
        v = 1-u
        a, b, c = self.controls[i]
        # Integrals of the three degree-two Bernstein basis functions.
        return self.prefix[i] + Q(r-l, 3*self.mesh)*u*(
            a*(1+v+v*v) + b*u*(3-2*u) + c*u*u)

    def intervals(self, dual):
        a, r = self.start, self.end
        cuts = set(self.knots)
        for t in self.knots:
            cuts.update((a-t, r-t))
            cuts.update((a+t, r+t) if dual else (t-a, t-r))
        cuts = sorted(x for x in cuts if 0 <= x <= r)
        for lo, hi in zip(cuts, cuts[1:]):
            i = bisect_right(self.knots, lo)-1
            l, h = self.knots[i:i+2]
            left, middle, right = self.controls[i]
            values = []
            for k in range(4):
                x = Q((3-k)*lo+k*hi, 3)
                u = Q(x-l, h-l)
                v = 1-u
                point = left*v*v + 2*middle*u*v + right*u*u
                base = self.primitive(r-x) - self.primitive(a-x)
                if dual:
                    base += self.primitive(x-a) - self.primitive(x-r)
                else:
                    base += self.primitive(r+x) - self.primitive(a+x) + self.atom*(lo >= a)
                values.append(point + base)
            yield i, quartic_coefficients(values)

    def coefficient_bound(self, dual):
        choose = max if dual else min
        bounds = [choose(coeffs) for _, coeffs in self.intervals(dual)]
        return choose(bounds), 5*len(bounds)

    def mass(self):
        return self.prefix[-1] + self.atom

    def cost(self, mass):
        return Q((1+Q(self.end-self.start, self.mesh)+mass)**2, 2*Q(self.end,self.mesh))


def quartic_coefficients(values):
    lo, m, n, hi = values
    a, b = 27*m-8*lo-hi, 27*n-lo-8*hi
    c1, c2 = Q(2*a-b, 18), Q(2*b-a, 18)
    return lo, Q(lo+3*c1, 4), Q(c1+c2, 2), Q(3*c2+hi, 4), hi


def round_one_minimum():
    m, j, scale, atom, w = archive["weights"]()
    h = 2*j+m
    prefix = [0]
    for i in range(h):
        k = i+(i >= j)
        l, r = w[k:k+2]
        for mass in (3*l+r, l+3*r):
            prefix.append(prefix[-1]+mass)

    def p(k):
        return prefix[max(0, min(2*h, k))]

    best = None
    for i in range(h):
        k = i+(i >= j)
        l, r = w[k:k+2]
        vals = []
        for e in range(3):
            d = 2*i+e
            area = p(2*h-d)-p(2*j-d)+p(2*h+d)-p(2*j+d)
            vals.append(Q(4*m*((2-e)*l+e*r+2*atom*(i >= j))+area, 8*m*scale)-1)
        s, mid, end = vals
        a = 2*(s-2*mid+end)
        b = end-s-a
        points = [(s, i, Q(0)), (end, i, Q(1))]
        if a > 0 and 0 < -b < 2*a:
            u = Q(-b, 2*a)
            points.append((s+u*(b+a*u), i, u))
        best = min(points) if best is None else min(best, *points)
    expected = (Q(78055007, 13686272000000000), 898, Q(26569, 26731))
    require(best == expected and Q(best[1]+best[2], m) == Q(24031007, 6843136), "archive minimum")
    print("Archived minimum surplus", best[0], "at x =", Q(best[1]+best[2], m))


def ruler(n):
    """Section 4 finite lift. Padding adds marks only below the target size."""
    if n < 1:
        raise ValueError("span must be positive")
    score, t, mask, bad, p, step = archive["best_template"](n)
    v = p*(p-1)
    digits = archive["cyclic_digits"](p)
    marks = {j*v+x for j in range(t) if mask >> j & 1 for x in digits}
    marks.update(range(step))
    bands = [(j*v, (j+1)*v-1) for j in range(t-1) if bad >> j & 1]
    for lo, hi in [*bands, ((t-1)*v, n)]:
        marks.update(range(lo+step-1, hi+1, step))
        marks.add(hi)
    require(len(marks) <= score, "score")
    target = isqrt(FAMILY_LIMIT.numerator*n // FAMILY_LIMIT.denominator)
    for j in range(n+1):
        if len(marks) >= target:
            break
        marks.add(j)
    return marks


def geometry_certificate():
    """Cover every R >= 1, 0 <= a <= (R-1)/2 by interval duals."""
    rows = iter(tuple(map(int, line.split())) for line in
                (HERE.joinpath("geometry_v2.txt")).read_text().splitlines())
    unit, scale, target = 4096, 100000, FAMILY_LIMIT
    leaves = 0

    def rectangle(l, h, s, t):
        nonlocal leaves
        tag, *data = next(rows)
        if tag in (1, 2):
            require(not data, "split payload")
            if tag == 1:
                m = (l+h)//2
                require(l < m < h, "radial split")
                rectangle(l, m, s, t)
                rectangle(m, h, s, t)
            else:
                m = (s+t)//2
                require(s < m < t, "arc split")
                rectangle(l, h, s, m)
                rectangle(l, h, m, t)
            return
        leaves += 1
        r0, r1 = Q(l, unit), Q(h, unit)
        z0, z1 = Q(s, unit), min(Q(t, unit), Q(1-Q(1, r1), 2))
        if tag == 0:
            require(not data, "uniform leaf")
            if z0 > z1:
                return
            mass = Q(1, 1+r1*(1-z0))
        else:
            require(tag == 3 and data, "dual leaf")
            n, *values = data
            knots, controls = values[:n], values[n:]
            require(n >= 2 and knots[0] == 0 and knots[-1] == unit
                    and all(x < y for x,y in zip(knots, knots[1:]))
                    and len(controls) == 2*(n-1) and min(controls) >= 0, "box profile")
            prefix = [0]
            for i,(x,y) in enumerate(zip(knots, knots[1:])):
                prefix.append(prefix[-1]+(y-x)*(controls[2*i]+controls[2*i+1]))
            # 2*unit*scale times the primitive. x is in half-grid units.
            def p(x):
                if x <= 0:
                    return 0
                if x >= 2*unit:
                    return prefix[-1]
                i = bisect_right(knots, x//2)-1
                a, b = controls[2*i:2*i+2]
                d, width = x-2*knots[i], knots[i+1]-knots[i]
                return prefix[i]+a*d+Q((b-a)*d*d, 4*width)

            cuts = sorted({x for k in knots for x in (k, s-k, unit-k, s+k)
                           if 0 <= x <= unit})
            mass = Q(prefix[-1], 2*unit*scale)
            largest = 0
            for x,y in zip(cuts, cuts[1:]):
                i = bisect_right(knots, x)-1
                a,b = controls[2*i:2*i+2]
                values = []
                for d in (2*x, x+y, 2*y):
                    point = a + Q((b-a)*(d-2*knots[i]), 2*(knots[i+1]-knots[i]))
                    kernel = p(2*unit-d)-p(2*s-d)+p(d-2*s)
                    values.append(point + Q(r1*kernel, 2*unit))
                left, mid, right = values
                largest = max(largest, left, right, 2*mid-Q(left+right, 2))
            # Normalizing also handles numerical degeneracy in LP discovery.
            mass *= Q(scale, max(scale, largest))
        k = 1-z1+mass
        r = min(r1, max(r0, Q(1, k)))
        require(Q((1+r*k)**2, 2*r) > target, f"global box lower bound {l,h,s,t}")

    require(1+2*continuum["LEFT"] == Q(49,32) and 1+2*continuum["RIGHT"] == Q(213,128),
            "parameter coverage at the joins")
    rectangle(unit, 49*unit//32, 0, unit//2)
    rectangle(213*unit//128, 7*unit, 0, unit//2)
    require(next(rows, None) is None, "extra tree rows")
    # For R >= 7 the constant dual gives (v+1/v)^2/2, v=(1+R-a)/sqrt(R).
    # v >= (R+3)/(2 sqrt(R)), increasing for R >= 7.
    v2 = Q((7+3)**2, 4*7)
    require(Q(v2 + 2 + Q(1, v2), 2) > target, "large-R tail")
    intervals, margin = continuum["check"]()
    require(margin > 0, "short-arc parameter range")
    print("Global single-arc lower bound", continuum["TARGET"], "from", leaves,
          "outer leaves and", intervals, "short-arc parameter intervals")


def autocorrelation_certificate():
    n, c, *w = map(int, (HERE.joinpath("autocorrelation_v2.txt")).read_text().split())
    scale = 10**12
    require(n == 2000 and len(w) == n+1 and min(c, *w) >= 0, "autocorrelation data")
    values, slopes = [], []
    for i in range(n+1):
        val = 6*n*c*w[i]
        slope = -6*w[n-i]*w[n]
        for j in range(n-i):
            l,r = w[j:j+2]
            v,z = w[j+i:j+i+2]
            val += (2*l+r)*v+(l+2*r)*z
            slope += 3*(l+r)*(z-v)
        values.append(val)
        slopes.append(slope)
    lower = None
    for i in range(n):
        df = 6*n*c*(w[i+1]-w[i])
        local = min(3*values[i], 3*values[i]+slopes[i]+df,
                    3*values[i+1]-slopes[i+1]-df, 3*values[i+1])
        lower = local if lower is None else min(lower, local)
    require(lower >= 18*n*scale**2, "self-correlation Bernstein minimum")
    cost = Q(2*n*c+sum(w[:-1])+sum(w[1:]), 2*n*scale)**2
    require(cost == Q(1559537252199946255651135943121, 640000000000000000000000000000),
            "self-correlation cost")
    print("Autocorrelation relaxation squared mass (not a ruler bound)", cost)


def contraction_certificate(p):
    """Bounds needed to identify the exact fixed-geometry continuum optimum."""
    a, r, d = Q(p.start,p.mesh), Q(p.end,p.mesh), Q(9,20)
    require(a < d < 2*a < r and a <= Q(1,3) and p.atom == 0, "short arc")
    width = r-2*d + r-a-d

    def row_integral(l, h):
        return sum(Q(max(0, v-l)**2-max(0, v-h)**2, 2) for v in (r-d, r-a))

    square = row_integral(d, r-d) + row_integral(d+a, r)
    require(width < 2 and square < Q(17,20), "two-step contraction")
    require(max(r-2*d, r-a-d) < 1, "adjoint contraction")
    for i, coeffs in p.intervals(False):
        if p.knots[i] < d*p.mesh:
            require(p.controls[i] == (0,0,0), "support")
        require(min(coeffs) >= 1, "primal residual floor")
        if max(p.controls[i]) > 0:
            require(max(coeffs) < 1+Q(1,10**7), "active residual ceiling")
    error = Q(1+width, 1-square)*Q(1,10**7)
    left = p.primitive((r-d)*p.mesh)+p.prefix[-1]-p.primitive((a+d)*p.mesh)
    require(left > 1+width*error, "left contact")
    i = bisect_right(p.knots, 2*p.start)-1
    require(min(p.controls[i]) > error, "right contact")


def mixed_radix_test():
    maps = []
    for prime in (5,7,11):
        b = prime*(prime-1)
        digits = archive["cyclic_digits"](prime)
        options = []
        for rot in range(b):
            digit = [(x+rot)%b for x in digits]
            pos = {x-y for x in digit for y in digit}
            require({v%b for v in pos} == set(range(b)), "cyclic difference")
            carry = [int(v not in pos) for v in range(b+1)]
            require(all(v-b*carry[v] in pos for v in range(b+1)), "digit witness")
            options.append((sum(carry[i] == carry[i+1] for i in range(b)), -rot, carry))
        maps.append(max(options)[2])
    states = [(0,1)]
    for carry in maps:
        states = [(carry[i+a],carry[i+b]) for a,b in states for i in range(len(carry)-1)]
    require(len(states) == 92400 and sum(a != b for a,b in states) == 45, "mixed radices")
    print("Mixed-radix fold synchronizes 92355 of 92400 words")


QUADRATIC_COST = Q(83942107050041185524852078252835334366977489,
                 28964330568000000000000000000000000000000000)


FAMILY_LIMIT = Q(2898120045484704,10**15)

def primal_bound(profile):
    minimum, count = profile.coefficient_bound(False)
    require(minimum > 1, "primal Bernstein minimum")
    return count


def mutation_checks():
    rows = [list(map(int, line.split())) for line in HERE.joinpath("weights_v2.txt").read_text().splitlines()]
    # At the right endpoint only the direct density supplies the witness.
    last_piece = rows[0][3]
    rows[last_piece][-1] = 0
    profile = Profile(iter(rows))
    marks = ruler(997)
    marks.remove(1)
    for check, args in ((primal_bound, (profile,)), (archive["brute"], (997, marks))):
        try:
            check(*args)
        except archive["CertificateError"] as error:
            print("Mutation rejected:", error)
        else:
            raise RuntimeError(f"undetected mutation in {check.__name__}")
    raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mutate", action="store_true")
    args = parser.parse_args()
    if args.mutate:
        mutation_checks()
    round_one_minimum()
    for power in range(4):
        coeffs = quartic_coefficients([Q(k,3)**power for k in range(4)])
        require(coeffs == tuple(Q(comb(j,power),comb(4,power)) for j in range(5)),
                "degree elevation")
    rows = iter(list(map(int,l.split())) for l in (HERE.joinpath("weights_v2.txt")).read_text().splitlines())
    for tag, lower, upper in (("short", Q(28981200432,10**10), Q(28981200465,10**10)),
                              ("archived", Q(29173059658,10**10), Q(29173059932,10**10))):
        p, g = Profile(rows), Profile(rows)
        require((g.mesh,g.start,g.end) == (p.mesh,p.start,p.end) and g.atom == 0, "adjoint")
        number = primal_bound(p)
        max_w, _ = g.coefficient_bound(True)
        lb, ub = g.cost(Q(g.mass(), max(1,max_w))), p.cost(p.mass())
        require(lower < lb <= ub < upper, "primal and adjoint bounds")
        print(tag, "fixed geometry:", lower, "<= infimum <=", upper, ";",
              number, "primal Bernstein coefficients")
        if tag == "short":
            require(ub == QUADRATIC_COST < Q(2898120047,10**9), "ruler cost")
            contraction_certificate(p)
            print("Quadratic partner squared cost", ub)
    require(next(rows, None) is None, "extra profiles")
    high_cost, pieces, surplus = continuum["primal_certificate"]()
    require(high_cost < FAMILY_LIMIT < QUADRATIC_COST and surplus > 0, "high-degree cost")
    require(pieces == 15 and surplus >= Q(1,10**18), "high-degree certificate size and margin")
    require(Q(292,10**18) < FAMILY_LIMIT-high_cost < Q(294,10**18), "padding gap")
    require(continuum["TARGET"] < high_cost, "order of bounds")
    print("Degree-70 profile:", pieces, "pieces; padded family limit", FAMILY_LIMIT)
    geometry_certificate()
    autocorrelation_certificate()
    mixed_radix_test()
    archive["coefficient_certificate"]()
    spans = (*range(1,27), 94, *range(997,1023), 65535)
    for n in spans:
        marks = ruler(n)
        archive["brute"](n, marks)
    print("Direct integer difference enumeration passed for", len(spans), "spans")


if __name__ == "__main__":
    try:
        main()
    except archive["CertificateError"] as error:
        print("FAIL:", error)
        raise SystemExit(1)
