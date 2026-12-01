"""Exact-integer verifier for the CAT(0) CN-4-point weak-duality certificate.

Run:  python3 -I -S verify_cubic10_cert.py cubic10_cert_13.txt [out.txt]
      python3 -I -S verify_cubic10_cert.py cubic10_cert_13.txt --mutate

Relaxation (variables P_ij in [0,1], D_ij = P_ij^2, i<j, 45 pairs on 10 vertices):
  triangle rows (360), Bruhat-Tits CN 4-point rows (630), copositive cuts listed in the data file,
  tangent rows at 5 points and a secant row on D_k = P_k^2, relative to each leaf box.
Maximise the sum of P_e over the 15 edges of the graph in the EDGES line.  Root domain [0,1]^45, no symmetry breaking.
Units: P' = 4096 P, D' = P'^2; multipliers Y are integers in units 1e-12.
Leaf bound (weak duality, any Y >= 0):  N = Y.b + sum_v max over box of (1e12 c - A^T Y)_v x_v.
The leaf passes when N*den <= num*4096*1e12.  Only integer arithmetic is used.
"""
import sys, ast, itertools

SC = 4096
YU = 10 ** 12
N = 10
PAIRS = list(itertools.combinations(range(N), 2))
M = len(PAIRS)
IX = {p: k for k, p in enumerate(PAIRS)}
EDGES = []  # filled from the EDGES line of the data file by parse()
MAXDEPTH_GUARD = 10000
NONEDGE = None  # a vertex pair that is not an edge, set after parse()


def ix(i, j):
    return IX[(i, j) if i < j else (j, i)]


def objective(extra_edge=None):
    c = [0] * M
    for (i, j) in EDGES:
        c[ix(i, j)] = 1
    if extra_edge is not None:
        c[ix(*extra_edge)] = 1
    return c


def static_rows(cuts):
    rows = []
    for i, j, k in itertools.combinations(range(N), 3):
        a, b, c = ix(i, j), ix(i, k), ix(j, k)
        rows.append(({c: 1, a: -1, b: -1}, 0))
        rows.append(({b: 1, a: -1, c: -1}, 0))
        rows.append(({a: 1, b: -1, c: -1}, 0))
    for (a, b, c, d) in itertools.combinations(range(N), 4):
        for (w, x, y, z) in ((a, b, c, d), (a, c, b, d), (a, b, d, c)):
            r = {}
            for v, s in ((ix(w, y), 1), (ix(x, z), 1), (ix(w, x), -1), (ix(x, y), -1),
                         (ix(y, z), -1), (ix(z, w), -1)):
                r[M + v] = r.get(M + v, 0) + s
            rows.append((r, 0))
    for a in cuts:
        r = {}
        for (i, j) in PAIRS:
            if a[i] * a[j]:
                r[ix(i, j)] = 4 * a[i] * a[j]
        rows.append((r, sum(a) ** 2 * SC))
    return rows


def dyn_row(k, i, l, u):
    if i < 5:
        t = l + i * (u - l) // 4
        return ({M + k: -1, k: 2 * t}, t * t)
    return ({M + k: 1, k: -(l + u)}, -l * u)


def parse(path):
    with open(path) as f:
        lines = f.read().split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    p = 0
    if lines[p] != "CUBIC10-CERT 1":
        raise ValueError("bad magic")
    p += 1
    t = lines[p].split()
    if t[0] != "EDGES" or len(t) != 2 + 2 * int(t[1]):
        raise ValueError("bad EDGES line")
    ev = [int(x) for x in t[2:]]
    es = [(ev[2 * q], ev[2 * q + 1]) for q in range(int(t[1]))]
    deg = [0] * N
    for (u, v) in es:
        if not (0 <= u < v < N):
            raise ValueError("bad edge")
        deg[u] += 1
        deg[v] += 1
    if len(set(es)) != len(es) or deg != [3] * N:
        raise ValueError("edges are not a simple cubic graph on 10 vertices")
    EDGES[:] = es
    p += 1
    t = lines[p].split()
    if t[0] != "T" or len(t) != 3:
        raise ValueError("bad T line")
    num, den = int(t[1]), int(t[2])
    p += 1
    t = lines[p].split()
    if t[0] != "CUTS" or len(t) != 2:
        raise ValueError("bad CUTS line")
    nk = int(t[1])
    p += 1
    cuts = []
    for _ in range(nk):
        a = [int(x) for x in lines[p].split()]
        if len(a) != N:
            raise ValueError("bad cut length")
        cuts.append(a)
        p += 1
    t = lines[p].split()
    if t[0] != "TREE" or len(t) != 2:
        raise ValueError("bad TREE line")
    nn = int(t[1])
    p += 1
    if len(lines) - p != nn:
        raise ValueError("tree line count mismatch")
    nodes = []
    for q in range(nn):
        t = lines[p + q].split()
        if t[0] == "S":
            if len(t) != 3:
                raise ValueError("bad split line")
            nodes.append(("S", int(t[1]), int(t[2])))
        elif t[0] == "L":
            m = int(t[1])
            if len(t) != 2 + 2 * m:
                raise ValueError("bad leaf line")
            nodes.append(("L", [(int(t[2 + 2 * z]), int(t[3 + 2 * z])) for z in range(m)]))
        else:
            raise ValueError("bad node tag")
    return num, den, cuts, nodes


def fmt_i(x):
    return str(x)


def verify(num, den, cuts, nodes, c):
    """returns (summary dict) or raises ValueError with deterministic message."""
    if den <= 0 or num <= 0:
        raise ValueError("bad bound")
    if 2 * num >= 25 * den:
        raise ValueError("bound not below 25/2")
    for a in cuts:
        if min(a) < 0 or sum(a) <= 0:
            raise ValueError("invalid copositive cut vector")
    static = static_rows(cuts)
    nst = len(static)
    nrows = nst + 6 * M
    tn = num * SC * YU
    stack = []
    lo = [0] * M
    hi = [SC] * M
    pending = True
    leaves = splits = maxdepth = nentries = 0
    depth = 0
    minslack = None
    for nd in nodes:
        if not pending:
            raise ValueError("nodes after tree closed")
        if nd[0] == "S":
            _, k, s = nd
            if not (0 <= k < M) or s % 4 != 0 or not (lo[k] < s < hi[k]):
                raise ValueError("invalid split")
            stack.append(("P", k, lo[k], hi[k], s))
            hi[k] = s
            splits += 1
            depth = len(stack)
            if depth > maxdepth:
                maxdepth = depth
            if depth > MAXDEPTH_GUARD:
                raise ValueError("depth guard")
            continue
        ys = nd[1]
        rc = [YU * x for x in c] + [0] * M
        tot = 0
        prev = -1
        for rid, y in ys:
            if rid <= prev or rid >= nrows:
                raise ValueError("bad row id order")
            prev = rid
            if y <= 0:
                raise ValueError("nonpositive multiplier")
            if rid < nst:
                coefs, b = static[rid]
            else:
                q = rid - nst
                if q < 5 * M:
                    coefs, b = dyn_row(q // 5, q % 5, lo[q // 5], hi[q // 5])
                else:
                    coefs, b = dyn_row(q - 5 * M, 5, lo[q - 5 * M], hi[q - 5 * M])
            tot += y * b
            for v, a in coefs.items():
                rc[v] -= y * a
        for v in range(2 * M):
            if v < M:
                l, u = lo[v], hi[v]
            else:
                l, u = lo[v - M] ** 2, hi[v - M] ** 2
            tot += max(rc[v] * l, rc[v] * u)
        slack = tn - tot * den
        if slack < 0:
            raise ValueError("leaf bound exceeds target")
        if minslack is None or slack < minslack:
            minslack = slack
        leaves += 1
        nentries += len(ys)
        while stack and stack[-1][0] == "R":
            _, k, l0, h0 = stack.pop()
            lo[k] = l0
            hi[k] = h0
        if not stack:
            pending = False
            continue
        _, k, l0, h0, s = stack.pop()
        hi[k] = h0
        lo[k] = s
        stack.append(("R", k, l0, h0))
    if pending:
        raise ValueError("tree incomplete")
    return {"leaves": leaves, "splits": splits, "maxdepth": maxdepth, "cuts": len(cuts),
            "static_rows": nst, "dual_entries": nentries, "min_slack": minslack}


def render(num, den, s):
    out = ["CUBIC10 CAT0 CN4 WEAK-DUALITY CERTIFICATE VERIFICATION",
           "edges " + " ".join(str(u) + "-" + str(v) for (u, v) in EDGES),
           "target_bound " + str(num) + "/" + str(den),
           "reference_zhou_lp_unchecked 12.1356",
           "root_domain [0,1]^45 no_symmetry_breaking",
           "triangle_rows 360", "cn4_rows 630",
           "copositive_cuts " + str(s["cuts"]),
           "static_rows " + str(s["static_rows"]),
           "leaves " + str(s["leaves"]), "splits " + str(s["splits"]),
           "max_depth " + str(s["maxdepth"]),
           "dual_entries " + str(s["dual_entries"]),
           "min_leaf_slack_scaled " + fmt_i(s["min_slack"]),
           "RESULT PASS"]
    return "\n".join(out) + "\n"


def ast_gate(path):
    with open(path) as f:
        tree = ast.parse(f.read())
    bad = []
    for n in ast.walk(tree):
        if isinstance(n, ast.Constant) and type(n.value).__name__ in ("float", "complex"):
            bad.append("float literal line " + str(n.lineno))
        if isinstance(n, ast.Div):
            bad.append("true division")
        if isinstance(n, ast.Name) and n.id in ("float", "complex"):
            bad.append("float name line " + str(n.lineno))
        if isinstance(n, ast.Import):
            for a in n.names:
                if a.name not in ("sys", "ast", "itertools"):
                    bad.append("import " + a.name)
        if isinstance(n, ast.ImportFrom):
            bad.append("from-import")
    return bad


def mutations(num, den, cuts, nodes):
    leaf_ix = [i for i, nd in enumerate(nodes) if nd[0] == "L"]
    split_ix = [i for i, nd in enumerate(nodes) if nd[0] == "S"]
    mid = leaf_ix[len(leaf_ix) // 2]
    out = []
    n1 = list(nodes); n1[mid] = ("L", []); out.append(("empty dual on a leaf", num, den, cuts, n1, None))
    n2 = list(nodes); ys = list(nodes[mid][1]); ys[0] = (ys[0][0], -ys[0][1]); n2[mid] = ("L", ys)
    out.append(("negated multiplier", num, den, cuts, n2, None))
    out.append(("target lowered to 12/1", 12, 1, cuts, list(nodes), None))
    n4 = list(nodes); n4[split_ix[0]] = ("S", nodes[split_ix[0]][1], nodes[split_ix[0]][2] + 1)
    out.append(("split value off the 4/4096 grid", num, den, cuts, n4, None))
    out.append(("tree truncated by one leaf", num, den, cuts, list(nodes[:-1]), None))
    c6 = [list(a) for a in cuts]; c6[0][0] = -1
    out.append(("negative cut coefficient", num, den, c6, list(nodes), None))
    out.append(("extra edge added to objective", num, den, cuts, list(nodes), NONEDGE))
    return out


def main():
    bad = ast_gate(sys.argv[0])
    if bad:
        print("AST GATE FAIL: " + "; ".join(bad))
        sys.exit(3)
    print("AST zero-float gate: PASS")
    if len(sys.argv) < 3:
        print("usage: verify_cubic10_cert.py data.txt (out.txt | --mutate)")
        sys.exit(2)
    num, den, cuts, nodes = parse(sys.argv[1])
    global NONEDGE
    NONEDGE = [pr for pr in PAIRS if pr not in EDGES][0]
    if sys.argv[2] == "--mutate":
        surv = 0
        for i, (name, nu, de, cu, no, extra) in enumerate(mutations(num, den, cuts, nodes)):
            try:
                try:
                    verify(nu, de, cu, no, objective(extra))
                except IndexError:
                    raise ValueError("malformed")
                print("mutation " + str(i + 1) + " (" + name + "): SURVIVED")
                surv += 1
            except ValueError as e:
                print("mutation " + str(i + 1) + " (" + name + "): REJECTED (" + str(e) + ")")
        print("survivors: " + str(surv))
        sys.exit(1 if surv else 0)
    try:
        s = verify(num, den, cuts, nodes, objective())
    except ValueError as e:
        print("RESULT FAIL: " + str(e))
        sys.exit(1)
    txt = render(num, den, s)
    with open(sys.argv[2], "w") as f:
        f.write(txt)
    sys.stdout.write(txt)


main()
