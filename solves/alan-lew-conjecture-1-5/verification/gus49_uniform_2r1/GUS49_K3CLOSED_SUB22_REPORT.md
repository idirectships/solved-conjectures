# [SUB-PORTION ONLY] A factor-two cutoff for Lew’s upper Laplacian inequality

For every integer dimension \(r\ge2\), the least sufficient starting rank satisfies

\[
\boxed{K(r)\le 2(r+1).}
\]

The endpoint \(k=2(r+1)\) is included. The uniform coefficient falls from \(17/7\) to \(2\), and the dimension threshold for factor two falls from 88 to 2. In particular, **\(K(4)\le9\), \(K(5)\le11\), and \(K(6)\le14\)**. The certificate leaves the unrestricted all-rank conjecture open.

| Dimension \(r\) | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Certified start | 1 | 1 | 9 | 11 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 35 |

Write \(s=r+1\), let \(m=f_r(X)\), and let \(B\) have one oriented boundary column for each of the \(m\) distinct size-\(s\) faces. For every covered integer rank the sum of the largest \(k\) eigenvalues of \(BB^*\), padded with zeros, satisfies

\[
S_k(L_{r-1}^+(X))\le m+T_s(k),\qquad T_s(k)=(s-1)k+\binom{k}{2}.
\]

Dimension five gains ranks 11, 12 and 13, with excess bounds 110, 126 and 143. Dimension six gains ranks 14, 15 and 16, with excess bounds 175, 195 and 216. The excess at each of these ranks is attainable. Adjoin the same \(r-1\) vertices to every edge of \(K_{k+1}\). The resulting \(\binom{k+1}{2}\) facets have Gram matrix \((r-1)I+D^*D\), where \(D\) is the oriented graph incidence matrix. The top \(k\) eigenvalues equal \(r+k\), giving excess exactly \(T_s(k)\). This construction proves sharpness of the excess at a covered rank. The optimum starting ranks remain undetermined in dimensions four and above.

## The theorem inputs and rank-four audit

The supplied universal theorems set the excess allowances at ranks 1, 2 and 3 to zero. At rank three the input is \(S_3-m\le 3r+3\). Dimensions two and three have their supplied all-rank closures. The unconditional rows of GUS-43R and the published dimension-four and dimension-five rows of GUS-37 supply the remaining initial upper bounds. The proof uses the GUS-43R infinite tail from \(s=89\). The fixed-rank closure and the predecessor theorems are inputs to this replay. [GUS-43R proof](../lew-gus43-allr-uncond-sub3/GUS43_UNCOND_SUB3_REPORT.md) · [GUS-37 proof and table](../lew-gus37-r4-r5-sub15/GUS37_R4_R5_REPORT.md)

For each \((s,j)\), both calculations start from \(T_s(j)\) plus an explicit allowance. The initializer takes the smaller of the applicable predecessor allowances and applies the three fixed-rank theorems. The driver checks the SHA-256 digests of the two imported numerical ledgers. It reconstructs all 23 count-table input profiles and checks their entries, including upward rounding from units of \(1/256\) to \(1/64\). [Initial bounds](finite/inputs.py) · [GUS-43R ledger](gus43_rows.txt) · [GUS-37 ledger](gus37_rows.txt)

**Every final rank-four allowance at \(5\le s\le88\) is positive.** For example, the allowances above \(T_s(4)\) at orders 5, 6 and 7 are respectively \(3/2,15/8,17/8\). The new dimension-five row at rank 10 also retains an allowance of \(1/2\). As negative controls, both readers rejected an altered order-5 row claiming zero at rank 4 and an altered order-6 row claiming zero at rank 10. These allowances describe the strength of the certificate. They give no lower bound on the defect of any actual complex. [Final allowance ledger](rows.txt)

## From the sharp third rank to the small-dimensional cutoffs

Let \(W_s(i)\) be a proposed upper bound on \(S_i-m\). Induct on order, rank and then face count. At a given rank, a proper exterior family may use the proposed current-rank bound by the face-count induction. Its lower ranks have already been proved. All link ranks used in the transfer have been established in the preceding order. The count-table clamps come from the independent initial bounds. If \(m\le k\), total trace pays the bound. A cone has facet Gram equal to the link Gram plus \(I\), so \(k+W_{s-1}(k)\le W_s(k)\) pays the cone. A putative violation has rank at least \(k\), since otherwise the proved, nondecreasing lower-rank envelope pays it.

For a violating leading ridge-space projector \(P\), split at a support vertex \(v\). Let \(z\) be its trace on ridge coordinates missing \(v\), \(E_v\) the exterior Laplacian and \(t\) the number of exterior faces. Counting over the \(N\) supporting vertices counts each exterior energy and each face \(N-s\) times. The sum of the complementary traces is \((s-1)k\). Consequently some vertex satisfies

\[
\operatorname{tr}(PE_v)-t>
\frac{sW_s(k)}{(s-1)k}z-\frac{W_s(k)}{s-1}.
\]

The upper bound on exterior expense at fractional trace \(z\) is the linear interpolation of the adjacent exterior rows. Lowering \(W_s(3)\) therefore changes both the selected-vertex tests and the supporting spectral bounds on a proper subfamily. The same sharp value enters the link calculation one order later.

The first finite stage reuses GUS-37’s paired link and exterior estimates. In a trace cell \([L,H]\), define \(\delta=W_s(k)-W_s(k-1)\). The last selected eigenvalue exceeds \(\delta\) in a violation. The star must account for at least \((k-H)\delta\) in the trace on ridges containing its vertex. The star must also pay at least \(W_s(k)-W_{s,\mathrm{lin}}(H)\) in excess. These conditions give the star-count lower bounds in the witness. Fixed small exterior counts are checked with the signed pencil. For an exterior facet with \(a\) contacts, its squared signed coupling after applying the link boundary is \(a(s-a)\), giving a total squared comparison bound \(\lfloor s^2/4\rfloor t/\delta\). [Paired verifier](poly/verify.py) · [Signed-pencil derivation](../lew-gus27-r3-sub10/GUS27_R3_SUB10_REPORT.md)

For the remaining counts the verifier constructs the link and exterior polyhedra in consecutive spectral gaps, count and a homogenizing coordinate. Its cuts include the prefix rows, total trace, the selected-vertex condition on the exterior, and affine bounds for weighted prefix sums. The ordinary and weighted largest-book recurrences regenerate all bounds through 160 faces. For larger counts a plain weighted bound follows immediately by adding the known prefix rows. Where it improves that bound, the near-book comparison uses an integer deficit \(D\le28\) chosen to satisfy \(2(2D+4s-3)+(s-1)\le161\). Both implementations check the two determinant conditions before applying this comparison. Where even \(D=0\) misses the size test, the ordinary weighted bound covers the full unbounded count interval. [Book recurrences](poly/book_tables.py) · [Large-count supporting inequalities](../lew-gus18-r3-k10-22/GUS18_R3_K10_22_REPORT.md)

For a link mode \(x\) and a nonnegative, tilted exterior mode \(y\), the paired upper price is
\[
\frac{x+1+y+\sqrt{(x+1-y)^2+4y}}2.
\]
The two spectra are paired in opposite order. On each exterior vertex a common trace tilt must pass every link vertex. The ray calculation also checks the cost of each unbounded direction. This is what extends the finite vertex checks to arbitrary support and facet count. The 99 new prefix bounds use 188 trace cells and **12,434,450 finite vertex pairs**. At order 6 the numerators over 64 at ranks 10 through 13 are \(6112,7040,8064,9152\). The final three equal \(64T_6(k)\). [Prefix witnesses](poly/certificate.json) · [Certified profiles](poly/rows.txt) · [Independent C++17 replay](poly/verify.cpp)

## Coverage of all dimensions and all higher ranks

The second stage propagates those improved prefixes through the unconditional GUS-43R cone estimates. At a supporting cone price \(h\) and index \(n\), the available credit is
\[
W_s(k)-[n+W_{s-1}(n)]-(k-n)h.
\]
The scalar test checks this credit plus the loss from occupying exterior directions against the maximum admissible exterior expense. Its trace and angle intervals cover their endpoints. On the rows requiring the paired comparison, each trace cell covers every supporting index and price bracket. The broader degree-conditioned book table reaches 576 faces and 54 prefixes. Its raw recurrence is also clamped by the unconditional initial row at the actual count. The final count intervals extend to infinity. Both implementations recompute the inequalities identified by each witness. [GUS-43R transfer and derivations](../lew-gus43-allr-uncond-sub3/GUS43_UNCOND_SUB3_REPORT.md) · [Scalar comparison](finite/bridge.py) · [Paired comparison](finite/reference_rows.py)

The final rectangle comprises all **17,388** entries with \(5\le s\le88\) and \(1\le k\le207\). It contains 7,933 scalar transfers, 74 count-conditioned transfers and 9,381 entries covered directly by an established bound. The 74 transfers use 299 trace cells. Each ledger row ends at its last positive allowance. Every subsequent zero through rank 207 is individually checked against its witness or its inherited upper bound. Higher ranks at these orders already belong to the unconditional GUS-43R tail. [Python row verifier](verify.py) · [C++17 row verifier](verify.cpp) · [Method ledger](methods.txt) · [Trace and price witnesses](bands.txt.gz)

On the finite rectangle, the greatest ratio of a certified start to \(s\) is exactly \(2\), attained by the ledger at each order from 7 to 17. At order 88 the certified start is 140, including rank 176. GUS-43R supplies every rank \(k\ge2s\) at every order \(s\ge89\), including rank 178 at the handoff. The two supplied all-rank dimensions cover \(s=3,4\). This proves the stated floor-free bound.

## Reproduction

From this directory, run

```sh
python3 -B reproduce.py --jobs 5
```

The replay uses Python 3 with NumPy, a C++17 compiler supporting 128-bit integers, Boost.Multiprecision, and nlohmann/json. Counts, spectral gaps, rational slopes, directed divisions and outward-rounded integer square roots determine every proof decision. The driver builds the C++ programs with undefined-behavior sanitization and recovery disabled. It compares the ordinary and weighted tables from the two languages byte for byte and separately compares both complete proof transcripts. [Reproduction driver](reproduce.py) · [Verification receipt](verification.log)

Both verifiers and the comparison driver exited **0**. All 46 regenerated tables matched byte for byte. The common proof transcript contains 10,695 bytes and has SHA-256 `ae2518193f4f80f40151e1a1d42c31194b685fe01ee3bbacf670b197481612bd`.
