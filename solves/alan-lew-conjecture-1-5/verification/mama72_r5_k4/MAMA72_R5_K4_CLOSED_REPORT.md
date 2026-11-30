# The sharp fourth prefix for 5-simplices

**[WHOLE r=5 k=4 RANK CLOSED]** For every finite family of \(m\) distinct 5-simplices, the sum of the four largest eigenvalues of its oriented facet Gram matrix satisfies
\[
S_4(B^TB)\le m+26.
\]
The maximum excess is exactly 26. Ten facets on nine vertices attain it. The bound allows arbitrary real spectra, facet counts and supporting orders. The positive spectra of the facet Gram matrix and the upper Laplacian \(L_4^+=BB^T\) agree. We pad with zeros when needed.

**[WHOLE r=5 CONJECTURE SOLVED]** Combining the fourth prefix with the supplied theorems at ranks 1–3, MAMA-71 at ranks 5–6, and MAMA-67's coverage from rank 7 onward gives \(K(5)=1\). For every admissible \(k\), the bound is \(S_k(L_4^+)\le f_5+5k+\binom{k}{2}\). The new computation in this package proves the rank-four implication using the inputs below. The other ranks enter as prior results. [Lew, Conjecture 1.5](https://arxiv.org/html/2508.04209v1#S1) · [MAMA-71](../lew-mama71-r5-k5-k6-kill/MAMA71_R5_K5_K6_REPORT.md) · [MAMA-67 and its stated base and tail inputs](../lew-mama67-r5-exact-r4/MAMA67_R5_REPORT.md)

## The comparison at order 17

**[SUB-PORTION ONLY]** The previously surviving branch has order \(n=17\), maximum star size \(s=14\) and exterior size \(t=6\). The first and second book lengths on the link are 7 and 6. The corresponding exterior lengths are 3 and 2. MAMA-68's marked spines were disjoint and its exterior spine had an apex page. A book is the family of all facets on a fixed ridge within the family under consideration.

| Exact comparison | Value in units of 1/4096 |
|---|---:|
| MAMA-68 upper estimate | 188,564 |
| MAMA-71 sharpened estimate applied at rank four | 186,649 |
| Budget \((14+6+26)\,4096\) | 188,416 |
| Certified margin | **1,767** |

The second number is the maximum over **10 link vertices times 12 exterior vertices** of the two spectral polyhedra after outward rounding and dominance filtering. These are spectral coordinates. The order of the underlying simplicial family is 17. The diagnostic checks the entire product. It then checks all book assignments at the same \((n,s,t)\). A separate bounded-order run exhausts the 537 feasible \((m,s)\) cells in the induction interval from 15 through 17, using the previous result through 16. [Previous obstruction and grid maximum](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md) · [Exact output](verification.txt)

For the apex split, let \(X\) be the link Gram matrix and \(Y\) the exterior Gram matrix. The star block is \(I+X\). The exterior boundary is a cycle. Projecting the embedded link direction onto the cycle space of the full simplex gives the squared cross-term ceiling \(y(1-x/N)\) for unit directions with Rayleigh values \(x,y\), where \(N\ge n-1\). Maximizing the two-block occupation gives
\[
\Phi_N(x,y)=\frac{1+x+y+\sqrt{(1+x-y)^2+4y(1-x/N)}}{2}.
\]
On the enclosing square the kernel is increasing and convex in each variable with nonpositive mixed derivative. Thus the sum of the four oppositely paired kernels bounds the prefix, and each side can be maximized over its spectral vertices. The fixed-order diagnostic checks that \(N=16\) encloses both profiles. Each square root and each final coordinate is rounded outwards by integer arithmetic. The bounds on the profiles use MAMA-71's book-mean Schur comparison and its two-book prefix estimates with at most as many occupied residual directions as remaining facets. [Angular derivation](../lew-mama54-r3-k5-twobook/MAMA54_R3_K5_REPORT.md) · [Book comparisons and proofs](../lew-mama71-r5-k5-k6-kill/MAMA71_R5_K5_K6_REPORT.md) · [Python profiles](books.py) · [C++17 profiles](books.cpp)

## Two additional bounds for the unrestricted scan

Applying MAMA-71's comparisons with the rank-four inputs cleared the displayed witness. Its first full scan still left the finite \((s,t)\) cells \((16,7),(17,7),(18,7),(18,8),(19,7),(20,7)\), and the two terminal star labels with \(t=6,7\). The following bounds resolve the remaining branches together with order and count subdivision.

### The leading eigenvalue from the longest book

For a side of \(v\) facets of width \(a\) with maximum book length \(b\),
\[
\lambda_1\le a+v(1-1/b).
\]
Write its oriented Gram matrix as \(aI+A\). Switch facet signs to make a leading unit eigenvector \(x\) nonnegative. Form the graph containing just the positive edges of the switched \(A\). Its clique number is at most \(b\). Indeed, fix any adjacent pair in a clique. A third facet adjacent to both either contains their common ridge or forms with them three facets on \(a+1\) vertices with no common ridge. In the latter configuration the triangle sign is negative, as seen by orienting the facets as boundary faces of the same simplex. The sign product is invariant under switching. Thus every other facet of a positive clique contains the fixed ridge. A two-clique already lies in a book of size at least two.

For nonnegative weights \(w_i\) of sum one the positive-edge sum \(\sum_{ij\in E} w_iw_j\), with each edge counted once, is at most \((1-1/b)/2\). To see this, move the total weight on any two nonadjacent positive-weight vertices to the one with the larger weighted neighbor sum. The objective cannot decrease. Repetition leaves support on a clique, where Cauchy's inequality gives the claim. Taking \(w_i=x_i/\lVert x\rVert_1\), dropping the negative edges and using \(\lVert x\rVert_1^2\le v\) proves the eigenvalue bound.

The programs add this inequality to a fixed-count marked-book profile, rounded upward in units of \(1/64\). For seven exterior 5-simplices of maximum book length two it gives \(\lambda_1\le19/2\). It can constrain the finite exterior even when the star size is unbounded. [Python profile](books.py) · [C++17 profile](books.cpp)

### The supporting order when the spines share four vertices

Choose a strict counterexample of least supporting order \(n\), then least facet count. Its facet adjacency graph is connected and every supporting vertex lies on a shared ridge by the vertex-completion lemma. Its fourth eigenvalue exceeds \(26-18=8\). Every facet has at least four neighbors. Indeed, bordering its deletion by the removed facet gives a scalar of level 6 with squared coupling equal to the neighbor count. At the budget \(m+26\), the two diagonal slacks are at least 1 and 3 by the proper-family fourth prefix and the third prefix. A neighbor count at most three pays the scalar border. [Completion and induction](../lew-mama58-r4-exact-r3/MAMA58_R4_REPORT.md) · [Deletion border](../lew-mama71-r5-k5-k6-kill/MAMA71_R5_K5_K6_REPORT.md)

Let \(P,Q\) be the lifted link and exterior spines, meeting in four vertices \(I\). The first marked group consists of \(b\) star pages and the second of \(c\) exterior pages. Their coordinate sets are disjoint. If the apex page on \(Q\) is present, it is the union \(P\cup Q\) and already belongs to the first group. Put \(u=m-b-c\) and \(d=s-b-c\). In a feasible family \(d\ge0\). The remaining facets have at most \(4d\) total incidences on \(I\), since each vertex in \(I\) belongs to every marked facet and has degree at most \(s\).

Call a label outside \(P\cup Q\) ordinary. An ordinary label absent from all remaining facets must occur in both marked groups, since it lies on a shared ridge and can occur only once in each group. There are at most \(\min(b,c)\) such labels. Every connected component of the remaining adjacency graph attaches to a marked page. Its first attaching facet contains at least four vertices of one spine and at least three of \(I\). From this facet grow a component of \(h\) facets. Its first facet has at most two ordinary labels and each later facet adds at most one. Hence it contributes at most \(h+1\) ordinary labels.

A component using the extra label beyond \(h\) spends at least four incidences on \(I\). When \(h\ge2\), a neighbor of the first facet retains at least two of its three common vertices, giving at least five incidences between the two facets. When \(h=1\), attaining the extra label means the singleton has two ordinary labels. It needs four marked neighbors and can touch at most two pages of either book. It must therefore touch both. Its four labels inside the spine union must include four of \(P\) and four of \(Q\), so they are exactly \(I\). Consequently at most \(\min(u,d)\) components can contribute the extra label. Summing proves
\[
n\le 6+\min(b,c)+u+\min(u,d).
\]
For \((s,t,b,c)=(16,7,8,6)\) this gives \(n\le23\), excluding the surviving order 25. For \((17,7,8,6)\) it gives \(n\le25\), excluding order 26. The program applies this bound only at overlap four in the least-order induction. [Python geometry](geometry.py) · [C++17 geometry](certificate/geometry.hpp)

## Exhaustion and attainment

The dimension-four link uses the known prefixes \(s+4j+\binom j2\). The dimension-five inputs through rank three have excesses 5, 11 and 18. The rank-four target can be used for every proper facet subfamily by the choice of the counterexample. MAMA-68 supplies the four independently sharp cases \(m\le19\), \(n\le16\), \(s\le12\), or \(t\le3\). Component splitting uses \(g_i+g_{4-i}\le g_4\), where \(g_j=5j+\binom j2\). The complete-simplex norm requires \(4n>m+26\), vertex incidence requires \(sn\ge6m\), and connected growth with vertex completion gives \(n\le m+4\). [Link theorem](../lew-mama66-r4-k6-9-finisher/MAMA66_R4_CLOSED_REPORT.md) · [Rank-four inputs and existing sharp subcases](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

The unrestricted scan checks 72 star labels and 73 exterior labels. On either axis, 72 represents every count at least 72. The integer loop covers all 5,256 products, including the corner where both coordinates are unbounded. A successful branch proves a sufficient inequality for every family in that branch. The verifier can split by book lengths, spine intersection, apex page and second lengths. It also uses the inherited whole-family moments, signed Schur comparison, local angular comparison, layer cuts and book elimination. A finite cell needing order subdivision checks the full feasible interval and recursively covers both halves. [Python scan](verify.py) · [Native scan](books.cpp) · [Moment, signed and layer comparisons](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

On a terminal count range the two-walk bound separates a diffuse head from books of bounded defect. The diffuse polyhedron keeps the count variable. On every zero-scale ray the sum of the spectral increments is at most the count increment. For each fixed defect the base head dominates the complementary head, and extra pages translate the leading slot at unit cost. The angular coordinate slopes are at most one. The new clique inequality enters only at fixed count. Terminal rectangles may subdivide into finite bands and a final band from 320 to infinity. For a finite star ceiling \(A\), \(m\ge8A\) satisfies the variance test \(5(m+2)^2\ge24(s-1)(m-4)\) since \(s\le A\le m/8\). Thus a failure has angular denominator \(n-1\le m+3<8A+3\). Finite exterior tails can also use the increasing variance bound after checking the intervening integers. [Band coverage](rectangles.py) · [Length-ray proof](../lew-mama58-r4-exact-r3/MAMA58_R4_REPORT.md) · [MAMA-71 terminal comparisons](../lew-mama71-r5-k5-k6-kill/MAMA71_R5_K5_K6_REPORT.md)

For equality, append four fixed vertices to each edge of \(K_5\). Each of the ten resulting facets has four private ridges. The other five ridge rows form an oriented graph incidence matrix \(D\), with \(DD^T=5I-J\). Therefore \(B^TB=4I+D^TD\) has four leading eigenvalues equal to 9. It gives \(S_4=36=10+26\). Both programs build the boundary incidences and check the identities over the integers. [Equality and fixed-order checks](verify.py) · [Native equality check](certificate/geometry.hpp)

## Replay

Run `./verify_all.sh` in this directory with Bash, Python 3.12 or later, NumPy, and a C++17 compiler supporting UBSan and signed 128-bit integers. The verification uses integer arithmetic, fraction-free polyhedral intersections and outward-rounded integer square roots. The NumPy path checks its signed 64-bit bounds before performing vectorized arithmetic. The native verifier is compiled with `-fsanitize=undefined -fno-sanitize-recover=all`.

The driver builds and compares inside a fresh directory under `$TMPDIR` (falling back to `/tmp`). It compares the two outputs for each mode, separately checks that all 72 star rows have empty uncovered lists, and compares the assembled transcript to a read-only copy of the reference receipt. It writes its result to standard output. [Replay driver](verify_all.sh) · [Reference receipt](verification.txt)

The replay exited **0** on arm64 with Python 3.15.2, NumPy 2.5.5 and Apple Clang 17.0.0. All three pairs of mode transcripts and the assembled transcripts matched byte for byte. The 80-line, 2,599-byte result has SHA-256 `6b4da4f6c59741bcc5516d4084ef26507aa5b6060380e0dbb3c1a744c1ac6b78`. [Verified transcript](verification.txt)
