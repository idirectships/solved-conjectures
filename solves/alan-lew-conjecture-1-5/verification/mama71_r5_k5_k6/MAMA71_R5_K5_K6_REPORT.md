# Dimension five at ranks five and six

For a family of $m$ five-dimensional simplices, let $B$ be the oriented ridge-by-facet boundary matrix and $S_k$ the sum of the largest $k$ eigenvalues, padded with zeros.

| Scope | Sharp inequality for every finite family | Attained excess | Previous unrestricted interval |
|---|---|---:|---|
| **[WHOLE r=5 k=5 RANK CLOSED]** | $S_5(B^TB)\le m+35$ | 35 | $[35,35+3/8]$ |
| **[WHOLE r=5 k=6 RANK CLOSED]** | $S_6(B^TB)\le m+45$ | 45 | $[45,45+1/2]$ |

The upper bounds include arbitrary facet counts, supporting orders and real spectra. The equality families have 15 and 21 facets. Bounding the interaction of two books with their remaining facets closes both earlier angular obstructions. At rank six, conditioning the third moment on the second book length also closes the range where the star and exterior can both grow without bound. Combined with the supplied dimension-five results through rank three and from rank seven onwards, the only remaining input for $K(5)=1$ is the unrestricted rank-four bound. [MAMA-67 rank coverage](../lew-mama67-r5-exact-r4/MAMA67_R5_REPORT.md)

## Two sharp-target angular comparisons

The facet Gram $G=B^TB$ and the upper Laplacian $BB^T$ have the same positive eigenvalues. Ridges outside the selected five-dimensional faces contribute zero rows to $B$. Put $g_j=5j+\binom j2$.

**[SUB-PORTION ONLY]** Each row gives the maximum of the ambient angular comparison over the indicated product of outward-rounded spectral vertices. Units are $1/4096$. A positive margin proves the comparison on that product. The separate cell check quantifies over every admissible book choice at the same $n,s,t$.

| Rank | Order $n$ | Star and exterior $s,t$ | First and second lengths on the two sides $(b,p),(c,q)$ | Products | MAMA-68 maximum | New maximum | Budget | New margin |
|---:|---:|---|---|---:|---:|---:|---:|---:|
| 5 | 24 | 20, 11 | $(10,9),(4,4)$ | 255 | 270354 | 267565 | 270336 | 2771 |
| 6 | 31 | 19, 20 | $(6,6),(10,3)$ | 884 | 344096 | 343099 | 344064 | 965 |

The original cells used disjoint marked spines. The angular product itself needs only the side lengths and the supporting order. [MAMA-68 report and previous maxima](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

## Induction and inputs

At each rank, choose a hypothetical strict failure with the fewest supporting vertices, then the fewest facets at that order. Every proper facet subfamily satisfies the current target. Decomposition into ridge-connected components pays by the smaller-rank prefix bounds. The supplied vertex-completion lemma ensures that every supporting vertex occurs in a shared ridge. Growing a connected family gives $n\le m+4$, since its last facet cannot introduce a vertex of degree one. The full simplex gives $kn>m+g_k$ in a failure. For a maximum star of size $s$, incidence counting gives $6m\le sn$. Write $t=m-s$. The two diagonal Gram blocks are $I+X$ for the link and $Y$ for the exterior. [Induction and completion lemma](../lew-mama58-r4-exact-r3/MAMA58_R4_REPORT.md) · [Dimension-five application](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

The computations use the supplied dimension-four link theorem, the dimension-five bounds through rank three, and $W_4=26+1/4$. They use MAMA-68's sharp facet, order, degree and near-cone subcases at their stated ranks. A rank-six sharp computation uses the rank-five sharp conclusion from the preceding induction step. Thus $\lambda_k>\delta=g_k-W_{k-1}$, with $\delta=35/4$ at rank five and $\delta=10$ at rank six. The integer code checks the split inequalities for the lower-rank inputs. [Dimension-four theorem](../lew-mama66-r4-k6-9-finisher/MAMA66_R4_CLOSED_REPORT.md) · [Dimension-five base and existing subcases](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

For the apex split, the finite-order angular test prices opposite link and exterior levels $x,y$ by

$$
\Phi_N(x,y)=\frac{1+x+y+\sqrt{(1+x-y)^2+4y(1-x/N)}}2 .
$$

The complete-simplex cycle projection gives the squared coupling bound $y(1-x/N)$ for $N\ge n-1$. Separate convexity gives the spectral-vertex comparisons, with eigenvalues rounded outwards. The inherited signed Schur, localized angular, conditioned triangle and layer-cut tests remain available. Each is a sufficient bound. A cell is certified only after all its surviving alternatives have passed. [Angular and signed pencil proofs](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md) · [Layer and book-border proofs](../lew-mama64-r4-k4-k5-05gap-kill/MAMA64_R4_K4_K5_CLOSED_REPORT.md)

## A norm bound for the head of a book

Consider facets of width $a$. Write $r_0=a-1$. A full book on a fixed $r_0$-set has $b$ pages and Gram $r_0 I+J_b$ after orienting the pages coherently. Let $C$ be its cross block to the outsiders, let $d$ bound the number of touching outsiders, and let $\ell$ count the outsiders hitting exactly one page. A touching outsider omits one spine vertex and supplies two outside labels. Its column has one entry of magnitude one, or two entries with opposite signs. Parallel two-entry columns have multiplicity at most $r_0$, since their two labels are fixed and only the omitted spine vertex can vary.

Consequently $\|C\|^2\le M_\ell=\min(2d-\ell,d+r_0)$. The first term is a Frobenius bound. For the second, a two-entry column gives a row of $C^TC$ of absolute sum at most $2+(d-1)+(r_0-1)$. Only parallel columns can have inner product of magnitude two. A single-entry column has row sum at most $d$. If $P$ projects onto the unit book mean, $\|PC\|^2=\ell/b$.

Let $y$ bound the outsider head. For $x>r_0+b$, the exact inverse of the book block yields the sufficient inequality

$$
 (x-y)(x-r_0)(x-r_0-b)
 \ge M_\ell(x-r_0-b)+\ell .
$$

The Schur complement then bounds the full head by $x$. At $x=r_0+b$ one takes a one-sided limit, checking the contrast inequality separately when $\ell=0$. For fixed $x$ the right side is piecewise affine in $\ell$ with possible interior knot $d-r_0$, so three integer endpoints suffice. Recursion over the largest remaining book bounds $y$. [Python head comparison](head.py) · [Native head comparison](certificate/head.hpp)

## Prefixes for two books and the remaining facets

For a block matrix let $A_i,B_i$ bound the two diagonal prefixes, with $A_0=B_0=0$. Suppose the right block has $u$ coordinates and the squared cross Frobenius norm is at most $H$. Take principal angles for an arbitrary $j$-plane. Let $w_1\ge\cdots\ge w_j$ be its occupations on the right, padding the ambient spaces when necessary. Then $w_i=0$ for $i>u$. Rearrangement and summation by parts bound the diagonal contribution by

$$
 A_j+\sum_{i=1}^{\min(j,u)} w_i d_i,\qquad
 d_i=B_i-B_{i-1}-A_{j-i+1}+A_{j-i}.
$$

This holds for arbitrary valid prefix ceilings. The coefficients of each prefix before taking first differences are nonnegative differences of occupations. The cross contribution is bounded by $2\sum_i v_i\sqrt{w_i(1-w_i)}$, with $\sum v_i^2\le H$ by orthonormality. Maximizing each occupation independently gives baseline $A_j+\sum (d_i)_+$ plus gains $(\sqrt{d_i^2+4v_i^2}-|d_i|)/2$. At the maximizing allocation, the absolute gaps with positive allocations reach the same final value. Sorting the gaps gives that value from a single integer square root. This is also applied to the contrast block $r_0I$ and the outsiders before bordering by the single mean with squared cost at most $d/b$. [Python prefix calculation](head.py) · [Native prefix calculation](certificate/improved.hpp)

Mark a longest book of length $b$ and a longest book of length $p$ in its remainder. For disjoint page families with spines meeting in fewer than $a-3$ labels there are no cross contacts. At intersection $a-3$, the cross matrix is a submatrix of a signed two-by-two outer product and adds at most two to any prefix. At intersection $a-2$, the covered family is an $(a-2)$-fold cone on graph edges at two centers. Its two-slot prefix is at most $b+p+2r_0+1$. Indeed the graph two-slot bound is its edge count plus three, also a consequence of the supplied dimension-two theorem by coning once. Deleting the two centers from the graph Laplacian leaves a diagonal matrix with entries at most two, which bounds all later covered levels by $a$ after the cone shift. The one-slot bound is tightened by the book head calculation. [Two-book intersection geometry](../lew-mama54-r3-k5-twobook/MAMA54_R3_K5_REPORT.md)

Each of the $u$ uncovered facets hits at most two pages in each marked book, so $H=4u$ suffices when adjoining them. The preceding prefix formula respects the limit of $u$ right directions. Maximizing over every possible second length gives a prefix ceiling even before the second book is fixed. The resulting inequalities constrain the link and exterior spectral polyhedra used by the angular test. The same recursion can cap proper residual families by their maximum vertex degree. [Spectral envelopes](books.py) · [Degree-constrained recursion](recursive.py)

## Removing book contrasts

Above level $D>5$, Schur elimination of a full 5-spine book's contrasts adds a positive correction bounded in trace by $(2h-\ell-\ell/b)/(D-5)$, where $h$ bounds its number of touching outsiders. One can also intersect $2h-\ell$ with a total contact bound before subtracting $\ell/b$. This follows by subtracting the exact squared mean coupling from the full squared cross Frobenius norm. Inertia at each of the leading eigenvalues compares all of them with the matrix using the correction frozen at $D$. For a trial prefix $x$ and a certified preceding prefix $U_{j-1}$, a strict failure forces $\lambda_j>x-U_{j-1}$. The recursive routine uses this last threshold whenever it exceeds five. A bound at the conjectured rank uses $D=\delta$.

For two constants with no cross entry, either can be restored by scalar bordering. If the residual prefix ceilings are $R_j$, a constant of level $b+5$ and squared coupling $h_0$ gives the new ceiling

$$
 J(R_j,b+5+R_{j-1},h_0),\qquad
 J(x,y,h)=(x+y+\sqrt{(x-y)^2+4h})/2 .
$$

For the exterior book on $Q$, include its apex page whenever present. At overlap four the implementation tests both possible full lengths. After removing this book the residual maximum ridge degree is at most $\max(b,q+1)$, where $q$ bounds the unmarked exterior book length. After also removing the lifted link book it is at most $\max(1,p,q+1)$. These follow by separating ridges containing the apex from those with at most one apex page. Each touching outsider consumes four spine incidences, so a length-$b$ book has at most $\lfloor 5(s-b)/4\rfloor$ such outsiders.

For spine intersection at most two the two books have no cross entries. Their contrast corrections therefore add, and the two mean squared couplings are $\ell_1/b,\ell_2/|Q_{\rm book}|$. For intersection at most one, a six-element outsider cannot contain four vertices of each spine. The two sets of touching outsiders are then disjoint. The verifier enumerates all feasible single-hit counts within these upper bounds, pays the summed trace correction once, and borders both means. The one-book exterior test is available at every intersection. [Double peel](double_peel.py) · [Native double peel](certificate/double_peel.hpp)

## Component sizes and unbounded counts

A facet of adjacency degree $d$ borders its deletion by a scalar of level six and squared coupling $d$. At target $m+g_k$, the two diagonal prefix slacks are at least one and $\delta-5$. Thus every facet of a minimum failure has adjacency degree at least $D_*=\lfloor\delta-5\rfloor+1$.

Remove a full book and let $u$ facets remain. Each has at most two book neighbors. Every component of the remaining adjacency graph has at least $D_*-1$ facets. It attaches to the book, so its first touching facet uses at most two labels outside the spine, and each later facet adds at most one. Every nonspine label occurs on a remaining facet by vertex completion. Therefore

$$
 n\le 5+u+\lfloor u/(D_*-1)\rfloor .
$$

For two disjoint spines the corresponding upper bound is $10+u+\lfloor u/(D_*-1)\rfloor$. An outsider can touch only one of the books, and any label outside both spines occurring only on marked pages would lie on no shared ridge. Both books are taken at their full lengths. Using fewer marked pages to upper-bound the number of exceptions only weakens the estimate. The maximal-star inequality forces disjoint spines when the exterior book length exceeds the link defect $s-b$. These completion-dependent estimates are used in the least-order induction.

There are 72 star labels and 73 exterior labels. A terminal label includes every count from 72 onward. As in MAMA-68, each side splits into a diffuse head and a book whose defect is bounded by the two-walk inequality. For width $a$, size at least $L$ and head gap $g$, the defect bound is $g+2a-6+\lceil 4(L-1)/(L-g-a)\rceil$. The diffuse envelope retains the count as a variable. Its zero-scale rays must have total spectral increment at most the count increment. At a fixed book defect, restoring extra pages translates the leading slot at unit cost. The verifier checks that the base compulsory head dominates the complementary head. The new contrast prefix inequalities depend only on the fixed defect and do not increase under this translation. The rank-six exterior refinement below also checks a fixed second book on a length ray. [Inherited length-ray proof](../lew-mama58-r4-exact-r3/MAMA58_R4_REPORT.md) · [Spectral cone construction](books.cpp)

A terminal product still above budget can split at lower endpoints $72,88,104,128,160,192,224,256,320$. The last band is unbounded. Above 72 the chosen gap is $\min(80,\lfloor L/4\rfloor)$. Finite bands can bisect down to singleton counts. If $A$ is a finite upper bound on the star size, a failure must have $m<8A$. Indeed the centered variance test pays $5(m+g_k-6k)^2\ge6k(s-1)(m-k)$ for $m\ge8A$ at both ranks. This gives the ambient angular denominator $8A+3$, further reducible when both counts are bounded or a marked book bounds support. The selected denominator encloses the spectral vertex coordinates, and every realized spectrum lies inside the ambient simplex bound. The unit coordinate slopes pay the translated head and the recession increments. Finite count cells can also bisect their entire feasible order interval, using its lower end in the ridge-shadow count and its upper end in the angular comparison. [Python rectangle and order scan](rectangles.py) · [Native rectangle and order scan](certificate/rectangles.hpp)

## The rank-six corner with both counts unbounded

On an exterior length ray let $b$ denote the first book length, $d=t-b$ its fixed defect, and $p$ the largest book in the $d$ outsiders. When $1\le d\le12$, the checker can split over every $p$. This keeps the geometry giving a large outsider head tied to the geometry used to bound its other levels.

Subtract the full first spine row outer product from the side Gram. This preserves positive semidefiniteness. Center at $r_0 I$, with $r_0=5$. In the coordinates of the book and its outsiders the centered matrix has blocks $0,C,C^T,I+A$, where $A$ is signed outsider adjacency. At most $d$ book directions couple. Keep $d$ book directions, padding with uncoupled directions, and retain all $d$ outsider directions. Call the resulting $2d$-dimensional centered matrix $Z$. It has at most $d$ positive eigenvalues by interlacing. The actual complement of the book mean is a compression of the deflated Gram. Its first $j$ slots are bounded by $jr_0$ plus the largest positive-padded $j$-prefix of $Z$.

Write $e$ for adjacent outsider pairs, $h=\|C\|_F^2\le2d$ for book hits, and $c_e$ for the signed cubic upper bound at fixed $e,p$ from the inherited recurrence. Direct multiplication gives

$$
\begin{aligned}
\operatorname{tr}Z &= d,\\
\operatorname{tr}Z^2 &= d+2(e+h),\\
\operatorname{tr}Z^3 &\le d+6e+c_e+3h+3\min(2e,(p-1)h).
\end{aligned}
$$

A positive triangle with one book page and two outsiders lies on their common ridge. An adjacent outsider pair admits at most one such page, and each book hit has at most $p-1$ partner outsiders there. This gives the last minimum. Enumerating $h=0,\ldots,2d$ and all conditioned edge counts covers the possibilities. For the positive Gram $H=Z+r_0I$, let $T=\operatorname{tr}H$, $Q=\operatorname{tr}H^2$, and $C_3\ge\operatorname{tr}H^3$. For a trial prefix $x<T$ and $i\le\min(j,d)$ the optimized positive-Gram cubic test is

$$
iQ\le Tx,\qquad
(x^3-i^2C_3)(T-x)+(iQ-x^2)^2\ge0 .
$$

It follows by pricing $\operatorname{tr}H(H-\theta I)^2$ at $\theta=(iQ-x^2)/(i(T-x))$ for this auxiliary Gram. Centered variance supplies an independent upper endpoint. The maximum over $i$, including zero after subtracting $ir_0$, bounds the positive-padded prefix. [Python contrast moments](complement.py) · [Native contrast moments](certificate/complement.hpp) · [Conditioned edge and triangle recurrence](frontier.py)

The second-book prefix bounds remain valid on translating the first head and count upwards by $\Delta$. The covered two-book ceilings increase by at most $\Delta$. For the single-head Schur test, increasing $b$ and $x$ together leaves $x-r_0-b$ fixed and increases the other factors on its left. In the occupation formula, the coefficients of the covered prefix ceilings are nonnegative and sum to at most one. Therefore one can charge the single $\Delta$ before relaxing the occupations. The compulsory two-head sum increases by $\Delta$, while the lower second-slot bound $p+r_0-\sqrt{p/b}$ can only strengthen. The new contrast moments depend solely on $d,p$.

If a rectangle has finite exterior upper count $D$, its local shadow-order bound on this ray is $N=D+5+d$, by MAMA-68's $t+5+(t-b)$ estimate. The localized angular calculation can therefore use this fixed price even with arbitrarily large star size. The chosen angular parameter encloses all actual exterior levels because they are at most $D+5$. For each second length, one of the two comparisons must cover its full spectral product. [Localized comparison](localized.py) · [Signed boundary derivation](../lew-mama68-r5-k4-6-finisher/MAMA68_R5_K4_6_REPORT.md)

## Attainment

Join four fixed vertices to all edges of the complete graph on $k+1$ other vertices. The $m=\binom{k+1}{2}$ boundary columns each have four private ridges. The remaining rows form the graph incidence matrix $D_g$, with $D_gD_g^T=(k+1)I-J$. Thus $G=4I+D_g^TD_g$, its leading $k$ levels are all $k+5$, and $S_k-m=g_k$. The verifiers build the columns and check the incidences over the integers. This is the equality construction for [Lew's conjecture](https://arxiv.org/abs/2508.04209).

## Replay

Run the driver in this directory with Python 3.12 or later, NumPy, Bash and a C++17 compiler supporting signed 128-bit integers and UBSan.

~~~sh
./verify_all.sh > /tmp/mama71-replay.txt
cmp verification.txt /tmp/mama71-replay.txt
~~~

The driver compiles with `-fsanitize=undefined -fno-sanitize-recover=all`. Each language regenerates its envelopes and checks its branches. The arithmetic uses integers, exact square-root rounding and fraction-free cone intersections. Python checks the bounds before using NumPy signed 64-bit arithmetic. Prefix caps use units of $1/64$, and the angular comparisons use units of $1/4096$.

At each rank the driver checks all $72\times73=5{,}256$ initial count cells, including both unbounded axes. It compares three pairs of count transcripts and one pair of fixed-order transcripts byte for byte. For every required star label the independent output check requires an empty list after the word `open`. Any missing label, unmatched byte or uncovered exterior label fails the driver. [Python entry point](verify.py) · [C++17 entry point](books.cpp) · [Replay driver](verify_all.sh) · [Verification receipt](verification.txt)

The full replay exited 0 with Python 3.15.2, NumPy 2.5.5 and Apple Clang 17.0.0 on arm64. All eight pairs matched byte for byte. The 4,778-byte receipt has SHA-256 `4c08c0ba601c97090f66351044f7243ec94e5b58ce90f79f406c2342fe839905`.
