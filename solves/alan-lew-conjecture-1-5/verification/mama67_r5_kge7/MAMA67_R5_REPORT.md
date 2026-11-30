# Dimension five from rank seven onward

**The unrestricted cutoff is now $K(5)\le7$.** MAMA-67 closes ranks 7, 8 and 9 and gives a new exact-link certificate for ranks 10–13, previously closed in MAMA-61. With the supplied theorems at ranks 1–3 and all ranks from 14 onward, **only ranks 4, 5 and 6 remain open for arbitrary real spectra**. The upper bounds at all three are strictly less than one above the conjectured value. [MAMA-61 comparison](../lew-mama61-r5-topdown/MAMA61_R5_TOPDOWN_REPORT.md) · [Paired verification](verification.txt)

Let $B=\partial_5$ be the signed boundary on the $m=f_5(X)$ five-dimensional faces of a finite simplicial complex. Write $S_k$ for the largest-$k$ eigenvalue sum, padded by zeros, and $U_k^{(5)}=\sup_X(S_k(B^TB)-m)$. The positive spectra of $B^TB$ and $BB^T=L_4^+$ agree. Write $g_r(k)=rk+\binom{k}{2}$. [Lew, Conjecture 1.5](https://arxiv.org/html/2508.04209v1#S1)

| Scope | Rank | Attained excess | Universal upper excess |
|---|---:|---:|---:|
| [WHOLE r=5 k=13 RANK CLOSED] | 13 | 143 | 143 |
| [WHOLE r=5 k=12 RANK CLOSED] | 12 | 126 | 126 |
| [WHOLE r=5 k=11 RANK CLOSED] | 11 | 110 | 110 |
| [WHOLE r=5 k=10 RANK CLOSED] | 10 | 95 | 95 |
| [WHOLE r=5 k=9 RANK CLOSED] | 9 | 81 | 81 |
| [WHOLE r=5 k=8 RANK CLOSED] | 8 | 68 | 68 |
| [WHOLE r=5 k=7 RANK CLOSED] | 7 | 56 | 56 |
| [SUB-PORTION ONLY] | 6 | 45 | $45+29/32$ |
| [SUB-PORTION ONLY] | 5 | 35 | $35+13/16$ |
| [SUB-PORTION ONLY] | 4 | 26 | $26+15/32$ |

**[SUB-PORTION ONLY]** At ranks 4–6 the sharp inequality holds whenever $S_k$ is rational. An eigenvalue of the integral Gram matrix is an algebraic integer, as is a sum of its eigenvalues. A rational algebraic integer is integral. Subtracting integral $m$ and using the strict unit gaps gives sharpness on this class, even if individual eigenvalues are irrational.

## Inputs and induction

The link of a vertex is a four-dimensional family. Its prefix budget here is **exactly** $s+g_4(j)$ at every rank, where $s$ is its number of four-dimensional faces. We use the supplied dimension-five base ranks, the supplied small-order theorem through 14 vertices, and the established near-diagonal theorem $k\ge n-7$. The tail from 14 is needed only for the cutoff statement. The computations here cover the ten requested ranks. [Dimension-four closure](../lew-mama66-r4-k6-9-finisher/MAMA66_R4_CLOSED_REPORT.md) · [Near-diagonal theorem](../lew-claude-audit-dru8f/dru8f/REPORT_DRU8F_CODIM7.md)

For the exterior five-dimensional family write $W_j$ for its excess ceiling. Begin with the supplied sharp ranks 1–3. Prove the three positive-error bounds in increasing order, then prove ranks 7–13 in increasing order. Some later comparisons use outward-rounded, weaker ceilings. In units of $1/64$ the permitted errors at ranks 4, 5, 6 and 7 are respectively $32,52,64,64$. The corresponding proved errors are $30,52,58,0$. All ranks from 8 onward use zero error once established. In each target row $W_k$ is that row's actual target. Its use on a proper subfamily follows from minimality.

At a fixed rank take a strict failure with the fewest supporting vertices and then the fewest facets. It has $\lambda_k>\delta=W_k-W_{k-1}$. Its ridge-adjacency graph is connected by the checked prefix split inequalities. The removable-vertex lemma puts every supporting vertex on a ridge shared by two facets. Growing the connected family adds at most one vertex per later facet, and the last facet introduces none. Thus $n\le m+4$ for $m\ge2$. A book of $b$ pages consists of facets sharing a five-vertex ridge, its spine. If $u=m-b$, the page labels occur among the $u$ exceptions. In each attached component its first facet has at most two labels outside the spine, and each later facet adds at most one. Hence $b\le2u$ and $n\le5+2u$. These estimates also hold for a marked book omitting one page. [Completion and moment proofs](../lew-mama58-r4-exact-r3/MAMA58_R4_REPORT.md) · [Dimension-five reduction](../lew-mama61-r5-topdown/MAMA61_R5_TOPDOWN_REPORT.md)

## Largest vertex star

Let $s$ be the maximum number of facets on a vertex and $t=m-s$. The two diagonal Gram blocks are $I+X,Y$, with $X$ the Gram of the link and $Y$ the Gram of the exterior. Their facet widths are 5 and 6. The largest-star verifier checks variance, centered signed cubic moments, optimal scalar bordering of a book, and link and exterior spectral profiles conditioned on their longest books. The rank-4 through rank-6 scans each exhaust $72\cdot73=5{,}256$ count cells. Label 72 on either axis denotes every count at least 72.

On a diffuse terminal side, nonnegative eigenvalue gaps, the count and a homogenizing coordinate form a rational polyhedral cone. Each zero-scale ray must have spectral increment at most its count increment. Otherwise a two-walk bound forces a longest book of bounded defect. For a side of width $a$ the defect is at most $14+2a-6+\lceil4\cdot71/(72-14-a)\rceil$. Translate the count and leading eigenvalue down by the same amount to 72. The translated compulsory head dominates the remaining head, the squared constant-border coupling decreases as the book grows, and the comparison kernels have upper slopes at most one. These facts pay for restoring arbitrary length. In particular the code retains the bordered prefix ceilings on the translated head, as in MAMA-60. For a fixed finite $s$, a terminal exterior cell can be split into individual counts up to an entire increasing variance ray. With $d=m-6k+W_k$ its conditions are $5d^2\ge6k(s-1)(m-k)$, $m\ge k$, and $10d\ge6k(s-1)$. [MAMA-60 infinite-count argument](../lew-mama60-r4-midranks/MAMA60_R4_MIDRANKS_REPORT.md) · [Python](books.py) · [C++17](books.cpp)

The MAMA-64 shadow estimate in dimension five uses $N=5+c+2(t-c)$ for finite exterior count and longest exterior book $c$. Exterior facets sharing at least four vertices form components whose four-vertex boundary coordinates are disjoint between components. The marked book starts on $c+5$ vertices and connected growth adds at most two per step. On each support the complete boundary has squared norm at most the support size. The boundary-of-boundary identity then gives $C^T(I+X/N)C\preceq Y$ for the cross block $C$. The finite joint cubic comparison uses the signed edge and triangle counts for the two marked spines, including their possible intersections of sizes 0–4. Its polynomial price and variance test are evaluated at the exact fractional target. [Shadow and conditioned cubic derivations](../lew-mama64-r4-k4-k5-05gap-kill/MAMA64_R4_K4_K5_CLOSED_REPORT.md) · [Dimension-five cubic test](sieve.py)

| Rank | Upper excess in units of 1/64 | Localized angular successes | Joint cubic successes | Additional exterior variance rays |
|---:|---:|---:|---:|---:|
| 4 | 1694 | 2422 | 322 | 0 |
| 5 | 2292 | 22 | 64 | 0 |
| 6 | 2938 | 81 | 3 | 5 |

Two auxiliary **sharp** scans exclude a minimum failure when the largest star has $s\ge72$ and $0\le t\le21$ at rank seven, or $0\le t\le30$ at rank eight. The rank-seven strip uses 17 localized angular comparisons. The next argument determines when a family belongs to one of these strips. [Largest-star receipt](verification.txt)

## Deletion at the vertex of maximum projector mass

Let $P$ be a leading rank-$k$ projector in ridge coordinates. For vertex $v$, let $u_v$ be its diagonal mass on the five-element ridges containing $v$. Then $\sum_v u_v=5k$. Choose a vertex maximizing $u_v$. Deleting it leaves exterior energy at most the exterior count plus the linearly interpolated prefix ceiling at the effective projector trace. MAMA-61 used $k-u_v$ for that trace. There is a stronger bound when the supporting order is controlled.

Every vector in the image of $P$ is a cycle. Write its two coordinate blocks as $a,b$ on and off the chosen vertex. Up to the orientation convention, the cycle equation is $a=D_0b$, where $D_0$ is the complete boundary on the other $n-1$ vertices. Its nonzero squared singular values equal $n-1$. Thus the noncycle part of $b$ has squared norm $\|a\|^2/(n-1)$. Summing over a frame for $P$, its trace on the off-vertex **cycle space** is exactly

$$
z_v=k-\frac{n}{n-1}u_v .
$$

The exterior boundary takes values in that space. Put $D(x)=W_k-\widetilde W(k-x)$, with linear interpolation. On summing deletion inequalities, each facet and its energy appear $n-6$ times. A strict failure requires

$$
\sum_v D\!\left(\frac{n}{n-1}u_v\right)<6W_k.
$$

If $n-1\le N$, the effective vertex masses have total at least $5k(N+1)/N$. Each lies in $[0,k]$. For a common cap $T$, minimize total loss at the smaller total by monotonicity. For fixed interpolation intervals the objective is affine, so all but one of the coordinates can be taken at an integer knot, zero or $T$. The programs enumerate the number equal to $T$, solve an integer knapsack for the knot coordinates and check the one remainder. A certified cap at which the minimum reaches $6W_k$ forces a larger maximum mass. Bisection works on the $1/384$ grid. This calculation includes arbitrary numbers of vertices. At unbounded order the original total $5k$ gives a valid bound. [Python mass calculation](verify.py) · [C++17 mass calculation](verify.cpp)

The unbounded-order cap also controls the initial star count. Since $BB^T\succeq\delta P$, tracing the spoke coordinates gives $5s\ge\delta(k-Z)$. The star contributes at most $6s$ to the energy and deletion at most $t+\widetilde W(Z)$, giving $5s>W_k-\widetilde W(Z)$ in a strict failure. The first positive exterior count requiring a spectral region is found by the signed small-count comparison. These are lower bounds on counts at the maximum-mass vertex, whose degree can be smaller than the largest vertex degree.

For the resulting cycle-trace ceiling $Z$, the priced angular bound uses $q_i=(y_i-h)_+$ where $y_i$ are exterior eigenvalues. Charging $hZ$ pays the removed exterior energy. For finite angular denominator $A$, the slot kernel is

$$
\Phi_A(x,q)=\frac{1+x+q+\sqrt{(1+x-q)^2+4q(1-x/A)}}{2}.
$$

The link and exterior lists are paired in opposite orders. For unbounded order the $x/A$ term vanishes. Separate convexity and monotonicity permit the upper spectral profiles. On a finite exterior region we can also combine the price with MAMA-64's shadow bound. Set $d(x)=\min(x,Ax/(N+x))$, with $A>N$ enclosing the tested exterior levels. Use $x-d(x)+\Phi_A(d(x),q)$ in each slot. To see why the shadow inequality survives the price, on the range of $Y$ write the exterior boundary as $VY^{1/2}$. Its polar isometry obeys the same shadow inequality with the spectral weights removed. Multiplying by the square root of any nonnegative reweighting on that range restores the inequality for the reweighted exterior. For fixed $P$, let $a_i$ be the decreasing eigenvalues of its compression to the original exterior range. They lie in $[0,1]$ and sum to at most $Z$. Rearrangement bounds the exterior energy by $\sum_i a_i y_i$. After subtracting the exterior count this is linear on the envelope, so one may choose an extremal exterior profile first. Its levels can be assigned to the compression eigenvectors within the original range. Coordinates beyond the range have zero weight. The trace contribution removed at price $h$ is at most $h\sum_i a_i\le hZ$. Thus a price may be chosen per exterior vertex. The selected price must pay every link vertex. The localization offset is common to the whole product. The programs round $d$ downward and square roots upward. [Principal-angle proof](../lew-mama54-r3-k5-twobook/MAMA54_R3_K5_REPORT.md) · [Localized convexity proof](../lew-mama64-r4-k4-k5-05gap-kill/MAMA64_R4_K4_K5_CLOSED_REPORT.md)

Finite side regions extend through 150 facets. Counts from 151 onward split into a diffuse cone and bounded book defects, with equal head and count translation. Unpaid parents may split counts and defects first at width eight and then at width two. On a high-head tail only the defect needs subdivision. Every child is regenerated. The alternative signed Schur bound uses squared energy at most $9t$, since one exterior facet meeting $i$ selected link ridges contributes $i(6-i)$. Counts below the first positive exterior size in the receipt are covered by the cone or small-count comparisons. [Region and recession derivations](../lew-mama61-r5-topdown/MAMA61_R5_TOPDOWN_REPORT.md) · [Integer profiles](bounds.py)

## Switching between the two vertices

Suppose the maximum-mass vertex has at least 72 facets and its exterior already fits the verified strip. A maximum-degree vertex has at least as many incident facets and at most as many exterior facets. This proves that branch at the sharp target.

There is a second way to reach the strip. Let $P_0,Q_0$ be the two five-vertex spines, one lifted from the link and one from the exterior. Only the lifted spine contains the chosen vertex, so the spines are distinct. The two marked page families are disjoint. Let $u$ bound the total number of exceptions and $b_0$ lower-bound the longer marked book. If the spines meet in at most three vertices, each label outside their union occurs on an exception. Otherwise the two possible marked pages containing it share at most four vertices and cannot protect the label by a shared ridge. Each exception component attaches to a marked page. Its first facet uses at least four vertices of a spine and its later facets add at most one vertex apiece. Consequently $n\le10+2u$, whereas the longer book needs $n\ge b_0+5$. The certificate uses $b_0+5>10+2u$ and $b_0\ge72$. In the remaining case the spines share four vertices. Each of those vertices sees all the marked pages. In particular an exception bound of 21 or 30 suffices at ranks seven and eight, respectively.

Rank seven also needs $u\le27$. For the four common vertices, let $h_i$ count facets containing exactly $i$ of them, $0\le i\le3$. Their sum is at most 27. If $\lfloor\sum(4-i)h_i/4\rfloor\le21$, one common vertex misses at most 21 facets. Otherwise cut between consecutive layers $i,i+1$, keeping the common-core layer on the high side. Only adjacent layers interact. A lower facet has at most $(6-i)(4-i)$ upper neighbors. The squared Frobenius norm across the cut is bounded by $H=h_i\min(h_{i+1},(6-i)(4-i))$ and its rank by $r=\min(h_i,h_{i+1})$. At the last cut the high layer has at least 72 facets, so using 72 in these minima is exact for these bounds.

For each occupancy $j$ of the low side, subtract both diagonal prefix ceilings from the target to obtain a slack $d_j$. The low side uses its size, its second-moment ceiling, and its proper-family prefix. The high side uses its proper-family prefix, or the sharp cone bound when it consists entirely of the common-core layer. In the additive exterior power, the squared transition between occupancies $j-1,j$ is bounded by $H\min(r,j,k+1-j)$. This follows in singular coordinates by Cauchy on the available moves, on both source and adjoint source. The checker tests the positive-semidefinite tridiagonal comparison by successive Schur pivots. It rounds each subtracted quotient upward and requires positive intermediate pivots and a nonnegative last pivot. Across **31,465 histograms**, 30,748 pass the incidence average and **717** pass a sector cut. Both programs enumerate the entire simplex of integer histograms in different orders. [Python histogram proof](layers.py) · [C++17 histogram proof](layers.cpp) · [Sector comparison](../lew-mama64-r4-k4-k5-05gap-kill/MAMA64_R4_K4_K5_CLOSED_REPORT.md)

| Rank | Target | Unbounded-order $384Z$ | Angular vertex pairs | Signed regions | Refined parents |
|---:|---:|---:|---:|---:|---:|
| 13 | 143 | 1636 | 7,324,823 | 0 | 0 |
| 12 | 126 | 1585 | 4,163,894 | 0 | 0 |
| 11 | 110 | 1596 | 1,888,718 | 0 | 0 |
| 10 | 95 | 1484 | 872,902 | 0 | 0 |
| 9 | 81 | 1402 | 1,592,406 | 51 | 14 |
| 8 | 68 | 1374 | 536,797 | 51 | 13 |
| 7 | 56 | 1266 | 5,238,594 | 392 | 142 |

The rank-seven price file contains 113 localized angular regions. Every price, subdivision and signed region is checked from the source inequalities in both languages. [Rank-seven witnesses](certificate/price7.txt) · [Complete receipt](verification.txt)

## Sharp subportions and the remaining obstruction

**[SUB-PORTION ONLY]** With unrestricted supporting order and an arbitrary number of star facets, the sharp inequality holds if some vertex misses at most **2 facets at rank 4**, **4 at rank 5**, or **6 at rank 6**. The signed small-count calculation uses star lower bound one and checks each exterior count individually. At these counts the exterior trace $6t$ already pays its current-rank ceiling. Thus this claim applies directly to the given family. A cone is covered by the exact dimension-four link. [Integer small-count comparison](bounds.py) · [Independent native comparison](verify.cpp)

**[SUB-PORTION ONLY]** The sharp inequality holds at rank five through **18 supporting vertices** and at rank six through **19 supporting vertices**. For an order-restricted minimal failure, completion in the removable-vertex lemma takes place on fewer vertices and remains within the order restriction. At each exact order beyond the supplied base, the checks cover $n-4\le m<kn-g_5(k)$ and $\lceil6m/n\rceil\le s\le m$. The upper limit follows from the complete-simplex spectral ceiling. The finite-order angular denominator can use $n-1$, and a marked book has at most $n-5$ pages.

| Rank | First unresolved order | Count cells left at that order | First $(s,t)$ |
|---:|---:|---:|---|
| 4 | 15 | 15 | $(12,4)$ |
| 5 | 19 | 3 | $(16,9)$ |
| 6 | 20 | 1 | $(16,16)$ |

These cells survive the stated bounds. A counterexample would require a realizable signed boundary and a strict spectral violation. The finite-order driver prints the open count, and the whole-rank driver requires every region to pass. [Source](books.py) · [Verification receipt](verification.txt)

## Attainment and replay

Adjoin four fixed vertices to every edge of $K_{k+1}$. Each facet has four private ridge rows. On the other rows the boundary is a signed graph incidence $D$, with $DD^T=(k+1)I-J$. Hence the largest $k$ eigenvalues of $4I+D^TD$ equal $k+5$. Subtracting $\binom{k+1}{2}$ facets gives $g_5(k)$. Both verifiers build the boundaries and check the private counts and every entry of the graph identity at all ten requested ranks. [Python construction](certificate/attainment.py) · [C++17 construction](certificate/attainment.cpp)

From this directory, with Python 3.12 or newer, NumPy and a C++17 compiler supporting signed 128-bit integers and undefined-behavior sanitization, run

~~~sh
./verify_all.sh > /tmp/mama67-replay.txt
cmp verification.txt /tmp/mama67-replay.txt
~~~

The driver compiles the native sources with UBSan, checks subprocess exits, compares each paired output and compares both complete raw streams. The arithmetic uses integers, outward rational bounds and integer square roots throughout. [Replay driver](verify_all.sh)

The complete replay exited 0. The Python and C++17 result streams matched across all 2,373 bytes. Including the driver’s final PASS line, the receipt is 2,432 bytes with SHA-256 `c2d7397c5582078589535046cb95985d1f0ba851acca583499f702643af4f98a`. [Recorded output](verification.txt)
