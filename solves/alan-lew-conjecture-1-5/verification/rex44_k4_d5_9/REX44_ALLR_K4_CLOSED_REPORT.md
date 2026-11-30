# REX-44 · Rank four of the upper Laplacian

**[SUB-PORTION ONLY]** The dimension-nine sweep exhausts every admissible positive-tail pair. With the two base cases supplied in the mission, a smallest failure must have reduced dimension in $\{5,6,7,8\}$ and supporting order at least $d+10$. At most eight facets lie outside its first four greedy ridge books, and at most **51** lie outside its first two. REX-38's corresponding bounds were 98 and 3,851. The lower-dimensional sweeps retain 70 dimension–tail pairs.

**Rank four holds in every dimension when four ridge books cover all but one arbitrary facet.** The signed core census proves this for unrestricted page counts and overlaps.

## Inputs and quantifiers

For the layer of $m=f_r(X)$ facets take the oriented boundary $B$ and put $M=B^TB-rI$. Its diagonal is one. For $m\ge4$ the target is $S_4(M)\le m+6$. For smaller families the unshifted trace suffices. Coning shifts the unnormalized facet Gram by the identity and preserves the normalized spectrum. Thus a bound on the **least dimension of a failure** applies even to the search for failures in arbitrarily high ambient dimension. [Lew, Conjecture 1.5](https://arxiv.org/abs/2508.04209) · [REX-38, normalization and prior sweep](../lew-rex38-allr-k4-kill/REX38_ALLR_K4_REPORT.md)

Use REX-38's connected witness of minimum dimension, then minimum supporting order, then minimum facet count. It has empty common intersection, and at each supporting vertex two incident facets meet along a ridge containing that vertex. Use its all-dimension four-book theorem, its reduction to dimension at most nine, and the sharp prefix inequalities through three. The quoted MAMA-60R/MAMA-64 and LAB-40R2 results are **inputs supplied by the user**. This replay checks the deductions that use them. They exclude dimension four and all families on $n\le d+9$ vertices, respectively. The mission writes $c=n-d-1$. REX-38's support variable is $n-d$, so its lower bound in these programs is 10. The simplex spectral cap and the largest book size give the additional lower bounds $\lfloor(m+6)/4\rfloor+1$ and $a$ on that same variable. [REX-35, sharp third prefix](../lew-rex35-k3-d456-kill/REX35_ALLR_K3_CLOSED_REPORT.md)

## Every vertex of a smallest failure is missing from at least three facets

Write $S$ for the star of a vertex, with $s$ facets, and $q$ for the number of exterior facets. A common vertex reduces dimension, so consider $q=1,2$. Order the apex first, let $D$ be the link boundary, $F$ the exterior boundary, and $C$ the restriction of $F$ to selected link facets. Set $A=I+DD^T, E=F^TF, H=C^TC, U=DC$. The raw facet Gram has diagonal blocks $I+D^TD,E$, with crossing $C$ up to orientation. A strict rank-four failure needs $\lambda_4>d+3=x_0$ by sharp rank three.

For $x>x_0$ its count of eigenvalues above $x$ is the positive inertia of the matrix with diagonal blocks $A-xI, (x-1)(E-xI)+H$ and crossing $U$. To obtain it, linearize $D^TD$ using an auxiliary negative identity, eliminate the star pivot $-(x-1)I$, and rescale the two remaining blocks. This is the dimension-variable form of the REX-37 vertex cut. [REX-37, §2](../lew-rex37-r4-k4-k5-with-k3/REX37_R4_K4_K5_REPORT.md)

Split the exterior into ridge-connected components. The blocks of $E,H$ separate by component. On a singleton take $e=d+1$, and on an adjacent pair take $e=d+2$, in both cases an upper bound on $E$. Write $w=d+2$ and $p=w+x_0-e$, separately for each component. Expanding in $y=x-x_0>0$ gives the Loewner bound
\[
 (x-1)(E-xI)+H
 =w(E-x_0 I)+H-y\big(wI+x_0I-E\big)-y^2 I
 \preceq w(E-x_0 I)+H-ypI.
\]
After congruence this produces a fixed comparator with star block $A$, exterior block $V=x_0I+[w(E-x_0I)+H]/p$ and crossing $U/\sqrt p$. Its ordered eigenvalues upper-bound all four levels relevant to a failure. The extra term $x_0-e$ in the metric matters for the adjacent pair in dimension nine.

The lower-dimensional rank-four bound holds on the link by minimum dimension. Thus $S_i(A)\le s+g(i)$ for $0\le i\le4$, with $g(i)=di+\binom i2$, including the extra identity levels. As in REX-37, place an affine line between the concave interpolant of $S_i(A)-s$ and the convex interpolant of $g(i)$. At a supporting slope $a=d+j$, $0\le j\le3$, trimming the star at $a$ charges at most $s+\min_i(g(i)-ia)$ for its positive excess through four levels. The remaining budget above $4a$ is $q+\binom{4-j}{2}$. On each slope interval this budget is affine and the positive trace charge is convex, so the four endpoints suffice. The charge for each component is the positive trace of
\[
 T=\begin{pmatrix}0&U/\sqrt p\\ U^T/\sqrt p&V-aI\end{pmatrix}.
\]
It suffices to add the per-component charges even if the columns of different $U$'s use common star coordinates, by subadditivity of positive trace.

At $z>0$, Schur elimination counts levels of $T$ above $z$ by the negative inertia of
\[
 z\big[p(z+a-x_0)I+w(x_0I-E)-H\big]-U^TU .
\]
For a singleton with $h$ selected boundary ridges, $H=h$ and $U^TU=h(d+1-h)$. Each unordered pair of deleted positions contributes one squared unit precisely when its two mask bits differ, by the opposite boundary signs. For an adjacent pair orient the two distinct labels first and use the same order on their common ridge. Its selection bit is $b_0$. On the $d$ common labels let the two side masks have sizes $i,j$ and intersection size $l$. The diagonals use $h=b_0+i,b_0+j$. The three off-diagonals in $E,H,U^TU$ are respectively $1,b_0,l$ if $b_0=0$ and $1,b_0,d-i-j+l$ if $b_0=1$. Indeed the last is the sum of products of the differences between the common-ridge bit and the two side bits. These data enumerate all masks up to relabeling.

Each positive level is rounded upward on the $1/256$ grid. Trace and determinant give exact inertia in orders one and two, including at singular grid points. Both codes verify the initial upper endpoint. The most restrictive adjacent-pair endpoint at $d=9,j=3$ costs at most $499/256$ against the budget $2$. The receipt gives all endpoint maxima. Two disjoint exterior singletons are checked by doubling the singleton charge. This proves the three-omission condition for a smallest failure in each of the five dimensions.

## Counting omissions in the signed two-book cut

Write $a,u,g,f$ for the four assigned greedy book sizes, $t$ for the residual count and $b$ for its largest book. Reuse REX-38's two-leading-mode estimate, its tilted prefix bounds and its distinction between empty, one-by-one, two-by-one and full distance-two rectangles. The following counts tighten their inputs.

If a set of seeded facets all contains a common set of $h>0$ labels, any subsequent facet reached along a contact introduces at most one first omission. After the last label is first omitted, at least two further facets must omit that label. Thus at least $h+2$ additional facets are needed. Seeding several parts at once is valid because the whole witness is connected. In particular the common intersection of the first four spines has size at most $(t-2)_+$.

For adjacent leading spines take their common core of size $d-1$. In the REX-38 detailed branch, $v$ distinct one-omission representatives and $p'$ other active facets include $e$ core-containing edges. The total outside the two books is $s=g+f+t$. Put $h=s-v-p'$. After seeding the books and active facets, the successive $h$ other facets can miss at most $2,3,\ldots,h+1$ core labels respectively. Hence
\[
 e\le v+p'+h(h+3)/2-3(d-1).
\]
If $d-1-v>0$, those as-yet unomitted labels also require $h\ge d-1-v+2$. When the third and fourth spines have at most two missing labels each, their missing counts plus $(t-2)_+$ must cover the leading core. These are necessary conditions and can be used before the spectral comparisons.

At distance two the core size is $d-2$. Group the exterior into $j$ extra pages of the common negative coface, then $F,O,H'$ other facets missing zero, one, or at least two core labels. The old contact count is at most $Ej+4F+2O$, where $E$ counts selected internal pages. In an empty rectangle one may use two as an upper bound on $E$. These counts obey
\[
 j+O+H'\ge d-2+2,\qquad
 j+O+H'(H'+3)/2\ge3(d-2).
\]
When $d-2-j-O>0$, seeding the shallow facets also gives $H'\ge d-2-j-O+2$. The first inequality follows by seeding all flats, and the second counts total omissions. A deep facet cannot contact either book.

Add the outer product of the oriented coface indicator as in REX-38. For an original contact interval $[L,U]$, at most $4F+3O+2H'$ crossings remain, and at most $U-Ej+O+2H'$. Among the original book-to-remaining-facet incidences there are at most $P=2F+O$ available book/facet pairs. The number of single contacts is therefore at most $l=\min(U-Ej,P,2P+Ej-L)$. These bounds use both ends of the **same** contact interval. In particular a small crossing count from one interval cannot certify a larger one.

For $E=2,3,4$ in a nonempty rectangle, the two internal loads are one or two on each book. A full pair cancels in the mean and gives one covered contrast at level two. For a singleton load the block is $J_n+ee^T$, with top level at most $n+1/(n-1)$ and one positive contrast at most one. The top unit eigenvector has a common ordinary entry $v\le1/\sqrt n$ and special entry $v\lambda/(\lambda-1)$, by its eigenvector equation. A signed single contact costs at most $n/(n-1)^2$ in squared projection and a double costs at most $1/[n(n-1)^2]$. For a full pair the costs are $1/n$ and zero. If the maximum rates over the two books are $r_1,r_2$, the charge is at most $lr_1+\lfloor(U-Ej-l)/2\rfloor r_2$, since increasing the assumed singles only increases this bound. The enlarged block also has $j$ levels at two. The residual prefix calculation uses these actual contrast counts. The vacancy test charges both leading-level increments for zero vacancies, the larger loaded level for one vacancy, and zero covered energy for two. Both assignments of an unequal load are checked.

The dimension-nine profiles $(12,11,4,3;8,2)$ and $(11,9,4,3;7,2)$ now pass the two-book test. The first was REX-38's explicit obstruction to lowering its cutoff.

## Compression on the first three signed ridge rows

Let $W$ be the matrix of the three full ridge rows, $Q$ the projection onto their span and $H=M-W^TW$. Write $B$ for a lower bound on the third assigned book size, $q=f+t$, and $o$ for the sum of the full marked degrees minus the three assigned sizes. Among the three spine pairs let $e$ have distance one and $h$ distance two. A distance-one forest spends one unit per edge of the packing allowance. Thus $\min(2,e)\le\min(t+6-D,t-b+8-D)$, using either four or five marked books at dimension lower bound $D$. Even when the fifth book has a single page, choosing one of its ridges is a legal marked-book traversal. Here and below $D\ge5$.

Put $\eta=\min(2,e)$. When $e+h\ge2$ the three marked spines have a connected spanning tree and share at least $C=D-4+\eta$ labels. A spanning tree can use $\eta$ distance-one pairs. Fix any $C$ of the common labels. They require $q\ge C+2$. If $x$ of the exterior facets miss two or more of them, seeding every shallower facet bounds total omissions by $q+x(x+1)/2$. Let $A$ be the largest $q-x$ with this quantity at least $3C$. Only these at most $A$ shallow facets can contact any marked book. In addition the fourth spine misses at least $C-(t-2)_+$ core labels. If it misses two, at most two of its pages can restore a missing label and be shallow. If it misses more, none can. Thus $6A$ bounds the squared Frobenius crossing. If $P_f$ is the eligible fourth-book page count, $6(t+P_f)$ is another bound. If the marked graph is disconnected, use $A=q$ and the bound $6q$.

Normalize each marked row by the square root of its full degree, obtaining $Z$. Its row Gram has minimum eigenvalue at least $1-\eta/B$. Let $H_c$ be the covered block of $H$. If mark $i$ has $e_i$ adjacent marks and $h_i$ distance-two marks, then
\[
 \|H_c w_i\|^2\le e_i^2+e_i\|w_i\|^2+2h_i .
\]
Here $w_i$ is the unnormalized row viewed as a column. On its own pages only the other marks' shared-page corrections remain, with total absolute magnitude at most $e_i$. Assign the other pages to one of their marks. The residual from an adjacent marked group is a partial matching on at most $\|w_i\|^2$ pages. A distance-two group contributes on at most two pages, with absolute sum at each page at most one by opposite signs. Deleting individual contacts carried by a third marked ridge preserves these bounds. An exterior facet has absolute signed sum at most one on each marked book. This specializes the projected-row estimate to the actual counts of the two types of spine pairs. [REX-37, §§4–5](../lew-rex37-r4-k4-k5-with-k3/REX37_R4_K4_K5_REPORT.md)

Consequently the squared Frobenius action of $H_c$ on the orthonormalized rows is at most
\[
 V_c=\frac{2eB+\sum_i e_i^2+4h}{B-\eta}.
\]
For $e=0,1,2,3$ the degree-square sums are $0,2,6,12$. The total squared coupling out of $Q$ is at most $V=V_c+3A/(B-\eta)$. The compression of $M$ to $Q$ has lower level $L=B-\eta-\sqrt{V_c}$. For its trace the excess over $\operatorname{tr}(WW^T)$ is at most
\[
 T_0=\sqrt{V_c}\,\min(2e,\sqrt{6e})/B .
\]
Indeed $\operatorname{tr}(ZH_cZ^T)\le0$ by the full-row Rayleigh identity, and the trace norm of $Q-Z^TZ$ is bounded by the trace norm of the off-diagonal error in the normalized row Gram. Each of $e$ off-diagonal pairs costs at most $2/B$, and Frobenius Cauchy–Schwarz gives $\sqrt{6e}/B$. Using the latter for $e\ge2$ yields the stated bound.

On the covered space orthogonal to the marks the upper level is at most the largest eigenvalue $H_*$ of the three-by-three matrix with zero diagonal and weights $1,2,0$ at the adjacent, distance-two, and remaining pairs. The actual residual diagonal is nonpositive. Majorize its off-diagonal quadratic form using the norms of the three assigned blocks. For integral bisection or grid search the three-by-three test is $z\ge\max w_i$ and $z^3\ge z\sum w_i^2+2\prod w_i$, where the $w_i$ are its three edge weights.

Let $E_*$ bound the signed suffix radius and $N$ the squared crossing just obtained. The complementary upper level $z$ is at most the larger eigenvalue of the scalar two-by-two matrix with diagonals $H_*,E_*$ and squared crossing $N$. Intersect this with REX-38's three-row Schur estimate, which allows any $z\ge H_*+2$ satisfying $(z-q)(z-H_*)\ge3(q+1)$. For a four-plane with vacancy $y$ on the three marked dimensions the complementary occupation is $1+y$. Its cross term is at most $2\sqrt{Vy}$. If $L>z$, maximizing the cross term less $(L-z)y$ gives the sufficient test
\[
                   z+T_0+V/(L-z)\le q+6-o.
\]
Always $o\le e$. At $o=3$ all three spines share a $(d-1)$-core, so $q\ge D+1$. Each comparison becomes easier as the three marked sizes grow above the lower bound $B$. This handles unbounded leading-size bands.

For $p$ marked spines and $t$ exterior facets the core union has at most $d+2(p-1+t)$ labels by a contact traversal. When $t+2(p-1)-D=0$, the packing bound precludes an adjacent spine pair. The link lemma then puts every supporting label in that union. With positive packing allowance a free label can occur on an isolated mark as well as on a separate adjacent pair. The verifier applies this support-order cut only at zero allowance.

## Finite witness size

The common sweep and the exact-dimension checks exclude every tail larger than eight. Conditional on $1\le t\le8$, the four-book cut at lower sizes $(12,12,12,12)$ passes for every $1\le b\le t$, uniformly over $5\le d\le9$. Hence $f\le11$. For every $b\le f\le11$ put $q=t+f$ and $B=52-q$. A third book of size at least $B$ is excluded whenever any one of the following sufficient tests succeeds.

* The inherited four-book or three-book interval cut excludes the profile.
* The inherited or refined three-row projection test excludes all third-book sizes at least $B$.
* The strict residual gap from REX-38 pays for all leakage. With $P=(B-2)(B-14-q)>0$ the sufficient integer comparison is $(q+7)[26P+3B(2B+4+q)]\le2BP$.

The programs take the disjunction of these sufficient tests for **all 312 triples** $(t,b,f)$. It follows that $g+f+t\le51$. Neither this calculation nor the fourth-book cap assumes that the first two books have finite size bounds. The backward sweep can consequently cap the fourth and third size bands when $t\le8$. A band containing several fourth sizes uses the smallest one to set the third-size ceiling.

For a support-order consequence, take the two leading spines together with the vertices of the $s\le51$ exterior facets as the core. Traversing their connected contact graph adds at most two labels per new bag, so the core has at most $d+2(s+1)\le112$ labels. If there is a label beyond the core, the minimum-order link lemma forces it to occur on pages of **both** spines, which must then be adjacent. In that case seed both spines, giving at most $d+1+2s\le111$ core labels and at most $s+2(1+2s)\le257$ core facets. Only the number of paired free labels is unbounded. Substituting in REX-38's paired quotient and integer root bound gives an explicit supporting order for a failure, if one exists, of at most
\[
                  113+1602^{183181376}.
\]
Here $1602=6(257+10)$ and $183181376=\binom{259}{4}$. The support-order enumeration has not been performed. [REX-38, effective finite witness bound](../lew-rex38-allr-k4-kill/REX38_ALLR_K4_REPORT.md)

## Four books and one additional facet in every dimension

Rank four holds for any family in which four ridge books cover all but at most one facet. The books may overlap and their page counts are unrestricted. This excludes $t=1$ throughout the sweep.

Take an irredundant cover by four books and an exterior facet $F$, and assign each covered page to a containing spine, using at least one page per group. Three books plus $F$ already give a four-book cover. If $F$ has no contacts to the books, direct-sum allocation suffices. Join spines at distance at most two. If this graph is disconnected, split off a component of at most two spines. The only crossing column comes from $F$. It has at most four entries, hence nuclear norm at most two. Both sides are covered by at most four books. With at least two facets on each side the pure four-slot allocations have two spare facets and a mixed allocation saves at least three from the lower-rank budgets. The symmetric crossing charges at most its rectangular nuclear norm. A singleton separated side has at most one neighbor and bordering applies. The side containing $F$ contains another facet.

A connected frame has spine union of size at most $d+6$. Remove any common vertex of the whole family, preserving $M$ and the cover. If the spines still have a common vertex, $F$ must miss it. Contact with a book forces $F$ to contain all but at most one vertex of that spine, so the common spine intersection has size one. Its size is at least $d-6$ by spanning-tree traversal. Thus $d\le7$. Through dimension four use the supplied results. In dimensions five through seven use the singleton exterior Schur certificate at the common spine vertex. Its link is covered by four books, so its rank-four bound holds even without global minimality.

Suppose the spine intersection is empty. Take the spine union and $F$ as a core of order $n_0\le d+8$. Every free page uses one label outside it. With no adjacent spines the free residual after subtracting the marked rows vanishes. To verify the mean-extension inequality below, complete each marked book in the chosen subset on the core. Each completed row is an eigenvector at the ambient cap $n_0-d$, has squared norm equal to that cap, and has disjoint support from the other completed rows. Subtracting those outer products sets those levels to zero. The rank-four bound on the completed core and interlacing give the smaller padded prefix, as in REX-38. This core is within the supplied small-order range.

With an adjacent pair, a spanning tree using that edge loses at most five vertices of its root spine. Empty common intersection forces $d\le5$. Only $d=5$ needs enumeration. REX-38's four-spine generator gives 16 frames up to permutations of spines and labels. Enumerate all six-element $F$ containing no spine and intersecting some spine in four labels. At most two fresh labels occur. Using an initial segment of fresh labels gives 2,065 placements.

For each cut of the five groups with no adjacent spines crossing it, build the signed crossing using all possible core pages. Passage to a submatrix only decreases the nuclear norm. Squared Frobenius norm at most two suffices, as does rank one and squared Frobenius norm at most four. For the latter test, each side capable of being a singleton also has its row or column contact count explicitly capped at three, as required for bordering. If both sides' bags share a vertex on their respective sides, nuclear cost at most three suffices. When one side has at most two facets use the opposite common vertex and the two-exception Schur test, whose link now has dimension four. Otherwise both pure and mixed allocations pay three. Every distance-two cross-book contact uses core pages, and $F$ is in the core.

For the 51 remaining placements let $M_0$ be the core matrix, $w_i$ its marked rows, and $\gamma_i$ the number of other spines adjacent to spine $i$. For every subset $I$ of the spines verify
\[
 S_{4-|I|}^+\left(M_0-\sum_{i\in I}w_iw_i^T\right)
 \le m_0+6-\sum_{i\in I}(\|w_i\|^2+\gamma_i).
\]
The empty subset uses the small-order input. For every other subset include $F$ and all core pages on a spine in $I$, then enumerate optional pages. Forcing a marked page cannot increase the right side and can only increase the padded prefix by interlacing. The implementations use the core cap when sufficient, then centered variance and finally signed inertia bisection on the $1/16$ grid. Python uses fraction-free Schur elimination at noninteger thresholds and checks divisibility at every step. C++ computes the integer characteristic polynomial and translates its coefficients at rational thresholds using signed 128-bit arithmetic under the overflow sanitizer. Real-rootedness makes the sign-variation count exact. All **135,699** prefix checks pass, including **315** reaching bisection.

REX-38's mean-extension lemma promotes these checks to arbitrary page multiplicities. The free residual is bounded by the diagonal $\gamma_i$ using the incidence at each free label. On a spine with $s_i$ free pages the mean has level $s_i+\gamma_i$ and coupling $\sqrt{s_i}w_i$ to the core. Contrasts have levels at most three, below a violating fourth eigenvalue. The vacant/occupied Schur split of the additive exterior power pays at most $\|w_i\|^2I-(w_iw_i^T)^{[j-1]}$ when attaching that mean to a $j$-prefix. Iteration gives the displayed subset test. The extra facet has zero marked coordinates and introduces no new free residual term. [REX-38, four arbitrary ridge books](../lew-rex38-allr-k4-kill/REX38_ALLR_K4_REPORT.md)

## Sweep, remaining cases and replay

The common interval uses lower dimension 5 and upper dimension 9. Its routing table sends a conservative list of pairs to exact-dimension tests. Every pair outside that list is checked over the whole interval. Each dimension counts every admitted positive-tail pair. The four-book theorem covers $t=0$, the extension above covers $t=1$, and REX-38's analytic cutoff covers $t>98$. Each language isolates its dimension-specific caches in separate processes.

| Reduced dimension | Admitted positive-tail pairs | Excluded | Remaining |
|---:|---:|---:|---:|
| 5 | 4,851 | 4,827 | 24 |
| 6 | 4,851 | 4,828 | 23 |
| 7 | 4,851 | 4,833 | 18 |
| 8 | 4,850 | 4,845 | 5 |
| 9 | 4,752 | 4,752 | 0 |
| **Total** | **24,155** | **24,085** | **70** |

The remaining $(t,b)$ in dimension eight are $(4,2),(5,2),(5,3),(5,4),(6,3)$. At the last pair the exact assigned profile $(11,5,5,4)$ has $m=31$. Its recursive upper estimate is $2474/64$ and the target is $37=2368/64$. Both programs verify that the fixed-profile tests stop at the indicated first size. The difference $106/64$ is a gap in an upper estimate. Establishing the conjecture on the surviving families, or constructing an actual violating signed Gram, requires further work. The transcript lists every surviving pair by dimension.

Run the following in this directory with Python 3.10+ and a POSIX C++17 compiler supporting signed 128-bit integers and the undefined-behavior sanitizer.

```sh
./replay.sh
```

Both default verifiers emit the complete transcript and exit 0 upon successful verification of the stated partial result. The replay compares their stdout byte for byte. For a single pair, for example, `python3 -B verify.py 8 6 3` prints 1 for the retained pair. The modes `vertex`, `one-extra`, `bounds`, `diagnostic` and `checkpoints` can be run independently. [Python](verify.py) · [C++17](verify.cpp) · [Replay](replay.sh) · [Output](verification.txt)

The delivered Python and sanitized C++17 default runs both exited 0. Their 1,365-byte transcripts matched byte for byte. The SHA-256 digest is `c4b6f6e4bede7bdae02c6ffa8e1c8355bd0a465d9892415383b9ac1bdbf4bebc`.
