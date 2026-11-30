# Rank four in dimension six, the final 28 profiles

**[WHOLE d=6 k=4 CLOSED]** All 28 profiles are excluded. Under the inputs of REX-46, dimension six cannot be the least dimension of a counterexample. For the all-dimension inequality, the only remaining least dimension is five. Equivalently, a proof through dimension five now implies the requested rank-four bound in every dimension. The distinction matters because coning a dimension-five failure would preserve its normalized excess in dimension six. [REX-46 report](../lew-rex46-k4-final70/REX46_ALLR_K4_FINAL70_REPORT.md)

| Tail size and largest tail book $(t,b)$ | Book sizes $(a,u,g,f)$ | Facets outside the first book $q$ | Profiles excluded |
|---|---|---:|---:|
| $(5,2)$ | $(8\ldots18,4,4,3)$ | 16 | 11 |
| $(6,3)$ | $(7,4,3,3)$ | 16 | 1 |
| $(6,3)$ | $(7\ldots22,4,4,3)$ | 17 | 16 |

The proof uses the full first ridge book and the graph distance of each exterior facet from it. When many exterior facets touch the book, the four required omissions of each spine vertex force a small, deep part of the contact graph. Keeping the prefix bounds on the book side of the cut makes its last layer affordable. In the tightest triple case the unrestricted estimate exceeds the target by exactly $1/256$. The signs on three facets give enough room to finish.

## The minimum witness and its spectral budgets

Take a failure of least dimension, then least supporting order, then least facet count, and suppose its dimension is six. Let $B$ be the oriented boundary matrix on its $m=a+q$ facets, and put $M=B^TB-6I$. The diagonal of $M$ is one. Two distinct facets have entry $+1$ or $-1$ if they share a ridge and zero otherwise. At $r=6$, the bound $S_4(L^+_{r-1}(X))\le f_r(X)+4r+6$ is equivalent to $S_4(M)\le m+6$, since the positive eigenvalues agree for the two boundary Grams and $m\ge4$. We use prefixes padded by zero levels when useful. Write $b_j=\binom j2$. On any proper subfamily of size $n$, the prefix budgets through rank four are $n+b_j$. Ranks one through three use the inherited sharp bounds and rank four uses minimality. The zero prefix is exactly zero. [REX-38 normalization](../lew-rex38-allr-k4-kill/REX38_ALLR_K4_REPORT.md) · [REX-46 inputs and profiles](../lew-rex46-k4-final70/verification.txt)

The inherited contact graph is connected with minimum degree four. Every vertex misses at least four facets. An exterior facet has degree at most $q-1+2\le18$, since it meets at most two pages of the first book. Such a vertex of the contact graph cannot be a cut vertex by the REX-46 cut lemma. Indeed a component on one side would have at most nine neighbors of the cut vertex, giving a one-column crossing of norm at most three. Minimum degree puts at least three facets on each side, and every direct-sum allocation of rank four has three units of slack. [REX-46 cut and omission lemmas](../lew-rex46-k4-final70/REX46_ALLR_K4_FINAL70_REPORT.md)

After deleting the first book the largest ridge degree is four. This remains an upper bound in every further principal subfamily. On $N$ such facets the REX-29 signed radius lemma gives $\lambda_1(M)\le2+\sqrt{2N-1}$. It applies the inequality $x^2-(b-2)x\le2(N-1)$ to $x=\lambda_1(M-I)$ with book cap $b\le4$. Deleting $i$ coordinates and interlacing bounds level $i+1$ by the same expression at $N-i$. We intersect the cumulative sums with the proper-prefix budgets. These are the only spectral inputs needed for the exterior before the new cuts. [REX-29, §2](../lew-rex29-allr-lowrank-scaling/REX29_ALLR_SCALING_REPORT.md)

## Computing a prefix across a cut

Suppose the two diagonal blocks have upper prefixes $U_j,V_i$, and the crossing has squared Frobenius norm at most $E$. At rank $j$ put $h=\min(j,\dim V)$, where $\dim V$ denotes the size of the second block, and $g_i=U_{j-i}+V_i$ for $0\le i\le h$. For a test $j$-plane, write $1\ge y_1\ge\cdots\ge y_h\ge0$ for its ordered occupations of the second block. The complementary occupations on the first block are $1-y_i$ and $j-h$ ones, padding as necessary. The diagonal contribution is bounded by
$$
 g_0+\sum_{i=1}^h (g_i-g_{i-1})y_i.
$$
This follows by weighting the prefix bounds with successive differences of the ordered occupations. The projector identity bounds the crossing contribution by $2\sqrt{E\sum_i y_i(1-y_i)}$.

For any $z>0$ charge the crossing by $E/z+z\sum_i y_i(1-y_i)$. Replace the increments of $g$ by the decreasing slopes of its least concave majorant, using summation by parts. A segment of width $s$ and rise $u$ contributes at most the maximum of $(u+sz)y-szy^2$ on $[0,1]$. The three values are zero for $u\le-sz$, $u$ for $u\ge sz$, and $(u+sz)^2/(4sz)$ between them. Sum these charges with $g_0+E/z$ and take the best tested upper bound. The programs also use $\max_i g_i+\sqrt{hE}$, since $\sum_i y_i(1-y_i)\le h/4$. The finite trial slopes are $1/2,1,\ldots,20$ in increments of $1/2$. No optimization assumption is needed. [REX-29 occupation bound, §5](../lew-rex29-allr-lowrank-scaling/REX29_ALLR_SCALING_REPORT.md)

Orient the first book coherently. Its diagonal block is $J_a$. Let $w$ be the number of exterior facets adjacent to it, and let $s$ of those have a single contact. Each of the other $w-s$ has two contacts of opposite signs. The squared crossing into the unit book mean is $s/a$. The squared crossing into the book contrasts is $2w-s-s/a$. The contrast block is zero. Apply the preceding cut with that energy to obtain contrast-plus-exterior prefix bounds $R_j$, taking $R_0=0$.

Restore the book mean. At mean occupation $y$ the other diagonal contribution is bounded by $(1-y)R_j+yR_{j-1}$, and the mean contributes $ay$. The crossing costs at most $2\sqrt{(s/a)y(1-y)}$. The maximum is the larger root of the two-dimensional Schur equation
$$
 (x-R_j)(x-a-R_{j-1})=s/a .
$$
The programs round this root upward and maximize over every $0\le s\le w$. The resulting function bounds every prefix through four. It is used twice, first on the entire family and later with the terminal layer deleted. Only the latter use also clamps the book-side bounds to the proper-family budgets. [Signed book crossing](../lew-rex46-k4-final70/REX46_ALLR_K4_FINAL70_REPORT.md)

## Distance layers force a cut on at most six deep facets

The full first book is the seed and its six-vertex spine is $R$. Layer one has size $w$. A facet in layer $h$ omits at most $h$ members of $R$, since a contact exchanges one label. The entire family must supply at least $6\cdot4=24$ omissions. Interior singleton layers would give a cut vertex. If there are at least two layers beyond the seed, the sizes of the last two must sum to at least five by minimum degree.

For each $w=0,\ldots,q$, the verifiers first try the full-book bound. For a remaining width they generate **every ordered positive composition** of $q-w$, representing the layers beyond layer one. If those sizes are $n_1,\ldots,n_h$, the total omissions are at most $q+\sum_{i=1}^h i n_i$. The degree, cut-vertex and omission tests leave precisely the following possibilities. Here $l,r$ are the sizes of layers two and three.

| $q$ | Widths closed by the full-book estimate | Surviving $(w,l,r)$ |
|---:|---|---|
| 16 | 0 through 9 | $(10,2,4),(10,3,3),(10,4,2),(11,2,3)$ |
| 17 | 0 through 10 | $(11,2,4),(11,3,3),(11,4,2),(11,5,1),(12,2,3),(12,3,2)$ |

Delete the $r$ terminal facets. The book and its $w$ active exterior facets are intact. Recompute all four book-side prefixes on $a+q-r$ facets. A terminal facet can only contact layer two across this cut. For each $e=0,\ldots,lr$, the squared Frobenius crossing is exactly $e$ if there are $e$ contacts. Start with terminal budgets $V_i=r+b_i$ for $i>0$ and $V_0=0$. Across all profiles this directly verifies 1,120 layer and edge-count cases. The remaining cases use the following tests.

### One terminal facet

The sole residual case has $(q,w,l,r,e)=(17,11,5,1,5)$. The terminal misses a set $J\subseteq R$ of size $m_1\in\{1,2,3\}$. Each of the $l$ gateways in layer two contacts it. A gateway misses at most two spine labels, at least $m_1-1$ of them in $J$, and at most one outside $J$. Necessary conditions are therefore
$$
 w+2l+m_1\ge24,\qquad
 w+l\min(1,3-m_1)\ge4(6-m_1).
$$
The first inequality forces $m_1=3$. The second would require 12 omissions from the 11 layer-one facets. This excludes the case.

### Two terminal facets

For nonadjacent terminals use their exact prefixes $(0,1,2)$ in the cut. These pass in every remaining pair case. For adjacent terminals write them as $I+x,I+y$ for a six-set $I$. A common gateway is either $I+z$ with $z\notin I\cup\{x,y\}$, or $(I-i)+x+y$ with $i\in I$. This classification follows by intersecting a seven-set with each terminal in six places. At most two gateways of the first kind are possible because the exterior contains at most four facets on $I$.

Enumerate the trace of the six-set $R$ on $I\cup\{x,y\}$ and add the required labels outside that union. For $z$, use every eligible member of $R$ and two representatives outside both $R$ and the terminal union. The two-page cap makes those representatives sufficient. Enumerate subsets of the common gateways, retaining only gateways that miss one or two spine labels and terminals that miss at most three. With $c$ common gateways one must have $2c\le e\le l+c$. Let $h_v$ count omissions of $v\in R$ among the two terminals and the selected common gateways. The unaccounted facets must satisfy
$$
              \sum_{v\in R}(4-h_v)_+\le w+2(l-c).
$$
Every placement fails. The three parameter sets tested are $(w,l,e)=(10,4,7),(10,4,8),(11,4,8)$. Python uses the permutation symmetry on $I$, while C++ enumerates every trace on the eight labelled positions.

For example, at $(10,4,7)$ the total omission capacity is exactly $10+2\cdot4+3\cdot2=24$. Every gateway must miss a pair, every terminal must miss a triple, and each spine label must be missed exactly four times. At least three gateways contact both terminals. If the terminal triples coincide, a common gateway restores a label absent from both terminals, so it lies on their common ridge. Three such gateways exceed the book cap. If the triples differ, their intersection is a pair by terminal adjacency. Each common gateway must miss that pair, so its two labels are each missed at least five times.

### Three terminal facets

The sole residual case has $q=16,w=10,l=r=3,e=9$. A positive signed triangle of facets lies on one ridge. In fact three mutually adjacent facets either contain the same ridge or lie in one coface. The first type has positive sign product by coherent page orientations. The second has negative product by the oriented double-boundary cancellation. Any gateway adjacent to all three pages of the first type must contain their ridge, since a facet exterior to a book meets at most two pages. The cap four permits at most one such gateway, giving $e\le 2l+1$. This excludes the positive triangle.

For every other signed three-facet matrix $T$, $5I-2T$ is positive definite. Both programs check its leading principal minors over all 23 off-diagonal sign patterns with product different from $+1$. Thus $V_1\le5/2$. Retain the valid bounds $V_2\le4,V_3\le6$. For the first profile $a=8$, the ordinary cut gives $7681/256$ against the target $7680/256=30$. Substituting the signed bound gives **$7623/256$**. The verifier evaluates the cut separately at each actual book size.

## Replay and scope

Run `./replay.sh` with Python 3.10+ and a UBSan-capable C++17 compiler. No external packages or predecessor programs are required. Both verifiers use integer arithmetic, with outward square roots and divisions on a $1/256$ grid. Python pools increasing slopes to obtain the concave majorant and recurses over compositions. C++ uses maximizing secants and separator masks. The script builds with `-fsanitize=undefined -fno-sanitize-recover=all`. It compares both outputs and a temporary copy of the recorded receipt in a fresh directory under `$TMPDIR`, with `/tmp` as the fallback. The script opens the recorded receipt only for reading. [Python verifier](verify.py) · [C++17 verifier](verify.cpp) · [Replay](replay.sh)

Both verifiers and the replay exited **0**. The 28 profile rows agree in order and size with REX-46. Their 144 surviving layer shapes give 1,188 edge-count cases, including 16 singleton, 40 pair and 12 triple cases that use the terminal refinements. Both outputs match the 1,007-byte receipt with SHA-256 `7c7cc6d129d8ed001f324f8b231f307b3567adabe145aab92beb08c2c3177d71`. Dimension six has zero remaining profiles. The all-dimension conclusion is conditional on the dimension-five proof. [Recorded output](verification.txt) · [Inherited profile list](../lew-rex46-k4-final70/verification.txt)
