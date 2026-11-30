# MAMA-70 · A signed-book cutoff below 0.437

**[SUB-PORTION ONLY]** For the least universal starting rank in Lew's simplicial Laplacian inequality, the signed-book induction gives

$$
\boxed{\displaystyle \limsup_{r\to\infty}\frac{K(r)}{r+1}
       \le \frac{3047601067}{6986940000}
       =0.436185378291498\ldots .}
$$

The proof uses the same two global theorem inputs as MAMA-69. It requires no bottom-wall hypothesis. The contact improves MAMA-69's $2009/4075$ by more than $0.0568$. Three different profiles give the following sufficient bounds. [MAMA-69 report](/tmp/lew-mama69-sub1-asymptotic/MAMA69_SUB1_ASYMPTOTIC_REPORT.md) · [Lew's problem formulation](https://arxiv.org/abs/2508.04209)

| Bound | Sufficient range |
|---|---:|
| $K(r)\le\lceil (3047601067/6986940000)(r+1+10^{16})\rceil$ | $r\ge103$ |
| $K(r)\le(r+1)/2$ | **$r\ge980733$** |
| $K(r)\le r+1$ | **$r\ge21790$** |

The half threshold falls from order $4\cdot10^{35}$ to order $980734$, a factor exceeding $4\cdot10^{29}$. For the unit comparison, MAMA-69's sharper profile already implied $K(r)\le s$ at $s\ge\lceil 40\cdot10^{32}(2009/2066)\rceil$, with $s=r+1$. The new sufficient order is $21791$. Both cutoffs reach the requested million-dimension milestone. The $10^4$ and $10^3$ milestones remain open here.

Three changes account for the improvement. The global quadratic estimate pays for the initial interval of ranks, allowing the primary profile to start at $1/2500$. The trace consumed by marked ridges reduces the number of remaining exterior facets. Finally, the signed contribution of a partly tested book depends on the unused part of its head. Keeping that term and the integer number of heads makes the order credit available before diagonal contact.

## Why changing the knots cannot reach one quarter

Here is an obstruction for the specific scalar proof used in these certificates. It applies to any choice of knots retaining the uniform per-face payment on the active ranks. At normalized order $s/t\to1$, put $u=q'$. Even with zero finite errors, paying each nonbook face at a supporting index $n=j$ requires

$$
  \frac1{4(1+u)u}\le1,\qquad u\ge u_*=\frac{\sqrt2-1}{2}.
$$

For MAMA-69's original prescription this requirement starts at zero. Integration to a diagonal contact gives $c^2/2\ge u_*c$, hence $c\ge\sqrt2-1$.

Our more permissive prescription may waive the face-payment condition wherever $q(x)\ge A x^2$, with $A=29/8$, using the global input. Let $b$ be the last such point before contact, taking zero if there is no positive one. Then
$$
 c^2/2\ge A b^2+u_*(c-b)\ge u_*c-\frac{u_*^2}{4A}.
$$
At positive contact the sharp slope is $c\ge u_*$, so the larger quadratic root gives
$$
 c\ge \frac{\sqrt2-1}{2}\left(1+\frac5{\sqrt{29}}\right)
   =0.3994006000\ldots .
$$

Thus this family of scalar certificates has a contact barrier above $0.399$, even with exact continuum arithmetic. The bound concerns the proof method. A stronger way to pay the nonbook faces, or a theorem reducing the possible orders of failing witnesses, could change the conclusion for $K$. The unconditional milestones $1/4$, $1/10$ and zero remain open in this report.

## The bottom wall and the square-root question

If REX-34's stated linear bottom wall applies to **every cone-free failure at every sufficiently large order**, the earlier collision already implies $\sup_r K(r)<\infty$ and therefore a zero limsup. To prove this implication, strip common vertices from a failure at fixed rank $k$. Stripping a cone subtracts the identity from the facet Gram and subtracts $k$ from the target. A strict failure has more than $k$ facets, so it remains a failure. One may stop at order two. At unbounded cone-free orders, a lower wall $k\le(1/2-o(1))s$ and the proved upper coefficient below $1/2$ leave no uncovered rank. The reduced failures therefore have bounded order. Lift them to any one fixed order above that bound and apply its finite sharp tail. This bounds every failing rank uniformly.

The same uniform conclusion follows if **every** failing rank has a same-rank failing representative of order $w\le(2+o(1))k$ as $k\to\infty$. Unbounded $w$ contradicts $k<K(w-1)$ because twice the upper coefficient is less than one. Bounded $w$ again has a uniform finite sharp tail. A statement about just a least failing rank has weaker quantifiers. The REX-34 theorem and its verifier were unavailable in the supplied bundle, so the zero conclusion is conditional on the indicated quantifier.

Sublinearity alone would leave a possible gap above a square-root lower wall. For example, $\lceil r^{3/4}\rceil=o(r)$ eventually exceeds every fixed multiple of $\sqrt r$. A uniform bound on all failing ranks *would* overlap a square-root lower wall on cone-free families at large order and prove every rank there. Common-vertex cones in unrestricted orders can still carry a bounded-rank failure from a smaller order.

## The induction and its starting ranks

Write $s=r+1$. A facet is an $s$-set, $b_f$ is its oriented boundary and $S_j$ is the sum of the largest $j$ eigenvalues with zero padding. The target excess over the facet count is $T_s(j)=(s-3/2)j+j^2/2$. I use the two inputs recorded in LAB-50R3 and MAMA-69. For $s\ge104$, all $j\ge2s$ satisfy the target. At every order, the excess at $i\ge2$ is at most $i(s+29i/8-7/4)$, and at one it is at most $s-1$. In particular, a positive contraction of trace $z$ tests at most $m+[s+4(z+1)]z$ on $m$ exterior facets, by interpolation. These are inherited theorem inputs. [LAB-50R3, §§1–2](/tmp/lew-mama69-sub1-asymptotic/lab50/LAB50_SUB2_ASYMPTOTIC_REPORT.md)

For each row of the parameter file take $t=t(s)=\max(T,\theta s+D,s)$. Interpolate the displayed ordinates $u$ linearly, integrate $q(x)=\int_0^x u$, and extend by $q=x^2/2, u=x$ past 2. The claimed upper bound on excess is
$$
 W_s(j)=(s-3/2)j+t^2q(j/t).
$$
The verifiers check $u'\ge\kappa>0, q\ge x^2/2, C=2q-xu\ge0, (q/x)'\ge\mu$. At the contact $c$, the area is exactly $c^2/2$ and the diagonal continues thereafter. On $0\le x\le a$ the profiles satisfy $q(x)\ge29x^2/8$. The inherited input therefore proves every row in that interval directly. This is the reason a profile can start with such a small ordinate. Since $aT\ge208$, the seed and the sharp tail cover the entire base order 104. The uniform conclusion is $K(r)\le\lceil c\,t(r+1)\rceil$ for $r+1\ge104$. [Parameters](cases.tsv) · [Primary profile](primary.tsv) · [Half profile](half.tsv) · [Unit profile](unit.tsv)

Induct on order, rank and family size as in MAMA-69. Suppose a family violates its row, take a leading rank-$j$ projection $P$, and choose a facet-minimal failure. Every facet has $\|P b_f\|^2>1$, by testing its deletion on the same $P$. Necessarily $a<j/t\le2s/t\le2$. For a vertex, let $O$ select ridges missing it, $z=\operatorname{tr}PO$, $E$ be the Laplacian on its exterior facets, and $m$ their count. Summing over vertices supplies an apex with
$$
 \operatorname{tr}PE-m>g(sz-j)/(s-1),\qquad g=W_s(j)/j.
$$
Indeed each facet occurs in $N-s$ exteriors and $\sum_v(j-z_v)=(s-1)j$. In a strict failure $N>s$.

Here $z<5$. To see the quantitative bound, the derivative of $q/x$ gives $W_s(i)\le ig-\mu i(j-i)$ for $i\le j$. Interpolation on the proper exterior family replaces $i(j-i)$ by at least $(z-1)(j-z)$. The selection inequality excludes $z=j$, then gives $z\le1+g/[\mu(s-1)]$. In a failure the global input gives $g\le s+29j/8\le33s/4$, and $g/(s-1)<17/2$. If $z\le Z_0$, put $e=4(Z_0+1)$. Substitution of the global exterior bound gives
$$
 z<j/s+(1+e/s)j/(g-s-e)
$$
when the denominator is positive. For each rank interval the trace proof can use the minimum of $(q/x)'$ from zero through its upper endpoint. The unit certificate splits at $1/4$. Starting from the resulting trace cap, the verifiers use $g\ge s-3/2+j/2, j\ge aT, s\ge aT/2$ at most four times and obtain 5. From here $e=24$ suffices. The same formula with the actual $q(j/t)/(j/t)$ gives the tighter local bound $Z$ used below.

Let $C_0=UU^*$ be the apex cone Laplacian, with exterior block $OU$ a coordinate inclusion. As in MAMA-69, minimize $W_s(i)-S_i(C_0)$ over $0\le i\le j$, calling the minimizing index $n$. The neighboring increments bracket a price $h$ separating the cone levels among the first $j$. At 0 and $j$ use the first and last available increment. The cone Gram is the link Gram plus identity. With $R=\min(C_0/h,I)$, the required estimate is
$$
 \operatorname{tr}PE-m-h\operatorname{tr}P(I-R)^2\le B,\qquad
 B=W_s(j)-W_{s-1}(n)-n-(j-n)h .
$$
In fact $I-R\succeq(I-R)^2$, and testing the remaining positive part uses the cone prefix at $n$. With $d=j-n$,
$$
 B\ge \kappa d(d-1)/2+\int_{t(s-1)}^{t(s)} wC(n/w)\,dw .
$$
The terms come from successive rank increments and the derivative of $w^2q(n/w)$. This formula remains valid at either endpoint and for fractional scales. [MAMA-69, §2](/tmp/lew-mama69-sub1-asymptotic/MAMA69_SUB1_ASYMPTOTIC_REPORT.md)

## A bound for the clipped exterior Laplacian

The following estimate is uniform in the number of facets. A book is all currently selected pages on a ridge. A top is a set of facets in the boundary of one $(s+1)$-set. Orient a book's columns $F_i$ alike on its spine. With $d_i$ pages and normalized column sum $w_i$, its Laplacian is $H_i+d_iw_iw_i^*$, where $H_i=(s-1)\Pi_{\operatorname{ran}F_i}$. A factor of $H_i$ is $F_iK_i$, with $K_i$ identity on contrasts and multiplication by $\sqrt{(s-1)/(s-1+d_i)}$ on the constant vector. A top Gram is a principal block of $(s+1)I-\sigma\sigma^*$.

Given any upper bound $z\le Z$, put
$$
 L=\max\{12, 8Z+1+\sqrt{Z(s+1)+64Z^2}\}.
$$
In particular $L>16Z$ and $L^2\ge Z(s+16L)+1$. Mark the exterior ridge coordinates with diagonal of $P$ greater than $1/4$. Process their nonempty books in order of largest current size. Write $b$ for the number extracted and $M$ for the remaining facet count. Then
$$
 b\le4Z,\qquad M+b(s+1)\le4L^2.
 \tag{1}
$$
The cost of the marked coordinates in the trace is important for the second inequality.

Consider a family of $M'\le4L^2$ facets. Extract a largest current book or top until every remaining one has size below $3L$. Ties may be broken arbitrarily. The finite extracted sizes decrease. With the marked groups included there are at most $Q=b+M'/(3L)$ extracted groups. In the last group let $G$ be the unsigned adjacency matrix for sharing a ridge. Distinct nonadjacent facets have at most four common neighbors. For adjacent facets the common neighbors lie in the book of their intersection or the top of their union. Thus $G^2\le6L G+M'I+4\mathbf1\mathbf1^*$ entrywise. Testing a nonnegative leading eigenvector gives $\|G\|\le(3+\sqrt{29})L<42L/5$. This bounds the last diagonal Gram block by $s+42L/5$.

Consider two extracted groups in chronological order. Every later facet meets at most two earlier ones in a ridge, because the full earlier clique was removed. Some earlier facets may themselves belong to the defining clique of the later group. Remove these exceptional rows from the cross block. The remaining absolute row and column sums are both at most two. The symmetric matrix of these regular off-diagonal blocks has norm at most $2Q$, also after clipping.

For the exceptional terms, the entries of an exceptional row across a later group have a common orientation pattern. For a book this follows by orientation on its spine, and for a top by orientation on its boundary. After right clipping, the squared length of this row is $v_l=d_l(s-1)/(s-1+d_l)$ for a book and $v_l=d_l$ for a top. The upper triangular exceptional matrix, before left clipping, factors through one unit direction per later group. In absolute value its other factor is a facet-by-group incidence matrix with column weights $\sqrt{v_l}$. Two different defining cliques share at most two facets. Consequently the squared norm of that factor is at most
$$
 \max_l N_l v_l+2\sum_l v_l,
$$
where $N_l$ counts earlier exceptional facets for group $l$. Each earlier clique contributes at most two. For a finite group the number of earlier finite groups is at most $M'/d_l$, by largest-first extraction. For a marked group there are at most $b$ earlier groups and $v_l\le s-1$. As $\sum_l v_l\le bs+M'$, the symmetric exceptional contribution is at most $4\sqrt{b(s+1)+M'}$. The left clipping contraction preserves this bound. For a finite sample with book spine rows simply deleted, use absolute entrywise domination by the same unweighted exceptional rectangles with $v_l=d_l$, and $b=0$.

For the cross block $X$ to the final group, use the **raw** incidences before left clipping. A final facet has at most $2Q$ earlier neighbors. Two nonadjacent final facets have at most four earlier common neighbors. Entrywise absolute comparison yields
$$
 \|X\|^2\le 2Q(1+\|G\|)+4M'.
$$
Indeed the Gram on the final side is dominated by $2QI+2QG+4\mathbf1\mathbf1^*$. Deleting book spine rows in a sample preserves this comparison. The early diagonal blocks have norm at most $s+1$.

First apply these estimates **without** the marked groups to any sample of the remaining family of size at most $4L^2$. Split its boundary matrix as $V+A$ by deleting from each extracted book column just its spine entry, putting it in $A$. The private book columns in $V$ are mutually orthogonal within their book and have squared length $s-1$. Thus $Q/L\le4/3$, the exceptional increment is at most $8L$, and the two diagonal Gram bounds above $s$, in units of $L$, are $1/12+8/3+8$ and $42/5$. The cross norm squared in units of $L^2$ is at most $2(4/3)(1/12+42/5)+16$. The two-by-two determinant test gives $\|V\|^2\le s+16L$.

Take a sample of size $m_0=\lfloor4L^2-b(s+1)\rfloor$ if it exists. All its ridges avoid the marked coordinates. On its supporting coordinates the tested trace is at most $Z-b/4$. Moreover $\|PA\|_F^2\le m_0/4$. Since $L^2\ge Z(s+16L)+1$, we have $(Z-b/4)(s+16L)\le m_0/4$. Hence $\|P(V+A)\|_F\le\sqrt{m_0}$, contradicting the strict income of every sampled facet. The sample size is positive. This proves (1).

Now decompose the actual exterior using the marked books, the finite extracted groups and the final group. Keep the raw factors for tops and the last group and the clipped factors for books. Their combined Laplacian $H$ satisfies
$$
 E=H+\sum_i d_iw_iw_i^*,\qquad H\preceq p O .
$$
One may take $p=s+19L$, or $p=s+16L$ if $s+1\ge3L$. For the former, $Q/L\le4/3+1/4$ and even the loose exceptional increment $4\sqrt8 L$ suffices in the two-by-two test. For the latter, (1) gives $Q\le4L/3$ and exceptional increment at most $8L$, exactly the constants of the sample estimate.

The head Gram has norm at most $p/(s-1)$ by testing the clipped Gram on its constant directions. There is also the bound $1+(3Q+\sqrt{bM})/(s-1)$. To see it, normalize both book sums. The regular cross entries summed between two books contribute at most $2/(s-1)$ per pair. A later book contributes one possible exceptional earlier page. Its contribution is at most $1/(s-1)$ when the earlier size is at least the later size. Both the marked sequence and the finite sequence have this property internally. In the mixed block the squared entry is at most $d_l/[d_i(s-1)^2]$ for marked earlier book $i$ and finite later book $l$. Its Frobenius norm is at most $\sqrt{bM}/(s-1)$. The symmetric off-diagonal matrix with just this mixed block has the same norm as the block. When $s+1\ge3L$, use $Q\le4L/3$ here as well. These estimates supply the bound $\Omega$ on the head Gram used below.

## Selling a book against the cone price

The signed incidence estimate of MAMA-69 gives $\|C_0 b_f\|^2=a_f(s+1-a_f)$, with $a_f$ the number of incident cone contacts. For a book the private part after removing its shared output rows has squared operator norm at most $s^2/4$. In MAMA-69's proof the two shared-row error norms are at most $\sqrt{s/h}$ and $s/h$. The clipped head column is separate from the contrast columns, so its squared norm adds at most $(s-1)/h$. Consequently for $h\ge s$ the per-book squared Frobenius bound on any tested subprojection is the smaller of $(s+1)^2d_i/(4h^2)$ and $(\sqrt{j}\,s/(2h)+2)^2+1$. [Signed transport proof, §3](/tmp/lew-mama69-sub1-asymptotic/MAMA69_SUB1_ASYMPTOTIC_REPORT.md)

Splitting $H^{1/2}P$ at $R$ and completing a square multiplies the squared transport cost by $h/(h-p)$ after the defect is subtracted. This argument works on any subprojection. Write $U$ for an upper bound on the per-book cost in energy units, and $0<\Gamma<1$ for an upper bound on $(s+1)^2/[4h(h-p)]$. The nonbook cost is at most $\Gamma$ times its count. Let $b_i=\|Pw_i\|^2, \beta=1-\Gamma$. Remove from $P$ the subspace spanned by $Pw_i$ for the $N$ heads with $b_i>\beta$, with projection $P_D$. On its orthogonal complement the book cost is at most $\min(\Gamma d_i,U)$. The book count less its spike costs $(1-b_i)d_i$. Low heads are paid. Writing $b_*=\sum_{\rm high} b_i$, the total outstanding book cost is at most $U(b_*-\beta N)/\Gamma\le U b_*$. This follows by maximizing $\min(\Gamma d,U)-(1-b_i)d$ at $d=U/\Gamma$ for a high head. Also $b_*\le\Omega z_D, z_D=\operatorname{tr}P_D O\le z$, because the heads lie in the exterior and $P_Dw_i=Pw_i$ for the high heads.

The clipped contribution on the removed directions, less their defect, is at most
$$
 -(h-p)z_D+2\sqrt{h z_D N}.
$$
Indeed $\|OR\|\le1/\sqrt h$. Since $N\le b_*/\beta$, the square-root term is at most $2\sqrt{h\Omega/\beta}\,z_D$. If there are no high heads the whole induction left side is already nonpositive.

A more accurate charge follows from $\|ORO\|\le1/h$. In fact $R=Uf(U^*U)U^*$ in cone-column notation, with $0\le f\le1/h$ and $OU$ isometric. For a unit direction of exterior squared length $b$, the exterior length after $R$ is at most $\sqrt b/h+\sqrt{1-b}/\sqrt h$. Squaring the positive part of the defect and summing shows that the clipped contribution is at most
$$
 -(h-p-2)z_D+2\sqrt{h z_D(N-z_D)}.
$$
Young's inequality with energy parameter $e>0$ bounds the last term by $e z_D+(h/e)(N-z_D)$. Take $e=h\Gamma/(U\beta)$ and combine with the outstanding cost above. The result is at most
$$
 z_D\left[\left(1+\frac{\Omega-1}{\Gamma}\right)U-(h-p)+2+\frac{h\Gamma}{U\beta}\right].
$$
Alternatively retain the integer $N$ in Young's inequality. After division by $t$, if the coefficients of the debits on $z_D,N$ are nonnegative, the remaining expression is bounded by $A\min(N,\Omega Z)-B' N$ with $B'\ge0$, or zero if $A<0$. The maximum over integer $N\ge0$ occurs at zero, $\lfloor\Omega Z\rfloor$ or $\lceil\Omega Z\rceil$. The code tests these alternatives with explicit rational $e/t$. This keeps the unused portion of the last head when the trace bound is fractional.

## Coverage of every supporting index

The two programs use rational interval bounds on whole rectangles of the variables $y=s/t$ and $v=(n-1)_+/t$. The actual rank coordinate is $X=j/t$. On an order interval $[y_l,y_h]$ use $w=\min(1/T,(1-\theta y_l)/D)$ as an upper bound on $1/t$, omitting the second term for zero shift. The active range has $a/2\le y\le1$. Independently of the price, $\operatorname{tr}PE-m\le5(s+24)$. Thus the curvature term alone suffices unless
$$
 X\le v+2w+\sqrt{10(y_h+24w)w/\kappa}.
$$
For an interval $[l,r']$ in $v$, bound $X$ also by $2y_h$ and 2. Write $x_+$ for the minimum of the three upper bounds. If $r'<a$, the rank part of $B/t$ is at least $t[q(a)-q(b)-(a-b)u(b)]$, $b=\min(a,r'+2w)$. This follows by integrating the increasing ordinates beyond the upper supporting increment. It gives a second exact way to pay widely separated ranks.

On the remaining rectangles let $\bar u=q(\max(a,l))/\max(a,l)$. A valid cap for $z$ is $Z=\min(5,x_+/y_l+(1+24w/y_l)x_+/(\bar u-26w))$. It uses the increasing function $q(x)/x$. Substitute this $Z$ into the exterior lemma, bounding $L/t$ by
$$
 \max\left(12w,(8Z+1)w+\sqrt{Z(y_h+w)w+64(Zw)^2}\right).
$$
Use the smaller roof whenever $y_l\ge3L/t$ is certified. The supporting increment gives $h/t\ge y+u(l)-2w$ and $h/t\le y_h+2+w$. Denote the lower ordinate by $u_-=u(l)-2w$, the upper bound on $(p-s)/t$ by $\delta$, and $g_-=u_--\delta$. The code checks positive denominators. One may take
$$
 \Gamma=\frac{(y_h+w)^2}{4(y_h+u_-)g_-},\quad
 \frac{U(X)}t=\frac{y_h^2X/[4(y_h+u_-)]+\sqrt w\,y_h(1+X)+5w(y_h+u_-)}{g_-}.
$$
Here $U(X)$ is an affine upper bound on the signed book cost, using $2\sqrt X\le1+X$. The functions of $y$ in these upper bounds increase over the tested interval.

For $x_0=\min(2,2y_h,r')$ the code evaluates the slot cost at $x_0$. If $X>x_0$, the increment is at most its slope times $(d+1)/t$. For a normalized slope $b$ after multiplying by the relevant head weight, the extra cost per unit of tested trace, after rank credit, is at most
$$
 w\left[b+\frac5{2\kappa}(b+\kappa/10)^2\right].
$$
Complete the square in $b(d+1)-\kappa d(d-1)/10$, using tested trace at most 5. In the sharper Young bound use the affine slot's value at $X\ge\max(a,l)$ to bound the reciprocal cost. In the integer-head check, the Lipschitz bound for the outstanding cost is $b_*$ times the slot increment, since $(b_*-\beta N)/\Gamma\le b_*$.

For order credit, $n/w'\in[v,v+4/t]$ for $w'\in[t(s-1),t]$. The minimum of the piecewise-affine $C$ over $[l,r'+4w]$ is attained at an endpoint or a knot. Multiply that minimum by $1-w$, or use zero when the interval extends past 2. Multiply this by $\theta$ when the order step is guaranteed to grow by at least $\theta$, and use zero otherwise. In particular $D=T$ guarantees growth on every step. This supplies the order credit in each rectangle. Multiplying positive denominators, squaring positive sides, and rounding square roots upwards gives the tests in the verifiers. Every possible apex, book size and supporting index is included by the analytic bounds above.

## Finite rounding and exact replay

For a divisor $m=1$ or $2$, take a residue $i=s\bmod m$. Since the target on $K$ is integral, $\lceil ct(s)\rceil\le\lfloor s/m\rfloor$ is equivalent to $mct(s)\le s-i$. In this residue it holds for every
$$
s\ge \max\left\{mcT+i,\ \frac{mcD+i}{1-mc\theta},\ \frac{i}{1-mc}\right\}.
$$
The programs take the first integer of the correct residue at or above this boundary, subtract $m$ to identify the last excluded integer of that residue, and convert order back to dimension. These are the exact rounding thresholds for the displayed finite profiles. The true $K(r)$ could satisfy either inequality earlier.

Run $\texttt{./replay.sh}$ in this directory with Python 3, a C++17 compiler, pkg-config and GMP's C++ development library. Python checks polynomial minima with rational coefficients. C++ reconstructs each quadratic from endpoint and midpoint values and checks its discriminant. They use different integer square-root rounding lattices, and C++ bisects every Python rank subinterval. Both also check the exceptional signs, clique intersections, two-neighbor property and nonadjacent codegrees across 1,619 clique memberships of orders two through six. The interval computations certify the scalar inequalities used in the proof. The arbitrary-order spectral and counting arguments are given above. [Python verifier](verify.py) · [C++17 verifier](verify.cpp) · [Replay script](replay.sh)

The final Python run, C++17 run with nonrecovering undefined-behavior checks, and byte comparison each exited **0**. The two 184-byte outputs had SHA-256 **f97cbdab2c9dc1a7d0fbaaa00d03e663f3db069255b8f2adf680869e57b10e92**.

~~~text
signed clique memberships 1619
seeded uniform face-payment barrier > 399/1000
limsup K(r)/(r+1) <= 3047601067/6986940000
K(r) <= (r+1)/2 for r >= 980733
K(r) <= (r+1)/1 for r >= 21790
~~~

As a negative control, halving the half profile's $T$ and $D$ to 102500 on a temporary copy made both verifiers reject the per-face price and exit 1. The supplied MAMA-69 replay also reproduced its original 279-byte output and SHA-256 **ad5089594aa5cba7431826e4f28986cb179f369acf2c5ddd3824ef0421544054**.
