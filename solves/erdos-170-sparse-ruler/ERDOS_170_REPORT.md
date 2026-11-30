# An all-span upper bound for restricted sparse rulers

Let \(F(N)\) be the least number of marks in a subset of \(\{0,\ldots,N\}\) measuring every integer distance from 0 through \(N\). The main theorem is the asymptotic upper bound
\[
 \limsup_{N\to\infty}\frac{F(N)^2}{N}
 \le C=\frac{149366098869817523990409}{51200000000000000000000}
 =2.917306618551123\ldots.
\]
Since \(C<291731/100000<73/25\), we have \(100000F(N)^2\le291731N\) for all sufficiently large integer spans \(N\). The exact extremal constant remains open.

The sub-3 density comes from the random finite-field construction and its asymptotic transfer in Sections 2–3. Section 3 folds cyclic coordinates using synchronized carries. Section 4 lifts the resulting templates to every sufficiently large integer span using cyclic digits, a carry correction and endpoint patches. Direct difference checks at 54 concrete spans verify coverage by the Section 4 lift. The smallest observed \(|A_N|^2/N\) on these spans is 4, attained at \(N=1\). The density estimate relies on the existence of increasingly large templates.

The construction uses the parabolic baseline, subspace labels and cyclic folding of the November preprints. The new numerical input is an asymmetric baseline with \(a=161/128,\ R=225/64\) and a piecewise affine partner density. Eriksson's \(M=120\) certificate gives \(2.91956816\ldots\), and his preprint also reports \(2.91816333\ldots\) for \(M=240\). The proof below includes the labeling, folding and transfer arguments to make the applicability to the new density auditable. [Anonymous, sections 2–3](https://airr.science/papers/ARR-2026-0M01J8552W9GAR5R/versions/v1/) · [Eriksson, Theorem 2 and propositions](https://airr.science/papers/ARR-2026-2HF5FA61MH8CQVM7/versions/v1/)

## 1. A finite certificate on a continuous interval

Write \(M=256,\ J=322,\ H=2J+M=900,\ a=J/M,\ R=H/M,\ S=10^9\). Use the 902 knot integers in `weights.txt`, divided by \(S\), to define \(f\) on \([0,R)\). Interpolate linearly in each mesh cell. There are two successive knots at \(a\), one on each side of the jump. Use the right value there and extend by zero outside the domain. Set \(c=544768043/S\) and
\[
 K=c+\int_0^R f=\frac{325437316041}{256000000000}.
\]
Write \(I=[a,R)\). The certificate establishes, for every \(0\le x<R\),
\[
 W(x)= f(x)+c\,1_I(x)+\int_0^R f(t)\{1_I(t+x)+1_I(t-x)\}\,dt
 \ \ge\ 1+\lambda,\qquad \lambda=\frac{2617}{512000000000}.
\]

**Verification.** Let \(P(s)=\int_{-\infty}^s f\). The integral in \(W\) is \(P(R-x)-P(a-x)+P(R+x)-P(a+x)\). Each argument crosses a knot only at a mesh point. Thus \(W\) is quadratic or lower on each open cell. Take both one-sided endpoints in that cell's polynomial. Its Bernstein coefficients on the unit cell are \(W_0,\ 2W_{1/2}-(W_0+W_1)/2,\ W_1\). The basis functions \((1-u)^2,2u(1-u),u^2\) are nonnegative and sum to one. The smallest of the 2,700 coefficients multiplied by \(16MS\) is **4,096,000,020,936**, against a threshold of **4,096,000,000,000**. This proves the inequality through the jump as well. A second calculation reads the two continuous knot runs separately and sums half-cell trapezoids whose translated heights lie on the arc. On each cell it checks all three Bernstein coefficients against the first calculation and minimizes the quadratic over both endpoints and any interior vertex. Its smallest witness surplus is 78055007/13686272000000000. Trapezoidal integration gives \(\int f=185976697033/256000000000\). Consequently
\[
 C=\frac{(1+R-a+K)^2}{2R}.
\]

The discovery LP minimizes \(c+\int f\) subject to the Bernstein inequalities and nonnegative knots. A simplex search over the mesh and the arc start produced the stored certificate. Only primal feasibility and the cost enter the proof.

## 2. A labeled near-cover with this cost

Here \([n]=\{0,\ldots,n-1\}\). Let \(q\) tend to infinity through primes and take a prime \(q^8<p<2q^8\) by Bertrand's postulate. Set \(k=\lceil p/M\rceil,\ P_0=Mk,\ n=Hk,\ s=Jk,\ \ell=\lfloor\sqrt p\rfloor\). In \([n]\times\mathbb F_p\) use baseline marks
\[
 B=(\{0\}\times\mathbb F_p)\ \cup\ \{(j,j^2):s\le j<n\}.
\]
A target \((d,\alpha)\) is interior when \(\ell\le d\le n-\ell\) and \(p\nmid d\). The omitted fraction among the \(np\) targets is \(O(\ell/n+1/p)\).

**Two baseline marks.** If \(d\ge s\), subtract the appropriate zero-height mark from \((d,d^2)\). If \(d<s\), there are \(n-s-d\ge Mk\ge p\) consecutive choices of \(j\) with both \(j\) and \(j-d\) on the arc. The difference \(2jd-d^2\) takes all values modulo \(p\). The two marks have distinct heights.

**Partner mass.** Give each candidate \(y=(u,z)\) weight
\[
 f(u/P_0)+(cp/\ell)\,1_{[0,\ell)}(u).
\]
The total weight \(T=p^2 K+O(p)\), since \(P_0=p+O(1)\). For each interior target let \(E\) be the positions \(y\) with \(b-y=(d,\alpha)\) or \(y-b=(d,\alpha)\) for some baseline \(b\). Uniformly in the interior target, its total weight is at least \(pW(d/P_0)-O(1)\). Here is the count.

- The zero fiber exposes all \(p\) positions at height \(d\), contributing ordinary weight \(pf(d/P_0)\).
- The two arc orientations expose one position at each \(u\) with \(u+d\) or \(u-d\) on the arc, respectively. Their ordinary weights sum to \(P_0\) times the two integrals in \(W(d/P_0)\), up to \(O(1)\). For a fixed bounded-variation function, the left-grid sum on any subinterval differs from the scaled integral by at most its total variation plus two endpoint suprema. This bound is uniform in the two moving intervals. Using \(P_0\ge p\) gives the claimed lower estimate.
- In the two arc lists a repeated position satisfies \(4ud=2\alpha\bmod p\). There are \(O(1)\) such heights since \(p\nmid d\) and \(n/p\) is bounded. The zero-fiber list intersects each arc list in at most one position at height \(d\). Removing ordinary-weight duplicates costs \(O(1)\).
- If \(d\ge s\), for every \(0\le u<\ell\) the point at height \(u+d\) belongs to the arc. Thus the extra weight, counted once at a witnessed position per height, contributes \(cp\). This uses \(d\le n-\ell\).

**Uniform constants for sampling.** From the knots, \(\sup f=455232024/S<1\). The total variation of the zero extension is \(1545117606/S<2\), obtained by summing absolute successive knot differences (including the jump) and both exterior jumps to zero. On any union of consecutive grid cells the scaled left-sum error is at most 2, by summing the oscillations of the cells. The arc cutoffs and their translates here are grid aligned. Since \(0\le P_0-p\le255\) and \(\int f<1\), the total sampling weight satisfies
\[
 T\le p(P_0\textstyle\int f+2)+cp^2\le Kp^2+257p.
\]
Take \(p\ge2048\), so \(n=R P_0<4p\). The two arc sums lose at most 4 in total to integration error. Their overlap congruence has at most four solutions in \([n]\), and the zero fiber accounts for at most two further duplicates. Each ordinary duplicate costs at most 1. The extra atom weight was counted only once per height, hence the exposed weight is at least \(p(1+\lambda)-10\).

**One sample for all interior targets.** Draw \(L=\lceil Kpq\rceil\) positions independently with probabilities proportional to weight. For each fixed target, keep a draw when it witnesses an unused baseline and assign one such baseline. Before \(q+1\) successes, at most \(q\) baselines have been used. Each can exclude at most two positions of weight at most \(1+p/\ell\), since \(c<1\). Set \(\epsilon=\lambda/2=2617/1024000000000\). Take \(q\) sufficiently large that
\[
 \frac{10+2q}{p}+\frac{2q}{\ell}+\frac{257(1+\epsilon)}{Kp}\le\epsilon .
\]
This holds uniformly for \(q^8<p<2q^8\), since \(\ell\ge q^4\). Subtracting the excluded weight and using the displayed inequality gives
\[
 p(1+\lambda)-10-2q(1+p/\ell)
 \ \ge\ (1+\epsilon)(p+257/K).
\]
Dividing by the upper bound on \(T\) gives conditional success probability at least \(\rho=(1+\epsilon)/(Kp)\).

For this target, use a fresh uniform variable per trial to decide success at its conditional probability, then sample the position conditional on that outcome. Until the stopping count, every uniform variable at most \(\rho\) gives a success. Thus failure implies \(X\le q\) for the comparison count \(X\sim{\rm Bin}(L,\rho)\). Its mean satisfies \(\mu=L\rho\ge(1+\epsilon)q\). With \(\delta=\epsilon/(1+\epsilon)\) we have \(q\le(1-\delta)\mu\), so the multiplicative Chernoff bound gives
\[
 \Pr(X\le q)\le \exp(-\delta^2\mu/2)
 \le \exp\!\left(-\frac{\epsilon^2 q}{2(1+\epsilon)}\right).
\]
There are at most \(np<4p^2<16q^{16}\) targets. The union bound gives failure probability at most
\[
 16q^{16}\exp\!\left(-\frac{\epsilon^2 q}{2(1+\epsilon)}\right)<1
 \quad\text{once}\quad
 \frac{\epsilon^2 q}{2(1+\epsilon)}>\log 16+16\log q .
\]
The coefficient of \(q\) is fixed and positive, so all sufficiently large primes \(q\) qualify. No independence across targets is needed. One sample therefore works simultaneously. Each target gets a matching of \(q+1\) pairs in \(B\times[L]\). A baseline and a draw index determine the positively oriented target uniquely, hence different matchings share no edge. Repeated positions in distinct draws cause no problem because draw indices are the right-hand vertices.

### The simultaneous subspace construction

For completeness, here is a proof of the hyperplane-cover lemma used in the preprints. Given the finite nonempty collection of edge-disjoint matchings just obtained, there is an \(\mathbb F_q\)-space \(V\) of dimension \(2h\), with \(h\)-spaces \(P_b\) and \((h-1)\)-spaces \(U_y\), such that distinct baselines span \(V\) in pairs and \(\bigcup_{(b,y)\in D}(P_b+U_y)=V\) for each matching \(D\).

Use one coordinate plane per matching, indexed by \(i\). Choose a finite extension \(K_0/\mathbb F_q\) large enough for more than \(|B|+1\) slopes, and \(\beta\in K_0\setminus\mathbb F_q\). In \(K_0^2\) the plane
\[
 \Pi=\{(x+\beta z,z):x,z\in\mathbb F_q\}
\]
has \(q+1\) distinct, finite \(K_0\)-slopes on its \(\mathbb F_q\)-lines. Indeed proportional images are proportional before the invertible coordinate change, and two vectors over \(\mathbb F_q\) that are proportional over \(K_0\) are already proportional over \(\mathbb F_q\). In slot \(i\) assign these slopes bijectively to the \(q+1\) matched baselines. Assign all other baselines unused and mutually distinct slopes. Call them \(s_{bi}\).

Take a further finite extension \(E/K_0\) with a generator \(\gamma\) of degree greater than \(|B|+1\). With \(m\) slots, work in the dual space \(W=(E^2)^m\) over \(\mathbb F_q\), with \(h=m[E:\mathbb F_q]\). The baseline subspace \(D_b\subset W\) is the direct sum of the slope graphs \(z_i=s_{bi}x_i\). These \(h\)-spaces intersect pairwise only at zero.

For each partner \(y\) and slot \(i\), take \(t_i\) equal to the assigned slope of its partner baseline in that matching, or an unused slope if unmatched. In the first case let \((u_i,t_i u_i)\) generate the assigned \(\mathbb F_q\)-line of \(\Pi\), and in the second set \(u_i=1\). For the distinct nonzero differences \(v=s_{bi}-t_i\), choose an \(\mathbb F_q\)-linear functional \(f_i:E\to\mathbb F_q\) taking 1 to 1 and every \(\gamma/(\gamma-v)\) to zero. To see existence, the rational functions \(1,X/(X-v)\) are linearly independent over \(K_0\), by their distinct poles with nonzero residues. Clearing denominators gives a polynomial of degree at most \(|B|\), so evaluation at \(\gamma\) preserves independence. Extend the prescribed functional from their span.

Define \(D'_y\) by freely choosing all \(x_i\in E\) and one shared \(e\in\mathbb F_q\), and setting
\[
 z_i=t_i x_i+\gamma\bigl(x_i-u_i f_i(x_i/u_i)+e u_i\bigr).
\]
This is an \((h+1)\)-space since the parametrization is injective. For a matched edge \((b,y)\) in slot \(i\), restricting to \(D_b\) there forces \(e=0\) by applying \(f_i\) after division by \(\gamma u_i\). It also forces \(x_i/u_i\in\mathbb F_q\). In every other slot \(j\), edge-disjointness gives \(v=s_{bj}-t_j\ne0\). There \(x_j/u_j=[\gamma/(\gamma-v)]f_j(x_j/u_j)\), so applying \(f_j\) forces \(x_j=0\). Therefore \(D_b\cap D'_y\) is exactly the designated line in slot \(i\).

Take \(V=W^*\), \(P_b=D_b^\perp\), \(U_y=(D'_y)^\perp\). Pairwise trivial intersection of the baseline dual spaces gives the first assertion. For a matching, the intersections for its edges exhaust the lines of a two-dimensional plane. Every functional on that plane annihilates a line, proving the union assertion by \((D_b\cap D'_y)^\perp=P_b+U_y\).

**Apply the labels.** Attach all of \(P_b\) to baseline \(b\) at parity 0 and all of \(U_y\) to draw index \(y\) at parity 1. The group coordinate is now \(G=\mathbb F_p\times\mathbb Z/2\times V\). For every interior \(d,\alpha\), the baseline pair supplies all even labels, and the matching supplies all odd labels. Reversing the order of an edge preserves its subspace sum. The exceptional fraction is \(o(1)\). The normalized size of the labeled set is bounded by
\[
 \frac{(p+n-s)q^h+Lq^{h-1}}{\sqrt{2npq^{2h}}}
   =\sqrt C+o(1).
\]

## 3. Removing cyclic coordinates

We give the carry argument because passing from a cyclic difference to an integer difference affects the high digit.

**Cyclic digits.** For any prime \(u\), put \(b=u(u-1)\). There is an explicit cyclic difference basis \(D\subset[0,b)\) with \(|D|/\sqrt b\to1\). Use CRT coordinates \((i\bmod(u-1),z\bmod u)\). Start with \((i,g^i)\) for a primitive root \(g\). For a difference \((j,w)\) with both coordinates nonzero, solve \(g^i=w/(g^j-1)\). Complete each axis by a cyclic basis of size \(O(\sqrt u)\). In modulus \(l\), with \(v=\lceil\sqrt l\rceil\), take \(0,\ldots,v-1\) and the multiples of \(v\) up to \(\lceil l/v\rceil v\), reduced modulo \(l\). Rounding a desired residue up to the next multiple supplies its representation. This is the digit set implemented in `cyclic_digits`.

**One fold.** Suppose a set in \([n]\times G'\times\mathbb Z/g\), \(g\ge2\), measures all but a fraction \(\delta\) of the \(n|G'|g\) target differences, using exact nonnegative height differences. Its normalized size is its cardinality divided by \(\sqrt{n|G'|g}\). For any \(\eta>0\) one can remove \(\mathbb Z/g\), increase \(n\) by a factor at least 2, multiply normalized size by at most \(1+\eta\), and increase the exceptional fraction by at most \(\eta+1/n\).

For \(0<\eta<1\) take \(k_1=\lceil\log(1/\eta)/\log(16/15)\rceil\) (a smaller \(\eta\) suffices for larger tolerances), then \(b=u(u-1)\) large enough that \((|D|/\sqrt b)^{k_1}\le1+\eta\). Rotate \(D\) by a common translate modulo \(b\). For each \(1\le r<\lfloor b/4\rfloor\), fix cyclic witnesses for \(r,r+1\). Under uniform rotation their least representatives have the required **positive** integer differences simultaneously with probability at least \(1-(2r+1)/b\ge1/2\). The two wrap events have probabilities \(r/b\) and \((r+1)/b\), so their sum bounds the failure probability. The expected number of good digits is at least \((\lfloor b/4\rfloor-1)/2\ge b/16\) for \(b\ge16\). Hence one rotation has at least \(b/16\) such digits \(r\) for large \(b\). For each residue preferentially choose a positive witness if one exists, using equal digits for zero.

Put \(B_0=b^{k_1}\). Let \(Y\) be all \(k_1\)-digit words with digits in the rotated \(D\), interpreted in base \(b\). Replace each mark \((x,\alpha,z)\) by the heights \(xgB_0+gy+z\), \(y\in Y\), retaining \(\alpha\), with \(0\le z<g\). The new height count is \(n'=ngB_0\). To measure \(jgB_0+gr+e\), \(0\le r<B_0,\ 0\le e<g\), the low label difference is \(e-c_0g\) with \(c_0=0\) or 1. On digit \(r_i\) of \(r\), realize
\[
 y_i-y_i'=r_i+c_i-bc_{i+1},\qquad c_{i+1}\in\{0,1\}.
\]
Use the chosen witness, with equal digits and outgoing carry 1 if \(r_i+c_i=b\). At any of the designated good digits the outgoing carry is 0 for *both* incoming carries. If \(r\) contains such a digit, the final carry \(C_r\) is independent of \(c_0\). At most a fraction \((15/16)^{k_1}\) of words lack one.

For each good \(r\), request the old target \((j+C_r,\alpha,e\bmod g)\). Its witnesses determine \(c_0\), after which the digit choices telescope to exactly the new distance. For fixed \(r\) the request map on in-range heights is injective, so old exceptions cost at most fraction \(\delta\). Overflow costs at most \(1/n\). The size multiplier is at most \((|D|/\sqrt b)^{k_1}\). This proves the fold estimate.

There are \(L_0=2h+2\) cyclic coordinates to fold. Choose \(\eta=1/(q(L_0+1))\) at every step. Since heights at least double, the accumulated size factor is at most \((1+\eta)^{L_0}\le e^{L_0\eta}\le e^{1/q}\), while the additive losses sum to at most \(L_0\eta+\sum_{j=0}^{L_0-1}2^{-j}/n\le1/q+2/n\). Thus for arbitrarily large \(t\) there exist ordinary templates \(B\subset[0,t)\) with
\[
 |B|/\sqrt t\le\sqrt C+o(1),\qquad
 h_t/t=o(1),\qquad h_t=|[0,t)\setminus(B-B)|.
\]
Adding 0 and \(t-1\) costs at most two marks. These templates establish the size bound for the explicit algorithm below. Constructing their large extension fields is unnecessary for running it.

## 4. Deterministic lift to every span

For a requested span \(N\) enumerate widths \(t\le\lfloor\log_2(N+1)\rfloor\), starting at 2 when \(N\ge3\), otherwise at 1. For each width use the largest prime \(p\) with \(t v\le N+1,\ v=p(p-1)\), skipping infeasible widths. Enumerate the masks \(B\subset[0,t)\) containing both endpoints, in increasing integer-mask order. Form a product with the cyclic digits \(D_p\) above, using marks \(jv+x\) for \(j\in B,\ x\in D_p\).

For \(0\le j<t-1\), an ordinary band \([jv,(j+1)v-1]\) is good if both \(j\) and \(j+1\) occur in \(B-B\). For \(t>1\) skip masks with no good ordinary band. Together with the final interval \([(t-1)v,N]\), the remaining bad ordinary bands form the patch list. Write \(b_0\) for the number of bad ordinary bands, \(W\) for the total number of integers in the patch list, and \(l=\lceil\sqrt W\rceil\).

**Finite covering argument for all \(N\).** In a good band, write \(d=jv+r\), \(0\le r<v\). A cyclic witness has integer difference \(r-cv,\ c\in\{0,1\}\). Choose a coarse witness for \(j+c\). Their product difference is \((j+c)v+r-cv=d\). Product marks are between zero and \(tv-1\le N\). Add the shared lower marks \([0,l-1]\). Divide each patch interval into consecutive cells of at most \(l\) integers, and add the last integer of every cell. In a cell \([b,b+s-1]\), \(d=b+i\) is the difference \((b+s-1)-(s-1-i)\). Both marks lie in \([0,N]\), since \(s\le l\) and \(W\le N+1\). This includes the terminal distance and zero. These two carry identities, the cell identity and the exhaustive band cases are the universal coverage certificate in the verifier.

For this candidate an upper bound on its cardinality is
\[
 T_N(t,B)=|B|\,|D_p|+2\lceil\sqrt W\rceil+b_0+1.
\]
Indeed there are \(b_0+1\) patch intervals, with at most \(W/l+b_0+1\) cells in total. Use the first candidate of least score, iterating widths in increasing order. There is always a candidate from \(t=2,\ B=\{0,1\}\) for \(N\ge3\), or \(t=1\) for \(N=1,2\). Call the resulting ruler \(A'_N\). This is a bounded search over short masks, at most \(2(N+1)\) masks across all widths. It uses neither an oracle for \(F\) nor a threshold for when a probabilistic construction starts working.

**The bound through every integer span.** Fix any eligible template \((t,B)\). For all sufficiently large \(N\) it participates. By the prime number theorem the prime in the construction satisfies \(p\sim\sqrt{N/t}\). Then \(v/N\to1/t,\ |D_p|/\sqrt N\to1/\sqrt t\), and the terminal patch width divided by \(N\) tends to \(1/t\). Every missing coarse distance spoils at most two ordinary bands, so \(b_0\le2h_t\). Minimizing the score gives
\[
 \limsup_{N\to\infty}|A'_N|/\sqrt N
 \le |B|/\sqrt t +2\sqrt{(2h_t+1)/t}.
\]
Apply this inequality in succession to the fixed templates from Section 3. For large \(t\) they have a good band because \(h_t/t\to0\). Sending their widths to infinity gives the upper bound \(\sqrt C\). The order of the two limits avoids a uniform prime-gap assumption.

Since \(F(N)\le |A'_N|\), squaring gives the claimed limsup bound.

**Optional cardinality padding.** The verifier adds the least unused integers in \([0,N]\) until the cardinality is at least \(\lfloor\sqrt{CN}\rfloor\), giving \(A_N\). There are enough positions since \(CN<(N+1)^2\) for \(N\ge1\). The resulting cardinality is the maximum of \(|A'_N|\) and that floor. The preceding upper bound and the matching lower bound from the floor give the padded ratio \(|A_N|^2/N\) the asymptotic limit \(C\). The eventual inequality follows by the strict rational comparison \(C<291731/100000<73/25\). No effective onset for the eventual inequality is asserted.

## Reproduction and scope

Run `python3 -I -S verify_erdos_170.py` from this directory. The checker recomputes the piecewise integrals, all Bernstein coefficients, the squared cost and the generic covering identities, then tests actual difference sets. Run `python3 -I -S verify_erdos_170.py --mutate` to delete the interior mark 1 at span 997 and obtain exit 1. The independent pair enumeration reports its first uncovered distance.

`Challenge/Basic.lean` compiles cleanly under Lean 4.36.0 (zero `sorry`, zero `native_decide`). Two theorems use `decide` to check the exact comparisons \(C<291731/100000\) and \(291731/100000<73/25\). `FamilyStatement` is a standalone target proposition. Its completeness and convergence clauses, and the asymptotic upper bound for \(F(N)\), receive their proofs in the report.

The macOS discovery search can be replayed with the following commands. Other BLAS implementations can produce different rounded LP vertices. The saved integer certificate fixes the theorem independently of this choice.

~~~sh
c++ -O3 -std=c++17 -Wno-deprecated-declarations search_weights.cpp -framework Accelerate -o ./search170
VECLIB_MAXIMUM_THREADS=1 ./search170 256 322 > search170-weights.txt
cmp weights.txt search170-weights.txt
~~~
