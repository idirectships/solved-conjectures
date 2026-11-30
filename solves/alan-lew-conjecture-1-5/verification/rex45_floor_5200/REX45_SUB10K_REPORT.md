# REX-45 · Lew’s inequality from rank 5,200 in every dimension

**[SUB-PORTION ONLY]** Put \(C=c+1=n-r\), \(d=r+1\), and \(B_i=i(i-1)/2\). For every \(r\ge2\), every feasible positive rank \(k\), and real facet weights in \([0,1]\), the following holds if **either \(k\ge5200\) or \(k^2\ge1369C\)**.

\[
 S_k\!\left(\sum_F w_F b_F b_F^T\right)\le\sum_F w_F+rk+B_k .
\]

The unrestricted floor improves from 96,000 to 5,200, a factor of \(240/13\). The square-root coefficient improves from 58 to **37**. There is also an intervening all-dimension result of 8,300 in REX-43. This proof extends its overlapping-subfamily argument and uses that result for the infinite continuation. The new unrestricted band is **5,200–8,299 inclusive**. The conjecture at the remaining ranks, a uniform floor of 2,000 or 500, and coefficients 25 or 15 remain unproved here. [Lew, Conjecture 1.5](https://arxiv.org/html/2508.04209v1#S1) · [Kothari–Tudose, Theorem 3.1](https://arxiv.org/html/2606.12197v1#S3) · [REX-42](../lew-rex42-crush-k-floor/REX42_CRUSH_K_FLOOR_REPORT.md) · [REX-43](../lew-rex43-crush-2p29-floor/REX43_CRUSH_2P29_REPORT.md)

## 1. The obstruction in REX-42

The endpoint 96,000 is a sufficient startup chosen for a band computation. The unchanged REX-42 scalar bounds certify **95,999 by itself**, using 33 accepted miss bins and 42,249 exterior rectangles on successful cuts. At **95,000**, a singleton-rank replay reaches the following bin after ten miss subdivisions. The entries are exact integers in units of \(10^{-9}\).

| Left miss bound | Right miss bound | Purchase cost \(E\) | Forced internal edge mass | Forced density ratio |
|---:|---:|---:|---:|---:|
| 62,739,688 | 63,222,301 | 320,980,869 | 108,315,240 | 224,028,373 |

The purchase cost less the lower missed mass is **258,241,181**. It gives the original exterior test too little forced graph margin. All ten of the original book thresholds fail to certify this bin within the original rectangle-depth limit. The graph prefix theorem itself has no rank cutoff. This identifies the failed comparison in the actual search, without inferring a necessary rank threshold from a box that failed certification. [Python gate replay](rex42_gate.py) · [C++ gate replay](rex42_gate.cpp)

Two independent obstructions become visible farther down. At \(k=9999\), even feeding **zero** misses to REX-42’s purchase routine returns \(618142822/10^9\). Its lower bound on the pencil size then vanishes. In the zero-miss limit the exterior test starts with \(P_{\max}=1\) for every threshold on its grid. Its initial \(\tau\) exceeds \(0.99H\) even at the largest \(H=0.69\). At \(k=2000\), the term \((100+6/\xi)/k=1600/k\) alone already exceeds \(0.99(0.69)\). The old routine also charges a mixed-block operator term in a maximization over tail occupation even when the supplied tail bound is zero. These are losses of the majorants. At 95,999 and 96,000 the old zero-miss purchase even returns the same rounded integer, 148,005,051.

## 2. Fixed-rank induction and signed purchase

Start with \(N\) distinct unit facets, oriented boundary \(D\), and \(M=D^TD-rI\). For \(k\le N\) the desired bound in facet space is \(S_k(M)\le N+B_k\). Fix \(k\) and put \(B=(k-1)/2\). Choose a family of least size failing \(S_j(M)\le N+Bj\) at some \(j\le\min(k,N)\). Proper principal families meet this linear bound at all ranks through \(j\), and on contractions by interpolation. A book is the full family through a ridge. An optimal cover on \(p\le j\) books misses \(t<7j^2\) facets in a failure, by REX-29. Ranks one and two may be excluded by the supplied results. Write \(T=t/(kj)\), and \(z=s/j\) for the fraction of slots assigned outside the original signed cover rows. [REX-29, §§2–4](../lew-rex29-allr-lowrank-scaling/REX29_ALLR_SCALING_REPORT.md)

We use REX-43’s full-row pinching, incidence peeling, orientations, and degree purchase, with three refinements. The positive and negative retained flags each have load at most \(a\) per facet and lose at most \(b\) pages per book. The signed contribution of an edge extracted twice is corrected once. The mixed contacts directed out of the covered side have rectangular matrix \(V\). The remaining errors include contacts directed out of the tail and rare covered entries. We use the original bounds on their disjoint supports. [REX-43, §2, equations (1)–(4)](../lew-rex43-crush-2p29-floor/REX43_CRUSH_2P29_REPORT.md) · [REX-34, signed book decomposition](../lew-rex34-bootstrap-linear-wall/REX34_BOOTSTRAP_WALL_REPORT.md)

**Signed two-step paths.** Within a covered added-label group of size at most \(p\), square the signed matrix of unrepresented contacts. At adjacent endpoints, paths through the common ridge all have one sign, and paths through the common coface have the opposite sign. First separate paths on a clique whose two endpoints both lost their flag on that clique. Their absolute row sum is at most \(2(b-1)p\). Of the remaining paths each type has at most \(b\) possible centers, so their signed sum has absolute value at most \(b\). At distance two the four possible path products have two signs of each kind, and every submask has sum of absolute value at most two. Including the diagonal gives operator norm at most \(\sqrt{(3b-1)p}\) for the original signed matrix, with \(b\ge2\). In \(V^TV\) the same signs leave the diagonal and separated part bounded by \((4b-2)p\). The remaining part has squared Frobenius norm at most \(2bD_*pt\), since there are at most \(2ptD_*\) ordered paths and each residual entry has magnitude at most \(b\). Here \(D_*\) bounds the outdegree in the REX-43 orientation.

**The positive row Gram on one label.** Let \(A\) be the off-diagonal signed Gram of its retained rows on the label block. Each contributing page uses at most \(a\) rows. For a page of load \(q\), its off-diagonal matrix on those rows is \(A_F=ww^T-I_F\), so \(A_F^2=(q-2)A_F+(q-1)I_F\preceq(a-2)A_F+(a-1)I_F\). For a walk using distinct pages, fix its initial ridge \(R\) and terminal page \(F\). Such a page cannot contain \(R\), since a pair of ridges occurs on at most one page. The only possible case has \(|R\setminus F|=1\). The two candidates for a middle ridge are obtained by removing one of the two labels of \(F\setminus R\) from \(F\). For any terminal ridge distinct from both candidates the two path products are opposite, since both paths make the same first deletion from \(R\). If the terminal ridge equals a candidate, there is at most one path. Retained flags can erase paths. Consequently each terminal page contributes at most \(a\) to the absolute row sum of the different-page part. If \(n_R\) pages use \(R\), at most \(p-n_R\) such pages can contribute, counting even unused incidences in the favorable direction. Combining the symmetric row-sum bound with the same-page diagonal gives \(A^2\preceq(a-2)A+apI\). The verifier uses the slightly larger norm bound \(a-1+\sqrt{ap}\).

**A shift bound on multiple incidence.** For any \(m\) distinct equal-size spines let \(q_F\) count those in a coface of size one larger. Then
\[
   \Phi(m)=\sum_F(q_F-2)_+\le (2\sqrt2/3)m^{3/2}.
\]
Sum over the entire ambient layer. Compress a larger label to a smaller one whenever the partner of a spine is absent. The two cofaces exchanged by this shift have one common ridge. Their other ridge indicators are paired in the two lists. Shifting preserves their total load and increases the larger load or leaves it fixed. Convexity proves monotonicity of the sum. Cofaces containing both labels or neither preserve their loads. Repeat until the family is shifted.

Now the deletions from a coface giving a selected ridge form a suffix in increasing label order. Charge its excess to the deletions other than its last two labels. A selected ridge \(R=\{r_1<\cdots<r_{d'}\}\) of size \(d'\ge2\) receives at most \(g=r_{d'-1}-(d'-1)\) charges on ground labels numbered from one. Indeed the inserted label must be absent and smaller than the second largest label of \(R\). In a linear extension of componentwise order, if this ridge is number \(i\), then \(\binom{g+2}{2}\le i\). Hold the first \(d'-2\) labels fixed and replace the last two by any pair among the first \(g+2\) available labels. All resulting ridges precede or equal \(R\). Thus \(g\le\sqrt{2i}-1\). Summing is bounded by \(\int_0^m\sqrt{2x}\,dx\), since the largest discrepancy between \(\sqrt{2i}\) and the integral on its preceding unit interval occurs at \(i=1\) and is less than one.

In particular \(\sum_{q_F\ge3}q_F\le3\Phi(p)\). Corrections on suppressed cover edges incident to such loads therefore have squared norm at most \(6ap^{3/2}\). There is a second use of the bound. A facet on a purchased original spine pays all its short-row incidences from the full/short pairs already charged in \(B_j-B_s\). Among the original spines at most \(s\) remain unpurchased, since the allocation takes the largest \(j-s\) original rows, or all if fewer exist. A covered facet with no purchased original has a spine among these unpurchased ones. Its short-row surplus is bounded by excess above load two on the union of these spines and the short rows. On a tail facet, one unit plus the same excess bounds the surplus. This union has at most \(2s\) spines. Using optimality of \(t\) to cancel the one-unit tail payments gives
\[
 B_s+j(k-j)/2 < E k j+ (8/3)s^{3/2}.
\]
Here \(Ekj\) is the purchase error and a strict failure is assumed. This also covers \(s=0\). If slots have zero rows, fill the original allocation as just described and count at most \(s\) actual short rows.

## 3. The purchase certificate at reference scale \(k\)

Write \(u=1/k\), \(f=\sqrt u\). For an upper bound \(T\), the code picks \(a,b,D_*\) by REX-43’s binomial and hereditary orientation tests with \(p\le k\), \(t\le Tk^2\). The full supports bought by short slots dominate their trimmed row sizes. With \(z=s/j\) put
\[
 A=z\sqrt{3b-1},\quad L=(4b-2)z^2+z\sqrt{2bD_*zT},\quad
 F=2D_*T,\quad R=4+\min(2a,6af).
\]
A valid error beyond the initial pinching is
\[
 f\left[\frac{A+\sqrt{A^2+4L}}2+\sqrt{z(F+R)}
 +z(\sqrt a+(a-1)f)+\sqrt{z[a(a-1)T+4(a-1)]}\right]
 +(a^2+3a)uz .
\]
The first two terms can be tightened jointly. For a rank-\(s\) residual projector let \(Y\) be its tail trace divided by \(s\) and \(h\) its squared crossing Frobenius norm divided by \(s\). Then \(0\le h\le Y(1-Y)\). Its crossing nuclear norm is at most \(s\sqrt h\). The tail-diagonal, both mixed rectangles, and covered-diagonal squared Frobenius masses divided by \(s\) are respectively \(Y-h,2h,1-Y-h\). Thus a joint majorant for the two terms inside brackets is the maximum of
\[
 A(1-Y)+2\sqrt{Lh}+\sqrt z\{\sqrt{F(Y+h)}+\sqrt{R(1-Y-h)}\}.
\]
This uses the disjoint supports of the tail-directed and rare covered errors. The last brace increases up to \(Y+h=F/(F+R)\) and is bounded globally by \(\sqrt{F+R}\). The program uses 16 closed intervals in \(Y\) and takes the better certified bound. Zero slots have zero residual cost.

For a singular cutoff \(k/c_0\), the initial error is bounded by
\[
 u+f[1/2+(7/6)\sqrt{2+2c_0 f}+\sqrt{c_0T}]+z/c_0 .
\]
For auxiliary-column regularization of size \(k/c_0\) it is bounded by
\[
 u+f[1/2+\sqrt{4v-3v^2}\sqrt{2+c_0T}]+(1-z)/c_0 ,
 \qquad v=i/k\le 1-z+u ,
\]
where \(i\) is the projector trace on the enlarged full-row span. To see the reference-scale substitution, its coupling has squared norm at most \(2p^2+ptc_0/k\le j^2(2+c_0T)\). The pinching multiplier divided by \(k\) is at most \(\sqrt{4i-3i^2/j}/k\le f\sqrt{4v-3v^2}\). Interpolation gives \(|i-(j-s)|\le1\). For the residual formula the replacements \(p\le j\le k\) and \(t\le Tkj\) in each unnormalized term give the displayed bounds. The cutoff is fixed before testing its possible allocations.

If the bought supports have surplus \(\sigma\) (sum of sizes minus union size), a failure requires
\[
 \sigma/(kj)>B/k+T_{\rm actual}-E,\quad E>T_{\rm actual},\quad
 z^2 < u+2[E+(8/3)fz^{3/2}] .
\]
The last inequality uses \(1-j/k+(j/k)z^2\ge z^2\). These comparisons permit outward iteration and closed allocation bins.

## 4. A graph estimate that tracks the ordinary graph pages

A pencil consists of spines containing a fixed \((d-2)\)-set. Its full facet layer is the edge set of a graph after this set is removed. In a minimal failure we will exclude, on *any* pencil, a graph subfamily with \(m_0\) edges on \(v_0\) vertices and
\[
 m_0/v_0>\theta\sqrt{kj}.
\]
Such a patch has \(m_0/(kj)>2\theta^2\) by simple-graph edge counting. At vertex occupation \(i\) the graph’s extra saving beyond its ordinary sharp bound is at least \((m_0-v_0i)_+\). Delete the patch, apply the graph theorem to the remainder, then add the patch Laplacian, bounded by \(v_0I\). Independently apply the graph theorem to the whole graph. Both bounds extend to fractional occupations by prefix interpolation. In particular, for \(w=i/j\) the extra saving divided by \(kj\) is at least \(2\theta(\theta-w)_+\), even when \(v_0>j\). Ranks past the vertex count use zero padding of the unshifted Laplacian and the simple-graph edge count. [REX-42, §4](../lew-rex42-crush-k-floor/REX42_CRUSH_K_FLOOR_REPORT.md)

Let \(G\) be the graph layer and let \(H\subseteq G\) be the graph pages on original off-pencil cover spines. Each such spine supplies at most one page, hence \(|H|\le j\). Use the proper subfamily consisting of the exterior together with \(H\). It is proper since every tested patch has more than \(j\) edges. If the entire family is the graph, the graph theorem applies directly. In the sum of this proper-family estimate and the graph energy, subtract the doubly counted block on \(H\), whose normalized operator is at least \(-I\). This gives the REX-43 augmented graph operator \(M_G+(B+1)I_H\) and an excess count of at most \(j\).

Write \(x\) for exterior occupation **divided by \(j\)**, and \(A_0\) for occupation on \(G\setminus H\) divided by \(j\). The crossings still to be paid only meet the latter graph pages. Into the covered exterior their rectangular norm is at most \(\sqrt{6j}\) by maximum row and column counts. Into the missed exterior their squared Frobenius norm is at most \(3t\). Splitting the exterior trace between them, Cauchy and the two trace caps give the following expense in units \(kj\):
\[
 c(A_0,x)=2f\min\{\sqrt{(6A_0+3T)x},
              \sqrt{6A_0x}+\sqrt{3T\min(A_0,x)}\}.
\]
Here and below \(T\) may be the upper endpoint of its bin. [REX-43, §4](../lew-rex43-crush-2p29-floor/REX43_CRUSH_2P29_REPORT.md)

**Tilt the ordinary graph pages.** Add \(\mu k I_{G\setminus H}\) to the augmented graph operator and subtract its exact cost \(\mu A_0\) from the normalized estimate. Stack graph incidence with coordinate rows on \(H\) of length \(\sqrt{B+1-\mu k}\). Its Gram, shifted by \(\mu k-1\), is the tilted operator. All sampled tilts satisfy \(0\le\mu\le 2/5\). In row space let \(w=i/j\) be the actual vertex occupation fraction. The remaining private slots pay \(B\) each after the shift. The vertex slots incur the tilt \(\mu w\). The off-diagonal rectangle has squared Frobenius norm at most \(2(B+1)j\), and the squared projector crossing is at most \(j\min(w,1-x-w)\). These bounds also apply to a contraction by dilation or \(X^2\preceq X\). They keep the error small when either side has little occupation.

For \(x\ge7/100\) it therefore suffices to verify, throughout \(0\le A_0,w\le1-x\),
\[
 \frac{w(1-w)}2+2\theta(\theta-w)_+
 \ \ge\ 2u+c(A_0,x)+\mu(w-A_0)
        +2\sqrt{u(1+u)\min(w,1-x-w)} .
\]
The \(2u\) covers the extra count and graph interpolation. One tilt must work for all \(w\) at the specified \(x,A_0\). At zero vertex occupation the private crossing vanishes. This is where the older bound charging that crossing at **total** graph occupation lost margin.

The verifier covers \(x\) in steps of \(1/100\). At \(x\in[x_l,x_h]\) set \(s_0=1-x_l\), and divide \([0,s_0]\) into 24 intervals for \(A_0\). Use the upper endpoint for each positive cost and the lower endpoint for the subtracted tilt. In \(w\), split at \(\min(\theta,s_0)\) and \(s_0/2\). The budget minus the affine expenses is concave on each remaining interval. Its chord is a lower bound. On the second half reverse the coordinate. For a chord with endpoint heights \(g_l,g_h\) on \([l,h]\), test it against \(2\sqrt{Vw}\), \(V=u(1+u)\), by checking nonnegative endpoints and the minimum of the squared difference. With positive rise \(b=g_h-g_l\), length \(L=h-l\), and an interior critical point, the last check is exactly \(b(g_lL-bl)\ge VL^2\). A tilt is accepted only after every chord passes.

For \(x\le7/100\) we use the REX-43 small-occupation cut unchanged. When \(T\le2\), greedily taking exterior books of size at least \(k/3\) after processing the original off-pencil books gives \(p'\le7j\) such books and at most \(3k^2\) tail pages. Its two remaining scalar conditions are checked by **small_cut** on the entire band 5,200–8,299. The first upper cutoff in the table below for which \(T\) fits determines the patch test. Larger miss bins require the purchase inequality itself to close or further subdivision.

| Upper \(16T\) | 2 | 6 | 10 | 16 | 20 | 24 | 32 |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(100\theta\) | 8 | 9 | 10 | 11 | 12 | 13 | 15 |

**Counting surplus.** Join the selected spines on each facet by a path, one edge per surplus incidence. Edges are grouped by their pencil core. For at most \(mj\) spines, \(1\le m\le2\), absence of the indicated patch bounds surplus divided by \(kj\) by
\[
 P_m=m\theta\left[1+\frac{\theta^2km}{2(\theta^2k-m)^2}\right]
       +\frac{m^{3/2}(\sqrt3+\sqrt{19})}{4\sqrt k}.
\]
Use a trivial upper bound of 10 if \(\theta^2k\le m\). To obtain the formula, put \(n'\le mj\) for the number of spines and call pencils with at least \(\sqrt{3n'}\) members large. Any two share at most one spine. For pencils of size at least \(h>\sqrt{n'}\), Cauchy on spine incidence multiplicities bounds their count by \(n'h/(h^2-n')\). Allocate fresh spines in decreasing order of pencil size. Between \(\sqrt{3n'}\) and \(h=\theta\sqrt{kj}\), at least half the vertices are fresh, which pays their edge count by the binomial bound. Above \(h\), each repeated vertex costs at most one per pair of pencils. On small pencils at most four intermediate spines connect distance-two endpoints. Each first path edge has at most one further continuation on its facet and the remaining same-pencil continuations are bounded by the pencil size. The mean degree satisfies \(\bar d^2\le\sqrt{3n'}\bar d+4n'\). Substituting \(n'\le mj\) yields the displayed bound, including when the middle range is empty. This is REX-43’s packing count with the pool size retained. [REX-43, §3](../lew-rex43-crush-2p29-floor/REX43_CRUSH_2P29_REPORT.md)

For the uniform theorem use \(m=1\). A miss interval with lower endpoint \(T_l\) closes if \(E\le T_l\) or if \(E-T_l+P_1\le B/k\) with a certified patch test. Apply the allocation constraint from §3 as well. This excludes a minimal failure on every new rank band.

## 5. The coefficient 37

Assume \(C\le k^2/37^2\). The simplex cap \(M\preceq CI\) implies \(N<(C-B)j\) in a failure. It suffices by itself at \(k\le\lfloor37^2/2\rfloor\); large ranks use the uniform result. Three refinements bridge the intermediate range.

**A capped graph patch.** Work with a graph block and its proper exterior. For the graph incidence \(D_G\) and exterior contact rectangle \(K_G\), the signed boundary of a subset of a triangle gives \(\|K_GD_G^T\|_F^2\le2N\) and \(\|K_G\|_F^2\le3N\). Split the graph at squared singular value \(\ell k\), \(\ell=1/30\). Its low budget and a reserve \(\eta k\) per high slot, \(\eta=1/30\), pay the crossing apart from
\[
 d_0kj,\qquad d_0=v\,[3/(B/k-\ell)+2u/(\ell\eta)],\quad
 v\ge N/(k^2 j).
\]
This is completion of squares separately on the two spaces. If total graph occupation is at least \(k/2\), the graph chord and the complementary simplex cap pay the whole crossing using \(m_0^2\ge12[(C-B)/k^2+m_0u]\), \(m_0=(1/2-u)/2\). Otherwise the high-occupation margin at \(y\) is at least \((B/k-1/4)ky\), and the restricted subgraph supplies the additional forced-edge saving. Its normalized lower bound after the reserve is at least \((B/k-1/4-\eta)(y/j)+2\theta(\theta-y/j)_+\). It suffices for both \(2\theta^2\) and \((B/k-1/4-\eta)\theta\) to exceed or equal \(d_0\). This rules out the dense patch for arbitrary vertex pools without a miss restriction. [REX-42, §6, equation (11)](../lew-rex42-crush-k-floor/REX42_CRUSH_K_FLOOR_REPORT.md) · [REX-40, graph chord and cap](../lew-rex40-sublinear-codim-push/REX40_SUBLINEAR_CODIM_REPORT.md)

**A bounded-degree subgraph.** The low-mass calculation uses REX-42’s ordered-pair and light-matrix certificate. It needs an upper bound on the number of graph vertices of degree at least \(wk\). Suppose there are at least \(gk\). Choose \(\lceil gk\rceil\) of them. Each has at least \((w-g)k\) neighbors outside. Give each selected vertex weighted degree \(Lk\) to those neighbors in a bipartite subgraph, with weights at most one. The maximum degree on the other side is at most \((g+u)k\). Its Laplacian norm is at most \((L+g+u)k\): in the edge Gram the absolute row sum is bounded by that number after weighting the Schur test with square roots of edge weights. Its total weight is at least \(gLk^2\).

For this vertex count do the crossing calculation in units \(k^2\) with \(v\ge N/k^3\) in \(d_0\). Put \(s_*=d_0/(B/k-1/4-\eta)\), \(i=s_*+u\). High occupation above \(s_*k\) in the small-total-occupation range already pays the deficit. Below it take
\[
 L=\min(w-g-u,\ (1-i-u)/2-\eta-g-u)>0.
\]
Delete the weighted subgraph and use the sharp graph theorem on the weighted remainder. The ordinary graph margin, less the reserve, pays the norm times the high occupation because \(L+g+u\le (1-i-u)/2-\eta\). The saved weight pays the remaining deficit if \(gL\ge d_0\). Thus this choice of \(g\) bounds the high-vertex count. Threshold integration proves the weighted graph estimate used here. The code can also use REX-42’s original high-vertex bound.

**Retaining actual family mass.** On each band let \(\delta\) bound \(N/(kj)\) in the ordered-pair calculation. Retain \(C/k-B/k\) separately for lines using the exterior simplex cap. In particular the graph-mass multiplier in REX-42 is \((C/k-B/k+\ell_1)/(\ell_1-\eta)\), and the large-occupation test uses \(C/k-B/k\) as well. Counts of exterior pages and terms increasing in the size of the family use \(\delta\). With these substitutions and the bipartite subgraph estimate, **power_gap** is the signed cost minus budget in the REX-42 low-rank certificate. It retains the midpoint-ball bound and the distance-two ordered-pair inequality. It checks the positive denominators, tests the graph-mass splits, and minimizes over admissible book cutoffs. This step uses the analytic light-matrix theorem as an input. [REX-42, §6](../lew-rex42-crush-k-floor/REX42_CRUSH_K_FLOOR_REPORT.md) · [REX-40, §§1–4](../lew-rex40-sublinear-codim-push/REX40_SUBLINEAR_CODIM_REPORT.md) · [REX-32, §§3–4](../lew-rex32-codim-kgec3/REX32_CODIM_KGEC3_REPORT.md)

If the full possible mass passes, that band is finished. Otherwise find a certified lower boundary \(\nu\) for the remaining \(N/(kj)\) by twelve bisections. Each accepted lower endpoint is tested directly. For a failure above it there is one more purchase constraint. At most \(j-s\) original slots cost at most \((j-s)C\). Add the purchased short spines to **all** original spines, giving at most \((1+z)j\) spines. Their total degree is at most \(N+P_{1+z}kj\), while the original degrees are at least \(N-t\). Therefore the short degree sum is at most \(t+P_{1+z}kj\). Alternatively each short spine meets at most \(p\) covered pages. On the tail its joint surplus is at most \(B_s\), or at most \(t+\Phi(s)\). Altogether strict failure requires
\[
 \nu+B/k < (1-z)C/k + T+
    \min\{ P_{1+z},\ z+\min(z^2/2,T+fz^{3/2})\}+E .
\]
Here \(\Phi(s)\le s^{3/2}\) suffices. The program tests this inequality in its unfavorable direction on each allocation bin, as well as the surplus and allocation tests above. This is how the low-mass and high-mass arguments meet without assuming a particular facet count or an integer graph occupation.

## 6. Scope and replay

The two unshifted boundary Grams have identical positive spectra. For \(k>N\) the unshifted trace \((r+1)N\) suffices. On the fixed original ground set integrate the unit threshold families \(\{F:w_F\ge t\}\) against the same weighted top-\(k\) projector for \(0<t\le1\). Their facet counts integrate to \(\sum w_F\). This proves the stated result also for disconnected families, irrational weights, and layers with fewer facets than the requested rank.

Run `./replay.sh` from this directory. It runs both Python programs and both C++17 programs, compiles with `-O2 -fsanitize=undefined -fno-sanitize-recover=all`, and compares the complete language transcripts with `cmp`. The new computation uses an integer scale of \(10^8\); the separate old-gate replay preserves REX-42’s \(10^9\). Division and square roots are rounded in the direction of the stated bounds. Both language implementations exited zero and the transcripts matched byte for byte. [Python verifier](verify.py) · [C++17 verifier](verify.cpp) · [Replay script](replay.sh) · [Matched transcript](verification.txt)

| Check | Coverage |
|---|---:|
| Signed distance-two masks / masks through a specified terminal page | 3,360 / 2,464 |
| Families in the shift check | 1,024 |
| Tilted overlap rectangles on seven missed-mass ranges | 15,624 |
| New unrestricted rank bands / visited miss intervals | 60 / 1,990 |
| Quadratic bands settled by the low-mass test alone / by the combined test | 182 / 69 |
| Visited miss intervals on the combined quadratic bands | 1,273 |

**[SUB-PORTION ONLY]** A concrete limit of this certificate occurs at \(j=k=2000\), \(T=1/8\), \(z=1\). Even before charging the initial pinching, the refined residual error is \(75204942/10^8\). After subtracting the missed mass it still exceeds \((k-1)/(2k)\), even with a hypothetical zero pencil charge. The allocation inequality also permits this point. On the coefficient side, at \(k=1000\), \(C=1600\) on the coefficient-25 boundary, the full-mass ordered-pair test exceeds its budget by \(15549114/10^8\). These diagnostics describe scalar tests and give no counterexample to Lew’s inequality. Taking the supplied small-rank, small-dimension, and linear codimension results as inputs, cases left by the new theorem have \(4\le k\le5199\), \(r\ge5\), \(2(r+1)>k\), \(c\ge9\), \(k<c-2\), and \(k^2<1369(c+1)\).
