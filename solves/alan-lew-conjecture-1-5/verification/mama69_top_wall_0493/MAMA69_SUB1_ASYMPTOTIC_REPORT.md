# A sharp-rank cutoff below one half

**[WHOLE PROBLEM SOLVED] The requested asymptotic top wall.** Write $s=r+1$, let $S_j$ denote the leading eigenvalue sum with zero padding, write $L_F=\sum_{f\in F}b_fb_f^*$ for the upper Laplacian of the signed boundary columns, and put $T_s(j)=(s-1)j+\binom j2$. For the least start $K(r)$ beyond which every simplicial facet family satisfies $S_j(L_F)\le |F|+T_s(j)$, the bound is

$$
\boxed{\displaystyle\limsup_{r\to\infty}\frac{K(r)}{r+1}
 \le c=\frac{2009}{4075}=0.493006134\ldots < \frac12.}
$$

In fact $K(r)\le\lceil c(s+40S)\rceil$ for every $s\ge S=10^{32}$. In particular $K(r)\le s/2$ for $s\ge4000S$. The large base lets us use coarse, explicit bounds on the number of exterior groups.

**[WHOLE PROBLEM SOLVED] The requested finite-threshold improvement.** A separate proof with the original LAB-50R3 knots gives $K(r)\le67s/50$ for **$s\ge2\cdot10^{18}$**. This improves the supplied sufficient threshold by a factor of $10^9$.

**[SUB-PORTION ONLY] All ranks in all dimensions.** The new upper coefficient strictly crosses the numerical REX-34 wall. If, as stated in the mission, all ranks $k\le(1/2-o(1))s$ are sharp in each sufficiently large *original* order, the two ranges cover every rank there. A bound $w\le(2+o(1))k$ on the order of a *reduced witness* has different quantifiers. The precise implications of that version are given below. The top-wall proof uses no REX-34 input.

## 1. Where LAB-50R3 loses the factor

On a sharp ray the LAB quantities are $q=x^2/2, u=q'=x, C=2q-xu=0$. Its required inequality $C+u-x/u\ge M$ becomes **$x\ge1+M$**. Even zero margin imposes the unit barrier. The exact value 1.33729 comes from the area accumulated by the saved profile. At its last pre-bridge knot $d=1337/1000$, $u(d)=9009223/10^7$ and $q(d)=17876959871/(2\cdot10^{10})$. The unique straight bridge to a diagonal contact with matching area ends at $(2q(d)-du(d))/(d-u(d))=145790718/109019425$. This identifies the origin of the saved value without asserting optimality over profiles. Neither $29/8$ nor $u(0)=0.213$ accounts for the unit barrier. The loss is charging every remaining direction at $p/(h-p)$ while allowing one exterior direction to spend the whole face budget. The signed single-face bound $1/[4u(1+u)]$ already present in LAB can also be obtained **per tested slot of an entire book**, up to a sublinear error. This is the new estimate in §3. It changes the sufficient near-index inequality to $x/[4u(1+u)]<u$. The curve can then meet the sharp ray below one half. [LAB-50R3, equations (6)–(8)](lab50/LAB50_SUB2_ASYMPTOTIC_REPORT.md)

## 2. The inherited induction and its inputs

We use the two unconditional inputs recorded in LAB §1. For $s\ge104$ all $j\ge2s$ are sharp. At every integer $i\ge2$ the excess is at most $i(s+29i/8-7/4)$, with rank one at most $s-1$. Consequently for every positive contraction of trace $a$ an exterior family of $m$ facets has tested energy at most $m+[s+4(a+1)]a$. This follows by interpolating at the two adjacent integer ranks, with zero energy at rank zero. These statements are the inherited theorem inputs. The new replay verifies the two new certificates and their scalar deductions. [Inherited inputs and primary-replay receipt](lab50/LAB50_SUB2_ASYMPTOTIC_REPORT.md)

The new knots $(x,u)$ are

| $x$ | $u$ |
|---:|---:|
| 0 | $21/100$ |
| $1/5$ | $53/250$ |
| $12/25$ | $317/1000$ |
| $2009/4075$ | $2009/4075$ |
| 2 | 2 |

Interpolate $u$ affinely and integrate from zero to get $q$. Extend on the diagonal beyond 2. The checks give $1/100\le u'\le14, C\ge0, q\ge x^2/2$, with equality in the last inequality from $c$ onward. The first two cells have area $5813/50000$ at $d=12/25$. The straight bridge hits with the correct area exactly at $(2q(d)-du(d))/(d-u(d))=2009/4075$. [New profile](profile.tsv)

Write $t=s+40S, W_s(j)=(s-3/2)j+t^2q(j/t)$. Prove $S_j(L_F)-|F|\le W_s(j)$ by induction on order, rank and family size. At the base $t=41S$, $41u(0)\ge29/4+3/(2S)$ pays the global bound for $j<2S$. The sharp tail supplies all $j\ge2s$. The following details identify the projection and price to which the new estimates apply.

* At a strict failure choose a leading rank-$j$ projection $P$. The total trace excludes families of at most $j$ facets. There are enough ridge coordinates, padding on the supporting vertices as necessary. For vertex $v$, let $O_v$ select the ridges missing $v$, $z_v=\operatorname{tr}P O_v$, and $E_v$ be its exterior tested energy less its exterior count. With $N$ supporting vertices and $g=W_s(j)/j$, summing the exterior energies and using $\sum_v(j-z_v)=(s-1)j$ selects an apex with $E_v>g(sz_v-j)/(s-1)$. Here $N>s$ in a strict failure.
* Its exterior is a proper subfamily. If $u'\ge\kappa$, then $W_s(i)\le ig-(\kappa/2)i(j-i)$ through $j$ by convexity. Interpolating to $z=z_v$ bounds $E_v\le zg-(\kappa/2)(z-1)(j-z)$. Indeed the interpolation loss in $z(j-z)$ is at most $j-z$. Thus $z<j$ and $z\le1+2g/[\kappa(s-1)]\le Z_0=10^5$, since $g\le s+2t, t\le41s$. The fractional exterior price now gives $E_v\le(s+e_0)z$ with $e_0=4(Z_0+1)$. Substitution in the strict selection inequality yields $z<gj/[s(g-s-e_0)]$. Since $g\ge s-3/2+t u(0)$, we have $g-s-e_0\ge t/5$ and $e_0\le\rho t$, where $\rho=1/2000$. Consequently $z<2[1+5(1+\rho)]<Z=13$. Set $O=O_v$.
* Write $C_0=UU^*$ for the cone Laplacian and $E$ for the exterior Laplacian with $m$ exterior faces. Orient cone columns so their exterior block is a coordinate inclusion. Then $U^*U=I+D^*D$ for the link boundary $D$. The cone prefix at $i$ is bounded by its face count plus $A_i=W_{s-1}(i)+i$. Minimize $W_s(n)-S_n(C_0)$ over $0\le n\le j$. Neighbor comparison gives a price $h$ in the increment bracket $[W_s(n)-W_s(n-1),W_s(n+1)-W_s(n)]$ separating the included and excluded cone levels among the first $j$. Use the first increment at zero and the $j$-th at $j$. Thus the top $j$ sum of $(C_0-hI)_+$ is at most the cone count plus $A_n-nh$.
* With $R=\min(C_0/h,I)$, it suffices to show
  $$
   \operatorname{tr} PE-m-h\operatorname{tr}P(I-R)^2\le B_0,\qquad
   B_0=W_s(j)-A_n-(j-n)h.
  $$
  This uses $I-R\succeq(I-R)^2$. For $D_j=j-n$,
  $$
    B_0\ge \kappa D_j(D_j-1)/2+\int_{t-1}^t w C(n/w)\,dw\ge0.
  $$
  The first term sums successive increment gaps. The integral follows by differentiating $w^2q(n/w)$. All arguments are in $[0,2]$.

These are the LAB induction steps with the indicated curvature. All subsequent estimates concern this one apex. [Derivation including endpoints](lab50/LAB50_SUB2_ASYMPTOTIC_REPORT.md)

## 3. A signed estimate per slot of a book

A book consists of $d\ge1$ exterior facets $T\cup\{a\}$ with a common ridge $T$ of size $s-1$. Orient them with the same sign on $T$. Its boundary matrix $F$ satisfies $F^*F=(s-1)I+\mathbf1\mathbf1^*$. Let $w$ be the normalized sum of the columns and $J=I-\mathbf1\mathbf1^*/d$. There is an exact decomposition
$$
 FF^*=H_T+dww^*,\qquad H_T=(s-1)\Pi_{\mathrm{ran} F}
        =FJF^*+(s-1)ww^* .
$$
The following two bounds hold for every subprojection $Q\le P$, whenever $h\ge s$.
$$
 \|Q R H_T^{1/2}\|_F^2 \le
 \min\left\{\frac{(s+1)^2d}{4h^2},
           \left(\frac{\sqrt j\,s}{2h}+3\right)^2\right\}.       \tag{1}
$$

For the first bound use $R^2\preceq C_0^2/h^2, H_T\preceq FF^*$. If an exterior facet has $a$ boundary ridges in the link, $\|C_0 b_f\|^2=a(s+1-a)$. Indeed $U^*b_f$ has $a$ signed unit entries. Its squared norm after applying $U$ has $a$ diagonal terms $s$ and $a(a-1)$ off-diagonal terms $-1$, by boundary cancellation. This argument also applies face by face to any remainder.

For the second bound the common ridge row in $U^*F$, if present, vanishes on $J$. The remaining matrix $W$ has mutually disjoint column supports, on private link facets $T-i+a$, $i\in T$. Write $a_p$ for the number present for page $p$. Work temporarily on the space of these private coordinates. In applying $U$, the only link boundary rows shared by different pages are $T-i$. Restricted to the private space, the nonempty rows of this kind have disjoint supports, one per $i$. Let $\Pi$ be the projection onto their span. A row of length squared $e_i$ meets each of its $e_i$ pages in one signed entry. Hence its normalized version has squared norm **one** after multiplication by $W$. In particular
$$
                 \|\Pi W\|_F^2\le s-1 .
$$

Delete these shared output rows from $U$ on the private space and call the remaining map $V$. Its blocks live on distinct pages. On one page the private identity contributes $I$, and the boundary on the facets of $T$ contributes a principal block of $(s-1)I-\sigma\sigma^*$, where $\sigma$ is the signed boundary of $T$. The coefficients of that column of $W$ agree with $\sigma$ up to orientations. Consequently
$$
 \|V\|\le\sqrt s,\qquad
 \|VW\|^2=\max_p a_p(s-a_p)\le s^2/4.
$$
The empty private space contributes zero. Also $U(I-\Pi)W$ agrees with $V(I-\Pi)W$ with zeros in the deleted rows.

Put $f(\lambda)=\min(1/h,1/\lambda)$ for positive levels and $f(0)=1/h$. Then $RFJ=Uf(U^*U)WJ$. The term involving $\Pi W$ has Frobenius norm at most $\sqrt{s/h}$, since $\|Uf(U^*U)\|\le1/\sqrt h$. On the other term commute $f$ to the output space. The operator-norm part $VW$, after $Q f(C_0)$, costs at most $\sqrt j\,s/(2h)$ in Frobenius norm. Subtracting $V\Pi W$ costs at most $s/h$. Finally $\|RO\|\le1/\sqrt h$, since $OU$ is an isometry on its column coordinates and $\|Uf(U^*U)\|\le1/\sqrt h$. The clipped head costs at most $\sqrt{(s-1)/h}$ in Frobenius norm. Adding these bounds gives (1), uniformly in the number of pages.

## 4. Paying for arbitrary exterior families

Fix $p=s+\rho t, \rho=1/2000$. We construct a positive operator $H\preceq pO$ and book heads that account for the exterior. The details ensuring this price for arbitrarily large families appear in §5. First consider the case of an exact decomposition
$$
 E=H+\sum_i d_i w_iw_i^*,\quad
 H=E_{\rm rem}+\sum_i H_{T_i},\quad
 m=m_{\rm rem}+\sum_i d_i,\quad
 \left\|\sum_i w_iw_i^*\right\|\le1+\rho .                    \tag{2}
$$
Write $b_i=\|P w_i\|^2$, $\beta=1/200$. The exact head charge less its book count is $-(1-b_i)d_i$.

For any subprojection $Q\le P$, splitting $H^{1/2}Q$ at $R$ and completing a scalar square gives
$$
 \operatorname{tr} QH-h\operatorname{tr}Q(I-R)^2
 \le\frac{h}{h-p}\operatorname{tr}Q R H R .
$$
In fact the second part of the split has norm at most $\sqrt p\|(I-R)Q\|_F$. Define
$$
 \gamma=\frac{(s+1)^2}{4h(h-p)},\qquad
 U_j=\frac{h}{h-p}\left(\frac{\sqrt j\,s}{2h}+3\right)^2.
$$
The remainder therefore costs at most $\gamma m_{\rm rem}$, and book $i$ costs at most $\min(\gamma d_i,U_j)$ by (1).

Let $P_D$ project onto the span of $Pw_i$ for heads with $b_i>\beta$, and use the preceding estimate on $Q=P-P_D$. Throughout $\gamma\le1-\beta$. Each low head and the remainder are fully paid. For each high head use $\min(\gamma d_i,U_j)\le(1-b_i)d_i+b_i U_j$. On $P_D$, put $z_D=\operatorname{tr}P_D O$. Equation (2) gives $z_D\ge\sum_{\rm high} b_i/(1+\rho)$. A unit vector with exterior squared length $a$ has squared defect at least $(\sqrt a-1/\sqrt h)_+^2$. Its clipped cost less defect is at most $-(h-p)a+2\sqrt h$. Since $\operatorname{rank}P_D\le\sum_{\rm high}b_i/\beta$, the entire left side of the induction is at most
$$
 \sum_{\rm high} b_i
 \left[U_j-\frac{h-p}{1+\rho}+\frac{2\sqrt h}{\beta}\right].    \tag{3}
$$
If there are no high heads the upper bound is exactly zero.

There is also an all-index bound $A=j p/(h-p)<10t$. Indeed (2) gives $\operatorname{tr}PE-m\le pz$, and $pa-h(\sqrt a-1/\sqrt h)_+^2\le p/(h-p)$ on each direction. In the large-remainder branch of §5 the same argument gives $A-m_{\rm rem}/2<0$ directly.

## 5. Exterior decomposition, including unbounded facet counts

Use constants $B=1000,\ L_0=10^5,\ Q_0=2\cdot10^9$. A **top** consists of facets contained in the same $(s+1)$-set. Its Gram is a principal block of $(s+1)I-\sigma\sigma^*$ by orientation around the boundary of that set.

First mark the exterior ridges $\tau$ for which $\langle e_\tau,P e_\tau\rangle>1/16$. There are at most $16Z$ by the trace bound. Process each marked ridge once, taking all remaining facets containing it as one book and skipping empty groups. Write $M$ for the residual count. Every ridge of a residual face has projection diagonal at most $1/16$.

Two elementary counting estimates will be used.

1. In the adjacency graph on a family of facets, adjacency means sharing a ridge. Distinct nonadjacent facets have at most four common neighbors, by choosing one of two removals and one of two insertions when the facet sets differ by two exchanges. Adjacent facets have all common neighbors in their ridge book or in the top of their union. Hence if every book and top has size below $\ell$, the nonnegative adjacency matrix $G$ on at most $m'$ vertices satisfies $G^2\le 2\ell G+m'I+4\mathbf1\mathbf1^*$ entrywise. Testing on a nonnegative leading unit eigenvector gives $\|G\|\le2\ell+\sqrt{5m'}$. The centered signed facet Gram is bounded above in norm by this unsigned norm. The Laplacian therefore has norm at most $s+2\ell+\sqrt{5m'}$.
2. Factor the clipped book matrix as $H_T=(F K_T)(F K_T)^*$, where $K_T$ acts by one on contrasts and by $\sqrt{(s-1)/(d+s-1)}$ on the constant. For two disjoint books on different spines, the cross Gram of their clipped factors has norm at most $3+2\sqrt s$. Indeed, a facet outside a spine's book hits at most two of its pages. In each of the two books at most one page contains the other's spine. After zeroing this exceptional row and column, both absolute row and column sums of the raw cross block are at most two. An exceptional row has constant signed entries along the other book because all shared ridges are its spine. After clipping, its norm is at most $\sqrt{s-1}$. The same holds for an exceptional column. Correcting their possible intersection costs at most one. Multiplications by the remaining clipping contractions preserve these bounds. In particular $(s-1)|\langle w_i,w_l\rangle|\le3+2\sqrt s$, by testing the two constant vectors. With at most $Q_0$ books this proves the head bound in (2), since $10Q_0/\sqrt s<\rho$.

**Large residual.** Suppose $M\ge L_0t$. In this residual greedily remove any full current book or top of size at least $M/B$, until none exists. There are at most $B$ removed groups. For a book of length $d$, its normalized head has spine coefficient $\sqrt{d/(d+s-1)}$ and private component of norm $\sqrt{(s-1)/(d+s-1)}$. Its full head energy on $P$ is therefore at most $(\sqrt{d/16}+\sqrt{s-1})^2\le d/8+2s$. Its contrasts cost at most $sZ$. A top costs at most $(s+1)Z$. The last family costs at most $Z(s+2M/B+\sqrt{5M})$ by estimate 1. Using $\sqrt{5M}\le M/B$ gives for the entire residual
$$
 \frac{\operatorname{tr} P E_{\rm res}}{M}
 \le \frac18+\frac{(2Z+2)B}{L_0}+\frac{Z}{L_0}+\frac{3Z}{B}<\frac12 .
$$
Here the other groups in the original exterior are the initially marked books. Their clipped sum has norm at most $s-1+Q_0(3+2\sqrt s)\le p$ by estimate 2 applied to the concatenated factors. Their spikes each charge at most their count. This gives the large-remainder estimate in §4. There is no upper bound on $M$ or on the length of any marked book.

**Finite residual.** Suppose $M<L_0t$ and put $\ell=\rho t/8$. First remove full current books of length at least $\ell$ until none remains. Next remove full current tops of length at least $\ell$ until none remains. The count of marked books, further books, tops and the last group together is less than $16Z+8L_0/\rho+2<Q_0$. Use the clipped factors for every book, the raw boundary factors for the tops and the raw factor for the last group. Their concatenation times its adjoint is exactly $H$ in (2).

Every top diagonal Gram block has norm at most $s+1$. The last diagonal block has norm at most $s+2\ell+\sqrt{5L_0t}$. The clipped book diagonal blocks have norm $s-1$. Between two books use estimate 2. Between an earlier book or top and a later nonbook group, each later facet hits at most two earlier facets. For a top this follows since a later facet is outside its defining $(s+1)$-set and would need to share $s-1$ vertices with that set. For a book its entire spine family was removed at its extraction step. These cross blocks have Frobenius norm at most $\sqrt{2L_0t}$ before clipping. Thus every off-diagonal block has norm at most $5\sqrt{L_0t}$, including pairs involving arbitrarily long marked books. Testing a block vector and summing its block norms bounds the full Gram norm by the maximum diagonal norm plus $5Q_0\sqrt{L_0t}$. The choices
$$
  1,\ \sqrt{5L_0t},\ 5Q_0\sqrt{L_0t}<\rho t/4,\qquad
  2\ell=\rho t/4
$$
give $\|H\|\le p$. All factors live in $O$. This proves the rest of (2).

## 6. Closing the induction at every supporting index

Set $\eta=10^{-7}$. All prices satisfy $s+t(u(0)-\rho)\le h\le s+2t\le3t$ by the floor on the first increment. In particular
$$
 \frac{h}{h-p}<15,\qquad
 \gamma\le\frac{(1+\rho)^2}{4(1+u(0)-\rho)(u(0)-2\rho)}<1-\beta .
$$
We used $s\le t$ and $1/s<\rho$. When $D_j\ge\eta t$, the curvature credit is at least $\eta^2 t^2/400>10t$, paying the all-index bound. Otherwise put $x=j/t$. The lower supporting increment averages $u$ within $\eta+1/t$ of $x$, also for the one-sided endpoint. Hence $h\ge s+t(u(x)-\rho)$ since $14(\eta+1/t)+3/(2t)<\rho$.

Expansion of the square in $U_j$ now gives
$$
 U_j+\frac{2\sqrt h}{\beta}
 \le \gamma j+2000\sqrt t,\qquad
 \gamma\le\frac{(1+\rho)^2}{4(1+u-\rho)(u-2\rho)} .
$$
For the error use $s/h\le1,\ h/(h-p)<15,\ j\le2t$ and $h\le3t$. Throughout $2000/\sqrt t<10^{-4}$. The new certificate checks on every closed cell, including the entire sharp interval,
$$
 (1+\rho)\left[
  \frac{(1+\rho)^2 x}{4(1+u-\rho)(u-2\rho)}+10^{-4}\right]
    <u-2\rho .
$$
In each rational subinterval it uses the left ordinate in the denominator and on the right side and the right abscissa in the numerator. Thus the bracket in (3) is strictly negative. Zero credit suffices even on the sharp ray. This closes the induction and proves the claimed rounded bounds.

## 7. A billionfold smaller threshold for the original profile

Here take the **original** profile, $S_f=10^{14}$, $t=s+40S_f$, $t_0=41S_f$, $\beta_f=1/100$, $Z_f=30000$, $l=213/1000$ and $p=s+e,\ e=13000000$. Use §2 with its original $\kappa=1/32$. The exact old checks give $0\le C\le8$, Lipschitz constant $3002$ for $C$, upper slope $1500$ for $u$, and $C+u-x/u\ge M_f=1/20000$. The base and trace bounds hold with $S_f$.

**Pricing the positive part at bounded tested trace.** Let $H=\min(E,pI)$, $b=\|OPO\|$ and $v=\max(b,\beta_f)$. If $J_p$ projects onto exterior levels above $p$, then $J_p OPO J_p/v$ is a contraction of trace at most $Z_f/\beta_f$. Applying the inherited fractional price on this subspace gives
$$
 \operatorname{tr}P(E-pI)_+\le v m,\qquad
 e\ge 4(Z_f/\beta_f+1).
$$
This works at every exterior count. All indices have $h-p\ge(21/100)t$, and $(s+1)^2/[4h(h-p)]\le1-\beta_f$ by $h\ge s+tl-3/2$. If $b\le\beta_f$, the per-face Frobenius bound from §3 pays $H$ and the positive part after the count is subtracted. For $b>\beta_f$ take out one direction of largest exterior length. Its clipped cost less defect is at most $-(h-p)b+2\sqrt h$. On the rest use the smaller of the per-face estimate $\gamma m$ and $A=jp/(h-p)$. The inequality $\min(A,\gamma m)\le b A+(1-b)m$ gives the upper bound $b[A-(h-p)]+2\sqrt h$, exactly the form needed for LAB's profile.

**Keeping the curvature credit.** Write $D_j=j-n$ as before. Since $h\ge s+t u(x)-1502(D_j+1)$, direct subtraction from the ideal price gives
$$
 A-(h-p)\le t(x/u-u)+
 \frac{2[3e+1502(D_j+1)]}{l(21/100)}+e+1502(D_j+1).
$$
Indeed $p\le t+e$, $u\le2$, and $j\le2t$. In the order integral, $w|n/w-x|\le D_j+2$. Hence its lower bound is $tC(x)-3002(D_j+2)-8$, and it is also nonnegative. It therefore pays $b$ times that lower bound for every $0\le b\le1$. Combining these errors costs at most $b[140e+80000(D_j+1)]$. After dividing by $b>\beta_f$, the curvature contributes at least $D_j(D_j-1)/64$. Completing the square yields
$$
 80000(D_j+1)-D_j(D_j-1)/64
 \le 80000+16(80001)^2.
$$
With $L=140e+80000+16(80001)^2$, the exact checks give $M_f-L/t_0>0$ and $(M_f-L/t_0)^2t_0\beta_f^2>12$. Thus $M_f t$ pays $L+2\sqrt{3t}/\beta_f$ at every index. This closes the finite induction with the original contact $c_f=145790718/109019425$. Rounding $\lceil c_f(s+40S_f)\rceil$ at $s\ge500\cdot40S_f$ gives the stated $67s/50$ bound.

## 8. What the collision implies

The strict gap is $1/2-c=57/8150$. In the original-order interpretation of the stated bottom wall, the $o(1)$ lower-wall error and the top-wall shift and ceiling are eventually smaller than that gap in total. There is then no uncovered rank for sufficiently large orders.

If REX-34 instead takes a failure to another failure at the same rank with reduced order $w\le(2+o(1))k$, the new theorem rules out a sequence of such reduced failures with $k\to\infty$. Indeed for $w\to\infty$ one would have both $k<K(w-1)$ and $K(w-1)/k\le(2+o(1))c<1$. A bounded $w$ also cannot support unbounded failing ranks: cone to a fixed order at least $S$ and apply its finite cutoff. If the reduction holds for every failing rank, this yields a uniform finite bound on failing ranks. If it holds only for a least failure subject to additional hypotheses, only witnesses satisfying those hypotheses are covered.

A bounded-rank failure in a bounded reduced order would lift to arbitrarily large original orders. Each cone adds the identity on facet Gram space and increases the target by $k$ at rank $k$; a strict failure has more than $k$ facets. Thus an all-rank assertion for every sufficiently large original dimension would imply the unrestricted conjecture. The REX-34 proof and its quantifiers were not supplied with the LAB certificate. The unconditional conclusions certified here are the two top-wall statements at the start of this report. [Problem formulation](https://arxiv.org/abs/2508.04209)

## 9. Replay

Run the following from this directory with Python 3.10 or newer, a C++17 compiler, pkg-config and OpenSSL libcrypto.

~~~sh
./replay.sh
~~~

Python uses exact fractions, quadratic minima, and 512 monotone subdivisions of each new cell. C++ uses OpenSSL integers, quadratic reconstruction from three values, and 256 subdivisions of each new cell. Both check the full old and new profiles, the group bounds, both index regimes, price errors, and exact integer rounding. Both also reconstruct the signed cone action for 1,016 facet masks of orders three through nine, checking the private-page identity whenever the spine row is absent. The spectral and combinatorial arguments are proved in §§2–7. The programs certify the arithmetic implications of those arguments. [Python](verify.py) · [C++17](verify.cpp) · [Replay script](replay.sh)

Both verifiers and the byte comparison exited 0. Each stdout was 279 bytes, SHA-256 `ad5089594aa5cba7431826e4f28986cb179f369acf2c5ddd3824ef0421544054`.

For a negative control, insert three knots at 27/100, 34/100 and 41/100 in the second cell and perturb their affine ordinates by −1/125, 0 and +1/125 respectively. This preserves the contact knots and the area entering the bridge. Both programs reject the book-payment inequality. We also replayed both supplied LAB programs and reproduced their original 331-byte output, SHA-256 `dd1130bb37b0cf9fe68ffaa994718e081f7ff64336533a0c758964decdd83233`.
