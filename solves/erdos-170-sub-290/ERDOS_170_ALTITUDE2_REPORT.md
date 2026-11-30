# An asymptotic squared ruler ratio below 2.90

For all sufficiently large \(N\), \(F(N)^2\le C N\), where \(F(N)\) is the minimum number of marks in \(\{0,\ldots,N\}\) whose differences cover every integer from 0 to \(N\). In particular,
\[
 \limsup_{N\to\infty}\frac{F(N)^2}{N}\le C
 =\frac{90566251421397}{31250000000000}=2.898120045484704<2.90.
\]
The nonconstructive asymptotic lift in Sections 5–7 transfers the degree-70 certificate at cost \(C_{70}<C\). The finite onset is unknown. The 54-span check verifies deterministic difference coverage for the lift in Section 4 of the archived report. The mark counts in the table do not verify the asymptotic ratio.

Wichmann's 1963 family has limiting squared ratio \(3\). Eriksson proved \(73/25=2.920\) for infinitely many spans. Our earlier all-span limiting ratio was \(2.917306618551123\ldots\), or \(2.917307\) rounded. [Wichmann (1963)](https://doi.org/10.1112/jlms/s1-38.1.465) · [Eriksson, Theorem 2](https://airr.science/papers/ARR-2026-2HF5FA61MH8CQVM7/versions/v1/) · [Earlier all-span bound](ERDOS_170_REPORT.md)

The change from Round 1 is primarily geometric. The parabolic arc starts at \(a=0.304564738\), down from \(1.2578125\), in units of the field size. A degree-70 partner profile supported near the far end gives the final cost. The certificate needs no origin atom. All terminating decimals specifying data or inequalities below are exact rationals. [Verifier](verify_erdos_170_v2.py) · [Primal and dual profiles](weights_v2.txt)

| Optimization domain | Certified squared-cost bounds |
|---|---|
| Archived \(a=161/128,\ R=225/64\), arbitrary partner measures | \(2.9173059658 < C_* < 2.9173059932\) |
| New \(a=0.304564738,\ R=1.609129476\), arbitrary partner measures | \(2.89812004548470 < C_* < 2.898120045484704\) |
| Zero-fibre plus parabolic-arc LP, all single arcs with \(a\ge0,\ R\ge 2a+1\), arbitrary partner measures | \(2.89812004548470 < C_* < 2.898120045484704\) |
| Measures on \([0,1]\) with autocorrelation dominating Lebesgue measure on \([-1,1]\) | \(2-2\min_{t>0}\sin(t)/t \le C_* \le 2.436776956562417\) (not a ruler bound) |

Sections 2–4 give exact limiting characterizations of these continuum infima, including a contraction for the short arc. The single-arc bracket encloses the exact infimum within the zero-fibre plus parabolic-arc LP model with \(R\ge 2a+1\). Its lower endpoint gives no lower bound on \(F(N)\) or arbitrary ruler constructions. The bracket has width \(4\cdot10^{-15}\). The autocorrelation bracket has width about 0.00231. The value of the extremal integer ruler constant and optimality over unrestricted folding constructions remain open.

## 1. What is tight in Round 1

Let \(I=[a,R)\). An ordinary partner density \(f\ge0\) and origin atom \(c\ge0\) of total mass \(K\) give the witness
\[
 W(x)= f(x)+c\,1_I(x)+\int f(t)\big[1_I(t+x)+1_I(t-x)\big]\,dt .
\]
Using the archived data, the minimum is attained in zero-based cell 898, the penultimate cell. Its local coordinate is \(u=26569/26731\). Thus
\[
 x=\frac{898+u}{256}=\frac{24031007}{6843136},\qquad
 W(x)-1=\frac{78055007}{13686272000000000}.
\]
The denominator in the mission text was short by a factor of ten. The checker integrates the two halves of each affine cell, reconstructs each quadratic from three values, and compares its two endpoints and every interior stationary point. The archived Bernstein margin is a distinct, slightly smaller quantity. Optimizing the profiles at the original geometry can only shave about six parts in ten million off the squared cost, as the first row of the table shows. The certificate in that row allows singular partners at any height. [Archived data](weights.txt) · [Round 1 report](ERDOS_170_REPORT.md)

## 2. The partner LP and the geometry search

Write \(k(x,t)=1_I(t+x)+1_I(t-x)\). The unrestricted partner LP minimizes \(\nu([0,R])\) over positive measures subject to \(\nu(dx)+(\int k(x,t)d\nu(t))dx\ge dx\) on \([0,R]\). Its squared cost is \((1+R-a+K)^2/(2R)\). A singular direct contribution cannot supply an absolutely continuous deficit. For a dual function \(g\ge0\) it suffices that
\[
 g(t)+\int g(x)k(x,t)\,dx\le1 .
\]
Integrating the primal inequality against \(g\) proves \(K\ge\int g\) by Tonelli. At the finitely many jumps choose the smaller one-sided dual value. The integral term is continuous in \(t\). This gives a bound even for atoms at those jumps. No infinite-dimensional strong-duality assumption is needed for the brackets.

**Quadratic lift.** On each knot interval the three integer controls in the data, divided by the recorded scale, specify \(L(1-u)^2+2Mu(1-u)+Hu^2\). They may have different one-sided values across a knot. For the physical-scale primitive \(P\), the primal integral is \(P(R-x)-P(a-x)+P(R+x)-P(a+x)\). The adjoint integral is \(P(R-t)-P(a-t)+P(t-a)-P(t-R)\). Cut each domain wherever an argument crosses a knot, including support boundaries and the atom switch. A quadratic partner gives a **cubic** witness in this linear kernel. Its fourth-degree representation is exact degree elevation. From values \(w_0,w_1,w_2,w_3\) at thirds, put \(A=27w_1-8w_0-w_3,\ B=27w_2-w_0-8w_3\). The cubic controls are \(w_0,(2A-B)/18,(2B-A)/18,w_3\). The verifier elevates them once and checks five controls per interval. The min and max controls bound the entire polynomial. Each internal endpoint takes its right-hand density value. At the ends of a dual interval both traces are checked.

The quadratic short-arc primal has squared cost \(83942107050041185524852078252835334366977489/28964330568000000000000000000000000000000000=2.898120046412570\ldots\). It has 270 density pieces and 580 witness intervals. Its 2,900 Bernstein coefficients exceed 1, the smallest by more than \(10^{-11}\). Its exact mass is \(2248298312194353184567/(3\cdot10^{21})\). The adjoint has 3,825 coefficient checks and is divided by the larger of 1 and its exact maximum coefficient before computing the lower bound. At the original geometry the primal and adjoint counts are 4,570 and 4,580. These four profiles occupy consecutive blocks of the weight file, in short primal, short dual, archived-geometry primal, archived-geometry dual order. [Integer profiles](weights_v2.txt) · [Exact evaluation](verify_erdos_170_v2.py)

**Search.** Sweeping \(R=1+2a\) well below \(R=2\) found the second basin. For example, unconstrained piecewise quadratic primal searches gave costs about 2.9034 at \(a=0.25\), 2.8982 at \(a=0.30\), and 2.9016 at \(a=0.35\). Fine collocation puts a stationary choice near \(a=0.304564738\), with a change from zero to positive density near \(b=0.451781353\). The fitted continuum cost there is about 2.8981200455. At the archived geometry the corresponding estimate is 2.9173059891. Only the displayed rational enclosures carry proof status. The winning mesh includes uniform knots and the changes of integration regime obtained by reflecting and translating the endpoints \(0,a,b,R\). Small integer adjustments to the fitted primal controls give a positive feasibility margin. [Collocation search](search_weights_v2.cpp)

**Global bound over starting positions and arc lengths.** Normalize both coordinates to \([0,1]\), put \(z=a/R\), and write \(g\) in these coordinates. Its adjoint integral is multiplied by \(R\), and its physical mass is \(R\int_0^1g\). On a parameter rectangle, nonnegative \(g\) faces the largest kernel at the largest \(R\) and smallest \(z\). For \(R\in[u,v]\), use \(z_1\) equal to the smaller of the box upper end and \((1-1/v)/2\). If \(m=\int_0^1g\) is certified, the squared cost throughout the feasible part of this box is at least
\[
 \min_{u\le s\le v}\frac{(1+s(1-z_1+m))^2}{2s}.
\]
Clamp \(1/(1-z_1+m)\) to \([u,v]\) to take this minimum exactly. Two trees cover \(R\in[1,49/32]\cup[213/128,7]\) and \(z\in[0,1/2]\). There are 761 leaves, of which 640 carry a piecewise affine dual. The others are empty or use the constant dual \(1/[1+v(1-z_{\rm lo})]\). The sum of the two orientation integrals of a constant is the arc length for every partner position. At the difficult corner of each nonconstant box, the checker verifies the quadratic adjoint on all knot and translated-knot intervals and normalizes the dual if necessary. Every feasible leaf exceeds the padded family cost \(C\). [Box certificates](geometry_v2.txt)

For \(R\ge7\), integrating all constraints gives \(K\ge R/(1+R-a)\). With \(s=(1+R-a)/\sqrt R\), the lower bound is \((s+1/s)^2/2\). Here \(s\ge(R+3)/(2\sqrt R)>1\), increasing on this tail, and the bound already exceeds \(C\) at 7. As an aside outside the LP domain \(R\ge2a+1\), the degenerate full arc \(a=0\) can also cover baselines for \(R<1\). In that case \(s=(1+R)/\sqrt R\ge2\), giving at least \(25/8\).

### Resolving the global minimum to fourteen decimal places

For \(49/32\le R\le213/128\), first fix \(R\) and shorten an arbitrary admissible arc to the boundary arc with \(a=(R-1)/2\). If the length removed is \(\Delta\), deleting that strip loses an integrated witness of at most \(K\Delta\): for each fixed partner height, positive and negative orientations partition the strip, up to a null set of target heights. Add an ordinary partner density equal to this missing witness. Its direct contribution repairs every absolutely continuous deficit. Thus \(K_{\rm boundary}\le(1+\Delta)K_{\rm wide}\). The unit terminal density on \([2a,R]\) is feasible at the boundary and has mass 1 because \(a\le1/3\), as proved in Section 3. Therefore
\[
  \Delta+K_{\rm wide}\ge\Delta+K_{\rm boundary}/(1+\Delta)\ge K_{\rm boundary}.
\]
The least total baseline-plus-partner cost for these \(R\) is attained in the infimum on the boundary arc.

Put \(a_0=0.304564738,\ b_0=0.451781352899296,\ b=b_0+\tfrac75(a-a_0)\). For \(17/64\le a\le85/256\), let \(S=[b,1+2a]\), write \(R=1+2a\), and restrict the arc integral operator and its adjoint to \(S\). Here \(a<b<2a\). The adjoint takes a particularly simple form, with \(P\) the primitive of a density extended by zero off \(S\):
\[
 Hh(t)=P(R-t)+P(t-a).
\]
Its row mass has maximum \(\max(R-2b,R-a-b)<1\). All three parameter inequalities follow at the endpoints by affinity. The odd partial sum \(g_{59}=\sum_{j=0}^{59}(-H)^j1\) is nonnegative by grouping terms in pairs. On \(S\), \(g_{59}+Hg_{59}=1-H^{60}1\le1\). The unit terminal density supported on \(S\) implies \(\int g_{59}\le1\), by integrating its feasible primal inequality against \(g_{59}\). Off \(S\), set \(g_{59}=0\); the second orientation of the adjoint vanishes and the first is at most this mass. Thus \(m(a)=\int_Sg_{59}\) gives a valid lower bound on every partner measure for the boundary arc.

The checker verifies a polynomial inequality in the **arc parameter itself**. Partition \(S\) by all knots of the form \(q+ka\) for \(q\in\{0,R,b,R-b\}\) that lie in \(S\). Integers \(-10\le k\le10\) suffice since \(R/a<6\). Translating or reflecting any integration limit maps a spatial cell exactly onto a spatial cell, or into the zero-extension region. The checker verifies these alignments. To integrate a Bernstein polynomial, start its primitive controls with the preceding total and add in turn the cell width times each input control divided by input degree plus one. Reversing an argument reverses the control order. At a fixed ordering of the affine knots, each iteration increases the degree in \(a\) by at most one, since the widths are affine in \(a\). Thus \(m(a)\) is a polynomial of degree at most 60 on that parameter interval. The formula extends to a collision by continuity of the finite iterated integrals, including a cell of zero width.

Enumerate the intersections of all affine knot expressions that occur inside \(S\), and add subdivisions on either side of \(a_0\). On each of the resulting seven parameter intervals, evaluate \(m\) at 61 equally spaced rational arguments. Exact Newton forward interpolation followed by change to the Bernstein basis certifies that every coefficient of
\[
 2+a+m(a)-\frac{y^2+2(1+2a)L}{2y}
 \quad\hbox{is positive},\qquad
 y=3.053997508242565,\quad L=2.89812004548470.
\]
The arithmetic–geometric mean inequality bounds the subtracted term below by \(\sqrt{2(1+2a)L}\). This proves a strict lower bound \(L\) throughout the short-arc parameter range. The box certificates bound the two outside ranges strictly above the padded family cost. [Parameter polynomial and spatial recurrence](continuum_arc_v2.py) · [Outer boxes](geometry_v2.txt)

**The higher-degree primal.** At \(a=a_0,b=b_0\), the primal integral on \(S\) is \(Th(x)=P(R-x)+P(R)-P(x+a)\). Compute the even sum \(f_{70}=\sum_{j=0}^{70}(-T)^j1\) by the same primitive recurrence. Replace every negative Bernstein control by zero, giving \(p_{70}\) on 15 rational spatial cells, and set it to zero below \(b\). For an independent feasibility check, integrate these final controls, elevate the point term to degree 71, and add its controls to those of the integral term. All 1,080 controls of \(p_{70}+Tp_{70}\) on \(S\) are at least 1. The integral term alone is at least 1 at \(b\); it is nonincreasing up to \(b\) because \(b>a\) and the two windows shrink on the support. Multiplying the entire density by \(1+10^{-18}\) gives a positive feasibility margin. Write \(K_{70}=(1+10^{-18})\int_Sp_{70}\). Its exact rational transfer cost, computed before division into decimals, satisfies
\[
 C_{70}=\frac{(2+a_0+K_{70})^2}{2(1+2a_0)}
 < C=\frac{90566251421397}{31250000000000}
 =2.898120045484704 .
\]
In fact \(2.92\cdot10^{-16}<C-C_{70}<2.94\cdot10^{-16}\). The recurrence specifies the 2,131-digit numerator of \(C_{70}\) without a table of huge weights. We use the short rational \(C\) for the explicit family's padding. The infimum in the zero-fibre plus parabolic-arc LP model with \(R\ge2a+1\) lies strictly between \(2.89812004548470\) and \(2.898120045484704\), an interval of width \(4\cdot10^{-15}\). Its exact LP-limit specification is given below. An analytic expression for the minimizing arc location is still undetermined. [Higher-degree certificate](continuum_arc_v2.py)

**An exact convergent formula for the global infimum.** The following finite rational LP hierarchy specifies its exact value independently of spline order and the search tree. It also applies with either geometry fixed. Restrict to \(1\le R\le7\) for the global minimum by the tail bound. Divide both parameters into rational boxes of width at most \(1/n\), retaining those meeting \(0\le z\le(1-1/R)/2\). Let \([u,v]\times[s,t]\) be one such box. On \(n\) equal spatial bins let \(U_{ij}\) be the sum of the two separate suprema of the arc indicators on the closed product of target bin \(i\), partner bin \(j\), and the parameter box. Define \(L_{ij}\) by separate infima. Include both possible boundary values when a diagonal meets a bin closure. Compute
\[
 M_B=\min\Big\{\sum_j m_j:\ m_j\ge0,\quad n m_i/u+\sum_j U_{ij}m_j\ge1\ \ (\forall i)\Big\},
 \qquad h_n=\min_B\frac{(1+u(1-t)+M_B)^2}{2v}.
\]
Then the **true optimal squared cost** is \(\lim_{n\to\infty}h_n\). These finite LPs can all be evaluated by rational vertex enumeration.

Indeed, averaging any feasible measure in the target bins proves the lower bound, assigning boundary atoms to a single bin. For the reverse estimate choose any feasible geometry in a minimizing box and spread mass \(m_j\) uniformly in its bin. Fill each remaining bin deficit by its direct density, adding at most
\[
 \frac Rn\sum_i\big(1-nm_i/R-\sum_j L_{ij}m_j\big)_+
 \ \le\ (R/u-1+24R/n)\,M_B .
\]
For a fixed partner bin, each of the four diagonal boundaries meets at most six target bins after allowing the box width and both cell widths. This bounds the sum of the indicator oscillations by 24. The constant direct density gives \(M_B\le7\). Both extra mass and the cost error tend uniformly to zero, with order \(1/n\). Fixed-geometry boxes can be singletons and the argument is identical. This proves equality of the infima for step densities, their arbitrary-measure enlargement, and the model with arbitrarily fine splines allowing jumps. If continuity is desired within each side of the original arc start, replace each step jump by a narrow continuous majorant. Scaling the density gives a positive feasibility margin. For the particular archived 900-cell affine space one can enforce the true cellwise quadratic minimum by testing the vertex when it lies in the cell. Its fixed-space optimum is bracketed by the archived feasible cost and our archived-geometry continuum lower bound.

## 3. A contraction giving the exact short-arc optimum

There is a faster exact characterization for the geometry used in the ruler. Set \(d=9/20,\ D=[d,R]\). Extend functions on \(D\) by zero. For \(x\in D\) put
\[
 Th(x)=\int_d^{R-x}h(t)\,dt+\int_{x+a}^R h(t)\,dt,\qquad
 \Phi h=(1-Th)_+ ,
\]
with reversed intervals empty. Starting with zero, iterate \(\Phi\). The exact infimum mass over **all** partner measures at this geometry is
\[
 K_*=\lim_{j\to\infty}\int_D \Phi^{2j}(0)(x)\,dx .
\]
The even iterates converge in sup norm with error at most \((17/20)^j\) relative to the fixed point, since that point lies in \([0,1]\).

To prove this, \(T1=(R-d-x)_++(R-a-x)_+\). Both rows of integration shrink with \(x\). Thus \(\|T\|_\infty=T1(d)<2\) and \(\|T^2\|_\infty=T(T1)(d)<17/20\), evaluated by integrating two positive linear parts. Positivity gives \(|\Phi^2 h-\Phi^2 h'|\le T^2|h-h'|\). The unique fixed point \(f_*\) of \(\Phi^2\) is fixed by \(\Phi\) and is continuous and nondecreasing on \(D\).

Here are the endpoint checks required to use it on the full target interval. For the rational primal \(p\), the verifier bounds \(\|p-\Phi p\|_D<10^{-7}\). On cells where \(p\) vanishes this follows from primal feasibility. Elsewhere the upper witness coefficients are below \(1+10^{-7}\). With \(e=(1+\|T\|)10^{-7}/(1-\|T^2\|)\), we have \(\|p-f_*\|\le e\). Exact evaluation gives \(Tp(d)>1+\|T\|e\) and \(p(2a)>e\). Consequently the positive set of \(f_*\) begins at some \(b\in(d,2a)\). Extend \(f_*\) by zero below \(d\). For \(x<d\) the lower cutoff \(a-x\) in the first orientation is below the support, and the two integral windows shrink as \(x\) increases. Thus the witness exceeds 1 there as well.

On \(S=[b,R]\), solve \(g=1-T_S^*g\) and set \(g=0\) off \(S\). The adjoint row mass on \(S\) is \((R-t-b)_++(t-a-b)_+\), with maximum at an endpoint, at most \(\max(R-2d,R-a-d)<1\). The iteration on \([0,1]\)-valued functions is a contraction, so \(0\le g\le1\). In fact \(\int_S g\le1\). To see this, the unit density on \([2a,R]\), of mass 1 and supported on \(S\), is primal feasible. Below \(2a\) its two integrals have sum at least \(2-3a\ge1\), and above \(2a\) its direct density is 1. Integrating against \(g\) proves the claim using the adjoint equality on this support. For \(t<b\) the second adjoint orientation has zero mass, and the first is bounded by \(\int_S g\le1\). Hence \(g\) is a global dual, including for singular partners. On \(S\) both primal and adjoint constraints are equalities almost everywhere. Integrating gives \(\int f_*=\int g\). This proves the exact fixed-geometry formula.

## 4. Asymmetry, other kernels, and autocorrelation

**Multiple arcs and partner atoms.** We also screened parabolic baselines whose occupied height bins form a terminal interval and an earlier interval, with an independent nonnegative partner atom available at every grid boundary. For small widths we enumerated masks with the final bin present and \(2|B|\le H+M+3\). The baseline screen for a missing target bin \(i\) required both \(B\cap(B-i)\) and \(B\cap(B-i-1)\) to project onto every residue modulo \(M\). These two tests account for the two fractional-bin positions. For a constant density on each bin the two endpoint constraints have ordinary coefficients \(M1_{i=j}+1_B(j+i+e)+1_B(j-i-e)\), \(e=0,1\), in mesh units. An atom at grid index \(p\) contributes \(1_B(p+i)+1_B(p-i-1)\) on the open target cell. In two sweeps (including repeated masks) 211,888 feasible-geometry LP evaluations gave no candidate below the certified short arc. The first used \(M=3,4,5,6,8,10\), \(2M\le H\le\min(60,6M)\), and enumerated small masks through \(H=18\). The second used \(M=6,8,10,12,16,20,24,30\), \(M<H\le2M\), with the small-mask cutoff 16. Best observed coarse costs were 2.93728 and 2.92044 respectively. Their coarse primal resolution is visible in those values. This finite search supplies no lower bound on arbitrary disconnected baselines. The mixed-radix experiment and its asymptotic cost accounting are in Section 6.

**Self-autocorrelation.** This relaxation has a different kernel: the two factors are the same unknown measure, making the constraint quadratic and generally nonconvex. The verifier constructs \(\mu=c\delta_0+h(x)\,dx\) with \(c=0.6266\), \(h\) affine on 2,000 equal cells. Its squared mass is
\[
 \frac{1559537252199946255651135943121}{640000000000000000000000000000}
 =2.436776956562416\ldots\quad\text{(not a ruler bound)}.
\]
For \(0<t<1\) the density is \(c h(t)+B(t)\), \(B(t)=\int_0^{1-t}h(x)h(x+t)\,dx\). There is also a nonnegative atom at zero. \(B\) is cubic on each shift cell, by integrating the products of affine pieces up to affine endpoints. At a mesh node, integrate each pair of linear factors exactly. The derivative from inside the support is \(\int h(x)h'(x+t)\,dx-h(1-t)h(1)\), with the integral over \(0<x<1-t\). This gives the four cubic Bernstein controls from the endpoint values and the one-sided slopes of the full density. All 8,000 controls are at least 1. Endpoints of the density are interpreted by the one-sided extension. This independently passes every proposed relaxation threshold down to 2.6. Chen and Gu previously gave an asymmetric atom-plus-polynomial witness of squared mass 2.4367779339850… and explained the distinction from multiplicity-one rulers. Our integer transfer uses the linear partner witness. [Relaxation profile](autocorrelation_v2.txt) · [Chen and Gu, §§2–5](https://arxiv.org/html/2610.18888v1)

For any feasible \(\mu\), let \(\rho=\mu*\widetilde\mu-1_{[-1,1]}dt\ge0\). From \(0\le|\widehat\mu(t)|^2=2\sin(t)/t+\widehat\rho(t)\) and \(|\widehat\rho|\le\mu([0,1])^2-2\) one gets the lower end of the bracket, about 2.4344672564. Here is an exact moment characterization if more precision is sought. For \(m=1,2,\ldots\), take nonnegative atomic measures \(U,V\), each with at most \(2m+1\) atoms, on \([0,1]\) and \([-1,1]\), and require \(U([0,1])\le2\). Minimize \(U([0,1])^2\) subject to matching moments through degree \(2m\) between \(U*\widetilde U\) and \(1_{[-1,1]}dt+V\). Call this finite real-algebraic minimum \(L_m\). Then the relaxation's true infimum equals \(\sup_m L_m\). For the lower direction, the integral of the moment vector of a probability measure is in the convex hull of the moment curve in dimension \(2m\) after dropping the constant coordinate. Carathéodory therefore preserves all required moments with at most \(2m+1\) atoms for each measure. This also implies monotonicity. For the reverse direction take a weakly convergent subsequence of minimizing pairs. Both masses are bounded by the degree-zero equation. Products converge weakly on compact supports, and equality of all moments implies equality of measures by polynomial approximation.

There is a matching effective upper hierarchy: enumerate rational step densities on uniform rational grids with a rational origin atom and test both endpoint traces in each shift cell. For steps the ordinary overlap is affine there, so this is a finite rational test. These feasible costs approach the true optimum. Indeed convolve an arbitrary feasible measure with a continuous triangular probability kernel of support \([-\epsilon,\epsilon]\). Its autocorrelation still dominates 1 through shifts \(1-2\epsilon\). Mapping its enlarged support affinely onto \([0,1]\) multiplies autocorrelation density by \(1+2\epsilon\). The uncovered terminal width is \(\delta=4\epsilon/(1+2\epsilon)\). Add \(\sqrt\delta\,\delta_0+\delta^{-1/2}1_{[1-\delta,1]}dx\), whose cross term supplies 1 on this width. Rational step majorants and a rational upper approximation to the atom cost arbitrarily little extra mass. Thus the lower semialgebraic and upper rational sequences give an exact convergent specification. The exact numerical value of the unrestricted autocorrelation infimum within the displayed bracket remains unresolved.

## 5. Finite-field transfer of the short-arc certificate

We give the full transfer for the new data. The zero origin atom simplifies sampling: even at the top of the arc all partner weights stay bounded. The matched-subspace and synchronized-digit constructions come from the November restricted-ruler work. [Original construction](https://airr.science/papers/ARR-2026-0M01J8552W9GAR5R/) · [Round 1 transfer](ERDOS_170_REPORT.md)

**Baseline and partners.** Write the certified \(a=J/M,\ R=H/M,\ H=2J+M\) with \(M=10^9\). Let \(q\) grow through primes, take a prime \(q^2<p<2q^2\), and set \(k=\lceil p/M\rceil,\ P=Mk,\ n=Hk,\ s=Jk\). Heights are \(0,\ldots,n-1\). In their product with \(\mathbb F_p\) take the baseline
\[
 B=\{(0,z):z\in\mathbb F_p\}\ \cup\ \{(j,j^2):s\le j<n\}.
\]
Use every target \((d,\alpha)\) with \(0<d<n,\ p\nmid d\). The exceptional fraction is \(O(1/p+1/n)\). For \(d\ge s\) subtract a suitable zero-fiber mark from \((d,d^2)\). For \(d<s\), there are \(n-s-d\ge Mk\ge p\) consecutive \(j\) with both \(j,j-d\) on the arc. Their second-coordinate differences \(2jd-d^2\) run over the field. Each target therefore has a pair of distinct baseline heights.

Give position \((u,z)\) weight \(f(u/P)\), where \(f=(1+10^{-18})p_{70}\) and \(K=K_{70}\). Its total weight is \(T=p P K+O(p)=p^2K+O(p)\), with all profile constants fixed before taking \(q\) large. For a fixed target the zero fiber exposes all \(p\) positions at height \(d\). An arc baseline at \(u+d\) or \(u-d\) exposes one position at height \(u\) for each allowed orientation. Their ordinary weights sum to the two integrals in \(W(d/P)\) times \(P\), up to \(O(1)\) uniformly in the target. For a fixed bounded-variation profile, the error of the unscaled grid sum on any moving interval is at most its total variation plus two endpoint suprema. Counting orientations twice can duplicate a position only when \(4ud=2\alpha\bmod p\), which costs \(O(1)\) bounded weights since \(p\nmid d,\ n/p=O(1)\). At height \(d\) each arc list can overlap the zero-fiber list in at most one position. Consequently the weight of the union of usable positions is at least \(pW(d/P)-O(1)\).

Take \(L=\lceil Kpq\rceil\) independent draws from this weight distribution. For each target greedily retain a draw if it has an edge to an as-yet unused baseline and assign one such baseline. Until \(q+1\) successes, at most \(2q\) positions are lost to used baselines. Each weight is bounded independently of \(p,q\). Choose a fixed \(0<\lambda<\min(W-1)\) from the coefficient certificate. The conditional success probability up to stopping exceeds \((1+\lambda/2)/(pK)\) eventually. Coupling with independent uniform random numbers gives binomial lower domination up to \(q+1\). The lower-tail bound for that binomial gives failure probability \(\exp(-\Omega_\lambda(q))\). There are \(O(p^2)=O(q^4)\) targets, so one sample works simultaneously. Each successful target has a matching of \(q+1\) baseline/draw-index edges. The same edge cannot appear for two targets: taking the positive height difference fixes its orientation and its field difference. Draws at repeated spatial positions still have distinct indices.

**Simultaneous subspace labels.** For any such finite system of edge-disjoint matchings we construct a \(2h\)-dimensional \(\mathbb F_q\)-space \(V\), baseline \(h\)-spaces \(P_b\) summing pairwise to \(V\), and draw \((h-1)\)-spaces \(U_y\) satisfying
\[
 \bigcup_{(b,y)\in D}(P_b+U_y)=V
 \quad\text{for each matching }D.
\]
Take one coordinate slot per matching. In a large extension \(K_0/\mathbb F_q\) choose \(\beta\notin\mathbb F_q\). The \(\mathbb F_q\)-plane \(\Pi=\{(x+\beta z,z):x,z\in\mathbb F_q\}\) has \(q+1\) rational lines with distinct finite \(K_0\)-slopes. Indeed no nonzero image has first coordinate zero and the invertible shear preserves proportionality. In each slot assign these slopes to its matched baselines, and distinct other slopes to all other baselines. Leave at least one slope unused. Denote the resulting slopes by \(s_{bi}\).

Take \(E/K_0\) with generator \(\gamma\) of degree greater than \(|B|+1\). If there are \(m\) slots, let \(W_0=(E^2)^m,\ h=m[E:\mathbb F_q]\), over \(\mathbb F_q\). The direct sum \(D_b\) of the slope graphs \(z_i=s_{bi}x_i\) has dimension \(h\); two such sums intersect trivially. For draw \(y\) in slot \(i\) use the assigned slope \(t_i\) of its matched baseline and a generator \((u_i,t_i u_i)\) of the assigned rational line of \(\Pi\). If unmatched, use an unused slope and \(u_i=1\).

Choose an \(\mathbb F_q\)-linear functional \(F_i:E\to\mathbb F_q\) with \(F_i(1)=1\) and \(F_i(\gamma/(\gamma-v))=0\) for every distinct nonzero \(v=s_{bi}-t_i\). Such a functional exists: the functions \(1,X/(X-v)\) are independent over \(K_0\) by their distinct poles and nonzero residues. After clearing denominators, the polynomial degrees are at most \(|B|\), so evaluation at \(\gamma\) preserves independence. Extend the values linearly from the indicated \(\mathbb F_q\)-span.

Define \(D'_y\) by free \(x_i\in E\) and one common \(e\in\mathbb F_q\), with
\[
 z_i=t_i x_i+\gamma\{x_i-u_i F_i(x_i/u_i)+e u_i\}.
\]
The parametrization is linear and injective, of dimension \(h+1\). On the intersection with the matched \(D_b\) in slot \(i\), divide by \(\gamma u_i\) and apply \(F_i\). This forces \(e=0\) and \(x_i/u_i\in\mathbb F_q\). In every other slot \(j\), edge-disjointness and the unused-slope convention give \(v=s_{bj}-t_j\ne0\). There \(x_j/u_j=(\gamma/(\gamma-v))F_j(x_j/u_j)\), hence \(F_j(x_j/u_j)=0\) and \(x_j=0\). Conversely all rational multiples of the designated line are present. Take \(V=W_0^*,\ P_b=D_b^\perp,\ U_y=(D'_y)^\perp\). The first pairwise sum property follows from trivial intersection. For each matching the \(q+1\) intersection lines exhaust the rational lines of a plane in its slot. Any linear functional on that plane kills a line. Taking annihilators gives the union property.

Attach \(P_b\) at parity 0 to each baseline and \(U_y\) at parity 1 to each draw, with label group \(G=\mathbb F_p\times\mathbb Z/2\times V\). A baseline pair covers every even label of a retained target. Its matching covers every odd label, in either edge orientation since a subspace is closed under negation. The exceptional fraction tends to zero, and the normalized size is at most
\[
 \frac{(p+n-s)q^h+Lq^{h-1}}{\sqrt{2npq^{2h}}}
   =\frac{1+R-a+K}{\sqrt{2R}}+o(1)=\sqrt{C_{70}}+o(1).
\]

## 6. Cyclic folding and the multi-scale test

For a prime \(u\), put \(v=u(u-1)\). Identify residues with CRT coordinates modulo \(u-1,u\). The \(u-1\) pairs \((i,g^i)\) for a primitive root \(g\) measure every \((j,w)\) with both coordinates nonzero, by solving \(g^i=w/(g^j-1)\). Complete each axis with a cyclic basis of its own modulus. For a modulus \(l\), take \(0,\ldots,s-1\) and multiples of \(s=\lceil\sqrt l\rceil\) through \(\lceil l/s\rceil s\) modulo \(l\). Rounding up a target to the next multiple proves coverage. This gives explicit digit sets \(D_u\) with \(|D_u|/\sqrt v\to1\).

Suppose the current marks are in \([0,n)\times G'\times\mathbb Z/g\), missing a fraction \(\delta\) of the targets with exact nonnegative height difference. For each \(0<r<\lfloor v/4\rfloor\) fix cyclic witnesses for \(r,r+1\). Rotate the digits by one uniform translation. A witness for \(s\) fails to give the positive integer difference \(s\) with probability \(s/v\). Both chosen witnesses are positive with probability at least \(1-(2r+1)/v\ge1/2\). Some rotation therefore has at least \(v/16\) good \(r\) for large \(v\). Choose a positive witness for each residue when available and equal digits for zero.

Given \(\eta>0\), choose \(k\ge1\) with \((15/16)^k\le\eta\), then \(u\) large enough that \((|D_u|/\sqrt v)^k\le1+\eta\). Let \(U=v^k\) and \(Y\) be the integers represented by \(k\) digits of the rotated set. Replace each old mark \((x,\alpha,z)\) by \((xgU+gy+z,\alpha)\) for \(y\in Y,\ 0\le z<g\), giving new width \(ngU\).

For a target \(jgU+gr+e,\ 0\le r<U,\ 0\le e<g\), the low-label witness will have difference \(e-c_0g\). For each digit \(r_i\), realize \(y_i-y'_i=r_i+c_i-vc_{i+1}\), with carries 0 or 1. For \(r_i+c_i=v\) use equal digits and outgoing carry 1. A good digit resets both inputs to zero. Thus except for at most fraction \(\eta\) of words the final carry \(C_r\) is known independently of the incoming low-label carry. Request the old target \((j+C_r,\alpha,e\bmod g)\). Once its witnesses determine \(c_0\), the digit identities telescope to exactly the requested new distance. At fixed \(r\) the old-target map is injective within range; the possible top overflow costs at most \(1/n\). The new exceptional fraction is at most \(\delta+\eta+1/n\), and the normalized size multiplier is at most \(1+\eta\).

There are \(2h+2\) cyclic factors in \(G\). Use the per-fold error budget \(\eta=1/[q(2h+3)]\). Choose enough digits that the nonsynchronizing fraction in each fold is at most \(\eta/2\). The total folding loss is then at most \(1/(2q)\). The initial exceptional fraction and the overflow sum (at most \(2/n\) since widths at least double) are \(O(q^{-2})\) by Section 5. Thus for each sufficiently large fixed \(q\), arbitrarily wide templates \(B_t\subset[0,t)\) satisfy
\[
 h_t=|[0,t)\setminus(B_t-B_t)|\le (1/q+o(1))t
 \qquad(t\to\infty\text{ at fixed }q).
\]
Increasing the final digit prime gives these widths while keeping the size multiplier at most \(\exp(1/q)\). Adding the two endpoints costs at most two marks. Hence \(|B_t|/\sqrt t\le e^{1/q}(\sqrt{C_{70}}+o_q(1))+2/\sqrt t\), where \(o_q(1)\to0\) as \(q\to\infty\).

The same proof permits different radices in successive digit positions: replace \(v^i\) by the product of preceding radices. The verifier tests \(20,42,110\) with a separately optimized rotation in each position. The best reset counts for those digit sets are \(19,39,95\), respectively. It enumerates both incoming carries through **all 92,400 words**. Exactly 45 words fail to synchronize. More generally each nonsynchronizing two-state map is a permutation, so the count of failures is the product of the per-digit failure counts. Every complete cyclic difference alphabet satisfies \(|D|^2\ge v\) by counting ordered pairs. Thus mixed radices can change the finite carry loss; this product-alphabet size estimate cannot yield an asymptotic multiplier below 1. This statement concerns the folding step used here.

## 7. Endpoint patch and explicit rulers at every span

For span \(N\), try every width \(t\le\lfloor\log_2(N+1)\rfloor\), starting at 2 for \(N\ge3\) and at 1 otherwise. Use the largest prime \(p\) with \(tv\le N+1,\ v=p(p-1)\), skipping infeasible widths. Enumerate endpoint-containing masks \(B\subset[0,t)\) by increasing integer mask. Put all product marks \(jv+x,\ j\in B,\ x\in D_p\) in the candidate.

An ordinary band \([jv,(j+1)v-1]\), \(0\le j<t-1\), is good if \(j,j+1\in B-B\). A cyclic digit witness for \(r\) has integer difference \(r-cv,\ c\in\{0,1\}\). Add the coarse difference \((j+c)v\) to obtain \(jv+r\). Patch every other ordinary band and the entire terminal interval \([(t-1)v,N]\). If their total number of integers is \(W\), add the shared marks \(0,\ldots,l-1\), \(l=\lceil\sqrt W\rceil\). In each patch interval put the last integer of every consecutive cell of length \(l\), including the endpoint of its final shorter cell. For \(b+i\) in a cell of length \(s\le l\) starting at \(b\), use \((b+s-1)-(s-1-i)=b+i\). All marks are within the requested span, and this identity covers the terminal distance as well.

Skip a mask lacking a good ordinary band when \(t>1\). With \(b_0\) bad ordinary bands, the score is
\[
 |B|\,|D_p|+2l+b_0+1.
\]
It bounds cardinality because there are at most \(W/l+b_0+1\) added upper marks. Choose the first minimum score over the indicated width and mask order. The masks at \(t=2\) for \(N\ge3\) and at \(t=1\) for \(N=1,2\) ensure existence. This finite search uses at most \(2(N+1)\) masks. It makes the output definite without constructing the very large labeling spaces.

For each fixed eligible template \((t,B)\), the prime number theorem gives \(p\sim\sqrt{N/t}\) as \(N\to\infty\). Hence \(v/N\to1/t,\ |D_p|/\sqrt N\to1/\sqrt t\), and the terminal patch has relative width tending to \(1/t\). A missing template difference spoils at most two ordinary bands, so \(b_0\le2h_t\). The selected unpadded ruler \(A'_N\) satisfies
\[
 \limsup_{N\to\infty}|A'_N|/\sqrt N\le |B|/\sqrt t+2\sqrt{(2h_t+1)/t}.
\]
First take \(N\to\infty\) with the template fixed, as in the displayed inequality. Next let \(t\to\infty\) along the Section 6 templates at fixed sufficiently large \(q\). They have a good band once \(2h_t<t-1\), and the patch term has limsup at most \(2\sqrt{2/q}\). Finally take \(q\to\infty\). This yields \(\limsup_{N\to\infty}|A'_N|/\sqrt N\le\sqrt{C_{70}}<\sqrt C\) through every integer span.

Add the least unused marks until the size reaches \(\lfloor\sqrt{CN}\rfloor\) if necessary. There are enough positions since \(C<3\) and \(3N<(N+1)^2\) for \(N\ge1\). Since \(C_{70}<C\), eventually the unpadded integer cardinality is at most \(\lfloor\sqrt{CN}\rfloor\). The padded size then equals that floor. The padded squared ratio therefore tends to \(C\), and \(31250000000000 F(N)^2\le90566251421397N\) eventually. The proof gives no explicit onset.

**Deterministic difference coverage.** The table shows six of the 54 checked spans for the archived Section 4 lift. At span 997 the ruler has 113 marks while the padding target is 53. Padding only adds marks. The asymptotic size estimate depends on the template existence proof above. [Section 4 of the archived report](ERDOS_170_REPORT.md)

| Concrete \(N\) | Chosen width | Marks | Distinct nonnegative differences |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 |
| 26 | 2 | 15 | 27 |
| 94 | 5 | 26 | 95 |
| 997 | 2 | 113 | 998 |
| 1,022 | 4 | 112 | 1,023 |
| 65,535 | 7 | 720 | 65,536 |

For reproduction run the following commands from the shared folder.

~~~sh
python3 -I -S verify_erdos_170_v2.py
python3 -I -S verify_erdos_170_v2.py --mutate
~~~

The first run exits 0. The verifier checks all three source ASTs before executing either helper, then checks the archived minimum, both quadratic primal/dual pairs, the degree-70 primal, the global parameter polynomials and outer boxes, the self-correlation, carry identities and direct differences on 54 spans. At span 94 the actual chosen mask has two bad ordinary bands as well as the terminal patch. The second run rejects a zeroed terminal Bernstein control in the short primal and detects missing distance 678 after deletion of mark 1 at span 997. It then exits 1. The implementation loads the archived mask and cyclic-digit utilities by absolute path relative to the verifier, including under isolated Python. The probabilistic existence proof, the continuum arguments and the all-span limits are proved above. The direct enumerations check the executable instances. [Verifier](verify_erdos_170_v2.py)

The degree-70 primal and the parameter polynomials regenerate from their short rational inputs on every verification. To reproduce the supplementary quadratic fits on macOS, use the following commands. The final comparison passed byte for byte on this machine.

~~~sh
replay=$(mktemp -d)
c++ -O3 -std=c++17 -Wno-deprecated-declarations -framework Accelerate search_weights_v2.cpp -o "$replay/alt2-fit"
"$replay/alt2-fit" short 0.304564738 480 "$replay/alt2-sp" "$replay/alt2-sd"
"$replay/alt2-fit" archived 1.2578125 480 "$replay/alt2-ap" "$replay/alt2-ad"
python3 -I -S polish_weights_v2.py "$replay/alt2-sp" "$replay/alt2-sd" "$replay/alt2-ap" "$replay/alt2-ad" > "$replay/alt2-weights-replay"
cmp "$replay/alt2-weights-replay" weights_v2.txt
~~~

SHA-256 digests of the three Round 1 artifacts matched their values before the Altitude-2 search.

| Archived file | SHA-256 |
|---|---|
| ERDOS_170_REPORT.md | 1e8119416cd818b5dde5d4c23ad1e34b5a4e036043e9f597da9c96502028c91f |
| verify_erdos_170.py | 57541d92c357bed980fed837c488600cb48acd0b478cb5caea8277e3d1e139ad |
| weights.txt | 2a914bfcbf32648652b197b5c18ea3227b424096f910141205201d6786ebad2d |
