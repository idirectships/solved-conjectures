# A certified spin threshold for a transmitted scalar dipole in Kerr–Newman–de Sitter

A neutral, minimally coupled, massless scalar quasinormal mode changes its local energy regularity at the right future Cauchy horizon as rotation increases at fixed horizon radii. We isolate the mode, prove uniqueness and transversality of the crossing, and verify that its singular interior component has nonzero amplitude throughout the parameter box. On the lower-spin side this gives an upper bound strictly below \(1/2\) for the exterior spectral gap for nonstationary, neutral, linear scalar resonances divided by \(\kappa_-\). On the higher-spin side the \(H^1\) result applies to this mode. Whether all nonstationary modes clear the threshold there remains open.

## Theorem

Use the time of Davey, Dias and Sola Gil, with dependence \(e^{-i\omega t}\). Set the length unit by \(r_c-r_+=29\). Let \(b,d,a\) vary independently with
\[
 |b-57/64|\le 2^{-20},\quad |d|\le 2^{-20},\quad
 3/16\le a\le 1/4,\qquad
 (r_-,r_+,r_c)=(b+d,1+d,30+d).
\]
Take the positive charge given by the reconstruction below. Every metric in this closed box admits a purely damped mode \(\omega=-is\) in the lowest odd axisymmetric angular sector, the continuation of \(\ell=1,m=0\). There is exactly one such real \(s\) in \([2109,2122]\,2^{-16}\), it is interior to that bracket, and the separated frequency root is simple. The frequency depends real analytically on the parameters.

For each \(b,d\) there is a unique \(a_*(b,d)\) in the spin interval at which \(\beta_1=s/\kappa_-=1/2\). The graph is real analytic and
\[
 \frac{453}{2048}<a_*<\frac{455}{2048}.
\]
The mode fails to belong to \(H^1_{\rm loc}\) up to the right Cauchy horizon for \(a\le a_*\), with logarithmically divergent derivative energy at equality. It has finite local \(H^1\) energy there for \(a>a_*\).

| Normalized spin slab | Certified interval for \(2^{20}\beta_1\) | Consequence |
|---|---:|---|
| \([24,27]/128\) | \([513926,522948]\) | The gap ratio for nonstationary, neutral, linear scalar resonances is at most \(522948/1048576<1/2\). |
| \([30,32]/128\) | \([526216,534208]\) | This transmitted dipole has \(\beta_1>1/2\). |

**Fine localization.** For \(|b-57/64|, |d|\le 2^{-41}\), the unique threshold satisfies
\[
 \boxed{\quad 14880698 < 2^{26}a_*(b,d) < 14880699 .\quad}
\]
For \(232500\le 2^{20}a\le232522\), away from the graph,
\[
 \frac14 < \frac{\beta_1-1/2}{a-a_*}<\frac7{25}.
\]
The bounds also hold for the limiting derivative on the graph. Two narrower slabs give independent signed margins.

| \(2^{20}a\) | Certified interval for \(2^{32}\beta_1\) |
|---|---:|
| \([232500,232505]\) | \([2147471634,2147477399]\) |
| \([232517,232522]\) | \([2147490079,2147495851]\) |

All comparisons refer to the linear scalar equation. An all-mode gap lower bound on the larger-spin side, generic excitation from a specified data class, and nonlinear strong cosmic censorship each require additional results.

## Geometry and separated equations

Write \(x=r_-, y=r_+, z=r_c, S=x+y+z, B=xy+yz+xz, C=xyz\). The exact reconstruction is
\[
 h=\Lambda/3=(S^2-B+a^2)^{-1},\quad
 M=h(SB-C)/2,\quad Q^2=hCS-a^2,\quad \Xi=1+ha^2 .
\]
Expanding the product gives
\[
 P(r)=(r^2+a^2)(1-hr^2)-2Mr+Q^2
 =-h(r-x)(r-y)(r-z)(r+S).
\]
All three physical roots are simple and ordered. The checker bounds \(M,h,Q^2\) strictly above zero. At fixed roots \(dQ^2/da=-2a(1+h^2CS)<0\), so increasing spin trades off against charge along the stated slices. The surface gravity in our time convention is
\[
 \kappa_j=\frac{|P'(r_j)|}{2\Xi(r_j^2+a^2)},\qquad
 \kappa_-=\frac{h(y-x)(z-x)(x+S)}{2\Xi(x^2+a^2)}.
\]
Rescaling all lengths by \(L>0\) sends \((M,Q,a,\Lambda)\) to \((LM,LQ,La,\Lambda/L^2)\) and divides \(s,\kappa_-\) by \(L\). This lifts the interiors of the normalized boxes to open physical parameter regions. The local inverse reads off the three simple roots and the spin, then normalizes by \((r_c-r_+)/29\).

With \(u=\cos\theta\), \(\delta=ha^2\), \(A=(\Xi a s)^2\), and \(m=0\), the angular and radial equations reduce to
\[
 L_sY=-\partial_u[(1-u^2)(1+\delta u^2)Y']
       - A\frac{1-u^2}{1+\delta u^2}Y=\lambda Y,
 \qquad
 (PR')'=\left[\lambda+\frac{(\Xi s)^2(r^2+a^2)^2}{P}\right]R .
\]
Use regular angular solutions at the two poles, the future-ingoing radial solution at the event horizon and the future-outgoing one at the cosmological horizon. The same \(\lambda(s)\) enters both problems. The physical input and the earlier numerical study of the competing branches are given in equations (1)–(5), (16)–(20) and (23)–(26) of [Davey, Dias and Sola Gil](https://arxiv.org/html/2404.03724v1).

## Enclosing the angular eigenvalue and its derivative

Use the regular self-adjoint angular operator on odd axisymmetric functions on the sphere, with measure \(du\). Its lowest eigenvalue is simple by the separated one-dimensional Sturm–Liouville problem (oddness imposes Dirichlet data at the equator). The form domains agree with the spherical one because the principal factor \(1+\delta u^2\) is uniformly positive and bounded. Compactness and the min–max principle give a lower bound \(12-A\) for the next odd eigenvalue, from spherical degrees \(1,3,\ldots\). At \(a=0\) the lowest odd eigenfunction is \(u\). Simplicity, uniform ellipticity on the sphere, and analytic form coefficients give local analytic dependence of this eigenvalue, including a complexification near each real frequency.

Take the normalized trial vector proportional to \(u\). Its Rayleigh quotient \(\mu\) satisfies
\[
 2+\tfrac25\delta-\tfrac25 A\ \le\ \mu\
 \le\ 2+\tfrac25\delta-\frac{2A}{5(1+\delta)}.
\]
Here \(\int u^2(1-u^2)du/\int u^2du=2/5\). Pointwise \((L_s-2)u/u=\delta(4u^2-2)-A(1-u^2)/(1+\delta u^2)\), so the normalized residual at 2 has norm at most \(2\delta+A\). The variance about \(\mu\) is smaller than or equal to that squared bound. Temple's inequality follows by taking the expectation of \((L_s-\lambda_1)(L_s-\lambda_2)\), nonnegative on this sector's spectrum. Thus
\[
 \mu-\frac{(2\delta+A)^2}{12-A-\mu}\le\lambda_1\le\mu.
\]
The code uses the lower and upper endpoints of \(\mu\) in the outward directions and checks positivity of the denominator.

For differentiation, a dot denotes \(2^{-16}\) times the directional derivative in \(s\), or in \(a\) along \(s=\kappa_-/2\). The normalized eigenfunction satisfies \(\int (1-u^2)|Y'|^2du\le\lambda_1+A\). Differentiating its quadratic form by Hellmann–Feynman, using \(0\le u^2\le1\), gives
\[
 |\dot\lambda_1|\le|\dot\delta|(\lambda_1+A)+|\dot A|+A|\dot\delta|.
\]
This bound encloses the derivative of the actual eigenvalue independently of derivatives of the trial-function estimate.

## A matching determinant with a certified infinite tail

On a chart \(r=c+\Delta t\), define \(V=(R,PR'/c)^\mathsf{T}\). The second component uses the physical radial derivative. The radial equation gives \(P\,\partial_tV=EV\) with zero diagonal and entries
\[
 E_{12}=\Delta c,\qquad E_{21}=\Delta[(\Xi s)^2(r^2+a^2)^2+\lambda_1P]/c .
\]
At a horizon put \(H=(P/t)/(\Delta P'(c))\), \(B=E/(\Delta P'(c))\). At an ordinary center put \(H=P/P(c)\), \(B=tE/P(c)\). Then \(H(0)=1\) and \(tH\partial_t V=BV\).

At each exterior endpoint the selected power in positive inward chart distance is \(e=-s/(2\kappa_j)\). Use
\(V=t^e\sum_{n\ge0}v_nt^n,\ v_0=(1,eP'(c)/c)^\mathsf{T}\).
At an ordinary point use \(e=0\) and both coordinate vectors for \(v_0\). The checker encloses \(s/\kappa_-\) and \(s/\kappa_+\) in \((0,1)\), and \(s/\kappa_c\) in \((1,2)\) wherever the corresponding Frobenius solutions are needed. The indicial roots differ by a noninteger. The horizon branches and their continuations therefore depend analytically on parameters locally. Chart normalizations use positive distance and a fixed partition, so they preserve this dependence.

Writing \(k\) for the larger polynomial degree of \(B,H\), the recurrence is
\[
 ((n+e)I-B_0)v_n=
 \sum_{j=1}^{\min(k,n)}[B_j-(n-j+e)H_j I]v_{n-j}.
\]
All inverses through \(N=18\) are evaluated as interval \(2\times2\) inverses with a denominator excluding zero. The tail estimate works both in the reals and in the dual numbers \(u+\epsilon v,\ \epsilon^2=0\), with submultiplicative norm \(|u|+|v|\). The vector norm is the maximum component norm. For the off-diagonal matrices \(B_j\) the maximum of the two entry norms bounds the induced norm. Jets enclose the value and scaled derivative simultaneously. At \(t=1\), the differentiated factor \(t^e\) contributes no logarithm.

Define \(U=\sum_{j=1}^k2^j\lVert H_j\rVert,\ W=\sum_{j=1}^k2^j\lVert B_j\rVert\). Every chart verifies
\[
 U<1,\quad N+1>\|e\|+\|B_0\|,\quad
 (N+1)(1-U)\ge\|e\|(1+U)+\|B_0\|+W.
\]
For \(n>N\) the inverse on the left has norm at most \(1/(n-\|e\|-\|B_0\|)\) by a Neumann series. Put \(K=\max_{N-k<i\le N}2^i\|v_i\|\). Assuming the coefficient bound \(K2^{-i}\) on the preceding window bounds the right-hand side by \(K2^{-n}[(n+\|e\|)U+W]\). The last displayed inequality persists for larger \(n\) and completes induction. The full error at \(t=1\) is at most \(K2^{-N}\) in norm. This also proves convergence of the Frobenius factors on compact subsets of \(|t|<2\). The checker adds this tail to both components, and to both parts of a jet.

The exterior coordinate is \(r-d\). Shoot from \(1,30\) to \(8\) using 119 and 59 charts. On the interior use the affine image of the nominal interval \([57/64,1]\) onto \([r_-,r_+]\), shooting from both ends to the image of its midpoint, 35 charts per side. In nominal coordinates the step magnitude is the largest \(2^{-j}\le1\) bounded by the distance to the match and one twelfth of the distance to the nearest distinct nominal root. Each polynomial uses the actual roots. On entering the next chart multiply the second component by \(c/(c+\Delta)\). Each pair of shoots then defines a determinant in common coordinates. Existence and uniqueness of the radial ODE make a vanishing exterior determinant \(D(s)\) equivalent to a mode in the chosen angular sector.

## Root counts, transmission and the threshold

On the large box the checker gives
\[
 D(2109/65536)\in[41,55],\quad
 D(2122/65536)\in[-48,-35],\quad
 \partial_sD\in[-657415,-268330].
\]
The intermediate value theorem gives a root, the derivative gives uniqueness in the real bracket, and the analytic implicit function theorem gives a simple local branch. Uniqueness glues these branches throughout the box.

For the interior determinant \(J\), the first column continues the selected event-horizon solution inward. Factoring the ingoing wave in regular coordinates leaves an analytic horizon factor; on the two sides the normalized Frobenius solutions differ from that continuation only by nonzero scalar normalizations. The second column is the inner-horizon solution with power \(-s/(2\kappa_-)\). In outgoing regular coordinates at the right Cauchy horizon this second solution is smooth. Indeed \(dr_*/dr=\Xi(r^2+a^2)/P\), hence \(r_*=-\log(r-r_-)/(2\kappa_-)+\) smooth there. Setting \(u_{\rm out}=t-r_*\) multiplies the radial field by \(e^{-s r_*}\). The other radial solution, of power \(+s/(2\kappa_-)\), then has power \(\beta_1\).

The uniform bound \(2^{20}J\in[-69106,-44521]\) holds for the entire large frequency bracket. The event solution therefore has a nonzero coefficient on the second, nonsmooth behavior in the regular coordinates. On a patch where the angular factor is nonzero its transverse derivative has a nonzero leading term proportional to \((r-r_-)^{\beta_1-1}\). The local energy integral converges exactly when \(2\beta_1-2>-1\). The smooth summand and the analytic nonzero leading factor preserve this criterion.

Write \(T(a)=\kappa_-(a)/2,\ F(a)=D(T(a),a)\) at fixed \(b,d\). Direct division puts \(\beta_1<1/2\) on \([24,27]/128\) and \(\beta_1>1/2\) on \([30,32]/128\). Continuity forces a crossing in between. Every crossing is a zero of \(F\). On the three intervening intervals the total derivative of \(F\) has the following outward enclosures.

| \(128a\) | \(dF/da\) |
|---|---:|
| \([27,28]\) | \([3943,9510]\) |
| \([28,29]\) | \([4737,11049]\) |
| \([29,30]\) | \([5740,12987]\) |

There is at most one zero there. At \(a=453/2048,\ 455/2048\), respectively, \(1024F\) lies in \([-5628,-2888]\) and \([1983,4737]\). These signs locate the unique graph. The positive total derivative gives analytic dependence on \(b,d\); at the crossing \(\partial_a\beta_1=F'/(-\kappa_-\partial_s D)>0\).

For the fine box use the frequency bracket \([33846,33855]\,2^{-20}\). The finer bracket lies inside the original one. The interval tests give
\[
 2^{36}\kappa_-\in[4436798725,4436847819],\quad
 2^{24}Q^2\in[14074655,14074813],\quad
 \partial_sD\in[-456301,-440914],\quad F'\in[7611,7645].
\]
The exterior determinant has opposite signs at the two fine frequency endpoints. At the claimed fine spin faces, \(2^{24}F\) belongs to \([-683,-294]\) and \([1224,1613]\), respectively. Both \(T\) and the mode are inside the fine frequency bracket. Apply the mean value theorem to \(F(a)-F(a_*)\) in spin and to \(D(T(a),a)-D(s(a),a)\) in frequency. Dividing gives the stated secant bound, with \(F'\) and \(\partial_sD\) evaluated at possibly different intermediate points.

## Verification and scope

Run from this directory with Python's standard library and the installed Lean toolchain.

```sh
export OMP_NUM_THREADS=2
python3 -I -S verify_knds_scc.py
python3 -I -S verify_knds_scc.py --alt
python3 -I -S verify_knds_scc.py --mutate
lean +leanprover/lean4:v4.33.1 -j2 -DwarningAsError=true Challenge/Basic.lean
```

The default run uses exterior match 8 and series order 18. The alternative run repeats the certificate with exterior match 10 and order 24. Both must print `PASS` and return 0. The mutation run swaps the large-box frequency endpoints, reverses the coarse crossing signs and the slab comparisons on both scales, shifts the fine spin bracket one cell left, and moves the secant window above its certified upper bound. It prints a rejection for each corrupted claim and returns 1 after all controls have run. All chart and parameter arithmetic uses integers, rational numbers or intervals directed outward on the $2^{-120}$ grid. Only two transfer columns and a bounded number of series coefficients are needed per chart.

`Challenge/Basic.lean` formalizes the standalone algebraic horizon/inequality bridge (0 `sorry`, 0 `native_decide`, standard axioms only). For the analytic ODE/Heun arguments in the report, `verify_knds_scc.py` checks the recurrence, tail bounds, and dyadic interval enclosures. The Lean theorem `slab_margins` compares the two rational endpoints with one half. Python computes the enclosures that supply those endpoints.

The spherical charged certificate supplied the chart recurrence and interval arithmetic. The rotating dipole paper motivated keeping the angular eigenvalue coupled to frequency. The Sorce–Wald result concerns a variational bound for weak cosmic censorship and supplies no spectral premise here. [RNdS QNM certificate](https://doi.org/10.5281/zenodo.24678343) · [Kerr–de Sitter dipole QNM](https://doi.org/10.5281/zenodo.24680594) · [Kerr–Newman variational bound](https://doi.org/10.5281/zenodo.24678344)
