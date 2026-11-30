# BLACKBOARD — (d+1)-ball covering thresholds for unit-diameter sets, d = 4, 5, 6

Status key: **[V-py]** checked exactly by `verify_borsuk_d5.py`; **[V-lean]** checked in `Challenge/Basic.lean`;
**[hand]** derived on this page, not machine-checked; **[cited]** taken from the prior paper, not re-verified here.

## 1. Why d = 4 → 5 → 6 changes the picture

Notation: K ⊂ ℝ^d has diameter 1, R² is the squared radius of its smallest enclosing ball.

| d | balls (d+1) | Jung J_d = d/(2(d+1)) | cap of d contacts (d−1)/(2d) | window J_d − cap = 1/(2d(d+1)) |
|---|---|---|---|---|
| 4 | 5 | 2/5 | 3/8 | 1/40 |
| 5 | 6 | 5/12 | 2/5 | 1/60 |
| 6 | 7 | 3/7 | 5/12 | 1/84 |

* **Contact count.** The circumcentre lies in the convex hull of the contact points p_i (|p_i|² = R²). With a minimal
  representation Σλ_i p_i = 0 the variance identity gives R² = Σ_{i<j} λ_iλ_j|p_i−p_j|² ≤ (1−Σλ_i²)/2 ≤ (m−1)/(2m).
  So R² > (d−1)/(2d) forces m = d+1 contacts, i.e. a full simplex. That is the sharp transition: the window
  ((d−1)/(2d), d/(2(d+1))] is exactly where the contact set is a full simplex, and its width 1/(2d(d+1)) shrinks
  like 1/(2d²). **[hand]**
* **Why the window matters.** In the window the extremal configuration is the regular d-simplex, which needs d+1
  parts, so d+1 is the right part count; the covering must also keep every part's squared diameter below 1,
  i.e. ball squared radius c < 1/4.
* **Same chain, different constants.** The contact covariance M = Σλ_i p_i p_iᵀ satisfies M ⪯ (1/2 − R²)I; at the
  regular simplex M = I/(2(d+1)), equality. The eigenvalue interval [L, U] = [R² − (d−1)U, 1/2 − R²] is nonempty only
  for R² > (d−1)/(2d), the same transition. **[hand]**

Outcome of the search (Section 3): the d = 4 chain reproduces the prior paper; the same chain also closes for
d = 5 and d = 6, but the fraction of the window it covers falls as d grows (62.5 % → 52 % → 30 %).

"Beating Jung" needs a precise reading: R² ≤ J_d always (Jung), so the content is a *lower* threshold r₀ < J_d such that
every K with R² ∈ [r₀, J_d] is covered. Gap to Jung: 1/64 (d=4), 13/1500 (d=5), 1/280 (d=6) **[V-py][V-lean]**.

## 2. Certificates

### Theorem (as certified; hypotheses H1–H4 are the geometric inputs)

Let d ∈ {4, 5, 6}, K ⊂ ℝ^d of diameter 1 with r₀ ≤ R² (≤ J_d automatically). Then K is covered by d+1 closed balls of
squared radius c, hence K splits into ≤ d+1 parts of squared diameter ≤ 4c < 1.

| d | r₀ | vs Jung | a | A₀ | c | 4c | m₀ | S* | W | nb |
|---|---|---|---|---|---|---|---|---|---|---|
| 4 | 123/320 | 2/5 | 1/30 | 141/1000 | 2499/10000 | 2499/2500 | 13507/100000 | 5840/111 | 1531/100 | 19/30 |
| **5** | **51/125** | 5/12 | 3/100 | 33/250 | 249/1000 | 249/250 | 6141/50000 | 1575/23 | 599/50 | 13/20 |
| **6** | **17/40** | 3/7 | 17/600 | 127/1000 | 499/2000 | 499/500 | 6141/50000 | 260/3 | 141/25 | 2/3 |

(d=4 row is the prior paper's certificate, re-run as a regression.) For d=5: U = 23/250, L = 1/25, v = 23/125.
For d=6: U = 3/40, L = 1/20. Smallest completed-square margins: d=4 ≈ 1.12e-4, d=5 ≈ 2.96e-4, d=6 ≈ 1.65e-4. **[V-py]**

### Derivation (dimension-free except for constants) **[hand]**, constants **[V-py][V-lean]**

Take the contact simplex p_0..p_d, weights λ_i > 0, Σλ_i = 1, Σλ_i p_i = 0, |p_i|² = r = R².

1. **H1 (covariance).** N_ij = λ_j(1 − |p_i−p_j|²) is entrywise ≥ 0 (|p_i−p_j| ≤ 1) with every row sum 1 − 2r.
   So its spectral radius is ≤ 1 − 2r (Perron–Frobenius). With s = (√λ_i) and P having columns √λ_i p_i, N is similar to
   (1−2r)ssᵀ + 2PᵀP and Ps = 0, hence 2·eig(M) ≤ 1 − 2r on s^⊥: M ⪯ (1/2 − r)I. Together with tr M = r and d eigenvalues,
   every eigenvalue lies in [L, U], U = 1/2 − r₀, L = r₀ − (d−1)U, L > 0 ⇔ r₀ > (d−1)/(2d).
2. **H2 (weight floor).** Deleting contact i leaves d points with variance r(1−2λ)/(1−λ)² ≤ (d−1)/(2d). So
   g(λ) = J′(1−λ)² − r₀(1−2λ) ≥ 0 (J′ = (d−1)/(2d)). g is strictly increasing on [0,∞); g(m₀) < 0 ⇒ λ_i > m₀. Also λ_i ≤ 1 − 2r. [V-lean: `weight_floor`]
3. **H3 (dual vectors).** d_i = M⁻¹p_i, H_i = |d_i|², S = Σλ_iH_i = tr M⁻¹, w = Σλ_iH_ip_i. Facts: Σλ_id_i = 0,
   p_iᵀM⁻¹p_i = 1/λ_i − 1. Chord bounds on [L,U]: S ≤ S* = (d(L+U) − r₀)/(LU) = (d−1)/U + 1/L [V-lean: `trace_identity`],
   H_i ≤ H* = (1/L+1/U)(1/m₀−1) − r₀/(LU), H_i ≥ h* = 4r₀/v². Then u·w = Σλ_i(H_i−S)(u·p_i) gives |w|² ≤ U·Var_λ(H) ≤ U(H*−S*)(S*−h*) < W².
4. **H4 (covering).** For x ∈ K, q = |x|² ≤ r, A = (1−r−q)/2. Since |x−p_i| ≤ 1, μ_i = λ_i(1 + x·p_i/A) ≥ 0, Σμ_i = 1,
   Σμ_id_i = x/A. With centres c_i = a·d_i + b·w, b = a²/(2(A₀−a)):
   min_i|x−c_i|² ≤ Σμ_i|x−c_i|² = q − 2aq/A + a²S + b²|w|² + 2b(A₀/A − 1)x·w.
   Requiring this ≤ c and multiplying by 1−r−q > 0 reduces to, for σ = ±1,
   (H−q)(1−r−q) + 4aq − σE(2A₀−1+r+q) > 0, H = c − a²S* − b²W², E = 2bW·nb.
5. **SOS / completed square.** The left side is affine in r [V-lean: `cover_affine`, `cover_pos_between`] and monic quadratic in q:
   q² + Bq + C = (q + B/2)² + (C − B²/4). Positivity for all q and all r ∈ [r₀, J_d] follows from the four exact
   rational inequalities C − B²/4 > 0 at r ∈ {r₀, J_d}, σ = ±1 [V-py][V-lean: `quad_pos`, `Valid.cover_pos`, `c5_valid`, `c6_valid`].
6. **Sharpness of the part count.** e_i − 1/(d+1) in the sum-zero hyperplane of ℝ^{d+1}, inner product halved, is a regular
   unit-edge simplex with R² = d/(2(d+1)); each part of diameter < 1 holds one vertex, so d+1 parts are needed. [V-py][V-lean: `simplex_circumradius`]

## 3. How the constants were found
A grid search (scratch code, floating point, not part of the certificate) over (a, A₀) with the chain above gave the
method's frontier: d=5 closes for r₀ ≳ 0.4076 (chosen 0.408 = 51/125); d=6 closes for r₀ ≳ 0.4247 (chosen 0.425 = 17/40).
These are the limits of *this argument*, not proved optimal. A Monte-Carlo test for d=5 (about 7.1 million points x with
|x|² ≤ r and |x−p_i| ≤ 1 for all contacts, random near-regular simplices, r ∈ [r₀, J]) gave worst min-distance² ≈ 0.2213 < c = 0.249.
It is a sanity check only. **[unverified as proof]**

## 4. Not done / honest limits
* Borsuk's problem for d = 5, 6 is **not** resolved: nothing here covers sets with R² < r₀.
* H1–H4 are proved on this page by hand; the machine checks cover the arithmetic chain, not the geometry. The existence of the contact simplex and the identity manipulations in H3–H4 are standard but unchecked by a proof assistant.
* The prior paper's statement was taken as given for d = 4 and its reference was not independently checked; H1 is re-derived above.
* Spherical-cap / orthant coverings, constant-width and rotational-cap bodies from the brief were **not** attempted; no claim is made about them.
* Thresholds are not optimised; the "window fraction" comparison (62.5 % / 52 % / 30 %) describes this method only.
