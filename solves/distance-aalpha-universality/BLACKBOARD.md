# BLACKBOARD — Distance A_α matrix: Brouwer-type rank transitions

Working notes, 2026-11-30. Everything below is either (a) proved here, (b) proved in Paper 18 and
reused with the one change flagged, or (c) labelled **Unverified**.

## 0. Headline, stated before the details

The mission premise was an α-dependent pair of closed-form thresholds θ₁(α), θ₂(α).
**That is not what the mathematics gives.** With the only normalisation that has α = 1/2 equal to
Paper 18, the *limiting* thresholds do not depend on α at all:

    first violating rank / n  →  c(b) = (√(9+18b−3b²) − (3+b)) / 2        (any fixed α ∈ (0,1))
    last  violating rank / n  →  b

so α = 1/2 "recovers" 3−√6 and (9−√69)/4 because every α does. The α-dependence is real but lives in
two other places, both proved and both checked exactly:

* **finite-size window** — the uniform estimate has multiplier Θ(α) = max(1, (1−α)/α); this is
  1 for α ≥ 1/2 and 1/α − 1 below. Windows widen like 1/α.
* **monotone nesting** — the set of violating ranks V(α) only grows as α decreases.

## 1. Why D_α interpolates, and the normalisation

Let G be connected on n ≥ 2 vertices, D its distance matrix, T = diag(transmissions), W = ΣΣ_{i<j} d_ij.
Cui–He–Tian: D_α = αT + (1−α)D, α ∈ [0,1].

| α | D_α | role |
|---|---|---|
| 0 | D | distance matrix (no diagonal part) |
| 1/2 | (T+D)/2 = Q/2 | half the distance signless Laplacian (Paper 18) |
| 1 | T | transmission diagonal |

For α ∈ (0,1): **D_α = α (T + θD) with θ = θ(α) = (1−α)/α** (also 1+θ = 1/α; θ ≤ 1 ⇔ α ≥ 1/2; θ strictly
decreasing in α). Paper 18 treats exactly T + θD for |θ| ≤ 1, i.e. α ∈ [1/2, 1) here. The range α < 1/2
(θ > 1) is new and is handled in §2.

**Brouwer-type excess (the definition used throughout).** U_r(M) = sum of the r largest eigenvalues of M, with multiplicity.

    E_r(α) = U_r(D_α)/α − W − C(r+2, 3).

Rank r *violates* if E_r(α) > 0. Dividing by α is the unique rescaling that keeps the diagonal equal to T for
every α, makes α → 1 the pure transmission bound, and gives α = 1/2 ⇒ U_r(Q) − W − C(r+2,3), i.e. Paper 18
verbatim. (Dividing by 1−α or 2α(1−α) would also hit Paper 18 at α = 1/2 but degenerates at α → 1; this is a
choice, not a theorem.) α = 0 is not covered: the normalisation by α is singular there (§5).

Because the diagonal carries all the n³-order mass, adding any bounded multiple of D moves things by O(n²).
That is the whole reason the limiting transition cannot see α.

## 2. Results

Notation: choose a shortest path on s ≥ 2 vertices, b = s/n, o its midpoint (vertex if s odd, edge midpoint if
even), R = Σ_{v off path} d(v,o). For 0 ≤ a ≤ 1

    12 F_b(a) = (b−a)[a² + (b+3)a + b² − 3b]      0 ≤ a ≤ b      (first branch)
    12 F_b(a) = −(a−b)[2a² + 2ab − b²]             b ≤ a ≤ 1      (second branch)

and Θ(α) = max(1, |θ(α)|).

**Theorem A (uniform estimate, extended from |θ| ≤ 1 to all θ).** For all 1 ≤ r ≤ n and all α ∈ (0,1),

    | E_r(α) − n³ F_b(r/n) |  ≤  Θ(α) · ( n² + (n−1)R ).

*Proof.* Write E_r^θ(d) = max_P tr(P(T_d+θD_d)) − Σ d_ij − C(r+2,3), P over rank-r orthogonal projections.
Only two steps of Paper 18's proof involve θ; the rest (collapse to a weighted line, discretisation of the
transmission measure, binomial correction) is θ-free and inherited unchanged.

1. *Lipschitz step.* The coefficient of d_ij in tr(P(T+θD)) − W is tr(PB_ij) − 1 with
   B_ij = ((1+θ)/2) v₊v₊ᵀ + ((1−θ)/2) v₋v₋ᵀ, v_± = e_i ± e_j, and v_±ᵀPv_± ∈ [0,2]. So the coefficient lies in
   [−max(1,|θ|), max(1,|θ|)] (for |θ| ≤ 1 this is Paper 18's [−1,1]; for θ > 1 the range is [−θ, θ] since the
   (1−θ)/2 weight is negative). Hence |E^θ(d) − E^θ(d′)| ≤ Θ Σ_{i<j}|d_ij − d′_ij|. Moving every off-path vertex
   to o changes a pair by at most ρ_i + ρ_j (ρ = d(·,o), 0 on the path), total ≤ (n−1)R. Cost: Θ(n−1)R.
2. *Diagonal step.* On the collapsed line table D⁰, a coordinate projection onto the top-r transmissions gives
   U_r^θ ≥ H_r (D⁰ has zero diagonal), and D⁰ = ½∫(11ᵀ − zzᵀ)dt over length s−1 with both rank-one traces in
   [0,n], so 0 ≤ U_r^θ − H_r ≤ |θ| n (s−1)/2.
3. *Assembly.* E(d⁰) − n³F = (U−H_r) − (r²/2 + r/3) + [discretisation error ≤ b n²/4], using
   C(r+2,3) = r³/6 + r²/2 + r/3 (formalised, Lean `choose_cubic_rat`). The first two terms lie in
   [−(n²/2 + n/3), |θ|n²/2]; so the total is ≤ Θn²/2 + n/3 + n²/4 ≤ Θn² for Θ ≥ 1, n ≥ 2. ∎

(The one place a reader should look: Paper 18's discretisation bound b n²/4 is used as stated, not re-derived.)

**Theorem B (α-free closed-form transitions; α = 1/2 recovery).** Let α ∈ (0,1) be fixed, b → β ∈ (0,1],
R = o(n²). Then the first and last strictly violating ranks, divided by n, converge to c(β) and β, with

    c(b) = ( √(9+18b−3b²) − (3+b) ) / 2,    the positive root of a² + (b+3)a + b² − 3b.

The number of violating ranks is n[b − c(b)] + O_β(Θ(α)(1 + R/n)). Special values (exact):

* b = 1: c(1) = √6 − 2, fraction 1 − c = **3 − √6** (≈ 55.05%).
* b = 1/2: c(1/2) = (√69 − 7)/4, fraction ½ − c = **(9 − √69)/4** (≈ 17.33%).

*Proof.* F_b > 0 exactly on (c(b), b) and < 0 elsewhere off the two zeros: the first-branch quadratic factors as
(a − c)(a + c + b + 3), 0 < c < b for 0 < b ≤ 1, second branch has bracket ≥ 3b² > 0 (all formalised, Lean
`firstBranch_pos_iff`, `secondBranch_neg`, `cRoot_pos`, `cRoot_lt`, `cRoot_unique`). On b in a compact subinterval
of (0,1], |12F_b| = |b−a||a−c|(a+b+3+c), so Theorem A decides the sign except within O(Θ(1+R/n)) ranks of
each zero. The count of violating ranks is an integer interval since E_{r+1} − E_r = λ_{r+1} − C(r+2,2) is strictly
decreasing (C(r+3,3) − C(r+2,3) = C(r+2,2)). ∎

*The α-parametrised curve.* θ₁(α) ≡ c(b) and θ₂(α) ≡ b, constant in α. Their *finite-n* α-dependence is exactly
the Θ(α) in the O-term: 1+θ = 1/α, so for α < 1/2 the window half-width grows like (1/α − 1)(1+R/n)/(b−c).
I claim nothing sharper in α: the large-n windows (§3) show α = 1/4 versus α = 1/2 moving the n ≈ 10⁶ endpoints by at most about 5·10⁻⁵ n (comet: 326 732 vs 326 682 first rank, 499 928 vs 499 976 last).

**Theorem C (monotonicity in α).** For every graph and rank r, E_r^θ is convex in θ (a maximum of affine
functions of θ) and E_r^θ ≥ E_r^0 (coordinate projection). A convex function minimised at 0 is nondecreasing on
[0,∞) (Lean `convex_min_monotoneOn`). Since θ(α) is decreasing, **E_r(α) is nonincreasing in α ∈ (0,1]**, so

    α < α′  ⇒  V(α′) ⊆ V(α),      V(1) = {r : Σ of r largest transmissions > W + C(r+2,3)} ⊆ every V(α).

(Lean `excess_antitone_in_alpha`, `violation_nested`, with the two spectral facts as hypotheses.)

**Theorem D (sharpness).** (i) Order n² is optimal and α-free: for the path P_n, E_n = W − C(n+2,3) = −n(n+1)/2
because the trace of D_α/α is 2W (Lean `full_rank_path_excess`; checked for n = 2..39 by BFS). (ii) The endpoints c(b) and b
are attained as limits by explicit trees (§3) — the path (b = 1) and the "comet" (b = 1/2). (iii) Θ growth is not an
artefact: with Θ fixed at 1 the estimate fails on the witnesses at α = 1/10 (mutation `no_theta_growth`).

## 3. Witnesses (all exact; produced by `verify_distance_aalpha.py`)

* **book124** — Paper 18's graph (not a tree): path 0..61, 62 pages on the middle edge, one page pair joined. b = 1/2, R = 93.
* **comet122** — a *tree*: path on 61 vertices plus 61 leaves at the centre vertex. b = 1/2, R = 61.
* **path64** — a *tree*: P₆₄, b = 1, R = 0.

Violating ranks of E_r(α) for n = 124, 122, 64:

| α (θ) | book124 | comet122 (tree) | path64 (tree) |
|---|---|---|---|
| 1/10 (9) | 33..68 (36) | 33..67 (35) | 19..63 (45) |
| 1/4 (3) | 43..58 (16) | 43..57 (15) | 26..63 (38) |
| 1/3 (2) | 46..55 (10) | 46..54 (9) | 27..63 (37) |
| **1/2 (1)** | **50..52 (3)** | empty | 29..62 (34) |
| 2/3 (1/2) | empty | empty | 29..62 (34) |
| 3/4 (1/3) | empty | empty | 30..61 (32) |
| 9/10 (1/9) | empty | empty | 30..61 (32) |

The α = 1/2 book entry is Paper 18's {50, 51, 52}. Every column is nested as Theorem C requires. Read the
tables honestly: at these n the finite windows are far from the limit fractions (3−√6 of 64 ≈ 35 for the path is
close; (9−√69)/4 of 124 ≈ 21 versus 3 for the book, and the comet is empty at α = 1/2). The O(Θ(1+R/n)) term is
large at n ≈ 120.

**Large n.** Integer-arithmetic windows from Theorem A (so conditional on it) at n = 10002, 100002, 1000002 certify
violating ranks inside [c(b), b]·n with endpoints converging, e.g. path, α = 1/2: first certified rank 449 496
at n = 10⁶+2 versus c(1)n ≈ 449 490 (√6−2 = 0.449489…); comet, α = 1/2: 326 682 versus c(1/2)n ≈ 326 656.

## 4. What each artefact certifies

* `verify_distance_aalpha.py` — zero floats (AST gate runs first and also rejects probe snippets): both cubic
  branches and their factorisations; c(b) enclosures and the sign pattern of F_b; 3−√6 and (9−√69)/4 through the
  integer minimal polynomials x²−6x+3 and 4x²−18x+3; θ(α), 1+θ=1/α, D_α = α(T+θD) entrywise; for 3 graphs × 7
  rational α, characteristic polynomials by integer Faddeev–LeVerrier (Cayley–Hamilton checked), eigenvalue
  enclosures by integer bisection with a Descartes count, every rank's sign decided, Theorem A tested at every rank,
  nesting, α = 1/2 recovery; Descartes counts cross-checked against Sylvester inertia of G − tN at 3–4 points per case.
* `Challenge/Basic.lean` — items marked "Lean" above (Lean 4.33.1, Mathlib v4.33.1).

## 5. Not done / Unverified

* **Unverified:** Paper 18's coupling bound b n²/4 is inherited; nothing here re-derives it. The verifier tests the
  final estimate on 21 (graph, α) cases at every rank, which is evidence, not a proof for all graphs.
* **Unverified:** the Descartes counts are exact only for real-rooted polynomials; real-rootedness follows because the
  quotient is the restriction of a symmetric matrix to an invariant subspace (equivalently the pencil G − tN is
  symmetric with N ≻ 0), and is spot-checked by inertia, not proved inside the script.
* Lean does **not** contain the spectral facts (convexity of top-r eigenvalue sums, coordinate-projection lower
  bound, Theorem A); they enter `violation_nested` as hypotheses.
* The check is Descartes + Sylvester inertia, not a literal Sturm chain.
* α = 0 (plain distance matrix) is outside Theorems A–D: θ = ∞. Theorem C says V(α) grows as α ↓ 0; what the
  limit is, and what the right normalisation there would be, is open here.
* A Brouwer-type bound with an α-dependent constant (U_r/α ≤ κ(α)(W + C)) has genuinely α-dependent thresholds
  (roots of a cubic in a for κ ≠ 1) but κ(α) is a free choice; not treated.
* Finite-n witnesses are small (n ≤ 124). Large-n evidence is conditional on Theorem A.
