import Mathlib.Tactic

/-!
# Exact Zero-Float Closure of Alan Lew Conjecture 1.5 at (m, k) = (18, 5)

Kernel-verifies all finite combinatorial, recursive, spectral-algebraic, and
real-algebraic certificates used to eliminate the first open case
(m = 18, k = 5, D = 23, e ≥ 74, h ∈ {4, 5, 6, 7, 8, 9, 10}) of Lew Conjecture 1.5,
pushing the universal cutoff N(5) from 17 to 18 in every dimension r ≥ 1.

Scope note:
- This Lean file kernel-verifies every arithmetic, table-recurrence, sum-of-squares,
  Ky Fan algebraic, spectral-variance, and row-partition-enumeration certificate
  (zero `sorry`, zero `native_decide`, zero floats).
- The Johnson-graph structural reductions (clique classification into stars/co-stars,
  diagonal switching, Cauchy interlacing, Lemma 6 projection block decomposition,
  and inductive link-edge / cone-stripping reductions) are proved in the companion
  paper.

Section-aligned certificates verified below:
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to n = 18 (incorporating Lemma A: two disjoint max cliques of size h ≥ 3
   share at most max(h, 6) cross edges), global variance elimination of
   h ∈ {1, 2, 3} (130*e ≤ 9522 iff e ≤ 73), and Phase 2 rank-one subtraction
   (`testRankOne`) closing h ∈ {11, ..., 18}.
2. Dimension-independent closure of h = 10:
   - h2 = 8 (two disjoint cliques of sizes 10 and 8): Ky Fan inequality gives
     S_5(A) ≤ 13 + √80 < 23 (80 < 10^2).
   - h2 ≤ 7 (e_ext ≤ W_sharp 8 7 = 23): 3-block Lemma 6 AM-GM with (α, β, γ) = (3, 5, 3)
     gives Q_{+1} ≤ 28963/1290 < 23 and Q_{-1} ≤ 23923/1290 < 23.
3. Dimension-independent closure of h = 9:
   - h2 = 9 (two disjoint 9-cliques): Lemma A gives e_cross ≤ 9, so Ky Fan gives
     S_5(A) ≤ 13 + √45 < 23 (45 < 10^2).
   - h2 = 8 (9-clique C1, 8-clique C2 ⊂ E, single leftover facet v): structural
     dichotomy on the cores of (C1, C2):
     * Subcase A (e(C1, C2) ≤ 8): S_5(A_{C1} ⊕ A_{C2} ⊕ 0) ≤ 13 across all
       (σ1, σ2) ∈ {±1}^2, e(C1, E) ≤ 10, d(v, C2) ≤ 2, giving
       S_5(A) ≤ 13 + √50 + √2 = 13 + 6√2 < 23 (72 < 100).
     * Subcase B (e(C1, C2) > 8, bridge facet f1 ∈ C1 touching all 8 of C2 plus
       a matching of size q ≤ 8 between C1 \ {f1} and C2): exact structured
       spectrum of A_0 (two 9-cliques sharing f1, plus isolated v) across all
       (σ1, σ2) ∈ {±1}^2 has S_5(A_0) ≤ (17 + √113)/2, plus S_5(A_match) ≤ 5
       and S_5(A_star(v)) ≤ √4 = 2, giving S_5(A) ≤ (31 + √113)/2 < 23 (113 < 225).
   - h2 ≤ 7 (e_ext ≤ W_sharp 9 7 = 26): 3-block Lemma 6 AM-GM with (α, β, γ) = (3, 5, 3)
     gives Q_{+1} ≤ 2393/105 < 23 and Q_{-1} ≤ 2033/105 < 23.
4. Dimension-independent closure of h = 8:
   - h2 = 8: Lemma A gives e_cross ≤ 8 + 4 = 12 and U_sharp 10 8 = 33, so e ≤ 73.
   - h2 ≤ 7, t1 ≥ 1 (t1 + t2 ≤ 10, e_ext ≤ 30): 3-block Lemma 6 AM-GM with rank-5 P_0
     (tr(P_0^2) ≥ p0^2 / 5) and (α, β, γ) = (3, 6, 3) gives Q_{+1} ≤ 16511/720 < 23
     and Q_{-1} ≤ 2899/144 < 23.
   - h2 ≤ 7, t1 = 0: u is an exact eigenvector (eigenvalue 7σ). For σ = +1, p = 1,
     rank-4 P_0 with (β, γ) = (6, 3) gives the exact perfect square
     23 - Q(p0) = (21/20) * (p0 - 2/3)^2 ≥ 0. The other 3 eigenvector branches close
     by centered moment inequalities.
5. Universal r ≥ 6, c ≥ 9 connected cone-free closure of h ∈ {4, 5}, h = 6 (c1 = 0),
   and e ≤ 75 for h = 6 (c1 ≥ 1), where c1 is the number of private vertices (n_x = 1):
   - Lemma 15 (m = 15, r ≥ 3, c ≥ 7, cone-free, h ≤ 6): e ≤ 59.
   - Lemma 16 (m = 16, r ≥ 3, c ≥ 8, cone-free, h ≤ 6): e ≤ 64.
   - Lemma 16' (m = 16, r ≥ 5, c ≥ 7, cone-free, h ≤ 6): e ≤ 66 (and e ≤ 65 for r ≥ 6).
   - Lemma 17 (m = 17, cone-free, h ≤ 6): e ≤ 69 for r ≥ 4, c ≥ 9; and for r ≥ 5, c ≥ 8,
     e ≤ 69 (no-private), e ≤ 71 (r ≥ 5 private), e ≤ 70 (r ≥ 6 private, or e ≤ 69 when h ≤ 5).
   - m = 18 no-private-vertex (r ≥ 6, c ≥ 9, connected, cone-free, h ≤ 6):
     unified single envelope 13 * e_x ≤ 59 * n_x - 105 gives 13*r*e ≤ 957*r + 957 - 105*c
     < 962*r => e ≤ 73 (closed by global variance).
   - m = 18 private-vertex (r ≥ 6, c ≥ 9, connected, cone-free):
     * h ∈ {4, 5}: e ≤ 73 in all 4 branches (closed by global variance).
     * h = 6: e ≤ 75 ≤ 78 in all 4 branches.
6. Spectral Negative-6-Clique Exclusion + Star-Clique Row-Partition Closure of
   h = 6 (e ≤ 75) and h = 7 (e ≤ U_sharp 18 7 = 78) for all connected cone-free r ≥ 6:
   - Spectral variance budget at m = 18, k = 5, D = 23, e ≤ 78: any counterexample
     satisfies ∑_{i<5} (λ_i - 23/5)^2 + ∑_{i≥5} (λ_i + 23/13)^2 < 618/65, excluding
     any eigenvalue λ_j ≤ -5 since (-5 + 23/13)^2 = 1764/169 > 618/65.
     Thus no (r+2)-set contains 6 facets, forcing the primary h-clique C to be a star
     and forcing p + j ≤ 5 for every repeated added pair P (giving p*j + C(p,2) ≤ 3*p).
   - Exact partition enumeration over all admissible row-size partitions (ℓ + z ≥ 6)
     gives e ≤ 72 < 74 for h = 6 (z ∈ {0, 1, 2, 3}, 112 partitions) and
     e ≤ 70 < 74 for h = 7 (z ∈ {0, 1, 2}, 56 partitions).
-/

namespace AlanLewM18K5

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 18 -/

/-- Wedge inequality (1) from Lemma 6: 2*u^2 ≤ n*(2*h - 7)*u + 2*n^2*(n - 1). -/
def wedgeOk (n h u : ℕ) : Bool :=
  decide (2 * u * u + 7 * n * u ≤ 2 * n * h * u + 2 * n * n * (n - 1))

/-- Downward search for the largest u ≤ cap satisfying wedgeOk n h u. -/
def findWedgeCap (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | cap + 1 => if wedgeOk n h (cap + 1) then cap + 1 else findWedgeCap n h cap

/-- Cross-edge cap between max clique C1 (size h) and max clique C2 (size h2) of E = F \ C1,
    using Lemma A: when h2 = h ≥ 3, e(C1, C2) ≤ max(h, 6); otherwise h2 * min(2, h - 1). -/
def crossCliqueCap (h h2 : ℕ) : ℕ :=
  if h2 == h && h ≥ 3 then max h 6 else h2 * min 2 (h - 1)

def nextRow (rowsU : List (List ℕ)) (n : ℕ) : List ℕ :=
  let getU (m j : ℕ) : ℕ := (rowsU.getD m []).getD j 0
  List.range (n + 1) |>.map fun h =>
    if h == 0 then 0
    else
      let t := n - h
      let cliqueEdges := h * (h - 1) / 2
      let cap :=
        if t == 0 then cliqueEdges
        else
          let maxH2 := min t h
          let best := (List.range maxH2).foldl (fun acc idx =>
            let h2 := idx + 1
            let rem := t - h2
            let val := crossCliqueCap h h2 + rem * min 2 (h - 1) + getU t h2
            max acc val) 0
          cliqueEdges + best
      findWedgeCap n h cap

def buildTableU : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
    let prev := buildTableU n
    prev ++ [nextRow prev (n + 1)]

def tableU18 : List (List ℕ) := buildTableU 18

def U_sharp (n h : ℕ) : ℕ := (tableU18.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp at n = 18. -/
theorem U_sharp_18_values :
    U_sharp 18 1 = 0 ∧ U_sharp 18 2 = 61 ∧ U_sharp 18 3 = 69 ∧
    U_sharp 18 4 = 78 ∧ U_sharp 18 5 = 83 ∧ U_sharp 18 6 = 80 ∧
    U_sharp 18 7 = 78 ∧ U_sharp 18 8 = 78 ∧ U_sharp 18 9 = 84 ∧
    U_sharp 18 10 = 89 ∧ U_sharp 18 11 = 90 ∧ U_sharp 18 12 = 93 ∧
    U_sharp 18 13 = 98 ∧ U_sharp 18 14 = 105 ∧ U_sharp 18 15 = 114 ∧
    U_sharp 18 16 = 125 ∧ U_sharp 18 17 = 138 ∧ U_sharp 18 18 = 153 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 18, k = 5. -/
theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 9 7 = 26 ∧ W_sharp 10 7 = 30 ∧
    U_sharp 10 8 = 33 ∧ W_sharp 11 7 = 35 ∧ W_sharp 12 6 = 41 ∧
    W_sharp 14 6 = 54 ∧ W_sharp 15 6 = 60 ∧ W_sharp 16 6 = 67 := by
  decide

/-- Global variance test at (n, k) = (18, 5), D = 23: 2*5*13*e ≤ 18*23^2 iff e ≤ 73. -/
theorem global_variance_18_5 (e : ℕ) (he : e ≤ 73) :
    2 * 5 * (18 - 5) * e ≤ 18 * 23 ^ 2 := by
  omega

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {11, ..., 18}. -/
def testRankOne (n k h u : ℕ) : Bool :=
  let D := n - k + k * (k - 1) / 2
  let m := max k (n - k)
  (List.range 20).any fun idx =>
    let j := idx + 1
    let lhs_d := 10 * n * D
    let sub_d := j * h * m
    if sub_d > lhs_d then false
    else
      let d := lhs_d - sub_d
      let pos := 200 * n * u + j * j * h * h * (n - 1)
      let neg := 20 * j * n * h * (h - 1)
      decide (k * (n - k) * (pos - neg) ≤ d * d)

theorem phase2_closes_h_ge_11 :
    (List.range 8).all (fun idx =>
      let h := idx + 11
      testRankOne 18 5 h (U_sharp 18 h)) = true := by
  decide

/-! ## Shared AM-GM Helpers -/

lemma am_gm_quad (x y c : ℝ) (hc : 0 < c) :
    2 * x * y ≤ x ^ 2 / c + c * y ^ 2 := by
  have h : 0 ≤ (x - c * y) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have heq : x ^ 2 / c + c * y ^ 2 - 2 * x * y = (x - c * y) ^ 2 / c := by
    field_simp
    ring
  linarith

lemma am_gm_quarter (x y c : ℝ) (hc : 0 < c) :
    x * y ≤ x ^ 2 / (4 * c) + c * y ^ 2 := by
  have h : 0 ≤ (x - 2 * c * y) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have heq : x ^ 2 / (4 * c) + c * y ^ 2 - x * y = (x - 2 * c * y) ^ 2 / (4 * c) := by
    field_simp
    ring
  linarith

/-! ## 2. Dimension-independent closure of h = 10 -/

/-- Subcase h = 10, h2 = 8 (two disjoint cliques of sizes 10 and 8):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 13 for all (σ1, σ2) ∈ {±1}^2, and
    S_5(A_off) ≤ √(5 * e_cross) ≤ √80 < 10, so S_5(A) ≤ 13 + √80 < 23. -/
theorem h10_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 16) :
    13 + s_off ≤ 23 := by
  nlinarith

/-- Subcase h = 10, h2 ≤ 7 (t = 8, e_ext ≤ 23): constant term under (α, β, γ) = (3, 5, 3). -/
lemma h10_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 10) / 3 + (2 * t2 + 9 * t1 / 10) / 5 + (2 * e_ext) / (4 * 3) ≤ 211 / 30 := by
  linarith

lemma h10_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 9 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 9) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 23 := by
  have h1 : 0 ≤ (43 / 72 : ℝ) * (p0 + (27 / 43) * p - 63 / 43) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 43 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (360 / 43 : ℝ) * (1 - p) := by linarith
  have hid :
      23 - (p * 9 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 9) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (43 / 72) * (p0 + (27 / 43) * p - 63 / 43) ^ 2 +
      (6 / 43) * (1 - p) ^ 2 + (360 / 43) * (1 - p) + 707 / 1290 := by
    ring
  linarith

lemma h10_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-9) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 9) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 23 := by
  have h1 : 0 ≤ (43 / 72 : ℝ) * (p0 + (27 / 43) * p - 135 / 43) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 43 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (456 / 43 : ℝ) * p := by linarith
  have hid :
      23 - (p * (-9) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 9) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (43 / 72) * (p0 + (27 / 43) * p - 135 / 43) ^ 2 +
      (6 / 43) * p ^ 2 + (456 / 43) * p + 5747 / 1290 := by
    ring
  linarith

theorem h10_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 10)
    (hB : B_norm ^ 2 = 2 * t2 + 9 * t1 / 10)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 9)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 9 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 23 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h10_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h10_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h10_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 3. Dimension-independent closure of h = 9 -/

/-- Subcase h = 9, h2 = 9 (two disjoint 9-cliques): Lemma A gives e_cross ≤ 9,
    so S_5(A) ≤ 13 + √45 < 23. -/
theorem h9_two_9cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 9) :
    13 + s_off ≤ 23 := by
  nlinarith

/-- Subcase h = 9, h2 = 8, Subcase A (e(C1, C2) ≤ 8):
    Covers all mixed star/co-star pairs, |S1 ∩ S2| ≤ r - 2 (at most 4 cross edges),
    and star-star / co-star-co-star pairs without a bridge facet.
    With the leftover facet v contributing a 0 eigenvalue to A_{C1} ⊕ A_{C2} ⊕ 0,
    S_5(A_{C1} ⊕ A_{C2} ⊕ 0) ≤ max(13, 12, 11, 5) = 13 across all (σ1, σ2) ∈ {±1}^2;
    e(C1, E) = e(C1, C2) + d(v, C1) ≤ 8 + 2 = 10 gives S_5(A_bip) ≤ √50;
    and d(v, C2) ≤ 2 gives S_5(A_star(v, C2)) ≤ √2.
    By Ky Fan, S_5(A) ≤ 13 + √50 + √2 = 13 + 6√2 < 23 (since 72 < 100 = 10^2). -/
theorem h9_h2_eq8_subcaseA_kyfan (s_bip s_star : ℝ)
    (hbip0 : 0 ≤ s_bip) (hstar0 : 0 ≤ s_star)
    (hbip : s_bip ^ 2 ≤ 50) (hstar : s_star ^ 2 ≤ 2) :
    13 + s_bip + s_star ≤ 23 := by
  have hprod : (s_bip * s_star) ^ 2 ≤ 100 := by
    have : (s_bip * s_star) ^ 2 = s_bip ^ 2 * s_star ^ 2 := by ring
    nlinarith
  have h2 : s_bip * s_star ≤ 10 := by nlinarith
  have hsq : (s_bip + s_star) ^ 2 ≤ 72 := by nlinarith
  nlinarith

/-- Subcase h = 9, h2 = 8, Subcase B (e(C1, C2) > 8, bridge facet f1 ∈ C1 touching all 8 of C2):
    Exact quadratic roots of the 3×3 quotient matrices of A_0 (two 9-cliques C1 and C2 ∪ {f1}
    sharing only f1, plus isolated v) for all sign patterns (σ1, σ2) ∈ {±1}^2:
    - (+1, +1): λ^2 - 7λ - 16 = 0 => λ_max = (7 + √113)/2, top-5 sum = (17 + √113)/2.
    - (+1, -1) & (-1, +1): λ^2 - 65 = 0 => λ_max = √65, top-5 sum = 4 + √65.
    - (-1, -1): λ^2 + 7λ - 16 = 0 => λ_max = (-7 + √113)/2, top-5 sum = (1 + √113)/2. -/
theorem h9_h2_eq8_subcaseB_charpoly (r113 r65 : ℝ)
    (hr113 : r113 ^ 2 = 113) (hr65 : r65 ^ 2 = 65) :
    ((7 + r113) / 2) ^ 2 - 7 * ((7 + r113) / 2) - 16 = 0 ∧
    (7 + r113) / 2 + 7 + 0 - 1 - 1 = (17 + r113) / 2 ∧
    r65 ^ 2 - 65 = 0 ∧
    ((-7 + r113) / 2) ^ 2 + 7 * ((-7 + r113) / 2) - 16 = 0 ∧
    (-7 + r113) / 2 + 1 + 1 + 1 + 1 = (1 + r113) / 2 := by
  refine ⟨?_, by ring, ?_, ?_, by ring⟩ <;> nlinarith

/-- Subcase h = 9, h2 = 8, Subcase B Ky Fan closure across all 4 sign patterns (σ1, σ2) ∈ {±1}^2:
    A = A_0 + A_match + A_star(v) with S_5(A_match) ≤ min(5, q) ≤ 5 (matching of q ≤ 8 edges)
    and S_5(A_star(v)) = √d(v) ≤ √4 = 2 (since d(v, C1) ≤ 2 and d(v, C2) ≤ 2).
    All 4 sign patterns satisfy S_5(A) ≤ (31 + √113)/2 < 23 (since 113 < 225 = 15^2). -/
theorem h9_h2_eq8_subcaseB_kyfan (r113 r65 s_match s_star : ℝ)
    (hr113 : r113 ^ 2 = 113) (hr65 : r65 ^ 2 = 65)
    (hmatch : s_match ≤ 5) (hstar : s_star ^ 2 ≤ 4) :
    (17 + r113) / 2 + s_match + s_star ≤ 23 ∧
    (4 + r65) + s_match + s_star ≤ 23 ∧
    (1 + r113) / 2 + s_match + s_star ≤ 23 := by
  have hstar_ub : s_star ≤ 2 := by nlinarith
  have hr113_ub : r113 ≤ 15 := by nlinarith
  have hr65_ub : r65 ≤ 12 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Subcase h = 9, h2 ≤ 7 (t = 9, e_ext ≤ 26): constant term under (α, β, γ) = (3, 5, 3). -/
lemma h9_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26) :
    (t1 / 9) / 3 + (2 * t2 + 8 * t1 / 9) / 5 + (2 * e_ext) / (4 * 3) ≤ 119 / 15 := by
  linarith

lemma h9_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 8 - p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 8) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 23 := by
  have h1 : 0 ≤ (7 / 12 : ℝ) * (p0 + (4 / 7) * p - 8 / 7) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 7 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (51 / 7 : ℝ) * (1 - p) := by linarith
  have hid :
      23 - (p * 8 - p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 8) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (7 / 12) * (p0 + (4 / 7) * p - 8 / 7) ^ 2 +
      (1 / 7) * (1 - p) ^ 2 + (51 / 7) * (1 - p) + 22 / 105 := by
    ring
  linarith

lemma h9_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-8) + p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 8) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 23 := by
  have h1 : 0 ≤ (7 / 12 : ℝ) * (p0 + (4 / 7) * p - 20 / 7) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 7 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (67 / 7 : ℝ) * p := by linarith
  have hid :
      23 - (p * (-8) + p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 8) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (7 / 12) * (p0 + (4 / 7) * p - 20 / 7) ^ 2 +
      (1 / 7) * p ^ 2 + (67 / 7) * p + 382 / 105 := by
    ring
  linarith

theorem h9_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26)
    (hw : w_norm ^ 2 = t1 / 9)
    (hB : B_norm ^ 2 = 2 * t2 + 8 * t1 / 9)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 8)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 9 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 8 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 23 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h9_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h9_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h9_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 4. Dimension-independent closure of h = 8 -/

/-- Subcase h = 8, h2 = 8: Lemma A gives e_cross ≤ 8 + 4 = 12, and U_sharp 10 8 = 33,
    so e ≤ 28 + 12 + 33 = 73 (closed by global variance). -/
theorem h8_two_8cliques_closed (e_cross e_ext : ℕ)
    (hcross : e_cross ≤ 12) (hext : e_ext ≤ 33) :
    28 + e_cross + e_ext ≤ 73 := by
  omega

/-- Subcase h = 8, h2 ≤ 7, t1 ≥ 1 (t = 10, t1 + t2 ≤ 10, e_ext ≤ 30):
    constant term under (α, β, γ) = (3, 6, 3). -/
lemma h8_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 8) / 3 + (2 * t2 + 7 * t1 / 8) / 6 + (2 * e_ext) / (4 * 3) ≤ 131 / 16 := by
  linarith

lemma h8_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 7 - p0 + 131 / 16 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 23 := by
  have h1 : 0 ≤ (9 / 10 : ℝ) * (p0 + (1 / 3) * p - 10 / 9) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (89 / 15 : ℝ) * (1 - p) := by linarith
  have hid :
      23 - (p * 7 - p0 + 131 / 16 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (9 / 10) * (p0 + (1 / 3) * p - 10 / 9) ^ 2 +
      (1 / 5) * (1 - p) ^ 2 + (89 / 15) * (1 - p) + 49 / 720 := by
    ring
  linarith

lemma h8_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-7) + p0 + 131 / 16 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 23 := by
  have h1 : 0 ≤ (9 / 10 : ℝ) * (p0 + (1 / 3) * p - 20 / 9) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (25 / 3 : ℝ) * p := by linarith
  have hid :
      23 - (p * (-7) + p0 + 131 / 16 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (9 / 10) * (p0 + (1 / 3) * p - 20 / 9) ^ 2 +
      (1 / 5) * p ^ 2 + (25 / 3) * p + 413 / 144 := by
    ring
  linarith

/-- Rank-5 P_0 tightening (rank(P_0) ≤ min(k, h - 1) = 5 => r0 ≤ p0 - p0^2 / 5)
    with integer AM-GM (α, β, γ) = (3, 6, 3) closes h = 8, h2 ≤ 7, t1 ≥ 1. -/
theorem h8_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 8)
    (hB : B_norm ^ 2 = 2 * t2 + 7 * t1 / 8)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 7 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 23 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h8_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h8_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h8_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 8, h2 ≤ 7, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +7,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h8_t1_eq0_pos_exact_square (p0 : ℝ) :
    23 - (7 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h8_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    7 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 23 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h8_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Remaining 3 eigenvector branches for h = 8, t1 = 0 (e ≤ 78 => T'_cent ≤ 1770/17):
    - σ = +1, excluding u: (-35/17) + √(5*12*1770/17^2) ≤ 23 <=> 60*1770 ≤ 426^2.
    - σ = -1, excluding u: (+35/17) + √(5*12*1770/17^2) ≤ 23 <=> 60*1770 ≤ 356^2.
    - σ = -1, including u: (-7 + 28/17) + √(4*13*1770/17^2) ≤ 23 <=> 52*1770 ≤ 482^2. -/
theorem h8_t1_eq0_other_branches_closed :
    60 * 1770 ≤ 426 ^ 2 ∧ 60 * 1770 ≤ 356 ^ 2 ∧ 52 * 1770 ≤ 482 ^ 2 := by
  decide

/-! ## 5. Universal r ≥ 6, c ≥ 9 Inductive Link-Edge Chain for h ∈ {4, 5, 6} -/

/-- Linear upper bounds on W_sharp(n, min(n, 6)) for Lemmas 15, 16, 17, and m = 18. -/
theorem W_sharp_linear_bounds_h6 :
    ((List.range 13).all (fun idx =>
      let n := idx + 2
      decide (12 * W_sharp n (min n 6) + 94 ≤ 53 * n)) &&
     (List.range 14).all (fun idx =>
      let n := idx + 2
      decide (13 * W_sharp n (min n 6) + 105 ≤ 59 * n))) = true := by
  decide

/-- Base Lemma 15 (m = 15, r ≥ 3, c ≥ 7, cone-free, h ≤ 6): e ≤ 59. -/
theorem lemma15_private_vertex : W_sharp 14 6 + 5 ≤ 59 := by decide

theorem lemma15_no_private_vertex (r c e : ℕ)
    (hr : 3 ≤ r) (hc : 7 ≤ c)
    (hlink : 12 * r * e + 94 * (r + 1 + c) ≤ 53 * (15 * (r + 1))) :
    e ≤ 59 := by
  have hstrict : 12 * r * e < 12 * r * 60 := by omega
  have : e < 60 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Base Lemma 16 (m = 16, r ≥ 3, c ≥ 8, cone-free, h ≤ 6): e ≤ 64. -/
theorem lemma16_private_vertex :
    W_sharp 15 6 + 1 ≤ 64 ∧ 59 + 5 ≤ 64 := by
  decide

theorem lemma16_no_private_vertex (r c e : ℕ)
    (hr : 1 ≤ r) (hc : 8 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (16 * (r + 1))) :
    e ≤ 64 := by
  have hpos : 0 < 13 * r := by omega
  have hstrict : 13 * r * e < 13 * r * 65 := by omega
  have : e < 65 := (Nat.mul_lt_mul_left hpos).mp hstrict
  omega

/-- Auxiliary Lemma 16 at c ≥ 7 (m = 16, cone-free, h ≤ 6):
    e ≤ 66 for r ≥ 5, and e ≤ 65 for r ≥ 6. -/
theorem lemma16_c7_private_vertex : W_sharp 15 6 + 5 ≤ 65 := by decide

theorem lemma16_c7_no_private_r5 (r c e : ℕ)
    (hr : 5 ≤ r) (hc : 7 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (16 * (r + 1))) :
    e ≤ 66 := by
  have hstrict : 13 * r * e < 13 * r * 67 := by omega
  have : e < 67 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

theorem lemma16_c7_no_private_r6 (r c e : ℕ)
    (hr : 6 ≤ r) (hc : 7 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (16 * (r + 1))) :
    e ≤ 65 := by
  have hstrict : 13 * r * e < 13 * r * 66 := by omega
  have : e < 66 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Lemma 17 (m = 17, cone-free, h ≤ 6):
    - r ≥ 4, c ≥ 9: e ≤ 69 (both private and no-private).
    - r ≥ 5, c ≥ 8, no-private: e ≤ 69 (using Lemma 16 at r-1 ≥ 4, c ≥ 8). -/
theorem lemma17_private_vertex :
    W_sharp 16 6 + 1 ≤ 69 ∧ 64 + 5 ≤ 69 := by
  decide

theorem lemma17_no_private_c9 (r c e : ℕ)
    (hr : 1 ≤ r) (hc : 9 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (17 * (r + 1))) :
    e ≤ 69 := by
  have hpos : 0 < 13 * r := by omega
  have hstrict : 13 * r * e < 13 * r * 70 := by omega
  have : e < 70 := (Nat.mul_lt_mul_left hpos).mp hstrict
  omega

theorem lemma17_no_private_c8 (r c e : ℕ)
    (hr : 5 ≤ r) (hc : 8 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (17 * (r + 1))) :
    e ≤ 69 := by
  have hstrict : 13 * r * e < 13 * r * 70 := by omega
  have : e < 70 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Unified no-private-vertex closure at m = 18, h ∈ {4, 5, 6} for ALL r ≥ 6, c ≥ 9:
    n_x = 17 has e_x ≤ 69 (Lemma 17 at r-1 ≥ 5, c ≥ 9);
    n_x = 16 has e_x ≤ 64 (Lemma 16 after stripping s ≤ 1 cone vertex: r'' ≥ 4 ≥ 3, c'' ≥ 8);
    both fit 13 * e_x ≤ 59 * n_x - 105, giving 13*r*e ≤ 957*r + 957 - 105*c < 962*r => e ≤ 73. -/
theorem m18_link_caps_fit :
    13 * 64 + 105 ≤ 59 * 16 ∧ 13 * 69 + 105 ≤ 59 * 17 := by
  decide

theorem m18_h456_no_private_closed (r c e : ℕ)
    (hr : 6 ≤ r) (hc : 9 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (18 * (r + 1))) :
    e ≤ 73 := by
  have hstrict : 13 * r * e < 13 * r * 74 := by omega
  have : e < 74 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Private-vertex closure at m = 18 for h ∈ {4, 5} (all 4 branches give e ≤ 73)
    and upper bound e ≤ 75 ≤ 78 for h = 6 (all 4 branches), where F' = F \ {f}
    (m' = 17, connected because N_F(f) is a clique on f \ {x}).
    The 4 conjuncts correspond to:
    1. F' has s = 1 cone vertex y: d(f) ≤ 1; stripping y gives cone-free F'' (r'' ≥ 5, c'' ≥ 8)
       with e(F'') ≤ 66 + 5 = 71 (Lemma 17 at r ≥ 5, c ≥ 8), so e ≤ (66 + 5) + 1 = 72 ≤ 73.
    2. F' has s = 0 cone vertices (r' ≥ 6, c' ≥ 8) and no private vertex:
       Lemma 17 (`lemma17_no_private_c8`) gives e(F') ≤ 69, plus d(f) ≤ h - 1 (4 or 5).
    3. F' has s = 0 cone vertices and a private vertex f2 whose deletion F'' = F' \ {f2}
       (m'' = 16, r'' ≥ 6, c'' ≥ 7) has s'' = 0 cone vertices:
       Lemma 16' at r ≥ 6, c ≥ 7 gives e(F'') ≤ 65, plus d(f2) ≤ h - 1 and d(f) ≤ h - 1.
    4. F' has s = 0 cone vertices and a private vertex f2 whose deletion F'' = F' \ {f2}
       has s'' = 1 cone vertex: d(f2) ≤ 1 and e(F'') ≤ W_sharp 16 6 = 67, plus d(f) ≤ h - 1. -/
theorem m18_h45_private_vertex_closed :
    (66 + 5) + 1 ≤ 73 ∧ 69 + 4 ≤ 73 ∧ (65 + 4) + 4 ≤ 73 ∧ (W_sharp 16 6 + 1) + 4 ≤ 73 := by
  decide

theorem m18_h6_private_vertex_e_le_75 :
    (66 + 5) + 1 ≤ 73 ∧ 69 + 5 ≤ 75 ∧ (65 + 5) + 5 ≤ 75 ∧ (W_sharp 16 6 + 1) + 5 ≤ 75 := by
  decide

/-! ## 6. Spectral Negative-6-Clique Exclusion & Star-Clique Row-Partition Closure (h = 6, 7) -/

/-- Exact spectral variance budget at (m, k) = (18, 5), D = 23, e ≤ 78:
    If ∑_{i < 18} λ_i = 0, ∑_{i < 18} λ_i^2 = 2*e ≤ 156, and S = ∑_{i < 5} λ_i > 23,
    then no eigenvalue λ_j (j ≥ 5) can satisfy λ_j ≤ -5.
    In particular, no (r+2)-set can contain 6 facets (which would form a negative
    6-clique I_6 - J_6 with min eigenvalue -5, forcing λ_18 ≤ -5 by interlacing). -/
theorem spectral_no_neg_6clique_m18
    (lam : Fin 18 → ℝ) (e : ℝ) (he : e ≤ 78)
    (htr : (∑ i : Fin 18, lam i) = 0)
    (htr2 : (∑ i : Fin 18, (lam i) ^ 2) = 2 * e)
    (hS : 23 < ∑ i : Fin 5, lam (Fin.castAdd 13 i))
    (j : Fin 13) :
    -5 < lam (Fin.natAdd 5 j) := by
  let top : ℝ := ∑ i : Fin 5, lam (Fin.castAdd 13 i)
  let bot : ℝ := ∑ i : Fin 13, lam (Fin.natAdd 5 i)
  have hsplit1 : (∑ i : Fin 18, lam i) = top + bot := by
    simpa [top, bot] using Fin.sum_univ_add (a := 5) (b := 13) lam
  have hsplit2 :
      (∑ i : Fin 18, (lam i) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 13 i)) ^ 2) +
      (∑ i : Fin 13, (lam (Fin.natAdd 5 i)) ^ 2) := by
    simpa using Fin.sum_univ_add (a := 5) (b := 13) (fun i => (lam i) ^ 2)
  have hbot : bot = -top := by linarith
  have hsq_top :
      (∑ i : Fin 5, (lam (Fin.castAdd 13 i) - 23 / 5) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 13 i)) ^ 2) - 2 * (23 / 5) * top + 5 * (23 / 5) ^ 2 := by
    simp only [top, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have hsq_bot :
      (∑ i : Fin 13, (lam (Fin.natAdd 5 i) + 23 / 13) ^ 2) =
      (∑ i : Fin 13, (lam (Fin.natAdd 5 i)) ^ 2) + 2 * (23 / 13) * bot + 13 * (23 / 13) ^ 2 := by
    simp only [bot, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have htop_nn : 0 ≤ ∑ i : Fin 5, (lam (Fin.castAdd 13 i) - 23 / 5) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbot_ge : (lam (Fin.natAdd 5 j) + 23 / 13) ^ 2 ≤
      ∑ i : Fin 13, (lam (Fin.natAdd 5 i) + 23 / 13) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 13 => (lam (Fin.natAdd 5 i) + 23 / 13) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hbudget : (lam (Fin.natAdd 5 j) + 23 / 13) ^ 2 < 618 / 65 := by
    nlinarith [hsplit2, htr2, he, hbot, hS, hsq_top, hsq_bot, htop_nn, hbot_ge]
  by_contra hle
  have hle' : lam (Fin.natAdd 5 j) ≤ -5 := not_lt.mp hle
  have hcost : (1764 / 169 : ℝ) ≤ (lam (Fin.natAdd 5 j) + 23 / 13) ^ 2 := by
    nlinarith
  linarith

/-- Repeated-pair edge bound under no-negative-6-clique (p + j ≤ 5, j ≤ 2):
    a pair P occurring in p rows with j = |P ∩ H| contacts in C contributes
    p*j + C(p, 2) ≤ 3*p edges. -/
theorem repeated_pair_edge_bound (p j : ℕ) (hj : j ≤ 2) (hpj : p + j ≤ 5) :
    p * j + p * (p - 1) / 2 ≤ 3 * p := by
  have hp : p ≤ 5 := by omega
  interval_cases j <;> interval_cases p <;> omega

/-- Structurally recursive generator of all nonincreasing positive integer partitions
    of `total` with parts ≤ `maxPart`, using explicit `fuel`. -/
def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _, 0, _ => [[]]
  | _, _, 0 => []
  | fuel + 1, total + 1, maxPart + 1 =>
    let useMax :=
      if maxPart + 1 ≤ total + 1 then
        (partitionsFuel fuel (total + 1 - (maxPart + 1)) (maxPart + 1)).map
          (fun rest => (maxPart + 1) :: rest)
      else []
    useMax ++ partitionsFuel fuel (total + 1) maxPart

def partitions (total maxPart : ℕ) : List (List ℕ) :=
  partitionsFuel (total + maxPart + 1) total maxPart

/-- Star-clique row-partition edge upper bound for a primary star clique of size `h`,
    `z` exterior facets missing ≥ 2 core elements, and nonincreasing row sizes `rows`
    summing to `a = 18 - h - z`:
    e ≤ C(h,2) + ∑ C(s_i, 2) + min(3*a, 2*a + ∑ (i-1)*s_i) + z*(min(3,s_1) + min(3,s_2)) + C(z,2). -/
def rowUpperBound (h z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let cliqueEdges := h * (h - 1) / 2
  let internalRowEdges := rows.foldl (fun acc s => acc + s * (s - 1) / 2) 0
  let matchingBound := (rows.zipIdx).foldl (fun acc p => acc + p.2 * p.1) 0
  let contactsAndMatches := min (3 * a) (2 * a + matchingBound)
  let s1 := rows.getD 0 0
  let s2 := rows.getD 1 0
  let deepHits := min 3 s1 + min 3 s2
  cliqueEdges + internalRowEdges + contactsAndMatches + z * deepHits + z * (z - 1) / 2

/-- Check that every admissible row partition (ℓ + z ≥ 6) for (h, z) has rowUpperBound ≤ cap. -/
def checkRowPartitions (h z cap : ℕ) : Bool :=
  let a := 18 - h - z
  (partitions a a).all fun rows =>
    if rows.length + z ≥ 6 then decide (rowUpperBound h z rows ≤ cap) else true

/-- Cutoff on z from exterior cap W_sharp(18 - h, h):
    - h = 6: C(6,2) + 2*(12 - z) + 41 < 74 for z ≥ 4 (so z ≤ 3).
    - h = 7: C(7,2) + 2*(11 - z) + 35 < 74 for z ≥ 3 (so z ≤ 2).
    Note: `Nat` truncating subtraction in `12 - z` and `11 - z` is harmless because
    geometrically `z ≤ 18 - h` (so `z ≤ 12` for `h = 6` and `z ≤ 11` for `h = 7`),
    and for larger `z` the truncated value `0` still satisfies `< 74`. -/
theorem z_cutoffs_h6_h7 (z : ℕ) :
    (4 ≤ z → 15 + 2 * (12 - z) + 41 < 74) ∧
    (3 ≤ z → 21 + 2 * (11 - z) + 35 < 74) := by
  omega

/-- Sanity check that `partitions` enumerates every integer partition without fuel exhaustion:
    p(9) = 30, p(10) = 42, p(11) = 56, p(12) = 77. -/
theorem partitions_counts_verified :
    (partitions 9 9).length = 30 ∧
    (partitions 10 10).length = 42 ∧
    (partitions 11 11).length = 56 ∧
    (partitions 12 12).length = 77 := by
  decide

/-- Complete star-clique row-partition closure of h = 6 (all z ∈ {0, 1, 2, 3}: e ≤ 72 < 74)
    and h = 7 (all z ∈ {0, 1, 2}: e ≤ 70 < 74) for all connected cone-free r ≥ 6. -/
theorem row_partition_closure_h6_h7 :
    checkRowPartitions 6 0 72 = true ∧
    checkRowPartitions 6 1 72 = true ∧
    checkRowPartitions 6 2 71 = true ∧
    checkRowPartitions 6 3 72 = true ∧
    checkRowPartitions 7 0 69 = true ∧
    checkRowPartitions 7 1 70 = true ∧
    checkRowPartitions 7 2 69 = true := by
  decide

end AlanLewM18K5

#print axioms AlanLewM18K5.U_sharp_18_values
#print axioms AlanLewM18K5.W_sharp_critical_values
#print axioms AlanLewM18K5.global_variance_18_5
#print axioms AlanLewM18K5.phase2_closes_h_ge_11
#print axioms AlanLewM18K5.h10_two_cliques_kyfan
#print axioms AlanLewM18K5.h10_full_3block_closed
#print axioms AlanLewM18K5.h9_two_9cliques_kyfan
#print axioms AlanLewM18K5.h9_h2_eq8_subcaseA_kyfan
#print axioms AlanLewM18K5.h9_h2_eq8_subcaseB_charpoly
#print axioms AlanLewM18K5.h9_h2_eq8_subcaseB_kyfan
#print axioms AlanLewM18K5.h9_full_3block_closed
#print axioms AlanLewM18K5.h8_two_8cliques_closed
#print axioms AlanLewM18K5.h8_t1_ge1_3block_closed
#print axioms AlanLewM18K5.h8_t1_eq0_pos_exact_square
#print axioms AlanLewM18K5.h8_t1_eq0_pos_p1_closed
#print axioms AlanLewM18K5.h8_t1_eq0_other_branches_closed
#print axioms AlanLewM18K5.W_sharp_linear_bounds_h6
#print axioms AlanLewM18K5.lemma15_private_vertex
#print axioms AlanLewM18K5.lemma15_no_private_vertex
#print axioms AlanLewM18K5.lemma16_private_vertex
#print axioms AlanLewM18K5.lemma16_no_private_vertex
#print axioms AlanLewM18K5.lemma16_c7_private_vertex
#print axioms AlanLewM18K5.lemma16_c7_no_private_r5
#print axioms AlanLewM18K5.lemma16_c7_no_private_r6
#print axioms AlanLewM18K5.lemma17_private_vertex
#print axioms AlanLewM18K5.lemma17_no_private_c9
#print axioms AlanLewM18K5.lemma17_no_private_c8
#print axioms AlanLewM18K5.m18_link_caps_fit
#print axioms AlanLewM18K5.m18_h456_no_private_closed
#print axioms AlanLewM18K5.m18_h45_private_vertex_closed
#print axioms AlanLewM18K5.m18_h6_private_vertex_e_le_75
#print axioms AlanLewM18K5.spectral_no_neg_6clique_m18
#print axioms AlanLewM18K5.repeated_pair_edge_bound
#print axioms AlanLewM18K5.z_cutoffs_h6_h7
#print axioms AlanLewM18K5.partitions_counts_verified
#print axioms AlanLewM18K5.row_partition_closure_h6_h7
