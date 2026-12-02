import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Exact Zero-Float Closure of Alan Lew Conjecture 1.5 at (m, k) = (23, 5)

Kernel-verified arithmetic, recursive, spectral, Hermitian-matrix, wedge-refined
convex-hull coordinate-cut, and real-algebraic certificates eliminating the exact
first open case `(m = 23, k = 5, D = 28, e ≥ 101, h ∈ {1, ..., 23})` of Alan Lew's
Conjecture 1.5, pushing the universal cutoff `N(5)` from `22` to `23` in every
dimension `r ≥ 1`.

Formalization scope (Tier A matrix theorems vs. Tier B scalar/combinatorial certificates):
- **Tier A (full Hermitian matrix theorems on `Matrix (Fin 23) (Fin 23) ℝ`):**
  `single_pos_clique_matrix_closure_m23`, `single_neg_clique_matrix_closure_m23`,
  `mixed_sign_cliques_matrix_closure_m23`, `two_cliques_matrix_closure_m23`,
  `h345_third_moment_matrix_le109`, `h6_third_moment_matrix_q6_le107`,
  `h6_third_moment_matrix_q5_le105`, and `h6_third_moment_matrix_q4_le103` prove
  `S_5(A) ≤ 28` directly from spectral properties of a real symmetric 23×23 matrix `A`
  under explicit hypotheses (zero diagonal, `SignedCliqueBlock`, trace moments).
- **Tier B (scalar, real-algebraic, and combinatorial certificates):**
  The `U_sharp`/`W_sharp` recurrences, `global_variance_23_5`, `testRankOne`, the
  scalar spectral / energy-threshold / `h = 13` Ky Fan, 3-block AM-GM, and
  centered-moment inequalities, the exterior-cut and uniform row-partition/bootstrap
  checks (`ext_cut_caps_h8_h7`, `bootstrap_closure_h*`), the coordinate-cut induction
  certificates (`h6_coord_cut_caps_m23`, `coord_cut_bounds_m23`,
  `coord_cut_finish_m23`), and the positive-triangle / `r_6` caps
  (`h6_coface_r6_bound_m23`, `h6_positive_triangle_caps_m23`,
  `h345_positive_triangle_cap_m23`) are proved as exact real- or natural-number
  theorems. Their link to a concrete signed adjacency matrix `A(F)` — together with
  the minimal-counterexample reduction to a connected cone-free family with `r ≥ 6`
  and `c = |V| - (r + 1) ≥ 9` (`|V| ≥ 16`), established by Kothari–Tudose (2026)
  (`r = 1`), the companion manuscript (`paper.tex`) Theorem 1.1 (`r ∈ {2, 3, 4, 5}`),
  and Theorem 1.2(b) (`c ≤ 8`), as well as facet-removal counts, line-graph
  row-partition geometry, and the triangle-count bridge for `tr(A^3)` — is carried in
  `AlanLewPhase2` / `AlanLewM20K5` and the accompanying manuscript.

Components kernel-verified below (complete proofs, no floating point, finite
maxHeartbeats, standard axioms only):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to `n = 23`, global variance (`e ≤ 100 → 180*e ≤ 23*28^2`, closing
   `h ∈ {1, 2}`), and Phase 2 Theorem 7 rank-one subtraction (`testRankOne`,
   closing `h ∈ {16..23}`).
2. Unified Hermitian Matrix Theorems on `Matrix (Fin 23) (Fin 23) ℝ` using
   `SignedCliqueBlock A C σ s` (`s_i^2 = 1`, `A_{ij} = σ s_i s_j`), valid under
   arbitrary facet orientations:
   - `single_pos_clique_matrix_closure_m23`
   - `single_neg_clique_matrix_closure_m23`
   - `mixed_sign_cliques_matrix_closure_m23` (independent gauges `s, t`; valid even
     for non-disjoint star/coface overlaps `|C ∩ D| = 2`)
   - `two_cliques_matrix_closure_m23` (requires `Disjoint C D`)
3. Dimension-independent closures of `h ∈ {15, 14, 13}` (all `r ≥ 1`):
   - `h = 15`: two-clique (`h2 = 8`: `e ≤ 149 ≤ 152`) + single-pos (`h2 ≤ 7`: `e ≤ 144 ≤ 144`).
   - `h = 14`: two-clique (`h2 ∈ {9, 8, 7}`) + single-pos (`h2 ≤ 6`: `e ≤ 133 ≤ 134`).
   - `h = 13`: Ky Fan (`h2 = 10`: `18 + √100 = 28`) + two-clique (`h2 ∈ {9, 8, 7}`) +
     3-block AM-GM `(3, 11/2, 3)` (`t1 ≥ 1`) + exact eigenvector `u` (`12σ`) with exact
     perfect square `28 - Q(p0) = (21/20)*(p0 - 2/3)^2 ≥ 0` and 3 centered branches (`t1 = 0`).
4. Uniform Row-Partition + Exterior Wedge-Cut Bootstrap Closure of `h ∈ {12, 11, 10, 9, 8, 7}`
   (connected cone-free `r ≥ 6, c ≥ 9`; zero hand-coded profile exceptions):
   - `h = 12`: co-star `143 ≤ 147`; star `q ≤ 11, j ≤ 11 => 132 => q ≤ 7, j ≤ 9 => 115 ≤ 118`.
   - `h = 11`: co-star `129 ≤ 137`; star `q ≤ 10, j ≤ 10 => 121 => q ≤ 6, j ≤ 9 => 110 ≤ 112`.
   - `h = 10`: co-star `121 ≤ 129`; star `q ≤ 9, j ≤ 10 => 114 => q ≤ 6, j ≤ 8 => 109 => q ≤ 4, j ≤ 7 => 105 ≤ 107`.
   - `h = 9`: co-star `119 ≤ 122`; star `q ≤ 8, j ≤ 9 => 110 => q ≤ 5, j ≤ 9 => 106 => q ≤ 4, j ≤ 7 => 102 ≤ 103`.
   - `h = 8`: `q ≤ 8 => 111 => q ≤ 7 => 108 => q ≤ 6 => 107 => q ≤ 5 (ext-cut 61) => 104 => q ≤ 4 (ext-cut 61) => 103 => q ≤ 4, j ≤ 7 (ext-cut 61) => 101 ≤ 101`.
   - `h = 7`: `q ≤ 7 => 108 => q ≤ 6 => 106 => q ≤ 5 (ext-cut 64) => 103 => q ≤ 4 (ext-cut 62) => 101 => q ≤ 3 (ext-cut 60) => 97 ≤ 100`.
5. Wedge-Refined Asymmetric Coordinate-Cut + Third-Moment Coface-Exclusion Closure of `h = 6`
   (connected cone-free `r ≥ 6, c ≥ 9`):
   - `C_6(23) = 107` (excluded with `q = 6`-coface: `r_6 ≤ 6`, `negTri ≥ 20`, `tr(A^3) ≤ 684 < 695.486`).
   - `C_5(23) = 105` (excluded with `q = 5`-coface: `r_6 ≤ 6`, `negTri ≥ 10`, `tr(A^3) ≤ 726 < 734.457`).
   - `C_4(23) = 103` (excluded with `q = 4`-coface: `r_6 ≤ 6`, `negTri ≥ 4`, `tr(A^3) ≤ 762 < 769.875`).
   - `C_3(23) = 98 ≤ 100` (closed by global variance).
6. Universal Closure of `h = 3` (all `r ≥ 1`) and `h ∈ {4, 5}` (connected cone-free `r ≥ 6, c ≥ 9`):
   - Coordinate-cut strong induction gives `C(17..23) = 75, 79, 84, 90, 97, 101, 106`.
   - Full Hermitian matrix Third-Moment Spectral Theorem (`h345_third_moment_matrix_le109`):
     closes ALL `e ≤ 109` in every dimension `r ≥ 1` (`T_+ ≤ 105 => tr(A^3) ≤ 630 < 2644639/4050 ≈ 652.997`).
-/

namespace AlanLewM23K5

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 23 -/

def wedgeOk (n h u : ℕ) : Bool :=
  decide (2 * u * u + 7 * n * u ≤ 2 * n * h * u + 2 * n * n * (n - 1))

def findWedgeCap (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | cap + 1 => if wedgeOk n h (cap + 1) then cap + 1 else findWedgeCap n h cap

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

def tableU23 : List (List ℕ) := buildTableU 23

def U_sharp (n h : ℕ) : ℕ := (tableU23.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

set_option maxRecDepth 100000 in
/-- Exact kernel-checked values of U_sharp at n = 23. -/
theorem U_sharp_23_values :
    U_sharp 23 1 = 0 ∧ U_sharp 23 2 = 92 ∧ U_sharp 23 3 = 102 ∧
    U_sharp 23 4 = 113 ∧ U_sharp 23 5 = 125 ∧ U_sharp 23 6 = 124 ∧
    U_sharp 23 7 = 120 ∧ U_sharp 23 8 = 118 ∧ U_sharp 23 9 = 119 ∧
    U_sharp 23 10 = 121 ∧ U_sharp 23 11 = 129 ∧ U_sharp 23 12 = 143 ∧
    U_sharp 23 13 = 143 ∧ U_sharp 23 14 = 145 ∧ U_sharp 23 15 = 149 ∧
    U_sharp 23 16 = 155 ∧ U_sharp 23 17 = 163 ∧ U_sharp 23 18 = 173 ∧
    U_sharp 23 19 = 185 ∧ U_sharp 23 20 = 199 ∧ U_sharp 23 21 = 215 ∧
    U_sharp 23 22 = 233 ∧ U_sharp 23 23 = 253 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 23, k = 5. -/
theorem W_sharp_critical_values :
    U_sharp 8 8 = 28 ∧ W_sharp 8 7 = 23 ∧
    U_sharp 9 9 = 36 ∧ U_sharp 9 8 = 30 ∧ U_sharp 9 7 = 26 ∧ W_sharp 9 6 = 24 ∧
    U_sharp 10 10 = 45 ∧ U_sharp 10 9 = 38 ∧ U_sharp 10 8 = 33 ∧ U_sharp 10 7 = 30 ∧ W_sharp 10 6 = 30 ∧
    W_sharp 17 5 = 75 := by
  decide

/-- Global variance test at (n, k) = (23, 5), D = 28: 2*5*18*e ≤ 23*28^2 iff e ≤ 100. -/
theorem global_variance_23_5 (e : ℕ) (he : e ≤ 100) :
    2 * 5 * (23 - 5) * e ≤ 23 * 28 ^ 2 := by
  omega

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {16, ..., 23}. -/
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

theorem phase2_closes_h_ge_16 :
    (List.range 8).all (fun idx =>
      let h := idx + 16
      testRankOne 23 5 h (U_sharp 23 h)) = true := by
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

/-! ## 2. Unified Single-Clique, Mixed-Sign, & Asymmetric Two-Clique Hermitian Matrix Theorems at m = 23 -/

abbrev I23 := Fin 23

def topFiveTerm (d : I23 → ℝ) (i : I23) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I23 → ℝ) : ℝ := ∑ i, topFiveTerm d i

/-- Spectral quadratic-center lemma for a single positive clique at (m, k) = (23, 5), D = 28:
    If d_0 ≥ P (with 28/5 ≤ P ≤ 28) and ∑ d_i^2 ≤ P^2 + (28 - P)^2/4 + 392/9,
    then S5 d ≤ 28. -/
theorem single_pos_clique_spectral_m23 (d : I23 → ℝ) (P : ℝ)
    (hP_lo : 28 / 5 ≤ P) (hP_hi : P ≤ 28)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (28 - P) ^ 2 / 4 + 392 / 9)
    (h0 : P ≤ d 0) :
    S5 d ≤ 28 := by
  let c : I23 → ℝ := fun i =>
    if i = 0 then P else if i.val < 5 then (28 - P) / 4 else -(14 / 9)
  have point (i : I23) :
      -(28 / 9) * d i + (2 * ((28 - P) / 4 + 14 / 9)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (28 - P) / 4)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₅, ↓reduceIte,
        mul_zero, add_zero]
    · nlinarith [sq_nonneg (d i - (28 - P) / 4)]
    · nlinarith [sq_nonneg (d i + 14 / 9)]
  have cost : ∑ i : I23, (c i) ^ 2 = P ^ 2 + (28 - P) ^ 2 / 4 + 392 / 9 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Refined asymmetric spectral quadratic-center lemma for two positive cliques at
    (m, k) = (23, 5), D = 28:
    If d_0 ≥ P1, d_0 + d_1 ≥ P1 + P2 (with P1 ≥ P2 ≥ (28 - P1 - P2)/3 and P1 + P2 ≤ 28)
    and ∑ d_i^2 ≤ P1^2 + P2^2 + (28 - P1 - P2)^2/3 + 392/9, then S5 d ≤ 28. -/
theorem two_pos_cliques_asymm_spectral_m23 (d : I23 → ℝ) (P1 P2 : ℝ)
    (h12 : P2 ≤ P1) (h2c : 28 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 ≤ 28)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (28 - P1 - P2) ^ 2 / 3 + 392 / 9)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) :
    S5 d ≤ 28 := by
  let c : I23 → ℝ := fun i =>
    if i = 0 then P1
    else if i = 1 then P2
    else if i.val < 5 then (28 - P1 - P2) / 3
    else -(14 / 9)
  have point (i : I23) :
      -(28 / 9) * d i + (2 * ((28 - P1 - P2) / 3 + 14 / 9)) * topFiveTerm d i +
        (if i = 0 then (2 * (P1 - P2)) * d i else 0) +
        (if i = 0 then (2 * (P2 - (28 - P1 - P2) / 3)) * d i else 0) +
        (if i = 1 then (2 * (P2 - (28 - P1 - P2) / 3)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
        Fin.zero_ne_one, add_zero]
      nlinarith [sq_nonneg (d 0 - P1)]
    by_cases h₁ : i = 1
    · subst i
      simp only [topFiveTerm, c, Fin.val_one, Nat.one_lt_succ_succ, ↓reduceIte, h₀,
        add_zero]
      nlinarith [sq_nonneg (d 1 - P2)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₁, h₅, ↓reduceIte,
        mul_zero, add_zero]
    · nlinarith [sq_nonneg (d i - (28 - P1 - P2) / 3)]
    · nlinarith [sq_nonneg (d i + 14 / 9)]
  have cost : ∑ i : I23, (c i) ^ 2 = P1 ^ 2 + P2 ^ 2 + (28 - P1 - P2) ^ 2 / 3 + 392 / 9 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for ≥ 1 negative clique at (m, k) = (23, 5), D = 28:
    If d_22 ≤ -L (with 14/9 ≤ L ≤ 28) and ∑ d_i^2 ≤ 784/5 + L^2 + (28 - L)^2/17,
    then S5 d ≤ 28. -/
theorem neg_clique_spectral_closure_m23 (d : I23 → ℝ) (L : ℝ)
    (hL_lo : 14 / 9 ≤ L) (hL_hi : L ≤ 28)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 784 / 5 + L ^ 2 + (28 - L) ^ 2 / 17)
    (neg : d 22 ≤ -L) :
    S5 d ≤ 28 := by
  let c : I23 → ℝ := fun i =>
    if i = 22 then -L else if i.val < 5 then 28 / 5 else -(28 - L) / 17
  have point (i : I23) :
      -(2 * (28 - L) / 17) * d i + (2 * (28 / 5 + (28 - L) / 17)) * topFiveTerm d i -
        (if i = 22 then (2 * (L - (28 - L) / 17)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h : i = 22
    · subst i
      simp only [topFiveTerm, c, ↓reduceIte]
      have h22 : ¬((22 : I23).val < 5) := by decide
      simp only [h22, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 22 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h, h₅, ↓reduceIte, mul_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - 28 / 5)]
    · nlinarith [sq_nonneg (d i + (28 - L) / 17)]
  have cost : ∑ i : I23, (c i) ^ 2 = 784 / 5 + L ^ 2 + (28 - L) ^ 2 / 17 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for mixed-sign cliques (+, -) at (m, k) = (23, 5), D = 28:
    If d_0 ≥ P (28/5 ≤ P < 28), d_22 ≤ -L (14/9 ≤ L ≤ 28), and
    ∑ d_i^2 ≤ P^2 + (28 - P)^2/4 + L^2 + (28 - L)^2/17, then S5 d ≤ 28. -/
theorem mixed_sign_cliques_spectral_m23 (d : I23 → ℝ) (P L : ℝ)
    (hP_lo : 28 / 5 ≤ P) (hP_hi : P < 28)
    (hL_lo : 14 / 9 ≤ L) (hL_hi : L ≤ 28)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (28 - P) ^ 2 / 4 + L ^ 2 + (28 - L) ^ 2 / 17)
    (h0 : P ≤ d 0) (h22 : d 22 ≤ -L) :
    S5 d ≤ 28 := by
  let c : I23 → ℝ := fun i =>
    if i = 0 then P
    else if i = 22 then -L
    else if i.val < 5 then (28 - P) / 4
    else -(28 - L) / 17
  have point (i : I23) :
      -(2 * (28 - L) / 17) * d i + (2 * ((28 - P) / 4 + (28 - L) / 17)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (28 - P) / 4)) * d i else 0) -
        (if i = 22 then (2 * (L - (28 - L) / 17)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have h022 : (0 : I23) ≠ 22 := by decide
      simp only [h022, ↓reduceIte, sub_zero]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₂₂ : i = 22
    · subst i
      simp only [topFiveTerm, c, h₀, ↓reduceIte]
      have h22lt : ¬((22 : I23).val < 5) := by decide
      simp only [h22lt, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 22 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₂₂, h₅, ↓reduceIte,
        mul_zero, add_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - (28 - P) / 4)]
    · nlinarith [sq_nonneg (d i + (28 - L) / 17)]
  have cost : ∑ i : I23, (c i) ^ 2 = P ^ 2 + (28 - P) ^ 2 / 4 + L ^ 2 + (28 - L) ^ 2 / 17 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  have h1 : 0 ≤ (P - (28 - P) / 4) * (d 0 - P) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (L - (28 - L) / 17) * (-L - d 22) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (28 - P) / 4 + (28 - L) / 17 := by linarith
  unfold S5
  nlinarith

private abbrev V23 := EuclideanSpace ℝ I23
private noncomputable def rawSignedVec (C : Finset I23) (s : I23 → ℝ) : V23 :=
  ∑ i ∈ C, s i • EuclideanSpace.basisFun I23 ℝ i
private noncomputable def unitSignedVec (C : Finset I23) (s : I23 → ℝ) : V23 :=
  ‖rawSignedVec C s‖⁻¹ • rawSignedVec C s

/-- Signed clique block in arbitrary facet-orientation gauge `s : I23 → {±1}`:
    `A i j = σ * s i * s j` for distinct `i, j ∈ C` and `0` on the diagonal.
    Unlike an unsigned constant-sign block, this remains satisfiable even when a
    star `C` (`σ = +1`) and a coface `D` (`σ = -1`) overlap in 2 facets (`|C ∩ D| = 2`). -/
def SignedCliqueBlock (A : Matrix I23 I23 ℝ) (C : Finset I23) (σ : ℝ) (s : I23 → ℝ) : Prop :=
  (∀ i ∈ C, s i ^ 2 = 1) ∧ ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else σ * s i * s j

private theorem rawSignedVec_sq (C : Finset I23) (s : I23 → ℝ) (hs : ∀ i ∈ C, s i ^ 2 = 1) :
    ‖rawSignedVec C s‖ ^ 2 = C.card := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rawSignedVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  calc
    ∑ i ∈ C, ∑ j ∈ C, s i * (s j * if j = i then (1 : ℝ) else 0)
        = ∑ i ∈ C, s i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_eq_single i]
          · simp [pow_two]
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd hi hi'
    _ = ∑ _i ∈ C, (1 : ℝ) := Finset.sum_congr rfl (fun i hi => hs i hi)
    _ = C.card := by simp

private theorem unitSignedVec_norm {C : Finset I23} {s : I23 → ℝ}
    (h : 0 < C.card) (hs : ∀ i ∈ C, s i ^ 2 = 1) : ‖unitSignedVec C s‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawSignedVec C s‖ ≠ 0 := by nlinarith [rawSignedVec_sq C s hs]
  simp [unitSignedVec, norm_smul, hn]

private theorem unitSignedVec_orthogonal {C D : Finset I23} {s t : I23 → ℝ} (h : Disjoint C D) :
    ⟪unitSignedVec C s, unitSignedVec D t⟫ = 0 := by
  suffices hh : ⟪rawSignedVec C s, rawSignedVec D t⟫ = 0 by
    simp [unitSignedVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawSignedVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
    have hne : j ≠ i := fun heq => Finset.disjoint_left.mp h hj (heq ▸ hi)
    simp [hne]))

private theorem unitSignedVec_ray {A : Matrix I23 I23 ℝ} {C : Finset I23} {σ : ℝ} {s : I23 → ℝ}
    (h : 0 < C.card) (block : SignedCliqueBlock A C σ s) :
    ⟪unitSignedVec C s, A.toEuclideanLin (unitSignedVec C s)⟫ = (C.card - 1 : ℝ) * σ := by
  have entry (i j : I23) :
      ⟪EuclideanSpace.basisFun I23 ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun I23 ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : I23) (hi : i ∈ C) : ∑ j ∈ C, s i * (s j * A i j) = (C.card - 1 : ℝ) * σ := by
    calc
      _ = ∑ j ∈ C, (σ - if i = j then σ else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [block.2 i hi j hj]
        split
        · simp
        · have hsi : s i ^ 2 = 1 := block.1 i hi
          have hsj : s j ^ 2 = 1 := block.1 j hj
          have hid : s i * (s j * (σ * s i * s j)) = σ * (s i ^ 2) * (s j ^ 2) := by ring
          rw [hid, hsi, hsj]
          ring
      _ = _ := by simp [sum_sub_distrib, hi]; ring
  have rawVal : ⟪rawSignedVec C s, A.toEuclideanLin (rawSignedVec C s)⟫ = C.card * ((C.card - 1 : ℝ) * σ) := by
    simp only [rawSignedVec, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, entry]
    rw [Finset.sum_comm]
    have hswap : ∑ x ∈ C, ∑ x_1 ∈ C, s x_1 * (s x * A x x_1) =
        ∑ x ∈ C, ∑ x_1 ∈ C, s x * (s x_1 * A x x_1) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x_1 _ => by ring))
    rw [hswap, Finset.sum_congr rfl sumRow]
    simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawSignedVec C s‖ ≠ 0 := by nlinarith [rawSignedVec_sq C s block.1]
  simp only [unitSignedVec, map_smul, real_inner_smul_left, real_inner_smul_right, rawVal]
  field_simp
  rw [rawSignedVec_sq C s block.1]

private theorem rayleigh_bounds_from_operator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 23) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 22 ≤ ⟪v, A v⟫ ∧ ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I23) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫ ^ 2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hA (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have term (i : I23) : d 22 * ⟪v, b i⟫ ^ 2 ≤ d i * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · have term (i : I23) : d i * ⟪v, b i⟫ ^ 2 ≤ d 0 * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · let w (i : I23) := ∑ j, ⟪v j, b i⟫ ^ 2
    have nonneg (i : I23) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have cap : w 0 ≤ 1 := by
      simpa [w, b.orthonormal.1] using hv.sum_inner_products_le (s := univ) (b 0)
    have total : ∑ i, w i = 2 := by
      dsimp [w]
      rw [Finset.sum_comm]
      simp [b.sum_sq_inner_left, hv.1]
    have raySum : ∑ i, d i * w i = ∑ j, ⟪v j, A (v j)⟫ := by
      dsimp [w]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => ray (v j))
    have term (i : I23) :
        d i * w i ≤ d 1 * w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases h₀ : i = 0
      · subst i; simp; ring_nf; rfl
      · simp only [h₀, ↓reduceIte, add_zero]
        have h1 : (1 : I23) ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (sorted h1) (nonneg i)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    simp only [sum_add_distrib, ← mul_sum, total, sum_ite_eq', mem_univ, ite_true] at bound
    have h01 : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (sorted (by omega))
    nlinarith

/-- Separate positive single-clique Hermitian matrix closure at (m, k) = (23, 5), D = 28. -/
theorem single_pos_clique_matrix_closure_m23 {A : Matrix I23 I23 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I23} {h1 : ℕ} {s : I23 → ℝ} (hc : C.card = h1)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 23)
    (energy_pos : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (29 - h1 : ℝ) ^ 2 / 4 + 392 / 9)
    (cPosBlock : SignedCliqueBlock A C 1 s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V23 = 23)) ≤ 28 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V23 = 23 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I23) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V23 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V23 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  apply single_pos_clique_spectral_m23 d (h1 - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 23 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (28 - ((h1 : ℝ) - 1)) = (29 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_pos
  · exact h0

/-- Separate negative single-clique (coface) Hermitian matrix closure at (m, k) = (23, 5), D = 28. -/
theorem single_neg_clique_matrix_closure_m23 {A : Matrix I23 I23 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I23} {q : ℕ} {s : I23 → ℝ} (hc : C.card = q)
    (qlo : 3 ≤ q) (qhi : q ≤ 23)
    (energy_neg : (A * A).trace ≤ 784 / 5 + ((q - 1 : ℝ)) ^ 2 + (29 - q : ℝ) ^ 2 / 17)
    (cNegBlock : SignedCliqueBlock A C (-1) s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V23 = 23)) ≤ 28 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V23 = 23 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I23) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V23 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V23 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h22 : d 22 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cNegBlock.1)).1
    rw [unitSignedVec_ray cPos cNegBlock, hc] at hb
    linarith
  apply neg_clique_spectral_closure_m23 d (q - 1)
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 23 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (28 - ((q : ℝ) - 1)) = (29 - (q : ℝ)) := by ring
    rw [this]
    exact energy_neg
  · exact h22

/-- Mixed-sign (H-star + Q-coface) Hermitian matrix closure at (m, k) = (23, 5), D = 28.
    Uses independent sign gauges `s` and `t`, so `C` and `D` need NOT be disjoint
    (valid even when `|C ∩ D| = 2`). -/
theorem mixed_sign_cliques_matrix_closure_m23 {A : Matrix I23 I23 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I23} {h1 q : ℕ} {s t : I23 → ℝ} (hc : C.card = h1) (hd : D.card = q)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 23) (qlo : 3 ≤ q) (qhi : q ≤ 23)
    (energy_pm : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (29 - h1 : ℝ) ^ 2 / 4 +
      ((q - 1 : ℝ)) ^ 2 + (29 - q : ℝ) ^ 2 / 17)
    (cPosBlock : SignedCliqueBlock A C 1 s) (dNegBlock : SignedCliqueBlock A D (-1) t) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V23 = 23)) ≤ 28 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V23 = 23 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I23) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V23 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V23 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  have h22 : d 22 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec D t) (unitSignedVec_norm dPos dNegBlock.1)).1
    rw [unitSignedVec_ray dPos dNegBlock, hd] at hb
    linarith
  apply mixed_sign_cliques_spectral_m23 d (h1 - 1) (q - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 23 := by exact_mod_cast hhi
    linarith
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 23 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have h29a : (28 - ((h1 : ℝ) - 1)) = (29 - (h1 : ℝ)) := by ring
    have h29b : (28 - ((q : ℝ) - 1)) = (29 - (q : ℝ)) := by ring
    rw [h29a, h29b]
    exact energy_pm
  · exact h0
  · exact h22

/-- Branch-guarded asymmetric two-clique Hermitian matrix closure at (m, k) = (23, 5), D = 28:
    Each energy hypothesis is guarded by its corresponding sign branch, with general
    sign-gauge orientations `s, t`. -/
theorem two_cliques_matrix_closure_m23 {A : Matrix I23 I23 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I23} (disjoint : Disjoint C D)
    {h1 h2 : ℕ} (hc : C.card = h1) (hd : D.card = h2)
    (hle : h2 ≤ h1) (h1lo : 7 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 33 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 23)
    (energy_pp : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D 1 t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
        (30 - h1 - h2 : ℝ) ^ 2 / 3 + 392 / 9)
    (energy_pm : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D (-1) t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (29 - h1 : ℝ) ^ 2 / 4 +
        ((h2 - 1 : ℝ)) ^ 2 + (29 - h2 : ℝ) ^ 2 / 17)
    (energy_neg : (∃ s, SignedCliqueBlock A C (-1) s) →
      (A * A).trace ≤ 784 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (29 - h1 : ℝ) ^ 2 / 17)
    (cSign : (∃ s, SignedCliqueBlock A C 1 s) ∨ (∃ s, SignedCliqueBlock A C (-1) s))
    (dSign : (∃ t, SignedCliqueBlock A D 1 t) ∨ (∃ t, SignedCliqueBlock A D (-1) t)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V23 = 23)) ≤ 28 := by
  classical
  rcases cSign with hc1 | hcNeg
  · rcases dSign with hd1 | hdNeg
    · rcases hc1 with ⟨s, c⟩
      rcases hd1 with ⟨t, dd⟩
      have cPos : 0 < C.card := by omega
      have dPos : 0 < D.card := by omega
      let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
      let dimV : Module.finrank ℝ V23 = 23 := finrank_euclideanSpace_fin
      let b := hA.eigenvectorBasis dimV
      let d := hA.eigenvalues dimV
      have eig (i : I23) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
      have traceZero : ∑ i, d i = 0 := by
        have ht : LinearMap.trace ℝ V23 A.toEuclideanLin = 0 := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
          simp [Matrix.trace, diagonal]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
      have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
        have ht : LinearMap.trace ℝ V23 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
      have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
      have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
        have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos c.1)).2
        rw [unitSignedVec_ray cPos c, hc, mul_one] at hb
        exact hb
      have h01 : (h1 - 1 : ℝ) + (h2 - 1 : ℝ) ≤ d 0 + d 1 := by
        have hv : Orthonormal ℝ ![unitSignedVec C s, unitSignedVec D t] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [unitSignedVec_orthogonal disjoint, unitSignedVec_orthogonal disjoint.symm,
              unitSignedVec_norm cPos c.1, unitSignedVec_norm dPos dd.1]
        have hb := hray2 ![unitSignedVec C s, unitSignedVec D t] hv
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          unitSignedVec_ray cPos c, unitSignedVec_ray dPos dd, hc, hd, mul_one] at hb
        linarith
      apply two_pos_cliques_asymm_spectral_m23 d (h1 - 1) (h2 - 1)
      · have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hle
        linarith
      · have : (33 : ℝ) ≤ (h1 : ℝ) + 4 * (h2 : ℝ) := by exact_mod_cast hbind
        linarith
      · have : (h1 : ℝ) + (h2 : ℝ) ≤ 23 := by exact_mod_cast hsum_hi
        linarith
      · exact traceZero
      · rw [traceSq]
        have : (28 - ((h1 : ℝ) - 1) - ((h2 : ℝ) - 1)) = (30 - (h1 : ℝ) - (h2 : ℝ)) := by ring
        rw [this]
        exact energy_pp ⟨s, c⟩ ⟨t, dd⟩
      · exact h0
      · exact h01
    · rcases hc1 with ⟨s, c⟩
      rcases hdNeg with ⟨t, dd⟩
      exact mixed_sign_cliques_matrix_closure_m23 symm diagonal hc hd h1lo (by omega) h2lo (by omega)
        (energy_pm ⟨s, c⟩ ⟨t, dd⟩) c dd
  · rcases hcNeg with ⟨s, c⟩
    exact single_neg_clique_matrix_closure_m23 symm diagonal hc (by omega) (by omega)
      (energy_neg ⟨s, c⟩) c

/-- Exact single-clique energy thresholds at (m, k) = (23, 5), D = 28:
    Positive stars: h = 12 (e ≤ 118), h = 11 (e ≤ 112), h = 10 (e ≤ 107),
                    h = 9 (e ≤ 103), h = 8 (e ≤ 101), h = 7 (e ≤ 100);
    Pure negative co-stars: q = 12 (e ≤ 147), q = 11 (e ≤ 137), q = 10 (e ≤ 129),
                            q = 9 (e ≤ 122), q = 8 (e ≤ 115), q = 7 (e ≤ 110). -/
theorem single_clique_energy_thresholds_m23 :
    -- Positive stars
    (236 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (224 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (214 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (206 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (202 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (200 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    -- Pure negative co-stars
    (294 : ℝ) ≤ 784 / 5 + (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 17 ∧
    (274 : ℝ) ≤ 784 / 5 + (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 17 ∧
    (258 : ℝ) ≤ 784 / 5 + (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 17 ∧
    (244 : ℝ) ≤ 784 / 5 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (230 : ℝ) ≤ 784 / 5 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (220 : ℝ) ≤ 784 / 5 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 := by
  norm_num

/-- Exact mixed-sign (H-star + Q-coface) energy thresholds used in the middle descent
    for h ∈ {12, 11, 10, 9, 8, 7} at (m, k) = (23, 5), D = 28. -/
theorem mixed_sign_energy_thresholds_m23 :
    (264 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (242 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 4 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 ∧
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 ∧
    (218 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (29 - 5 : ℝ) ^ 2 / 17 ∧
    (220 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (29 - 6 : ℝ) ^ 2 / 17 ∧
    (212 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (29 - 5 : ℝ) ^ 2 / 17 ∧
    (216 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 4 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 ∧
    (214 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (29 - 6 : ℝ) ^ 2 / 17 ∧
    (208 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (29 - 5 : ℝ) ^ 2 / 17 ∧
    (212 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (29 - 6 : ℝ) ^ 2 / 17 ∧
    (206 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (29 - 5 : ℝ) ^ 2 / 17 ∧
    (202 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 4 + (4 - 1 : ℝ) ^ 2 + (29 - 4 : ℝ) ^ 2 / 17 := by
  norm_num

/-- Exact asymmetric two-clique energy thresholds (all 3 sign branches) for every
    bootstrap `(h, j)` exclusion used in `h ∈ {12, 11, 10, 9, 8}` at (m, k) = (23, 5), D = 28. -/
theorem two_cliques_energy_thresholds_m23 :
    -- (12, 11) and (12, 10) at e ≤ 132 (2e ≤ 264)
    (264 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (11 - 1 : ℝ) ^ 2 + (30 - 12 - 11 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (264 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 4 + (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 17 ∧
    (264 : ℝ) ≤ 784 / 5 + (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 17 ∧
    (264 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (30 - 12 - 10 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (264 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (29 - 12 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 17 ∧
    -- (11, 11) at e ≤ 129 (2e ≤ 258) and (11, 10) at e ≤ 121 (2e ≤ 242)
    (258 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (11 - 1 : ℝ) ^ 2 + (30 - 11 - 11 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (258 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 4 + (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 17 ∧
    (258 : ℝ) ≤ 784 / 5 + (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 17 ∧
    (242 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (30 - 11 - 10 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (242 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (29 - 11 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 17 ∧
    -- (10, 10) & (10, 9) at e ≤ 114 (2e ≤ 228), (10, 8) at e ≤ 109 (2e ≤ 218)
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (30 - 10 - 10 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 17 ∧
    (228 : ℝ) ≤ 784 / 5 + (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 17 ∧
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (30 - 10 - 9 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (218 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 10 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (218 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (29 - 10 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    -- (9, 9) & (9, 8) at e ≤ 106 (2e ≤ 212)
    (212 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (30 - 9 - 9 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (212 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (212 : ℝ) ≤ 784 / 5 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (212 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 9 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (212 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    -- (8, 8) at e ≤ 103 (2e ≤ 206)
    (206 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 8 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (206 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (206 : ℝ) ≤ 784 / 5 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 := by
  norm_num

/-! ## 3. Dimension-Independent Closures of h = 15, 14, 13 (all r ≥ 1) -/

/-- Exact energy thresholds for dimension-independent closures of h = 15, 14, 13:
    - h = 15: h2 = 8 (e ≤ 149, 2e ≤ 298) via two-clique; h2 ≤ 7 (e ≤ 144, 2e ≤ 288) via single-pos.
    - h = 14: h2 = 9 (e ≤ 145, 2e ≤ 290), h2 = 8 (e ≤ 139, 2e ≤ 278), h2 = 7 (e ≤ 135, 2e ≤ 270)
      via two-clique; h2 ≤ 6 (e ≤ 133, 2e ≤ 266) via single-pos.
    - h = 13: h2 = 9 (e ≤ 136, 2e ≤ 272), h2 = 8 (e ≤ 131, 2e ≤ 262), h2 = 7 (e ≤ 128, 2e ≤ 256)
      via two-clique. -/
theorem high_clique_energy_thresholds_m23 :
    (298 : ℝ) ≤ (15 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 15 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (298 : ℝ) ≤ (15 - 1 : ℝ) ^ 2 + (29 - 15 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (298 : ℝ) ≤ 784 / 5 + (15 - 1 : ℝ) ^ 2 + (29 - 15 : ℝ) ^ 2 / 17 ∧
    (288 : ℝ) ≤ (15 - 1 : ℝ) ^ 2 + (29 - 15 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (290 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (30 - 14 - 9 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (290 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (290 : ℝ) ≤ 784 / 5 + (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 17 ∧
    (278 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 14 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (278 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (278 : ℝ) ≤ 784 / 5 + (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 17 ∧
    (270 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (7 - 1 : ℝ) ^ 2 + (30 - 14 - 7 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (270 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 4 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 ∧
    (270 : ℝ) ≤ 784 / 5 + (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 17 ∧
    (266 : ℝ) ≤ (14 - 1 : ℝ) ^ 2 + (29 - 14 : ℝ) ^ 2 / 4 + 392 / 9 ∧
    (272 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (30 - 13 - 9 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (272 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (29 - 9 : ℝ) ^ 2 / 17 ∧
    (272 : ℝ) ≤ 784 / 5 + (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 17 ∧
    (262 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (30 - 13 - 8 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (262 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (29 - 8 : ℝ) ^ 2 / 17 ∧
    (262 : ℝ) ≤ 784 / 5 + (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 17 ∧
    (256 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (7 - 1 : ℝ) ^ 2 + (30 - 13 - 7 : ℝ) ^ 2 / 3 + 392 / 9 ∧
    (256 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 4 + (7 - 1 : ℝ) ^ 2 + (29 - 7 : ℝ) ^ 2 / 17 ∧
    (256 : ℝ) ≤ 784 / 5 + (13 - 1 : ℝ) ^ 2 + (29 - 13 : ℝ) ^ 2 / 17 := by
  norm_num

/-- Subcase h = 13, h2 = 10 (rem = 0, bipartite A_off with ≤ 20 edges):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 12 + 9 - 3 = 18 and S_5(A_off) ≤ √(5 * 20) = 10, sum ≤ 28. -/
theorem h13_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 20) :
    18 + s_off ≤ 28 := by
  nlinarith

lemma h13_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 13) / 3 + (2 * t2 + 12 * t1 / 13) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 3353 / 396 := by
  linarith

lemma h13_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 12 - p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 28 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (177 / 16 : ℝ) * (1 - p) := by linarith
  have hid :
      28 - (p * 12 - p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 +
      (3 / 16) * (1 - p) ^ 2 + (177 / 16) * (1 - p) + 505 / 6336 := by
    ring
  linarith

lemma h13_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-12) + p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 28 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (213 / 16 : ℝ) * p := by linarith
  have hid :
      28 - (p * (-12) + p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 +
      (3 / 16) * p ^ 2 + (213 / 16) * p + 51985 / 6336 := by
    ring
  linarith

theorem h13_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 13)
    (hB : B_norm ^ 2 = 2 * t2 + 12 * t1 / 13)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 12 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 28 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h13_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h13_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h13_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 13, h2 ≤ 6, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +12,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h13_t1_eq0_pos_exact_square (p0 : ℝ) :
    28 - (12 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h13_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    12 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 28 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h13_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Remaining 3 eigenvector branches for h = 13, h2 ≤ 6, t1 = 0 (e ≤ 128 => T'_cent ≤ 1160/11):
    - σ = +1, excluding u: (-30/11) + √(49300)/11 ≤ 28 <=> 49300 ≤ 338^2.
    - σ = -1, excluding u: (+30/11) + √(49300)/11 ≤ 28 <=> 49300 ≤ 278^2.
    - σ = -1, including u: (-12 + 24/11) + √(41760)/11 ≤ 28 <=> 41760 ≤ 416^2. -/
theorem h13_t1_eq0_other_branches_closed :
    49300 ≤ 338 ^ 2 ∧ 49300 ≤ 278 ^ 2 ∧ 41760 ≤ 416 ^ 2 := by
  decide

/-! ## 4. Uniform Row-Partition & Exterior Wedge-Cut Bootstrap Closure (h = 12, 11, 10, 9, 8, 7) -/

/-- Repeated-pair column-surplus bounds for 3 ≤ q ≤ 11:
    2*(p*d + C(p,2)) ≤ 4*p + (q-2)*(p-1) and ≤ 4*p + (q-3)*p for all 1 ≤ p ≤ q, d ≤ min(2, q-p). -/
theorem repeated_pair_surplus_bounds_m23 :
    (List.range 9).all (fun i =>
      let q := i + 3
      (List.range q).all fun k =>
        let p := k + 1
        (List.range (min 2 (q - p) + 1)).all fun d =>
          decide (2 * (p * d + p * (p - 1) / 2) ≤ 4 * p + (q - 2) * (p - 1)) &&
          decide (2 * (p * d + p * (p - 1) / 2) ≤ 4 * p + (q - 3) * p)) = true := by
  decide

private def uTableSmall : Array (Array ℕ) := #[
  #[0],
  #[0, 0],
  #[0, 0, 1],
  #[0, 0, 2, 3],
  #[0, 0, 4, 5, 6],
  #[0, 0, 6, 8, 8, 10],
  #[0, 0, 9, 12, 11, 12, 15],
  #[0, 0, 12, 15, 15, 15, 17, 21],
  #[0, 0, 16, 19, 19, 19, 20, 23, 28],
  #[0, 0, 19, 23, 24, 24, 24, 26, 30, 36],
  #[0, 0, 23, 27, 30, 28, 29, 30, 33, 38, 45],
  #[0, 0, 27, 32, 35, 34, 35, 35, 37, 41, 47, 55],
  #[0, 0, 31, 36, 41, 39, 39, 41, 42, 45, 50, 57, 66],
  #[0, 0, 36, 41, 47, 45, 44, 48, 48, 50, 54, 60, 68, 78],
  #[0, 0, 41, 47, 54, 52, 50, 52, 55, 56, 59, 64, 71, 80, 91],
  #[0, 0, 45, 52, 60, 60, 57, 57, 63, 63, 65, 69, 75, 83, 93, 105],
  #[0, 0, 51, 58, 66, 67, 65, 63, 67, 71, 72, 75, 80, 87, 96, 107, 120],
  #[0, 0, 56, 63, 72, 75, 72, 71, 72, 80, 80, 82, 86, 92, 100, 110, 122, 136]
]

private def wTableSmall : Array (Array ℕ) := #[
  #[0],
  #[0, 0],
  #[0, 0, 1],
  #[0, 0, 2, 3],
  #[0, 0, 4, 5, 6],
  #[0, 0, 6, 8, 8, 10],
  #[0, 0, 9, 12, 12, 12, 15],
  #[0, 0, 12, 15, 15, 15, 17, 21],
  #[0, 0, 16, 19, 19, 19, 20, 23, 28],
  #[0, 0, 19, 23, 24, 24, 24, 26, 30, 36],
  #[0, 0, 23, 27, 30, 30, 30, 30, 33, 38, 45],
  #[0, 0, 27, 32, 35, 35, 35, 35, 37, 41, 47, 55],
  #[0, 0, 31, 36, 41, 41, 41, 41, 42, 45, 50, 57, 66],
  #[0, 0, 36, 41, 47, 47, 47, 48, 48, 50, 54, 60, 68, 78],
  #[0, 0, 41, 47, 54, 54, 54, 54, 55, 56, 59, 64, 71, 80, 91],
  #[0, 0, 45, 52, 60, 60, 60, 60, 63, 63, 65, 69, 75, 83, 93, 105],
  #[0, 0, 51, 58, 66, 67, 67, 67, 67, 71, 72, 75, 80, 87, 96, 107, 120],
  #[0, 0, 56, 63, 72, 75, 75, 75, 75, 80, 80, 82, 86, 92, 100, 110, 122, 136]
]

private def uSmall (n j : ℕ) : ℕ := (uTableSmall[n]?.getD #[])[j]?.getD 0
private def wSmall (n j : ℕ) : ℕ := (wTableSmall[n]?.getD #[])[min n j]?.getD 0

/-- Kernel verification that `uTableSmall` and `wTableSmall` match `U_sharp` / `W_sharp` on n ≤ 17. -/
theorem small_tables_match_U_W :
    (List.range 18).all (fun n => (List.range (n + 1)).all fun j =>
      uSmall n j == U_sharp n j && wSmall n j == W_sharp n j) = true := by
  decide

/-! ### Wedge-Refined Asymmetric Coordinate-Cut Convex-Hull Engine -/

private def fact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Minimum sum of C(d_i, 2) over `n` nonnegative integers summing to `e`. -/
private def wedges (e n : ℕ) : ℕ :=
  if n == 0 then (if e == 0 then 0 else 1000000)
  else
    let d := e / n
    let r := e % n
    n * (d * (d - 1) / 2) + r * d

/-- Carathéodory 1D upper concave envelope check over weighted points `(n, w)`. -/
private def hullFeasiblePts (pts : List (ℕ × ℕ)) (k total target : ℕ) : Bool :=
  pts.any fun p =>
    (p.1 * k == total && p.2 * k ≥ target) ||
    pts.any fun q =>
      p.1 < q.1 && p.1 * k ≤ total && total ≤ q.1 * k &&
      p.2 * (q.1 * k - total) + q.2 * (total - p.1 * k) ≥ (q.1 - p.1) * target

/-- Wedge-refined coordinate-cut weight maximization at cut `(n, r = m - n)`:
    For connected `G`, every active cut has `i ≥ 1, j ≥ 1`, internal caps `L, R`,
    and edge-disjoint neighbor cliques forcing `R ≥ C(i, 2) + wedges(c - i, n - 1)`
    and `L ≥ C(j, 2) + wedges(c - j, r - 1)`. -/
private def cutWeightsAt (c : ℕ → ℕ) (m hStar qCof target n : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let r := m - n
  let maxI := min (hStar - 1) r
  let maxJ := min (qCof - 1) n
  let init : Option (ℕ × ℕ × ℕ) := none
  (List.range maxI).foldl (fun acc ii =>
    let i := ii + 1
    let right := min (c r) (i * (i - 1) / 2 + min i 2 * (r - i) + c (r - i))
    (List.range maxJ).foldl (fun acc2 jj =>
      let j := jj + 1
      let left := min (c n) (j * (j - 1) / 2 + min j 2 * (n - j) + c (n - j))
      let cMin := max (target - left - right) (max i j)
      if cMin ≤ min (n * i) (r * j) &&
         i * (i - 1) / 2 + wedges (cMin - i) (n - 1) ≤ right &&
         j * (j - 1) / 2 + wedges (cMin - j) (r - 1) ≤ left then
        match acc2 with
        | none => some (left, right, left + right)
        | some (ml, mr, ms) => some (max ml left, max mr right, max ms (left + right))
      else acc2) acc) init

/-- Generic wedge-refined strong-induction coordinate-cut test for `m`-facet connected
    subfamilies with star cap `hStar`, coface cap `qCof`, and dimension offsets `A, B`
    (`a ≥ m - A`, `b ≥ m - B`). -/
private def cutTestGen (hStar qCof A B : ℕ) (caps : Array ℕ) (m : ℕ) : Bool :=
  let c := fun (i : ℕ) => caps[i]?.getD 0
  let ns := (List.range (m - 1)).map (· + 1)
  if !(ns.all fun n => c n + c (m - n) ≤ c m) then false
  else if m ≤ 17 && wSmall m (max hStar qCof) ≤ c m then true
  else
    let t := c m + 1
    let ptsL := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.1)
    let ptsR := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.2.1)
    let ptsS := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.2.2)
    ns.all fun a =>
      a + A < m ||
      ns.all fun b =>
        b + B < m ||
        fact (a + b) < m * fact a * fact b ||
        !(hullFeasiblePts ptsL (a + b) (m * a) ((a - 1) * t) &&
          hullFeasiblePts ptsR (a + b) (m * a) ((b - 1) * t) &&
          hullFeasiblePts ptsS (a + b) (m * a) ((a + b - 2) * t))

private def allCutsGen (maxM hStar qCof A B : ℕ) (caps : Array ℕ) : Bool :=
  (List.range (maxM - 1)).all fun i => cutTestGen hStar qCof A B caps (i + 2)

/-- Exterior coordinate-cut cap arrays for `F \ C` where `C` is a positive `h`-star:
    Adding all `h` facets of `C` to any connected `k`-facet `G ⊆ F \ C` shrinks `|⋂|`
    by at most `2` (since all facets of `C` contain the common `r`-ridge `S`), giving
    `a(G) ≥ k - (18 - h)` and `b(G) ≥ k - 14`. -/
private def cExt8_5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 28, 30, 33, 37, 42, 48, 55, 61]
private def cExt7_5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 64]
private def cExt7_4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 59, 62]
private def cExt7_3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 58, 60]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Kernel verification of exterior coordinate-cut caps for `h = 8` (`m = 15, A = 10, B = 14`)
    and `h = 7` (`m = 16, A = 11, B = 14`). -/
theorem ext_cut_caps_h8_h7 :
    allCutsGen 15 8 5 10 14 cExt8_5 = true ∧ cExt8_5[15]! = 61 ∧
    allCutsGen 16 7 5 11 14 cExt7_5 = true ∧ cExt7_5[16]! = 64 ∧
    allCutsGen 16 7 4 11 14 cExt7_4 = true ∧ cExt7_4[16]! = 62 ∧
    allCutsGen 16 7 3 11 14 cExt7_3 = true ∧ cExt7_3[16]! = 60 := by
  decide

/-! ### Uniform Row-Partition Engine with Line-Graph Row Options -/

def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, k =>
      (List.range (min (n + 1) k)).flatMap fun i =>
        (partitionsFuel fuel (n - i) (i + 1)).map (fun xs => (i + 1) :: xs)

def partitions (n k : ℕ) : List (List ℕ) := partitionsFuel n n k

/-- Uniform line-graph row options `(internal, loss, triangles, maxHits)` for a row of size `s`
    under star size `h` and exterior clique cap `j`:
    - Maximum clique size `d ∈ {1..min(j, s)}` in the row's line graph `L(G_y)` yields
      `internal ≤ min(W(s, j), s*(d - 1), C(d, 2) + min(d, 2)*(s - d) + W(s - d, j))`.
    - When `d = h ≥ 4`, the `h`-star in `R_y` cannot center on `H_0` (else `h + 1`-star),
      losing at least `d` star-contact edges (`loss = d`, applied only with the `matches` bound).
    - Every triangle in `G_y` uses 3 distinct edges of `L(G_y)` (`tri ≤ internal / 3`), and
      when `d ≥ 4` (a star in `G_y`), at most `b + C(b, 2)/3` triangles exist (`b = s - d`).
    - If `tri = 0`, deep facets make at most `min(2, s)` hits in `R_y`. -/
private def rowOptionsM23 (s h j : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  if s == 0 then [(0, 0, 0, 0)]
  else
    let raw := (List.range (min j s)).map fun idx =>
      let d := idx + 1
      let b := s - d
      let internal := min (wSmall s j) (min (s * (d - 1))
        (d * (d - 1) / 2 + min d 2 * b + wSmall b j))
      let loss := if d == h && h ≥ 4 then d else 0
      let tri0 := internal / 3
      let tri := if d ≥ 4 then min tri0 (b + (b * (b - 1) / 2) / 3) else tri0
      let maxHits := if tri > 0 then min 3 s else min 2 s
      (internal, loss, tri, maxHits)
    raw.filter fun v =>
      !(raw.any fun w =>
        w != v && v.1 ≤ w.1 && w.2.1 ≤ v.2.1 && v.2.2.1 ≤ w.2.2.1 && v.2.2.2 ≤ w.2.2.2)

private def sumMinQ (q p u : ℕ) : ℕ :=
  (List.range u).foldl (fun acc i => acc + min (q - 1) (p + i)) 0

/-- Fast base row-partition bound (matches `m = 22` uniform formula). -/
def rowBaseValueM23 (h q j z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let l := rows.length
  let s := rows.getD 0 0
  let t := rows.getD 1 0
  let u := 6 - l
  let repeated := (rows.zipIdx).foldl (fun acc p => acc + p.1 * p.2) 0
  let contact := 2 * a + min repeated (min ((q - 2) * (a - s) / 2) ((q - 3) * a / 2))
  let inside := rows.foldl (fun acc r => acc + wSmall r j) 0
  let fixed := h * (h - 1) / 2 + contact + inside
  let deepInternal := wSmall z j
  let hits3 := z * min 3 s + (z - u) * min 3 t
  let triangles := rows.foldl (fun acc r => acc + (r * (r - 1) / 2) / 3) 0
  let hits2 := z * min 2 s + (z - u) * min 2 t + (q - 3) * triangles
  let rest := z - u
  let ordered := sumMinQ q (min 3 s) u + rest * (min 3 s + min 3 t + u) + wSmall rest j
  let deepBound := min (hits3 + deepInternal) (min (hits2 + deepInternal) ordered)
  fixed + deepBound

/-- Recursive check over row-option combinations without materializing a Cartesian product. -/
private def checkRowCombos (h q j z a s t u matches_ surplusCap cap : ℕ)
    (rows : List ℕ) (ints loss tris p1 p2 : ℕ) : Bool :=
  match rows with
  | [] =>
    let contact := min (2 * a + matches_ - loss) (2 * a + surplusCap)
    let fixed := h * (h - 1) / 2 + contact + ints
    let deepInternal := wSmall z j
    let hits := min (z * p1 + (z - u) * p2) (z * min 2 s + (z - u) * min 2 t + (q - 3) * tris)
    let rest := z - u
    let ordered := sumMinQ q p1 u + rest * (p1 + p2 + u) + wSmall rest j
    fixed + min (hits + deepInternal) ordered ≤ cap
  | r :: rs =>
    (rowOptionsM23 r h j).all fun opt =>
      let np1 := max p1 opt.2.2.2
      let np2 := if opt.2.2.2 ≥ p1 then p1 else max p2 opt.2.2.2
      checkRowCombos h q j z a s t u matches_ surplusCap cap rs
        (ints + opt.1) (loss + opt.2.1) (tris + opt.2.2.1) np1 np2

/-- Uniform stage checker at `m = 23` with exterior cap `extCap`:
    - If `j > q`, any exterior `j`-clique is a star, forcing `j ≤ max(s, z, z - u + 2)` (with `0` when `z = 0`).
    - First checks `ext ≤ cap` and `rowBaseValueM23 ≤ cap`, then falls back to `checkRowCombos`. -/
def checkStageM23 (h q limit extCap cap : ℕ) : Bool :=
  (List.range limit).all fun i =>
    let j := i + 1
    (List.range (24 - h)).all fun z =>
      let a := 23 - h - z
      let ext := h * (h - 1) / 2 + 2 * a + min (uSmall (23 - h) j) extCap
      ext ≤ cap ||
        (partitions a a).all fun rows =>
          let l := rows.length
          if l + z < 6 then true
          else
            let s := rows.getD 0 0
            let t := rows.getD 1 0
            let u := 6 - l
            let maxStarExt := max s (if z == 0 then 0 else max z (z + 2 - u))
            if j > q && j > maxStarExt then true
            else if rowBaseValueM23 h q j z rows ≤ cap then true
            else
              let matches_ := (rows.zipIdx).foldl (fun acc p => acc + p.1 * p.2) 0
              let surplusCap := min matches_ (min ((q - 2) * (a - s) / 2) ((q - 3) * a / 2))
              checkRowCombos h q j z a s t u matches_ surplusCap cap rows 0 0 0 0 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Full bootstrap + closure of h = 12 (co-star closed by 143 ≤ 147; star q ≤ 11, j ≤ 11 =>
    132 => q ≤ 7, j ≤ 9 => 115 ≤ 118). -/
theorem bootstrap_closure_h12 :
    checkStageM23 12 11 11 999 132 = true ∧
    checkStageM23 12 7 9 999 115 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Full bootstrap + closure of h = 11 (co-star closed by 129 ≤ 137; star q ≤ 10, j ≤ 10 =>
    121 => q ≤ 6, j ≤ 9 => 110 ≤ 112). -/
theorem bootstrap_closure_h11 :
    checkStageM23 11 10 10 999 121 = true ∧
    checkStageM23 11 6 9 999 110 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 10 (co-star closed by 121 ≤ 129; star q ≤ 9, j ≤ 10 =>
    114 => q ≤ 6, j ≤ 8 => 109 => q ≤ 4, j ≤ 7 => 105 ≤ 107). -/
theorem bootstrap_closure_h10 :
    checkStageM23 10 9 10 999 114 = true ∧
    checkStageM23 10 6 8 999 109 = true ∧
    checkStageM23 10 4 7 999 105 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 9 (co-star closed by 119 ≤ 122; star q ≤ 8, j ≤ 9 =>
    110 => q ≤ 5, j ≤ 9 => 106 => q ≤ 4, j ≤ 7 => 102 ≤ 103). -/
theorem bootstrap_closure_h9 :
    checkStageM23 9 8 9 999 110 = true ∧
    checkStageM23 9 5 9 999 106 = true ∧
    checkStageM23 9 4 7 999 102 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Full mixed-sign + exterior-cut bootstrap + closure of h = 8:
    Stage 0 (F or F^c): q ≤ 8 => 111 ≤ 115 (excludes 8-coface).
    Star: q ≤ 7 => 108 => q ≤ 6 => 107 => q ≤ 5 (ext-cut 61) => 104 =>
          q ≤ 4 (ext-cut 61) => 103 (excludes (8,8)) => q ≤ 4, j ≤ 7 => 101 ≤ 101. -/
theorem bootstrap_closure_h8 :
    checkStageM23 8 8 8 999 111 = true ∧
    checkStageM23 8 7 8 999 108 = true ∧
    checkStageM23 8 6 8 999 107 = true ∧
    checkStageM23 8 5 8 61 104 = true ∧
    checkStageM23 8 4 8 61 103 = true ∧
    checkStageM23 8 4 7 61 101 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Full mixed-sign + exterior-cut bootstrap + closure of h = 7:
    Stage 0 (F or F^c): q ≤ 7 => 108 ≤ 110 (excludes 7-coface).
    Star: q ≤ 6 => 106 => q ≤ 5 (ext-cut 64) => 103 =>
          q ≤ 4 (ext-cut 62) => 101 => q ≤ 3 (ext-cut 60) => 97 ≤ 100. -/
theorem bootstrap_closure_h7 :
    checkStageM23 7 7 7 999 108 = true ∧
    checkStageM23 7 6 7 999 106 = true ∧
    checkStageM23 7 5 7 64 103 = true ∧
    checkStageM23 7 4 7 62 101 = true ∧
    checkStageM23 7 3 7 60 97 = true := by
  decide

/-! ## 5. Wedge-Refined Coordinate-Cut + Third-Moment Coface-Exclusion Closure of h = 6 -/

private def c6H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 78, 85, 91, 96, 102, 107]
private def c5H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 78, 83, 89, 94, 100, 105]
private def c4H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 81, 85, 92, 97, 103]
private def c3H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 80, 83, 87, 92, 98]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Wedge-refined asymmetric coordinate-cut caps for h = 6 (`A = 16, B = 14`):
    `C_6(23) = 107`, `C_5(23) = 105`, `C_4(23) = 103`, `C_3(23) = 98 ≤ 100`. -/
theorem h6_coord_cut_caps_m23 :
    allCutsGen 23 6 6 16 14 c6H6 = true ∧ c6H6[23]! = 107 ∧
    allCutsGen 23 6 5 16 14 c5H6 = true ∧ c5H6[23]! = 105 ∧
    allCutsGen 23 6 4 16 14 c4H6 = true ∧ c4H6[23]! = 103 ∧
    allCutsGen 23 6 3 16 14 c3H6 = true ∧ c3H6[23]! = 98 := by
  decide

/-- Star–coface edge-intersection bound forcing `r_6 ≤ 6`:
    A 6-star and a `q`-coface share at most 2 facets (hence at most 1 edge), so `r_6`
    edge-disjoint 6-stars leave at least `C(q, 2) - r_6` edges of the `q`-coface uncovered. -/
theorem h6_coface_r6_bound_m23 (r₆ : ℕ) :
    (15 * r₆ + (15 - r₆) ≤ 107 → r₆ ≤ 6) ∧
    (15 * r₆ + (10 - r₆) ≤ 105 → r₆ ≤ 6) ∧
    (15 * r₆ ≤ 103 → r₆ ≤ 6) := by
  omega

/-- Exact ridge-star positive-triangle caps for h = 6 with `r_6 ≤ 6`:
    - `e ≤ 107 => T_+ ≤ 134`
    - `e ≤ 105 => T_+ ≤ 131`
    - `e ≤ 103 => T_+ ≤ 131`. -/
theorem h6_positive_triangle_caps_m23 (e r₂ r₃ r₄ r₅ r₆ : ℕ)
    (hr₆ : r₆ ≤ 6) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) :
    (e ≤ 107 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 134) ∧
    (e ≤ 105 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 131) ∧
    (e ≤ 103 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 131) := by
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · have hr₅ : r₅ ≤ 10 := by omega
    interval_cases r₆ <;> interval_cases r₅ <;> omega
  · have hr₅ : r₅ ≤ 10 := by omega
    interval_cases r₆ <;> interval_cases r₅ <;> omega
  · have hr₅ : r₅ ≤ 10 := by omega
    interval_cases r₆ <;> interval_cases r₅ <;> omega

/-! ## 6. Coordinate-Cut Strong Induction for h ∈ {4, 5} (e ≤ 106) -/

/-- Inductive edge cap C(n) for every n-facet subfamily H ⊆ F (connected cone-free m = 23,
    |V| ≥ 16, h ≤ 5): C(n) = W_sharp(n, min(n, 5)) for n ≤ 17, and
    C(18)=79, C(19)=84, C(20)=90, C(21)=97, C(22)=101, C(23)=106. -/
def capH5 (n : ℕ) : ℕ :=
  if n ≤ 17 then wSmall n 5
  else if n == 18 then 79
  else if n == 19 then 84
  else if n == 20 then 90
  else if n == 21 then 97
  else if n == 22 then 101
  else if n == 23 then 106
  else 0

def CutBoundsH5 (n cutoff inside : ℕ) : Prop :=
  ∀ d : Fin (n / 2 + 1), 0 < d.val →
    (d.val ≤ cutoff → capH5 d.val + capH5 (n - d.val) + 4 * d.val ≤ capH5 n) ∧
    (cutoff < d.val → capH5 d.val + capH5 (n - d.val) ≤ inside)

instance (n cutoff inside : ℕ) : Decidable (CutBoundsH5 n cutoff inside) := by
  unfold CutBoundsH5
  infer_instance

/-- Finite verification of all 6 coordinate-cut induction steps (n = 18..23):
    For any n-facet subfamily H ⊆ F, q(H) ≥ |V| - 2*(23 - n) ≥ 2*n - 30 varying coordinates;
    each crossing cut has b_x ≤ 4*a and ∑ b_x = 2*e(H). -/
theorem coord_cut_bounds_m23 :
    CutBoundsH5 18 5 53 ∧
    CutBoundsH5 19 5 59 ∧
    CutBoundsH5 20 4 70 ∧
    CutBoundsH5 21 3 81 ∧
    CutBoundsH5 22 2 87 ∧
    CutBoundsH5 23 2 93 := by
  decide

/-- Double-counting contradiction when every varying coordinate has a > cutoff:
    q_0 * (e - inside) ≤ 2 * e forces e ≤ C(n) for n = 18..23, yielding e(F) ≤ 106. -/
theorem coord_cut_finish_m23 (e : ℕ) :
    (6 * (e - 53) ≤ 2 * e → e ≤ 79) ∧
    (8 * (e - 59) ≤ 2 * e → e ≤ 84) ∧
    (10 * (e - 70) ≤ 2 * e → e ≤ 90) ∧
    (12 * (e - 81) ≤ 2 * e → e ≤ 97) ∧
    (14 * (e - 87) ≤ 2 * e → e ≤ 101) ∧
    (16 * (e - 93) ≤ 2 * e → e ≤ 106) := by
  omega

/-! ## 7. Dimension-Independent Third-Moment Spectral Closures (h ∈ {3, 4, 5} & h = 6) -/

private theorem expand2 {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i - a) ^ 2) = (∑ i, (f i) ^ 2) - 2 * a * (∑ i, f i) + n * a ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dev_near_bound_gen {n : ℕ} (f : Fin n → ℝ) (a M : ℝ) (i : Fin n)
    (hM : 0 ≤ M) (small : (∑ j, (f j - a) ^ 2) < M ^ 2) : -M ≤ f i - a := by
  have h := Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
    (fun j _ => sq_nonneg (f j - a)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (f i - a + M)]

private theorem cube_lower_bound_top_gen {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hM_hi : M ≤ 84 / 5)
    (small : (∑ i, (f i - 28 / 5) ^ 2) < M ^ 2) :
    n * (28 / 5 : ℝ) ^ 3 + 3 * (28 / 5 : ℝ) ^ 2 * ((∑ i, f i) - n * (28 / 5)) ≤
      ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (28 / 5 : ℝ) ^ 3 + 3 * (28 / 5 : ℝ) ^ 2 * (f i - 28 / 5) ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (28 / 5) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - 28 / 5))
        (show 0 ≤ (f i - 28 / 5) + 84 / 5 by linarith)])
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem cube_lower_bound_bot_gen {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (small : (∑ i, (f i - (-(14 / 9))) ^ 2) < M ^ 2) :
    n * (-(14 / 9) : ℝ) ^ 3 + 3 * (-(14 / 9) : ℝ) ^ 2 * ((∑ i, f i) - n * (-(14 / 9))) -
      (14 / 3 + M) * (∑ i, (f i - (-(14 / 9))) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (-(14 / 9) : ℝ) ^ 3 + 3 * (-(14 / 9) : ℝ) ^ 2 * (f i - (-(14 / 9))) -
        (14 / 3 + M) * (f i - (-(14 / 9))) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (-(14 / 9)) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (-(14 / 9))))
        (show 0 ≤ (f i - (-(14 / 9))) + 3 * (-(14 / 9)) + (14 / 3 + M) by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem matrix_moment {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : I23, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)) ^ k := by
  let e : Fin (Fintype.card I23) ≃ I23 := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ k := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ k := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ k)
    _ = _ := ((finCongr (Fintype.card_fin 23).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ k)).symm

private theorem split_matrix_moment {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I23) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 18)) ^ k) + ∑ i : Fin 18, (f (i.natAdd 5)) ^ k :=
  (matrix_moment hA k).trans (Fin.sum_univ_add (fun i : Fin (5 + 18) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)) ^ k))

/-- Exact ridge-star positive-triangle bound for h ≤ 5 at e ≤ 109:
    r2 + 3*r3 + 6*r4 + 10*r5 = e ≤ 109 => T_+ = r3 + 4*r4 + 10*r5 ≤ 105 (so tr(A^3) ≤ 630). -/
theorem h345_positive_triangle_cap_m23 (e r₂ r₃ r₄ r₅ : ℕ)
    (he : e ≤ 109) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 105 := by
  have hr₅ : r₅ ≤ 10 := by omega
  interval_cases r₅ <;> omega

private theorem third_moment_core_m23 (top : Fin 5 → ℝ) (bot : Fin 18 → ℝ)
    (e : ℕ) (M tr3Cap : ℝ) (hM : 0 ≤ M) (hM_hi : M ≤ 84 / 5)
    (hV : (2 * (e : ℝ) - 9016 / 45) < M ^ 2)
    (hgap : tr3Cap ≤ 1640912 / 2025 - (14 / 3 + M) * (2 * (e : ℝ) - 9016 / 45))
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) ≤ tr3Cap) :
    (∑ i, top i) ≤ 28 := by
  by_contra! hi
  have ea := expand2 top (28 / 5)
  have eb := expand2 bot (-(14 / 9))
  have qa : 0 ≤ ∑ i, (top i - 28 / 5) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - (-(14 / 9))) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have budget : (∑ i, (top i - 28 / 5) ^ 2) + (∑ i, (bot i - (-(14 / 9))) ^ 2) <
      2 * (e : ℝ) - 9016 / 45 := by
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound_top_gen top M hM hM_hi (by linarith)
  have cb := cube_lower_bound_bot_gen bot M hM (by linarith)
  have h14 : (0 : ℝ) ≤ 14 / 3 + M := by linarith
  have hmul : (14 / 3 + M) * (∑ i, (bot i - (-(14 / 9))) ^ 2) ≤
      (14 / 3 + M) * (2 * (e : ℝ) - 9016 / 45) :=
    mul_le_mul_of_nonneg_left (by linarith) h14
  norm_num at ca cb hmul ⊢
  linarith

/-- Full Hermitian matrix closure of h ∈ {3, 4, 5} for all e ≤ 109 (in every dimension r ≥ 1):
    tr(A^3) ≤ 630 vs > 2644639/4050 ≈ 652.997 when S_5(A) > 28. -/
theorem h345_third_moment_matrix_le109 {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 109)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm (i.castAdd 18))) ≤ 28 := by
  let f (i : I23) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)
  have he' : (e : ℝ) ≤ 109 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 105 := by
    exact_mod_cast h345_positive_triangle_cap_m23 e r₂ r₃ r₄ r₅ cap edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  apply third_moment_core_m23 (fun i => f (i.castAdd 18)) (fun i => f (i.natAdd 5))
    e (17 / 4) 630 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- Full Hermitian matrix Third-Moment Coface Exclusion for h = 6, q = 6 at e ≤ 107:
    With a 6-coface (`negTri ≥ 20`, `15 * r₆ + (15 - r₆) ≤ 107`), `r₆ ≤ 6` and `T_+ ≤ 134`,
    so `tr(A^3) ≤ 684 < 2816719/4050 ≈ 695.486`. -/
theorem h6_third_moment_matrix_q6_le107 {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 107)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e)
    (hcof_edges : 15 * r₆ + (15 - r₆) ≤ 107) (hcof_tri : 20 ≤ negTri)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm (i.castAdd 18))) ≤ 28 := by
  let f (i : I23) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)
  have hr₆ : r₆ ≤ 6 := (h6_coface_r6_bound_m23 r₆).1 hcof_edges
  have he' : (e : ℝ) ≤ 107 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 134 := by
    exact_mod_cast (h6_positive_triangle_caps_m23 e r₂ r₃ r₄ r₅ r₆ hr₆ edges).1 cap
  have hn : (20 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m23 (fun i => f (i.castAdd 18)) (fun i => f (i.natAdd 5))
    e (15 / 4) 684 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- Full Hermitian matrix Third-Moment Coface Exclusion for h = 6, q = 5 at e ≤ 105:
    With a 5-coface (`negTri ≥ 10`, `15 * r₆ + (10 - r₆) ≤ 105`), `r₆ ≤ 6` and `T_+ ≤ 131`,
    so `tr(A^3) ≤ 726 < 1487276/2025 ≈ 734.457`. -/
theorem h6_third_moment_matrix_q5_le105 {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 105)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e)
    (hcof_edges : 15 * r₆ + (10 - r₆) ≤ 105) (hcof_tri : 10 ≤ negTri)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm (i.castAdd 18))) ≤ 28 := by
  let f (i : I23) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)
  have hr₆ : r₆ ≤ 6 := (h6_coface_r6_bound_m23 r₆).2.1 hcof_edges
  have he' : (e : ℝ) ≤ 105 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 131 := by
    exact_mod_cast (h6_positive_triangle_caps_m23 e r₂ r₃ r₄ r₅ r₆ hr₆ edges).2.1 cap
  have hn : (10 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m23 (fun i => f (i.castAdd 18)) (fun i => f (i.natAdd 5))
    e (16 / 5) 726 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- Full Hermitian matrix Third-Moment Coface Exclusion for h = 6, q = 4 at e ≤ 103:
    With a 4-coface (`negTri ≥ 4`), `15 * r₆ ≤ 103` forces `r₆ ≤ 6` and `T_+ ≤ 131`,
    so `tr(A^3) ≤ 762 < 1558997/2025 ≈ 769.875`. -/
theorem h6_third_moment_matrix_q4_le103 {A : Matrix I23 I23 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 103)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 4 ≤ negTri)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm (i.castAdd 18))) ≤ 28 := by
  let f (i : I23) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 23).symm i)
  have hr₆ : r₆ ≤ 6 := (h6_coface_r6_bound_m23 r₆).2.2 (by omega)
  have he' : (e : ℝ) ≤ 103 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 131 := by
    exact_mod_cast (h6_positive_triangle_caps_m23 e r₂ r₃ r₄ r₅ r₆ hr₆ edges).2.2 cap
  have hn : (4 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m23 (fun i => f (i.castAdd 18)) (fun i => f (i.natAdd 5))
    e (5 / 2) 762 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

end AlanLewM23K5

#print axioms AlanLewM23K5.U_sharp_23_values
#print axioms AlanLewM23K5.W_sharp_critical_values
#print axioms AlanLewM23K5.global_variance_23_5
#print axioms AlanLewM23K5.phase2_closes_h_ge_16
#print axioms AlanLewM23K5.single_pos_clique_spectral_m23
#print axioms AlanLewM23K5.two_pos_cliques_asymm_spectral_m23
#print axioms AlanLewM23K5.neg_clique_spectral_closure_m23
#print axioms AlanLewM23K5.mixed_sign_cliques_spectral_m23
#print axioms AlanLewM23K5.single_pos_clique_matrix_closure_m23
#print axioms AlanLewM23K5.single_neg_clique_matrix_closure_m23
#print axioms AlanLewM23K5.mixed_sign_cliques_matrix_closure_m23
#print axioms AlanLewM23K5.two_cliques_matrix_closure_m23
#print axioms AlanLewM23K5.single_clique_energy_thresholds_m23
#print axioms AlanLewM23K5.mixed_sign_energy_thresholds_m23
#print axioms AlanLewM23K5.two_cliques_energy_thresholds_m23
#print axioms AlanLewM23K5.high_clique_energy_thresholds_m23
#print axioms AlanLewM23K5.h13_two_cliques_kyfan
#print axioms AlanLewM23K5.h13_t1_ge1_3block_closed
#print axioms AlanLewM23K5.h13_t1_eq0_pos_exact_square
#print axioms AlanLewM23K5.h13_t1_eq0_pos_p1_closed
#print axioms AlanLewM23K5.h13_t1_eq0_other_branches_closed
#print axioms AlanLewM23K5.repeated_pair_surplus_bounds_m23
#print axioms AlanLewM23K5.small_tables_match_U_W
#print axioms AlanLewM23K5.ext_cut_caps_h8_h7
#print axioms AlanLewM23K5.bootstrap_closure_h12
#print axioms AlanLewM23K5.bootstrap_closure_h11
#print axioms AlanLewM23K5.bootstrap_closure_h10
#print axioms AlanLewM23K5.bootstrap_closure_h9
#print axioms AlanLewM23K5.bootstrap_closure_h8
#print axioms AlanLewM23K5.bootstrap_closure_h7
#print axioms AlanLewM23K5.h6_coord_cut_caps_m23
#print axioms AlanLewM23K5.h6_coface_r6_bound_m23
#print axioms AlanLewM23K5.h6_positive_triangle_caps_m23
#print axioms AlanLewM23K5.coord_cut_bounds_m23
#print axioms AlanLewM23K5.coord_cut_finish_m23
#print axioms AlanLewM23K5.h345_positive_triangle_cap_m23
#print axioms AlanLewM23K5.h345_third_moment_matrix_le109
#print axioms AlanLewM23K5.h6_third_moment_matrix_q6_le107
#print axioms AlanLewM23K5.h6_third_moment_matrix_q5_le105
#print axioms AlanLewM23K5.h6_third_moment_matrix_q4_le103
