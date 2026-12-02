import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Exact Zero-Float Closure of Alan Lew Conjecture 1.5 at (m, k) = (22, 5)

Kernel-verified arithmetic, recursive, spectral, Hermitian-matrix, convex-hull
coordinate-cut, and real-algebraic certificates eliminating the exact first open
case `(m = 22, k = 5, D = 27, e ≥ 95, h ∈ {1, ..., 22})` of Alan Lew's
Conjecture 1.5, pushing the universal cutoff `N(5)` from `21` to `22` in every
dimension `r ≥ 1`.

Formalization scope (Tier A matrix theorems vs. Tier B scalar/combinatorial certificates):
- **Tier A (full Hermitian matrix theorems on `Matrix (Fin 22) (Fin 22) ℝ`):**
  `global_variance_matrix_closure_m22`, `single_pos_clique_matrix_closure_m22`,
  `single_neg_clique_matrix_closure_m22`, `mixed_sign_cliques_matrix_closure_m22`,
  `two_cliques_matrix_closure_m22`, and `h345_third_moment_matrix_le101` prove
  `S_5(A) ≤ 27` directly from spectral properties of a real symmetric 22×22 matrix `A`
  under explicit hypotheses (zero diagonal, `SignedCliqueBlock`, trace moments).
- **Tier B (scalar, real-algebraic, and combinatorial certificates):**
  The `U_sharp`/`W_sharp` recurrences, `global_variance_22_5`, `testRankOne`, the
  `h ∈ {14, 13, 12}` Ky Fan / 3-block AM-GM / centered-moment inequalities, the
  uniform row-partition/bootstrap checks (`bootstrap_closure_h*`), the coordinate-cut
  induction certificates (`h6_coord_cut_closure`, `coord_cut_bounds_m22`,
  `coord_cut_finish_m22`), and the positive-triangle cap `h345_positive_triangle_cap_m22`
  are proved as exact real- or natural-number theorems. Their link to a concrete
  signed adjacency matrix `A(F)` — together with complementation duality, the
  minimal-counterexample reduction to a connected cone-free family with
  `r ≥ 6, c = |V| - (r + 1) ≥ 9` (`|V| ≥ 16`), facet-removal counts, column-surplus
  geometry, and the triangle-count bridge for `tr(A^3)` — is carried in `AlanLewPhase2` /
  `AlanLewM20K5` and the accompanying manuscript.

Components kernel-verified below (complete kernel proofs with zero gaps, no external
decision tactics, zero floats, finite maxHeartbeats, standard axioms only):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to `n = 22`, global variance (`e ≤ 94 → 170*e ≤ 22*27^2`, plus the full matrix
   corollary `global_variance_matrix_closure_m22`, closing `h ∈ {1, 2}`), and Phase 2
   Theorem 7 rank-one subtraction (`testRankOne`, closing `h ∈ {15..22}`).
2. Unified Hermitian Matrix Theorems on `Matrix (Fin 22) (Fin 22) ℝ` using general
   `SignedCliqueBlock A C σ s` (`s i ^ 2 = 1`, `A i j = σ * s i * s j` for `i ≠ j`):
   - `global_variance_matrix_closure_m22`: closes all `tr(A^2) ≤ 188` (`e ≤ 94`).
   - `single_pos_clique_matrix_closure_m22`: separate positive-clique theorem
     (requires only `energy_pos`), closing `h ∈ {11, 10, 9, 8, 7}` at
     `e ≤ 107, 102, 98, 95, 94`.
   - `single_neg_clique_matrix_closure_m22`: separate negative-clique theorem
     (requires only `energy_neg`), closing co-star cliques `h ∈ {11, 10, 9}`
     directly (`124 ≤ 131`, `114 ≤ 123`, `110 ≤ 116`), co-star cliques `h ∈ {8, 7}`
     after Stage 1 complementation (`102 ≤ 109`, `101 ≤ 104`), and pure coface
     exclusions `q ∈ {11..4}`.
   - `mixed_sign_cliques_matrix_closure_m22`: mixed-sign `(H-star, Q-coface)`
     theorem with independent ±1 sign gauges `s, t` (genuinely satisfiable even
     when `|C ∩ D| = 2`, via `s i * s j = -t i * t j`), requiring only `energy_pm`,
     driving the sharp coface descent for `h ∈ {9, 8, 7}`.
   - `two_cliques_matrix_closure_m22`: branch-guarded asymmetric two-clique
     theorem using BOTH `d 0 ≥ h1 - 1` and `d 0 + d 1 ≥ h1 + h2 - 2` in `(+, +)`,
     closing `(13, 8)` at `2e ≤ 252`, `(12, 9)` at `2e ≤ 248`, `(12, 8)` at
     `2e ≤ 238`, `(11, 11..8)`, and `(10, 10..8)`.
3. Dimension-independent closures of `h ∈ {14, 13, 12}` (all `r ≥ 1`):
   - `h = 14`: Ky Fan (`h2 = 8`: `17 + √80 < 27`) + 3-block AM-GM `(3, 5, 3)`
     (`h2 ≤ 7`: `Q_{+1} ≤ 27 - 599/930`).
   - `h = 13`: Ky Fan (`h2 = 9`: `17 + √90 < 27`) + two-clique matrix
     (`h2 = 8`, `e ≤ 78 + 18 + U_sharp(9, 8) = 126`, full `rem × 2` included) +
     3-block AM-GM `(3, 11/2, 3)` (`h2 ≤ 7`: `Q_{+1} ≤ 27 - 421/1320`).
   - `h = 12`: Ky Fan (`h2 = 10`: `17 + √100 = 27`) + two-clique matrix
     (`h2 = 9`, `e ≤ 66 + 20 + U_sharp(10, 9) = 124`; `h2 = 8`,
     `e ≤ 66 + 20 + U_sharp(10, 8) = 119`, full `rem × 2` included) +
     3-block AM-GM `(3, 11/2, 3)` (`t1 ≥ 1`: `Q_{+1} ≤ 27 - 505/6336`) +
     exact eigenvector `u` (`11σ`) with exact perfect square
     `27 - Q(p0) = (21/20)*(p0 - 2/3)^2 ≥ 0` and 3 centered moment branches (`t1 = 0`).
4. Multi-Stage Mixed-Sign Spectral Bootstrap + Uniform Row-Partition Closure of
   `h ∈ {11, 10, 9, 8, 7}` and `h = 6` Stage 0 (connected cone-free `r ≥ 6, c ≥ 9`):
   - Zero hand-coded special cases in `rowValueM22`: uses only the column-surplus
     bound plus two uniform deep-facet bounds (outside-triangle coface bound
     and first-omitter connected ordering bound).
   - `h = 11`: co-star closed (`124 ≤ 131`); star `q = 10, j ≤ 10 => e ≤ 115 => q = 8, j ≤ 8 => e ≤ 108 => q = 7, j ≤ 7 => e ≤ 104 ≤ 107`.
   - `h = 10`: co-star closed (`114 ≤ 123`); star `q = 8, j ≤ 9 => e ≤ 105 => q = 7, j ≤ 7 => e ≤ 102 ≤ 102`.
   - `h = 9`: co-star closed directly (`110 ≤ 116`); star `q = 9 => 105 => q = 7 => 102 => q = 5 => 100 => q = 4 => 98` (closed).
   - `h = 8`: co-star closed via complementation (`F^c` has star of size 8 and `r^c ≥ 8 ≥ 6`, so Stage 1 gives `e ≤ 102 ≤ 109`, closed by `single_neg_clique_matrix_closure_m22`); star `q = 8 => 102` (excludes 8- and 7-cofaces) `=> q = 6 => 101 => q = 5 => 99 => q = 4 => 97 => q = 3 => 95` (closed).
   - `h = 7`: co-star closed via complementation (`F^c` has star of size 7 and `r^c ≥ 8 ≥ 6`, so Stage 1 gives `e ≤ 101 ≤ 104`, closed by `single_neg_clique_matrix_closure_m22`); star `q = 7 => 101 => q = 6 => 99 => q = 5 => 96 => q = 4 => 95 => q = 3 => 93 ≤ 94` (closed).
   - `h = 6` Stage 0: `q = 6 => 100` (excludes `6`-coface, so `q ≤ 5`).
5. Internal-Edge-Refined Asymmetric Coordinate-Cut Convex-Hull Strong Induction
   Closure of `h = 6` (`q ∈ {5, 4, 3}`, connected cone-free `r ≥ 6, c ≥ 9`):
   - `q = 5 => C_5(22) = 97 => q = 4 => C_4(22) = 95 => q = 3 => C_3(22) = 92 ≤ 94` (global variance).
6. Universal Closure of `h = 3` (all `r ≥ 1`) and `h ∈ {4, 5}` (connected cone-free
   `r ≥ 6, c ≥ 9, |V| ≥ 16`):
   - Coordinate-cut strong induction gives `C(16..22) = 67, 71, 76, 82, 87, 91, 97`,
     yielding `e(F) ≤ 97` for `h ∈ {4, 5}` (and `U_sharp(22, 3) = 95` for `h = 3`).
   - Full Hermitian matrix Third-Moment Spectral Theorem (`h345_third_moment_matrix_le101`):
     closes ALL `e ≤ 101` in every dimension `r ≥ 1` (`T_+ ≤ 100 => tr(A^3) ≤ 600`,
     whereas `S_5 > 27` forces `tr(A^3) > 4377027/7225 ≈ 605.817 > 600`).
-/

namespace AlanLewM22K5

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 22 -/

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

def tableU22 : List (List ℕ) := buildTableU 22

def U_sharp (n h : ℕ) : ℕ := (tableU22.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp at n = 22. -/
theorem U_sharp_22_values :
    U_sharp 22 1 = 0 ∧ U_sharp 22 2 = 85 ∧ U_sharp 22 3 = 95 ∧
    U_sharp 22 4 = 106 ∧ U_sharp 22 5 = 116 ∧ U_sharp 22 6 = 114 ∧
    U_sharp 22 7 = 111 ∧ U_sharp 22 8 = 110 ∧ U_sharp 22 9 = 110 ∧
    U_sharp 22 10 = 114 ∧ U_sharp 22 11 = 124 ∧ U_sharp 22 12 = 131 ∧
    U_sharp 22 13 = 132 ∧ U_sharp 22 14 = 135 ∧ U_sharp 22 15 = 140 ∧
    U_sharp 22 16 = 147 ∧ U_sharp 22 17 = 156 ∧ U_sharp 22 18 = 167 ∧
    U_sharp 22 19 = 180 ∧ U_sharp 22 20 = 195 ∧ U_sharp 22 21 = 212 ∧
    U_sharp 22 22 = 231 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 22, k = 5. -/
theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 9 7 = 26 ∧ W_sharp 10 7 = 30 ∧
    U_sharp 9 8 = 30 ∧ U_sharp 10 9 = 38 ∧ U_sharp 10 8 = 33 ∧
    W_sharp 11 10 = 47 ∧ W_sharp 12 9 = 45 ∧ W_sharp 13 9 = 50 ∧
    W_sharp 14 8 = 55 ∧ W_sharp 15 7 = 60 ∧ W_sharp 16 6 = 67 := by
  decide

/-- Global variance test at (n, k) = (22, 5), D = 27: e ≤ 94 → 2*5*17*e ≤ 22*27^2. -/
theorem global_variance_22_5 (e : ℕ) (he : e ≤ 94) :
    2 * 5 * (22 - 5) * e ≤ 22 * 27 ^ 2 := by
  omega

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {15, ..., 22}. -/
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

theorem phase2_closes_h_ge_15 :
    (List.range 8).all (fun idx =>
      let h := idx + 15
      testRankOne 22 5 h (U_sharp 22 h)) = true := by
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

/-! ## 2. Unified Single-Clique, Mixed-Sign, & Asymmetric Two-Clique Hermitian Matrix Theorems at m = 22 -/

abbrev I22 := Fin 22

def topFiveTerm (d : I22 → ℝ) (i : I22) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I22 → ℝ) : ℝ := ∑ i, topFiveTerm d i

/-- Spectral quadratic-center lemma for a single positive clique at (m, k) = (22, 5), D = 27:
    If d_0 ≥ P (with 27/5 ≤ P ≤ 27) and ∑ d_i^2 ≤ P^2 + (27 - P)^2/4 + 729/17,
    then S5 d ≤ 27. -/
theorem single_pos_clique_spectral_m22 (d : I22 → ℝ) (P : ℝ)
    (hP_lo : 27 / 5 ≤ P) (hP_hi : P ≤ 27)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (27 - P) ^ 2 / 4 + 729 / 17)
    (h0 : P ≤ d 0) :
    S5 d ≤ 27 := by
  let c : I22 → ℝ := fun i =>
    if i = 0 then P else if i.val < 5 then (27 - P) / 4 else -(27 / 17)
  have point (i : I22) :
      -(54 / 17) * d i + (2 * ((27 - P) / 4 + 27 / 17)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (27 - P) / 4)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₅, ↓reduceIte,
        mul_zero, add_zero]
    · nlinarith [sq_nonneg (d i - (27 - P) / 4)]
    · nlinarith [sq_nonneg (d i + 27 / 17)]
  have cost : ∑ i : I22, (c i) ^ 2 = P ^ 2 + (27 - P) ^ 2 / 4 + 729 / 17 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Refined asymmetric spectral quadratic-center lemma for two positive cliques at
    (m, k) = (22, 5), D = 27:
    If d_0 ≥ P1, d_0 + d_1 ≥ P1 + P2 (with P1 ≥ P2 ≥ (27 - P1 - P2)/3 and P1 + P2 ≤ 27)
    and ∑ d_i^2 ≤ P1^2 + P2^2 + (27 - P1 - P2)^2/3 + 729/17, then S5 d ≤ 27. -/
theorem two_pos_cliques_asymm_spectral_m22 (d : I22 → ℝ) (P1 P2 : ℝ)
    (h12 : P2 ≤ P1) (h2c : 27 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 ≤ 27)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (27 - P1 - P2) ^ 2 / 3 + 729 / 17)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) :
    S5 d ≤ 27 := by
  let c : I22 → ℝ := fun i =>
    if i = 0 then P1
    else if i = 1 then P2
    else if i.val < 5 then (27 - P1 - P2) / 3
    else -(27 / 17)
  have point (i : I22) :
      -(54 / 17) * d i + (2 * ((27 - P1 - P2) / 3 + 27 / 17)) * topFiveTerm d i +
        (if i = 0 then (2 * (P1 - P2)) * d i else 0) +
        (if i = 0 then (2 * (P2 - (27 - P1 - P2) / 3)) * d i else 0) +
        (if i = 1 then (2 * (P2 - (27 - P1 - P2) / 3)) * d i else 0) -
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
    · nlinarith [sq_nonneg (d i - (27 - P1 - P2) / 3)]
    · nlinarith [sq_nonneg (d i + 27 / 17)]
  have cost : ∑ i : I22, (c i) ^ 2 = P1 ^ 2 + P2 ^ 2 + (27 - P1 - P2) ^ 2 / 3 + 729 / 17 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for ≥ 1 negative clique at (m, k) = (22, 5), D = 27:
    If d_21 ≤ -L (with 27/17 ≤ L ≤ 27) and ∑ d_i^2 ≤ 729/5 + L^2 + (27 - L)^2/16,
    then S5 d ≤ 27. -/
theorem neg_clique_spectral_closure_m22 (d : I22 → ℝ) (L : ℝ)
    (hL_lo : 27 / 17 ≤ L) (hL_hi : L ≤ 27)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 729 / 5 + L ^ 2 + (27 - L) ^ 2 / 16)
    (neg : d 21 ≤ -L) :
    S5 d ≤ 27 := by
  let c : I22 → ℝ := fun i =>
    if i = 21 then -L else if i.val < 5 then 27 / 5 else -(27 - L) / 16
  have point (i : I22) :
      -(2 * (27 - L) / 16) * d i + (2 * (27 / 5 + (27 - L) / 16)) * topFiveTerm d i -
        (if i = 21 then (2 * (L - (27 - L) / 16)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h : i = 21
    · subst i
      simp only [topFiveTerm, c, ↓reduceIte]
      have h21 : ¬((21 : I22).val < 5) := by decide
      simp only [h21, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 21 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h, h₅, ↓reduceIte, mul_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - 27 / 5)]
    · nlinarith [sq_nonneg (d i + (27 - L) / 16)]
  have cost : ∑ i : I22, (c i) ^ 2 = 729 / 5 + L ^ 2 + (27 - L) ^ 2 / 16 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for mixed-sign cliques (+, -) at (m, k) = (22, 5), D = 27:
    If d_0 ≥ P (27/5 ≤ P < 27), d_21 ≤ -L (27/17 ≤ L ≤ 27), and
    ∑ d_i^2 ≤ P^2 + (27 - P)^2/4 + L^2 + (27 - L)^2/16, then S5 d ≤ 27.
    Note: holds even at equality ∑ d_i^2 = E because (27 - P)/4 + (27 - L)/16 > 0. -/
theorem mixed_sign_cliques_spectral_m22 (d : I22 → ℝ) (P L : ℝ)
    (hP_lo : 27 / 5 ≤ P) (hP_hi : P < 27)
    (hL_lo : 27 / 17 ≤ L) (hL_hi : L ≤ 27)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (27 - P) ^ 2 / 4 + L ^ 2 + (27 - L) ^ 2 / 16)
    (h0 : P ≤ d 0) (h21 : d 21 ≤ -L) :
    S5 d ≤ 27 := by
  let c : I22 → ℝ := fun i =>
    if i = 0 then P
    else if i = 21 then -L
    else if i.val < 5 then (27 - P) / 4
    else -(27 - L) / 16
  have point (i : I22) :
      -(2 * (27 - L) / 16) * d i + (2 * ((27 - P) / 4 + (27 - L) / 16)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (27 - P) / 4)) * d i else 0) -
        (if i = 21 then (2 * (L - (27 - L) / 16)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have h021 : (0 : I22) ≠ 21 := by decide
      simp only [h021, ↓reduceIte, sub_zero]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₂₁ : i = 21
    · subst i
      simp only [topFiveTerm, c, h₀, ↓reduceIte]
      have h21lt : ¬((21 : I22).val < 5) := by decide
      simp only [h21lt, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 21 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₂₁, h₅, ↓reduceIte,
        mul_zero, add_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - (27 - P) / 4)]
    · nlinarith [sq_nonneg (d i + (27 - L) / 16)]
  have cost : ∑ i : I22, (c i) ^ 2 = P ^ 2 + (27 - P) ^ 2 / 4 + L ^ 2 + (27 - L) ^ 2 / 16 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  have h1 : 0 ≤ (P - (27 - P) / 4) * (d 0 - P) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (L - (27 - L) / 16) * (-L - d 21) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (27 - P) / 4 + (27 - L) / 16 := by linarith
  unfold S5
  nlinarith

private abbrev V22 := EuclideanSpace ℝ I22
private noncomputable def rawVec (C : Finset I22) (s : I22 → ℝ) : V22 :=
  ∑ i ∈ C, s i • EuclideanSpace.basisFun I22 ℝ i
private noncomputable def unitVec (C : Finset I22) (s : I22 → ℝ) : V22 :=
  ‖rawVec C s‖⁻¹ • rawVec C s

private theorem rawVec_sq (C : Finset I22) (s : I22 → ℝ) (hs : ∀ i ∈ C, s i ^ 2 = 1) :
    ‖rawVec C s‖ ^ 2 = C.card := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rawVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  have hterm : ∀ i ∈ C, (∑ j ∈ C, s j * (s i * if i = j then (1 : ℝ) else 0)) = 1 := by
    intro i hi
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, mul_one]
      have := hs i hi
      nlinarith
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hni
      exact absurd hi hni
  have hterm' : ∀ i ∈ C, (∑ j ∈ C, s i * (s j * if i = j then (1 : ℝ) else 0)) = 1 := by
    intro i hi
    simpa [mul_left_comm] using hterm i hi
  rw [Finset.sum_congr rfl (fun i hi => by
    have := hterm' i hi
    simpa [mul_left_comm] using this)]
  simp

private theorem unitVec_norm {C : Finset I22} {s : I22 → ℝ} (h : 0 < C.card)
    (hs : ∀ i ∈ C, s i ^ 2 = 1) : ‖unitVec C s‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C s‖ ≠ 0 := by nlinarith [rawVec_sq C s hs]
  simp [unitVec, norm_smul, hn]

private theorem unitVec_orthogonal {C D : Finset I22} {s t : I22 → ℝ} (h : Disjoint C D) :
    ⟪unitVec C s, unitVec D t⟫ = 0 := by
  suffices hh : ⟪rawVec C s, rawVec D t⟫ = 0 by
    simp [unitVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
    have hne : j ≠ i := fun heq => Finset.disjoint_left.mp h (heq ▸ hj) hi
    simp [hne]))

/-- Signed clique block on `C` with overall sign `σ ∈ {+1, -1}` and ±1 gauge `s : I22 → ℝ`:
    off-diagonal entries satisfy `A i j = σ * s i * s j`.
    Crucially, an `H`-star `(C, +1, s)` and a `Q`-coface `(D, -1, t)` overlapping in 2 facets
    `{u, v}` are simultaneously satisfiable whenever `s u * s v = -(t u * t v)`. -/
def SignedCliqueBlock (A : Matrix I22 I22 ℝ) (C : Finset I22) (σ : ℝ) (s : I22 → ℝ) : Prop :=
  (∀ i ∈ C, s i ^ 2 = 1) ∧
  (∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else σ * s i * s j)

private theorem unitVec_ray {A : Matrix I22 I22 ℝ} {C : Finset I22} {σ : ℝ} {s : I22 → ℝ}
    (h : 0 < C.card) (block : SignedCliqueBlock A C σ s) :
    ⟪unitVec C s, A.toEuclideanLin (unitVec C s)⟫ = (C.card - 1 : ℝ) * σ := by
  have hs := block.1
  have hA := block.2
  have entry (i j : I22) :
      ⟪EuclideanSpace.basisFun I22 ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun I22 ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : I22) (hi : i ∈ C) : ∑ j ∈ C, s i * s j * A i j = (C.card - 1 : ℝ) * σ := by
    calc
      _ = ∑ j ∈ C, (σ - if i = j then σ else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [hA i hi j hj]
        split
        · simp
        · have hsi : s i ^ 2 = 1 := hs i hi
          have hsj : s j ^ 2 = 1 := hs j hj
          have : s i * s j * (σ * s i * s j) = σ * (s i ^ 2) * (s j ^ 2) := by ring
          rw [this, hsi, hsj]
          ring
      _ = _ := by simp [sum_sub_distrib, hi]; ring
  have rawVal : ⟪rawVec C s, A.toEuclideanLin (rawVec C s)⟫ = C.card * ((C.card - 1 : ℝ) * σ) := by
    simp only [rawVec, map_sum, map_smul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, entry]
    rw [Finset.sum_comm]
    calc
      _ = ∑ i ∈ C, ∑ j ∈ C, s i * s j * A i j := by
        apply Finset.sum_congr rfl; intro i hi
        apply Finset.sum_congr rfl; intro j hj
        ring
      _ = ∑ i ∈ C, ((C.card - 1 : ℝ) * σ) := Finset.sum_congr rfl sumRow
      _ = _ := by simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C s‖ ≠ 0 := by nlinarith [rawVec_sq C s hs]
  simp only [unitVec, map_smul, real_inner_smul_left, real_inner_smul_right, rawVal]
  field_simp
  rw [rawVec_sq C s hs]

private theorem rayleigh_bounds_from_operator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 22) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 21 ≤ ⟪v, A v⟫ ∧ ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I22) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫ ^ 2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hA (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have term (i : I22) : d 21 * ⟪v, b i⟫ ^ 2 ≤ d i * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · have term (i : I22) : d i * ⟪v, b i⟫ ^ 2 ≤ d 0 * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · let w (i : I22) := ∑ j, ⟪v j, b i⟫ ^ 2
    have nonneg (i : I22) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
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
    have term (i : I22) :
        d i * w i ≤ d 1 * w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases h₀ : i = 0
      · subst i; simp; ring_nf; rfl
      · simp only [h₀, ↓reduceIte, add_zero]
        have h1 : (1 : I22) ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (sorted h1) (nonneg i)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    simp only [sum_add_distrib, ← mul_sum, total, sum_ite_eq', mem_univ, ite_true] at bound
    have h01 : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (sorted (by omega))
    nlinarith

/-- Global variance Hermitian matrix closure at (m, k) = (22, 5), D = 27:
    If `A` is Hermitian with zero diagonal and `tr(A^2) ≤ 188` (i.e. `e ≤ 94`), then `S5(A) ≤ 27`. -/
theorem global_variance_matrix_closure_m22 {A : Matrix I22 I22 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    (energy : (A * A).trace ≤ 188) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V22 = 22)) ≤ 27 := by
  classical
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V22 = 22 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I22) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  by_cases h0 : 27 / 5 ≤ d 0
  · have traceZero : ∑ i, d i = 0 := by
      have ht : LinearMap.trace ℝ V22 A.toEuclideanLin = 0 := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
        simp [Matrix.trace, diagonal]
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
      simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
    have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
      have ht : LinearMap.trace ℝ V22 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
      simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
    apply single_pos_clique_spectral_m22 d (27 / 5) (by norm_num) (by norm_num) traceZero
    · rw [traceSq]
      linarith
    · exact h0
  · have hlt : d 0 ≤ 27 / 5 := le_of_not_ge h0
    have hterm (i : I22) : topFiveTerm d i ≤ if i.val < 5 then (27 / 5 : ℝ) else 0 := by
      by_cases h₅ : i.val < 5
      · simp only [topFiveTerm, h₅, ↓reduceIte]
        exact le_trans (sorted (Fin.zero_le i)) hlt
      · simp only [topFiveTerm, h₅, ↓reduceIte, le_refl]
    have hsum := Finset.sum_le_sum (s := univ) (fun i _ => hterm i)
    have hconst : (∑ i : I22, if i.val < 5 then (27 / 5 : ℝ) else 0) = 27 := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      norm_num
    unfold S5
    linarith

/-- Separate positive single-clique Hermitian matrix closure at (m, k) = (22, 5), D = 27.
    Requires only `energy_pos` (no co-star energy hypothesis). -/
theorem single_pos_clique_matrix_closure_m22 {A : Matrix I22 I22 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I22} {h1 : ℕ} (hc : C.card = h1)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 22)
    (energy_pos : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (28 - h1 : ℝ) ^ 2 / 4 + 729 / 17)
    {s : I22 → ℝ} (cPosBlock : SignedCliqueBlock A C 1 s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V22 = 22)) ≤ 27 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V22 = 22 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I22) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V22 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V22 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitVec C s) (unitVec_norm cPos cPosBlock.1)).2
    rw [unitVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  apply single_pos_clique_spectral_m22 d (h1 - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 22 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (27 - ((h1 : ℝ) - 1)) = (28 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_pos
  · exact h0

/-- Separate negative single-clique (coface) Hermitian matrix closure at (m, k) = (22, 5), D = 27.
    Requires only `energy_neg` (no star energy hypothesis). -/
theorem single_neg_clique_matrix_closure_m22 {A : Matrix I22 I22 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I22} {q : ℕ} (hc : C.card = q)
    (qlo : 3 ≤ q) (qhi : q ≤ 22)
    (energy_neg : (A * A).trace ≤ 729 / 5 + ((q - 1 : ℝ)) ^ 2 + (28 - q : ℝ) ^ 2 / 16)
    {s : I22 → ℝ} (cNegBlock : SignedCliqueBlock A C (-1) s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V22 = 22)) ≤ 27 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V22 = 22 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I22) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V22 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V22 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h21 : d 21 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitVec C s) (unitVec_norm cPos cNegBlock.1)).1
    rw [unitVec_ray cPos cNegBlock, hc] at hb
    linarith
  apply neg_clique_spectral_closure_m22 d (q - 1)
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 22 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (27 - ((q : ℝ) - 1)) = (28 - (q : ℝ)) := by ring
    rw [this]
    exact energy_neg
  · exact h21

/-- Mixed-sign (H-star + Q-coface) Hermitian matrix closure at (m, k) = (22, 5), D = 27.
    Uses independent ±1 sign gauges `s, t` so overlapping stars and cofaces with `|C ∩ D| = 2`
    (`s u * s v = -(t u * t v)`) are genuinely satisfiable; requires only `energy_pm`. -/
theorem mixed_sign_cliques_matrix_closure_m22 {A : Matrix I22 I22 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I22} {h1 q : ℕ} (hc : C.card = h1) (hd : D.card = q)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 22) (qlo : 3 ≤ q) (qhi : q ≤ 22)
    (energy_pm : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (28 - h1 : ℝ) ^ 2 / 4 +
      ((q - 1 : ℝ)) ^ 2 + (28 - q : ℝ) ^ 2 / 16)
    {s t : I22 → ℝ}
    (cPosBlock : SignedCliqueBlock A C 1 s) (dNegBlock : SignedCliqueBlock A D (-1) t) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V22 = 22)) ≤ 27 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V22 = 22 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I22) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V22 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V22 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitVec C s) (unitVec_norm cPos cPosBlock.1)).2
    rw [unitVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  have h21 : d 21 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitVec D t) (unitVec_norm dPos dNegBlock.1)).1
    rw [unitVec_ray dPos dNegBlock, hd] at hb
    linarith
  apply mixed_sign_cliques_spectral_m22 d (h1 - 1) (q - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 22 := by exact_mod_cast hhi
    linarith
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 22 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have h28a : (27 - ((h1 : ℝ) - 1)) = (28 - (h1 : ℝ)) := by ring
    have h28b : (27 - ((q : ℝ) - 1)) = (28 - (q : ℝ)) := by ring
    rw [h28a, h28b]
    exact energy_pm
  · exact h0
  · exact h21

/-- Branch-guarded asymmetric two-clique Hermitian matrix closure at (m, k) = (22, 5), D = 27:
    Each energy hypothesis is guarded by its corresponding sign branch. -/
theorem two_cliques_matrix_closure_m22 {A : Matrix I22 I22 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I22} (disjoint : Disjoint C D)
    {h1 h2 : ℕ} (hc : C.card = h1) (hd : D.card = h2)
    (hle : h2 ≤ h1) (h1lo : 7 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 32 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 22)
    {s t : I22 → ℝ}
    (energy_pp : SignedCliqueBlock A C 1 s → SignedCliqueBlock A D 1 t →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
        (29 - h1 - h2 : ℝ) ^ 2 / 3 + 729 / 17)
    (energy_pm : SignedCliqueBlock A C 1 s → SignedCliqueBlock A D (-1) t →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (28 - h1 : ℝ) ^ 2 / 4 +
        ((h2 - 1 : ℝ)) ^ 2 + (28 - h2 : ℝ) ^ 2 / 16)
    (energy_neg : SignedCliqueBlock A C (-1) s →
      (A * A).trace ≤ 729 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (28 - h1 : ℝ) ^ 2 / 16)
    (cSign : SignedCliqueBlock A C 1 s ∨ SignedCliqueBlock A C (-1) s)
    (dSign : SignedCliqueBlock A D 1 t ∨ SignedCliqueBlock A D (-1) t) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V22 = 22)) ≤ 27 := by
  classical
  rcases cSign with c | c
  · rcases dSign with dd | dd
    · have cPos : 0 < C.card := by omega
      have dPos : 0 < D.card := by omega
      let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
      let dimV : Module.finrank ℝ V22 = 22 := finrank_euclideanSpace_fin
      let b := hA.eigenvectorBasis dimV
      let d := hA.eigenvalues dimV
      have eig (i : I22) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
      have traceZero : ∑ i, d i = 0 := by
        have ht : LinearMap.trace ℝ V22 A.toEuclideanLin = 0 := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
          simp [Matrix.trace, diagonal]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
      have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
        have ht : LinearMap.trace ℝ V22 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
      have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
      have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
        have hb := (hray1 (unitVec C s) (unitVec_norm cPos c.1)).2
        rw [unitVec_ray cPos c, hc, mul_one] at hb
        exact hb
      have h01 : (h1 - 1 : ℝ) + (h2 - 1 : ℝ) ≤ d 0 + d 1 := by
        have hv : Orthonormal ℝ ![unitVec C s, unitVec D t] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [unitVec_orthogonal disjoint, unitVec_orthogonal disjoint.symm,
              unitVec_norm cPos c.1, unitVec_norm dPos dd.1]
        have hb := hray2 ![unitVec C s, unitVec D t] hv
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          unitVec_ray cPos c, unitVec_ray dPos dd, hc, hd, mul_one] at hb
        linarith
      apply two_pos_cliques_asymm_spectral_m22 d (h1 - 1) (h2 - 1)
      · have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hle
        linarith
      · have : (32 : ℝ) ≤ (h1 : ℝ) + 4 * (h2 : ℝ) := by exact_mod_cast hbind
        linarith
      · have : (h1 : ℝ) + (h2 : ℝ) ≤ 22 := by exact_mod_cast hsum_hi
        linarith
      · exact traceZero
      · rw [traceSq]
        have : (27 - ((h1 : ℝ) - 1) - ((h2 : ℝ) - 1)) = (29 - (h1 : ℝ) - (h2 : ℝ)) := by ring
        rw [this]
        exact energy_pp c dd
      · exact h0
      · exact h01
    · exact mixed_sign_cliques_matrix_closure_m22 symm diagonal hc hd h1lo (by omega) h2lo (by omega)
        (energy_pm c dd) c dd
  · exact single_neg_clique_matrix_closure_m22 symm diagonal hc (by omega) (by omega)
      (energy_neg c) c

/-- Exact single-clique energy thresholds at (m, k) = (22, 5), D = 27:
    Positive stars: h = 11 (e ≤ 107), h = 10 (e ≤ 102), h = 9 (e ≤ 98), h = 8 (e ≤ 95), h = 7 (e ≤ 94);
    Pure co-stars: q = 11 (e ≤ 131), q = 10 (e ≤ 123), q = 9 (e ≤ 116), q = 8 (e ≤ 109),
                   q = 7 (e ≤ 104), q = 6 (e ≤ 100), q = 5 (e ≤ 97), q = 4 (e ≤ 95). -/
theorem single_clique_energy_thresholds_m22 :
    -- Positive stars
    (214 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 4 + 729 / 17 ∧
    (204 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 4 + 729 / 17 ∧
    (196 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 4 + 729 / 17 ∧
    (190 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 4 + 729 / 17 ∧
    (188 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (28 - 7 : ℝ) ^ 2 / 4 + 729 / 17 ∧
    -- Pure negative co-stars
    (262 : ℝ) ≤ 729 / 5 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    (246 : ℝ) ≤ 729 / 5 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 ∧
    (232 : ℝ) ≤ 729 / 5 + (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 16 ∧
    (218 : ℝ) ≤ 729 / 5 + (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 16 ∧
    (208 : ℝ) ≤ 729 / 5 + (7 - 1 : ℝ) ^ 2 + (28 - 7 : ℝ) ^ 2 / 16 ∧
    (200 : ℝ) ≤ 729 / 5 + (6 - 1 : ℝ) ^ 2 + (28 - 6 : ℝ) ^ 2 / 16 ∧
    (194 : ℝ) ≤ 729 / 5 + (5 - 1 : ℝ) ^ 2 + (28 - 5 : ℝ) ^ 2 / 16 ∧
    (190 : ℝ) ≤ 729 / 5 + (4 - 1 : ℝ) ^ 2 + (28 - 4 : ℝ) ^ 2 / 16 := by
  norm_num

/-- Exact mixed-sign (H-star + Q-coface) energy thresholds used in the middle descent
    for h ∈ {9, 8, 7} at (m, k) = (22, 5), D = 27. -/
theorem mixed_sign_energy_thresholds_m22 :
    -- h = 9: (9, 6) at e ≤ 102 (2e ≤ 204), (9, 5) at e ≤ 100 (2e ≤ 200)
    (204 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (28 - 6 : ℝ) ^ 2 / 16 ∧
    (200 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (28 - 5 : ℝ) ^ 2 / 16 ∧
    -- h = 8: (8, 6) at e ≤ 101 (2e ≤ 202), (8, 5) at e ≤ 99 (2e ≤ 198), (8, 4) at e ≤ 97 (2e = 194)
    (202 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (28 - 6 : ℝ) ^ 2 / 16 ∧
    (198 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (28 - 5 : ℝ) ^ 2 / 16 ∧
    (194 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 4 + (4 - 1 : ℝ) ^ 2 + (28 - 4 : ℝ) ^ 2 / 16 ∧
    -- h = 7: (7, 6) at e ≤ 99 (2e ≤ 198), (7, 5) at e ≤ 96 (2e ≤ 192), (7, 4) at e ≤ 95 (2e ≤ 190)
    (198 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (28 - 7 : ℝ) ^ 2 / 4 + (6 - 1 : ℝ) ^ 2 + (28 - 6 : ℝ) ^ 2 / 16 ∧
    (192 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (28 - 7 : ℝ) ^ 2 / 4 + (5 - 1 : ℝ) ^ 2 + (28 - 5 : ℝ) ^ 2 / 16 ∧
    (190 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (28 - 7 : ℝ) ^ 2 / 4 + (4 - 1 : ℝ) ^ 2 + (28 - 4 : ℝ) ^ 2 / 16 := by
  norm_num

/-- Exact asymmetric two-clique energy thresholds at (m, k) = (22, 5), D = 27:
    (13, 8) at e ≤ 126 (2e ≤ 252), (12, 9) at e ≤ 124 (2e ≤ 248), (12, 8) at e ≤ 119 (2e ≤ 238),
    (11, 11) at e ≤ 124 (2e ≤ 248), (11, 10) at e ≤ 115 (2e ≤ 230), (11, 9) at e ≤ 115 (2e ≤ 230),
    (11, 8) at e ≤ 108 (2e ≤ 216), (10, 10) at e ≤ 114 (2e ≤ 228), (10, 9) at e ≤ 105 (2e ≤ 210),
    (10, 8) at e ≤ 105 (2e ≤ 210). -/
theorem two_cliques_energy_thresholds_m22 :
    -- (13, 8) at e ≤ 126 (2e ≤ 252)
    (252 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (29 - 13 - 8 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (252 : ℝ) ≤ (13 - 1 : ℝ) ^ 2 + (28 - 13 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 16 ∧
    (252 : ℝ) ≤ 729 / 5 + (13 - 1 : ℝ) ^ 2 + (28 - 13 : ℝ) ^ 2 / 16 ∧
    -- (12, 9) at e ≤ 124 (2e ≤ 248)
    (248 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (29 - 12 - 9 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (248 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (28 - 12 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 16 ∧
    (248 : ℝ) ≤ 729 / 5 + (12 - 1 : ℝ) ^ 2 + (28 - 12 : ℝ) ^ 2 / 16 ∧
    -- (12, 8) at e ≤ 119 (2e ≤ 238)
    (238 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (29 - 12 - 8 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (238 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (28 - 12 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 16 ∧
    (238 : ℝ) ≤ 729 / 5 + (12 - 1 : ℝ) ^ 2 + (28 - 12 : ℝ) ^ 2 / 16 ∧
    -- (11, 11) at e ≤ 124 (2e ≤ 248)
    (248 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (11 - 1 : ℝ) ^ 2 + (29 - 11 - 11 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (248 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 4 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    (248 : ℝ) ≤ 729 / 5 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    -- (11, 10) at e ≤ 115 (2e ≤ 230)
    (230 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (29 - 11 - 10 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (230 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 ∧
    (230 : ℝ) ≤ 729 / 5 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    -- (11, 9) at e ≤ 115 (2e ≤ 230)
    (230 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (29 - 11 - 9 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (230 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 16 ∧
    (230 : ℝ) ≤ 729 / 5 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    -- (11, 8) at e ≤ 108 (2e ≤ 216)
    (216 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (29 - 11 - 8 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (216 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 16 ∧
    (216 : ℝ) ≤ 729 / 5 + (11 - 1 : ℝ) ^ 2 + (28 - 11 : ℝ) ^ 2 / 16 ∧
    -- (10, 10) at e ≤ 114 (2e ≤ 228)
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (29 - 10 - 10 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (228 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 ∧
    (228 : ℝ) ≤ 729 / 5 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 ∧
    -- (10, 9) at e ≤ 105 (2e ≤ 210)
    (210 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (29 - 10 - 9 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (210 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (28 - 9 : ℝ) ^ 2 / 16 ∧
    (210 : ℝ) ≤ 729 / 5 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 ∧
    -- (10, 8) at e ≤ 105 (2e ≤ 210)
    (210 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (29 - 10 - 8 : ℝ) ^ 2 / 3 + 729 / 17 ∧
    (210 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (28 - 8 : ℝ) ^ 2 / 16 ∧
    (210 : ℝ) ≤ 729 / 5 + (10 - 1 : ℝ) ^ 2 + (28 - 10 : ℝ) ^ 2 / 16 := by
  norm_num

/-! ## 3. Dimension-Independent Closures of h = 14, 13, 12 (all r ≥ 1) -/

/-- Subcase h = 14, h2 = 8 (rem = 0, bipartite A_off with ≤ 16 edges):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 17 and S_5(A_off) ≤ √(5 * 16) = √80 < 10. -/
theorem h14_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 16) :
    17 + s_off ≤ 27 := by
  nlinarith

lemma h14_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 14) / 3 + (2 * t2 + 13 * t1 / 14) / 5 + (2 * e_ext) / (4 * 3) ≤ 211 / 30 := by
  linarith

lemma h14_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 13 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 27 := by
  have h1 : 0 ≤ (31 / 40 : ℝ) * (p0 + (15 / 31) * p - 35 / 31) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 31 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (388 / 31 : ℝ) * (1 - p) := by linarith
  have hid :
      27 - (p * 13 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (31 / 40) * (p0 + (15 / 31) * p - 35 / 31) ^ 2 +
      (6 / 31) * (1 - p) ^ 2 + (388 / 31) * (1 - p) + 599 / 930 := by
    ring
  linarith

lemma h14_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-13) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 27 := by
  have h1 : 0 ≤ (31 / 40 : ℝ) * (p0 + (15 / 31) * p - 75 / 31) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 31 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (436 / 31 : ℝ) * p := by linarith
  have hid :
      27 - (p * (-13) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (31 / 40) * (p0 + (15 / 31) * p - 75 / 31) ^ 2 +
      (6 / 31) * p ^ 2 + (436 / 31) * p + 9119 / 930 := by
    ring
  linarith

theorem h14_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 14)
    (hB : B_norm ^ 2 = 2 * t2 + 13 * t1 / 14)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 13 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 27 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h14_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h14_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h14_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 13, h2 = 9 (rem = 0, bipartite A_off with ≤ 18 edges):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 17 and S_5(A_off) ≤ √(5 * 18) = √90 < 10. -/
theorem h13_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 18) :
    17 + s_off ≤ 27 := by
  nlinarith

lemma h13_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26) :
    (t1 / 13) / 3 + (2 * t2 + 12 * t1 / 13) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 251 / 33 := by
  linarith

lemma h13_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 12 - p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 27 := by
  have h1 : 0 ≤ (5 / 6 : ℝ) * (p0 + (2 / 5) * p - 11 / 10) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (56 / 5 : ℝ) * (1 - p) := by linarith
  have hid :
      27 - (p * 12 - p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (5 / 6) * (p0 + (2 / 5) * p - 11 / 10) ^ 2 +
      (1 / 5) * (1 - p) ^ 2 + (56 / 5) * (1 - p) + 421 / 1320 := by
    ring
  linarith

lemma h13_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-12) + p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 27 := by
  have h1 : 0 ≤ (5 / 6 : ℝ) * (p0 + (2 / 5) * p - 23 / 10) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (66 / 5 : ℝ) * p := by linarith
  have hid :
      27 - (p * (-12) + p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (5 / 6) * (p0 + (2 / 5) * p - 23 / 10) ^ 2 +
      (1 / 5) * p ^ 2 + (66 / 5) * p + 10981 / 1320 := by
    ring
  linarith

theorem h13_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26)
    (hw : w_norm ^ 2 = t1 / 13)
    (hB : B_norm ^ 2 = 2 * t2 + 12 * t1 / 13)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 9 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 12 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 27 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h13_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h13_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h13_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 12, h2 = 10 (rem = 0, bipartite A_off with ≤ 20 edges):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 17 and S_5(A_off) ≤ √(5 * 20) = 10. -/
theorem h12_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 20) :
    17 + s_off ≤ 27 := by
  nlinarith

lemma h12_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 12) / 3 + (2 * t2 + 11 * t1 / 12) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 3353 / 396 := by
  linarith

lemma h12_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 11 - p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 27 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (161 / 16 : ℝ) * (1 - p) := by linarith
  have hid :
      27 - (p * 11 - p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 +
      (3 / 16) * (1 - p) ^ 2 + (161 / 16) * (1 - p) + 505 / 6336 := by
    ring
  linarith

lemma h12_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-11) + p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 27 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (197 / 16 : ℝ) * p := by linarith
  have hid :
      27 - (p * (-11) + p0 + 3353 / 396 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 +
      (3 / 16) * p ^ 2 + (197 / 16) * p + 45649 / 6336 := by
    ring
  linarith

theorem h12_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 12)
    (hB : B_norm ^ 2 = 2 * t2 + 11 * t1 / 12)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 11 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 27 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h12_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h12_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h12_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 12, h2 ≤ 7, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +11,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h12_t1_eq0_pos_exact_square (p0 : ℝ) :
    27 - (11 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h12_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    11 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 27 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h12_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Remaining 3 eigenvector branches for h = 12, h2 ≤ 7, t1 = 0 (e ≤ 116 => T'_cent ≤ 2210/21):
    - σ = +1, excluding u: (-55/21) + √(80*2210)/21 ≤ 27 <=> 176800 ≤ 622^2.
    - σ = -1, excluding u: (+55/21) + √(80*2210)/21 ≤ 27 <=> 176800 ≤ 512^2.
    - σ = -1, including u: (-11 + 44/21) + √(68*2210)/21 ≤ 27 <=> 150280 ≤ 754^2. -/
theorem h12_t1_eq0_other_branches_closed :
    176800 ≤ 622 ^ 2 ∧ 176800 ≤ 512 ^ 2 ∧ 150280 ≤ 754 ^ 2 := by
  decide

/-! ## 4. Multi-Stage Mixed-Sign Spectral Bootstrap & Uniform Row-Partition Closure (h = 11, 10, 9, 8, 7, 6) -/

/-- Repeated-pair column-surplus bounds for 3 ≤ q ≤ 10:
    2*(p*d + C(p,2)) ≤ 4*p + (q-2)*(p-1) and ≤ 4*p + (q-3)*p for all 1 ≤ p ≤ q, d ≤ min(2, q-p). -/
theorem repeated_pair_surplus_bounds_m22 :
    (List.range 8).all (fun i =>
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
  #[0, 0, 51, 58, 66, 67, 65, 63, 67, 71, 72, 75, 80, 87, 96, 107, 120]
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
  #[0, 0, 51, 58, 66, 67, 67, 67, 67, 71, 72, 75, 80, 87, 96, 107, 120]
]

private def uSmall (n j : ℕ) : ℕ := (uTableSmall[n]?.getD #[])[j]?.getD 0
private def wSmall (n j : ℕ) : ℕ := (wTableSmall[n]?.getD #[])[min n j]?.getD 0

/-- Kernel verification that `uTableSmall` and `wTableSmall` match `U_sharp` / `W_sharp` on n ≤ 16. -/
theorem small_tables_match_U_W :
    (List.range 17).all (fun n => (List.range (n + 1)).all fun j =>
      uSmall n j == U_sharp n j && wSmall n j == W_sharp n j) = true := by
  decide

def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, k =>
      (List.range (min (n + 1) k)).flatMap fun i =>
        (partitionsFuel fuel (n - i) (i + 1)).map (fun xs => (i + 1) :: xs)

def partitions (n k : ℕ) : List (List ℕ) := partitionsFuel n n k

/-- Uniform star-clique row-partition upper bound at m = 22 with co-star cap q and exact
    exterior clique number j (zero hand-coded exceptions):
    Combines column-surplus `(q-2)*(a-s)/2` with three uniform deep-facet bounds:
    (1) standard two-row bound `W(z, j) + z*min(3, s) + (z - u)*min(3, t)`,
    (2) outside-triangle coface bound `W(z, j) + z*min(2, s) + (z - u)*min(2, t) + (q - 3)*∑ ⌊C(r,2)/3⌋`,
    (3) first-omitter ordering bound `u*(q - 1) + (z - u)*(min(3, s) + min(3, t) + u) + W(z - u, j)`
        where `u = max(0, 6 - l)` is the minimum number of deep facets that first omit a core label. -/
def rowValueM22 (h q j z : ℕ) (rows : List ℕ) : ℕ :=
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
  let ordered := u * (q - 1) + rest * (min 3 s + min 3 t + u) + wSmall rest j
  let deepBound := min (hits3 + deepInternal) (min (hits2 + deepInternal) ordered)
  fixed + deepBound

def checkStageM22 (h q limit cap : ℕ) : Bool :=
  (List.range limit).all fun i =>
    let j := i + 1
    (List.range (23 - h)).all fun z =>
      let a := 22 - h - z
      h * (h - 1) / 2 + 2 * a + uSmall (22 - h) j ≤ cap ||
        (partitions a a).all fun rows =>
          rows.length + z < 6 || rowValueM22 h q j z rows ≤ cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Full bootstrap + closure of h = 11 (co-star closed by 124 ≤ 131; star uses
    two-clique exclusions (11,11), (11,10), (11,9), (11,8) and single-clique 104 ≤ 107). -/
theorem bootstrap_closure_h11 :
    checkStageM22 11 10 10 115 = true ∧
    checkStageM22 11 8 8 108 = true ∧
    checkStageM22 11 7 7 104 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Full bootstrap + closure of h = 10 (co-star closed by 114 ≤ 123; star uses
    two-clique exclusions (10,10), (10,9), (10,8) and single-clique 102 ≤ 102). -/
theorem bootstrap_closure_h10 :
    checkStageM22 10 8 9 105 = true ∧
    checkStageM22 10 7 7 102 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full mixed-sign bootstrap + closure of h = 9:
    co-star closed directly (110 ≤ 116); star uses
    q = 9 => 105 (excludes 9- and 8-cofaces) => q = 7 => 102 (excludes (9,6)) =>
    q = 5 => 100 (excludes (9,5)) => q = 4 => 98 (closed by single-pos 9-star). -/
theorem bootstrap_closure_h9 :
    checkStageM22 9 9 9 105 = true ∧
    checkStageM22 9 7 9 102 = true ∧
    checkStageM22 9 5 9 100 = true ∧
    checkStageM22 9 4 9 98 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full mixed-sign bootstrap + closure of h = 8:
    co-star closed via complementation (Stage 1 on `F^c` gives `e ≤ 102 ≤ 109`, closed by
    `single_neg_clique_matrix_closure_m22`); star uses
    q = 8 => 102 (excludes 8- and 7-cofaces) => q = 6 => 101 (excludes (8,6)) =>
    q = 5 => 99 (excludes (8,5)) => q = 4 => 97 (excludes (8,4)) =>
    q = 3 => 95 (closed by single-pos 8-star). -/
theorem bootstrap_closure_h8 :
    checkStageM22 8 8 8 102 = true ∧
    checkStageM22 8 6 8 101 = true ∧
    checkStageM22 8 5 8 99 = true ∧
    checkStageM22 8 4 8 97 = true ∧
    checkStageM22 8 3 8 95 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full mixed-sign bootstrap + closure of h = 7:
    co-star closed via complementation (Stage 1 on `F^c` gives `e ≤ 101 ≤ 104`, closed by
    `single_neg_clique_matrix_closure_m22`); star uses
    q = 7 => 101 (excludes 7-coface) => q = 6 => 99 (excludes (7,6)) =>
    q = 5 => 96 (excludes (7,5)) => q = 4 => 95 (excludes (7,4)) =>
    q = 3 => 93 ≤ 94 (closed by single-pos 7-star / global variance). -/
theorem bootstrap_closure_h7 :
    checkStageM22 7 7 7 101 = true ∧
    checkStageM22 7 6 7 99 = true ∧
    checkStageM22 7 5 7 96 = true ∧
    checkStageM22 7 4 7 95 = true ∧
    checkStageM22 7 3 7 93 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Stage 0 of h = 6 (combinatorial q = 6 in F or F^c):
    e ≤ 100 excludes 6-cofaces (E_neg(6)/2 = 100.525 ≥ 100), so q ≤ 5 and every 6-clique is a star. -/
theorem bootstrap_stage0_h6 :
    checkStageM22 6 6 6 100 = true := by
  decide

/-! ## 5. Internal-Edge-Refined Asymmetric Coordinate-Cut Strong Induction Closure of h = 6 -/

private def c5H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 53, 60, 65, 71, 76, 82, 87, 93, 97]
private def c4H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 53, 60, 65, 71, 74, 79, 85, 90, 95]
private def c3H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 73, 76, 80, 87, 92]

private def fact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Carathéodory 1D upper concave envelope check over weighted points `(n, w)`:
    can a distribution supported on `pts` of size `k` and sum `total` have `∑ w ≥ target`? -/
private def hullFeasiblePts (pts : List (ℕ × ℕ)) (k total target : ℕ) : Bool :=
  pts.any fun p =>
    (p.1 * k == total && p.2 * k ≥ target) ||
    pts.any fun q =>
      p.1 < q.1 && p.1 * k ≤ total && total ≤ q.1 * k &&
      p.2 * (q.1 * k - total) + q.2 * (total - p.1 * k) ≥ (q.1 - p.1) * target

/-- For a coordinate cut of an m-facet subfamily into n containing and r = m - n omitting facets,
    maximize `(L, R, L + R)` over feasible maximum cross-degree pairs `(i, j)` with
    `0 ≤ i ≤ min(5, r)`, `0 ≤ j ≤ min(q - 1, n)`,
    `R = min(C(r), C(i,2) + min(i,2)*(r-i) + C(r-i))`,
    `L = min(C(n), C(j,2) + min(j,2)*(n-j) + C(n-j))`, and `L + R + min(n*i, r*j) ≥ target`. -/
private def cutWeightsAt (c : ℕ → ℕ) (m q target n : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let r := m - n
  let init : Option (ℕ × ℕ × ℕ) := none
  (List.range (min 5 r + 1)).foldl (fun acc i =>
    let right := min (c r) (i * (i - 1) / 2 + min i 2 * (r - i) + c (r - i))
    (List.range (min (q - 1) n + 1)).foldl (fun acc2 j =>
      let left := min (c n) (j * (j - 1) / 2 + min j 2 * (n - j) + c (n - j))
      if left + right + min (n * i) (r * j) ≥ target then
        match acc2 with
        | none => some (left, right, left + right)
        | some (ml, mr, ms) => some (max ml left, max mr right, max ms (left + right))
      else acc2) acc) init

/-- Strong-induction coordinate-cut step for h = 6 with co-star cap q:
    Every connected m-facet subfamily H ⊆ F has a ≥ m - 15 (from r ≥ 6), b ≥ m - 13 (from c ≥ 9),
    C(a + b, a) ≥ m, internal-edge-refined crossing bounds, and double-counting
    ∑ e_L = (a-1)*e, ∑ e_R = (b-1)*e, ∑ (e_L + e_R) = (a+b-2)*e. -/
private def cutTestH6 (q : ℕ) (caps : Array ℕ) (m : ℕ) : Bool :=
  let c := fun (i : ℕ) => caps[i]?.getD 0
  let ns := (List.range (m - 1)).map (· + 1)
  if !(ns.all fun n => c n + c (m - n) ≤ c m) then false
  else if m ≤ 16 && wSmall m 6 ≤ c m then true
  else
    let t := c m + 1
    let ptsL := ns.filterMap fun n => (cutWeightsAt c m q t n).map fun w => (n, w.1)
    let ptsR := ns.filterMap fun n => (cutWeightsAt c m q t n).map fun w => (n, w.2.1)
    let ptsS := ns.filterMap fun n => (cutWeightsAt c m q t n).map fun w => (n, w.2.2)
    ns.all fun a =>
      a + 15 < m ||
      ns.all fun b =>
        b + 13 < m ||
        fact (a + b) < m * fact a * fact b ||
        !(hullFeasiblePts ptsL (a + b) (m * a) ((a - 1) * t) &&
          hullFeasiblePts ptsR (a + b) (m * a) ((b - 1) * t) &&
          hullFeasiblePts ptsS (a + b) (m * a) ((a + b - 2) * t))

private def allCutsH6 (q : ℕ) (caps : Array ℕ) : Bool :=
  (List.range 21).all fun i => cutTestH6 q caps (i + 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Complete coordinate-cut closure of h = 6 after Stage 0 (q ≤ 5):
    q = 5 => C_5(22) = 97 (excludes 5-coface) => q = 4 => C_4(22) = 95 (excludes 4-coface) =>
    q = 3 => C_3(22) = 92 ≤ 94 (closed by global variance). -/
theorem h6_coord_cut_closure :
    allCutsH6 5 c5H6 = true ∧ allCutsH6 4 c4H6 = true ∧ allCutsH6 3 c3H6 = true ∧
    c5H6[22]! = 97 ∧ c4H6[22]! = 95 ∧ c3H6[22]! = 92 := by
  decide

/-! ## 6. Coordinate-Cut Strong Induction for h ∈ {4, 5} (e ≤ 97) -/

/-- Inductive edge cap C(n) for every n-facet subfamily H ⊆ F (connected cone-free m = 22,
    |V| ≥ 16, h ≤ 5): C(n) = W_sharp(n, min(n, 5)) for n ≤ 16, and
    C(17)=71, C(18)=76, C(19)=82, C(20)=87, C(21)=91, C(22)=97. -/
def capH5 (n : ℕ) : ℕ :=
  if n ≤ 16 then wSmall n 5
  else if n == 17 then 71
  else if n == 18 then 76
  else if n == 19 then 82
  else if n == 20 then 87
  else if n == 21 then 91
  else if n == 22 then 97
  else 0

def CutBoundsH5 (n cutoff inside : ℕ) : Prop :=
  ∀ d : Fin (n / 2 + 1), 0 < d.val →
    (d.val ≤ cutoff → capH5 d.val + capH5 (n - d.val) + 4 * d.val ≤ capH5 n) ∧
    (cutoff < d.val → capH5 d.val + capH5 (n - d.val) ≤ inside)

instance (n cutoff inside : ℕ) : Decidable (CutBoundsH5 n cutoff inside) := by
  unfold CutBoundsH5
  infer_instance

/-- Finite verification of all 6 coordinate-cut induction steps (n = 17..22):
    For any n-facet subfamily H ⊆ F, q(H) ≥ |V| - 2*(22 - n) ≥ 2*n - 28 varying coordinates;
    each crossing cut has b_x ≤ 4*a and ∑ b_x = 2*e(H). -/
theorem coord_cut_bounds_m22 :
    CutBoundsH5 17 5 47 ∧
    CutBoundsH5 18 4 57 ∧
    CutBoundsH5 19 3 66 ∧
    CutBoundsH5 20 3 73 ∧
    CutBoundsH5 21 3 77 ∧
    CutBoundsH5 22 2 85 := by
  decide

/-- Double-counting contradiction when every varying coordinate has a > cutoff:
    q_0 * (e - inside) ≤ 2 * e forces e ≤ C(n) for n = 17..22, yielding e(F) ≤ 97. -/
theorem coord_cut_finish_m22 (e : ℕ) :
    (6 * (e - 47) ≤ 2 * e → e ≤ 71) ∧
    (8 * (e - 57) ≤ 2 * e → e ≤ 76) ∧
    (10 * (e - 66) ≤ 2 * e → e ≤ 82) ∧
    (12 * (e - 73) ≤ 2 * e → e ≤ 87) ∧
    (14 * (e - 77) ≤ 2 * e → e ≤ 91) ∧
    (16 * (e - 85) ≤ 2 * e → e ≤ 97) := by
  omega

/-! ## 7. Dimension-Independent Third-Moment Spectral Closure for h ∈ {3, 4, 5}, e ≤ 101 -/

private theorem expand2 {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i - a) ^ 2) = (∑ i, (f i) ^ 2) - 2 * a * (∑ i, f i) + n * a ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dev_near_bound {n : ℕ} (f : Fin n → ℝ) (a : ℝ) (i : Fin n)
    (small : (∑ j, (f j - a) ^ 2) < 225 / 16) : -(15 / 4) ≤ f i - a := by
  have h := Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
    (fun j _ => sq_nonneg (f j - a)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (f i - a + 15 / 4)]

private theorem cube_lower_bound_top {n : ℕ} (f : Fin n → ℝ)
    (small : (∑ i, (f i - 27 / 5) ^ 2) < 225 / 16) :
    n * (27 / 5 : ℝ) ^ 3 + 3 * (27 / 5 : ℝ) ^ 2 * ((∑ i, f i) - n * (27 / 5)) ≤
      ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (27 / 5 : ℝ) ^ 3 + 3 * (27 / 5 : ℝ) ^ 2 * (f i - 27 / 5) ≤ (f i) ^ 3 by
      have hi := dev_near_bound f (27 / 5) i small
      nlinarith only [mul_nonneg (sq_nonneg (f i - 27 / 5))
        (show 0 ≤ (f i - 27 / 5) + 81 / 5 by linarith)])
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem cube_lower_bound_bot {n : ℕ} (f : Fin n → ℝ)
    (small : (∑ i, (f i - (-(27 / 17))) ^ 2) < 225 / 16) :
    n * (-(27 / 17) : ℝ) ^ 3 + 3 * (-(27 / 17) : ℝ) ^ 2 * ((∑ i, f i) - n * (-(27 / 17))) -
      (579 / 68) * (∑ i, (f i - (-(27 / 17))) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (-(27 / 17) : ℝ) ^ 3 + 3 * (-(27 / 17) : ℝ) ^ 2 * (f i - (-(27 / 17))) -
        (579 / 68) * (f i - (-(27 / 17))) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near_bound f (-(27 / 17)) i small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (-(27 / 17))))
        (show 0 ≤ (f i - (-(27 / 17))) + 3 * (-(27 / 17)) + 579 / 68 by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Exact ridge-star positive-triangle bound for h ≤ 5 at e ≤ 101:
    r2 + 3*r3 + 6*r4 + 10*r5 = e ≤ 101 => T_+ = r3 + 4*r4 + 10*r5 ≤ 100 (so tr(A^3) ≤ 600). -/
theorem h345_positive_triangle_cap_m22 (e r₂ r₃ r₄ r₅ : ℕ)
    (he : e ≤ 101) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 100 := by
  have hr₅ : r₅ ≤ 10 := by omega
  interval_cases r₅ <;> omega

private theorem h345_third_moment_scalar_m22 (top : Fin 5 → ℝ) (bot : Fin 17 → ℝ)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (he : e ≤ 101)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) =
      6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i, top i) ≤ 27 := by
  by_contra! hi
  have ea := expand2 top (27 / 5)
  have eb := expand2 bot (-(27 / 17))
  have qa : 0 ≤ ∑ i, (top i - 27 / 5) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - (-(27 / 17))) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he' : (e : ℝ) ≤ 101 := by exact_mod_cast he
  have budget : (∑ i, (top i - 27 / 5) ^ 2) + (∑ i, (bot i - (-(27 / 17))) ^ 2) < 1132 / 85 := by
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound_top top (by linarith)
  have cb := cube_lower_bound_bot bot (by linarith)
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 100 := by
    exact_mod_cast h345_positive_triangle_cap_m22 e r₂ r₃ r₄ r₅ he edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  norm_num at ca cb budget
  linarith

private theorem matrix_moment {A : Matrix I22 I22 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : I22, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 22).symm i)) ^ k := by
  let e : Fin (Fintype.card I22) ≃ I22 := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ k := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ k := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ k)
    _ = _ := ((finCongr (Fintype.card_fin 22).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ k)).symm

private theorem split_matrix_moment {A : Matrix I22 I22 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I22) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 22).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 17)) ^ k) + ∑ i : Fin 17, (f (i.natAdd 5)) ^ k :=
  (matrix_moment hA k).trans (Fin.sum_univ_add (fun i : Fin (5 + 17) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 22).symm i)) ^ k))

/-- Full Hermitian matrix closure of h ∈ {3, 4, 5} for all e ≤ 101 (in every dimension r ≥ 1):
    tr(A^3) ≤ 600 vs > 4377027/7225 ≈ 605.817 when S_5(A) > 27. -/
theorem h345_third_moment_matrix_le101 {A : Matrix I22 I22 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 101)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 22).symm (i.castAdd 17))) ≤ 27 := by
  let f (i : I22) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 22).symm i)
  apply h345_third_moment_scalar_m22 (fun i => f (i.castAdd 17)) (fun i => f (i.natAdd 5))
    e r₂ r₃ r₄ r₅ negTri cap edges
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · exact (split_matrix_moment hA 3).symm.trans tr₃

end AlanLewM22K5

#print axioms AlanLewM22K5.U_sharp_22_values
#print axioms AlanLewM22K5.W_sharp_critical_values
#print axioms AlanLewM22K5.global_variance_22_5
#print axioms AlanLewM22K5.phase2_closes_h_ge_15
#print axioms AlanLewM22K5.single_pos_clique_spectral_m22
#print axioms AlanLewM22K5.two_pos_cliques_asymm_spectral_m22
#print axioms AlanLewM22K5.neg_clique_spectral_closure_m22
#print axioms AlanLewM22K5.mixed_sign_cliques_spectral_m22
#print axioms AlanLewM22K5.global_variance_matrix_closure_m22
#print axioms AlanLewM22K5.single_pos_clique_matrix_closure_m22
#print axioms AlanLewM22K5.single_neg_clique_matrix_closure_m22
#print axioms AlanLewM22K5.mixed_sign_cliques_matrix_closure_m22
#print axioms AlanLewM22K5.two_cliques_matrix_closure_m22
#print axioms AlanLewM22K5.single_clique_energy_thresholds_m22
#print axioms AlanLewM22K5.mixed_sign_energy_thresholds_m22
#print axioms AlanLewM22K5.two_cliques_energy_thresholds_m22
#print axioms AlanLewM22K5.h14_two_cliques_kyfan
#print axioms AlanLewM22K5.h14_full_3block_closed
#print axioms AlanLewM22K5.h13_two_cliques_kyfan
#print axioms AlanLewM22K5.h13_full_3block_closed
#print axioms AlanLewM22K5.h12_two_cliques_kyfan
#print axioms AlanLewM22K5.h12_t1_ge1_3block_closed
#print axioms AlanLewM22K5.h12_t1_eq0_pos_exact_square
#print axioms AlanLewM22K5.h12_t1_eq0_pos_p1_closed
#print axioms AlanLewM22K5.h12_t1_eq0_other_branches_closed
#print axioms AlanLewM22K5.repeated_pair_surplus_bounds_m22
#print axioms AlanLewM22K5.small_tables_match_U_W
#print axioms AlanLewM22K5.bootstrap_closure_h11
#print axioms AlanLewM22K5.bootstrap_closure_h10
#print axioms AlanLewM22K5.bootstrap_closure_h9
#print axioms AlanLewM22K5.bootstrap_closure_h8
#print axioms AlanLewM22K5.bootstrap_closure_h7
#print axioms AlanLewM22K5.bootstrap_stage0_h6
#print axioms AlanLewM22K5.h6_coord_cut_closure
#print axioms AlanLewM22K5.coord_cut_bounds_m22
#print axioms AlanLewM22K5.coord_cut_finish_m22
#print axioms AlanLewM22K5.h345_positive_triangle_cap_m22
#print axioms AlanLewM22K5.h345_third_moment_matrix_le101
