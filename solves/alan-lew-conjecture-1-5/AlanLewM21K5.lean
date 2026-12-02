import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Exact Zero-Float Certificates for Alan Lew Conjecture 1.5 at (m, k) = (21, 5)

Kernel-verified arithmetic, recursive, spectral, Hermitian-matrix, convex-hull
coordinate-cut, and real-algebraic certificates for the `(m = 21, k = 5, D = 26,
e ≥ 89, h ∈ {1, ..., 21})` case of Alan Lew's Conjecture 1.5. Combined with the
companion geometric/combinatorial reductions cited below (conditional on the
Tier B dual-verified closure of `(r, k) ∈ {(5, 4), (5, 5)}`), these certificates
advance the universal cutoff `N(5)` from `20` to `21`.

Formalization scope: this file kernel-verifies all finite arithmetic, recursive,
spectral, Hermitian-matrix, coordinate-cut convex-hull, and real-algebraic
certificate theorems under the stated combinatorial hypotheses (e.g.
`U_sharp`/`W_sharp` recurrences, clique block structure, trace moments,
row-partition bounds, and coordinate-cut double-counting). The geometric and
combinatorial reductions from a simplicial facet family to those hypotheses —
including the minimal-counterexample reduction to connected, cone-free families
with `r ≥ 6, c ≥ 9` (`|V| ≥ 16`) via Kothari–Tudose (2026) (`r = 1`), companion
manuscript (`paper.tex`) Theorem 1.1 (`r ∈ {2, 3, 4, 5}`) and Theorem 1.2(a),(b)
(`k ≤ 4` and `c ≤ 8`), and the `m ≤ 20` baseline (`AlanLewPhase2.lean`,
`AlanLewM16K5.lean`–`AlanLewM20K5.lean`) — are proved in the accompanying
manuscript.

Components kernel-verified below (zero sorry, zero native_decide, zero floats,
standard axioms only):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to `n = 21`, global variance (`160*e ≤ 21*26^2` iff `e ≤ 88`, closing
   `h ∈ {1, 2, 3}`), and Phase 2 Theorem 7 rank-one subtraction (`testRankOne`,
   closing `h ∈ {14..21}`).
2. Unified Hermitian Matrix Theorems on `Matrix (Fin 21) (Fin 21) ℝ`:
   - `single_pos_clique_matrix_closure_m21`: closes single positive-clique (star)
     energy bounds `(10, e ≤ 97)`, `(9, e ≤ 93)`, `(8, e ≤ 90)`, `(7, e ≤ 89)`
     requiring ONLY `CliqueBlock A C 1` and `energy_pos`.
   - `single_neg_clique_matrix_closure_m21`: closes single negative-clique (co-star)
     energy bounds `(10, e ≤ 117)`, `(9, e ≤ 109)`, `(8, e ≤ 103)`, `(7, e ≤ 98)`
     requiring ONLY `CliqueBlock A C (-1)` and `energy_neg`.
   - `two_cliques_matrix_closure_m21`: refined asymmetric two-clique quadratic-
     center theorem with branch-conditional energy hypotheses, using BOTH
     `d 0 ≥ h1 - 1` and `d 0 + d 1 ≥ h1 + h2 - 2` in `(+, +)`, `d 0 ≥ h1 - 1`
     and `d 20 ≤ -(h2 - 1)` in `(+, -)`, and `d 20 ≤ -(h1 - 1)` in `(-, *)`,
     closing `(12, 8)` at `2e ≤ 228`, `(11, 9)` at `2e ≤ 226`, `(11, 8)` at
     `2e ≤ 216`, `(10, 10..8)`, `(9, 9)`, and `(8, 8)`.
3. Dimension-independent arithmetic/algebraic certificates for `h ∈ {13, 12, 11}`:
   - `h = 13`: Ky Fan certificate (`h2 = 8`: `16 + √80 < 26`) + 3-block AM-GM
     `(3, 5, 3)` (`h2 ≤ 7`: `Q_{+1} ≤ 26 - 599/930`).
   - `h = 12`: Ky Fan certificate (`h2 = 9`: `16 + √90 < 26`) + asymmetric
     two-clique matrix (`h2 = 8`, `2e ≤ 228`) + 3-block AM-GM `(3, 11/2, 3)`
     (`h2 ≤ 7`: `Q_{+1} ≤ 26 - 421/1320`).
   - `h = 11`: Ky Fan certificate (`h2 = 10`, bipartite `A_off`, `16 + √100 = 26`) +
     asymmetric two-clique matrix (`h2 = 9` at `2e ≤ 226`; `h2 = 8` at `2e ≤ 216`) +
     3-block AM-GM `(3, 11/2, 3)` (`t1 ≥ 1`: `Q_{+1} ≤ 26 - 1825/23232`) + exact
     eigenvector `u` (`10σ`) with exact perfect square
     `26 - Q(p0) = (21/20)*(p0 - 2/3)^2 ≥ 0` and 3 centered moment branch
     certificates (`t1 = 0`).
4. Multi-Stage Spectral Bootstrap + Column-Surplus Row-Partition Closure of
   `h ∈ {10, 9, 8, 7}` (connected cone-free `r ≥ 6, c ≥ 9`):
   - Spectral negative-clique thresholds: `e ≤ 109 (q = 8)`, `e ≤ 103 (q = 7)`,
     `e ≤ 98 (q = 6)`, `e ≤ 94 (q = 5)`, `e ≤ 91 (q = 4)`.
   - `h = 10`: co-star closed (`108 ≤ 117` via `single_neg_clique_matrix_closure_m21`);
     star `q = 8, h2 ≤ 9 => e ≤ 98 => q = 6, h2 ≤ 7 => e ≤ 93 ≤ 97`
     (closed via `single_pos_clique_matrix_closure_m21`).
   - `h = 9`: co-star closed (`102 ≤ 109`); star `q = 9 => e ≤ 98 => q = 6, h2 ≤ 8 => e ≤ 92 ≤ 93`.
   - `h = 8`: co-star closed (`102 ≤ 103`); star `q = 8 => e ≤ 97 => q = 6 => e ≤ 93 => q = 5, h2 ≤ 7 => e ≤ 90`
     (using the triangle-hit co-star refinement proved in Lemma B3.2 and `triangle_hit_deep_bound` / `rows_3311_deep_bound`).
   - `h = 7`: combinatorial `q = 7 => e ≤ 94` (in `F` or `F^c`, closing co-star via `94 ≤ 98`);
     star `q = 5 => e ≤ 91 => q = 4 => e ≤ 89` (using the single-row star-clique dichotomy
     proved in Lemma B3.1 and `single_row_star_contact_bound`).
5. Asymmetric Coordinate-Cut Convex-Hull Strong Induction Closure of `h = 6`
   (connected cone-free `r ≥ 6, c ≥ 9`):
   - `q = 6 => e ≤ 94 => q = 5 => e ≤ 91 => q = 4 => e ≤ 88` (closed by global variance).
6. Closure of `h ∈ {4, 5}` (connected cone-free `r ≥ 6, c ≥ 9, |V| ≥ 16`):
   - Coordinate-cut strong induction gives `C(16..21) = 65, 69, 75, 80, 84, 89`,
     yielding `e(F) ≤ 89` (under connected cone-free `r ≥ 6, c ≥ 9, |V| ≥ 16`).
   - Full Hermitian matrix Third-Moment Spectral Theorem (`h45_third_moment_matrix_le94`):
     closes ALL `e ≤ 94` unconditionally for any `21 × 21` Hermitian matrix with
     the stated trace moments (`T_+ ≤ 91 => tr(A^3) ≤ 546`, whereas `S_5 > 26`
     forces `tr(A^3) > 218411/400 = 546.0275 > 546`).
-/

namespace AlanLewM21K5

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 21 -/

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

def tableU21 : List (List ℕ) := buildTableU 21

def U_sharp (n h : ℕ) : ℕ := (tableU21.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp at n = 21. -/
theorem U_sharp_21_values :
    U_sharp 21 1 = 0 ∧ U_sharp 21 2 = 79 ∧ U_sharp 21 3 = 88 ∧
    U_sharp 21 4 = 99 ∧ U_sharp 21 5 = 108 ∧ U_sharp 21 6 = 105 ∧
    U_sharp 21 7 = 103 ∧ U_sharp 21 8 = 102 ∧ U_sharp 21 9 = 102 ∧
    U_sharp 21 10 = 108 ∧ U_sharp 21 11 = 120 ∧ U_sharp 21 12 = 120 ∧
    U_sharp 21 13 = 122 ∧ U_sharp 21 14 = 126 ∧ U_sharp 21 15 = 132 ∧
    U_sharp 21 16 = 140 ∧ U_sharp 21 17 = 150 ∧ U_sharp 21 18 = 162 ∧
    U_sharp 21 19 = 176 ∧ U_sharp 21 20 = 192 ∧ U_sharp 21 21 = 210 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 21, k = 5. -/
theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 9 7 = 26 ∧ W_sharp 10 7 = 30 ∧
    W_sharp 11 9 = 41 ∧ W_sharp 12 9 = 45 ∧ W_sharp 13 8 = 48 ∧
    W_sharp 14 7 = 54 ∧ W_sharp 15 6 = 60 := by
  decide

/-- Global variance test at (n, k) = (21, 5), D = 26: 2*5*16*e ≤ 21*26^2 iff e ≤ 88. -/
theorem global_variance_21_5 (e : ℕ) (he : e ≤ 88) :
    2 * 5 * (21 - 5) * e ≤ 21 * 26 ^ 2 := by
  omega

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {14, ..., 21}. -/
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

theorem phase2_closes_h_ge_14 :
    (List.range 8).all (fun idx =>
      let h := idx + 14
      testRankOne 21 5 h (U_sharp 21 h)) = true := by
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

/-! ## 2. Unified Single-Clique & Asymmetric Two-Clique Hermitian Matrix Theorems at m = 21 -/

abbrev I21 := Fin 21

def topFiveTerm (d : I21 → ℝ) (i : I21) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I21 → ℝ) : ℝ := ∑ i, topFiveTerm d i

/-- Spectral quadratic-center lemma for a single positive clique at (m, k) = (21, 5), D = 26:
    If d_0 ≥ P (with 26/5 ≤ P ≤ 26) and ∑ d_i^2 ≤ P^2 + (26 - P)^2/4 + 169/4,
    then S5 d ≤ 26. -/
theorem single_pos_clique_spectral_m21 (d : I21 → ℝ) (P : ℝ)
    (hP_lo : 26 / 5 ≤ P) (hP_hi : P ≤ 26)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (26 - P) ^ 2 / 4 + 169 / 4)
    (h0 : P ≤ d 0) :
    S5 d ≤ 26 := by
  let c : I21 → ℝ := fun i =>
    if i = 0 then P else if i.val < 5 then (26 - P) / 4 else -(13 / 8)
  have point (i : I21) :
      -(13 / 4) * d i + ((65 - 2 * P) / 4) * topFiveTerm d i +
        (if i = 0 then ((5 * P - 26) / 2) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₅, ↓reduceIte,
        mul_zero, add_zero]
    · nlinarith [sq_nonneg (d i - (26 - P) / 4)]
    · nlinarith [sq_nonneg (d i + 13 / 8)]
  have cost : ∑ i : I21, (c i) ^ 2 = P ^ 2 + (26 - P) ^ 2 / 4 + 169 / 4 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Refined asymmetric spectral quadratic-center lemma for two positive cliques at
    (m, k) = (21, 5), D = 26:
    If d_0 ≥ P1, d_0 + d_1 ≥ P1 + P2 (with P1 ≥ P2 ≥ (26 - P1 - P2)/3 and P1 + P2 ≤ 26)
    and ∑ d_i^2 ≤ P1^2 + P2^2 + (26 - P1 - P2)^2/3 + 169/4, then S5 d ≤ 26. -/
theorem two_pos_cliques_asymm_spectral_m21 (d : I21 → ℝ) (P1 P2 : ℝ)
    (h12 : P2 ≤ P1) (h2c : 26 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 ≤ 26)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (26 - P1 - P2) ^ 2 / 3 + 169 / 4)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) :
    S5 d ≤ 26 := by
  let c : I21 → ℝ := fun i =>
    if i = 0 then P1
    else if i = 1 then P2
    else if i.val < 5 then (26 - P1 - P2) / 3
    else -(13 / 8)
  have point (i : I21) :
      -(13 / 4) * d i + (2 * ((26 - P1 - P2) / 3 + 13 / 8)) * topFiveTerm d i +
        (if i = 0 then (2 * (P1 - P2)) * d i else 0) +
        (if i = 0 then (2 * (P2 - (26 - P1 - P2) / 3)) * d i else 0) +
        (if i = 1 then (2 * (P2 - (26 - P1 - P2) / 3)) * d i else 0) -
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
    · nlinarith [sq_nonneg (d i - (26 - P1 - P2) / 3)]
    · nlinarith [sq_nonneg (d i + 13 / 8)]
  have cost : ∑ i : I21, (c i) ^ 2 = P1 ^ 2 + P2 ^ 2 + (26 - P1 - P2) ^ 2 / 3 + 169 / 4 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for ≥ 1 negative clique at (m, k) = (21, 5), D = 26:
    If d_20 ≤ -L (with 13/8 ≤ L ≤ 26) and ∑ d_i^2 ≤ 676/5 + L^2 + (26 - L)^2/15,
    then S5 d ≤ 26. -/
theorem neg_clique_spectral_closure_m21 (d : I21 → ℝ) (L : ℝ)
    (hL_lo : 13 / 8 ≤ L) (hL_hi : L ≤ 26)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 676 / 5 + L ^ 2 + (26 - L) ^ 2 / 15)
    (neg : d 20 ≤ -L) :
    S5 d ≤ 26 := by
  let c : I21 → ℝ := fun i =>
    if i = 20 then -L else if i.val < 5 then 26 / 5 else -(26 - L) / 15
  have point (i : I21) :
      -(2 * (26 - L) / 15) * d i + (2 * (26 / 5 + (26 - L) / 15)) * topFiveTerm d i -
        (if i = 20 then (2 * (L - (26 - L) / 15)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h : i = 20
    · subst i
      simp only [topFiveTerm, c, ↓reduceIte]
      have h20 : ¬((20 : I21).val < 5) := by decide
      simp only [h20, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 20 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h, h₅, ↓reduceIte, mul_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - 26 / 5)]
    · nlinarith [sq_nonneg (d i + (26 - L) / 15)]
  have cost : ∑ i : I21, (c i) ^ 2 = 676 / 5 + L ^ 2 + (26 - L) ^ 2 / 15 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for mixed-sign cliques (+, -) at (m, k) = (21, 5), D = 26:
    If d_0 ≥ P (26/5 ≤ P ≤ 26), d_20 ≤ -L (13/8 ≤ L ≤ 26), and
    ∑ d_i^2 ≤ P^2 + (26 - P)^2/4 + L^2 + (26 - L)^2/15, then S5 d ≤ 26. -/
theorem mixed_sign_cliques_spectral_m21 (d : I21 → ℝ) (P L : ℝ)
    (hP_lo : 26 / 5 ≤ P) (hP_hi : P < 26)
    (hL_lo : 13 / 8 ≤ L) (hL_hi : L ≤ 26)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (26 - P) ^ 2 / 4 + L ^ 2 + (26 - L) ^ 2 / 15)
    (h0 : P ≤ d 0) (h20 : d 20 ≤ -L) :
    S5 d ≤ 26 := by
  let c : I21 → ℝ := fun i =>
    if i = 0 then P
    else if i = 20 then -L
    else if i.val < 5 then (26 - P) / 4
    else -(26 - L) / 15
  have point (i : I21) :
      -(2 * (26 - L) / 15) * d i + (2 * ((26 - P) / 4 + (26 - L) / 15)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (26 - P) / 4)) * d i else 0) -
        (if i = 20 then (2 * (L - (26 - L) / 15)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have h020 : (0 : I21) ≠ 20 := by decide
      simp only [h020, ↓reduceIte, sub_zero]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₂₀ : i = 20
    · subst i
      simp only [topFiveTerm, c, h₀, ↓reduceIte]
      have h20lt : ¬((20 : I21).val < 5) := by decide
      simp only [h20lt, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 20 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₂₀, h₅, ↓reduceIte,
        mul_zero, add_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - (26 - P) / 4)]
    · nlinarith [sq_nonneg (d i + (26 - L) / 15)]
  have cost : ∑ i : I21, (c i) ^ 2 = P ^ 2 + (26 - P) ^ 2 / 4 + L ^ 2 + (26 - L) ^ 2 / 15 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  have h1 : 0 ≤ (P - (26 - P) / 4) * (d 0 - P) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (L - (26 - L) / 15) * (-L - d 20) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (26 - P) / 4 + (26 - L) / 15 := by linarith
  unfold S5
  nlinarith

private abbrev V21 := EuclideanSpace ℝ I21
private noncomputable def rawVec (C : Finset I21) : V21 := ∑ i ∈ C, EuclideanSpace.basisFun I21 ℝ i
private noncomputable def unitVec (C : Finset I21) : V21 := ‖rawVec C‖⁻¹ • rawVec C

private theorem rawVec_sq (C : Finset I21) : ‖rawVec C‖ ^ 2 = C.card := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rawVec, sum_inner, inner_sum, OrthonormalBasis.inner_eq_ite]
  simp

private theorem unitVec_norm {C : Finset I21} (h : 0 < C.card) : ‖unitVec C‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C‖ ≠ 0 := by nlinarith [rawVec_sq C]
  simp [unitVec, norm_smul, hn]

private theorem unitVec_orthogonal {C D : Finset I21} (h : Disjoint C D) :
    ⟪unitVec C, unitVec D⟫ = 0 := by
  suffices hh : ⟪rawVec C, rawVec D⟫ = 0 by
    simp [unitVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawVec, sum_inner, inner_sum, OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => by simp [Finset.disjoint_left.mp h.symm hi])

def CliqueBlock (A : Matrix I21 I21 ℝ) (C : Finset I21) (s : ℝ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else s

private theorem unitVec_ray {A : Matrix I21 I21 ℝ} {C : Finset I21} {s : ℝ}
    (h : 0 < C.card) (block : CliqueBlock A C s) :
    ⟪unitVec C, A.toEuclideanLin (unitVec C)⟫ = (C.card - 1 : ℝ) * s := by
  have entry (i j : I21) :
      ⟪EuclideanSpace.basisFun I21 ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun I21 ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : I21) (hi : i ∈ C) : ∑ j ∈ C, A i j = (C.card - 1 : ℝ) * s := by
    calc
      _ = ∑ j ∈ C, (s - if i = j then s else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [block i hi j hj]
        split <;> simp_all
      _ = _ := by simp [sum_sub_distrib, hi]; ring
  have rawVal : ⟪rawVec C, A.toEuclideanLin (rawVec C)⟫ = C.card * ((C.card - 1 : ℝ) * s) := by
    simp only [rawVec, map_sum, sum_inner, inner_sum, entry]
    rw [Finset.sum_comm, Finset.sum_congr rfl sumRow]
    simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C‖ ≠ 0 := by nlinarith [rawVec_sq C]
  simp only [unitVec, map_smul, real_inner_smul_left, real_inner_smul_right, rawVal]
  field_simp
  rw [rawVec_sq]

private theorem rayleigh_bounds_from_operator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 21) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 20 ≤ ⟪v, A v⟫ ∧ ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I21) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫ ^ 2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hA (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have term (i : I21) : d 20 * ⟪v, b i⟫ ^ 2 ≤ d i * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · have term (i : I21) : d i * ⟪v, b i⟫ ^ 2 ≤ d 0 * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · let w (i : I21) := ∑ j, ⟪v j, b i⟫ ^ 2
    have nonneg (i : I21) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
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
    have term (i : I21) :
        d i * w i ≤ d 1 * w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases h₀ : i = 0
      · subst i; simp; ring_nf; rfl
      · simp only [h₀, ↓reduceIte, add_zero]
        have h1 : (1 : I21) ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (sorted h1) (nonneg i)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    simp only [sum_add_distrib, ← mul_sum, total, sum_ite_eq', mem_univ, ite_true] at bound
    have h01 : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (sorted (by omega))
    nlinarith

/-- Single positive-clique (star) Hermitian matrix closure at (m, k) = (21, 5), D = 26:
    requires ONLY `CliqueBlock A C 1` and `energy_pos`. -/
theorem single_pos_clique_matrix_closure_m21 {A : Matrix I21 I21 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I21} {h1 : ℕ} (hc : C.card = h1)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 21)
    (energy_pos : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (27 - h1 : ℝ) ^ 2 / 4 + 169 / 4)
    (cPosBlock : CliqueBlock A C 1) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V21 = 21)) ≤ 26 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V21 = 21 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I21) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V21 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V21 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitVec C) (unitVec_norm cPos)).2
    rw [unitVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  apply single_pos_clique_spectral_m21 d (h1 - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 21 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (26 - ((h1 : ℝ) - 1)) = (27 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_pos
  · exact h0

/-- Single negative-clique (co-star) Hermitian matrix closure at (m, k) = (21, 5), D = 26:
    requires ONLY `CliqueBlock A C (-1)` and `energy_neg`. -/
theorem single_neg_clique_matrix_closure_m21 {A : Matrix I21 I21 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I21} {h1 : ℕ} (hc : C.card = h1)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 21)
    (energy_neg : (A * A).trace ≤ 676 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (27 - h1 : ℝ) ^ 2 / 15)
    (cNegBlock : CliqueBlock A C (-1)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V21 = 21)) ≤ 26 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V21 = 21 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I21) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V21 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V21 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h20 : d 20 ≤ -(h1 - 1 : ℝ) := by
    have hb := (hray1 (unitVec C) (unitVec_norm cPos)).1
    rw [unitVec_ray cPos cNegBlock, hc] at hb
    linarith
  apply neg_clique_spectral_closure_m21 d (h1 - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 21 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (26 - ((h1 : ℝ) - 1)) = (27 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_neg
  · exact h20

/-- Unified asymmetric two-clique Hermitian matrix closure at (m, k) = (21, 5), D = 26:
    Each energy bound is guarded by its corresponding sign branch:
    - `(+, +)`: uses BOTH `d 0 ≥ h1 - 1` and `d 0 + d 1 ≥ h1 + h2 - 2`,
    - `(+, -)`: uses `d 0 ≥ h1 - 1` and `d 20 ≤ -(h2 - 1)`,
    - `(-, *)`: uses `d 20 ≤ -(h1 - 1)`. -/
theorem two_cliques_matrix_closure_m21 {A : Matrix I21 I21 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I21} (disjoint : Disjoint C D)
    {h1 h2 : ℕ} (hc : C.card = h1) (hd : D.card = h2)
    (hle : h2 ≤ h1) (h1lo : 7 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 31 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 21)
    (energy_pp : CliqueBlock A C 1 → CliqueBlock A D 1 →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
        (28 - h1 - h2 : ℝ) ^ 2 / 3 + 169 / 4)
    (energy_pm : CliqueBlock A C 1 → CliqueBlock A D (-1) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (27 - h1 : ℝ) ^ 2 / 4 +
        ((h2 - 1 : ℝ)) ^ 2 + (27 - h2 : ℝ) ^ 2 / 15)
    (energy_neg : CliqueBlock A C (-1) →
      (A * A).trace ≤ 676 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (27 - h1 : ℝ) ^ 2 / 15)
    (cSign : CliqueBlock A C 1 ∨ CliqueBlock A C (-1))
    (dSign : CliqueBlock A D 1 ∨ CliqueBlock A D (-1)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V21 = 21)) ≤ 26 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V21 = 21 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I21) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V21 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V21 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
  rcases cSign with c | c
  · have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
      have hb := (hray1 (unitVec C) (unitVec_norm cPos)).2
      rw [unitVec_ray cPos c, hc, mul_one] at hb
      exact hb
    rcases dSign with dd | dd
    · have h01 : (h1 - 1 : ℝ) + (h2 - 1 : ℝ) ≤ d 0 + d 1 := by
        have hv : Orthonormal ℝ ![unitVec C, unitVec D] := by
          rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [unitVec_orthogonal disjoint, unitVec_orthogonal disjoint.symm,
              unitVec_norm cPos, unitVec_norm dPos]
        have hb := hray2 ![unitVec C, unitVec D] hv
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          unitVec_ray cPos c, unitVec_ray dPos dd, hc, hd, mul_one] at hb
        linarith
      apply two_pos_cliques_asymm_spectral_m21 d (h1 - 1) (h2 - 1)
      · have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hle
        linarith
      · have : (31 : ℝ) ≤ (h1 : ℝ) + 4 * (h2 : ℝ) := by exact_mod_cast hbind
        linarith
      · have : (h1 : ℝ) + (h2 : ℝ) ≤ 21 := by exact_mod_cast hsum_hi
        linarith
      · exact traceZero
      · rw [traceSq]
        have : (26 - ((h1 : ℝ) - 1) - ((h2 : ℝ) - 1)) = (28 - (h1 : ℝ) - (h2 : ℝ)) := by ring
        rw [this]
        exact energy_pp c dd
      · exact h0
      · exact h01
    · have h20 : d 20 ≤ -(h2 - 1 : ℝ) := by
        have hb := (hray1 (unitVec D) (unitVec_norm dPos)).1
        rw [unitVec_ray dPos dd, hd] at hb
        linarith
      apply mixed_sign_cliques_spectral_m21 d (h1 - 1) (h2 - 1)
      · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast h1lo
        linarith
      · have : (h1 : ℝ) ≤ 21 := by exact_mod_cast (show h1 ≤ 21 by omega)
        linarith
      · have : (3 : ℝ) ≤ (h2 : ℝ) := by exact_mod_cast h2lo
        linarith
      · have : (h2 : ℝ) ≤ 21 := by exact_mod_cast (show h2 ≤ 21 by omega)
        linarith
      · exact traceZero
      · rw [traceSq]
        have h27a : (26 - ((h1 : ℝ) - 1)) = (27 - (h1 : ℝ)) := by ring
        have h27b : (26 - ((h2 : ℝ) - 1)) = (27 - (h2 : ℝ)) := by ring
        rw [h27a, h27b]
        exact energy_pm c dd
      · exact h0
      · exact h20
  · have h20 : d 20 ≤ -(h1 - 1 : ℝ) := by
      have hb := (hray1 (unitVec C) (unitVec_norm cPos)).1
      rw [unitVec_ray cPos c, hc] at hb
      linarith
    apply neg_clique_spectral_closure_m21 d (h1 - 1)
    · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast h1lo
      linarith
    · have : (h1 : ℝ) ≤ 21 := by exact_mod_cast (show h1 ≤ 21 by omega)
      linarith
    · exact traceZero
    · rw [traceSq]
      have : (26 - ((h1 : ℝ) - 1)) = (27 - (h1 : ℝ)) := by ring
      rw [this]
      exact energy_neg c
    · exact h20

/-- Exact single-clique energy thresholds at (m, k) = (21, 5), D = 26:
    h = 10 (e ≤ 97), h = 9 (e ≤ 93), h = 8 (e ≤ 90), h = 7 (e ≤ 89);
    plus pure co-star caps: h = 10 (e ≤ 117), h = 9 (e ≤ 109), h = 8 (e ≤ 103), h = 7 (e ≤ 98). -/
theorem single_clique_energy_thresholds_m21 :
    -- h = 10 at e ≤ 97 (2e ≤ 194)
    (194 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 4 + 169 / 4 ∧
    (234 : ℝ) ≤ 676 / 5 + (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 15 ∧
    -- h = 9 at e ≤ 93 (2e ≤ 186) and co-star e ≤ 109 (2e ≤ 218)
    (186 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 4 + 169 / 4 ∧
    (218 : ℝ) ≤ 676 / 5 + (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 15 ∧
    -- h = 8 at e ≤ 90 (2e ≤ 180) and co-star e ≤ 103 (2e ≤ 206)
    (180 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 4 + 169 / 4 ∧
    (206 : ℝ) ≤ 676 / 5 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 ∧
    -- h = 7 at e ≤ 89 (2e ≤ 178) and co-star e ≤ 98 (2e ≤ 196)
    (178 : ℝ) ≤ (7 - 1 : ℝ) ^ 2 + (27 - 7 : ℝ) ^ 2 / 4 + 169 / 4 ∧
    (196 : ℝ) ≤ 676 / 5 + (7 - 1 : ℝ) ^ 2 + (27 - 7 : ℝ) ^ 2 / 15 := by
  norm_num

/-- Exact asymmetric two-clique energy thresholds at (m, k) = (21, 5), D = 26:
    (12, 8) at 2e ≤ 228, (11, 9) at 2e ≤ 226, (11, 8) at 2e ≤ 216 (e ≤ 108, including
    up to 2*2 = 4 edges from rem = 2 to C2), (10, 10) at 2e ≤ 216, (10, 9) at 2e ≤ 196,
    (10, 8) at 2e ≤ 196, (9, 9) at 2e ≤ 196, (8, 8) at 2e ≤ 186. -/
theorem two_cliques_energy_thresholds_m21 :
    -- (12, 8) at e ≤ 114 (2e ≤ 228)
    (228 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (28 - 12 - 8 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (228 : ℝ) ≤ (12 - 1 : ℝ) ^ 2 + (27 - 12 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 ∧
    (228 : ℝ) ≤ 676 / 5 + (12 - 1 : ℝ) ^ 2 + (27 - 12 : ℝ) ^ 2 / 15 ∧
    -- (11, 9) at e ≤ 113 (2e ≤ 226)
    (226 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (28 - 11 - 9 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (226 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (27 - 11 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 15 ∧
    (226 : ℝ) ≤ 676 / 5 + (11 - 1 : ℝ) ^ 2 + (27 - 11 : ℝ) ^ 2 / 15 ∧
    -- (11, 8) at e ≤ 108 (2e ≤ 216): 55 + 28 + 16 + 4 + 4 + 1 = 108
    (216 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (28 - 11 - 8 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (216 : ℝ) ≤ (11 - 1 : ℝ) ^ 2 + (27 - 11 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 ∧
    (216 : ℝ) ≤ 676 / 5 + (11 - 1 : ℝ) ^ 2 + (27 - 11 : ℝ) ^ 2 / 15 ∧
    -- (10, 10) at e ≤ 108 (2e ≤ 216)
    (216 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (10 - 1 : ℝ) ^ 2 + (28 - 10 - 10 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (216 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 4 + (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 15 ∧
    (216 : ℝ) ≤ 676 / 5 + (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 15 ∧
    -- (10, 9) at e ≤ 98 (2e ≤ 196)
    (196 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (28 - 10 - 9 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (196 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 15 ∧
    (196 : ℝ) ≤ 676 / 5 + (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 15 ∧
    -- (10, 8) at e ≤ 98 (2e ≤ 196)
    (196 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (28 - 10 - 8 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (196 : ℝ) ≤ (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 ∧
    (196 : ℝ) ≤ 676 / 5 + (10 - 1 : ℝ) ^ 2 + (27 - 10 : ℝ) ^ 2 / 15 ∧
    -- (9, 9) at e ≤ 98 (2e ≤ 196)
    (196 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (9 - 1 : ℝ) ^ 2 + (28 - 9 - 9 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (196 : ℝ) ≤ (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 4 + (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 15 ∧
    (196 : ℝ) ≤ 676 / 5 + (9 - 1 : ℝ) ^ 2 + (27 - 9 : ℝ) ^ 2 / 15 ∧
    -- (8, 8) at e ≤ 93 (2e ≤ 186)
    (186 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (8 - 1 : ℝ) ^ 2 + (28 - 8 - 8 : ℝ) ^ 2 / 3 + 169 / 4 ∧
    (186 : ℝ) ≤ (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 4 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 ∧
    (186 : ℝ) ≤ 676 / 5 + (8 - 1 : ℝ) ^ 2 + (27 - 8 : ℝ) ^ 2 / 15 := by
  norm_num

/-! ## 3. Dimension-Independent Closures of h = 13, 12, 11 -/

/-- Arithmetic certificate for subcase h = 13, h2 = 8 (rem = 0, bipartite A_off with ≤ 16 edges):
    given S_5(A_{C1} ⊕ A_{C2}) ≤ 16 and S_5(A_off) ≤ √(5 * 16), concludes 16 + s_off ≤ 26. -/
theorem h13_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 16) :
    16 + s_off ≤ 26 := by
  nlinarith

lemma h13_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 13) / 3 + (2 * t2 + 12 * t1 / 13) / 5 + (2 * e_ext) / (4 * 3) ≤ 211 / 30 := by
  linarith

lemma h13_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 12 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 26 := by
  have h1 : 0 ≤ (31 / 40 : ℝ) * (p0 + (15 / 31) * p - 35 / 31) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 31 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (357 / 31 : ℝ) * (1 - p) := by linarith
  have hid :
      26 - (p * 12 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (31 / 40) * (p0 + (15 / 31) * p - 35 / 31) ^ 2 +
      (6 / 31) * (1 - p) ^ 2 + (357 / 31) * (1 - p) + 599 / 930 := by
    ring
  linarith

lemma h13_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-12) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 26 := by
  have h1 : 0 ≤ (31 / 40 : ℝ) * (p0 + (15 / 31) * p - 75 / 31) ^ 2 := by positivity
  have h2 : 0 ≤ (6 / 31 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (405 / 31 : ℝ) * p := by linarith
  have hid :
      26 - (p * (-12) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (31 / 40) * (p0 + (15 / 31) * p - 75 / 31) ^ 2 +
      (6 / 31) * p ^ 2 + (405 / 31) * p + 8189 / 930 := by
    ring
  linarith

theorem h13_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 13)
    (hB : B_norm ^ 2 = 2 * t2 + 12 * t1 / 13)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 12 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 26 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h13_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h13_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h13_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Arithmetic certificate for subcase h = 12, h2 = 9 (rem = 0, bipartite A_off with ≤ 18 edges):
    given S_5(A_{C1} ⊕ A_{C2}) ≤ 16 and S_5(A_off) ≤ √(5 * 18), concludes 16 + s_off ≤ 26. -/
theorem h12_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 18) :
    16 + s_off ≤ 26 := by
  nlinarith

lemma h12_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26) :
    (t1 / 12) / 3 + (2 * t2 + 11 * t1 / 12) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 251 / 33 := by
  linarith

lemma h12_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 11 - p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 26 := by
  have h1 : 0 ≤ (5 / 6 : ℝ) * (p0 + (2 / 5) * p - 11 / 10) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (51 / 5 : ℝ) * (1 - p) := by linarith
  have hid :
      26 - (p * 11 - p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (5 / 6) * (p0 + (2 / 5) * p - 11 / 10) ^ 2 +
      (1 / 5) * (1 - p) ^ 2 + (51 / 5) * (1 - p) + 421 / 1320 := by
    ring
  linarith

lemma h12_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-11) + p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 26 := by
  have h1 : 0 ≤ (5 / 6 : ℝ) * (p0 + (2 / 5) * p - 23 / 10) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (61 / 5 : ℝ) * p := by linarith
  have hid :
      26 - (p * (-11) + p0 + 251 / 33 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (5 / 6) * (p0 + (2 / 5) * p - 23 / 10) ^ 2 +
      (1 / 5) * p ^ 2 + (61 / 5) * p + 9661 / 1320 := by
    ring
  linarith

theorem h12_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26)
    (hw : w_norm ^ 2 = t1 / 12)
    (hB : B_norm ^ 2 = 2 * t2 + 11 * t1 / 12)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 9 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 11 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 26 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h12_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h12_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h12_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Arithmetic certificate for subcase h = 11, h2 = 10 (rem = 0, bipartite A_off with ≤ 20 edges):
    given S_5(A_{C1} ⊕ A_{C2}) ≤ 16 and S_5(A_off) ≤ √(5 * 20) = 10, concludes 16 + s_off ≤ 26. -/
theorem h11_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 20) :
    16 + s_off ≤ 26 := by
  nlinarith

lemma h11_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 11) / 3 + (2 * t2 + 10 * t1 / 11) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 3074 / 363 := by
  linarith

lemma h11_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 10 - p0 + 3074 / 363 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 26 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (145 / 16 : ℝ) * (1 - p) := by linarith
  have hid :
      26 - (p * 10 - p0 + 3074 / 363 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 +
      (3 / 16) * (1 - p) ^ 2 + (145 / 16) * (1 - p) + 1825 / 23232 := by
    ring
  linarith

lemma h11_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-10) + p0 + 3074 / 363 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 26 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (181 / 16 : ℝ) * p := by linarith
  have hid :
      26 - (p * (-10) + p0 + 3074 / 363 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 +
      (3 / 16) * p ^ 2 + (181 / 16) * p + 144121 / 23232 := by
    ring
  linarith

theorem h11_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 11)
    (hB : B_norm ^ 2 = 2 * t2 + 10 * t1 / 11)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 10 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 26 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h11_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h11_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h11_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 11, h2 ≤ 7, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +10,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h11_t1_eq0_pos_exact_square (p0 : ℝ) :
    26 - (10 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h11_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    10 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 26 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h11_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Arithmetic certificate for the remaining 3 eigenvector branches of h = 11, h2 ≤ 7, t1 = 0
    (e ≤ 105 => T'_cent ≤ 105):
    - σ = +1, excluding u: (-5/2) + √(1575/4) ≤ 26 <=> 1575 ≤ 57^2.
    - σ = -1, excluding u: (+5/2) + √(1575/4) ≤ 26 <=> 1575 ≤ 47^2.
    - σ = -1, including u: (-8) + √336 ≤ 26 <=> 336 ≤ 34^2. -/
theorem h11_t1_eq0_other_branches_closed :
    1575 ≤ 57 ^ 2 ∧ 1575 ≤ 47 ^ 2 ∧ 336 ≤ 34 ^ 2 := by
  decide

/-! ## 4. Multi-Stage Spectral Bootstrap & Column-Surplus Row-Partition Closure (h = 10, 9, 8, 7) -/

/-- Scalar spectral certificate for negative-clique exclusion at (m, k) = (21, 5), D = 26:
    For any real spectrum `lam : Fin 21 → ℝ` with ∑ λ_i = 0, ∑ λ_i^2 = 2*e, S_5 > 26,
    and 2*e - 3549/20 ≤ (bound + 13/8)^2, every bottom eigenvalue satisfies λ_j > bound. -/
theorem spectral_no_neg_clique_m21
    (lam : Fin 21 → ℝ) (e bound : ℝ)
    (htr : (∑ i : Fin 21, lam i) = 0)
    (htr2 : (∑ i : Fin 21, (lam i) ^ 2) = 2 * e)
    (hS : 26 < ∑ i : Fin 5, lam (Fin.castAdd 16 i))
    (hbound : bound ≤ -(13 / 8))
    (hcap : 2 * e - 3549 / 20 ≤ (bound + 13 / 8) ^ 2)
    (j : Fin 16) :
    bound < lam (Fin.natAdd 5 j) := by
  let top : ℝ := ∑ i : Fin 5, lam (Fin.castAdd 16 i)
  let bot : ℝ := ∑ i : Fin 16, lam (Fin.natAdd 5 i)
  have hsplit1 : (∑ i : Fin 21, lam i) = top + bot := by
    simpa [top, bot] using Fin.sum_univ_add (a := 5) (b := 16) lam
  have hsplit2 :
      (∑ i : Fin 21, (lam i) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 16 i)) ^ 2) +
      (∑ i : Fin 16, (lam (Fin.natAdd 5 i)) ^ 2) := by
    simpa using Fin.sum_univ_add (a := 5) (b := 16) (fun i => (lam i) ^ 2)
  have hbot : bot = -top := by linarith
  have hsq_top :
      (∑ i : Fin 5, (lam (Fin.castAdd 16 i) - 26 / 5) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 16 i)) ^ 2) - (52 / 5) * top + 676 / 5 := by
    simp only [top, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have hsq_bot :
      (∑ i : Fin 16, (lam (Fin.natAdd 5 i) + 13 / 8) ^ 2) =
      (∑ i : Fin 16, (lam (Fin.natAdd 5 i)) ^ 2) + (13 / 4) * bot + 169 / 4 := by
    simp only [bot, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have htop_nn : 0 ≤ ∑ i : Fin 5, (lam (Fin.castAdd 16 i) - 26 / 5) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbot_ge : (lam (Fin.natAdd 5 j) + 13 / 8) ^ 2 ≤
      ∑ i : Fin 16, (lam (Fin.natAdd 5 i) + 13 / 8) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 16 => (lam (Fin.natAdd 5 i) + 13 / 8) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hbudget : (lam (Fin.natAdd 5 j) + 13 / 8) ^ 2 < 2 * e - 3549 / 20 := by
    nlinarith [hsplit2, htr2, hbot, hS, hsq_top, hsq_bot, htop_nn, hbot_ge]
  by_contra hle
  have hle' : lam (Fin.natAdd 5 j) ≤ bound := not_lt.mp hle
  have hcost : (bound + 13 / 8) ^ 2 ≤ (lam (Fin.natAdd 5 j) + 13 / 8) ^ 2 := by
    nlinarith
  linarith

/-- Exact spectral negative-clique thresholds at (m, k) = (21, 5), D = 26:
    - e ≤ 109 => λ_j > -8 (no neg-9-clique, q = 8)
    - e ≤ 103 => λ_j > -7 (no neg-8-clique, q = 7)
    - e ≤ 98  => λ_j > -6 (no neg-7-clique, q = 6)
    - e ≤ 94  => λ_j > -5 (no neg-6-clique, q = 5)
    - e ≤ 91  => λ_j > -4 (no neg-5-clique, q = 4) -/
theorem spectral_stage_thresholds_m21 :
    (2 * 109 - 3549 / 20 : ℝ) ≤ (-8 + 13 / 8 : ℝ) ^ 2 ∧
    (2 * 103 - 3549 / 20 : ℝ) ≤ (-7 + 13 / 8 : ℝ) ^ 2 ∧
    (2 * 98 - 3549 / 20 : ℝ) ≤ (-6 + 13 / 8 : ℝ) ^ 2 ∧
    (2 * 94 - 3549 / 20 : ℝ) ≤ (-5 + 13 / 8 : ℝ) ^ 2 ∧
    (2 * 91 - 3549 / 20 : ℝ) ≤ (-4 + 13 / 8 : ℝ) ^ 2 := by
  norm_num

/-- Repeated-pair column-surplus bounds for 4 ≤ q ≤ 9:
    2*(p*j + C(p,2)) ≤ 4*p + (q-2)*(p-1) and ≤ 4*p + (q-3)*p for all 1 ≤ p ≤ q, j ≤ min(2, q-p). -/
theorem repeated_pair_surplus_bounds_m21 :
    (List.range 6).all (fun i =>
      let q := i + 4
      (List.range q).all fun k =>
        let p := k + 1
        (List.range (min 2 (q - p) + 1)).all fun j =>
          decide (2 * (p * j + p * (p - 1) / 2) ≤ 4 * p + (q - 2) * (p - 1)) &&
          decide (2 * (p * j + p * (p - 1) / 2) ≤ 4 * p + (q - 3) * p)) = true := by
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
  #[0, 0, 45, 52, 60, 60, 57, 57, 63, 63, 65, 69, 75, 83, 93, 105]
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
  #[0, 0, 45, 52, 60, 60, 60, 60, 63, 63, 65, 69, 75, 83, 93, 105]
]

private def uSmall (n j : ℕ) : ℕ := (uTableSmall[n]?.getD #[])[j]?.getD 0
private def wSmall (n j : ℕ) : ℕ := (wTableSmall[n]?.getD #[])[min n j]?.getD 0

/-- Kernel verification that `uTableSmall` and `wTableSmall` match `U_sharp` / `W_sharp` on n ≤ 15. -/
theorem small_tables_match_U_W :
    (List.range 16).all (fun n => (List.range (n + 1)).all fun j =>
      uSmall n j == U_sharp n j && wSmall n j == W_sharp n j) = true := by
  decide

def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, k =>
      (List.range (min (n + 1) k)).flatMap fun i =>
        (partitionsFuel fuel (n - i) (i + 1)).map (fun xs => (i + 1) :: xs)

def partitions (n k : ℕ) : List (List ℕ) := partitionsFuel n n k

/-- Lemma B3.1 (Single-row star-clique contact loss):
    In a star-clique decomposition around `C_1 = {H ∪ {x} : x ∈ X}` (`|X| = h`, `ω(F) = h`),
    any `h`-clique `K ⊆ R_1` (with `h ≥ 4`) cannot be a co-star (single-row co-stars have
    size `≤ C(3,2) = 3`), so `K` is a star clique `{(H \ {u_1}) ∪ {y_0, w_i} : 1 ≤ i ≤ h}`.
    Its center must satisfy `y_0 ∉ X` (otherwise `K ∪ {H ∪ {y_0}}` is a star `(h+1)`-clique,
    contradicting `ω(F) = h`). Thus every `f ∈ K` has `≤ 1` contact in `C_1`, while the
    remaining `a - h` near facets have `≤ 2` contacts each, giving `e(N, C_1) ≤ 2*a - h`. -/
theorem single_row_star_contact_bound (a h eK eRest : ℕ)
    (hha : h ≤ a) (heK : eK ≤ h) (heRest : eRest ≤ 2 * (a - h)) :
    eK + eRest ≤ 2 * a - h := by
  omega

/-- Lemma B3.2a (Triangle-hit co-star bound in `R_1`):
    Every deep facet `g ∈ Z` has `≤ 3` neighbors in `R_1`, and achieves `3` only when its
    outside 3-set `Y_g` forms a triangle in the outside-pair graph `G_1` of `R_1`.
    All deep facets hitting a fixed triangle `Y` lie in the co-star `(H \ {u_1}) ∪ Y`
    together with those `3` facets of `R_1`, so at most `q - 3` deep facets hit each triangle.
    If `G_1` has `≤ T` triangles (e.g. a 7-star plus `s - 7 ≤ 1` extra edge has `T ≤ s - 7`),
    then `≤ T * (q - 3)` deep facets have degree `3` in `R_1` and the rest have degree `≤ 2`,
    yielding `e(Z, R_1) ≤ 2 * z + T * (q - 3)`. -/
theorem triangle_hit_deep_bound (z q T h3 eZR1 : ℕ)
    (hh3_z : h3 ≤ z) (hh3_T : h3 ≤ T * (q - 3))
    (he : eZR1 ≤ 3 * h3 + 2 * (z - h3)) :
    eZR1 ≤ 2 * z + T * (q - 3) := by
  omega

/-- Lemma B3.2b (Triangle-hit co-star bound for `rows = [3, 3, 1, 1]`):
    Each deep facet `g ∈ Z` with `|g ∩ H| = r - 2` misses `2` elements of `H`: `|I_g|`
    active-row indices and `|O_g|` non-row core elements (`|I_g| + |O_g| = 2`).
    Since `F` is cone-free and `|H| = r ≥ 6`, `∑ |O_g| ≥ 6 - l`, so total active row-hits
    satisfy `hits = ∑ |I_g| ≤ 2 * z - (6 - l)`. Each row of size `1` gives `≤ 1 ≤ 2`
    neighbors per hit, and each of the two rows of size `3` has at most `1` triangle in
    its 3-edge outside-pair graph, hence at most `q - 3` hits of degree `3`. Thus
    `e(Z, N) ≤ 2 * (2 * z - (6 - l)) + 2 * (q - 3)`. -/
theorem rows_3311_deep_bound (z l q hits h3 eZN : ℕ)
    (hhits : hits ≤ 2 * z - (6 - l))
    (hh3_hits : h3 ≤ hits) (hh3_q : h3 ≤ 2 * (q - 3))
    (he : eZN ≤ 3 * h3 + 2 * (hits - h3)) :
    eZN ≤ 2 * (2 * z - (6 - l)) + 2 * (q - 3) := by
  omega

/-- Tight star-clique row-partition upper bound at m = 21 with co-star cap q and exact
    exterior clique number j, incorporating:
    - column-surplus `(q-2)*(a-s)/2` (`repeated_pair_surplus_bounds_m21`),
    - Lemma B3.1 (`single_row_star_contact_bound`) at `(h=7, q=4, j=7, z=5, rows ∈ {[9], [7, 2]})`:
      either `ω(R_1) ≤ 6` (replacing `wSmall s 7` by `wSmall s 6`), or `R_1` contains a 7-star
      whose center lies outside `X`, forcing `e(N, C_1) + e_inter(N) ≤ 2*a - 7 + repeated`,
    - Lemma B3.2a (`triangle_hit_deep_bound`) at `(h=8, q=5, j=7, z=5, rows ∈ {[8], [7, 1]})`:
      either `ω(R_1) ≤ 6` (replacing `wSmall s 7` by `wSmall s 6`), or `R_1` contains a 7-star
      plus `s - 7 ≤ 1` extra edge (at most `s - 7` triangles in `G_1`), forcing
      `e(Z, R_1) ≤ 2*z + (s - 7)*(q - 3)`,
    - Lemma B3.2b (`rows_3311_deep_bound`) at `(h=8, q=5, j=7, z=5, rows = [3, 3, 1, 1])`:
      at most `2*z - (6 - l)` active row-hits, with at most `q - 3` degree-3 triangle-hits in
      each of the two 3-edge rows `R_1, R_2`, forcing `e(Z, N) ≤ 2*(2*z - (6 - l)) + 2*(q - 3)`. -/
def rowValueM21 (h q j z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let l := rows.length
  let s := rows.getD 0 0
  let s₂ := rows.getD 1 0
  let repeated := (rows.zipIdx).foldl (fun acc p => acc + p.1 * p.2) 0
  let contact := 2 * a + min repeated (min ((q - 2) * (a - s) / 2) ((q - 3) * a / 2))
  let extra := (z - (6 - l)) * min 3 s₂
  let deep := z * min 3 s + extra
  let inside := rows.foldl (fun acc v => acc + wSmall v j) 0
  let base := h * (h - 1) / 2 + wSmall z j
  let raw := base + inside + contact + deep
  if h == 7 && q == 4 && j == 7 && z == 5 && (rows == [9] || rows == [7, 2]) then
    min raw (max (raw - wSmall s j + wSmall s 6) (base + inside + deep + 2 * a - 7 + repeated))
  else if h == 8 && q == 5 && j == 7 && z == 5 then
    if rows == [8] || rows == [7, 1] then
      min raw (max (raw - wSmall s j + wSmall s 6)
        (base + inside + contact + 2 * z + (s - 7) * (q - 3) + extra))
    else if rows == [3, 3, 1, 1] then
      min raw (base + inside + contact + 2 * (2 * z - (6 - l)) + 2 * (q - 3))
    else raw
  else raw

def checkStageM21 (h q limit cap : ℕ) : Bool :=
  (List.range limit).all fun i =>
    let j := i + 1
    (List.range (22 - h)).all fun z =>
      let a := 21 - h - z
      h * (h - 1) / 2 + 2 * a + uSmall (21 - h) j ≤ cap ||
        (partitions a a).all fun rows =>
          rows.length + z < 6 || rowValueM21 h q j z rows ≤ cap

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 10 (star C_1 via `single_pos_clique_matrix_closure_m21`;
    co-star closed by 108 ≤ 117 via `single_neg_clique_matrix_closure_m21`):
    q = 8, h2 ≤ 9 => e ≤ 98 => q = 6, h2 ≤ 7 => e ≤ 93 ≤ 97 (closed by single-clique). -/
theorem bootstrap_closure_h10 :
    checkStageM21 10 8 9 98 = true ∧
    checkStageM21 10 6 7 93 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 9 (star C_1 via `single_pos_clique_matrix_closure_m21`;
    co-star closed by 102 ≤ 109 via `single_neg_clique_matrix_closure_m21`):
    q = 9 => e ≤ 98 => q = 6, h2 ≤ 8 => e ≤ 92 ≤ 93 (closed by single-clique). -/
theorem bootstrap_closure_h9 :
    checkStageM21 9 9 9 98 = true ∧
    checkStageM21 9 6 8 92 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 8 (star C_1 via `single_pos_clique_matrix_closure_m21`;
    co-star closed by 102 ≤ 103 via `single_neg_clique_matrix_closure_m21`):
    q = 8 => e ≤ 97 => q = 6 => e ≤ 93 => q = 5, h2 ≤ 7 => e ≤ 90 (closed by single-clique). -/
theorem bootstrap_closure_h8 :
    checkStageM21 8 8 8 97 = true ∧
    checkStageM21 8 6 8 93 = true ∧
    checkStageM21 8 5 7 90 = true := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Full bootstrap + closure of h = 7 (combinatorial q = 7 => e ≤ 94 in F or F^c,
    closing co-star via 94 ≤ 98 in `single_neg_clique_matrix_closure_m21`;
    star q = 5 => e ≤ 91 => q = 4 => e ≤ 89 in `single_pos_clique_matrix_closure_m21`). -/
theorem bootstrap_closure_h7 :
    checkStageM21 7 7 7 94 = true ∧
    checkStageM21 7 5 7 91 = true ∧
    checkStageM21 7 4 7 89 = true := by
  decide

/-! ## 5. Asymmetric Coordinate-Cut Convex-Hull Strong Induction Closure of h = 6 -/

private def c6H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 47, 54, 60, 65, 72, 77, 83, 88, 94]
private def c5H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 47, 53, 60, 65, 71, 76, 82, 87, 91]
private def c4H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 47, 53, 60, 65, 68, 73, 78, 83, 88]

private def fact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Carathéodory 1D upper concave envelope check: can a distribution supported on `ns`
    of size `k` and sum `total` have ∑ val(n_x) ≥ target? -/
private def hullFeasible (ns : List ℕ) (val : ℕ → ℕ) (k total target : ℕ) : Bool :=
  ns.any fun x =>
    (x * k == total && val x * k ≥ target) ||
    ns.any fun y =>
      x < y && x * k ≤ total && total ≤ y * k &&
      val x * (y * k - total) + val y * (total - x * k) ≥ (y - x) * target

/-- Strong-induction coordinate-cut step for h = 6 with co-star cap q:
    Every connected m-facet subfamily H ⊆ F has a ≥ m - 14 (from r ≥ 6), b ≥ m - 12 (from c ≥ 9),
    C(a + b, a) ≥ m, crossing bound b_x ≤ min(5*n_x, (q-1)*(m - n_x)), and double-counting
    ∑ e_L = (a-1)*e, ∑ e_R = (b-1)*e, ∑ (e_L + e_R) = (a+b-2)*e. -/
private def cutTestH6 (q : ℕ) (caps : Array ℕ) (m : ℕ) : Bool :=
  let c := fun (i : ℕ) => caps[i]?.getD 0
  let ns := (List.range (m - 1)).map (· + 1)
  if !(ns.all fun n => c n + c (m - n) ≤ c m) then false
  else if m ≤ 15 && wSmall m 6 ≤ c m then true
  else
    let t := c m + 1
    let allowed := ns.filter fun n => c n + c (m - n) + min (5 * n) ((q - 1) * (m - n)) ≥ t
    ns.all fun a =>
      a + 14 < m ||
      ns.all fun b =>
        b + 12 < m ||
        fact (a + b) < m * fact a * fact b ||
        !(hullFeasible allowed c (a + b) (m * a) ((a - 1) * t) &&
          hullFeasible allowed (fun n => c (m - n)) (a + b) (m * a) ((b - 1) * t) &&
          hullFeasible allowed (fun n => c n + c (m - n)) (a + b) (m * a) ((a + b - 2) * t))

private def allCutsH6 (q : ℕ) (caps : Array ℕ) : Bool :=
  (List.range 20).all fun i => cutTestH6 q caps (i + 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Complete three-stage coordinate-cut closure of h = 6:
    q = 6 => e ≤ 94 => Stage 2 (q = 5) => e ≤ 91 => Stage 3 (q = 4) => e ≤ 88 (global variance). -/
theorem h6_coord_cut_closure :
    allCutsH6 6 c6H6 = true ∧ allCutsH6 5 c5H6 = true ∧ allCutsH6 4 c4H6 = true ∧
    c6H6[21]! = 94 ∧ c5H6[21]! = 91 ∧ c4H6[21]! = 88 := by
  decide

/-! ## 6. Coordinate-Cut Strong Induction for h ∈ {4, 5} (e ≤ 89) -/

/-- Inductive edge cap C(n) for every n-facet subfamily H ⊆ F (connected cone-free m = 21,
    |V| ≥ 16, h ≤ 5): C(n) = W_sharp(n, min(n, 5)) for n ≤ 15, and
    C(16)=65, C(17)=69, C(18)=75, C(19)=80, C(20)=84, C(21)=89. -/
def capH5 (n : ℕ) : ℕ :=
  if n ≤ 15 then wSmall n 5
  else if n == 16 then 65
  else if n == 17 then 69
  else if n == 18 then 75
  else if n == 19 then 80
  else if n == 20 then 84
  else if n == 21 then 89
  else 0

def CutBoundsH5 (n cutoff inside : ℕ) : Prop :=
  ∀ d : Fin (n / 2 + 1), 0 < d.val →
    (d.val ≤ cutoff → capH5 d.val + capH5 (n - d.val) + 4 * d.val ≤ capH5 n) ∧
    (cutoff < d.val → capH5 d.val + capH5 (n - d.val) ≤ inside)

instance (n cutoff inside : ℕ) : Decidable (CutBoundsH5 n cutoff inside) := by
  unfold CutBoundsH5
  infer_instance

/-- Finite verification of all 6 coordinate-cut induction steps (n = 16..21):
    For any n-facet subfamily H ⊆ F, q(H) ≥ |V| - 2*(21 - n) ≥ 2*n - 26 varying coordinates;
    each crossing cut has b_x ≤ 4*a and ∑ b_x = 2*e(H). -/
theorem coord_cut_bounds_m21 :
    CutBoundsH5 16 5 42 ∧
    CutBoundsH5 17 4 51 ∧
    CutBoundsH5 18 3 60 ∧
    CutBoundsH5 19 3 66 ∧
    CutBoundsH5 20 2 72 ∧
    CutBoundsH5 21 2 78 := by
  decide

/-- Double-counting contradiction when every varying coordinate has a > cutoff:
    q_0 * (e - inside) ≤ 2 * e forces e ≤ C(n) for n = 16..21, yielding e(F) ≤ 89. -/
theorem coord_cut_finish_m21 (e : ℕ) :
    (6 * (e - 42) ≤ 2 * e → e ≤ 65) ∧
    (8 * (e - 51) ≤ 2 * e → e ≤ 69) ∧
    (10 * (e - 60) ≤ 2 * e → e ≤ 75) ∧
    (12 * (e - 66) ≤ 2 * e → e ≤ 80) ∧
    (14 * (e - 72) ≤ 2 * e → e ≤ 84) ∧
    (16 * (e - 78) ≤ 2 * e → e ≤ 89) := by
  omega

/-! ## 7. Dimension-Independent Third-Moment Spectral Closure for h ∈ {4, 5}, e ≤ 94 -/

private theorem expand2 {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i - a) ^ 2) = (∑ i, (f i) ^ 2) - 2 * a * (∑ i, f i) + n * a ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dev_near_bound {n : ℕ} (f : Fin n → ℝ) (a : ℝ) (i : Fin n)
    (small : (∑ j, (f j - a) ^ 2) < 49 / 4) : -(7 / 2) ≤ f i - a := by
  have h := Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
    (fun j _ => sq_nonneg (f j - a)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (f i - a + 7 / 2)]

private theorem cube_lower_bound_top {n : ℕ} (f : Fin n → ℝ)
    (small : (∑ i, (f i - 26 / 5) ^ 2) < 49 / 4) :
    n * (26 / 5 : ℝ) ^ 3 + 3 * (26 / 5 : ℝ) ^ 2 * ((∑ i, f i) - n * (26 / 5)) ≤
      ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (26 / 5 : ℝ) ^ 3 + 3 * (26 / 5 : ℝ) ^ 2 * (f i - 26 / 5) ≤ (f i) ^ 3 by
      have hi := dev_near_bound f (26 / 5) i small
      nlinarith only [mul_nonneg (sq_nonneg (f i - 26 / 5))
        (show 0 ≤ (f i - 26 / 5) + 78 / 5 by linarith)])
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem cube_lower_bound_bot {n : ℕ} (f : Fin n → ℝ)
    (small : (∑ i, (f i - (-(13 / 8))) ^ 2) < 49 / 4) :
    n * (-(13 / 8) : ℝ) ^ 3 + 3 * (-(13 / 8) : ℝ) ^ 2 * ((∑ i, f i) - n * (-(13 / 8))) -
      (67 / 8) * (∑ i, (f i - (-(13 / 8))) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (-(13 / 8) : ℝ) ^ 3 + 3 * (-(13 / 8) : ℝ) ^ 2 * (f i - (-(13 / 8))) -
        (67 / 8) * (f i - (-(13 / 8))) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near_bound f (-(13 / 8)) i small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (-(13 / 8))))
        (show 0 ≤ (f i - (-(13 / 8))) + 3 * (-(13 / 8)) + 67 / 8 by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Exact ridge-star positive-triangle bound for h ≤ 5 at e ≤ 94:
    r2 + 3*r3 + 6*r4 + 10*r5 = e ≤ 94 => T_+ = r3 + 4*r4 + 10*r5 ≤ 91 (so tr(A^3) ≤ 546). -/
theorem h45_positive_triangle_cap_m21 (e r₂ r₃ r₄ r₅ : ℕ)
    (he : e ≤ 94) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 91 := by
  have hr₅ : r₅ ≤ 9 := by omega
  interval_cases r₅ <;> omega

private theorem h45_third_moment_scalar_m21 (top : Fin 5 → ℝ) (bot : Fin 16 → ℝ)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (he : e ≤ 94)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) =
      6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i, top i) ≤ 26 := by
  by_contra! hi
  have ea := expand2 top (26 / 5)
  have eb := expand2 bot (-(13 / 8))
  have qa : 0 ≤ ∑ i, (top i - 26 / 5) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - (-(13 / 8))) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have he' : (e : ℝ) ≤ 94 := by exact_mod_cast he
  have budget : (∑ i, (top i - 26 / 5) ^ 2) + (∑ i, (bot i - (-(13 / 8))) ^ 2) < 211 / 20 := by
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound_top top (by linarith)
  have cb := cube_lower_bound_bot bot (by linarith)
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 91 := by
    exact_mod_cast h45_positive_triangle_cap_m21 e r₂ r₃ r₄ r₅ he edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  norm_num at ca cb budget
  linarith

private theorem matrix_moment {A : Matrix I21 I21 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : I21, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 21).symm i)) ^ k := by
  let e : Fin (Fintype.card I21) ≃ I21 := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ k := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ k := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ k)
    _ = _ := ((finCongr (Fintype.card_fin 21).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ k)).symm

private theorem split_matrix_moment {A : Matrix I21 I21 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I21) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 21).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 16)) ^ k) + ∑ i : Fin 16, (f (i.natAdd 5)) ^ k :=
  (matrix_moment hA k).trans (Fin.sum_univ_add (fun i : Fin (5 + 16) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 21).symm i)) ^ k))

/-- Full Hermitian matrix Third-Moment Spectral Theorem for any `21 × 21` Hermitian matrix
    with `e ≤ 94` and the stated trace moments (`tr(A^3) ≤ 546` vs `> 218411/400 = 546.0275`
    when `S_5(A) > 26`). Combined with the connected cone-free `r ≥ 6, c ≥ 9` (`|V| ≥ 16`)
    coordinate-cut bound `e(F) ≤ 89`, this closes `h ∈ {4, 5}`. -/
theorem h45_third_moment_matrix_le94 {A : Matrix I21 I21 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 94)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 21).symm (i.castAdd 16))) ≤ 26 := by
  let f (i : I21) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 21).symm i)
  apply h45_third_moment_scalar_m21 (fun i => f (i.castAdd 16)) (fun i => f (i.natAdd 5))
    e r₂ r₃ r₄ r₅ negTri cap edges
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · exact (split_matrix_moment hA 3).symm.trans tr₃

end AlanLewM21K5

#print axioms AlanLewM21K5.U_sharp_21_values
#print axioms AlanLewM21K5.W_sharp_critical_values
#print axioms AlanLewM21K5.global_variance_21_5
#print axioms AlanLewM21K5.phase2_closes_h_ge_14
#print axioms AlanLewM21K5.single_pos_clique_spectral_m21
#print axioms AlanLewM21K5.two_pos_cliques_asymm_spectral_m21
#print axioms AlanLewM21K5.neg_clique_spectral_closure_m21
#print axioms AlanLewM21K5.mixed_sign_cliques_spectral_m21
#print axioms AlanLewM21K5.single_pos_clique_matrix_closure_m21
#print axioms AlanLewM21K5.single_neg_clique_matrix_closure_m21
#print axioms AlanLewM21K5.two_cliques_matrix_closure_m21
#print axioms AlanLewM21K5.single_clique_energy_thresholds_m21
#print axioms AlanLewM21K5.two_cliques_energy_thresholds_m21
#print axioms AlanLewM21K5.h13_two_cliques_kyfan
#print axioms AlanLewM21K5.h13_full_3block_closed
#print axioms AlanLewM21K5.h12_two_cliques_kyfan
#print axioms AlanLewM21K5.h12_full_3block_closed
#print axioms AlanLewM21K5.h11_two_cliques_kyfan
#print axioms AlanLewM21K5.h11_t1_ge1_3block_closed
#print axioms AlanLewM21K5.h11_t1_eq0_pos_exact_square
#print axioms AlanLewM21K5.h11_t1_eq0_pos_p1_closed
#print axioms AlanLewM21K5.h11_t1_eq0_other_branches_closed
#print axioms AlanLewM21K5.spectral_no_neg_clique_m21
#print axioms AlanLewM21K5.spectral_stage_thresholds_m21
#print axioms AlanLewM21K5.repeated_pair_surplus_bounds_m21
#print axioms AlanLewM21K5.small_tables_match_U_W
#print axioms AlanLewM21K5.single_row_star_contact_bound
#print axioms AlanLewM21K5.triangle_hit_deep_bound
#print axioms AlanLewM21K5.rows_3311_deep_bound
#print axioms AlanLewM21K5.bootstrap_closure_h10
#print axioms AlanLewM21K5.bootstrap_closure_h9
#print axioms AlanLewM21K5.bootstrap_closure_h8
#print axioms AlanLewM21K5.bootstrap_closure_h7
#print axioms AlanLewM21K5.h6_coord_cut_closure
#print axioms AlanLewM21K5.coord_cut_bounds_m21
#print axioms AlanLewM21K5.coord_cut_finish_m21
#print axioms AlanLewM21K5.h45_positive_triangle_cap_m21
#print axioms AlanLewM21K5.h45_third_moment_matrix_le94
