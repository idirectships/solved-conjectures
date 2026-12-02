import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Alan Lew Conjecture 1.5 at (m, k) = (24, 5)

The target for the signed adjacency matrix is a sum of at most 29 for its
five largest eigenvalues. Here h is the maximum of the ridge-star and coface
clique sizes, q is the maximum coface size, and e counts adjacent facet pairs.

**Tier A.** The real Hermitian matrix theorems prove the spectral bound from
signed clique blocks, trace constraints, or the stated ridge and triangle
counts. Two positive Rayleigh vectors use disjoint cliques. A positive and
a negative block have independent facet orientations and may overlap in two
facets. The third-moment theorems use the full spectrum in dimension 24.

**Tier B.** The finite recurrences, row and cut enumerations, and projector
estimates certify the remaining numerical implications. As in the preceding
case, the passage from a simplicial family to these hypotheses uses the
companion manuscript: the minimal-counterexample reduction, the geometry
of Johnson cliques and facet contacts, the projector block decomposition,
and the identities for the second and third traces. The Lean statements
below distinguish those reductions from the matrix inequalities themselves.
Together with the preceding cases these certificates give the cutoff
N(5) ≥ 24 in every dimension r ≥ 1 under those reductions.

* At h = 1, 2 the recurrence gives at most 0, 98 edges. Global variance
  applies through 106. At h = 3 the unrestricted cap is 109.
* At h = 4, 5 the coordinate-cut induction gives 109. The matrix
  third-moment inequality for h ≤ 5 reaches 118.
* At h = 6 the asymmetric cuts give 115, 113, 109, 106 at q ≤ 6, 5, 4, 3.
  The first three endpoints use negative coface triangles and ridge counts.
* At h = 7 through 13 the final positive-star row bounds, in increasing
  order of h, are 102, 107, 108, 109, 113, 119, 123. Earlier rows exclude
  the larger cofaces and exterior cliques. The exterior cuts at h = 7
  use offsets 12 and 15.
* At h = 14 the exceptional ten-facet exterior uses Ky Fan. Exterior
  cliques of size at most six use the three-block and exact-eigenvector
  certificates. Other branches at h = 14 through 17 use energy bounds.
* At h = 18 through 24 the rank-one subtraction test succeeds on the
  entire sharp recurrence cap.

The coordinate-cut and row arguments use connected cone-free families in
the reduced range r ≥ 6 and c ≥ 9, with |V| = r+1+c. The arguments at
h ≤ 3 and h ≥ 14 have no such dimension restriction.
-/


namespace AlanLewM24K5

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 24 -/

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

def tableU24 : List (List ℕ) := buildTableU 24

def U_sharp (n h : ℕ) : ℕ := (tableU24.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

set_option maxRecDepth 100000 in
/-- The full sharp recurrence row, indexed by the maximum clique size. -/
theorem U_sharp_24_values :
    (List.range 25).map (U_sharp 24) =
      [0, 0, 98, 109, 121, 134, 134, 130, 127, 129, 129, 135, 147, 155, 156, 159, 164, 171, 180, 191, 204, 219, 236, 255, 276] := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
/-- The monotone envelope of the sharp row for every clique cap. -/
theorem W_sharp_24_values :
    (List.range 25).map (W_sharp 24) =
      [0, 0, 98, 109, 121, 134, 134, 134, 134, 134, 134, 135, 147, 155, 156, 159, 164, 171, 180, 191, 204, 219, 236, 255, 276] := by
  apply Classical.byContradiction
  decide

theorem W_sharp_critical_values :
    U_sharp 8 8 = 28 ∧ W_sharp 8 7 = 23 ∧
    U_sharp 9 9 = 36 ∧ U_sharp 9 8 = 30 ∧ U_sharp 9 7 = 26 ∧ W_sharp 9 6 = 24 ∧
    U_sharp 10 10 = 45 ∧ U_sharp 10 9 = 38 ∧ U_sharp 10 8 = 33 ∧ U_sharp 10 7 = 30 ∧ W_sharp 10 6 = 30 ∧
    U_sharp 7 7 = 21 ∧ W_sharp 7 6 = 17 ∧ W_sharp 17 5 = 75 := by
  apply Classical.byContradiction
  decide

/-- The exact integer cutoff for the two-block variance inequality. -/
theorem global_variance_24_5 (e : ℕ) (he : e ≤ 106) :
    2 * 5 * (24 - 5) * e ≤ 24 * 29 ^ 2 := by
  apply Classical.byContradiction
  omega

theorem global_variance_cutoff_m24 (e : ℕ) :
    2 * 5 * (24 - 5) * e ≤ 24 * 29 ^ 2 ↔ e ≤ 106 := by omega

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

/-- Exhaustive tenth-step rank-one test at the recurrence cap. -/
theorem phase2_closes_h_ge_18 :
    (List.range 7).all (fun idx =>
      let h := idx + 18
      testRankOne 24 5 h (U_sharp 24 h)) = true ∧
    testRankOne 24 5 17 (U_sharp 24 17) = false := by
  apply Classical.byContradiction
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

/-! ## 2. Unified Single-Clique, Mixed-Sign, & Asymmetric Two-Clique Hermitian Matrix Theorems at m = 24 -/

abbrev I24 := Fin 24

def topFiveTerm (d : I24 → ℝ) (i : I24) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I24 → ℝ) : ℝ := ∑ i, topFiveTerm d i

/-- Spectral quadratic-center lemma for a single positive clique at (m, k) = (24, 5), D = 29:
    If d_0 ≥ P (with 29/5 ≤ P ≤ 29) and ∑ d_i^2 ≤ P^2 + (29 - P)^2/4 + 841/19,
    then S5 d ≤ 29. -/
theorem single_pos_clique_spectral_m24 (d : I24 → ℝ) (P : ℝ)
    (hP_lo : 29 / 5 ≤ P) (hP_hi : P ≤ 29)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (29 - P) ^ 2 / 4 + 841 / 19)
    (h0 : P ≤ d 0) :
    S5 d ≤ 29 := by
  let c : I24 → ℝ := fun i =>
    if i = 0 then P else if i.val < 5 then (29 - P) / 4 else -(29 / 19)
  have point (i : I24) :
      -(58 / 19) * d i + (2 * ((29 - P) / 4 + 29 / 19)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (29 - P) / 4)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₅, ↓reduceIte,
        mul_zero, add_zero]
    · nlinarith [sq_nonneg (d i - (29 - P) / 4)]
    · nlinarith [sq_nonneg (d i + 29 / 19)]
  have cost : ∑ i : I24, (c i) ^ 2 = P ^ 2 + (29 - P) ^ 2 / 4 + 841 / 19 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Refined asymmetric spectral quadratic-center lemma for two positive cliques at
    (m, k) = (24, 5), D = 29:
    If d_0 ≥ P1, d_0 + d_1 ≥ P1 + P2 (with P1 ≥ P2 ≥ (29 - P1 - P2)/3 and P1 + P2 ≤ 29)
    and ∑ d_i^2 ≤ P1^2 + P2^2 + (29 - P1 - P2)^2/3 + 841/19, then S5 d ≤ 29. -/
theorem two_pos_cliques_asymm_spectral_m24 (d : I24 → ℝ) (P1 P2 : ℝ)
    (h12 : P2 ≤ P1) (h2c : 29 - P1 - P2 ≤ 3 * P2) (hsum : P1 + P2 ≤ 29)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P1 ^ 2 + P2 ^ 2 + (29 - P1 - P2) ^ 2 / 3 + 841 / 19)
    (h0 : P1 ≤ d 0) (h01 : P1 + P2 ≤ d 0 + d 1) :
    S5 d ≤ 29 := by
  let c : I24 → ℝ := fun i =>
    if i = 0 then P1
    else if i = 1 then P2
    else if i.val < 5 then (29 - P1 - P2) / 3
    else -(29 / 19)
  have point (i : I24) :
      -(58 / 19) * d i + (2 * ((29 - P1 - P2) / 3 + 29 / 19)) * topFiveTerm d i +
        (if i = 0 then (2 * (P1 - P2)) * d i else 0) +
        (if i = 0 then (2 * (P2 - (29 - P1 - P2) / 3)) * d i else 0) +
        (if i = 1 then (2 * (P2 - (29 - P1 - P2) / 3)) * d i else 0) -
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
    · nlinarith [sq_nonneg (d i - (29 - P1 - P2) / 3)]
    · nlinarith [sq_nonneg (d i + 29 / 19)]
  have cost : ∑ i : I24, (c i) ^ 2 = P1 ^ 2 + P2 ^ 2 + (29 - P1 - P2) ^ 2 / 3 + 841 / 19 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for ≥ 1 negative clique at (m, k) = (24, 5), D = 29:
    If d_23 ≤ -L (with 29/19 ≤ L ≤ 29) and ∑ d_i^2 ≤ 841/5 + L^2 + (29 - L)^2/18,
    then S5 d ≤ 29. -/
theorem neg_clique_spectral_closure_m24 (d : I24 → ℝ) (L : ℝ)
    (hL_lo : 29 / 19 ≤ L) (hL_hi : L ≤ 29)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 841 / 5 + L ^ 2 + (29 - L) ^ 2 / 18)
    (neg : d 23 ≤ -L) :
    S5 d ≤ 29 := by
  let c : I24 → ℝ := fun i =>
    if i = 23 then -L else if i.val < 5 then 29 / 5 else -(29 - L) / 18
  have point (i : I24) :
      -(2 * (29 - L) / 18) * d i + (2 * (29 / 5 + (29 - L) / 18)) * topFiveTerm d i -
        (if i = 23 then (2 * (L - (29 - L) / 18)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h : i = 23
    · subst i
      simp only [topFiveTerm, c, ↓reduceIte]
      have h23 : ¬((23 : I24).val < 5) := by decide
      simp only [h23, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 23 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h, h₅, ↓reduceIte, mul_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - 29 / 5)]
    · nlinarith [sq_nonneg (d i + (29 - L) / 18)]
  have cost : ∑ i : I24, (c i) ^ 2 = 841 / 5 + L ^ 2 + (29 - L) ^ 2 / 18 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  nlinarith

/-- Spectral quadratic-center lemma for mixed-sign cliques (+, -) at (m, k) = (24, 5), D = 29:
    If d_0 ≥ P (29/5 ≤ P < 29), d_23 ≤ -L (29/19 ≤ L ≤ 29), and
    ∑ d_i^2 ≤ P^2 + (29 - P)^2/4 + L^2 + (29 - L)^2/18, then S5 d ≤ 29. -/
theorem mixed_sign_cliques_spectral_m24 (d : I24 → ℝ) (P L : ℝ)
    (hP_lo : 29 / 5 ≤ P) (hP_hi : P < 29)
    (hL_lo : 29 / 19 ≤ L) (hL_hi : L ≤ 29)
    (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ P ^ 2 + (29 - P) ^ 2 / 4 + L ^ 2 + (29 - L) ^ 2 / 18)
    (h0 : P ≤ d 0) (h23 : d 23 ≤ -L) :
    S5 d ≤ 29 := by
  let c : I24 → ℝ := fun i =>
    if i = 0 then P
    else if i = 23 then -L
    else if i.val < 5 then (29 - P) / 4
    else -(29 - L) / 18
  have point (i : I24) :
      -(2 * (29 - L) / 18) * d i + (2 * ((29 - P) / 4 + (29 - L) / 18)) * topFiveTerm d i +
        (if i = 0 then (2 * (P - (29 - P) / 4)) * d i else 0) -
        (if i = 23 then (2 * (L - (29 - L) / 18)) * d i else 0) -
        (c i) ^ 2 ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [topFiveTerm, c, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte]
      have h023 : (0 : I24) ≠ 23 := by decide
      simp only [h023, ↓reduceIte, sub_zero]
      nlinarith [sq_nonneg (d 0 - P)]
    by_cases h₂₂ : i = 23
    · subst i
      simp only [topFiveTerm, c, h₀, ↓reduceIte]
      have h23lt : ¬((23 : I24).val < 5) := by decide
      simp only [h23lt, ↓reduceIte, mul_zero, add_zero]
      nlinarith [sq_nonneg (d 23 + L)]
    by_cases h₅ : i.val < 5 <;> simp only [topFiveTerm, c, h₀, h₂₂, h₅, ↓reduceIte,
        mul_zero, add_zero, sub_zero]
    · nlinarith [sq_nonneg (d i - (29 - P) / 4)]
    · nlinarith [sq_nonneg (d i + (29 - L) / 18)]
  have cost : ∑ i : I24, (c i) ^ 2 = P ^ 2 + (29 - P) ^ 2 / 4 + L ^ 2 + (29 - L) ^ 2 / 18 := by
    simp only [c, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num
    ring
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  have h1 : 0 ≤ (P - (29 - P) / 4) * (d 0 - P) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (L - (29 - L) / 18) * (-L - d 23) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < (29 - P) / 4 + (29 - L) / 18 := by linarith
  unfold S5
  nlinarith

private abbrev V24 := EuclideanSpace ℝ I24
private noncomputable def rawSignedVec (C : Finset I24) (s : I24 → ℝ) : V24 :=
  ∑ i ∈ C, s i • EuclideanSpace.basisFun I24 ℝ i
private noncomputable def unitSignedVec (C : Finset I24) (s : I24 → ℝ) : V24 :=
  ‖rawSignedVec C s‖⁻¹ • rawSignedVec C s

/-- Signed clique block in arbitrary facet-orientation gauge `s : I24 → {±1}`:
    `A i j = σ * s i * s j` for distinct `i, j ∈ C` and `0` on the diagonal.
    Unlike an unsigned constant-sign block, this remains satisfiable even when a
    star `C` (`σ = +1`) and a coface `D` (`σ = -1`) overlap in 2 facets (`|C ∩ D| = 2`). -/
def SignedCliqueBlock (A : Matrix I24 I24 ℝ) (C : Finset I24) (σ : ℝ) (s : I24 → ℝ) : Prop :=
  (∀ i ∈ C, s i ^ 2 = 1) ∧ ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else σ * s i * s j

private theorem rawSignedVec_sq (C : Finset I24) (s : I24 → ℝ) (hs : ∀ i ∈ C, s i ^ 2 = 1) :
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

private theorem unitSignedVec_norm {C : Finset I24} {s : I24 → ℝ}
    (h : 0 < C.card) (hs : ∀ i ∈ C, s i ^ 2 = 1) : ‖unitSignedVec C s‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawSignedVec C s‖ ≠ 0 := by nlinarith [rawSignedVec_sq C s hs]
  simp [unitSignedVec, norm_smul, hn]

private theorem unitSignedVec_orthogonal {C D : Finset I24} {s t : I24 → ℝ} (h : Disjoint C D) :
    ⟪unitSignedVec C s, unitSignedVec D t⟫ = 0 := by
  suffices hh : ⟪rawSignedVec C s, rawSignedVec D t⟫ = 0 by
    simp [unitSignedVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawSignedVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
    have hne : j ≠ i := fun heq => Finset.disjoint_left.mp h hj (heq ▸ hi)
    simp [hne]))

private theorem unitSignedVec_ray {A : Matrix I24 I24 ℝ} {C : Finset I24} {σ : ℝ} {s : I24 → ℝ}
    (h : 0 < C.card) (block : SignedCliqueBlock A C σ s) :
    ⟪unitSignedVec C s, A.toEuclideanLin (unitSignedVec C s)⟫ = (C.card - 1 : ℝ) * σ := by
  have entry (i j : I24) :
      ⟪EuclideanSpace.basisFun I24 ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun I24 ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : I24) (hi : i ∈ C) : ∑ j ∈ C, s i * (s j * A i j) = (C.card - 1 : ℝ) * σ := by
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
    (dimV : Module.finrank ℝ V = 24) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 23 ≤ ⟪v, A v⟫ ∧ ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I24) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫ ^ 2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hA (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun v hv => ?_⟩
  · have term (i : I24) : d 23 * ⟪v, b i⟫ ^ 2 ≤ d i * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · have term (i : I24) : d i * ⟪v, b i⟫ ^ 2 ≤ d 0 * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · let w (i : I24) := ∑ j, ⟪v j, b i⟫ ^ 2
    have nonneg (i : I24) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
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
    have term (i : I24) :
        d i * w i ≤ d 1 * w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases h₀ : i = 0
      · subst i; simp; ring_nf; rfl
      · simp only [h₀, ↓reduceIte, add_zero]
        have h1 : (1 : I24) ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (sorted h1) (nonneg i)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    simp only [sum_add_distrib, ← mul_sum, total, sum_ite_eq', mem_univ, ite_true] at bound
    have h01 : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (sorted (by omega))
    nlinarith

/-- Separate positive single-clique Hermitian matrix closure at (m, k) = (24, 5), D = 29. -/
theorem single_pos_clique_matrix_closure_m24 {A : Matrix I24 I24 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I24} {h1 : ℕ} {s : I24 → ℝ} (hc : C.card = h1)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 24)
    (energy_pos : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (30 - h1 : ℝ) ^ 2 / 4 + 841 / 19)
    (cPosBlock : SignedCliqueBlock A C 1 s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V24 = 24)) ≤ 29 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V24 = 24 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I24) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V24 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V24 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  apply single_pos_clique_spectral_m24 d (h1 - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 24 := by exact_mod_cast hhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (29 - ((h1 : ℝ) - 1)) = (30 - (h1 : ℝ)) := by ring
    rw [this]
    exact energy_pos
  · exact h0

/-- Separate negative single-clique (coface) Hermitian matrix closure at (m, k) = (24, 5), D = 29. -/
theorem single_neg_clique_matrix_closure_m24 {A : Matrix I24 I24 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C : Finset I24} {q : ℕ} {s : I24 → ℝ} (hc : C.card = q)
    (qlo : 3 ≤ q) (qhi : q ≤ 24)
    (energy_neg : (A * A).trace ≤ 841 / 5 + ((q - 1 : ℝ)) ^ 2 + (30 - q : ℝ) ^ 2 / 18)
    (cNegBlock : SignedCliqueBlock A C (-1) s) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V24 = 24)) ≤ 29 := by
  classical
  have cPos : 0 < C.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V24 = 24 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I24) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V24 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V24 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h23 : d 23 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cNegBlock.1)).1
    rw [unitSignedVec_ray cPos cNegBlock, hc] at hb
    linarith
  apply neg_clique_spectral_closure_m24 d (q - 1)
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 24 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have : (29 - ((q : ℝ) - 1)) = (30 - (q : ℝ)) := by ring
    rw [this]
    exact energy_neg
  · exact h23

/-- Mixed-sign (H-star + Q-coface) Hermitian matrix closure at (m, k) = (24, 5), D = 29.
    Uses independent sign gauges `s` and `t`, so `C` and `D` need NOT be disjoint
    (valid even when `|C ∩ D| = 2`). -/
theorem mixed_sign_cliques_matrix_closure_m24 {A : Matrix I24 I24 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I24} {h1 q : ℕ} {s t : I24 → ℝ} (hc : C.card = h1) (hd : D.card = q)
    (hlo : 7 ≤ h1) (hhi : h1 ≤ 24) (qlo : 3 ≤ q) (qhi : q ≤ 24)
    (energy_pm : (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (30 - h1 : ℝ) ^ 2 / 4 +
      ((q - 1 : ℝ)) ^ 2 + (30 - q : ℝ) ^ 2 / 18)
    (cPosBlock : SignedCliqueBlock A C 1 s) (dNegBlock : SignedCliqueBlock A D (-1) t) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V24 = 24)) ≤ 29 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V24 = 24 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I24) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V24 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
    have ht : LinearMap.trace ℝ V24 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨hray1, _⟩ := rayleigh_bounds_from_operator hA dimV
  have h0 : (h1 - 1 : ℝ) ≤ d 0 := by
    have hb := (hray1 (unitSignedVec C s) (unitSignedVec_norm cPos cPosBlock.1)).2
    rw [unitSignedVec_ray cPos cPosBlock, hc, mul_one] at hb
    exact hb
  have h23 : d 23 ≤ -(q - 1 : ℝ) := by
    have hb := (hray1 (unitSignedVec D t) (unitSignedVec_norm dPos dNegBlock.1)).1
    rw [unitSignedVec_ray dPos dNegBlock, hd] at hb
    linarith
  apply mixed_sign_cliques_spectral_m24 d (h1 - 1) (q - 1)
  · have : (7 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hlo
    linarith
  · have : (h1 : ℝ) ≤ 24 := by exact_mod_cast hhi
    linarith
  · have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast qlo
    linarith
  · have : (q : ℝ) ≤ 24 := by exact_mod_cast qhi
    linarith
  · exact traceZero
  · rw [traceSq]
    have h30a : (29 - ((h1 : ℝ) - 1)) = (30 - (h1 : ℝ)) := by ring
    have h30b : (29 - ((q : ℝ) - 1)) = (30 - (q : ℝ)) := by ring
    rw [h30a, h30b]
    exact energy_pm
  · exact h0
  · exact h23

/-- Branch-guarded asymmetric two-clique Hermitian matrix closure at (m, k) = (24, 5), D = 29:
    Each energy hypothesis is guarded by its corresponding sign branch, with general
    sign-gauge orientations `s, t`. -/
theorem two_cliques_matrix_closure_m24 {A : Matrix I24 I24 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0)
    {C D : Finset I24} (disjoint : Disjoint C D)
    {h1 h2 : ℕ} (hc : C.card = h1) (hd : D.card = h2)
    (hle : h2 ≤ h1) (h1lo : 7 ≤ h1) (h2lo : 3 ≤ h2)
    (hbind : 34 ≤ h1 + 4 * h2) (hsum_hi : h1 + h2 ≤ 24)
    (energy_pp : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D 1 t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + ((h2 - 1 : ℝ)) ^ 2 +
        (31 - h1 - h2 : ℝ) ^ 2 / 3 + 841 / 19)
    (energy_pm : (∃ s, SignedCliqueBlock A C 1 s) → (∃ t, SignedCliqueBlock A D (-1) t) →
      (A * A).trace ≤ ((h1 - 1 : ℝ)) ^ 2 + (30 - h1 : ℝ) ^ 2 / 4 +
        ((h2 - 1 : ℝ)) ^ 2 + (30 - h2 : ℝ) ^ 2 / 18)
    (energy_neg : (∃ s, SignedCliqueBlock A C (-1) s) →
      (A * A).trace ≤ 841 / 5 + ((h1 - 1 : ℝ)) ^ 2 + (30 - h1 : ℝ) ^ 2 / 18)
    (cSign : (∃ s, SignedCliqueBlock A C 1 s) ∨ (∃ s, SignedCliqueBlock A C (-1) s))
    (dSign : (∃ t, SignedCliqueBlock A D 1 t) ∨ (∃ t, SignedCliqueBlock A D (-1) t)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V24 = 24)) ≤ 29 := by
  classical
  rcases cSign with hc1 | hcNeg
  · rcases dSign with hd1 | hdNeg
    · rcases hc1 with ⟨s, c⟩
      rcases hd1 with ⟨t, dd⟩
      have cPos : 0 < C.card := by omega
      have dPos : 0 < D.card := by omega
      let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
      let dimV : Module.finrank ℝ V24 = 24 := finrank_euclideanSpace_fin
      let b := hA.eigenvectorBasis dimV
      let d := hA.eigenvalues dimV
      have eig (i : I24) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
      have traceZero : ∑ i, d i = 0 := by
        have ht : LinearMap.trace ℝ V24 A.toEuclideanLin = 0 := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
          simp [Matrix.trace, diagonal]
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
        simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
      have traceSq : ∑ i, d i ^ 2 = (A * A).trace := by
        have ht : LinearMap.trace ℝ V24 (A.toEuclideanLin.comp A.toEuclideanLin) = (A * A).trace := by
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
      apply two_pos_cliques_asymm_spectral_m24 d (h1 - 1) (h2 - 1)
      · have : (h2 : ℝ) ≤ (h1 : ℝ) := by exact_mod_cast hle
        linarith
      · have : (34 : ℝ) ≤ (h1 : ℝ) + 4 * (h2 : ℝ) := by exact_mod_cast hbind
        linarith
      · have : (h1 : ℝ) + (h2 : ℝ) ≤ 24 := by exact_mod_cast hsum_hi
        linarith
      · exact traceZero
      · rw [traceSq]
        have : (29 - ((h1 : ℝ) - 1) - ((h2 : ℝ) - 1)) = (31 - (h1 : ℝ) - (h2 : ℝ)) := by ring
        rw [this]
        exact energy_pp ⟨s, c⟩ ⟨t, dd⟩
      · exact h0
      · exact h01
    · rcases hc1 with ⟨s, c⟩
      rcases hdNeg with ⟨t, dd⟩
      exact mixed_sign_cliques_matrix_closure_m24 symm diagonal hc hd h1lo (by omega) h2lo (by omega)
        (energy_pm ⟨s, c⟩ ⟨t, dd⟩) c dd
  · rcases hcNeg with ⟨s, c⟩
    exact single_neg_clique_matrix_closure_m24 symm diagonal hc (by omega) (by omega)
      (energy_neg ⟨s, c⟩) c

/-! ### Exact floors of the spectral energy bounds

Each entry is the greatest integer edge count allowed by the corresponding
quadratic-center inequality. The row for two positive blocks is used only
under the order and size hypotheses of the two-clique theorem. -/

def singlePosEdgeCap (h : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + (30 - (h : ℚ))^2 / 4 + 841 / 19) / 2⌋₊

def singleNegEdgeCap (h : ℕ) : ℕ :=
  ⌊(841 / 5 + ((h : ℚ) - 1)^2 + (30 - (h : ℚ))^2 / 18) / 2⌋₊

def mixedEdgeCap (h j : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + (30 - (h : ℚ))^2 / 4 + ((j : ℚ) - 1)^2 + (30 - (j : ℚ))^2 / 18) / 2⌋₊

def twoPosEdgeCap (h j : ℕ) : ℕ :=
  ⌊(((h : ℚ) - 1)^2 + ((j : ℚ) - 1)^2 + (31 - (h : ℚ) - (j : ℚ))^2 / 3 + 841 / 19) / 2⌋₊

theorem singlePosEdgeCap_iff (h e : ℕ) :
    e ≤ singlePosEdgeCap h ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + (30 - (h : ℝ))^2 / 4 + 841 / 19 := by
  unfold singlePosEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem singleNegEdgeCap_iff (h e : ℕ) :
    e ≤ singleNegEdgeCap h ↔ 2 * (e : ℝ) ≤ 841 / 5 + ((h : ℝ) - 1)^2 + (30 - (h : ℝ))^2 / 18 := by
  unfold singleNegEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem mixedEdgeCap_iff (h j e : ℕ) :
    e ≤ mixedEdgeCap h j ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + (30 - (h : ℝ))^2 / 4 + ((j : ℝ) - 1)^2 + (30 - (j : ℝ))^2 / 18 := by
  unfold mixedEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

theorem twoPosEdgeCap_iff (h j e : ℕ) :
    e ≤ twoPosEdgeCap h j ↔ 2 * (e : ℝ) ≤ ((h : ℝ) - 1)^2 + ((j : ℝ) - 1)^2 + (31 - (h : ℝ) - (j : ℝ))^2 / 3 + 841 / 19 := by
  unfold twoPosEdgeCap
  rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by norm_num)]
  rw [mul_comm (e : ℚ)]
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rfl

/-- Single-positive and single-negative edge caps for h = 7 through 17. -/
theorem single_clique_energy_thresholds_m24 :
    (List.range 11).map (fun i => singlePosEdgeCap (7 + i)) =
      [106, 107, 109, 112, 117, 123, 130, 138, 148, 159, 171] ∧
    (List.range 11).map (fun i => singleNegEdgeCap (7 + i)) =
      [116, 122, 128, 135, 144, 153, 164, 175, 188, 202, 216] := by decide +kernel

/-- Rows h = 7 through 13, with second clique size starting at 3. -/
theorem mixed_sign_energy_thresholds_m24 :
    (List.range 7).map (fun i =>
      let h := i + 7
      (List.range (h - 2)).map fun j => mixedEdgeCap h (j + 3)) =
      [[106, 107, 109, 112, 116],
       [107, 108, 110, 113, 117, 122],
       [109, 110, 112, 115, 119, 125, 131],
       [112, 113, 115, 119, 123, 128, 134, 142],
       [117, 118, 120, 123, 127, 133, 139, 146, 155],
       [123, 124, 126, 129, 133, 138, 145, 152, 161, 170],
       [130, 131, 133, 136, 140, 146, 152, 159, 168, 177, 188]] := by decide +kernel

/-- Rows h = 7 through 13, with second clique size starting at 3. -/
theorem two_cliques_energy_thresholds_m24 :
    (List.range 7).map (fun i =>
      let h := i + 7
      (List.range (min h (24 - h) - 2)).map fun j => twoPosEdgeCap h (j + 3)) =
      [[115, 111, 108, 106, 106],
       [115, 111, 108, 107, 107, 108],
       [116, 112, 110, 109, 109, 111, 114],
       [118, 115, 113, 112, 113, 115, 118, 123],
       [122, 119, 117, 117, 118, 120, 124, 129, 135],
       [127, 124, 123, 123, 124, 127, 131, 136, 143, 151],
       [133, 131, 130, 130, 132, 135, 139, 145, 152]] := by decide +kernel


/-! ## Dimension-independent high-clique certificates

Write `j` for the exterior clique number. For `h = 17` either sign closes
at 171 edges. For `h = 16` the two-clique estimate handles `j = 8` and the
single-clique estimate handles smaller `j`. For `h = 15` the corresponding
split occurs at `j = 7`. For `h = 14`, the two-clique energy inequalities
handle `7 ≤ j ≤ 9`; the Ky Fan and three-block estimates below handle the
two ends of the range. -/

/-- Energy inequalities for each sign of the maximal clique and each
    required sign of a disjoint exterior clique. -/
theorem high_clique_energy_thresholds_m24 :
    342 ≤ (841 / 5 : ℝ) + 16 ^ 2 + (29 - 16) ^ 2 / 18 ∧
    342 ≤ (16 : ℝ) ^ 2 + (29 - 16) ^ 2 / 4 + 841 / 19 ∧
    328 ≤ (841 / 5 : ℝ) + 15 ^ 2 + (29 - 15) ^ 2 / 18 ∧
    318 ≤ (15 : ℝ) ^ 2 + (29 - 15) ^ 2 / 4 + 841 / 19 ∧
    328 ≤ (15 : ℝ) ^ 2 + 7 ^ 2 + (29 - 15 - 7) ^ 2 / 3 + 841 / 19 ∧
    328 ≤ (15 : ℝ) ^ 2 + (29 - 15) ^ 2 / 4 + 7 ^ 2 + (29 - 7) ^ 2 / 18 ∧
    318 ≤ (841 / 5 : ℝ) + 14 ^ 2 + (29 - 14) ^ 2 / 18 ∧
    294 ≤ (14 : ℝ) ^ 2 + (29 - 14) ^ 2 / 4 + 841 / 19 ∧
    318 ≤ (14 : ℝ) ^ 2 + 8 ^ 2 + (29 - 14 - 8) ^ 2 / 3 + 841 / 19 ∧
    318 ≤ (14 : ℝ) ^ 2 + (29 - 14) ^ 2 / 4 + 8 ^ 2 + (29 - 8) ^ 2 / 18 ∧
    306 ≤ (14 : ℝ) ^ 2 + 7 ^ 2 + (29 - 14 - 7) ^ 2 / 3 + 841 / 19 ∧
    306 ≤ (14 : ℝ) ^ 2 + (29 - 14) ^ 2 / 4 + 7 ^ 2 + (29 - 7) ^ 2 / 18 ∧
    298 ≤ (14 : ℝ) ^ 2 + 6 ^ 2 + (29 - 14 - 6) ^ 2 / 3 + 841 / 19 ∧
    298 ≤ (14 : ℝ) ^ 2 + (29 - 14) ^ 2 / 4 + 6 ^ 2 + (29 - 6) ^ 2 / 18 ∧
    312 ≤ (841 / 5 : ℝ) + 13 ^ 2 + (29 - 13) ^ 2 / 18 ∧
    298 ≤ (13 : ℝ) ^ 2 + 8 ^ 2 + (29 - 13 - 8) ^ 2 / 3 + 841 / 19 ∧
    298 ≤ (13 : ℝ) ^ 2 + (29 - 13) ^ 2 / 4 + 8 ^ 2 + (29 - 8) ^ 2 / 18 ∧
    288 ≤ (13 : ℝ) ^ 2 + 7 ^ 2 + (29 - 13 - 7) ^ 2 / 3 + 841 / 19 ∧
    288 ≤ (13 : ℝ) ^ 2 + (29 - 13) ^ 2 / 4 + 7 ^ 2 + (29 - 7) ^ 2 / 18 ∧
    282 ≤ (13 : ℝ) ^ 2 + 6 ^ 2 + (29 - 13 - 6) ^ 2 / 3 + 841 / 19 ∧
    282 ≤ (13 : ℝ) ^ 2 + (29 - 13) ^ 2 / 4 + 6 ^ 2 + (29 - 6) ^ 2 / 18 := by
  norm_num

/-- Subcase h = 14, h2 = 10 (rem = 0, bipartite A_off with ≤ 20 edges):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 13 + 9 - 3 = 19 and S_5(A_off) ≤ √(5 * 20) = 10, sum ≤ 29. -/
theorem h14_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 20) :
    19 + s_off ≤ 29 := by
  nlinarith

lemma h14_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 14) / 3 + (2 * t2 + 13 * t1 / 14) / (11 / 2) + (2 * e_ext) / (4 * 3) ≤ 3911 / 462 := by
  linarith

lemma h14_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 13 - p0 + 3911 / 462 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 29 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (193 / 16 : ℝ) * (1 - p) := by linarith
  have hid :
      29 - (p * 13 - p0 + 3911 / 462 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 15 / 16) ^ 2 +
      (3 / 16) * (1 - p) ^ 2 + (193 / 16) * (1 - p) + 1205 / 14784 := by
    ring
  linarith

lemma h14_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-13) + p0 + 3911 / 462 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 29 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (229 / 16 : ℝ) * p := by linarith
  have hid :
      29 - (p * (-13) + p0 + 3911 / 462 + (5 / 2) * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 35 / 16) ^ 2 +
      (3 / 16) * p ^ 2 + (229 / 16) * p + 136109 / 14784 := by
    ring
  linarith

theorem h14_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 14)
    (hB : B_norm ^ 2 = 2 * t2 + 13 * t1 / 14)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 ≤ (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 13 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 29 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / (11 / 2) + (11 / 2) * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 (11 / 2) (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h14_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h14_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h14_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 14, h2 ≤ 6, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +13,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h14_t1_eq0_pos_exact_square (p0 : ℝ) :
    29 - (13 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h14_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 ≤ (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    13 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 29 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h14_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Removing a distinguished eigenvalue of magnitude 13 leaves 23 eigenvalues
    with squared centered norm at most 2430/23 when the edge count is at most 141. -/
theorem h14_eigenvector_centered_energy (d : Fin 23 → ℝ) (mu : ℝ)
    (hmu : mu = 13 ∨ mu = -13) (ht : ∑ i, d i = -mu)
    (he : (∑ i, d i ^ 2) + mu ^ 2 ≤ 2 * 141) :
    ∑ i, (d i + mu / 23) ^ 2 ≤ 2430 / 23 := by
  have hfun (i : Fin 23) :
      (d i + mu / 23) ^ 2 = d i ^ 2 + (2 * mu / 23) * d i + (mu / 23) ^ 2 := by ring
  simp_rw [hfun, sum_add_distrib, ← mul_sum, ht]
  rcases hmu with rfl | rfl <;> norm_num at he ⊢ <;> linarith

/-- If the distinguished eigenvector is omitted, its five selected
    complementary eigenvalues have sum at most 29. For a distinguished
    eigenvalue of -13 the branch including it also satisfies the target. -/
theorem h14_t1_eq0_other_branches_closed (d : Fin 23 → ℝ) (mu : ℝ)
    (hmu : mu = 13 ∨ mu = -13) (ht : ∑ i, d i = -mu)
    (he : (∑ i, d i ^ 2) + mu ^ 2 ≤ 2 * 141) (S : Finset (Fin 23)) :
    (S.card = 5 → ∑ i ∈ S, d i ≤ 29) ∧
    (mu = -13 → S.card = 4 → mu + ∑ i ∈ S, d i ≤ 29) := by
  have hcent := h14_eigenvector_centered_energy d mu hmu ht he
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun i => d i + mu / 23)
  simp only [one_mul, one_pow, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at hs
  have hsub : ∑ i ∈ S, (d i + mu / 23) ^ 2 ≤ ∑ i, (d i + mu / 23) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => sq_nonneg _)
  have hbudget := hsub.trans hcent
  constructor
  · intro hcard
    rw [hcard] at hs
    rcases hmu with rfl | rfl <;> norm_num at hs <;> nlinarith
  · intro hneg hcard
    rw [hcard, hneg] at hs
    rw [hneg] at hbudget ⊢
    norm_num at hs
    nlinarith

/-- With zero exterior signed row sums the signed indicator of the clique
    is an eigenvector of the full matrix. A fourteen-facet clique therefore
    gives the distinguished eigenvalue `13 * σ` used above. -/
theorem signed_clique_exact_eigenvector_m24 {A : Matrix I24 I24 ℝ}
    {C : Finset I24} {σ : ℝ} {s : I24 → ℝ} (nonempty : C.Nonempty)
    (hb : SignedCliqueBlock A C σ s)
    (exterior : ∀ i ∉ C, ∑ j ∈ C, A i j * s j = 0) :
    let v : I24 → ℝ := fun j => if j ∈ C then s j else 0
    v ≠ 0 ∧ A.mulVec v = ((C.card - 1 : ℝ) * σ) • v := by
  classical
  let v : I24 → ℝ := fun j => if j ∈ C then s j else 0
  change v ≠ 0 ∧ A.mulVec v = ((C.card - 1 : ℝ) * σ) • v
  constructor
  · obtain ⟨i, hi⟩ := nonempty
    intro hz
    have hz' : s i = 0 := by simpa [v, hi] using congrFun hz i
    have := hb.1 i hi
    simp [hz'] at this
  · funext i
    have hsum : A.mulVec v i = ∑ j ∈ C, A i j * s j := by
      change (∑ j, A i j * v j) = _
      calc
        _ = ∑ j ∈ C, A i j * v j :=
          (sum_subset (subset_univ C) (fun j _ hj => by simp [v, hj])).symm
        _ = _ := sum_congr rfl (fun j hj => by simp [v, hj])
    rw [hsum, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i ∈ C
    · simp only [v, hi, ite_true]
      calc
        _ = ∑ j ∈ C, (σ * s i - if i = j then σ * s i else 0) := by
          apply sum_congr rfl
          intro j hj
          rw [hb.2 i hi j hj]
          split
          · simp
          · simp only [sub_zero]
            calc
              _ = σ * s i * (s j ^ 2) := by ring
              _ = _ := by rw [hb.1 j hj, mul_one]
        _ = _ := by simp [sum_sub_distrib, hi]; ring
    · simp [exterior i hi, v, hi]

/-- Exact positive-positive and positive-negative edge ceilings for h = 14..17
    and exterior clique sizes j = 7..(24-h), in that order. -/
theorem high_clique_edge_floors_m24 :
    (List.range 4).map (fun i =>
      let h := i + 14
      (List.range (18 - h)).map fun t =>
        (twoPosEdgeCap h (t + 7), mixedEdgeCap h (t + 7))) =
      [[(141, 149), (144, 154), (149, 160), (155, 168)],
       [(151, 158), (155, 164), (160, 170)],
       [(163, 169), (167, 174)],
       [(176, 181)]] := by decide +kernel


section CoordinateGeometry

variable {α : Type*} [DecidableEq α]

/-- Connectedness of the single-exchange graph, in cut form. -/
def FacetConnected (F : Finset (Finset α)) : Prop :=
  ∀ G ⊆ F, G.Nonempty → G ≠ F →
    ∃ P ∈ G, ∃ B ∈ F, B ∉ G ∧ (P \ B).card ≤ 1 ∧ (B \ P).card ≤ 1

/-- The common vertices within a prescribed finite ambient vertex set. For a
    nonempty family, one may take any one of its facets as the ambient set. -/
def facetCore (V : Finset α) (G : Finset (Finset α)) : Finset α :=
  V.filter fun x => ∀ P ∈ G, x ∈ P

private theorem core_card_step {V : Finset α} {G : Finset (Finset α)} {P B : Finset α}
    (hP : P ∈ G) (hd : (P \ B).card ≤ 1) :
    (facetCore V G).card ≤ (facetCore V (insert B G)).card + 1 := by
  have sub : facetCore V G \ facetCore V (insert B G) ⊆ P \ B := by
    intro x hx
    simp only [mem_sdiff, facetCore, mem_filter, mem_insert, forall_eq_or_imp] at hx ⊢
    exact ⟨hx.1.2 P hP, fun h => hx.2 ⟨hx.1.1, h, hx.1.2⟩⟩
  have := card_le_card sub
  have := card_le_card_sdiff_add_card (s := facetCore V G) (t := facetCore V (insert B G))
  omega

private theorem support_card_step {G : Finset (Finset α)} {P B : Finset α}
    (hP : P ∈ G) (hd : (B \ P).card ≤ 1) :
    ((insert B G).biUnion id).card ≤ (G.biUnion id).card + 1 := by
  have sub : B \ G.biUnion id ⊆ B \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h =>
      (mem_sdiff.mp hx).2 <| mem_biUnion.mpr ⟨P, hP, h⟩⟩
  have := card_le_card sub
  rw [biUnion_insert]
  change (B ∪ G.biUnion id).card ≤ _
  have := card_sdiff_add_card B (G.biUnion id)
  omega

/-- Each outside attachment introduces at most one support vertex and removes
    at most one common vertex. The starting subfamily can be any nonempty
    subfamily of the connected ambient family. -/
theorem connected_facet_growth_m24 (V : Finset α) {F G : Finset (Finset α)}
    (hc : FacetConnected F) (hG : G ⊆ F) (hn : G.Nonempty) :
    (facetCore V G).card + G.card ≤ (facetCore V F).card + F.card ∧
    (F.biUnion id).card + G.card ≤ (G.biUnion id).card + F.card := by
  by_cases eq : G = F
  · subst G
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨P, hP, B, hB, hfresh, hcut, hjump⟩ := hc G hG hn eq
  have sub : insert B G ⊆ F := insert_subset hB hG
  have hcard := card_insert_of_notMem hfresh
  obtain ⟨ih₁, ih₂⟩ := connected_facet_growth_m24 V hc sub (insert_nonempty B G)
  have := core_card_step (V := V) hP hcut
  have := support_card_step hP hjump
  constructor <;> omega
termination_by F.card - G.card
decreasing_by
  have hbound := card_le_card sub
  omega

/-- If the starting family avoids an entire star over a ridge, adding all
    star members together costs at most two common vertices. The first
    reached member costs one and the remaining tips cost at most one. -/
theorem exterior_star_growth_m24 (V R : Finset α) {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (star : ∀ B ∈ C, R ⊆ B ∧ (B \ R).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) :
    (facetCore V G).card + G.card + C.card ≤ (facetCore V F).card + F.card + 2 := by
  have neq : G ≠ F := by
    obtain ⟨B, hB⟩ := hCn
    rintro rfl
    exact disjoint_left.mp hdis (hC hB) hB
  obtain ⟨P, hP, B, hB, hfresh, hcut, _⟩ := hc G hG hn neq
  by_cases hit : B ∈ C
  · have sub : G ∪ C ⊆ F := union_subset hG hC
    have ne : (G ∪ C).Nonempty := hn.mono subset_union_left
    have ih := (connected_facet_growth_m24 V hc sub ne).1
    have one := core_card_step (V := V) hP hcut
    have inc : facetCore V (insert B G) \ facetCore V (G ∪ C) ⊆ B \ R := by
      intro x hx
      obtain ⟨hx', hfail⟩ := mem_sdiff.mp hx
      obtain ⟨hV, hall⟩ := mem_filter.mp hx'
      exact mem_sdiff.mpr ⟨hall B (mem_insert_self ..), fun hR =>
        hfail <| mem_filter.mpr ⟨hV, fun T hT => (mem_union.mp hT).elim
          (fun h => hall T (mem_insert_of_mem h)) (fun h => (star T h).1 hR)⟩⟩
    have bound := card_le_card inc
    have tip := (star B hit).2
    have loss := card_le_card_sdiff_add_card
      (s := facetCore V (insert B G)) (t := facetCore V (G ∪ C))
    rw [card_union_of_disjoint hdis] at ih
    omega
  · have sub : insert B G ⊆ F := insert_subset hB hG
    have hd : Disjoint (insert B G) C := by simpa using And.intro hit hdis
    have ih := exterior_star_growth_m24 V R hc hC hCn star sub (insert_nonempty B G) hd
    have one := core_card_step (V := V) hP hcut
    rw [card_insert_of_notMem hfresh] at ih
    omega
termination_by F.card - G.card
decreasing_by
  have hbound := card_le_card sub
  rw [card_insert_of_notMem hfresh] at hbound ⊢
  omega

/-- The full-family coordinate offsets from the facet size, full support
    size, and empty intersection. -/
theorem full_family_cut_widths_m24 (V : Finset α) {K : ℕ} {F G : Finset (Finset α)}
    (hc : FacetConnected F) (hG : G ⊆ F) (hn : G.Nonempty) (hm : F.card = 24)
    (hK : 7 ≤ K) (hc9 : K + 9 ≤ (F.biUnion id).card) (cone : facetCore V F = ∅) :
    G.card - 17 ≤ K - (facetCore V G).card ∧
    G.card - 15 ≤ (G.biUnion id).card - K := by
  obtain ⟨h₁,h₂⟩ := connected_facet_growth_m24 V hc hG hn
  rw [cone, card_empty] at h₁
  omega

/-- The exterior widths, in the exact natural-subtraction convention of
    `allCutsGen`, with a positive star sharing ridge `R`. -/
theorem exterior_cut_widths_m24 (V R : Finset α) {K : ℕ} {C F G : Finset (Finset α)}
    (hc : FacetConnected F) (hC : C ⊆ F) (hCn : C.Nonempty)
    (star : ∀ B ∈ C, R ⊆ B ∧ (B \ R).card ≤ 1)
    (hG : G ⊆ F) (hn : G.Nonempty) (hdis : Disjoint G C) (hm : F.card = 24)
    (hK : 7 ≤ K) (hc9 : K + 9 ≤ (F.biUnion id).card) (cone : facetCore V F = ∅) :
    G.card - (19 - C.card) ≤ K - (facetCore V G).card ∧
    G.card - 15 ≤ (G.biUnion id).card - K := by
  have h₁ := exterior_star_growth_m24 V R hc hC hCn star hG hn hdis
  have h₂ := (connected_facet_growth_m24 V hc hG hn).2
  rw [cone, card_empty] at h₁
  omega

end CoordinateGeometry


/-! ## Uniform row partitions and coordinate cuts

For a connected subfamily of size `k`, put `a = K - |⋂G|` and
`b = |⋃G| - K`, where `K = r+1`. Starting from the connected
subfamily, successively attach adjacent facets until reaching the full family.
Each addition loses at most one vertex of the intersection and introduces at
most one new vertex into the union. Since the full intersection is empty and
the full support has at least `K+9` vertices, this gives
`a ≥ 7-(24-k) = k-17` and `b ≥ 9-(24-k) = k-15`.

If the subfamily avoids an entire positive star of size `h`, grow along a
shortest path to that star. Attach its first facet, then all other members
before finishing the extension. The first attachment costs at most one
intersection vertex. All subsequent star members together cost at most one
more, since they contain the ridge of the first facet. Thus the loss is at most
`24-k-h+2`, and the exterior offsets are `A=19-h, B=15`.
-/

theorem coordinate_cut_offsets_m24 (k h K c a b : ℕ)
    (hK : 7 ≤ K) (hc : 9 ≤ c) (hb : c + k ≤ b + 24) :
    (K + k ≤ a + 24 → k ≤ a + 17 ∧ k ≤ b + 15) ∧
    (K + k + h ≤ a + 26 → k + h ≤ a + 19 ∧ k ≤ b + 15) := by
  omega

/-- Repeated-pair column-surplus bounds for 3 ≤ q ≤ 13:
    2*(p*d + C(p,2)) ≤ 4*p + (q-2)*(p-1) and ≤ 4*p + (q-3)*p for all 1 ≤ p ≤ q, d ≤ min(2, q-p). -/
theorem repeated_pair_surplus_bounds_m24 :
    (List.range 11).all (fun i =>
      let q := i + 3
      (List.range q).all fun k =>
        let p := k + 1
        (List.range (min 2 (q - p) + 1)).all fun d =>
          decide (2 * (p * d + p * (p - 1) / 2) ≤ 4 * p + (q - 2) * (p - 1)) &&
          decide (2 * (p * d + p * (p - 1) / 2) ≤ 4 * p + (q - 3) * p)) = true := by
  apply Classical.byContradiction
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
  #[0, 0, 56, 63, 72, 75, 72, 71, 72, 80, 80, 82, 86, 92, 100, 110, 122, 136],
  #[0, 0, 61, 69, 78, 83, 80, 78, 78, 84, 89, 90, 93, 98, 105, 114, 125, 138, 153]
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
  #[0, 0, 56, 63, 72, 75, 75, 75, 75, 80, 80, 82, 86, 92, 100, 110, 122, 136],
  #[0, 0, 61, 69, 78, 83, 83, 83, 83, 84, 89, 90, 93, 98, 105, 114, 125, 138, 153]
]

private def uSmall (n j : ℕ) : ℕ := (uTableSmall[n]?.getD #[])[j]?.getD 0
private def wSmall (n j : ℕ) : ℕ := (wTableSmall[n]?.getD #[])[min n j]?.getD 0

/-- Kernel verification that `uTableSmall` and `wTableSmall` match `U_sharp` / `W_sharp` on n ≤ 18. -/
theorem small_tables_match_U_W :
    (List.range 19).all (fun n => (List.range (n + 1)).all fun j =>
      uSmall n j == U_sharp n j && wSmall n j == W_sharp n j) = true := by
  apply Classical.byContradiction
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

private def ext7q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 65, 70]
private def ext7q4 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 63, 67]
private def ext7q3 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 21, 23, 26, 30, 35, 41, 48, 54, 60, 62, 65]
private def ext6q5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 75]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem exterior_cut_caps_m24 :
    allCutsGen 17 7 5 12 15 ext7q5 = true ∧ ext7q5[17]! = 70 ∧
    allCutsGen 17 7 4 12 15 ext7q4 = true ∧ ext7q4[17]! = 67 ∧
    allCutsGen 17 7 3 12 15 ext7q3 = true ∧ ext7q3[17]! = 65 ∧
    allCutsGen 18 6 5 13 15 ext6q5 = true ∧ ext6q5[18]! = 75 := by
  apply Classical.byContradiction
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
private def rowOptionsM24 (s h j : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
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

/-- Base bound for the shallow-row sizes and the deep facets. -/
def rowBaseValueM24 (core h q j z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let l := rows.length
  let s := rows.getD 0 0
  let t := rows.getD 1 0
  let u := core - l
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

/-- For exact deep clique number `d≥3`, select a maximum deep clique.
    A triple of its facets identifies the single star or coface containing it.
    A vertex outside that star or coface touches at most two members by the
    single-exchange rule (with complements for a coface). All full extenders
    form a clique with the original members. Thus at most `j-d` shallow
    facets can exceed two contacts. The other `z-d` deep facets have the usual
    two-row allowance, with at most `z-u` eligible for two rows.

    If `d>q`, this clique is a star. Start with the main star and every
    shallow row, append adjacent deep facets until reaching the deep star,
    then append its remaining facets consecutively. Each addition loses at
    most one previously common core vertex. The entire deep star costs at
    most two, since all members after the first contain its ridge. Thus the
    number `u` of needed new omissions satisfies `u ≤ z-d+2`. -/
private def deepCliqueBound (q j z a u p1 p2 hits : ℕ) : ℕ :=
  (List.range (min j z)).foldl (fun best idx =>
    let d := idx + 1
    if d > q && d > z + 2 - u then best
    else
      let cliqueHits := 2 * a + (d - 2) * min a (j - d)
      let otherHits := (z - d) * p1 + min (z - d) (z - u) * p2
      let upper := if d < 3 then hits else min hits (cliqueHits + otherHits)
      max best (uSmall z d + upper)) 0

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
    fixed + min (min (hits + deepInternal) ordered)
      (deepCliqueBound q j z a u p1 p2 hits) ≤ cap
  | r :: rs =>
    (rowOptionsM24 r h j).all fun opt =>
      let np1 := max p1 opt.2.2.2
      let np2 := if opt.2.2.2 ≥ p1 then p1 else max p2 opt.2.2.2
      checkRowCombos h q j z a s t u matches_ surplusCap cap rs
        (ints + opt.1) (loss + opt.2.1) (tris + opt.2.2.1) np1 np2

/-- Enumerate the exact exterior clique number, the number of deep facets,
    and every integer partition of the shallow row sizes. In the original
    orientation at least six core labels must eventually be omitted. The
    complementary family has core size at least eight. The starting star
    and rows already omit precisely the row labels, so `u=core-l` in
    natural subtraction and `l+z≥core`.

    For `j>q` the exterior clique is a star; let `R` be its ridge and `S`
    the main ridge. The ridges differ since all facets over `S` are in the
    main star. When `|S∖R|=1`, every member belongs to a single shallow row.
    When `|S∖R|=2`, the `g≤2` shallow members omit distinct elements of this
    pair. At most `2-g` pair elements still require omission; the
    `z-(j-g)` deep facets outside the exterior star each introduce at most
    one new omission in a connected ordering, giving `u≤z-j+2`.
    At larger ridge distance the entire star is deep and the connected
    ordering in `deepCliqueBound` again gives `u≤z-j+2`. -/
def checkStageM24 (core h q limit extCap cap : ℕ) : Bool :=
  (List.range limit).all fun i =>
    let j := i + 1
    (List.range (25 - h)).all fun z =>
      let a := 24 - h - z
      let ext := h * (h - 1) / 2 + 2 * a + min (uSmall (24 - h) j) extCap
      ext ≤ cap ||
        (partitions a a).all fun rows =>
          let l := rows.length
          if l + z < core then true
          else
            let s := rows.getD 0 0
            let t := rows.getD 1 0
            let u := core - l
            let maxStarExt := max s (if z == 0 then 0 else z + 2 - u)
            if j > q && j > maxStarExt then true
            else if rowBaseValueM24 core h q j z rows ≤ cap then true
            else
              let matches_ := (rows.zipIdx).foldl (fun acc p => acc + p.1 * p.2) 0
              let surplusCap := min matches_ (min ((q - 2) * (a - s) / 2) ((q - 3) * a / 2))
              checkRowCombos h q j z a s t u matches_ surplusCap cap rows 0 0 0 0 0

/-- Each row records a coface cap, exterior clique cap, exterior edge bound,
    and resulting total edge bound. The unrestricted exterior bound 999 exceeds
    the total number of pairs of facets. -/
private def middleStages : ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 7 => [(7, 7, 999, 115), (6, 7, 999, 112), (5, 7, 70, 109), (4, 7, 67, 107), (3, 7, 65, 102)]
  | 8 => [(8, 8, 999, 117), (6, 8, 999, 113), (5, 8, 999, 110), (4, 8, 999, 108), (3, 7, 999, 107)]
  | 9 => [(9, 9, 999, 119), (6, 9, 999, 114), (5, 8, 999, 111), (4, 7, 999, 108)]
  | 10 => [(8, 10, 999, 124), (7, 10, 999, 121), (6, 9, 999, 119), (5, 9, 999, 116), (5, 8, 999, 113), (3, 6, 999, 109)]
  | 11 => [(8, 10, 999, 124), (6, 8, 999, 119), (4, 7, 999, 113)]
  | 12 => [(9, 11, 999, 128), (5, 8, 999, 119)]
  | 13 => [(9, 11, 999, 134), (5, 7, 999, 123)]
  | _ => []

private def verifyMiddleStages (h : ℕ) : Bool :=
  (middleStages h).all fun (q, j, ext, e) => checkStageM24 6 h q j ext e

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h13 : verifyMiddleStages 13 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h12 : verifyMiddleStages 12 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h11 : verifyMiddleStages 11 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h10 : verifyMiddleStages 10 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h9 : verifyMiddleStages 9 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h8 : verifyMiddleStages 8 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h7 : verifyMiddleStages 7 = true := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bootstrap_closure_h6 :
    checkStageM24 8 6 6 6 999 114 = true ∧
    checkStageM24 6 6 5 6 75 110 = true := by
  apply Classical.byContradiction
  decide


/-! ## Exhaustion of the clique-size and sign branches

For a positive main star, fix the actual coface size and the actual exterior
clique number. Every row whose two caps dominate these sizes applies. Taking
their minimum avoids any dependence on the order of the bootstrap steps.
The co-star check uses only the unrestricted first row and the recurrence.
For the first row in the complementary orientation, the ridge has size
at least eight, hence also at least six. -/

private def middleEdgeBound (h q j : ℕ) : ℕ :=
  (middleStages h).foldl (fun bound (qMax, jMax, _, cap) =>
    if q ≤ qMax ∧ j ≤ jMax then min bound cap else bound) (U_sharp 24 h)

private def twoBlockTest (h j e : ℕ) : Bool :=
  3 ≤ j && 34 ≤ h + 4 * j &&
    e ≤ twoPosEdgeCap h j && e ≤ mixedEdgeCap h j

/-- Test both signs of a maximum clique. In the positive branch the second
    clique may be positive or negative. A coface counted by q may overlap C. -/
theorem middle_sign_branches_m24 :
    (List.range 7).all (fun i =>
      let h := i + 7
      let jMax := min h (24 - h)
      middleEdgeBound h h jMax ≤ singleNegEdgeCap h &&
      (List.range (h + 1)).all fun q =>
        (List.range jMax).all fun t =>
          let j := t + 1
          let e := middleEdgeBound h q j
          e ≤ singlePosEdgeCap h ||
          (3 ≤ q && (e ≤ mixedEdgeCap h q || e ≤ singleNegEdgeCap q)) ||
          twoBlockTest h j e) = true := by
  decide +kernel

/-- At high h the sign branches reduce to single- and two-clique energy
    inequalities, or to one of the two special h = 14 certificates. -/
theorem high_sign_branches_m24 :
    (List.range 4).all (fun i =>
      let h := i + 14
      let t := 24 - h
      (List.range t).all fun x =>
        let j := x + 1
        let u := U_sharp t j
        let e := min (U_sharp 24 h) (h * (h - 1) / 2 + 2 * t + u)
        e ≤ singleNegEdgeCap h &&
          (e ≤ singlePosEdgeCap h || twoBlockTest h j e ||
           (h == 14 && (j == 10 || (j ≤ 6 && u ≤ 30 && e ≤ 141))))) = true := by
  decide +kernel


/-! ## Small cliques and wedge-refined coordinate cuts -/

private def c6H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 66, 73, 80, 86, 92, 98, 104, 109, 115]

private def c5H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 72, 80, 86, 91, 97, 102, 108, 113]

private def c4H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 89, 93, 98, 104, 109]

private def c3H6 : Array ℕ := #[0, 0, 1, 3, 6, 10, 15, 17, 20, 24, 30, 35, 41, 46, 52, 60, 65, 71, 78, 86, 88, 91, 95, 100, 106]

private def c5H5 : Array ℕ := #[0, 0, 1, 3, 6, 10, 12, 15, 19, 24, 30, 34, 39, 45, 52, 60, 64, 69, 75, 82, 90, 94, 99, 105, 109]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Wedge-refined strong induction uses the bounds on the active ranks
    `a ≥ n - 17` and `b ≥ n - 15` at every subfamily size. -/
theorem h6_coord_cut_caps_m24 :
    allCutsGen 24 6 6 17 15 c6H6 = true ∧ c6H6[24]! = 115 ∧
    allCutsGen 24 6 5 17 15 c5H6 = true ∧ c5H6[24]! = 113 ∧
    allCutsGen 24 6 4 17 15 c4H6 = true ∧ c4H6[24]! = 109 ∧
    allCutsGen 24 6 3 17 15 c3H6 = true ∧ c3H6[24]! = 106 := by
  apply Classical.byContradiction
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The symmetric clique cap five gives 109 edges by the same strong induction. -/
theorem coord_cut_bounds_m24 :
    allCutsGen 24 5 5 17 15 c5H5 = true ∧ c5H5[24]! = 109 := by
  apply Classical.byContradiction
  decide

/-- The clique-edge budget allows at most seven positive stars of size six. -/
theorem h6_coface_r6_bound_m24 (e r₆ : ℕ) (he : e ≤ 115) (edges : 15 * r₆ ≤ e) :
    r₆ ≤ 7 := by
  apply Classical.byContradiction
  omega

/-- Two marked ridges of an ambient coface cannot both lie in one exterior facet. -/
theorem coface_exterior_ridge_unique {α : Type*} [DecidableEq α] {r : ℕ}
    {C f x y : Finset α} (hf : f.card = r + 1) (hout : ¬ f ⊆ C)
    (hx : x.card = r) (hy : y.card = r)
    (hxC : x ⊆ C) (hyC : y ⊆ C) (hxf : x ⊆ f) (hyf : y ⊆ f) : x = y := by
  have hproper : f ∩ C ⊂ f := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.inter_subset_left, fun h => hout (h ▸ Finset.inter_subset_right)⟩
  have hlt := Finset.card_lt_card hproper
  have hxI : x = f ∩ C :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hxf hxC) (by omega)
  have hyI : y = f ∩ C :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter hyf hyC) (by omega)
  exact hxI.trans hyI.symm

/-- Count the exterior facets containing a marked six-star ridge. The four
    additional facets per ridge are disjoint across different coface edges. -/
theorem coface_marked_six_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked outside : Finset (Finset α))
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (exterior : ∀ f ∈ outside, f.card = r + 1 ∧ ¬ f ⊆ C)
    (degree : ∀ x ∈ marked, 4 ≤ (outside.filter (x ⊆ ·)).card) :
    4 * marked.card ≤ outside.card := by
  classical
  let hits (x : Finset α) := outside.filter (x ⊆ ·)
  have hd : (marked : Set (Finset α)).PairwiseDisjoint hits := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro f hfx hfy
    have ⟨hf, hxf⟩ := Finset.mem_filter.mp hfx
    have ⟨_, hyf⟩ := Finset.mem_filter.mp hfy
    exact hxy (coface_exterior_ridge_unique (exterior f hf).1 (exterior f hf).2
      (ridge x hx).1 (ridge y hy).1 (ridge x hx).2 (ridge y hy).2 hxf hyf)
  calc
    4 * marked.card = ∑ _x ∈ marked, 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ marked, (hits x).card := sum_le_sum degree
    _ = (marked.biUnion hits).card := (card_biUnion hd).symm
    _ ≤ outside.card := card_le_card (by
      intro f hf
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hf
      exact (mem_filter.mp hx).1)

/-- A coface indexed by its omitted vertices marks one distinct ridge per
    pair of facets: the ridge omits precisely that pair of vertices. -/
theorem coface_pair_ridges_card {α : Type*} [DecidableEq α] (C labels : Finset α)
    (hl : labels ⊆ C) :
    ((labels.powersetCard 2).image (C \ ·)).card = labels.card.choose 2 := by
  rw [card_image_of_injOn, card_powersetCard]
  intro x hx y hy hxy
  have hxC := (mem_powersetCard.mp hx).1.trans hl
  have hyC := (mem_powersetCard.mp hy).1.trans hl
  simpa only [Finset.sdiff_sdiff_eq_self hxC, Finset.sdiff_sdiff_eq_self hyC] using congrArg (C \ ·) hxy

/-- Full exterior incidence count for a uniform facet family. For each marked
    ridge of degree at least six, at most two of its facets belong to the
    coface. The remaining four lie outside and determine their ridge uniquely. -/
theorem coface_marked_six_family_budget {α : Type*} [DecidableEq α] (r : ℕ)
    (C : Finset α) (marked F : Finset (Finset α)) (hc : C.card = r + 2)
    (uniform : ∀ f ∈ F, f.card = r + 1)
    (ridge : ∀ x ∈ marked, x.card = r ∧ x ⊆ C)
    (degree : ∀ x ∈ marked, 6 ≤ (F.filter (x ⊆ ·)).card) :
    4 * marked.card ≤ F.card - (F.filter (· ⊆ C)).card := by
  classical
  let outside := F.filter (fun f => ¬ f ⊆ C)
  have ho : outside.card + (F.filter (· ⊆ C)).card = F.card := by
    simpa [outside, Nat.add_comm] using Finset.card_filter_add_card_filter_not (s := F) (· ⊆ C)
  have h := coface_marked_six_budget r C marked outside ridge (by
    intro f hf
    have ⟨hm, hn⟩ := mem_filter.mp hf
    exact ⟨uniform f hm, hn⟩) (by
    intro x hx
    have ⟨hr, hC⟩ := ridge x hx
    let containing := F.filter (x ⊆ ·)
    have hpart := Finset.card_filter_add_card_filter_not (s := containing) (· ⊆ C)
    have hext : (containing.filter (fun f => ¬ f ⊆ C)) = outside.filter (x ⊆ ·) := by
      ext f
      simp [containing, outside, and_left_comm, and_comm]
    have hs : containing.filter (· ⊆ C) ⊆ (C.powersetCard (r+1)).filter (x ⊆ ·) := by
      intro f hf
      obtain ⟨hf, hfC⟩ := mem_filter.mp hf
      obtain ⟨hf, hxf⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hfC, uniform f hf⟩, hxf⟩
    have hb := card_le_card hs
    rw [card_filter_powersetCard_subset x C _ hC (by omega), hc, hr] at hb
    simp at hb
    rw [hext] at hpart
    have hd : 6 ≤ containing.card := degree x hx
    omega)
  omega

/-- Each pair of facets in a maximal coface determines a different positive
    ridge. A facet outside its defining vertex set contains at most one such
    ridge: two different ridges of size `r` have union of size at least `r+1`.
    Each marked ridge supporting a six-star uses four exterior facets. -/
theorem h6_five_coface_ridge_count_m24 (other markedSix : ℕ)
    (ridgeCount : 10 ≤ other + markedSix) (exterior : 4 * markedSix ≤ 24 - 5) :
    6 ≤ other := by
  apply Classical.byContradiction
  omega

/-- Exact ridge-star triangle budgets for coface sizes six, five, and four.
    For size six the 15 coface edges determine distinct ridges.
    For size five at least six marked ridges have star size below six. -/
theorem h6_positive_triangle_caps_m24 (e r₂ r₃ r₄ r₅ r₆ : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) :
    (e ≤ 115 → 15 ≤ r₂ + r₃ + r₄ + r₅ + r₆ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 141) ∧
    (e ≤ 113 → 6 ≤ r₂ + r₃ + r₄ + r₅ → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 141) ∧
    (e ≤ 109 → r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ ≤ 141) := by
  refine ⟨fun he hc => ?_, fun he hc => ?_, fun he => ?_⟩ <;>
    have hr₆ := h6_coface_r6_bound_m24 e r₆ (by omega) (by omega) <;>
    have hr₅ : r₅ ≤ 11 := by omega
  all_goals interval_cases r₆ <;> interval_cases r₅ <;> omega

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
    (hM : 0 ≤ M) (hM_hi : M ≤ 87 / 5)
    (small : (∑ i, (f i - 29 / 5) ^ 2) < M ^ 2) :
    n * (29 / 5 : ℝ) ^ 3 + 3 * (29 / 5 : ℝ) ^ 2 * ((∑ i, f i) - n * (29 / 5)) ≤
      ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (29 / 5 : ℝ) ^ 3 + 3 * (29 / 5 : ℝ) ^ 2 * (f i - 29 / 5) ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (29 / 5) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - 29 / 5))
        (show 0 ≤ (f i - 29 / 5) + 87 / 5 by linarith)])
  simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem cube_lower_bound_bot_gen {n : ℕ} (f : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (small : (∑ i, (f i - (-(29 / 19))) ^ 2) < M ^ 2) :
    n * (-(29 / 19) : ℝ) ^ 3 + 3 * (-(29 / 19) : ℝ) ^ 2 * ((∑ i, f i) - n * (-(29 / 19))) -
      (87 / 19 + M) * (∑ i, (f i - (-(29 / 19))) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show (-(29 / 19) : ℝ) ^ 3 + 3 * (-(29 / 19) : ℝ) ^ 2 * (f i - (-(29 / 19))) -
        (87 / 19 + M) * (f i - (-(29 / 19))) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near_bound_gen f (-(29 / 19)) M i hM small
      nlinarith only [mul_nonneg (sq_nonneg (f i - (-(29 / 19))))
        (show 0 ≤ (f i - (-(29 / 19))) + 3 * (-(29 / 19)) + (87 / 19 + M) by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

private theorem matrix_moment {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : I24, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)) ^ k := by
  let e : Fin (Fintype.card I24) ≃ I24 := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ k := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ k := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ k)
    _ = _ := ((finCongr (Fintype.card_fin 24).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ k)).symm

private theorem split_matrix_moment {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 19)) ^ k) + ∑ i : Fin 19, (f (i.natAdd 5)) ^ k :=
  (matrix_moment hA k).trans (Fin.sum_univ_add (fun i : Fin (5 + 19) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)) ^ k))

/-- With stars of size at most five, 118 edges support at most 114 positive triangles. -/
theorem h345_positive_triangle_cap_m24 (e r₂ r₃ r₄ r₅ : ℕ)
    (he : e ≤ 118) (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 114 := by
  apply Classical.byContradiction
  intro counterexample
  have hr₅ : r₅ ≤ 11 := by omega
  interval_cases r₅ <;> omega

private theorem third_moment_core_m24 (top : Fin 5 → ℝ) (bot : Fin 19 → ℝ)
    (e : ℕ) (M tr3Cap : ℝ) (hM : 0 ≤ M) (hM_hi : M ≤ 87 / 5)
    (hV : (2 * (e : ℝ) - 20184 / 95) < M ^ 2)
    (hgap : tr3Cap ≤ 8194704 / 9025 - (87 / 19 + M) * (2 * (e : ℝ) - 20184 / 95))
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) ≤ tr3Cap) :
    (∑ i, top i) ≤ 29 := by
  by_contra! hi
  have ea := expand2 top (29 / 5)
  have eb := expand2 bot (-(29 / 19))
  have qa : 0 ≤ ∑ i, (top i - 29 / 5) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - (-(29 / 19))) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have budget : (∑ i, (top i - 29 / 5) ^ 2) + (∑ i, (bot i - (-(29 / 19))) ^ 2) <
      2 * (e : ℝ) - 20184 / 95 := by
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound_top_gen top M hM hM_hi (by linarith)
  have cb := cube_lower_bound_bot_gen bot M hM (by linarith)
  have h14 : (0 : ℝ) ≤ 87 / 19 + M := by linarith
  have hmul : (87 / 19 + M) * (∑ i, (bot i - (-(29 / 19))) ^ 2) ≤
      (87 / 19 + M) * (2 * (e : ℝ) - 20184 / 95) :=
    mul_le_mul_of_nonneg_left (by linarith) h14
  norm_num at ca cb hmul ⊢
  linarith

/-- Third-moment bound for the 24-dimensional matrix with star size at most five. -/
theorem h345_third_moment_matrix_le118 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 118)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19))) ≤ 29 := by
  let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
  have he' : (e : ℝ) ≤ 118 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 114 := by
    exact_mod_cast h345_positive_triangle_cap_m24 e r₂ r₃ r₄ r₅ cap edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  apply third_moment_core_m24 (fun i => f (i.castAdd 19)) (fun i => f (i.natAdd 5))
    e (39 / 8) 684 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]; linarith

/-- The 6-coface supplies at least 20 negative triangles. -/
theorem h6_third_moment_matrix_q6_le115 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 115)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 20 ≤ negTri)
    (cofaceRidges : 15 ≤ r₂ + r₃ + r₄ + r₅ + r₆)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19))) ≤ 29 := by
  let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
  have he' : (e : ℝ) ≤ 115 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 141 := by
    exact_mod_cast (h6_positive_triangle_caps_m24 e r₂ r₃ r₄ r₅ r₆ edges).1 cap cofaceRidges
  have hn : (20 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m24 (fun i => f (i.castAdd 19)) (fun i => f (i.natAdd 5))
    e (17 / 4) 726 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The 5-coface supplies at least 10 negative triangles. -/
theorem h6_third_moment_matrix_q5_le113 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 113)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 10 ≤ negTri)
    (markedSix : ℕ) (cofaceRidges : 10 ≤ r₂ + r₃ + r₄ + r₅ + markedSix)
    (exterior : 4 * markedSix ≤ 24 - 5)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19))) ≤ 29 := by
  let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
  have he' : (e : ℝ) ≤ 113 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 141 := by
    exact_mod_cast (h6_positive_triangle_caps_m24 e r₂ r₃ r₄ r₅ r₆ edges).2.1 cap
      (h6_five_coface_ridge_count_m24 _ markedSix cofaceRidges exterior)
  have hn : (10 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m24 (fun i => f (i.castAdd 19)) (fun i => f (i.natAdd 5))
    e (15 / 4) 786 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The 4-coface supplies at least 4 negative triangles. -/
theorem h6_third_moment_matrix_q4_le109 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ r₆ negTri : ℕ) (cap : e ≤ 109)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ + 15 * r₆ = e) (hcof_tri : 4 ≤ negTri)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19))) ≤ 29 := by
  let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
  have he' : (e : ℝ) ≤ 109 := by exact_mod_cast cap
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ + 20 * r₆ : ℕ) : ℝ) ≤ 141 := by
    exact_mod_cast (h6_positive_triangle_caps_m24 e r₂ r₃ r₄ r₅ r₆ edges).2.2 cap
  have hn : (4 : ℝ) ≤ negTri := by exact_mod_cast hcof_tri
  apply third_moment_core_m24 (fun i => f (i.castAdd 19)) (fun i => f (i.natAdd 5))
    e (5 / 2) 822 (by norm_num) (by norm_num) (by linarith) (by linarith)
  · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  · exact (split_matrix_moment hA 2).symm.trans tr₂
  · rw [← split_matrix_moment hA 3, tr₃]
    linarith

/-- The padded top-five sum used in the clique estimates agrees with the
    five eigenvalues used in the trace-moment estimates. -/
theorem matrix_top_five_eq_m24 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian) :
    S5 ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V24 = 24)) =
      ∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19)) := by
  simp only [S5, topFiveTerm, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num [Fin.val_succ]
  rfl

/-- Global variance on the full matrix spectrum, including the integer endpoint 106. -/
theorem global_variance_matrix_m24 {A : Matrix I24 I24 ℝ} (hA : A.IsHermitian)
    (e : ℕ) (he : e ≤ 106) (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm (i.castAdd 19))) ≤ 29 := by
  let f (i : I24) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 24).symm i)
  let top (i : Fin 5) := f (i.castAdd 19)
  let bot (i : Fin 19) := f (i.natAdd 5)
  have h₁ : (∑ i, top i) + (∑ i, bot i) = 0 := by
    simpa [top, bot, f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  have h₂ : (∑ i, top i ^ 2) + (∑ i, bot i ^ 2) = 2 * e :=
    (split_matrix_moment hA 2).symm.trans tr₂
  have qa := expand2 top (29 / 5)
  have qb := expand2 bot (-29 / 19)
  have ha : 0 ≤ ∑ i, (top i - 29 / 5) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ i, (bot i - (-29 / 19)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have he' : (e : ℝ) ≤ 106 := by exact_mod_cast he
  change (∑ i, top i) ≤ 29
  norm_num at qa qb hb
  linarith

end AlanLewM24K5

#print axioms AlanLewM24K5.U_sharp_24_values
#print axioms AlanLewM24K5.W_sharp_24_values
#print axioms AlanLewM24K5.W_sharp_critical_values
#print axioms AlanLewM24K5.global_variance_24_5
#print axioms AlanLewM24K5.global_variance_cutoff_m24
#print axioms AlanLewM24K5.phase2_closes_h_ge_18
#print axioms AlanLewM24K5.am_gm_quad
#print axioms AlanLewM24K5.am_gm_quarter
#print axioms AlanLewM24K5.single_pos_clique_spectral_m24
#print axioms AlanLewM24K5.two_pos_cliques_asymm_spectral_m24
#print axioms AlanLewM24K5.neg_clique_spectral_closure_m24
#print axioms AlanLewM24K5.mixed_sign_cliques_spectral_m24
#print axioms AlanLewM24K5.single_pos_clique_matrix_closure_m24
#print axioms AlanLewM24K5.single_neg_clique_matrix_closure_m24
#print axioms AlanLewM24K5.mixed_sign_cliques_matrix_closure_m24
#print axioms AlanLewM24K5.two_cliques_matrix_closure_m24
#print axioms AlanLewM24K5.singlePosEdgeCap_iff
#print axioms AlanLewM24K5.singleNegEdgeCap_iff
#print axioms AlanLewM24K5.mixedEdgeCap_iff
#print axioms AlanLewM24K5.twoPosEdgeCap_iff
#print axioms AlanLewM24K5.single_clique_energy_thresholds_m24
#print axioms AlanLewM24K5.mixed_sign_energy_thresholds_m24
#print axioms AlanLewM24K5.two_cliques_energy_thresholds_m24
#print axioms AlanLewM24K5.high_clique_energy_thresholds_m24
#print axioms AlanLewM24K5.h14_two_cliques_kyfan
#print axioms AlanLewM24K5.h14_t1_ge1_const_bound
#print axioms AlanLewM24K5.h14_t1_ge1_quad_cert_pos
#print axioms AlanLewM24K5.h14_t1_ge1_quad_cert_neg
#print axioms AlanLewM24K5.h14_t1_ge1_3block_closed
#print axioms AlanLewM24K5.h14_t1_eq0_pos_exact_square
#print axioms AlanLewM24K5.h14_t1_eq0_pos_p1_closed
#print axioms AlanLewM24K5.h14_eigenvector_centered_energy
#print axioms AlanLewM24K5.h14_t1_eq0_other_branches_closed
#print axioms AlanLewM24K5.signed_clique_exact_eigenvector_m24
#print axioms AlanLewM24K5.high_clique_edge_floors_m24
#print axioms AlanLewM24K5.connected_facet_growth_m24
#print axioms AlanLewM24K5.exterior_star_growth_m24
#print axioms AlanLewM24K5.full_family_cut_widths_m24
#print axioms AlanLewM24K5.exterior_cut_widths_m24
#print axioms AlanLewM24K5.coordinate_cut_offsets_m24
#print axioms AlanLewM24K5.repeated_pair_surplus_bounds_m24
#print axioms AlanLewM24K5.small_tables_match_U_W
#print axioms AlanLewM24K5.exterior_cut_caps_m24
#print axioms AlanLewM24K5.bootstrap_closure_h13
#print axioms AlanLewM24K5.bootstrap_closure_h12
#print axioms AlanLewM24K5.bootstrap_closure_h11
#print axioms AlanLewM24K5.bootstrap_closure_h10
#print axioms AlanLewM24K5.bootstrap_closure_h9
#print axioms AlanLewM24K5.bootstrap_closure_h8
#print axioms AlanLewM24K5.bootstrap_closure_h7
#print axioms AlanLewM24K5.bootstrap_closure_h6
#print axioms AlanLewM24K5.middle_sign_branches_m24
#print axioms AlanLewM24K5.high_sign_branches_m24
#print axioms AlanLewM24K5.h6_coord_cut_caps_m24
#print axioms AlanLewM24K5.coord_cut_bounds_m24
#print axioms AlanLewM24K5.h6_coface_r6_bound_m24
#print axioms AlanLewM24K5.coface_exterior_ridge_unique
#print axioms AlanLewM24K5.coface_marked_six_budget
#print axioms AlanLewM24K5.coface_pair_ridges_card
#print axioms AlanLewM24K5.coface_marked_six_family_budget
#print axioms AlanLewM24K5.h6_five_coface_ridge_count_m24
#print axioms AlanLewM24K5.h6_positive_triangle_caps_m24
#print axioms AlanLewM24K5.h345_positive_triangle_cap_m24
#print axioms AlanLewM24K5.h345_third_moment_matrix_le118
#print axioms AlanLewM24K5.h6_third_moment_matrix_q6_le115
#print axioms AlanLewM24K5.h6_third_moment_matrix_q5_le113
#print axioms AlanLewM24K5.h6_third_moment_matrix_q4_le109
#print axioms AlanLewM24K5.matrix_top_five_eq_m24
#print axioms AlanLewM24K5.global_variance_matrix_m24
