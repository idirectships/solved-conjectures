import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.IntervalCases

/-!
# Edge isoperimetry of the Boolean cube

Main results:
- The Harper–Bernstein–Hart edge-isoperimetric inequality
  `|A| * (n - log₂ |A|) ≤ |∂A|` for `A ⊆ {0, 1}ⁿ` (`edge_isoperimetric_inequality`).
- Exact attainment on every subcube (`edgeBoundary_subcube_eq_isoperimetric_bound`),
  including the balanced half-cubes (dictators), plus the `2 ^ (n - 1)` lower bound
  for all balanced sets (`edgeBoundary_balanced_ge`).
- Total-influence entropy lower bound `2 * μ(A) * log₂(1 / μ(A)) ≤ I[1_A]`
  (`totalInfluence_ge_entropy_bound`).

A boundary edge is oriented from `A` to `Aᶜ`, so each undirected cut edge is counted
exactly once. Counting these edges by their unique changing coordinate gives the slice
recurrence and the exact subcube count. Equality is verified for subcubes only; a full
characterization of equality cases is not formalized here.
-/

set_option relaxedAutoImplicit false

namespace HypercubeIsoperimetryCore

open Finset

abbrev Vertex (n : ℕ) := Fin n → Bool

/-- The graph of Hamming distance one (provided for reference; `edgeBoundary` is stated
directly via `hammingDist`). -/
def hypercube (n : ℕ) : SimpleGraph (Vertex n) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun x y h => (hammingDist_comm y x).trans h⟩
  loopless := ⟨by simp⟩

@[simp] theorem hypercube_adj_iff {n : ℕ} (x y : Vertex n) :
    (hypercube n).Adj x y ↔ hammingDist x y = 1 := Iff.rfl

/-- Oriented edge boundary: pairs `(x, y)` with `x ∈ A`, `y ∉ A`, and Hamming distance `1`.
Each undirected edge between `A` and `Aᶜ` is counted exactly once. -/
def edgeBoundary {n : ℕ} (A : Finset (Vertex n)) : Finset (Vertex n × Vertex n) :=
  (A ×ˢ Aᶜ).filter fun p => hammingDist p.1 p.2 = 1

def slice {n : ℕ} (A : Finset (Vertex (n + 1))) (b : Bool) : Finset (Vertex n) :=
  univ.filter fun x => Fin.cons b x ∈ A

@[simp] theorem mem_slice {n : ℕ} {A : Finset (Vertex (n + 1))} {b : Bool} {x : Vertex n} :
    x ∈ slice A b ↔ Fin.cons b x ∈ A := by simp [slice]

theorem card_eq_slice_add {n : ℕ} (A : Finset (Vertex (n + 1))) :
    A.card = (slice A false).card + (slice A true).card := by
  calc
    A.card = (univ.sigma (slice A)).card := by
      symm
      apply card_bij (fun p _ => Fin.cons p.1 p.2)
      · intro p hp
        exact mem_slice.mp (mem_sigma.mp hp).2
      · rintro ⟨b, x⟩ _ ⟨c, y⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.cons_inj.mp h
        rfl
      · intro x hx
        refine ⟨⟨x 0, Fin.tail x⟩, mem_sigma.mpr ⟨mem_univ _, mem_slice.mpr ?_⟩, ?_⟩
        · simpa only [Fin.cons_self_tail] using hx
        · exact Fin.cons_self_tail x
    _ = _ := by simp [card_sigma, add_comm]

/-- Toggle exactly the indicated bit. -/
private def flip {n : ℕ} (i : Fin n) (x : Vertex n) : Vertex n :=
  fun j => if j = i then !(x j) else x j

private theorem differs_flip_iff {n : ℕ} (x : Vertex n) (i j : Fin n) :
    x j ≠ flip i x j ↔ j = i := by
  by_cases h : j = i <;> simp [flip, h]

private theorem distance_one_iff {n : ℕ} (x y : Vertex n) :
    hammingDist x y = 1 ↔ ∃ i, flip i x = y := by
  simp only [hammingDist, card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hd (j : Fin n) : x j ≠ y j ↔ j = i := by
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
        (Finset.ext_iff.mp hi j)
    refine ⟨i, funext fun j => ?_⟩
    by_cases h : j = i
    · have hne := (hd j).mpr h
      simp only [flip, h, ↓reduceIte] at hne ⊢
      revert hne
      cases x i <;> cases y i <;> decide
    · simpa [flip, h] using not_ne_iff.mp (fun hne => h ((hd j).mp hne))
  · rintro ⟨i, rfl⟩
    exact ⟨i, by ext j; simp [differs_flip_iff]⟩

/-- The vertices that leave the set upon toggling a given coordinate. -/
private def exits {n : ℕ} (A : Finset (Vertex n)) (i : Fin n) : Finset (Vertex n) :=
  A.filter fun x => flip i x ∉ A

private theorem boundary_card_by_coordinate {n : ℕ} (A : Finset (Vertex n)) :
    (edgeBoundary A).card = ∑ i, (exits A i).card := by
  rw [← card_sigma]
  symm
  apply card_bij (fun p _ => (p.2, flip p.1 p.2))
  · rintro ⟨i, x⟩ hp
    obtain ⟨hx, hy⟩ := mem_filter.mp (mem_sigma.mp hp).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_compl.mpr hy⟩,
      (distance_one_iff _ _).mpr ⟨i, rfl⟩⟩
  · rintro ⟨i, x⟩ _ ⟨j, y⟩ _ h
    obtain ⟨rfl, hij⟩ := Prod.mk.inj h
    have hne := (differs_flip_iff x i i).mpr rfl
    rw [hij] at hne
    obtain rfl := (differs_flip_iff x j i).mp hne
    rfl
  · rintro ⟨x, y⟩ hp
    obtain ⟨hxy, hd⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hxy
    obtain ⟨i, rfl⟩ := (distance_one_iff x y).mp hd
    exact ⟨⟨i, x⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨hx, mem_compl.mp hy⟩⟩, rfl⟩

private theorem flip_cons_zero {n : ℕ} (b : Bool) (x : Vertex n) :
    flip 0 (Fin.cons b x) = Fin.cons (!b) x := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp [flip]

private theorem flip_cons_succ {n : ℕ} (b : Bool) (x : Vertex n) (i : Fin n) :
    flip i.succ (Fin.cons b x) = Fin.cons b (flip i x) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [flip, Ne.symm i.succ_ne_zero]

private theorem slice_exits_zero {n : ℕ} (A : Finset (Vertex (n + 1))) (b : Bool) :
    slice (exits A 0) b = slice A b \ slice A (!b) := by
  ext x
  simp [exits, flip_cons_zero]

private theorem slice_exits_succ {n : ℕ} (A : Finset (Vertex (n + 1))) (i : Fin n) (b : Bool) :
    slice (exits A i.succ) b = exits (slice A b) i := by
  ext x
  simp [exits, flip_cons_succ]

private theorem card_symmDiff {α : Type*} [DecidableEq α] (B C : Finset α) :
    (symmDiff B C).card = (B \ C).card + (C \ B).card :=
  card_union_of_disjoint disjoint_sdiff_sdiff

theorem edgeBoundary_card_split {n : ℕ} (A : Finset (Vertex (n + 1))) :
    (edgeBoundary A).card = (edgeBoundary (slice A false)).card +
      (edgeBoundary (slice A true)).card + (symmDiff (slice A false) (slice A true)).card := by
  simp only [boundary_card_by_coordinate, Fin.sum_univ_succ, card_symmDiff]
  rw [card_eq_slice_add (exits A 0)]
  simp only [slice_exits_zero, Bool.not_false, Bool.not_true]
  simp_rw [card_eq_slice_add (exits A (Fin.succ _)), slice_exits_succ]
  rw [sum_add_distrib]
  omega

theorem abs_sub_le_symmDiff_card {α : Type*} [DecidableEq α] (B C : Finset α) :
    |(B.card : ℝ) - (C.card : ℝ)| ≤ ((symmDiff B C).card : ℝ) := by
  rw [card_symmDiff, Nat.cast_add, abs_le]
  have h₁ : (B.card : ℝ) ≤ ((B \ C).card : ℝ) + C.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := B) (t := C))
  have h₂ : (C.card : ℝ) ≤ ((C \ B).card : ℝ) + B.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := C) (t := B))
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (B \ C).card,
    Nat.cast_nonneg (α := ℝ) (C \ B).card]

theorem edgeBoundary_card_split_ge {n : ℕ} (A : Finset (Vertex (n + 1))) :
    ((edgeBoundary (slice A false)).card : ℝ) + ((edgeBoundary (slice A true)).card : ℝ) +
      |((slice A false).card : ℝ) - ((slice A true).card : ℝ)| ≤ ((edgeBoundary A).card : ℝ) := by
  rw [edgeBoundary_card_split]
  push_cast
  exact add_le_add_right (abs_sub_le_symmDiff_card (slice A false) (slice A true)) _

/-! ## The entropy inequality and induction on dimension -/

/-- On the left half of the unit interval, binary entropy lies above the chord
joining its values at zero and one half. -/
private theorem binEntropy_chord {p : ℝ} (hp : 0 ≤ p) (hp' : 2 * p ≤ 1) :
    2 * p * Real.log 2 ≤ Real.binEntropy p := by
  have h := Real.strictConcave_binEntropy.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (2 : ℝ)⁻¹ ∈ Set.Icc 0 1 by norm_num)
    (sub_nonneg.mpr hp') (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hp)
    (by ring : 1 - 2 * p + 2 * p = 1)
  simpa only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add,
    Real.binEntropy_two_inv, show 2 * p * (2 : ℝ)⁻¹ = p by ring] using h

/-- Two-variable natural-log entropy step:
`a * log a + b * log b + 2 * a * log 2 ≤ (a + b) * log (a + b)` for `0 ≤ a ≤ b`, `b > 0`. -/
theorem two_variable_log {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    a * Real.log a + b * Real.log b + 2 * a * Real.log 2 ≤ (a + b) * Real.log (a + b) := by
  obtain rfl | ha := ha.eq_or_lt
  · simp
  have hs : 0 < a + b := by positivity
  have h := binEntropy_chord (div_nonneg ha.le hs.le)
    (show 2 * (a / (a + b)) ≤ 1 by rw [← mul_div_assoc, div_le_iff₀ hs]; linarith)
  rw [Real.binEntropy, show 1 - a / (a + b) = b / (a + b) by field_simp; ring,
    Real.log_inv, Real.log_inv, Real.log_div ha.ne' hs.ne', Real.log_div hb.ne' hs.ne'] at h
  field_simp [hs.ne'] at h
  linarith

/-- Base-2 form of `two_variable_log`:
`a * log₂ a + b * log₂ b + 2 * a ≤ (a + b) * log₂ (a + b)` for `0 ≤ a ≤ b`, `b > 0`. -/
theorem two_variable_logb {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * a ≤ (a + b) * Real.logb 2 (a + b) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Real.logb]
  field_simp
  linarith [two_variable_log ha hab hb]

/-- The symmetric numerical step also holds when both slices are empty. -/
theorem isoperimetric_step (n : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) * (n + 1 - Real.logb 2 (a + b)) ≤
      a * (n - Real.logb 2 a) + b * (n - Real.logb 2 b) + |a - b| := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab.le)]
    linarith [two_variable_logb ha hab.le (ha.trans_lt hab)]
  · obtain rfl | h := ha.eq_or_lt
    · simp
    · rw [sub_self, abs_zero]
      linarith [two_variable_logb h.le le_rfl h]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba.le), add_comm a b]
    linarith [two_variable_logb hb hba.le (hb.trans_lt hba)]

theorem edge_isoperimetric_inequality (n : ℕ) (A : Finset (Vertex n)) :
    (A.card : ℝ) * ((n : ℝ) - Real.logb 2 (A.card : ℝ)) ≤ ((edgeBoundary A).card : ℝ) := by
  induction n with
  | zero =>
    have hA : A.card ≤ 1 := by simpa [Vertex] using card_le_univ A
    interval_cases k : A.card <;> simp
  | succ n ih =>
    have hc : (A.card : ℝ) = ((slice A false).card : ℝ) + ((slice A true).card : ℝ) := by
      exact_mod_cast card_eq_slice_add A
    rw [hc, Nat.cast_succ]
    exact (isoperimetric_step n (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      ((add_le_add_left (add_le_add (ih _) (ih _)) _).trans (edgeBoundary_card_split_ge A))

theorem edge_isoperimetric_inequality_add (n : ℕ) (A : Finset (Vertex n)) :
    (n : ℝ) * (A.card : ℝ) ≤
      (A.card : ℝ) * Real.logb 2 (A.card : ℝ) + ((edgeBoundary A).card : ℝ) := by
  linarith [edge_isoperimetric_inequality n A]

/-! ## Subcubes attain equality -/

def subcube {n : ℕ} (S : Finset (Fin n)) (v : Vertex n) : Finset (Vertex n) :=
  univ.filter fun x => ∀ i ∈ S, x i = v i

@[simp] theorem mem_subcube {n : ℕ} {S : Finset (Fin n)} {v x : Vertex n} :
    x ∈ subcube S v ↔ ∀ i ∈ S, x i = v i := by simp [subcube]

theorem subcube_card {n : ℕ} (S : Finset (Fin n)) (v : Vertex n) :
    (subcube S v).card = 2 ^ (n - S.card) := by
  have hprod : subcube S v = Fintype.piFinset
      (fun i => if i ∈ S then {v i} else (univ : Finset Bool)) := by
    ext x
    simp only [mem_subcube, Fintype.mem_piFinset]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hprod, Fintype.card_piFinset]
  simp [apply_ite Finset.card, prod_ite, filter_notMem_eq_sdiff, card_sdiff_of_subset]

private theorem exits_subcube {n : ℕ} (S : Finset (Fin n)) (v : Vertex n) (i : Fin n) :
    exits (subcube S v) i = if i ∈ S then subcube S v else ∅ := by
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    ext x
    refine mem_filter.trans (and_iff_left_of_imp fun hx hflip => ?_)
    exact ((differs_flip_iff x i i).mpr rfl)
      (((mem_subcube.mp hx) i hi).trans ((mem_subcube.mp hflip) i hi).symm)
  · simp only [hi, ↓reduceIte]
    apply filter_eq_empty_iff.mpr
    intro x hx
    apply not_not_intro
    refine mem_subcube.mpr fun j hj => ?_
    simpa [flip, ne_of_mem_of_not_mem hj hi] using mem_subcube.mp hx j hj

theorem edgeBoundary_subcube_card {n : ℕ} (S : Finset (Fin n)) (v : Vertex n) :
    (edgeBoundary (subcube S v)).card = 2 ^ (n - S.card) * S.card := by
  rw [boundary_card_by_coordinate]
  simp [exits_subcube, apply_ite Finset.card, subcube_card, sum_ite_mem, mul_comm]

private theorem logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = (k : ℝ) := by
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

theorem edgeBoundary_subcube_eq_isoperimetric_bound {n : ℕ} (S : Finset (Fin n)) (v : Vertex n) :
    ((edgeBoundary (subcube S v)).card : ℝ) =
      ((subcube S v).card : ℝ) * ((n : ℝ) - Real.logb 2 ((subcube S v).card : ℝ)) := by
  rw [edgeBoundary_subcube_card, subcube_card]
  have hs : S.card ≤ n := by simpa using card_le_univ S
  push_cast
  rw [logb_two_pow, Nat.cast_sub hs]
  ring

def dictator {n : ℕ} (i : Fin n) : Finset (Vertex n) :=
  univ.filter fun x => x i = true

private theorem dictator_eq_subcube {n : ℕ} (i : Fin n) :
    dictator i = subcube {i} (fun _ => true) := by
  ext x
  simp [dictator]

theorem dictator_card {n : ℕ} (i : Fin n) :
    (dictator i).card = 2 ^ (n - 1) := by
  simp [dictator_eq_subcube, subcube_card]

theorem edgeBoundary_dictator_card {n : ℕ} (i : Fin n) :
    (edgeBoundary (dictator i)).card = 2 ^ (n - 1) := by
  simp [dictator_eq_subcube, edgeBoundary_subcube_card]

theorem edgeBoundary_balanced_ge {n : ℕ} (hn : 1 ≤ n) (A : Finset (Vertex n))
    (hA : A.card = 2 ^ (n - 1)) : 2 ^ (n - 1) ≤ (edgeBoundary A).card := by
  have h := edge_isoperimetric_inequality n A
  rw [hA, Nat.cast_pow, Nat.cast_ofNat, logb_two_pow, Nat.cast_sub hn, Nat.cast_one,
    sub_sub_cancel, mul_one] at h
  exact_mod_cast h

/-! ## Total influence under the uniform measure -/

/-- Uniform measure `|A| / 2ⁿ`. -/
noncomputable def density {n : ℕ} (A : Finset (Vertex n)) : ℝ :=
  (A.card : ℝ) / (2 : ℝ) ^ n

/-- Total influence `∑ᵢ Pr_x[1_A(x) ≠ 1_A(xⁱ)]` under the uniform measure.
The factor `2` counts both crossing directions of each oriented boundary edge. -/
noncomputable def totalInfluence {n : ℕ} (A : Finset (Vertex n)) : ℝ :=
  2 * ((edgeBoundary A).card : ℝ) / (2 : ℝ) ^ n

theorem totalInfluence_ge_entropy_bound {n : ℕ} (A : Finset (Vertex n)) (hA : A.Nonempty) :
    2 * density A * Real.logb 2 (1 / density A) ≤ totalInfluence A := by
  have hpos : 0 < (A.card : ℝ) := by exact_mod_cast card_pos.mpr hA
  rw [density, totalInfluence, one_div_div, Real.logb_div (by positivity) hpos.ne', logb_two_pow]
  grw [← edge_isoperimetric_inequality n A]
  exact le_of_eq (by ring)

private theorem two_mul_pow_pred {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) * 2 ^ (n - 1) = 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp [pow_succ, mul_comm]

theorem totalInfluence_balanced_ge_one {n : ℕ} (hn : 1 ≤ n) (A : Finset (Vertex n))
    (hA : A.card = 2 ^ (n - 1)) : 1 ≤ totalInfluence A := by
  have h : (2 : ℝ) ^ (n - 1) ≤ ((edgeBoundary A).card : ℝ) := by
    exact_mod_cast edgeBoundary_balanced_ge hn A hA
  rw [totalInfluence, le_div_iff₀ (by positivity), one_mul, ← two_mul_pow_pred hn]
  gcongr

theorem totalInfluence_dictator_eq_one {n : ℕ} (i : Fin n) :
    totalInfluence (dictator i) = 1 := by
  have hn : 1 ≤ n := i.pos
  rw [totalInfluence, edgeBoundary_dictator_card, Nat.cast_pow, Nat.cast_ofNat, two_mul_pow_pred hn,
    div_self (by positivity)]

end HypercubeIsoperimetryCore
