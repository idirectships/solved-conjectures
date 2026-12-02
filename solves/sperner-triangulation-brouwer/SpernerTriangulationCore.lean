import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Sperner's lemma on an interval and on the triangular lattice

The two-dimensional count uses three separate edge sums. Removing the bottom
row, the left column, or the outer diagonal gives the three pairings with
downward triangles. The interval results at the end distinguish directed
crossings from changes in either direction.
-/

set_option relaxedAutoImplicit false
set_option autoImplicit false

namespace SpernerTriangulation

open Finset
open scoped BigOperators

/-- Indices `i < N` where `f i ≠ f (i + 1)` (bichromatic edges of the path `0 … N`). -/
def rangeRainbowEdges (N : ℕ) (f : ℕ → Fin 2) : Finset ℕ :=
  (range N).filter fun i => f i ≠ f (i + 1)

private theorem range_parity (N : ℕ) (f : ℕ → Fin 2) (h₀ : f 0 = 0) :
    (rangeRainbowEdges N f).card % 2 = (f N).val := by
  simp only [rangeRainbowEdges, card_filter]
  induction N with
  | zero => simp [h₀]
  | succ N ih =>
    rw [sum_range_succ]
    by_cases h : f N = f (N + 1)
    · simp [h] at ih ⊢
      exact ih
    · have hn : (f N).val ≠ (f (N + 1)).val := fun e => h (Fin.ext e)
      have h₁ := (f N).isLt
      have h₂ := (f (N + 1)).isLt
      rw [ite_eq_left h]
      omega

/-- 1D Sperner parity on `0 … N`: if `f 0 = 0` and `f N = 1`, the number of color-changing
edges is odd. -/
theorem sperner1D_range {N : ℕ} {f : ℕ → Fin 2} (h₀ : f 0 = 0) (hN : f N = 1) :
    Odd (rangeRainbowEdges N f).card := by
  rw [Nat.odd_iff, range_parity N f h₀, hN]
  rfl

/-- Existence of a bichromatic edge on `0 … N` when the endpoints have different colors. -/
theorem exists_range_rainbowEdge {N : ℕ} {f : ℕ → Fin 2} (h₀ : f 0 = 0) (hN : f N = 1) :
    1 ≤ (rangeRainbowEdges N f).card ∧ ∃ i < N, f i ≠ f (i + 1) := by
  obtain ⟨k, hk⟩ := sperner1D_range h₀ hN
  have hp : 0 < (rangeRainbowEdges N f).card := by omega
  obtain ⟨i, hi⟩ := card_pos.mp hp
  exact ⟨hp, i, mem_range.mp (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

/-- Indices `i : Fin N` where `c i.castSucc ≠ c i.succ`. -/
def rainbowEdges {N : ℕ} (c : Fin (N + 1) → Fin 2) : Finset (Fin N) :=
  univ.filter fun i => c i.castSucc ≠ c i.succ

/-- 1D Sperner parity on `Fin (N + 1)`: if `c 0 = 0` and `c (Fin.last N) = 1`, the number of
color-changing edges is odd. -/
theorem sperner1D {N : ℕ} {c : Fin (N + 1) → Fin 2}
    (h₀ : c 0 = 0) (hN : c (Fin.last N) = 1) : Odd (rainbowEdges c).card := by
  let f (i : ℕ) : Fin 2 := if h : i < N + 1 then c ⟨i, h⟩ else 0
  have heq : (rainbowEdges c).card = (rangeRainbowEdges N f).card := by
    rw [rainbowEdges, rangeRainbowEdges, card_filter, card_filter,
      ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    have hi := i.isLt
    simp only [f, dite_eq_left (show i.val < N + 1 by omega),
      dite_eq_left (show i.val + 1 < N + 1 by omega)]
    rfl
  rw [heq]
  apply sperner1D_range
  · simpa [f] using h₀
  · simpa [f, Fin.last] using hN

theorem rainbowEdges_card_pos {N : ℕ} {c : Fin (N + 1) → Fin 2}
    (h₀ : c 0 = 0) (hN : c (Fin.last N) = 1) : 1 ≤ (rainbowEdges c).card := by
  obtain ⟨k, hk⟩ := sperner1D h₀ hN
  omega

theorem exists_rainbowEdge {N : ℕ} {c : Fin (N + 1) → Fin 2}
    (h₀ : c 0 = 0) (hN : c (Fin.last N) = 1) :
    ∃ i : Fin N, c i.castSucc ≠ c i.succ := by
  obtain ⟨i, hi⟩ := card_pos.mp (rainbowEdges_card_pos h₀ hN)
  exact ⟨i, (mem_filter.mp hi).2⟩

/-- The first change of color must go from zero to one. -/
theorem exists_forward_edge {N : ℕ} {c : Fin (N + 1) → Fin 2}
    (h₀ : c 0 = 0) (hN : c (Fin.last N) = 1) :
    ∃ i : Fin N, c i.castSucc = 0 ∧ c i.succ = 1 := by
  let s := rainbowEdges c
  have hs : s.Nonempty := card_pos.mp (rainbowEdges_card_pos h₀ hN)
  let i := s.min' hs
  have hi : i ∈ s := min'_mem s hs
  have hpre (k : Fin (N + 1)) : k.val ≤ i.val → c k = 0 := by
    induction k using Fin.induction with
    | zero => exact fun _ => h₀
    | succ j ih =>
      intro hj
      have hji : j < i := by change j.val + 1 ≤ i.val at hj; exact hj
      have hjm : j ∉ s := fun h => (not_le_of_gt hji) (min'_le s j h)
      have he : c j.castSucc = c j.succ := by simpa [s, rainbowEdges] using hjm
      exact he ▸ ih (Nat.le_of_lt hji)
  have hleft := hpre i.castSucc (Nat.le_refl _)
  have hne := (mem_filter.mp hi).2
  refine ⟨i, hleft, ?_⟩
  rw [hleft] at hne
  have hn : (c i.succ).val ≠ 0 := fun e => hne (Fin.ext e.symm)
  have hb := (c i.succ).isLt
  apply Fin.ext
  change (c i.succ).val = 1
  omega

abbrev Point := ℕ × ℕ

/-- Upward unit triangles indexed by `(i, j)` with vertices `(i, j)`, `(i + 1, j)`, `(i, j + 1)`. -/
def upTriangles (N : ℕ) : Finset Point :=
  ((range N) ×ˢ (range N)).filter fun p => p.1 + p.2 < N

/-- Downward unit triangles indexed by `(i, j)` with vertices `(i + 1, j)`, `(i, j + 1)`, `(i + 1, j + 1)`. -/
def downTriangles (N : ℕ) : Finset Point :=
  ((range N) ×ˢ (range N)).filter fun p => p.1 + p.2 + 1 < N

@[simp] theorem mem_up {N : ℕ} {p : Point} :
    p ∈ upTriangles N ↔ p.1 + p.2 < N := by
  simp only [upTriangles, mem_filter, mem_product, mem_range]
  omega

@[simp] theorem mem_down {N : ℕ} {p : Point} :
    p ∈ downTriangles N ↔ p.1 + p.2 + 1 < N := by
  simp only [downTriangles, mem_filter, mem_product, mem_range]
  omega

/-- Split off the bottom row. The remaining upward indices are exactly
the downward indices shifted by one in the second coordinate. -/
theorem split_horizontal {M : Type*} [AddCommMonoid M] (N : ℕ) (F : Point → M) :
    ∑ p ∈ upTriangles N, F p =
      ∑ i ∈ range N, F (i, 0) + ∑ p ∈ downTriangles N, F (p.1, p.2 + 1) := by
  rw [← sum_filter_add_sum_filter_not (upTriangles N) (fun p => p.2 = 0)]
  congr 1
  · symm
    refine sum_bij' (fun i _ => (i, 0)) (fun p _ => p.1) ?_ ?_ ?_ ?_ ?_
    all_goals simp
    all_goals omega
  · symm
    refine sum_bij' (fun p _ => (p.1, p.2 + 1)) (fun p _ => (p.1, p.2 - 1)) ?_ ?_ ?_ ?_ ?_
    all_goals simp
    all_goals omega

private theorem sum_swap {M : Type*} [AddCommMonoid M] (s : Finset Point)
    (hs : ∀ p : Point, p ∈ s ↔ p.swap ∈ s) (F : Point → M) :
    ∑ p ∈ s, F p = ∑ p ∈ s, F p.swap := by
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · exact fun p hp => (hs p).mp hp
  · exact fun p hp => (hs p).mp hp
  · simp
  · simp
  · simp

/-- Transposing the horizontal partition splits off the left column. -/
theorem split_vertical {M : Type*} [AddCommMonoid M] (N : ℕ) (F : Point → M) :
    ∑ p ∈ upTriangles N, F p =
      ∑ j ∈ range N, F (0, j) + ∑ p ∈ downTriangles N, F (p.1 + 1, p.2) := by
  rw [sum_swap (upTriangles N) (by simp [Nat.add_comm]) F, split_horizontal]
  congr 1
  exact sum_swap (downTriangles N) (by simp [Nat.add_comm]) _

theorem down_succ (N : ℕ) : downTriangles (N + 1) = upTriangles N := by
  ext p
  simp

theorem up_card_twice (N : ℕ) : 2 * (upTriangles N).card = N * (N + 1) := by
  induction N with
  | zero => simp [upTriangles]
  | succ N ih =>
    have h := split_horizontal (N + 1) (fun _ => (1 : ℕ))
    simp [down_succ] at h
    rw [h, Nat.mul_add, ih]
    ring

theorem up_card (N : ℕ) : (upTriangles N).card = N * (N + 1) / 2 := by
  have := up_card_twice N
  omega

theorem down_card (N : ℕ) : (downTriangles N).card = N * (N - 1) / 2 := by
  cases N with
  | zero => simp [downTriangles]
  | succ N => simp [down_succ, up_card, Nat.mul_comm]

theorem triangle_card (N : ℕ) :
    (upTriangles N).card + (downTriangles N).card = N * N := by
  cases N with
  | zero => simp [upTriangles, downTriangles]
  | succ N =>
    rw [down_succ]
    have h := up_card_twice (N + 1)
    have h' := up_card_twice N
    have e : (N + 1) * (N + 1 + 1) + N * (N + 1) = 2 * ((N + 1) * (N + 1)) := by ring
    omega

/-- Sperner boundary conditions on the triangulated simplex `{(i, j) : i + j ≤ N}`:
the bottom edge avoids color 2, the left edge avoids 1, and the hypotenuse avoids 0, with
corners 0, 1, 2. Unsatisfiable for `N = 0`, so downstream Sperner theorems are vacuous there. -/
structure IsSpernerColoring (N : ℕ) (c : ℕ → ℕ → Fin 3) : Prop where
  origin : c 0 0 = 0
  right : c N 0 = 1
  top : c 0 N = 2
  bottom : ∀ i, i ≤ N → c i 0 ≠ 2
  left : ∀ j, j ≤ N → c 0 j ≠ 1
  hypotenuse : ∀ i j, i + j = N → c i j ≠ 0

def Door01 (a b : Fin 3) : Prop := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)

instance (a b : Fin 3) : Decidable (Door01 a b) := by unfold Door01; infer_instance

def doorNat (a b : Fin 3) : ℕ := if Door01 a b then 1 else 0

def isDoor01 (a b : Fin 3) : ZMod 2 := (doorNat a b : ZMod 2)

/-- All three colors are pairwise distinct. -/
def isRainbow (a b d : Fin 3) : Prop := a ≠ b ∧ b ≠ d ∧ a ≠ d

instance (a b d : Fin 3) : Decidable (isRainbow a b d) := by unfold isRainbow; infer_instance

theorem rainbow_iff_colors : ∀ a b d : Fin 3,
    isRainbow a b d ↔ ({a, b, d} : Finset (Fin 3)) = {0, 1, 2} := by decide

def doorCount (a b d : Fin 3) : ℕ := doorNat a b + doorNat b d + doorNat d a

theorem rainbow_one_door : ∀ a b d, isRainbow a b d → doorCount a b d = 1 := by decide

theorem nonrainbow_zero_or_two : ∀ a b d,
    ¬ isRainbow a b d → doorCount a b d = 0 ∨ doorCount a b d = 2 := by decide

theorem nonrainbow_even {a b d : Fin 3} (h : ¬ isRainbow a b d) : Even (doorCount a b d) := by
  rcases nonrainbow_zero_or_two a b d h with hz | ht
  · exact ⟨0, hz⟩
  · exact ⟨1, ht⟩

theorem doorCount_mod_two : ∀ a b d,
    doorCount a b d % 2 = if isRainbow a b d then 1 else 0 := by decide

theorem doorCount_zmod : ∀ a b d,
    (doorCount a b d : ZMod 2) = if isRainbow a b d then 1 else 0 := by decide

private theorem doorNat_cast (a b : Fin 3) : (doorNat a b : ZMod 2) = isDoor01 a b := rfl

private theorem door_symm : ∀ a b, isDoor01 a b = isDoor01 b a := by decide

abbrev Coloring := ℕ → ℕ → Fin 3

def horizontal (c : Coloring) (p : Point) : ZMod 2 :=
  isDoor01 (c p.1 p.2) (c (p.1 + 1) p.2)

def vertical (c : Coloring) (p : Point) : ZMod 2 :=
  isDoor01 (c p.1 p.2) (c p.1 (p.2 + 1))

def diagonal (c : Coloring) (p : Point) : ZMod 2 :=
  isDoor01 (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))

/-- Apply a function of three colors to the vertices of an upward triangle. -/
def onUp {α : Sort*} (F : Fin 3 → Fin 3 → Fin 3 → α) (c : Coloring) (p : Point) : α :=
  F (c p.1 p.2) (c (p.1 + 1) p.2) (c p.1 (p.2 + 1))

/-- The first two vertices span the diagonal shared with the upward triangle. -/
def onDown {α : Sort*} (F : Fin 3 → Fin 3 → Fin 3 → α) (c : Coloring) (p : Point) : α :=
  F (c (p.1 + 1) p.2) (c p.1 (p.2 + 1)) (c (p.1 + 1) (p.2 + 1))

private theorem up_edges (c : Coloring) (p : Point) :
    ((onUp doorCount c p : ℕ) : ZMod 2) = horizontal c p + vertical c p + diagonal c p := by
  simp only [onUp, doorCount, Nat.cast_add, doorNat_cast, horizontal, vertical, diagonal]
  rw [door_symm (c p.1 (p.2 + 1)) (c p.1 p.2)]
  ac_rfl

private theorem down_edges (c : Coloring) (p : Point) :
    ((onDown doorCount c p : ℕ) : ZMod 2) =
      horizontal c (p.1, p.2 + 1) + vertical c (p.1 + 1, p.2) + diagonal c p := by
  simp only [onDown, doorCount, Nat.cast_add, doorNat_cast, horizontal, vertical, diagonal]
  rw [door_symm (c (p.1 + 1) (p.2 + 1)) (c (p.1 + 1) p.2)]
  ac_rfl

theorem vertical_left_zero {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c)
    {j : ℕ} (hj : j < N) : vertical c (0, j) = 0 := by
  simp [vertical, isDoor01, doorNat, Door01, hc.left j (by omega), hc.left (j + 1) (by omega)]

theorem diagonal_hypotenuse_zero {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c)
    {p : Point} (hp : p.1 + p.2 + 1 = N) : diagonal c p = 0 := by
  simp [diagonal, isDoor01, doorNat, Door01, hc.hypotenuse (p.1 + 1) p.2 (by omega),
    hc.hypotenuse p.1 (p.2 + 1) (by omega)]

/-- Interior diagonals have identical indices in the two orientations.
Each diagonal in the difference lies on the hypotenuse. -/
theorem diagonal_sums_eq {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    ∑ p ∈ upTriangles N, diagonal c p = ∑ p ∈ downTriangles N, diagonal c p := by
  symm
  apply sum_subset
  · intro p hp
    simp only [mem_down, mem_up] at hp ⊢
    omega
  · intro p hu hd
    apply diagonal_hypotenuse_zero hc
    simp only [mem_down, mem_up] at hu hd
    omega

/-- Interior horizontal, vertical, and diagonal edges each occur twice, while left-column
vertical edges and hypotenuse diagonal edges contribute `0` by the Sperner conditions.
After adding in characteristic two, only the bottom row contributes. -/
theorem door_double_count {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    (∑ p ∈ upTriangles N, ((onUp doorCount c p : ℕ) : ZMod 2)) +
      (∑ p ∈ downTriangles N, ((onDown doorCount c p : ℕ) : ZMod 2)) =
      ∑ i ∈ range N, horizontal c (i, 0) := by
  simp only [up_edges, down_edges, sum_add_distrib]
  rw [split_horizontal N (horizontal c), split_vertical N (vertical c), diagonal_sums_eq hc]
  have hl : ∑ j ∈ range N, vertical c (0, j) = 0 :=
    sum_eq_zero fun j hj => vertical_left_zero hc (mem_range.mp hj)
  rw [hl, zero_add]
  generalize (∑ p ∈ downTriangles N, horizontal c (p.1, p.2 + 1)) = x
  generalize (∑ p ∈ downTriangles N, vertical c (p.1 + 1, p.2)) = y
  generalize (∑ p ∈ downTriangles N, diagonal c p) = z
  generalize (∑ i ∈ range N, horizontal c (i, 0)) = b
  calc
    _ = b + (x + x) + (y + y) + (z + z) := by ac_rfl
    _ = b := by simp [CharTwo.add_self_eq_zero]

instance (c : Coloring) : DecidablePred (onUp isRainbow c) := fun _ => inferInstanceAs
  (Decidable (isRainbow _ _ _))

instance (c : Coloring) : DecidablePred (onDown isRainbow c) := fun _ => inferInstanceAs
  (Decidable (isRainbow _ _ _))

def rainbowUpCount (N : ℕ) (c : Coloring) : ℕ :=
  ((upTriangles N).filter (onUp isRainbow c)).card

def rainbowDownCount (N : ℕ) (c : Coloring) : ℕ :=
  ((downTriangles N).filter (onDown isRainbow c)).card

def bottomDoors (N : ℕ) (c : Coloring) : Finset ℕ :=
  (range N).filter fun i => Door01 (c i 0) (c (i + 1) 0)

theorem rainbow_bottom_parity {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    rainbowUpCount N c + rainbowDownCount N c ≡ (bottomDoors N c).card [MOD 2] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
  simp only [rainbowUpCount, rainbowDownCount, bottomDoors, natCast_card_filter]
  have h := door_double_count hc
  simp only [onUp, onDown, doorCount_zmod, horizontal, isDoor01, doorNat,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at h
  exact h

private def binaryColor (a : Fin 3) : Fin 2 := if a = 0 then 0 else 1

private theorem binary_change : ∀ a b : Fin 3, a ≠ 2 → b ≠ 2 →
    (Door01 a b ↔ binaryColor a ≠ binaryColor b) := by decide

theorem bottomDoors_odd {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    Odd (bottomDoors N c).card := by
  let f (i : ℕ) := binaryColor (c i 0)
  have heq : bottomDoors N c = rangeRainbowEdges N f := by
    apply filter_congr
    intro i hi
    have hi' := mem_range.mp hi
    exact binary_change _ _ (hc.bottom i (by omega)) (hc.bottom (i + 1) (by omega))
  rw [heq]
  exact sperner1D_range (by simp [f, binaryColor, hc.origin]) (by simp [f, binaryColor, hc.right])

/-- 2D Sperner's lemma: the total number of rainbow (0-1-2) triangles is odd. -/
theorem sperner2D {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    Odd (rainbowUpCount N c + rainbowDownCount N c) := by
  rw [Nat.odd_iff, (rainbow_bottom_parity hc : _ % 2 = _ % 2)]
  exact Nat.odd_iff.mp (bottomDoors_odd hc)

/-- Existence of at least one rainbow (0-1-2) triangle in a 2D Sperner coloring. -/
theorem exists_rainbowTriangle {N : ℕ} {c : Coloring} (hc : IsSpernerColoring N c) :
    (∃ p ∈ upTriangles N, onUp isRainbow c p) ∨
    (∃ p ∈ downTriangles N, onDown isRainbow c p) := by
  obtain ⟨k, hk⟩ := sperner2D hc
  have hp : 0 < rainbowUpCount N c ∨ 0 < rainbowDownCount N c := by omega
  rcases hp with hu | hd
  · obtain ⟨p, h⟩ := card_pos.mp hu
    exact Or.inl ⟨p, (mem_filter.mp h).1, (mem_filter.mp h).2⟩
  · obtain ⟨p, h⟩ := card_pos.mp hd
    exact Or.inr ⟨p, (mem_filter.mp h).1, (mem_filter.mp h).2⟩

/-! ## Crossings of a dichotomy on an interval -/

private def mark (P : Prop) [Decidable P] : Fin 2 := if P then 0 else 1

private theorem mark_change (P Q : Prop) [Decidable P] [Decidable Q] :
    mark P ≠ mark Q ↔ (P ∧ ¬Q) ∨ (¬P ∧ Q) := by
  by_cases p : P <;> by_cases q : Q <;> simp [mark, p, q]

private theorem predicate_crossings {N : ℕ} (P : Fin (N + 1) → Prop) [DecidablePred P]
    (h₀ : P 0) (hN : ¬P (Fin.last N)) :
    Odd (univ.filter (fun i : Fin N =>
      (P i.castSucc ∧ ¬P i.succ) ∨ (¬P i.castSucc ∧ P i.succ))).card ∧
    ∃ i : Fin N, P i.castSucc ∧ ¬P i.succ := by
  let c (k : Fin (N + 1)) := mark (P k)
  have hc₀ : c 0 = 0 := by simp [c, mark, h₀]
  have hcN : c (Fin.last N) = 1 := by simp [c, mark, hN]
  constructor
  · simpa only [rainbowEdges, c, mark_change] using sperner1D hc₀ hcN
  · obtain ⟨i, ha, hb⟩ := exists_forward_edge hc₀ hcN
    refine ⟨i, ?_, ?_⟩
    · by_contra hn
      simp [c, mark, hn] at ha
    · intro hp
      simp [c, mark, hp] at hb

/-- Discrete intermediate value parity: sign changes between `≤ 0` and `> 0` are odd in number,
with at least one forward (`≤ 0` to `> 0`) crossing. -/
theorem zero_crossing {N : ℕ} (g : Fin (N + 1) → ℤ)
    (h₀ : g 0 ≤ 0) (hN : 0 < g (Fin.last N)) :
    Odd (univ.filter (fun i : Fin N =>
      (g i.castSucc ≤ 0 ∧ 0 < g i.succ) ∨ (0 < g i.castSucc ∧ g i.succ ≤ 0))).card ∧
    ∃ i : Fin N, g i.castSucc ≤ 0 ∧ 0 < g i.succ := by
  simpa only [not_le] using predicate_crossings (fun k => g k ≤ 0) h₀ (not_le.mpr hN)

/-- A forward crossing starts strictly above the diagonal and ends strictly below it. -/
def forwardCrossing {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) (i : Fin N) : Prop :=
  i.val < (f i.castSucc).val ∧ (f i.succ).val < i.val + 1

/-- A reverse crossing starts strictly below the diagonal and ends strictly above it. -/
def reverseCrossing {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) (i : Fin N) : Prop :=
  (f i.castSucc).val < i.val ∧ i.val + 1 < (f i.succ).val

instance {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) (i : Fin N) :
    Decidable (forwardCrossing f i) := by unfold forwardCrossing; infer_instance

instance {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) (i : Fin N) :
    Decidable (reverseCrossing f i) := by unfold reverseCrossing; infer_instance

/-- For a self-map of `Fin (N + 1)` with no fixed point, the total number of forward and
reverse crossings is odd, and at least one forward crossing exists. -/
theorem brouwer_no_fixed_point {N : ℕ} (f : Fin (N + 1) → Fin (N + 1))
    (hf : ∀ k, f k ≠ k) :
    Odd (univ.filter (fun i : Fin N => forwardCrossing f i ∨ reverseCrossing f i)).card ∧
    ∃ i : Fin N, forwardCrossing f i := by
  have hne (k : Fin (N + 1)) : (f k).val ≠ k.val := fun h => hf k (Fin.ext h)
  have h₀ : (0 : Fin (N + 1)).val < (f 0).val := by
    have := hne 0
    simp only [Fin.val_zero] at *
    omega
  have hN : ¬ (Fin.last N).val < (f (Fin.last N)).val := by
    have := (f (Fin.last N)).isLt
    simp only [Fin.val_last]
    omega
  have hbelow (k : Fin (N + 1)) : (¬ k.val < (f k).val) ↔ (f k).val < k.val := by
    have := hne k
    omega
  have h := predicate_crossings (fun k => k.val < (f k).val) h₀ hN
  simp only [hbelow] at h
  exact h

/-- 1D discrete Brouwer dichotomy: `f` either has a discrete fixed point or a forward crossing
(yielding a fixed point of the piecewise-linear interpolation in `(i, i + 1)`). -/
theorem discrete_brouwer {N : ℕ} (f : Fin (N + 1) → Fin (N + 1)) :
    (∃ k, f k = k) ∨ ∃ i : Fin N,
      i.val < (f i.castSucc).val ∧ (f i.succ).val < i.val + 1 := by
  by_cases h : ∃ k, f k = k
  · exact Or.inl h
  · exact Or.inr (brouwer_no_fixed_point f (fun k hk => h ⟨k, hk⟩)).2

/-- Closed-inequality variant of 1D discrete Brouwer for `N ≥ 1`: there exists an edge crossing
or touching the diagonal. -/
theorem discrete_brouwer_weak {N : ℕ} (hN : 1 ≤ N) (f : Fin (N + 1) → Fin (N + 1)) :
    ∃ i : Fin N, i.val ≤ (f i.castSucc).val ∧ (f i.succ).val ≤ i.val + 1 := by
  -- Assign the right endpoint to the lower side even if it is fixed.
  let P (k : Fin (N + 1)) := k.val < N ∧ k.val ≤ (f k).val
  have h₀ : P 0 := by simp [P, show 0 < N by omega]
  have hlast : ¬P (Fin.last N) := by simp [P]
  obtain ⟨i, hi, hj⟩ := (predicate_crossings P h₀ hlast).2
  refine ⟨i, hi.2, ?_⟩
  have hb := (f i.succ).isLt
  change ¬ (i.val + 1 < N ∧ i.val + 1 ≤ (f i.succ).val) at hj
  omega

/-- The map with values 1, 0, 3, 2 has two forward crossings and one reverse crossing. -/
def alternatingExample (k : Fin 4) : Fin 4 :=
  if k = 0 then 1 else if k = 1 then 0 else if k = 2 then 3 else 2

/-- Shows that forward crossings alone need not be odd in number; only the combined count of
forward and reverse crossings is guaranteed odd. -/
theorem forward_parity_counterexample :
    (∀ k, alternatingExample k ≠ k) ∧
    (univ.filter (forwardCrossing (N := 3) alternatingExample)).card = 2 ∧
    (univ.filter (reverseCrossing (N := 3) alternatingExample)).card = 1 := by decide

end SpernerTriangulation
