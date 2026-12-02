/-
SPDX-License-Identifier: Apache-2.0
Released under the Apache License, Version 2.0.
-/
import Mathlib

/-!
# Additive Combinatorics and Behrend's Sphere Construction

This file formalizes the finite box-and-pigeonhole core of Behrend's 1946 construction
(F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*,
Proc. Natl. Acad. Sci. USA 32 (1946), 331–332) of large 3-AP-free subsets of
`{0, ..., (2m - 1)^d - 1}`:

1. **Strict convexity of Euclidean spheres implies 3-AP-freeness:**
   For every dimension `d` and radius-squared `r`, the integer lattice shell
   `S_d(r) = {x ∈ ℤ^d | ∑ i, (x i)^2 = r}` contains no non-trivial 3-term arithmetic progression
   (`x + z = 2y → x = y = z`), proved directly via the parallelogram identity
   `‖x - z‖^2 = 2‖x‖^2 + 2‖z‖^2 - 4‖y‖^2`.

2. **Base-`(2m - 1)` injection and no-carry 3-AP preservation:**
   Encoding `{0, ..., m - 1}^d` into `{0, ..., (2m - 1)^d - 1}` via base `B = 2m - 1`
   is injective and reflects 3-APs without carries, so the image of every lattice shell
   in the box is a 3-AP-free subset of `{0, ..., (2m - 1)^d - 1}`.

3. **Behrend's pigeonhole lower bound:**
   Since the `m^d` points of `{0, ..., m - 1}^d` have squared Euclidean norms in
   `{0, ..., d(m - 1)^2}`, pigeonhole yields an explicit 3-AP-free subset
   `A ⊆ {0, ..., (2m - 1)^d - 1}` satisfying
   `(d * (m - 1)^2 + 1) * |A| ≥ m^d`,
   together with both the natural-number floor form and the exact real-valued lower bound
   `|A| ≥ m^d / (d(m - 1)^2 + 1)`.

## What Is NOT Proved Here

- This file proves only the finite discrete-box / spherical-shell pigeonhole core for arbitrary
  parameters `d, m`. It does **not** perform the asymptotic optimization of `(d, m)` as a function
  of `N`, padding to arbitrary `N`, or derivation of the asymptotic lower bound
  `N * exp(-c * sqrt (log N))`.
- For Mathlib's full asymptotic Behrend bound and general 3-AP-free API (`_root_.ThreeAPFree`),
  see `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean`. The local predicate
  `BehrendAdditiveCore.NoNontrivial3AP` is intentionally named to avoid shadowing
  `_root_.ThreeAPFree`.
-/

open scoped BigOperators

namespace BehrendAdditiveCore

/-! ## Section 1: Euclidean Lattice Shells and 3-AP-Freeness -/

/-- Squared Euclidean norm on `ℤ^d`. -/
def sqNormZ {d : ℕ} (x : Fin d → ℤ) : ℤ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Squared Euclidean norm on `ℕ^d`. -/
def sqNormN {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, (x i) ^ 2

/-- The integer lattice shell `S_d(r) = {x ∈ ℤ^d | ∑ x_i^2 = r}`. -/
def latticeShell (d : ℕ) (r : ℤ) : Set (Fin d → ℤ) :=
  {x | sqNormZ x = r}

/-- Coordinatewise parallelogram identity for the squared Euclidean norm on `ℤ^d`. -/
theorem sqNormZ_parallelogram {d : ℕ} (x z : Fin d → ℤ) :
    sqNormZ (x - z) + sqNormZ (x + z) = 2 * sqNormZ x + 2 * sqNormZ z := by
  unfold sqNormZ
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- Along a 3-term arithmetic progression `x + z = 2y`, `‖x + z‖^2 = 4‖y‖^2`. -/
theorem sqNormZ_add_eq_four_mul_of_threeAP {d : ℕ} {x y z : Fin d → ℤ}
    (hap : ∀ i : Fin d, x i + z i = 2 * y i) :
    sqNormZ (x + z) = 4 * sqNormZ y := by
  unfold sqNormZ
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, hap i]
  ring

/-- Parallelogram specialization for a 3-term arithmetic progression:
`‖x - z‖^2 = 2‖x‖^2 + 2‖z‖^2 - 4‖y‖^2`. -/
theorem sqNormZ_sub_of_threeAP {d : ℕ} {x y z : Fin d → ℤ}
    (hap : ∀ i : Fin d, x i + z i = 2 * y i) :
    sqNormZ (x - z) = 2 * sqNormZ x + 2 * sqNormZ z - 4 * sqNormZ y := by
  have hpar := sqNormZ_parallelogram x z
  have hadd := sqNormZ_add_eq_four_mul_of_threeAP hap
  linarith

/-- The squared Euclidean norm on `ℤ^d` is nonnegative. -/
theorem sqNormZ_nonneg {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sqNormZ x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- The squared Euclidean norm on `ℤ^d` vanishes if and only if the vector is zero. -/
theorem sqNormZ_eq_zero_iff {d : ℕ} (x : Fin d → ℤ) : sqNormZ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have hi : (x i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  · rintro rfl
    simp [sqNormZ]

/-- Strict convexity of Euclidean spheres: for any `d` and `r`, the integer lattice shell
`S_d(r)` contains no non-trivial 3-term arithmetic progression. -/
theorem latticeShell_threeAPFree (d : ℕ) (r : ℤ) {x y z : Fin d → ℤ}
    (hx : x ∈ latticeShell d r) (hy : y ∈ latticeShell d r) (hz : z ∈ latticeShell d r)
    (hap : ∀ i : Fin d, x i + z i = 2 * y i) :
    x = y ∧ y = z := by
  have hx' : sqNormZ x = r := hx
  have hy' : sqNormZ y = r := hy
  have hz' : sqNormZ z = r := hz
  have hsub : sqNormZ (x - z) = 0 := by
    rw [sqNormZ_sub_of_threeAP hap, hx', hy', hz']
    ring
  have hxz : x - z = 0 := (sqNormZ_eq_zero_iff (x - z)).mp hsub
  have hxeq : x = z := sub_eq_zero.mp hxz
  have hxy : x = y := by
    funext i
    have hi := hap i
    have hxzi : x i = z i := congrFun hxeq i
    omega
  exact ⟨hxy, hxy.symm.trans hxeq⟩

/-- Coercion compatibility between `sqNormN` and `sqNormZ`. -/
theorem sqNormN_cast {d : ℕ} (x : Fin d → ℕ) :
    (sqNormN x : ℤ) = sqNormZ (fun i => (x i : ℤ)) := by
  simp [sqNormN, sqNormZ]

/-- Natural-number lattice shells contain no non-trivial 3-term arithmetic progression. -/
theorem natShell_threeAPFree {d r : ℕ} {x y z : Fin d → ℕ}
    (hx : sqNormN x = r) (hy : sqNormN y = r) (hz : sqNormN z = r)
    (hap : ∀ i : Fin d, x i + z i = 2 * y i) :
    x = y ∧ y = z := by
  have hZ := latticeShell_threeAPFree d (r : ℤ)
    (x := fun i => (x i : ℤ)) (y := fun i => (y i : ℤ)) (z := fun i => (z i : ℤ))
    (by change sqNormZ (fun i => (x i : ℤ)) = (r : ℤ); rw [← sqNormN_cast, hx])
    (by change sqNormZ (fun i => (y i : ℤ)) = (r : ℤ); rw [← sqNormN_cast, hy])
    (by change sqNormZ (fun i => (z i : ℤ)) = (r : ℤ); rw [← sqNormN_cast, hz])
    (fun i => by exact_mod_cast hap i)
  refine ⟨funext fun i => Int.ofNat.inj (congrFun hZ.1 i),
    funext fun i => Int.ofNat.inj (congrFun hZ.2 i)⟩

/-! ## Section 2: Base-`(2m - 1)` Injection and No-Carry 3-AP Preservation -/

/-- Base-`B` positional encoding of a `d`-tuple of natural numbers. -/
def baseEncode (B : ℕ) {d : ℕ} (x : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, x i * B ^ (i : ℕ)

/-- Base encoding of the empty tuple is `0`. -/
@[simp] theorem baseEncode_zero (B : ℕ) (x : Fin 0 → ℕ) : baseEncode B x = 0 := by
  simp [baseEncode]

/-- Horner-style recurrence splitting off the least-significant digit of `baseEncode`. -/
theorem baseEncode_succ (B d : ℕ) (x : Fin (d + 1) → ℕ) :
    baseEncode B x = x 0 + B * baseEncode B (fun i : Fin d => x i.succ) := by
  unfold baseEncode
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']
  ring

/-- Any `d`-tuple of digits strictly below `B` encodes to a natural number strictly below `B^d`. -/
theorem baseEncode_lt_pow (B : ℕ) :
    ∀ {d : ℕ} (x : Fin d → ℕ), (∀ i : Fin d, x i < B) → baseEncode B x < B ^ d
  | 0, x, _ => by simp
  | d + 1, x, hx => by
    rw [baseEncode_succ]
    have h0 : x 0 < B := hx 0
    have htail : baseEncode B (fun i : Fin d => x i.succ) < B ^ d :=
      baseEncode_lt_pow B (fun i => x i.succ) (fun i => hx i.succ)
    calc
      x 0 + B * baseEncode B (fun i : Fin d => x i.succ)
          < B + B * baseEncode B (fun i : Fin d => x i.succ) := Nat.add_lt_add_right h0 _
      _ = B * (baseEncode B (fun i : Fin d => x i.succ) + 1) := by ring
      _ ≤ B * B ^ d := Nat.mul_le_mul_left B htail
      _ = B ^ (d + 1) := by rw [pow_succ']

/-- Positional encoding in base `B` is injective on tuples with all digits strictly below `B`. -/
theorem baseEncode_injective_on_box (B : ℕ) :
    ∀ {d : ℕ} {x y : Fin d → ℕ},
      (∀ i : Fin d, x i < B) → (∀ i : Fin d, y i < B) →
      baseEncode B x = baseEncode B y → x = y
  | 0, _, _, _, _, _ => funext fun i => i.elim0
  | d + 1, x, y, hx, hy, h => by
    rw [baseEncode_succ, baseEncode_succ] at h
    have h0x : x 0 < B := hx 0
    have h0y : y 0 < B := hy 0
    have hB : 0 < B := Nat.pos_of_ne_zero (by omega)
    have hmod : x 0 = y 0 := by
      have hm := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0x, Nat.mod_eq_of_lt h0y] using hm
    have hdiv :
        baseEncode B (fun i : Fin d => x i.succ) = baseEncode B (fun i : Fin d => y i.succ) := by
      have hd := congrArg (· / B) h
      simpa [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt h0x, Nat.div_eq_of_lt h0y] using hd
    have htail : (fun i : Fin d => x i.succ) = (fun i : Fin d => y i.succ) :=
      baseEncode_injective_on_box B (fun i => hx i.succ) (fun i => hy i.succ) hdiv
    funext i
    exact Fin.cases hmod (fun j => congrFun htail j) i

/-- `baseEncode` is additive on coordinatewise sums. -/
theorem baseEncode_add (B : ℕ) {d : ℕ} (x z : Fin d → ℕ) :
    baseEncode B (fun i => x i + z i) = baseEncode B x + baseEncode B z := by
  simp [baseEncode, add_mul, Finset.sum_add_distrib]

/-- `baseEncode` commutes with multiplication by `2`. -/
theorem baseEncode_two_mul (B : ℕ) {d : ℕ} (y : Fin d → ℕ) :
    baseEncode B (fun i => 2 * y i) = 2 * baseEncode B y := by
  simp [baseEncode, Finset.mul_sum, mul_assoc]

/-- No-carry theorem: in base `B = 2m - 1`, digits in `{0, ..., m - 1}` satisfy
`encode x + encode z = 2 * encode y` if and only if `x + z = 2y` coordinatewise. -/
theorem baseEncode_threeAP_iff {d m : ℕ} (hm : 1 ≤ m) {x y z : Fin d → ℕ}
    (hx : ∀ i : Fin d, x i < m) (hy : ∀ i : Fin d, y i < m) (hz : ∀ i : Fin d, z i < m) :
    baseEncode (2 * m - 1) x + baseEncode (2 * m - 1) z = 2 * baseEncode (2 * m - 1) y ↔
      ∀ i : Fin d, x i + z i = 2 * y i := by
  constructor
  · intro h
    rw [← baseEncode_add, ← baseEncode_two_mul] at h
    have heq := baseEncode_injective_on_box (2 * m - 1)
      (fun i => by have := hx i; have := hz i; omega)
      (fun i => by have := hy i; omega)
      h
    exact fun i => congrFun heq i
  · intro h
    rw [← baseEncode_add, ← baseEncode_two_mul]
    congr 1
    funext i
    exact h i

/-- A finite set of natural numbers is 3-AP-free if every 3-term arithmetic progression in it
is trivial. Named `NoNontrivial3AP` to avoid shadowing Mathlib's `_root_.ThreeAPFree`. -/
def NoNontrivial3AP (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b ∧ b = c

/-- The discrete box `{0, ..., m - 1}^d` as a `Finset`. -/
def behrendBox (d m : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.range m)

/-- Membership in `behrendBox d m` means every coordinate is strictly less than `m`. -/
@[simp] theorem mem_behrendBox {d m : ℕ} {x : Fin d → ℕ} :
    x ∈ behrendBox d m ↔ ∀ i : Fin d, x i < m := by
  simp [behrendBox]

/-- The spherical shell of radius-squared `r` inside `{0, ..., m - 1}^d`. -/
def behrendShell (d m r : ℕ) : Finset (Fin d → ℕ) :=
  (behrendBox d m).filter (fun x => sqNormN x = r)

/-- The base-`(2m - 1)` image of `behrendShell d m r` in `ℕ`. -/
def behrendSlice (d m r : ℕ) : Finset ℕ :=
  (behrendShell d m r).image (baseEncode (2 * m - 1))

/-- Every Behrend slice lies in `{0, ..., (2m - 1)^d - 1}`. -/
theorem behrendSlice_subset_range {d m r : ℕ} (hm : 1 ≤ m) :
    behrendSlice d m r ⊆ Finset.range ((2 * m - 1) ^ d) := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  have hxBox : ∀ i : Fin d, x i < m := mem_behrendBox.mp (Finset.mem_filter.mp hx).1
  refine Finset.mem_range.mpr ?_
  exact baseEncode_lt_pow (2 * m - 1) x (fun i => by have := hxBox i; omega)

/-- Every Behrend slice is 3-AP-free. -/
theorem behrendSlice_threeAPFree {d m r : ℕ} (hm : 1 ≤ m) :
    NoNontrivial3AP (behrendSlice d m r) := by
  intro a ha b hb c hc hap
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
  rcases Finset.mem_filter.mp hx with ⟨hxBox, hxNorm⟩
  rcases Finset.mem_filter.mp hy with ⟨hyBox, hyNorm⟩
  rcases Finset.mem_filter.mp hz with ⟨hzBox, hzNorm⟩
  have hvecAP : ∀ i : Fin d, x i + z i = 2 * y i :=
    (baseEncode_threeAP_iff hm (mem_behrendBox.mp hxBox)
      (mem_behrendBox.mp hyBox) (mem_behrendBox.mp hzBox)).mp hap
  have ⟨hxy, hyz⟩ := natShell_threeAPFree hxNorm hyNorm hzNorm hvecAP
  exact ⟨congrArg (baseEncode (2 * m - 1)) hxy, congrArg (baseEncode (2 * m - 1)) hyz⟩

/-- Base-`(2m - 1)` encoding preserves cardinality on every Behrend shell. -/
theorem card_behrendSlice {d m r : ℕ} (hm : 1 ≤ m) :
    (behrendSlice d m r).card = (behrendShell d m r).card := by
  unfold behrendSlice
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxBox : ∀ i : Fin d, x i < m := mem_behrendBox.mp (Finset.mem_filter.mp hx).1
  have hyBox : ∀ i : Fin d, y i < m := mem_behrendBox.mp (Finset.mem_filter.mp hy).1
  exact baseEncode_injective_on_box (2 * m - 1)
    (fun i => by have := hxBox i; omega)
    (fun i => by have := hyBox i; omega)
    hxy

/-! ## Section 3: Behrend's Pigeonhole Lower Bound -/

/-- The discrete box `{0, ..., m - 1}^d` has cardinality `m^d`. -/
theorem card_behrendBox (d m : ℕ) : (behrendBox d m).card = m ^ d := by
  simp [behrendBox]

/-- Every point of `{0, ..., m - 1}^d` has squared Euclidean norm at most `d * (m - 1)^2`. -/
theorem sqNormN_le_of_mem_behrendBox {d m : ℕ} {x : Fin d → ℕ} (hx : x ∈ behrendBox d m) :
    sqNormN x ≤ d * (m - 1) ^ 2 := by
  have hxBox : ∀ i : Fin d, x i < m := mem_behrendBox.mp hx
  calc
    sqNormN x = ∑ i : Fin d, (x i) ^ 2 := rfl
    _ ≤ ∑ _i : Fin d, (m - 1) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      exact Nat.pow_le_pow_left (by have := hxBox i; omega) 2
    _ = d * (m - 1) ^ 2 := by simp

/-- Partition of `{0, ..., m - 1}^d` into spherical shells of radius-squared
`r ∈ {0, ..., d(m - 1)^2}`. -/
theorem sum_card_behrendShell (d m : ℕ) :
    ∑ r ∈ Finset.range (d * (m - 1) ^ 2 + 1), (behrendShell d m r).card = m ^ d := by
  have hmaps : ∀ x ∈ behrendBox d m, sqNormN x ∈ Finset.range (d * (m - 1) ^ 2 + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (sqNormN_le_of_mem_behrendBox hx))
  calc
    ∑ r ∈ Finset.range (d * (m - 1) ^ 2 + 1), (behrendShell d m r).card
        = (behrendBox d m).card := by
          unfold behrendShell
          exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
            rw [Finset.filter_true_of_mem hmaps])
    _ = m ^ d := card_behrendBox d m

/-- Pigeonhole principle over the `d(m - 1)^2 + 1` possible squared norms: some shell
in `{0, ..., m - 1}^d` has cardinality at least `m^d / (d(m - 1)^2 + 1)`. -/
theorem behrend_pigeonhole_shell (d m : ℕ) :
    ∃ r < d * (m - 1) ^ 2 + 1,
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * (behrendShell d m r).card := by
  have hne : (Finset.range (d * (m - 1) ^ 2 + 1)).Nonempty := by
    simp
  obtain ⟨r, hr, hmax⟩ :=
    Finset.exists_max_image (Finset.range (d * (m - 1) ^ 2 + 1))
      (fun r => (behrendShell d m r).card) hne
  refine ⟨r, Finset.mem_range.mp hr, ?_⟩
  calc
    m ^ d = ∑ s ∈ Finset.range (d * (m - 1) ^ 2 + 1), (behrendShell d m s).card :=
      (sum_card_behrendShell d m).symm
    _ ≤ ∑ _s ∈ Finset.range (d * (m - 1) ^ 2 + 1), (behrendShell d m r).card :=
      Finset.sum_le_sum fun s hs => hmax s hs
    _ = (d * (m - 1) ^ 2 + 1) * (behrendShell d m r).card := by simp

/-- **Behrend's 3-AP-free subset existence theorem (exact integer form):**
For all `d : ℕ` and `m ≥ 1`, there exists a 3-AP-free subset
`A ⊆ {0, ..., (2m - 1)^d - 1}` satisfying `(d(m - 1)^2 + 1) * |A| ≥ m^d`. -/
theorem behrend_threeAPFree_exists {d m : ℕ} (hm : 1 ≤ m) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * m - 1) ^ d) ∧
      NoNontrivial3AP A ∧
      m ^ d ≤ (d * (m - 1) ^ 2 + 1) * A.card := by
  obtain ⟨r, _, hcard⟩ := behrend_pigeonhole_shell d m
  refine ⟨behrendSlice d m r, behrendSlice_subset_range hm, behrendSlice_threeAPFree hm, ?_⟩
  rwa [card_behrendSlice hm]

/-- **Behrend's 3-AP-free subset existence theorem (natural-number division form):**
For all `d : ℕ` and `m ≥ 1`, there exists a 3-AP-free subset
`A ⊆ {0, ..., (2m - 1)^d - 1}` with `|A| ≥ ⌊m^d / (d(m - 1)^2 + 1)⌋`.
Note: this is a weaker floor corollary of the non-vacuous exact integer theorem
`behrend_threeAPFree_exists` (when `d(m - 1)^2 + 1 > m^d`, the floor quotient is `0`). -/
theorem behrend_threeAPFree_exists_nat_div {d m : ℕ} (hm : 1 ≤ m) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * m - 1) ^ d) ∧
      NoNontrivial3AP A ∧
      m ^ d / (d * (m - 1) ^ 2 + 1) ≤ A.card := by
  obtain ⟨A, hsub, hfree, hcard⟩ := behrend_threeAPFree_exists (d := d) hm
  refine ⟨A, hsub, hfree, ?_⟩
  exact Nat.div_le_of_le_mul hcard

/-- **Behrend's 3-AP-free subset existence theorem (real-valued lower bound):**
For all `d : ℕ` and `m ≥ 1`, there exists a 3-AP-free subset
`A ⊆ {0, ..., (2m - 1)^d - 1}` with `|A| ≥ m^d / (d(m - 1)^2 + 1)`. -/
theorem behrend_threeAPFree_exists_real {d m : ℕ} (hm : 1 ≤ m) :
    ∃ A : Finset ℕ,
      A ⊆ Finset.range ((2 * m - 1) ^ d) ∧
      NoNontrivial3AP A ∧
      ((m : ℝ) ^ d) / ((d * (m - 1) ^ 2 + 1 : ℕ) : ℝ) ≤ (A.card : ℝ) := by
  obtain ⟨A, hsub, hfree, hcard⟩ := behrend_threeAPFree_exists (d := d) hm
  refine ⟨A, hsub, hfree, ?_⟩
  have hpos : (0 : ℝ) < ((d * (m - 1) ^ 2 + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hpos]
  have hcast : ((m ^ d : ℕ) : ℝ) ≤ (((d * (m - 1) ^ 2 + 1) * A.card : ℕ) : ℝ) := by
    exact_mod_cast hcard
  simpa [Nat.cast_pow, Nat.cast_mul, mul_comm] using hcast

end BehrendAdditiveCore
