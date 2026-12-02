import Mathlib

/-!
# Binary codes and the Delsarte linear programming bound

This module (26 public theorems, 32 total) formalizes the Delsarte dual inequalities and
classical coding-theory upper bounds for arbitrary (not necessarily linear) binary codes
`C ⊆ {0, 1}ⁿ`:
- The distance distribution counts ordered pairs, normalized by the code size.
- Walsh characters of a fixed weight sum to a binary Krawtchouk polynomial.
- Summing over codeword pairs gives a sum of squares (the Delsarte pair-character identity)
  and hence the Delsarte dual inequalities `∑_{i=0}^n K_k(i) B_i ≥ 0` for arbitrary binary codes.
- These inequalities imply the **weak-duality Delsarte LP bound** (`|C| ≤ F(0) / f(0)` for any
  nonnegative certificate `f` whose Krawtchouk transform is `≤ 0` on `[d, n]`; this is a
  weak-duality upper-bound certificate, not a primal LP optimizer) and its degree-one **basic
  Plotkin specialization** `|C| ≤ 2d / (2d - n)` (in real and `ℕ` floor forms for `2d > n`,
  not the sharper `2 ⌊d / (2d - n)⌋` even-code refinement).
- Coordinate restriction gives the binary Singleton bound `|C| ≤ 2^(n + 1 - d)`, and disjoint
  Hamming balls give the Hamming sphere-packing bound.
-/

namespace DelsarteLPCore

open Finset
noncomputable section

/-- Binary words of length `n` (`{0, 1}ⁿ`). -/
abbrev Word (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- The support of a binary word `x`, i.e., the set of coordinates where `x a = true`. -/
def support (x : Word n) : Finset (Fin n) := univ.filter fun a => x a = true

/-- The Hamming weight of a binary word `x`. -/
def hammingNorm (x : Word n) : ℕ := (support x).card

/-- The Hamming distance between two binary words of length `n`. -/
abbrev hammingDist (x y : Word n) := _root_.hammingDist x y

/-- Predicate stating that every pair of distinct codewords in `C` has Hamming distance at
least `d`. (Vacuously true whenever `C.card ≤ 1`.) -/
def IsMinDistCode (C : Finset (Word n)) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

/-- Number of ordered codeword pairs `(x, y) ∈ C × C` at Hamming distance `i`. -/
def pairCount (C : Finset (Word n)) (i : ℕ) : ℕ :=
  ((C ×ˢ C).filter fun p => hammingDist p.1 p.2 = i).card

/-- Normalized distance enumerator `B_i = pairCount C i / |C|` of `C`.
Note: by Lean's real division convention, `distEnum ∅ i = 0`. -/
def distEnum (C : Finset (Word n)) (i : ℕ) : ℝ := pairCount C i / (C.card : ℝ)

private theorem dist_le (x y : Word n) : hammingDist x y ≤ n := by
  simpa using (_root_.hammingDist_le_card_fintype (x := x) (y := y))

theorem pairCount_zero (C : Finset (Word n)) : pairCount C 0 = C.card := by
  unfold pairCount
  apply card_nbij' Prod.fst (fun x => (x,x))
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro x hx
    change x ∈ C at hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩, hammingDist_self x⟩
  · intro p hp
    exact Prod.ext rfl (hammingDist_eq_zero.mp (mem_filter.mp hp).2)
  · intro x _
    rfl

theorem sum_pairCount (C : Finset (Word n)) :
    ∑ i ∈ range (n+1), pairCount C i = C.card ^ 2 := by
  have h := sum_fiberwise_of_maps_to (s := C ×ˢ C) (t := range (n+1))
    (g := fun p => hammingDist p.1 p.2) (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (dist_le ..)))
    (fun _ => (1 : ℕ))
  simpa [pairCount, pow_two] using h

theorem pairCount_eq_zero_of_lt_minDist {C : Finset (Word n)} {d i : ℕ}
    (h : IsMinDistCode C d) (hi : 0 < i) (hd : i < d) : pairCount C i = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro ⟨x,y⟩ hp he
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  change hammingDist x y = i at he
  have hxy : x ≠ y := by rintro rfl; simp [hammingDist] at he; omega
  have := h x hx y hy hxy
  omega

theorem distEnum_zero {C : Finset (Word n)} (h : C.Nonempty) : distEnum C 0 = 1 := by
  simp [distEnum, pairCount_zero, h.card_ne_zero]

theorem sum_distEnum (C : Finset (Word n)) :
    ∑ i ∈ range (n+1), distEnum C i = C.card := by
  simp only [distEnum, ← sum_div, ← Nat.cast_sum, sum_pairCount, Nat.cast_pow]
  by_cases h : C.card = 0 <;> simp [h, pow_two]

theorem distEnum_eq_zero_of_lt_minDist {C : Finset (Word n)} {d i : ℕ}
    (h : IsMinDistCode C d) (hi : 0 < i) (hd : i < d) : distEnum C i = 0 := by
  simp [distEnum, pairCount_eq_zero_of_lt_minDist h hi hd]

theorem distEnum_nonneg (C : Finset (Word n)) (i : ℕ) : 0 ≤ distEnum C i := by
  unfold distEnum
  positivity

/-- Binary Krawtchouk polynomial `K_k(i; n) = ∑_{j=0}^k (-1)^j C(i, j) C(n - i, k - j)`.
Note: uses `ℕ` subtraction `n - i`, intended for `i ≤ n`. -/
def krawtchouk (n k i : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (-1 : ℝ)^j * (i.choose j : ℝ) * ((n-i).choose (k-j) : ℝ)

theorem krawtchouk_zero_left (n i : ℕ) : krawtchouk n 0 i = 1 := by simp [krawtchouk]

theorem krawtchouk_zero_right (n k : ℕ) : krawtchouk n k 0 = n.choose k := by
  unfold krawtchouk
  rw [sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]
  · simp

theorem krawtchouk_one_left {n i : ℕ} (hi : i ≤ n) :
    krawtchouk n 1 i = (n : ℝ) - 2 * i := by
  simp [krawtchouk, sum_range_succ, Nat.cast_sub hi]
  ring

/-- Bitwise XOR of two binary words of length `n`. -/
def xorWord (x y : Word n) : Word n := fun a => Bool.xor (x a) (y a)

theorem hammingNorm_xorWord (x y : Word n) :
    hammingNorm (xorWord x y) = hammingDist x y := by
  unfold hammingNorm support hammingDist _root_.hammingDist
  congr 1

private def wordOf (s : Finset (Fin n)) : Word n := fun a => decide (a ∈ s)

@[simp] private theorem support_wordOf (s : Finset (Fin n)) : support (wordOf s) = s := by
  ext; simp [support, wordOf]

@[simp] private theorem wordOf_support (x : Word n) : wordOf (support x) = x := by
  funext a
  simp [wordOf, support]

/-- The set of all length-`n` binary words of exact Hamming weight `k`. -/
def weightSphere (n k : ℕ) : Finset (Word n) := univ.filter fun x => hammingNorm x = k

/-- The Walsh character `χ_u(x) = (-1)^{⟨u, x⟩}` on `{0, 1}ⁿ`. -/
def walshChar (u x : Word n) : ℝ := (-1 : ℝ)^((support u ∩ support x).card)

private theorem walsh_prod (u x : Word n) : walshChar u x =
    ∏ a ∈ support u, (if x a then (-1 : ℝ) else 1) := by
  have h : support u ∩ support x = (support u).filter (fun a => x a = true) := by
    ext; simp [support]
  simp [walshChar, h, ← prod_filter]

theorem walshChar_xorWord (u x y : Word n) :
    walshChar u (xorWord x y) = walshChar u x * walshChar u y := by
  simp only [walsh_prod, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  cases hx : x a <;> cases hy : y a <;> simp [xorWord, hx, hy]

/-- A support with overlap of size `j` splits into two independently chosen subsets. -/
private theorem overlap_count (s : Finset (Fin n)) {j k : ℕ} (hj : j ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter (fun a => (a ∩ s).card = j)).card =
      s.card.choose j * (n-s.card).choose (k-j) := by
  let t := s.powersetCard j ×ˢ sᶜ.powersetCard (k-j)
  have split_pair (a b : Finset (Fin n)) (ha : a ⊆ s) (hb : b ⊆ sᶜ) :
      (a ∪ b) ∩ s = a ∧ (a ∪ b) \ s = b ∧ Disjoint a b := by
    refine ⟨?_, ?_, ?_⟩
    · ext i
      simp only [mem_inter, mem_union]
      grind [mem_compl]
    · ext i
      simp only [mem_sdiff, mem_union]
      grind [mem_compl]
    · exact disjoint_left.mpr fun i hi h => (mem_compl.mp (hb h)) (ha hi)
  have H : (((univ : Finset (Fin n)).powersetCard k).filter (fun a => (a ∩ s).card = j)).card = t.card := by
    apply card_nbij' (fun a => (a ∩ s, a \ s)) (fun p => p.1 ∪ p.2)
    · intro a ha
      obtain ⟨⟨_, hk⟩, hj'⟩ := (show (a ⊆ univ ∧ a.card = k) ∧ (a ∩ s).card = j by
        simpa using ha)
      have hc := card_sdiff_add_card_inter a s
      apply mem_product.mpr
      exact ⟨mem_powersetCard.mpr ⟨inter_subset_right, hj'⟩,
        mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2, by dsimp; omega⟩⟩
    · intro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨has,hac⟩ := mem_powersetCard.mp ha
      obtain ⟨hbs,hbc⟩ := mem_powersetCard.mp hb
      obtain ⟨hinter,_,hdis⟩ := split_pair a b has hbs
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_union_of_disjoint hdis, hac, hbc]; omega⟩, (congrArg Finset.card hinter).trans hac⟩
    · intro a _
      ext; simp; tauto
    · intro ⟨a,b⟩ hp
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      obtain ⟨hi,hd,_⟩ := split_pair a b (mem_powersetCard.mp ha).1 (mem_powersetCard.mp hb).1
      exact Prod.ext hi hd
  simpa [t, card_powersetCard, card_compl] using H

theorem krawtchouk_character_sum (x : Word n) (k : ℕ) :
    ∑ u ∈ weightSphere n k, walshChar u x = krawtchouk n k (hammingNorm x) := by
  let S := (univ : Finset (Fin n)).powersetCard k
  let g := fun a : Finset (Fin n) => (a ∩ support x).card
  calc
    _ = ∑ a ∈ S, (-1 : ℝ)^(g a) := by
      apply sum_bij' (fun u _ => support u) (fun a _ => wordOf a)
      · intro u hu
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hu).2⟩
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _, by simpa [hammingNorm] using (mem_powersetCard.mp ha).2⟩
      · simp
      · simp
      · intros; rfl
    _ = ∑ j ∈ range (k+1), ∑ a ∈ S with g a = j, (-1 : ℝ)^(g a) := by
      symm
      apply sum_fiberwise_of_maps_to
      intro a ha
      have := card_le_card (inter_subset_left (s₁ := a) (s₂ := support x))
      have := (mem_powersetCard.mp ha).2
      exact mem_range.mpr (by dsimp [g]; omega)
    _ = _ := by
      apply sum_congr rfl
      intro j hj
      rw [sum_congr rfl (g := fun _ => (-1 : ℝ)^j) (fun a ha => by rw [(mem_filter.mp ha).2])]
      simp [S, g, overlap_count _ (Nat.le_of_lt_succ (mem_range.mp hj)), hammingNorm]
      ring

/-- **Delsarte pair-character identity** for arbitrary (not necessarily linear) binary codes
`C ⊆ {0, 1}ⁿ`: the Krawtchouk transform of the pair counts `pairCount C i` equals the sum of
squared Walsh character sums over `weightSphere n k`. (This generalizes the dual weight
transform to nonlinear codes; it does not assume `C` is linear or construct a dual code `C⊥`.) -/
theorem macwilliams_dual_identity (C : Finset (Word n)) (k : ℕ) :
    ∑ i ∈ range (n+1), krawtchouk n k i * (pairCount C i : ℝ) =
      ∑ u ∈ weightSphere n k, (∑ x ∈ C, walshChar u x)^2 := by
  let g := fun p : Word n × Word n => hammingDist p.1 p.2
  calc
    _ = ∑ i ∈ range (n+1), ∑ p ∈ C ×ˢ C with g p = i, krawtchouk n k (g p) := by
      apply sum_congr rfl
      intro i _
      rw [sum_congr rfl (g := fun _ => krawtchouk n k i) (fun p hp => by rw [(mem_filter.mp hp).2])]
      simp [pairCount, g, mul_comm]
    _ = ∑ p ∈ C ×ˢ C, krawtchouk n k (g p) :=
      sum_fiberwise_of_maps_to (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (dist_le ..))) _
    _ = ∑ p ∈ C ×ˢ C, ∑ u ∈ weightSphere n k, walshChar u p.1 * walshChar u p.2 := by
      simp only [g, ← hammingNorm_xorWord, ← krawtchouk_character_sum, walshChar_xorWord]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      simp [sum_product, pow_two, mul_sum, mul_comm]

theorem macwilliams_dual_nonneg (C : Finset (Word n)) (k : ℕ) :
    0 ≤ ∑ i ∈ range (n+1), krawtchouk n k i * (pairCount C i : ℝ) := by
  rw [macwilliams_dual_identity]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem delsarte_dual_nonneg (C : Finset (Word n)) (k : ℕ) :
    0 ≤ ∑ i ∈ range (n+1), krawtchouk n k i * distEnum C i := by
  simp only [distEnum, ← mul_div_assoc, ← sum_div]
  exact div_nonneg (macwilliams_dual_nonneg ..) (Nat.cast_nonneg _)

/-- Krawtchouk expansion `F(i) = ∑_{k=0}^n f(k) K_k(i; n)` of a coefficient function `f`. -/
def krawtchoukEval (n : ℕ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), f k * krawtchouk n k i

theorem krawtchoukEval_zero (n : ℕ) (f : ℕ → ℝ) :
    krawtchoukEval n f 0 = ∑ k ∈ range (n+1), f k * (n.choose k : ℝ) := by
  simp [krawtchoukEval, krawtchouk_zero_right]

/-- **Weak-duality Delsarte LP bound** (multiplicative form): for any arbitrary binary code `C`
with minimum distance `d` and any dual certificate `f ≥ 0` whose Krawtchouk expansion satisfies
`F(i) ≤ 0` on `[d, n]`, we have `f(0) * |C| ≤ F(0)`. (Weak-duality certificate; does not solve
the primal LP.) -/
theorem delsarte_lp_bound_mul {C : Finset (Word n)} {d : ℕ} {f : ℕ → ℝ}
    (h : IsMinDistCode C d) (hf : ∀ k ∈ range (n+1), 0 ≤ f k)
    (hs : ∀ i ∈ range (n+1), d ≤ i → krawtchoukEval n f i ≤ 0) :
    f 0 * C.card ≤ krawtchoukEval n f 0 := by
  obtain he | hc := C.eq_empty_or_nonempty
  · subst C
    simp only [card_empty, Nat.cast_zero, mul_zero, krawtchoukEval_zero]
    exact sum_nonneg fun k hk => mul_nonneg (hf k hk) (Nat.cast_nonneg _)
  let R := range (n+1)
  have hz : 0 ∈ R := by simp [R]
  calc
    _ = f 0 * ∑ i ∈ R, krawtchouk n 0 i * distEnum C i := by
      simp [R, krawtchouk_zero_left, sum_distEnum]
    _ ≤ ∑ k ∈ R, f k * ∑ i ∈ R, krawtchouk n k i * distEnum C i :=
      single_le_sum (fun k hk => mul_nonneg (hf k hk) (delsarte_dual_nonneg C k)) hz
    _ = ∑ i ∈ R, krawtchoukEval n f i * distEnum C i := by
      simp only [mul_sum, krawtchoukEval, sum_mul, mul_assoc, R]
      exact sum_comm
    _ ≤ ∑ i ∈ R, if i = 0 then krawtchoukEval n f 0 else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hz' : i = 0
      · simp [hz', distEnum_zero hc]
      · simp only [ite_eq_right hz']
        by_cases hd : d ≤ i
        · exact mul_nonpos_of_nonpos_of_nonneg (hs i hi hd) (distEnum_nonneg ..)
        · simp [distEnum_eq_zero_of_lt_minDist h (Nat.pos_of_ne_zero hz') (by omega : i < d)]
    _ = _ := by simp [hz]

/-- **Weak-duality Delsarte LP bound**: `|C| ≤ F(0) / f(0)` whenever `f(0) > 0`, `f ≥ 0`, and
`F(i) ≤ 0` for `d ≤ i ≤ n`. -/
theorem delsarte_lp_bound {C : Finset (Word n)} {d : ℕ} {f : ℕ → ℝ}
    (h : IsMinDistCode C d) (h₀ : 0 < f 0) (hf : ∀ k ∈ range (n+1), 0 ≤ f k)
    (hs : ∀ i ∈ range (n+1), d ≤ i → krawtchoukEval n f i ≤ 0) :
    (C.card : ℝ) ≤ krawtchoukEval n f 0 / f 0 := by
  apply (le_div_iff₀ h₀).mpr
  simpa [mul_comm] using delsarte_lp_bound_mul h hf hs

/-- **Basic Plotkin bound (real form)**: `|C| ≤ 2d / (2d - n)` for `2d > n`, obtained as the
degree-1 specialization of `delsarte_lp_bound`. (Basic form, not the sharper even-code
`2 ⌊d / (2d - n)⌋` refinement.) -/
theorem plotkin_bound_real {C : Finset (Word n)} {d : ℕ}
    (h : IsMinDistCode C d) (hd : n < 2*d) :
    (C.card : ℝ) ≤ 2*d / (2*d - (n : ℝ)) := by
  let A : ℝ := 2*d - (n : ℝ)
  have hA : 0 < A := sub_pos.mpr (by exact_mod_cast hd)
  let f := fun k : ℕ => (if k = 0 then A else 0) + (if k = 1 then (1 : ℝ) else 0)
  have hf₀ : f 0 = A := by simp [f]
  have heval (i : ℕ) (hi : i ≤ n) : krawtchoukEval n f i = 2*d - 2*i := by
    by_cases hn : n = 0
    · subst n
      have : i = 0 := by omega
      simp [this, krawtchoukEval, f, A, krawtchouk_zero_left]
    · have hone : 1 ∈ range (n+1) := mem_range.mpr (by omega)
      simp [krawtchoukEval, f, add_mul, sum_add_distrib, ite_mul, hone, krawtchouk_zero_left,
        krawtchouk_one_left hi, A]
  have hf (k : ℕ) : 0 ≤ f k := by unfold f; split_ifs <;> linarith
  have hb := delsarte_lp_bound h (hf₀.symm ▸ hA) (fun k _ => hf k) (fun i hi hdi => by
    rw [heval i (by simpa using mem_range.mp hi)]
    have : (d : ℝ) ≤ i := by exact_mod_cast hdi
    linarith)
  simpa [heval 0 (Nat.zero_le _), hf₀, A] using hb

/-- **Basic Plotkin bound (`ℕ` floor form)**: `|C| ≤ ⌊2d / (2d - n)⌋` for `2d > n`. -/
theorem plotkin_bound_nat {C : Finset (Word n)} {d : ℕ}
    (h : IsMinDistCode C d) (hd : n < 2*d) : C.card ≤ 2*d / (2*d-n) := by
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have hp : 0 < 2*(d : ℝ) - n := sub_pos.mpr (by exact_mod_cast hd)
  have H := (le_div_iff₀ hp).mp (plotkin_bound_real h hd)
  exact_mod_cast (show (C.card : ℝ) * ((2*d-n : ℕ) : ℝ) ≤ ((2*d : ℕ) : ℝ) by
    simpa [Nat.cast_sub hd.le] using H)


theorem singleton_bound {C : Finset (Word n)} {d : ℕ} (h : IsMinDistCode C d)
    (hd : 1 ≤ d) (hdn : d ≤ n+1) : C.card ≤ 2^(n+1-d) := by
  let m := n+1-d
  have hm : m ≤ n := by dsimp [m]; omega
  let e : Fin m ↪ Fin n := ⟨Fin.castLE hm, fun _ _ he => Fin.ext (congrArg (Fin.val (n := n)) he)⟩
  let s := univ.map e
  let project := fun x : Word n => fun j : Fin m => x (e j)
  have H := card_le_card_of_injOn (t := univ) (s := C) project (fun _ _ => mem_univ _) (by
    intro x hx y hy he
    by_contra hne
    have hdist := h x hx y hy hne
    have sub : (univ.filter fun j => x j ≠ y j) ⊆ sᶜ := by
      intro j hj
      apply mem_compl.mpr
      intro hmem
      obtain ⟨a,_,rfl⟩ := mem_map.mp hmem
      exact (mem_filter.mp hj).2 (congrFun he a)
    have hc := card_le_card sub
    change d ≤ (univ.filter fun j => x j ≠ y j).card at hdist
    simp only [s, card_compl, card_map, card_univ, Fintype.card_fin, m] at hc
    omega)
  simpa [m] using H

/-- The closed Hamming ball of radius `r` centered at `x` in `{0, 1}ⁿ`. -/
def hammingBall (n : ℕ) (x : Word n) (r : ℕ) : Finset (Word n) :=
  univ.filter fun y => hammingDist x y ≤ r

/-- The volume `∑_{j=0}^r C(n, j)` of a closed Hamming ball of radius `r` in `{0, 1}ⁿ`. -/
def hammingBallVol (n r : ℕ) : ℕ := ∑ j ∈ range (r+1), n.choose j

private theorem xor_cancel (x y : Word n) : xorWord x (xorWord x y) = y := by
  funext j
  simp [xorWord]

theorem card_hammingBall (n : ℕ) (x : Word n) (r : ℕ) :
    (hammingBall n x r).card = hammingBallVol n r := by
  have fiber (j : ℕ) : (univ.filter fun y : Word n => hammingDist x y = j).card = n.choose j := by
    trans ((univ : Finset (Fin n)).powersetCard j).card
    swap
    · simp [card_powersetCard]
    apply card_nbij' (fun y => support (xorWord x y)) (fun a => xorWord x (wordOf a))
    · intro y hy
      exact mem_powersetCard.mpr ⟨subset_univ _, (hammingNorm_xorWord x y).trans (mem_filter.mp hy).2⟩
    · intro a ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [← hammingNorm_xorWord, xor_cancel, hammingNorm, support_wordOf]
      exact (mem_powersetCard.mp ha).2
    · intro y _
      simp [xor_cancel]
    · intro a _
      simp [xor_cancel]
  have H := sum_fiberwise_eq_sum_filter (univ : Finset (Word n)) (range (r+1))
    (hammingDist x) (fun _ => (1 : ℕ))
  simpa [hammingBall, hammingBallVol, fiber, Nat.lt_succ_iff] using H.symm

theorem hamming_sphere_packing_bound {C : Finset (Word n)} {d t : ℕ}
    (h : IsMinDistCode C d) (ht : 2*t+1 ≤ d) : C.card * hammingBallVol n t ≤ 2^n := by
  have hd : (C : Set (Word n)).PairwiseDisjoint (fun x => hammingBall n x t) := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro z hzx hzy
    have hxz := (mem_filter.mp hzx).2
    have hyz := (mem_filter.mp hzy).2
    change hammingDist x z ≤ t at hxz
    change hammingDist y z ≤ t at hyz
    have H := h x hx y hy hxy
    have T := hammingDist_triangle_right x y z
    change hammingDist x y ≤ hammingDist x z + hammingDist y z at T
    omega
  have H := card_le_univ (C.biUnion (fun x => hammingBall n x t))
  simpa [card_biUnion hd, card_hammingBall] using H

theorem hamming_sphere_packing_bound_real {C : Finset (Word n)} {d t : ℕ}
    (h : IsMinDistCode C d) (ht : 2*t+1 ≤ d) :
    (C.card : ℝ) ≤ (2 : ℝ)^n / (hammingBallVol n t : ℝ) := by
  have H : n.choose 0 ≤ hammingBallVol n t :=
    single_le_sum (f := n.choose) (fun _ _ => Nat.zero_le _) (by simp)
  have hv : 0 < hammingBallVol n t := by
    rw [Nat.choose_zero_right] at H
    omega
  apply (le_div_iff₀ (by exact_mod_cast hv)).mpr
  exact_mod_cast hamming_sphere_packing_bound h ht

theorem hamming_bound {C : Finset (Word n)} {d : ℕ} (h : IsMinDistCode C d)
    (hd : 1 ≤ d) : C.card * hammingBallVol n ((d-1)/2) ≤ 2^n :=
  hamming_sphere_packing_bound h (by omega)

end

/-!
## Axiom Audit Note
All 26 public theorems in `DelsarteLPCore` are verified via `#print axioms` under
`leanprover/lean4:v4.35.0` to depend strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

end DelsarteLPCore
