import Mathlib

/-!
# Ruzsa Triangle Inequality, Petridis's Lemma, and Plünnecke–Ruzsa Inequalities

This file gives a self-contained formalization of the Ruzsa triangle inequality,
Petridis's (2012) elementary proof of the Plünnecke–Ruzsa inequality, and the
quadratic sumset/difference-set bounds in an abelian group.

## Main results
- `ruzsa_triangle_inequality`, `ruzsa_triangle_sum`, `ruzsa_triangle_inequality_real`:
  Ruzsa's triangle inequality `|U| · |V - W| ≤ |U - V| · |U - W|` and its sumset/real forms.
- `ruzsa_sum_diff_sq`, `ruzsa_diff_sum_sq`:
  The quadratic comparison bounds `|A| · |A - A| ≤ |A + A|²` and `|A| · |A + A| ≤ |A - A|²`.
- `exists_petridis_minimizer`, `petridis_lemma`, `petridis_iterSum_nat`:
  Petridis's (2012) minimizer lemma (`|X + B + C| · |X| ≤ |X + B| · |X + C|`) and its
  iterated-sumset form.
- `plunnecke_ruzsa_exists_subset`, `plunnecke_ruzsa_sumset`, `plunnecke_ruzsa_diff`,
  `plunnecke_ruzsa_doubling`:
  The Plünnecke–Ruzsa subset, `k`-fold sumset, difference-set, and doubling bounds.

## Note on Mathlib
Mathlib's `Mathlib.Combinatorics.Additive.PluenneckeRuzsa` proves the same theorems;
this module is an independent, self-contained formalization tailored to downstream
additive-combinatorics modules.
-/

open scoped Pointwise

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PlunneckeRuzsaCore

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Ruzsa's triangle inequality: `|U| · |V - W| ≤ |U - V| · |U - W|`. -/
theorem ruzsa_triangle_inequality (U V W : Finset G) :
    U.card * (V - W).card ≤ (U - V).card * (U - W).card := by
  classical
  have reps (x : G) : ∃ v w : G, x ∈ V - W → v ∈ V ∧ w ∈ W ∧ v - w = x := by
    by_cases hx : x ∈ V - W
    · obtain ⟨v, hv, w, hw, he⟩ := Finset.mem_sub.mp hx
      exact ⟨v, w, fun _ => ⟨hv, hw, he⟩⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose v w hrep using reps
  let f (p : G × G) := (p.1 - v p.2, p.1 - w p.2)
  rw [← Finset.card_product, ← Finset.card_product]
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    obtain ⟨hu, hx⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr
      ⟨Finset.sub_mem_sub hu (hrep _ hx).1, Finset.sub_mem_sub hu (hrep _ hx).2.1⟩
  · rintro ⟨u, x⟩ hp ⟨t, y⟩ hq he
    have recover (a z : G) (hz : z ∈ V - W) : (a - w z) - (a - v z) = z := by
      calc
        _ = v z - w z := by abel
        _ = z := (hrep z hz).2.2
    have h₁ : u - v x = t - v y := congrArg Prod.fst he
    have h₂ : u - w x = t - w y := congrArg Prod.snd he
    have hxy : x = y := calc
      x = (u - w x) - (u - v x) := (recover u x (Finset.mem_product.mp hp).2).symm
      _ = (t - w y) - (t - v y) := by rw [h₁, h₂]
      _ = y := recover t y (Finset.mem_product.mp hq).2
    subst y
    exact Prod.ext (sub_left_inj.mp h₁) rfl

/-- Sumset form of Ruzsa's triangle inequality: `|U| · |V + W| ≤ |U - V| · |U + W|`. -/
theorem ruzsa_triangle_sum (U V W : Finset G) :
    U.card * (V + W).card ≤ (U - V).card * (U + W).card := by
  simpa only [sub_eq_add_neg, neg_neg] using ruzsa_triangle_inequality U V (-W)

private theorem triangle_with_sums (U V W : Finset G) :
    U.card * (V - W).card ≤ (U + V).card * (U + W).card := by
  have negDiff (T : Finset G) : -U - T = -(U + T) := by
    rw [sub_eq_add_neg, neg_add_rev, add_comm]
  simpa only [negDiff, Finset.card_neg] using ruzsa_triangle_inequality (-U) V W

/-- Difference-set bound from the sumset: `|A| · |A - A| ≤ |A + A|²`. -/
theorem ruzsa_sum_diff_sq (A : Finset G) :
    A.card * (A - A).card ≤ (A + A).card ^ 2 := by
  simpa only [pow_two] using triangle_with_sums A A A

/-- Real-valued version of Ruzsa's triangle inequality. -/
theorem ruzsa_triangle_inequality_real (U V W : Finset G) :
    (U.card : ℝ) * (V - W).card ≤ ((U - V).card : ℝ) * (U - W).card := by
  exact_mod_cast ruzsa_triangle_inequality U V W

/-- A nonempty subset `X ⊆ A` minimizing the expansion ratio `|X + B| / |X|`. -/
def IsPetridisMinimizer (A B X : Finset G) : Prop :=
  X ⊆ A ∧ X.Nonempty ∧ ∀ Y ⊆ A, Y.Nonempty →
    (X + B).card * Y.card ≤ (Y + B).card * X.card

/-- The Petridis minimality inequality extends to all subsets `Y ⊆ A`, including `Y = ∅`. -/
theorem IsPetridisMinimizer.le_all {A B X : Finset G} (h : IsPetridisMinimizer A B X)
    {Y : Finset G} (hY : Y ⊆ A) :
    (X + B).card * Y.card ≤ (Y + B).card * X.card := by
  rcases Y.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact h.2.2 Y hY hn

/-- Every nonempty finite set `A` contains a Petridis minimizer for addition of `B`. -/
theorem exists_petridis_minimizer (A B : Finset G) (hA : A.Nonempty) :
    ∃ X, IsPetridisMinimizer A B X := by
  classical
  let S := A.powerset.filter Finset.Nonempty
  have memS (Y : Finset G) : Y ∈ S ↔ Y ⊆ A ∧ Y.Nonempty := by
    simp [S]
  obtain ⟨X, hX, hmin⟩ := Finset.exists_min_image S
    (fun Y => ((Y + B).card : ℚ) / Y.card) ⟨A, (memS A).2 ⟨Finset.Subset.rfl, hA⟩⟩
  obtain ⟨hsub, hn⟩ := (memS X).1 hX
  refine ⟨X, hsub, hn, fun Y hY hne => ?_⟩
  have h := hmin Y ((memS Y).2 ⟨hY, hne⟩)
  have hxpos : (0 : ℚ) < X.card := by exact_mod_cast hn.card_pos
  have hypos : (0 : ℚ) < Y.card := by exact_mod_cast hne.card_pos
  exact_mod_cast (div_le_div_iff₀ hxpos hypos).mp h

/-- Count the overlap with the newly inserted translate in its original coordinates. -/
private theorem card_add_insert (S C : Finset G) (c : G) :
    (S + insert c C).card + (S.filter (fun x => x + c ∈ S + C)).card =
      (S + C).card + S.card := by
  let Z := S.filter (fun x => x + c ∈ S + C)
  have overlap : (S + C) ∩ (S + {c}) = Z + {c} := by
    ext y
    constructor
    · intro hy
      obtain ⟨hold, hnew⟩ := Finset.mem_inter.mp hy
      obtain ⟨x, hx, t, ht, rfl⟩ := Finset.mem_add.mp hnew
      obtain rfl := Finset.mem_singleton.mp ht
      exact Finset.add_mem_add (Finset.mem_filter.mpr ⟨hx, hold⟩) (Finset.mem_singleton_self _)
    · intro hy
      obtain ⟨x, hx, t, ht, rfl⟩ := Finset.mem_add.mp hy
      obtain rfl := Finset.mem_singleton.mp ht
      obtain ⟨hs, hold⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hold, Finset.add_mem_add hs (Finset.mem_singleton_self _)⟩
  have hins : insert c C = C ∪ {c} := by ext x; simp
  simpa only [hins, Finset.add_union, overlap, Finset.card_add_singleton, Z] using
    Finset.card_union_add_card_inter (S + C) (S + {c})

/-- Petridis's lemma (2012): if `X ⊆ A` minimizes `|X + B| / |X|`, then
`|X + B + C| · |X| ≤ |X + B| · |X + C|` for every finite set `C`. -/
theorem petridis_lemma {A B X : Finset G} (h : IsPetridisMinimizer A B X) (C : Finset G) :
    (X + B + C).card * X.card ≤ (X + B).card * (X + C).card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert c C _ ih =>
    let Z := X.filter (fun x => x + c ∈ X + C)
    have hZ : Z ⊆ X := Finset.filter_subset _ _
    have hmin := h.le_all (hZ.trans h.1)
    have hx : (X + insert c C).card + Z.card = (X + C).card + X.card :=
      card_add_insert X C c
    have hsub : Z + B ⊆ (X + B).filter (fun y => y + c ∈ X + B + C) := by
      intro y hy
      obtain ⟨x, hz, b, hb, rfl⟩ := Finset.mem_add.mp hy
      obtain ⟨x', hx', d, hd, he⟩ := Finset.mem_add.mp (Finset.mem_filter.mp hz).2
      refine Finset.mem_filter.mpr ⟨Finset.add_mem_add (hZ hz) hb, ?_⟩
      refine Finset.mem_add.mpr ⟨x' + b, Finset.add_mem_add hx' hb, d, hd, ?_⟩
      calc
        x' + b + d = (x' + d) + b := by ac_rfl
        _ = x + b + c := by rw [he]; ac_rfl
    have hb : (X + B + insert c C).card + (Z + B).card ≤ (X + B + C).card + (X + B).card :=
      (Nat.add_le_add_left (Finset.card_le_card hsub) _).trans_eq (card_add_insert (X + B) C c)
    have hstep := Nat.mul_le_mul_right X.card hb
    have hcount := congrArg (fun n => (X + B).card * n) hx
    simp only [Nat.add_mul, Nat.mul_add] at hstep hcount
    omega

/-- `iterSum B k` is the `k`-fold sumset `kB = B + ⋯ + B`, with `iterSum B 0 = {0}`
(including when `B = ∅`). -/
def iterSum (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | k + 1 => iterSum B k + B

/-- The zero-fold sumset is `{0}`. -/
@[simp] theorem iterSum_zero (B : Finset G) : iterSum B 0 = {0} := rfl

/-- Unfolding lemma for the `(k + 1)`-fold sumset. -/
theorem iterSum_succ (B : Finset G) (k : ℕ) :
    iterSum B (k + 1) = iterSum B k + B := rfl

/-- The `1`-fold sumset of `B` is `B` itself. -/
@[simp] theorem iterSum_one (B : Finset G) : iterSum B 1 = B := by
  change (0 : Finset G) + B = B
  exact zero_add B

/-- Iterated sumsets are additive in the iteration count: `(k + l)B = kB + lB`. -/
theorem iterSum_add (B : Finset G) (k l : ℕ) :
    iterSum B (k + l) = iterSum B k + iterSum B l := by
  induction l with
  | zero => simp [Finset.singleton_zero]
  | succ l ih => rw [Nat.add_succ, iterSum_succ, ih, iterSum_succ, add_assoc]

/-- Natural-number form of the iterated Petridis bound:
`|X + kB| · |X|^k ≤ |X + B|^k · |X|`. -/
theorem petridis_iterSum_nat {A B X : Finset G} (h : IsPetridisMinimizer A B X) (k : ℕ) :
    (X + iterSum B k).card * X.card ^ k ≤ (X + B).card ^ k * X.card := by
  induction k with
  | zero => simp [Finset.singleton_zero]
  | succ k ih =>
    have step : (X + iterSum B (k + 1)).card * X.card ≤ (X + B).card * (X + iterSum B k).card := by
      simpa only [iterSum_succ, add_left_comm, add_assoc, add_comm] using
        petridis_lemma h (iterSum B k)
    calc
      _ = ((X + iterSum B (k + 1)).card * X.card) * X.card ^ k := by rw [pow_succ]; ac_rfl
      _ ≤ ((X + B).card * (X + iterSum B k).card) * X.card ^ k := Nat.mul_le_mul_right _ step
      _ = (X + B).card * ((X + iterSum B k).card * X.card ^ k) := Nat.mul_assoc _ _ _
      _ ≤ (X + B).card * ((X + B).card ^ k * X.card) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ac_rfl

private theorem growth_nonneg {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : ((A + B).card : ℝ) ≤ K * A.card) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hK) (by exact_mod_cast hA.card_pos)

/-- Plünnecke–Ruzsa subset form: if `|A + B| ≤ K · |A|` with `A` nonempty, there exists a
nonempty subset `X ⊆ A` satisfying `|X + kB| ≤ K^k · |X|` for all `k`. -/
theorem plunnecke_ruzsa_exists_subset {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : ((A + B).card : ℝ) ≤ K * A.card) :
    ∃ X ⊆ A, X.Nonempty ∧ ∀ k : ℕ, ((X + iterSum B k).card : ℝ) ≤ K ^ k * X.card := by
  obtain ⟨X, hX⟩ := exists_petridis_minimizer A B hA
  have hmin : ((X + B).card : ℝ) * A.card ≤ ((A + B).card : ℝ) * X.card := by
    exact_mod_cast hX.le_all (Y := A) Finset.Subset.rfl
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.2.1.card_pos
  have hg : ((X + B).card : ℝ) ≤ K * X.card := by
    apply le_of_mul_le_mul_right _ hApos
    calc
      _ ≤ ((A + B).card : ℝ) * X.card := hmin
      _ ≤ (K * A.card) * X.card := mul_le_mul_of_nonneg_right hK hXpos.le
      _ = _ := by ring
  refine ⟨X, hX.1, hX.2.1, fun k => ?_⟩
  have hnat : ((X + iterSum B k).card : ℝ) * (X.card : ℝ) ^ k ≤
      ((X + B).card : ℝ) ^ k * X.card := by exact_mod_cast petridis_iterSum_nat hX k
  apply le_of_mul_le_mul_right _ (pow_pos hXpos k)
  calc
    _ ≤ ((X + B).card : ℝ) ^ k * X.card := hnat
    _ ≤ (K * X.card) ^ k * X.card :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hg k) hXpos.le
    _ = _ := by rw [mul_pow]; ring

/-- Plünnecke–Ruzsa sumset bound: `|kB| ≤ K^k · |A|` whenever `|A + B| ≤ K · |A|`. -/
theorem plunnecke_ruzsa_sumset {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : ((A + B).card : ℝ) ≤ K * A.card) (k : ℕ) :
    ((iterSum B k).card : ℝ) ≤ K ^ k * A.card := by
  obtain ⟨X, hsub, hn, h⟩ := plunnecke_ruzsa_exists_subset hA hK
  calc
    _ ≤ ((X + iterSum B k).card : ℝ) := by exact_mod_cast Finset.card_le_card_add_left hn
    _ ≤ K ^ k * X.card := h k
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub)
      (pow_nonneg (growth_nonneg hA hK) k)

/-- Plünnecke–Ruzsa difference-set bound: `|kB - lB| ≤ K^(k + l) · |A|` whenever
`|A + B| ≤ K · |A|`. -/
theorem plunnecke_ruzsa_diff {A B : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : ((A + B).card : ℝ) ≤ K * A.card) (k l : ℕ) :
    ((iterSum B k - iterSum B l).card : ℝ) ≤ K ^ (k + l) * A.card := by
  obtain ⟨X, hsub, hn, h⟩ := plunnecke_ruzsa_exists_subset hA hK
  have hpos : (0 : ℝ) < X.card := by exact_mod_cast hn.card_pos
  have hkn := growth_nonneg hA hK
  have htri : (X.card : ℝ) * (iterSum B k - iterSum B l).card ≤
      ((X + iterSum B k).card : ℝ) * (X + iterSum B l).card := by
    exact_mod_cast triangle_with_sums X (iterSum B k) (iterSum B l)
  apply le_trans _ (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hsub :
    (X.card : ℝ) ≤ A.card) (pow_nonneg hkn (k + l)))
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ ((X + iterSum B k).card : ℝ) * (X + iterSum B l).card := htri
    _ ≤ (K ^ k * X.card) * (K ^ l * X.card) :=
      mul_le_mul (h k) (h l) (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hkn _) hpos.le)
    _ = _ := by rw [pow_add]; ring

/-- Plünnecke–Ruzsa doubling bound: `|kA - lA| ≤ K^(k + l) · |A|` whenever
`|A + A| ≤ K · |A|`. -/
theorem plunnecke_ruzsa_doubling {A : Finset G} {K : ℝ} (hA : A.Nonempty)
    (hK : ((A + A).card : ℝ) ≤ K * A.card) (k l : ℕ) :
    ((iterSum A k - iterSum A l).card : ℝ) ≤ K ^ (k + l) * A.card :=
  plunnecke_ruzsa_diff hA hK k l

/-- Sumset bound from the difference set: `|A| · |A + A| ≤ |A - A|²`. -/
theorem ruzsa_diff_sum_sq (A : Finset G) :
    A.card * (A + A).card ≤ (A - A).card ^ 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hn
  · simp
  have hp : (0 : ℝ) < A.card := by exact_mod_cast hn.card_pos
  let K : ℝ := (A - A).card / (A.card : ℝ)
  have hg : (((-A) + A).card : ℝ) ≤ K * (-A).card := by
    dsimp only [K]
    rw [Finset.card_neg, add_comm (-A), ← sub_eq_add_neg, div_mul_cancel₀ _ hp.ne']
  have h := plunnecke_ruzsa_sumset hn.neg hg 2
  have h₂ : iterSum A 2 = A + A := (iterSum_succ A 1).trans (by rw [iterSum_one])
  rw [h₂, Finset.card_neg] at h
  dsimp [K] at h
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hp 2)] at h
  have h' : (A.card : ℝ) * (A + A).card ≤ ((A - A).card : ℝ) ^ 2 := by
    apply le_of_mul_le_mul_right _ hp
    calc
      _ = ((A + A).card : ℝ) * (A.card : ℝ) ^ 2 := by ring
      _ ≤ _ := h
  exact_mod_cast h'

end PlunneckeRuzsaCore
