import Mathlib

/-!
# Lew's Higher-Dimensional Brouwer Conjecture at High Indices (All Dimensions `r ≥ 2`)

Machine-verified Lean 4.33.1 + Mathlib formalization of `LEW_ALL_DIMENSIONS.md`:
for every dimension `r ≥ 2`, every `n ≥ r + 1`, every `r`-simplex family
`F : Finset (KSub n (r + 1))` on `Fin n` with upper `(r-1)`-Laplacian
`L_F = B_F * B_Fᵀ` acting on `KSub n r` (and `R = (n - 1).choose r`):

1. `lew_moment_bound_general`: For all `1 ≤ k ≤ R`,
     `S_k(L_F) - |F| ≤ n * k * ((r - 1) * R + k) / (r * R + k)`.
2. `lew_high_indices_general`: For all `k ≥ 1` with `k^2 + a * k + b ≥ 0`
   (where `a = r * R + 2 * r - 1 - 2 * n`, `b = R * (r * (2 * r - 1) - 2 * n * (r - 1))`),
     `S_k(L_F) ≤ |F| + k * (k - 1) / 2 + r * k`.
3. `lew_high_indices_general_strict`: Strict inequality whenever `k ≥ 1` and `k^2 + a * k + b > 0`.
4. `lew_high_indices_from_cone_dim`: Every `k ≥ (n - 2).choose (r - 1)` satisfies `k^2 + a * k + b ≥ 0`,
   hence satisfies Lew's Conjecture 1.5 unconditionally.

No `sorry`, no custom axioms (only `[propext, Classical.choice, Quot.sound]`).
-/

open scoped BigOperators Matrix
open Matrix

namespace LewAllDimensions

/-! ## Section 0: Simplices, Signed & Unsigned Boundary Matrices, Upper Laplacian -/

/-- `j`-element subsets of `Fin n`. -/
abbrev KSub (n j : ℕ) := { s : Finset (Fin n) // s.card = j }

/-- Dimension `R = (n - 1).choose r` of the cycle space `im B`. -/
def Rdim (n r : ℕ) : ℕ := (n - 1).choose r

/-- Cardinality of `KSub n j` equals `n.choose j`. -/
private lemma card_KSub (n j : ℕ) : Fintype.card (KSub n j) = n.choose j := by
  have h1 : Fintype.card (KSub n j) =
      Fintype.card { s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard j } :=
    Fintype.card_congr
      { toFun := fun s => ⟨s.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.2⟩⟩
        invFun := fun s => ⟨s.1, (Finset.mem_powersetCard.1 s.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [h1, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- `(r + 1) * n.choose (r + 1) = n * (n - 1).choose r` for `1 ≤ n`. -/
private lemma succ_mul_choose_eq {n r : ℕ} (hn : 1 ≤ n) :
    (r + 1) * n.choose (r + 1) = n * (n - 1).choose r := by
  cases n with
  | zero => omega
  | succ m =>
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq m r).symm

/-- Real-cast version: `(r + 1) * |KSub n (r + 1)| = n * Rdim n r`. -/
private lemma succ_card_KSub_eq_n_R {n r : ℕ} (hn : 1 ≤ n) :
    ((r : ℝ) + 1) * (Fintype.card (KSub n (r + 1)) : ℝ) = (n : ℝ) * (Rdim n r : ℝ) := by
  have h : (r + 1) * Fintype.card (KSub n (r + 1)) = n * Rdim n r := by
    rw [card_KSub, Rdim]
    exact succ_mul_choose_eq hn
  exact_mod_cast h

/-- Position (rank) of `v` in `s`: number of elements of `s` strictly less than `v`. -/
def posIn {n : ℕ} (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (s.filter (· < v)).card

/-- Unsigned inclusion matrix `Cmat n j : Matrix (KSub n j) (KSub n (j + 1)) ℝ`. -/
def Cmat (n j : ℕ) : Matrix (KSub n j) (KSub n (j + 1)) ℝ :=
  fun e t => if e.1 ⊆ t.1 then 1 else 0

/-- Signed simplicial boundary matrix `Bmat n r : Matrix (KSub n r) (KSub n (r + 1)) ℝ`. -/
def Bmat (n r : ℕ) : Matrix (KSub n r) (KSub n (r + 1)) ℝ :=
  fun e t => ∑ v ∈ t.1, if t.1.erase v = e.1 then (-1 : ℝ) ^ (posIn t.1 v) else 0

/-- Upper `(r-1)`-Laplacian `L_F = B_F * B_Fᵀ` of an `r`-simplex family `F : Finset (KSub n (r + 1))`. -/
def lapSimp {n r : ℕ} (F : Finset (KSub n (r + 1))) : Matrix (KSub n r) (KSub n r) ℝ :=
  fun e1 e2 => ∑ t ∈ F, Bmat n r e1 t * Bmat n r e2 t

private lemma lapSimp_isHermitian {n r : ℕ} (F : Finset (KSub n (r + 1))) :
    (lapSimp F).IsHermitian := by
  ext e1 e2
  simp [Matrix.conjTranspose_apply, lapSimp, mul_comm]

private lemma lapSimp_posSemidef {n r : ℕ} (F : Finset (KSub n (r + 1))) :
    (lapSimp F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨lapSimp_isHermitian F, fun x => ?_⟩
  simp only [star_trivial, dotProduct, mulVec, lapSimp, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ e1 : KSub n r,
      ∑ t ∈ F, ∑ e2 : KSub n r, x e1 * (Bmat n r e1 t * Bmat n r e2 t * x e2) =
      ∑ t ∈ F, (x e1 * Bmat n r e1 t) * (∑ e2 : KSub n r, Bmat n r e2 t * x e2) := by
    intro e1; apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _; ring
  calc 0 ≤ ∑ t ∈ F, (∑ e : KSub n r, Bmat n r e t * x e) ^ 2 :=
        Finset.sum_nonneg fun t _ => sq_nonneg _
    _ = ∑ t ∈ F, ∑ e1 : KSub n r, (x e1 * Bmat n r e1 t) * (∑ e2 : KSub n r, Bmat n r e2 t * x e2) := by
        apply Finset.sum_congr rfl; intro t _
        rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e1 _; ring
    _ = ∑ e1 : KSub n r, ∑ t ∈ F, (x e1 * Bmat n r e1 t) * (∑ e2 : KSub n r, Bmat n r e2 t * x e2) :=
        Finset.sum_comm
    _ = ∑ e1 : KSub n r, ∑ e2 : KSub n r, ∑ t ∈ F, x e1 * (Bmat n r e1 t * Bmat n r e2 t * x e2) := by
        apply Finset.sum_congr rfl; intro e1 _
        rw [← h1 e1, Finset.sum_comm]

/-- Sum of the `k` largest eigenvalues of `L_F`, padded by zeros for `k > |KSub n r|`. -/
noncomputable def sumTopEigs {n r : ℕ} (F : Finset (KSub n (r + 1))) (k : ℕ) : ℝ :=
  ∑ i : Fin k,
    if h : i.val < Fintype.card (KSub n r) then
      (lapSimp_isHermitian F).eigenvalues₀ ⟨i.val, h⟩
    else 0

/-! ## Section 1: Combinatorial & Sign Helpers for `KSub` -/

private lemma erase_eq_iff_unique {n : ℕ} {t : Finset (Fin n)} {v1 v2 : Fin n}
    (hv1 : v1 ∈ t) (_hv2 : v2 ∈ t) (heq : t.erase v1 = t.erase v2) : v1 = v2 := by
  by_contra hne
  have hmem : v1 ∈ t.erase v2 := Finset.mem_erase.2 ⟨hne, hv1⟩
  rw [← heq] at hmem
  exact (Finset.mem_erase.1 hmem).1 rfl

private lemma Bmat_of_erase {n r : ℕ} (t : KSub n (r + 1)) (e : KSub n r) (v : Fin n)
    (hv : v ∈ t.1) (he : t.1.erase v = e.1) :
    Bmat n r e t = (-1 : ℝ) ^ (posIn t.1 v) := by
  unfold Bmat
  have h1 : ∀ w ∈ t.1, (if t.1.erase w = e.1 then (-1 : ℝ) ^ posIn t.1 w else 0) =
      if w = v then (-1 : ℝ) ^ posIn t.1 v else 0 := by
    intro w hw
    by_cases h : w = v
    · subst h; simp [he]
    · rw [if_neg h, if_neg]
      intro hwe; exact h (erase_eq_iff_unique hw hv (hwe.trans he.symm))
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq', if_pos hv]

private lemma Bmat_eq_zero_of_not_sub {n r : ℕ} (e : KSub n r) (t : KSub n (r + 1))
    (hnot : ¬(e.1 ⊆ t.1)) : Bmat n r e t = 0 := by
  unfold Bmat
  apply Finset.sum_eq_zero; intro v _
  rw [if_neg]; intro he
  exact hnot (he ▸ Finset.erase_subset v t.1)

private lemma exists_erase_of_subset {n r : ℕ} (e : KSub n r) (t : KSub n (r + 1))
    (hsub : e.1 ⊆ t.1) : ∃ v ∈ t.1, t.1.erase v = e.1 := by
  have hcard : (t.1 \ e.1).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, t.2, e.2]; omega
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.1 hcard
  have hv_sdiff : v ∈ t.1 \ e.1 := hv_eq ▸ Finset.mem_singleton_self v
  have hv_t : v ∈ t.1 := (Finset.mem_sdiff.1 hv_sdiff).1
  refine ⟨v, hv_t, ?_⟩
  ext x
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hxv, hxt⟩
    by_contra hxe
    have hxs : x ∈ t.1 \ e.1 := Finset.mem_sdiff.2 ⟨hxt, hxe⟩
    rw [hv_eq, Finset.mem_singleton] at hxs
    exact hxv hxs
  · intro hxe
    refine ⟨?_, hsub hxe⟩
    rintro rfl
    exact (Finset.mem_sdiff.1 hv_sdiff).2 hxe

private lemma Bmat_sq_eq_Cmat {n r : ℕ} (e : KSub n r) (t : KSub n (r + 1)) :
    Bmat n r e t * Bmat n r e t = Cmat n r e t := by
  unfold Cmat
  by_cases hsub : e.1 ⊆ t.1
  · rw [if_pos hsub]
    obtain ⟨v, hv, he⟩ := exists_erase_of_subset e t hsub
    rw [Bmat_of_erase t e v hv he, ← sq, ← pow_mul, mul_comm, pow_mul]
    norm_num
  · rw [if_neg hsub, Bmat_eq_zero_of_not_sub e t hsub, mul_zero]

/-- Key sign-flip identity for `posIn`: omitting `u` then `v` vs omitting `v` then `u`
    changes total parity by exactly 1. -/
private lemma posIn_erase_of_lt {n : ℕ} {t : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ t) (huv : u < v) :
    posIn (t.erase u) v + 1 = posIn t v := by
  unfold posIn
  have h1 : (t.filter (· < v)) = insert u ((t.erase u).filter (· < v)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro ⟨hxt, hxv⟩
      by_cases h : x = u
      · left; exact h
      · right; exact ⟨⟨h, hxt⟩, hxv⟩
    · rintro (rfl | ⟨⟨_, hxt⟩, hxv⟩)
      · exact ⟨hu, huv⟩
      · exact ⟨hxt, hxv⟩
  have hnot : u ∉ (t.erase u).filter (· < v) := by simp
  rw [h1, Finset.card_insert_of_notMem hnot]

private lemma posIn_erase_of_gt {n : ℕ} {t : Finset (Fin n)} {u v : Fin n}
    (hvu : v < u) :
    posIn (t.erase u) v = posIn t v := by
  unfold posIn
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hxt⟩, hxv⟩; exact ⟨hxt, hxv⟩
  · rintro ⟨hxt, hxv⟩; exact ⟨⟨ne_of_lt (lt_trans hxv hvu), hxt⟩, hxv⟩

private lemma sign_flip_sum {n : ℕ} {t : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ t) (hv : v ∈ t) (hne : u ≠ v) :
    (-1 : ℝ) ^ (posIn (t.erase u) v) * (-1 : ℝ) ^ (posIn t u) +
    (-1 : ℝ) ^ (posIn (t.erase v) u) * (-1 : ℝ) ^ (posIn t v) = 0 := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h1 := posIn_erase_of_lt hu huv
    have h2 := posIn_erase_of_gt (t := t) huv
    have hsum : posIn (t.erase v) u + posIn t v = (posIn (t.erase u) v + posIn t u) + 1 := by omega
    rw [hsum, pow_succ]; ring
  · have h1 := posIn_erase_of_lt hv hvu
    have h2 := posIn_erase_of_gt (t := t) hvu
    have hsum : posIn (t.erase u) v + posIn t u = (posIn (t.erase v) u + posIn t v) + 1 := by omega
    rw [hsum, pow_succ]; ring

private lemma sign_flip_cross {n : ℕ} {t : Finset (Fin n)} {u v : Fin n}
    (hu : u ∈ t) (hv : v ∈ t) (hne : u ≠ v) :
    (-1 : ℝ) ^ (posIn t u) * (-1 : ℝ) ^ (posIn t v) +
    (-1 : ℝ) ^ (posIn (t.erase u) v) * (-1 : ℝ) ^ (posIn (t.erase v) u) = 0 := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hne with huv | hvu
  · have h1 := posIn_erase_of_lt hu huv
    have h2 := posIn_erase_of_gt (t := t) huv
    have hsum : posIn t u + posIn t v = (posIn (t.erase u) v + posIn (t.erase v) u) + 1 := by omega
    rw [hsum, pow_succ]; ring
  · have h1 := posIn_erase_of_lt hv hvu
    have h2 := posIn_erase_of_gt (t := t) hvu
    have hsum : posIn t u + posIn t v = (posIn (t.erase u) v + posIn (t.erase v) u) + 1 := by omega
    rw [hsum, pow_succ]; ring

/-! ## Section 2: Complete Boundary Identities (`D * B = 0`, `B * Bᵀ + Dᵀ * D = n • I`) -/

private lemma Cmat_col_sum (n j : ℕ) (t : KSub n (j + 1)) :
    ∑ e : KSub n j, Cmat n j e t = (j : ℝ) + 1 := by
  have hbij : ∑ e : KSub n j, Cmat n j e t =
      ∑ v ∈ t.1, (1 : ℝ) := by
    unfold Cmat
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun v hv => ⟨t.1.erase v, by rw [Finset.card_erase_of_mem hv, t.2]; omega⟩) ?_ ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.erase_subset v t.1⟩
    · intro v1 hv1 v2 hv2 h
      exact erase_eq_iff_unique hv1 hv2 (congrArg Subtype.val h)
    · intro e he
      have hsub : e.1 ⊆ t.1 := (Finset.mem_filter.1 he).2
      obtain ⟨v, hv, hve⟩ := exists_erase_of_subset e t hsub
      exact ⟨v, hv, Subtype.ext hve⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one, t.2]
  push_cast; ring

private lemma Cmat_row_sum (n j : ℕ) (e : KSub n j) :
    ∑ t : KSub n (j + 1), Cmat n j e t = (n : ℝ) - (j : ℝ) := by
  have hj_le : j ≤ n := by
    have := Finset.card_le_univ e.1
    rw [Fintype.card_fin, e.2] at this; exact this
  have hbij : ∑ t : KSub n (j + 1), Cmat n j e t =
      ∑ v ∈ (Finset.univ : Finset (Fin n)) \ e.1, (1 : ℝ) := by
    unfold Cmat
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij
      (fun v hv => ⟨insert v e.1, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv).2, e.2]⟩) ?_ ?_ ?_ ?_
    · intro v _
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_insert v e.1⟩
    · intro v1 hv1 v2 hv2 h
      have heq : insert v1 e.1 = insert v2 e.1 := congrArg Subtype.val h
      have h1 : v1 ∈ insert v2 e.1 := heq ▸ Finset.mem_insert_self v1 e.1
      rcases Finset.mem_insert.1 h1 with rfl | hmem
      · rfl
      · exact absurd hmem (Finset.mem_sdiff.1 hv1).2
    · intro t ht
      have hsub : e.1 ⊆ t.1 := (Finset.mem_filter.1 ht).2
      obtain ⟨v, hv_t, hve⟩ := exists_erase_of_subset e t hsub
      have hv_not : v ∉ e.1 := by rw [← hve]; exact Finset.notMem_erase v t.1
      have hins : insert v e.1 = t.1 := by rw [← hve, Finset.insert_erase hv_t]
      exact ⟨v, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hv_not⟩, Subtype.ext hins⟩
    · intro _ _; rfl
  rw [hbij, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_sdiff_of_subset (Finset.subset_univ e.1),
    Finset.card_univ, Fintype.card_fin, e.2, Nat.cast_sub hj_le]

/-- `Bmat n r * Bmat n (r + 1) = 0` for all `r : ℕ`. -/
private lemma D_mul_B_eq_zero (n r : ℕ) :
    Bmat n r * Bmat n (r + 1) = 0 := by
  ext f t
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hsub : f.1 ⊆ t.1
  · have hcard : (t.1 \ f.1).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, t.2, f.2]; omega
    obtain ⟨u, v, huv, hsdiff⟩ := Finset.card_eq_two.1 hcard
    have hu_sdiff : u ∈ t.1 \ f.1 := by rw [hsdiff]; simp
    have hv_sdiff : v ∈ t.1 \ f.1 := by rw [hsdiff]; simp
    have hu_t : u ∈ t.1 := (Finset.mem_sdiff.1 hu_sdiff).1
    have hv_t : v ∈ t.1 := (Finset.mem_sdiff.1 hv_sdiff).1
    have hu_nf : u ∉ f.1 := (Finset.mem_sdiff.1 hu_sdiff).2
    have hv_nf : v ∉ f.1 := (Finset.mem_sdiff.1 hv_sdiff).2
    let eu : KSub n (r + 1) := ⟨t.1.erase u, by rw [Finset.card_erase_of_mem hu_t, t.2]; omega⟩
    let ev : KSub n (r + 1) := ⟨t.1.erase v, by rw [Finset.card_erase_of_mem hv_t, t.2]; omega⟩
    have heu_ne : eu ≠ ev := fun h => huv (erase_eq_iff_unique hu_t hv_t (congrArg Subtype.val h))
    have hfu : eu.1.erase v = f.1 := by
      ext x; simp only [eu, Finset.mem_erase]
      constructor
      · rintro ⟨hxv, hxu, hxt⟩
        by_contra hxf
        have hxs : x ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hxt, hxf⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl <;> contradiction
      · intro hxf
        refine ⟨?_, ?_, hsub hxf⟩
        · rintro rfl; exact hv_nf hxf
        · rintro rfl; exact hu_nf hxf
    have hfv : ev.1.erase u = f.1 := by
      ext x; simp only [ev, Finset.mem_erase]
      constructor
      · rintro ⟨hxu, hxv, hxt⟩
        by_contra hxf
        have hxs : x ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hxt, hxf⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hxs
        rcases hxs with rfl | rfl <;> contradiction
      · intro hxf
        refine ⟨?_, ?_, hsub hxf⟩
        · rintro rfl; exact hu_nf hxf
        · rintro rfl; exact hv_nf hxf
    have hterm : ∀ e : KSub n (r + 1), Bmat n r f e * Bmat n (r + 1) e t =
        if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
        else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0 := by
      intro e
      by_cases h1 : e = eu
      · subst h1; simp
      · rw [if_neg h1]
        by_cases h2 : e = ev
        · subst h2; simp
        · rw [if_neg h2]
          by_cases hfe : f.1 ⊆ e.1
          · by_cases het : e.1 ⊆ t.1
            · obtain ⟨w, hw_t, hwe⟩ := exists_erase_of_subset e t het
              have hw_nf : w ∉ f.1 := fun h => (Finset.notMem_erase w t.1) (hwe.symm ▸ hfe h)
              have hw_sdiff : w ∈ t.1 \ f.1 := Finset.mem_sdiff.2 ⟨hw_t, hw_nf⟩
              rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hw_sdiff
              rcases hw_sdiff with rfl | rfl
              · exact absurd (Subtype.ext hwe.symm) h1
              · exact absurd (Subtype.ext hwe.symm) h2
            · rw [Bmat_eq_zero_of_not_sub e t het, mul_zero]
          · rw [Bmat_eq_zero_of_not_sub f e hfe, zero_mul]
    rw [Finset.sum_congr rfl fun e _ => hterm e]
    have hsum2 : ∑ e : KSub n (r + 1), (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
        else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) =
        Bmat n r f eu * Bmat n (r + 1) eu t + Bmat n r f ev * Bmat n (r + 1) ev t := by
      have hsplit : ∀ e : KSub n (r + 1),
          (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t
           else if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) =
          (if e = eu then Bmat n r f eu * Bmat n (r + 1) eu t else 0) +
          (if e = ev then Bmat n r f ev * Bmat n (r + 1) ev t else 0) := by
        intro e; by_cases h1 : e = eu
        · subst h1; simp [heu_ne]
        · simp [h1]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum2]
    have hv_eu : v ∈ eu.1 := Finset.mem_erase.2 ⟨Ne.symm huv, hv_t⟩
    have hu_ev : u ∈ ev.1 := Finset.mem_erase.2 ⟨huv, hu_t⟩
    rw [Bmat_of_erase t eu u hu_t rfl, Bmat_of_erase t ev v hv_t rfl,
      Bmat_of_erase eu f v hv_eu hfu, Bmat_of_erase ev f u hu_ev hfv]
    exact sign_flip_sum hu_t hv_t huv
  · apply Finset.sum_eq_zero; intro e _
    by_cases hfe : f.1 ⊆ e.1
    · have het : ¬(e.1 ⊆ t.1) := fun h => hsub (hfe.trans h)
      rw [Bmat_eq_zero_of_not_sub e t het, mul_zero]
    · rw [Bmat_eq_zero_of_not_sub f e hfe, zero_mul]

/-- Helper: two distinct `r`-subsets share an `(r+1)`-superset iff their intersection has card `r - 1`,
    in which case the unique superset is `e1 ∪ e2` and the unique `(r-1)`-subset is `e1 ∩ e2`. -/
private lemma common_sup_sub_of_inter_card {n r : ℕ} (e1 e2 : KSub n r)
    (hne : e1 ≠ e2) :
    (∀ t : KSub n (r + 1), e1.1 ⊆ t.1 → e2.1 ⊆ t.1 → t.1 = e1.1 ∪ e2.1) ∧
    (∀ f : KSub n (r - 1), f.1 ⊆ e1.1 → f.1 ⊆ e2.1 → f.1 = e1.1 ∩ e2.1) ∧
    ((e1.1 ∩ e2.1).card = r - 1 ↔ (e1.1 ∪ e2.1).card = r + 1) := by
  have hlt : (e1.1 ∩ e2.1).card < r := by
    have hle : (e1.1 ∩ e2.1).card ≤ r := by
      calc (e1.1 ∩ e2.1).card ≤ e1.1.card := Finset.card_le_card Finset.inter_subset_left
        _ = r := e1.2
    by_contra hge
    have heq : (e1.1 ∩ e2.1).card = r := by omega
    have h1 : e1.1 ∩ e2.1 = e1.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [e1.2, heq])
    have h2 : e1.1 ∩ e2.1 = e2.1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [e2.2, heq])
    exact hne (Subtype.ext (h1.symm.trans h2))
  have hunion : (e1.1 ∪ e2.1).card + (e1.1 ∩ e2.1).card = 2 * r := by
    have := Finset.card_union_add_card_inter e1.1 e2.1
    rw [e1.2, e2.2] at this; omega
  refine ⟨?_, ?_, ?_⟩
  · intro t h1 h2
    have hsub : e1.1 ∪ e2.1 ⊆ t.1 := Finset.union_subset h1 h2
    have hle := Finset.card_le_card hsub
    rw [t.2] at hle
    have hcard : (e1.1 ∪ e2.1).card = r + 1 := by omega
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [t.2, hcard])).symm
  · intro f h1 h2
    have hsub : f.1 ⊆ e1.1 ∩ e2.1 := Finset.subset_inter h1 h2
    have hle := Finset.card_le_card hsub
    rw [f.2] at hle
    have hcard : (e1.1 ∩ e2.1).card = r - 1 := by omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [f.2, hcard])
  · omega

/-- Complete boundary Laplacian identity: `B_{r+1} * B_{r+1}ᵀ + B_rᵀ * B_r = n • I` for all `r : ℕ`. -/
private lemma BBT_add_DTD_eq_nI (n r : ℕ) :
    Bmat n (r + 1) * (Bmat n (r + 1))ᵀ + (Bmat n r)ᵀ * Bmat n r =
      (n : ℝ) • (1 : Matrix (KSub n (r + 1)) (KSub n (r + 1)) ℝ) := by
  ext e1 e2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases he : e1 = e2
  · subst he
    rw [if_pos rfl, mul_one]
    have hB : ∑ t : KSub n (r + 2), Bmat n (r + 1) e1 t * Bmat n (r + 1) e1 t =
        (n : ℝ) - ((r : ℝ) + 1) := by
      simp_rw [Bmat_sq_eq_Cmat]; simpa using Cmat_row_sum n (r + 1) e1
    have hD : ∑ f : KSub n r, Bmat n r f e1 * Bmat n r f e1 = (r : ℝ) + 1 := by
      simp_rw [Bmat_sq_eq_Cmat]; exact Cmat_col_sum n r e1
    rw [hB, hD]; ring
  · rw [if_neg he, mul_zero]
    obtain ⟨hsup_uniq, hsub_uniq, hiff⟩ := common_sup_sub_of_inter_card e1 e2 he
    by_cases hinter : (e1.1 ∩ e2.1).card = r
    · have hunion : (e1.1 ∪ e2.1).card = r + 2 := hiff.1 hinter
      let t0 : KSub n (r + 2) := ⟨e1.1 ∪ e2.1, hunion⟩
      let f0 : KSub n r := ⟨e1.1 ∩ e2.1, hinter⟩
      have hBsum : ∑ t : KSub n (r + 2), Bmat n (r + 1) e1 t * Bmat n (r + 1) e2 t =
          Bmat n (r + 1) e1 t0 * Bmat n (r + 1) e2 t0 := by
        have h1 : ∀ t : KSub n (r + 2), Bmat n (r + 1) e1 t * Bmat n (r + 1) e2 t =
            if t = t0 then Bmat n (r + 1) e1 t0 * Bmat n (r + 1) e2 t0 else 0 := by
          intro t; by_cases ht : t = t0
          · subst ht; simp
          · rw [if_neg ht]
            by_cases h1 : e1.1 ⊆ t.1
            · by_cases h2 : e2.1 ⊆ t.1
              · exact absurd (Subtype.ext (hsup_uniq t h1 h2)) ht
              · rw [Bmat_eq_zero_of_not_sub e2 t h2, mul_zero]
            · rw [Bmat_eq_zero_of_not_sub e1 t h1, zero_mul]
        rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      have hDsum : ∑ f : KSub n r, Bmat n r f e1 * Bmat n r f e2 =
          Bmat n r f0 e1 * Bmat n r f0 e2 := by
        have h1 : ∀ f : KSub n r, Bmat n r f e1 * Bmat n r f e2 =
            if f = f0 then Bmat n r f0 e1 * Bmat n r f0 e2 else 0 := by
          intro f; by_cases hf : f = f0
          · subst hf; simp
          · rw [if_neg hf]
            by_cases h1 : f.1 ⊆ e1.1
            · by_cases h2 : f.1 ⊆ e2.1
              · exact absurd (Subtype.ext (hsub_uniq f h1 h2)) hf
              · rw [Bmat_eq_zero_of_not_sub f e2 h2, mul_zero]
            · rw [Bmat_eq_zero_of_not_sub f e1 h1, zero_mul]
        rw [Finset.sum_congr rfl fun f _ => h1 f, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
      rw [hBsum, hDsum]
      obtain ⟨u, hu_t, hu_e1⟩ := exists_erase_of_subset e1 t0 Finset.subset_union_left
      obtain ⟨v, hv_t, hv_e2⟩ := exists_erase_of_subset e2 t0 Finset.subset_union_right
      have huv : u ≠ v := fun h => he (Subtype.ext (hu_e1.symm.trans (h ▸ hv_e2)))
      have hv_e1 : v ∈ e1.1 := by rw [← hu_e1]; exact Finset.mem_erase.2 ⟨Ne.symm huv, hv_t⟩
      have hu_e2 : u ∈ e2.1 := by rw [← hv_e2]; exact Finset.mem_erase.2 ⟨huv, hu_t⟩
      have hf1 : e1.1.erase v = f0.1 := by
        ext x; simp only [f0, Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨hxv, hxe1⟩
          refine ⟨hxe1, ?_⟩
          rw [← hv_e2]; exact Finset.mem_erase.2 ⟨hxv, Finset.subset_union_left hxe1⟩
        · rintro ⟨hxe1, hxe2⟩
          refine ⟨?_, hxe1⟩
          rintro rfl; exact (Finset.notMem_erase _ t0.1) (hv_e2.symm ▸ hxe2)
      have hf2 : e2.1.erase u = f0.1 := by
        ext x; simp only [f0, Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨hxu, hxe2⟩
          refine ⟨?_, hxe2⟩
          rw [← hu_e1]; exact Finset.mem_erase.2 ⟨hxu, Finset.subset_union_right hxe2⟩
        · rintro ⟨hxe1, hxe2⟩
          refine ⟨?_, hxe2⟩
          rintro rfl; exact (Finset.notMem_erase _ t0.1) (hu_e1.symm ▸ hxe1)
      rw [Bmat_of_erase t0 e1 u hu_t hu_e1, Bmat_of_erase t0 e2 v hv_t hv_e2,
        Bmat_of_erase e1 f0 v hv_e1 hf1, Bmat_of_erase e2 f0 u hu_e2 hf2, ← hu_e1, ← hv_e2]
      exact sign_flip_cross hu_t hv_t huv
    · have hB0 : ∑ t : KSub n (r + 2), Bmat n (r + 1) e1 t * Bmat n (r + 1) e2 t = 0 := by
        apply Finset.sum_eq_zero; intro t _
        by_cases h1 : e1.1 ⊆ t.1
        · by_cases h2 : e2.1 ⊆ t.1
          · exact absurd (hiff.2 ((hsup_uniq t h1 h2) ▸ t.2)) hinter
          · rw [Bmat_eq_zero_of_not_sub e2 t h2, mul_zero]
        · rw [Bmat_eq_zero_of_not_sub e1 t h1, zero_mul]
      have hD0 : ∑ f : KSub n r, Bmat n r f e1 * Bmat n r f e2 = 0 := by
        apply Finset.sum_eq_zero; intro f _
        by_cases h1 : f.1 ⊆ e1.1
        · by_cases h2 : f.1 ⊆ e2.1
          · exact absurd ((hsub_uniq f h1 h2) ▸ f.2) hinter
          · rw [Bmat_eq_zero_of_not_sub f e2 h2, mul_zero]
        · rw [Bmat_eq_zero_of_not_sub f e1 h1, zero_mul]
      rw [hB0, hD0, add_zero]

/-- Orthogonal projector `W = (1 / n) • (B * Bᵀ)` onto the cycle space `im B`. -/
noncomputable def Wmat (n r : ℕ) : Matrix (KSub n r) (KSub n r) ℝ :=
  (1 / (n : ℝ)) • (Bmat n r * (Bmat n r)ᵀ)

private lemma Wmat_transpose (n r : ℕ) : (Wmat n r)ᵀ = Wmat n r := by
  simp [Wmat, Matrix.transpose_smul, Matrix.transpose_mul]

private lemma Wmat_mul_Bmat {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Wmat n r * Bmat n r = Bmat n r := by
  cases r with
  | zero => omega
  | succ m =>
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h1 : (Bmat n (m + 1) * (Bmat n (m + 1))ᵀ) * Bmat n (m + 1) = (n : ℝ) • Bmat n (m + 1) := by
      have hsum := congrArg (fun M => M * Bmat n (m + 1)) (BBT_add_DTD_eq_nI n m)
      simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc,
        D_mul_B_eq_zero n m, Matrix.mul_zero, add_zero] at hsum
      exact (Matrix.mul_assoc _ _ _).trans hsum
    simp only [Wmat, Matrix.smul_mul, h1, smul_smul, one_div_mul_cancel hn0, one_smul]

private lemma Wmat_mul_Wmat {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    Wmat n r * Wmat n r = Wmat n r := by
  simp only [Wmat, Matrix.mul_smul, ← Matrix.mul_assoc]
  rw [show (1 / (n : ℝ)) • (Bmat n r * (Bmat n r)ᵀ) * Bmat n r = Wmat n r * Bmat n r from rfl,
    Wmat_mul_Bmat hr hn]

private lemma Wmat_trace {n r : ℕ} (hn : 1 ≤ n) :
    (Wmat n r).trace = (Rdim n r : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hBBt_tr : (Bmat n r * (Bmat n r)ᵀ).trace = (n : ℝ) * (Rdim n r : ℝ) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    have hcol : ∀ t : KSub n (r + 1), ∑ e : KSub n r, Bmat n r e t * Bmat n r e t = (r : ℝ) + 1 := by
      intro t; simp_rw [Bmat_sq_eq_Cmat]; exact Cmat_col_sum n r t
    simp_rw [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]; exact succ_card_KSub_eq_n_R hn
  rw [Wmat, Matrix.trace_smul, smul_eq_mul, hBBt_tr]
  field_simp [hn0]

private lemma Wmat_mul_lapSimp {n r : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) (F : Finset (KSub n (r + 1))) :
    Wmat n r * lapSimp F = lapSimp F := by
  ext e1 e2
  rw [Matrix.mul_apply]
  simp only [lapSimp, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  have h1 := congrFun (congrFun (Wmat_mul_Bmat hr hn) e1) t
  simp only [Matrix.mul_apply] at h1
  calc ∑ e : KSub n r, Wmat n r e1 e * (Bmat n r e t * Bmat n r e2 t)
      = (∑ e : KSub n r, Wmat n r e1 e * Bmat n r e t) * Bmat n r e2 t := by
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; ring
    _ = Bmat n r e1 t * Bmat n r e2 t := by rw [h1]

/-! ## Section 3: Exact Unsigned Incidence Recursion & Centered Kernel Bound (`yᵀ K y ≤ r * n * ‖y‖²`) -/

/-- Exact kernel identity (Equation 5, part 1):
    `(∑ e, B e t * B e u)^2 = r * (r + 1) * δ_{tu} + ((Cmat n r)ᵀ * Cmat n r) t u`. -/
private lemma kernel_eq_rs_add_Cmat (n r : ℕ) (t u : KSub n (r + 1)) :
    (∑ e : KSub n r, Bmat n r e t * Bmat n r e u) ^ 2 =
      (if t = u then (r : ℝ) * ((r : ℝ) + 1) else 0) +
      ∑ e : KSub n r, Cmat n r e t * Cmat n r e u := by
  by_cases htu : t = u
  · subst htu
    rw [if_pos rfl]
    have h1 : ∑ e : KSub n r, Bmat n r e t * Bmat n r e t = (r : ℝ) + 1 := by
      simp_rw [Bmat_sq_eq_Cmat]; exact Cmat_col_sum n r t
    have h2 : ∑ e : KSub n r, Cmat n r e t * Cmat n r e t = (r : ℝ) + 1 := by
      have hsq : ∀ e : KSub n r, Cmat n r e t * Cmat n r e t = Cmat n r e t := by
        intro e; unfold Cmat; split_ifs <;> ring
      simp_rw [hsq]; exact Cmat_col_sum n r t
    rw [h1, h2]; ring
  · rw [if_neg htu, zero_add]
    obtain ⟨_, hsub_uniq, _⟩ := common_sup_sub_of_inter_card t u htu
    by_cases hinter : (t.1 ∩ u.1).card = r
    · let e0 : KSub n r := ⟨t.1 ∩ u.1, hinter⟩
      have hB : ∀ e : KSub n r, Bmat n r e t * Bmat n r e u =
          if e = e0 then Bmat n r e0 t * Bmat n r e0 u else 0 := by
        intro e; by_cases he : e = e0
        · subst he; simp
        · rw [if_neg he]
          by_cases h1 : e.1 ⊆ t.1
          · by_cases h2 : e.1 ⊆ u.1
            · exact absurd (Subtype.ext (hsub_uniq e h1 h2)) he
            · rw [Bmat_eq_zero_of_not_sub e u h2, mul_zero]
          · rw [Bmat_eq_zero_of_not_sub e t h1, zero_mul]
      have hC : ∀ e : KSub n r, Cmat n r e t * Cmat n r e u = if e = e0 then 1 else 0 := by
        intro e; by_cases he : e = e0
        · subst he; simp [Cmat, e0, Finset.inter_subset_left, Finset.inter_subset_right]
        · rw [if_neg he]; unfold Cmat
          by_cases h1 : e.1 ⊆ t.1
          · by_cases h2 : e.1 ⊆ u.1
            · exact absurd (Subtype.ext (hsub_uniq e h1 h2)) he
            · simp [h1, h2]
          · simp [h1]
      rw [Finset.sum_congr rfl fun e _ => hB e, Finset.sum_congr rfl fun e _ => hC e]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have h1 : Bmat n r e0 t * Bmat n r e0 t = 1 := by
        rw [Bmat_sq_eq_Cmat]; simp [Cmat, e0, Finset.inter_subset_left]
      have h2 : Bmat n r e0 u * Bmat n r e0 u = 1 := by
        rw [Bmat_sq_eq_Cmat]; simp [Cmat, e0, Finset.inter_subset_right]
      calc (Bmat n r e0 t * Bmat n r e0 u) ^ 2
          = (Bmat n r e0 t * Bmat n r e0 t) * (Bmat n r e0 u * Bmat n r e0 u) := by ring
        _ = 1 * 1 := by rw [h1, h2]
        _ = 1 := by ring
    · have hB0 : ∑ e : KSub n r, Bmat n r e t * Bmat n r e u = 0 := by
        apply Finset.sum_eq_zero; intro e _
        by_cases h1 : e.1 ⊆ t.1
        · by_cases h2 : e.1 ⊆ u.1
          · exact absurd ((hsub_uniq e h1 h2) ▸ e.2) hinter
          · rw [Bmat_eq_zero_of_not_sub e u h2, mul_zero]
        · rw [Bmat_eq_zero_of_not_sub e t h1, zero_mul]
      have hC0 : ∑ e : KSub n r, Cmat n r e t * Cmat n r e u = 0 := by
        apply Finset.sum_eq_zero; intro e _; unfold Cmat
        by_cases h1 : e.1 ⊆ t.1
        · by_cases h2 : e.1 ⊆ u.1
          · exact absurd ((hsub_uniq e h1 h2) ▸ e.2) hinter
          · simp [h1, h2]
        · simp [h1]
      rw [hB0, hC0]; ring

/-- Unsigned incidence recursion (Equation 5, part 2):
    `Cmat n (j + 1) * (Cmat n (j + 1))ᵀ = (n - 2*(j + 1)) • I + (Cmat n j)ᵀ * Cmat n j`. -/
private lemma Cmat_mul_CmatT (n j : ℕ) :
    Cmat n (j + 1) * (Cmat n (j + 1))ᵀ =
      ((n : ℝ) - 2 * ((j : ℝ) + 1)) • (1 : Matrix (KSub n (j + 1)) (KSub n (j + 1)) ℝ) +
      (Cmat n j)ᵀ * Cmat n j := by
  ext e1 e2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases he : e1 = e2
  · subst he
    rw [if_pos rfl, mul_one]
    have hL : ∑ t : KSub n (j + 2), Cmat n (j + 1) e1 t * Cmat n (j + 1) e1 t =
        (n : ℝ) - ((j : ℝ) + 1) := by
      have hsq : ∀ t : KSub n (j + 2), Cmat n (j + 1) e1 t * Cmat n (j + 1) e1 t = Cmat n (j + 1) e1 t := by
        intro t; unfold Cmat; split_ifs <;> ring
      simp_rw [hsq]; simpa using Cmat_row_sum n (j + 1) e1
    have hR : ∑ f : KSub n j, Cmat n j f e1 * Cmat n j f e1 = (j : ℝ) + 1 := by
      have hsq : ∀ f : KSub n j, Cmat n j f e1 * Cmat n j f e1 = Cmat n j f e1 := by
        intro f; unfold Cmat; split_ifs <;> ring
      simp_rw [hsq]; exact Cmat_col_sum n j e1
    rw [hL, hR]; ring
  · rw [if_neg he, mul_zero, zero_add]
    obtain ⟨hsup_uniq, hsub_uniq, hiff⟩ := common_sup_sub_of_inter_card e1 e2 he
    by_cases hinter : (e1.1 ∩ e2.1).card = j
    · have hunion : (e1.1 ∪ e2.1).card = j + 2 := hiff.1 hinter
      let t0 : KSub n (j + 2) := ⟨e1.1 ∪ e2.1, hunion⟩
      let f0 : KSub n j := ⟨e1.1 ∩ e2.1, hinter⟩
      have hL : ∀ t : KSub n (j + 2), Cmat n (j + 1) e1 t * Cmat n (j + 1) e2 t =
          if t = t0 then 1 else 0 := by
        intro t; by_cases ht : t = t0
        · subst ht; simp [Cmat, t0, Finset.subset_union_left, Finset.subset_union_right]
        · rw [if_neg ht]; unfold Cmat
          by_cases h1 : e1.1 ⊆ t.1
          · by_cases h2 : e2.1 ⊆ t.1
            · exact absurd (Subtype.ext (hsup_uniq t h1 h2)) ht
            · simp [h1, h2]
          · simp [h1]
      have hR : ∀ f : KSub n j, Cmat n j f e1 * Cmat n j f e2 = if f = f0 then 1 else 0 := by
        intro f; by_cases hf : f = f0
        · subst hf; simp [Cmat, f0, Finset.inter_subset_left, Finset.inter_subset_right]
        · rw [if_neg hf]; unfold Cmat
          by_cases h1 : f.1 ⊆ e1.1
          · by_cases h2 : f.1 ⊆ e2.1
            · exact absurd (Subtype.ext (hsub_uniq f h1 h2)) hf
            · simp [h1, h2]
          · simp [h1]
      rw [Finset.sum_congr rfl fun t _ => hL t, Finset.sum_congr rfl fun f _ => hR f]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hL0 : ∑ t : KSub n (j + 2), Cmat n (j + 1) e1 t * Cmat n (j + 1) e2 t = 0 := by
        apply Finset.sum_eq_zero; intro t _; unfold Cmat
        by_cases h1 : e1.1 ⊆ t.1
        · by_cases h2 : e2.1 ⊆ t.1
          · exact absurd (hiff.2 ((hsup_uniq t h1 h2) ▸ t.2)) hinter
          · simp [h1, h2]
        · simp [h1]
      have hR0 : ∑ f : KSub n j, Cmat n j f e1 * Cmat n j f e2 = 0 := by
        apply Finset.sum_eq_zero; intro f _; unfold Cmat
        by_cases h1 : f.1 ⊆ e1.1
        · by_cases h2 : f.1 ⊆ e2.1
          · exact absurd ((hsub_uniq f h1 h2) ▸ f.2) hinter
          · simp [h1, h2]
        · simp [h1]
      rw [hL0, hR0]

/-- Centered operator norm bound on `Cmat n j` by induction on `j`:
    if `∑ t, y t = 0`, then `‖Cmat n j *ᵥ y‖² ≤ j * (n - j - 1) * ‖y‖²`. -/
private lemma Cmat_centered_bound (n : ℕ) :
    ∀ (j : ℕ) (_hj : j + 1 ≤ n) (y : KSub n (j + 1) → ℝ),
      (∑ t : KSub n (j + 1), y t = 0) →
      (Cmat n j *ᵥ y) ⬝ᵥ (Cmat n j *ᵥ y) ≤
        (j : ℝ) * ((n : ℝ) - (j : ℝ) - 1) * (y ⬝ᵥ y) := by
  intro j
  induction j with
  | zero =>
    intro _ y hsum
    have hz : ∀ e : KSub n 0, (Cmat n 0 *ᵥ y) e = 0 := by
      intro e
      simp only [mulVec, dotProduct, Cmat]
      have he0 : e.1 = ∅ := Finset.card_eq_zero.1 e.2
      simp only [he0, Finset.empty_subset, ite_true, one_mul, hsum]
    have hdot : (Cmat n 0 *ᵥ y) ⬝ᵥ (Cmat n 0 *ᵥ y) = 0 := by
      unfold dotProduct; simp [hz]
    rw [hdot]; simp
  | succ j ih =>
    intro hj y hsum
    let z : KSub n (j + 1) → ℝ := Cmat n (j + 1) *ᵥ y
    -- z is centered since Cmat n (j + 1) has constant column sum j + 2
    have hz_sum : ∑ e : KSub n (j + 1), z e = 0 := by
      simp only [z, mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hcol : ∀ t : KSub n (j + 2), ∑ e : KSub n (j + 1), Cmat n (j + 1) e t * y t =
          ((j : ℝ) + 2) * y t := by
        intro t; rw [← Finset.sum_mul]
        have := Cmat_col_sum n (j + 1) t
        push_cast at this; rw [this]; ring
      simp_rw [hcol, ← Finset.mul_sum, hsum, mul_zero]
    -- Cauchy-Schwarz: (z ⬝ᵥ z)^2 ≤ (y ⬝ᵥ y) * ‖Cᵀ z‖²
    have hcs : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * (((Cmat n (j + 1))ᵀ *ᵥ z) ⬝ᵥ ((Cmat n (j + 1))ᵀ *ᵥ z)) := by
      have h1 : z ⬝ᵥ z = y ⬝ᵥ ((Cmat n (j + 1))ᵀ *ᵥ z) := by
        simp only [z, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [h1]
      simpa only [dotProduct, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y ((Cmat n (j + 1))ᵀ *ᵥ z)
    -- ‖Cᵀ z‖² = (n - 2*(j+1)) * (z ⬝ᵥ z) + ‖C_j z‖²
    have hquad : ((Cmat n (j + 1))ᵀ *ᵥ z) ⬝ᵥ ((Cmat n (j + 1))ᵀ *ᵥ z) =
        ((n : ℝ) - 2 * ((j : ℝ) + 1)) * (z ⬝ᵥ z) + (Cmat n j *ᵥ z) ⬝ᵥ (Cmat n j *ᵥ z) := by
      have h1 : ((Cmat n (j + 1))ᵀ *ᵥ z) ⬝ᵥ ((Cmat n (j + 1))ᵀ *ᵥ z) =
          z ⬝ᵥ ((Cmat n (j + 1) * (Cmat n (j + 1))ᵀ) *ᵥ z) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dotProduct_comm]
      rw [h1, Cmat_mul_CmatT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 1
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    have hih := ih (by omega) z hz_sum
    have hcomb : ((Cmat n (j + 1))ᵀ *ᵥ z) ⬝ᵥ ((Cmat n (j + 1))ᵀ *ᵥ z) ≤
        ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) * (z ⬝ᵥ z) := by
      rw [hquad]
      have halg : ((n : ℝ) - 2 * ((j : ℝ) + 1)) * (z ⬝ᵥ z) +
          (j : ℝ) * ((n : ℝ) - (j : ℝ) - 1) * (z ⬝ᵥ z) =
          ((j + 1 : ℕ) : ℝ) * ((n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) * (z ⬝ᵥ z) := by
        push_cast; ring
      linarith
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcs2 : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) *
        (((j + 1 : ℕ) : ℝ) * ((n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1) * (z ⬝ᵥ z)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hcomb hy_nn)
    by_cases hz0 : z ⬝ᵥ z = 0
    · change z ⬝ᵥ z ≤ _
      rw [hz0]
      have hn_ge : ((j + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hj
      have h1 : 0 ≤ (n : ℝ) - ((j + 1 : ℕ) : ℝ) - 1 := by linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h1) hy_nn
    · have hz_pos : 0 < z ⬝ᵥ z :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hz0)
      change z ⬝ᵥ z ≤ _
      nlinarith

/-- **Centered Kernel Bound (Section 2):** For all `r ≥ 1`, `n ≥ r + 1`, and centered `y`:
    `yᵀ K y ≤ r * n * (y ⬝ᵥ y)`. -/
private lemma kernel_centered_bound {n r : ℕ} (hn : r + 1 ≤ n)
    (y : KSub n (r + 1) → ℝ) (hsum : ∑ t : KSub n (r + 1), y t = 0) :
    ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
        y t * ((∑ e : KSub n r, Bmat n r e t * Bmat n r e u) ^ 2) * y u ≤
      (r : ℝ) * (n : ℝ) * (y ⬝ᵥ y) := by
  let z : KSub n r → ℝ := Cmat n r *ᵥ y
  have hK : ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
      y t * ((∑ e : KSub n r, Bmat n r e t * Bmat n r e u) ^ 2) * y u =
      (r : ℝ) * ((r : ℝ) + 1) * (y ⬝ᵥ y) + (z ⬝ᵥ z) := by
    simp_rw [kernel_eq_rs_add_Cmat]
    have hsplit : ∀ t u : KSub n (r + 1),
        y t * ((if t = u then (r : ℝ) * ((r : ℝ) + 1) else 0) +
          ∑ e : KSub n r, Cmat n r e t * Cmat n r e u) * y u =
        (if t = u then (r : ℝ) * ((r : ℝ) + 1) * (y t * y u) else 0) +
        ∑ e : KSub n r, (y t * Cmat n r e t) * (Cmat n r e u * y u) := by
      intro t u
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro e _; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [dotProduct, Finset.mul_sum]
    · simp only [z, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      calc ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1), ∑ e : KSub n r,
              (y t * Cmat n r e t) * (Cmat n r e u * y u)
          = ∑ t : KSub n (r + 1), ∑ e : KSub n r, ∑ u : KSub n (r + 1),
              (y t * Cmat n r e t) * (Cmat n r e u * y u) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e : KSub n r, ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
              (y t * Cmat n r e t) * (Cmat n r e u * y u) :=
            Finset.sum_comm
        _ = ∑ e : KSub n r, ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
              Cmat n r e t * y t * (Cmat n r e u * y u) := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro u _; ring
        _ = ∑ e : KSub n r, ∑ u : KSub n (r + 1), ∑ t : KSub n (r + 1),
              Cmat n r e t * y t * (Cmat n r e u * y u) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hK]
  have hz_le := Cmat_centered_bound n r hn y hsum
  have halg : (r : ℝ) * ((r : ℝ) + 1) * (y ⬝ᵥ y) +
      (r : ℝ) * ((n : ℝ) - (r : ℝ) - 1) * (y ⬝ᵥ y) =
      (r : ℝ) * (n : ℝ) * (y ⬝ᵥ y) := by ring
  linarith

/-! ## Section 4: Projector Moment Bound & Spectral Reduction -/

private lemma frobenius_sq_adjoint (n r : ℕ) (y : KSub n (r + 1) → ℝ) :
    ∑ e1 : KSub n r, ∑ e2 : KSub n r,
        (∑ t : KSub n (r + 1), y t * (Bmat n r e1 t * Bmat n r e2 t)) *
        (∑ u : KSub n (r + 1), y u * (Bmat n r e1 u * Bmat n r e2 u)) =
      ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
        y t * ((∑ e : KSub n r, Bmat n r e t * Bmat n r e u) ^ 2) * y u := by
  have h1 : ∀ e1 e2 : KSub n r,
      (∑ t : KSub n (r + 1), y t * (Bmat n r e1 t * Bmat n r e2 t)) *
      (∑ u : KSub n (r + 1), y u * (Bmat n r e1 u * Bmat n r e2 u)) =
      ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
        y t * ((Bmat n r e1 t * Bmat n r e1 u) * (Bmat n r e2 t * Bmat n r e2 u)) * y u := by
    intro e1 e2
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
  simp_rw [h1]
  have hswap1 : ∀ e1 : KSub n r,
      ∑ e2 : KSub n r, ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
        y t * ((Bmat n r e1 t * Bmat n r e1 u) * (Bmat n r e2 t * Bmat n r e2 u)) * y u =
      ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1), ∑ e2 : KSub n r,
        y t * ((Bmat n r e1 t * Bmat n r e1 u) * (Bmat n r e2 t * Bmat n r e2 u)) * y u := by
    intro e1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro u _
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_prod_mul_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (f g : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b * g a b) ^ 2 ≤
      (∑ a : α, ∑ b : β, f a b * f a b) * (∑ a : α, ∑ b : β, g a b * g a b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  simpa only [Fintype.sum_prod_type, sq] using h

private lemma Rdim_pos {n r : ℕ} (hn : r + 1 ≤ n) : (0 : ℝ) < (Rdim n r : ℝ) := by
  have h : 0 < (n - 1).choose r := Nat.choose_pos (by omega)
  exact_mod_cast h

/-- **Projector Moment & Partial-Sum Bound (Equation 1, all `r ≥ 2`):**
    For any symmetric idempotent `P` on `KSub n r` with `W * P = P` and `tr(P) = k` (`k ≥ 1`),
    `tr(P * L_F) - |F| ≤ n * k * ((r - 1) * R + k) / (r * R + k)`. -/
private lemma projector_bound {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) (hk1 : 1 ≤ k)
    (P : Matrix (KSub n r) (KSub n r) ℝ)
    (hPT : Pᵀ = P) (hP2 : P * P = P) (hWP : Wmat n r * P = P) (hPtr : P.trace = (k : ℝ)) :
    (P * lapSimp F).trace - (F.card : ℝ) ≤
      (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) /
        ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) := by
  have hr1 : 1 ≤ r := by omega
  have hn1 : 1 ≤ n := by omega
  have hR_pos : (0 : ℝ) < (Rdim n r : ℝ) := Rdim_pos hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let R : ℝ := (Rdim n r : ℝ)
  let x : KSub n (r + 1) → ℝ := fun t =>
    ∑ e1 : KSub n r, ∑ e2 : KSub n r, Bmat n r e1 t * P e1 e2 * Bmat n r e2 t
  -- 1. x_t ≥ 0
  have hx_nn : ∀ t : KSub n (r + 1), 0 ≤ x t := by
    intro t
    have hPsq : P = Pᵀ * P := by rw [hPT, hP2]
    have h1 : x t = ∑ e : KSub n r, (∑ e1 : KSub n r, P e e1 * Bmat n r e1 t) ^ 2 := by
      have hterm : ∀ e1 e2 : KSub n r, P e1 e2 = ∑ e : KSub n r, P e e1 * P e e2 := by
        intro e1 e2
        have h := congrFun (congrFun hPsq e1) e2
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
      calc x t = ∑ e1 : KSub n r, ∑ e2 : KSub n r, ∑ e : KSub n r,
              Bmat n r e1 t * (P e e1 * P e e2) * Bmat n r e2 t := by
            apply Finset.sum_congr rfl; intro e1 _
            apply Finset.sum_congr rfl; intro e2 _
            rw [hterm e1 e2, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ e1 : KSub n r, ∑ e : KSub n r, ∑ e2 : KSub n r,
              Bmat n r e1 t * (P e e1 * P e e2) * Bmat n r e2 t :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e : KSub n r, ∑ e1 : KSub n r, ∑ e2 : KSub n r,
              Bmat n r e1 t * (P e e1 * P e e2) * Bmat n r e2 t :=
            Finset.sum_comm
        _ = ∑ e : KSub n r, (∑ e1 : KSub n r, P e e1 * Bmat n r e1 t) ^ 2 := by
            apply Finset.sum_congr rfl; intro e _
            rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e1 _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _; ring
    rw [h1]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- 2. tr(P * L_F) = ∑_{t ∈ F} x_t
  have htr_PL : (P * lapSimp F).trace = ∑ t ∈ F, x t := by
    unfold Matrix.trace Matrix.diag
    calc ∑ e1 : KSub n r, (P * lapSimp F) e1 e1
        = ∑ e1 : KSub n r, ∑ e2 : KSub n r, ∑ t ∈ F, P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) := by
          apply Finset.sum_congr rfl; intro e1 _
          rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro e2 _
          rw [lapSimp, Finset.mul_sum]
      _ = ∑ e1 : KSub n r, ∑ t ∈ F, ∑ e2 : KSub n r, P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ F, ∑ e1 : KSub n r, ∑ e2 : KSub n r, P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) :=
          Finset.sum_comm
      _ = ∑ t ∈ F, x t := by
          apply Finset.sum_congr rfl; intro t _; dsimp only [x]
          apply Finset.sum_congr rfl; intro e1 _
          apply Finset.sum_congr rfl; intro e2 _; ring
  -- 3. ∑_t x_t = n * k
  have hx_sum : ∑ t : KSub n (r + 1), x t = (n : ℝ) * (k : ℝ) := by
    have h1 : ∑ t : KSub n (r + 1), x t = (P * (Bmat n r * (Bmat n r)ᵀ)).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      calc ∑ t : KSub n (r + 1), x t
          = ∑ t : KSub n (r + 1), ∑ e1 : KSub n r, ∑ e2 : KSub n r,
              P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) := by
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro e1 _
            apply Finset.sum_congr rfl; intro e2 _; ring
        _ = ∑ e1 : KSub n r, ∑ t : KSub n (r + 1), ∑ e2 : KSub n r,
              P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) :=
            Finset.sum_comm
        _ = ∑ e1 : KSub n r, ∑ e2 : KSub n r, ∑ t : KSub n (r + 1),
              P e1 e2 * (Bmat n r e2 t * Bmat n r e1 t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    have hBBt : Bmat n r * (Bmat n r)ᵀ = (n : ℝ) • Wmat n r := by
      simp only [Wmat, smul_smul, mul_one_div_cancel (ne_of_gt hn_pos), one_smul]
    have hPW : P * Wmat n r = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    rw [hBBt, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPW, hPtr]
  -- 4. Centered operator Z = P - (k/R) * W, y = x - ((r+1)*k/R) * 1
  let Z : Matrix (KSub n r) (KSub n r) ℝ := P - ((k : ℝ) / R) • Wmat n r
  let y : KSub n (r + 1) → ℝ := fun t => x t - (((r : ℝ) + 1) * (k : ℝ) / R)
  have hy_sum : ∑ t : KSub n (r + 1), y t = 0 := by
    simp only [y, Finset.sum_sub_distrib, hx_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hsN := succ_card_KSub_eq_n_R (r := r) hn1
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    field_simp [hR0]; nlinarith
  have hZ_norm : ∑ e1 : KSub n r, ∑ e2 : KSub n r, Z e1 e2 * Z e1 e2 =
      (k : ℝ) - (k : ℝ) ^ 2 / R := by
    have hZT : Zᵀ = Z := by simp [Z, hPT, Wmat_transpose]
    have htr : ∑ e1 : KSub n r, ∑ e2 : KSub n r, Z e1 e2 * Z e1 e2 = (Z * Z).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro e1 _
      apply Finset.sum_congr rfl; intro e2 _
      have := congrFun (congrFun hZT e2) e1
      simp only [Matrix.transpose_apply] at this; rw [this]
    rw [htr]
    have hPW : P * Wmat n r = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    have hZ2 : Z * Z = (1 - 2 * ((k : ℝ) / R)) • P + ((k : ℝ) / R) ^ 2 • Wmat n r := by
      simp only [Z, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP2, hPW, hWP,
        Wmat_mul_Wmat hr1 hn1]
      ext e1 e2; simp; ring
    rw [hZ2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hPtr, Wmat_trace hn1]
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    field_simp [hR0]; ring
  -- 5. ⟨Z, A* y⟩ = y ⬝ᵥ y
  let Asy : Matrix (KSub n r) (KSub n r) ℝ :=
    fun e1 e2 => ∑ t : KSub n (r + 1), y t * (Bmat n r e1 t * Bmat n r e2 t)
  have hZ_Asy : ∑ e1 : KSub n r, ∑ e2 : KSub n r, Z e1 e2 * Asy e1 e2 = y ⬝ᵥ y := by
    have hZt : ∀ t : KSub n (r + 1),
        ∑ e1 : KSub n r, ∑ e2 : KSub n r, Z e1 e2 * (Bmat n r e1 t * Bmat n r e2 t) = y t := by
      intro t
      have hWb : ∑ e1 : KSub n r, ∑ e2 : KSub n r,
          Wmat n r e1 e2 * (Bmat n r e1 t * Bmat n r e2 t) = (r : ℝ) + 1 := by
        have h1 : ∀ e2 : KSub n r, ∑ e1 : KSub n r, Wmat n r e1 e2 * Bmat n r e1 t = Bmat n r e2 t := by
          intro e2
          have := congrFun (congrFun (Wmat_mul_Bmat hr1 hn1) e2) t
          simp only [Matrix.mul_apply] at this; rw [← this]
          apply Finset.sum_congr rfl; intro e1 _
          have hwt := congrFun (congrFun (Wmat_transpose n r) e1) e2
          simp only [Matrix.transpose_apply] at hwt; rw [hwt]
        calc ∑ e1 : KSub n r, ∑ e2 : KSub n r, Wmat n r e1 e2 * (Bmat n r e1 t * Bmat n r e2 t)
            = ∑ e2 : KSub n r, ∑ e1 : KSub n r, (Wmat n r e1 e2 * Bmat n r e1 t) * Bmat n r e2 t := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
              apply Finset.sum_congr rfl; intro e1 _; ring
          _ = ∑ e2 : KSub n r, Bmat n r e2 t * Bmat n r e2 t := by
              apply Finset.sum_congr rfl; intro e2 _; rw [← Finset.sum_mul, h1 e2]
          _ = (r : ℝ) + 1 := by
              simp_rw [Bmat_sq_eq_Cmat]; exact Cmat_col_sum n r t
      have hPb : ∑ e1 : KSub n r, ∑ e2 : KSub n r, P e1 e2 * (Bmat n r e1 t * Bmat n r e2 t) = x t := by
        dsimp only [x]; apply Finset.sum_congr rfl; intro e1 _
        apply Finset.sum_congr rfl; intro e2 _; ring
      simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, hPb, hWb, y]
      ring
    simp only [Asy, Finset.mul_sum]
    calc ∑ e1 : KSub n r, ∑ e2 : KSub n r, ∑ t : KSub n (r + 1),
            Z e1 e2 * (y t * (Bmat n r e1 t * Bmat n r e2 t))
        = ∑ e1 : KSub n r, ∑ t : KSub n (r + 1), ∑ e2 : KSub n r,
            Z e1 e2 * (y t * (Bmat n r e1 t * Bmat n r e2 t)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : KSub n (r + 1), ∑ e1 : KSub n r, ∑ e2 : KSub n r,
            y t * (Z e1 e2 * (Bmat n r e1 t * Bmat n r e2 t)) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro e1 _; apply Finset.sum_congr rfl; intro e2 _; ring
      _ = ∑ t : KSub n (r + 1), y t * y t := by
          apply Finset.sum_congr rfl; intro t _
          have hpull : ∑ e1 : KSub n r, ∑ e2 : KSub n r,
              y t * (Z e1 e2 * (Bmat n r e1 t * Bmat n r e2 t)) =
              y t * ∑ e1 : KSub n r, ∑ e2 : KSub n r, Z e1 e2 * (Bmat n r e1 t * Bmat n r e2 t) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e1 _; rw [Finset.mul_sum]
          rw [hpull, hZt t]
  -- 6. ‖A* y‖_F^2 = yᵀ K y ≤ r * n * (y ⬝ᵥ y) → y ⬝ᵥ y ≤ r * n * (k - k²/R)
  have hAsy_norm : ∑ e1 : KSub n r, ∑ e2 : KSub n r, Asy e1 e2 * Asy e1 e2 =
      ∑ t : KSub n (r + 1), ∑ u : KSub n (r + 1),
        y t * ((∑ e : KSub n r, Bmat n r e t * Bmat n r e u) ^ 2) * y u :=
    frobenius_sq_adjoint n r y
  have hy_norm_le : y ⬝ᵥ y ≤ (r : ℝ) * (n : ℝ) * ((k : ℝ) - (k : ℝ) ^ 2 / R) := by
    have hcs : (y ⬝ᵥ y) ^ 2 ≤ ((k : ℝ) - (k : ℝ) ^ 2 / R) *
        (∑ e1 : KSub n r, ∑ e2 : KSub n r, Asy e1 e2 * Asy e1 e2) := by
      have h := sum_prod_mul_sq_le Z Asy
      rwa [hZ_Asy, hZ_norm] at h
    have hR2 : ∑ e1 : KSub n r, ∑ e2 : KSub n r, Asy e1 e2 * Asy e1 e2 ≤
        (r : ℝ) * (n : ℝ) * (y ⬝ᵥ y) := by
      rw [hAsy_norm]; exact kernel_centered_bound hn y hy_sum
    have hZ_nn : 0 ≤ (k : ℝ) - (k : ℝ) ^ 2 / R := by
      rw [← hZ_norm]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcs2 : (y ⬝ᵥ y) ^ 2 ≤ ((k : ℝ) - (k : ℝ) ^ 2 / R) * ((r : ℝ) * (n : ℝ) * (y ⬝ᵥ y)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hR2 hZ_nn)
    by_cases hy0 : y ⬝ᵥ y = 0
    · rw [hy0]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hZ_nn
    · have hy_pos : 0 < y ⬝ᵥ y :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hy0)
      nlinarith
  -- 7. Second moment bound (Equation 6): ∑ t, x t ^ 2 ≤ n * k * (r + k / R)
  let c : ℝ := (r : ℝ) + (k : ℝ) / R
  have hc_gt2 : 2 < c := by
    dsimp only [c]
    have hdiv : (0 : ℝ) < (k : ℝ) / R := div_pos hk_pos hR_pos
    linarith
  have hx_sq_le : ∑ t : KSub n (r + 1), x t ^ 2 ≤ (n : ℝ) * (k : ℝ) * c := by
    have hsN := succ_card_KSub_eq_n_R (r := r) hn1
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    have hpyth : ∑ t : KSub n (r + 1), x t ^ 2 =
        (y ⬝ᵥ y) + (Fintype.card (KSub n (r + 1)) : ℝ) * (((r : ℝ) + 1) * (k : ℝ) / R) ^ 2 := by
      have h1 : y ⬝ᵥ y = ∑ t : KSub n (r + 1),
          (x t ^ 2 - 2 * (((r : ℝ) + 1) * (k : ℝ) / R) * x t + (((r : ℝ) + 1) * (k : ℝ) / R) ^ 2) := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro t _; dsimp only [y]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hR0]
      have : (Fintype.card (KSub n (r + 1)) : ℝ) * ((r : ℝ) + 1) ^ 2 * (k : ℝ) ^ 2 =
          (n : ℝ) * R * ((r : ℝ) + 1) * (k : ℝ) ^ 2 := by
        linear_combination ((r : ℝ) + 1) * (k : ℝ) ^ 2 * hsN
      linarith
    rw [hpyth]
    have hconst : (Fintype.card (KSub n (r + 1)) : ℝ) * (((r : ℝ) + 1) * (k : ℝ) / R) ^ 2 =
        ((r : ℝ) + 1) * (n : ℝ) * (k : ℝ) ^ 2 / R := by
      field_simp [hR0]; nlinarith
    rw [hconst]
    have htarget : (r : ℝ) * (n : ℝ) * ((k : ℝ) - (k : ℝ) ^ 2 / R) +
        ((r : ℝ) + 1) * (n : ℝ) * (k : ℝ) ^ 2 / R = (n : ℝ) * (k : ℝ) * c := by
      dsimp only [c]; field_simp [hR0]; ring
    linarith
  -- 8. Scalar quadratic majorant h_c(u) = u^2 / c^2 + (1 - 2/c) * u
  let hc : ℝ → ℝ := fun u => u ^ 2 / c ^ 2 + (1 - 2 / c) * u
  have hge0 : ∀ t : KSub n (r + 1), 0 ≤ hc (x t) := by
    intro t
    have h1 : 0 ≤ 1 - 2 / c := by
      have hc0 : 0 < c := by linarith
      rw [sub_nonneg, div_le_one hc0]; linarith
    dsimp only [hc]
    exact add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg h1 (hx_nn t))
  have hge_sub : ∀ t : KSub n (r + 1), x t - 1 ≤ hc (x t) := by
    intro t
    have hc0 : c ≠ 0 := by linarith
    have hdiff : hc (x t) - (x t - 1) = (x t - c) ^ 2 / c ^ 2 := by
      dsimp only [hc]; field_simp [hc0]; ring
    have hnn : 0 ≤ (x t - c) ^ 2 / c ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hsum_F : ∑ t ∈ F, (x t - 1) ≤ ∑ t : KSub n (r + 1), hc (x t) := by
    calc ∑ t ∈ F, (x t - 1) ≤ ∑ t ∈ F, hc (x t) := Finset.sum_le_sum fun t _ => hge_sub t
      _ ≤ ∑ t : KSub n (r + 1), hc (x t) := Finset.sum_le_univ_sum_of_nonneg hge0
  have hsum_hc : ∑ t : KSub n (r + 1), hc (x t) ≤ (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
    have h1 : ∑ t : KSub n (r + 1), hc (x t) =
        (∑ t : KSub n (r + 1), x t ^ 2) / c ^ 2 + (1 - 2 / c) * (∑ t : KSub n (r + 1), x t) := by
      simp only [hc, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [h1, hx_sum]
    have hc0 : 0 < c := by linarith
    have hdiv : (∑ t : KSub n (r + 1), x t ^ 2) / c ^ 2 ≤ ((n : ℝ) * (k : ℝ) * c) / c ^ 2 :=
      div_le_div_of_nonneg_right hx_sq_le (sq_nonneg c)
    have hsimp : ((n : ℝ) * (k : ℝ) * c) / c ^ 2 + (1 - 2 / c) * ((n : ℝ) * (k : ℝ)) =
        (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
      field_simp [ne_of_gt hc0]; ring
    linarith
  have hmain : (P * lapSimp F).trace - (F.card : ℝ) ≤ (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
    rw [htr_PL]
    have hF : ∑ t ∈ F, (x t - 1) = (∑ t ∈ F, x t) - (F.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hident : (n : ℝ) * (k : ℝ) * (1 - 1 / c) =
      (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * R + (k : ℝ)) / ((r : ℝ) * R + (k : ℝ)) := by
    dsimp only [c]
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    have hden : (r : ℝ) * R + (k : ℝ) ≠ 0 := by nlinarith
    have hc0 : (r : ℝ) + (k : ℝ) / R ≠ 0 := by linarith
    field_simp [hR0, hden, hc0]; ring
  linarith

/-- Spectral bridge: extract active positive eigenspace `P` of rank `m ≤ min(k, R)`. -/
private lemma spectral_reduction {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) :
    ∃ m : ℕ, m ≤ k ∧ m ≤ Rdim n r ∧
      ((m = 0 ∧ sumTopEigs F k = 0) ∨
       (1 ≤ m ∧ sumTopEigs F k - (F.card : ℝ) ≤
         (n : ℝ) * (m : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (m : ℝ)) /
           ((r : ℝ) * (Rdim n r : ℝ) + (m : ℝ)))) := by
  have hr1 : 1 ≤ r := by omega
  have hn1 : 1 ≤ n := by omega
  let hL := lapSimp_isHermitian F
  let M := Fintype.card (KSub n r)
  let eqvE : Fin M ≃ KSub n r := Fintype.equivOfCardEq (Fintype.card_fin M)
  let ev : Fin M → (KSub n r → ℝ) := fun i => (hL.eigenvectorBasis (eqvE i)).ofLp
  have hev_eig : ∀ i : Fin M, lapSimp F *ᵥ ev i = hL.eigenvalues₀ i • ev i := by
    intro i
    have h1 := hL.mulVec_eigenvectorBasis (eqvE i)
    have h2 : hL.eigenvalues (eqvE i) = hL.eigenvalues₀ i := by
      simp [Matrix.IsHermitian.eigenvalues, eqvE]
    simpa [ev, h2] using h1
  have hev_dot : ∀ i j : Fin M, ev i ⬝ᵥ ev j = if i = j then 1 else 0 := by
    intro i j
    have horth := hL.eigenvectorBasis.orthonormal
    have hinner := orthonormal_iff_ite.mp horth (eqvE i) (eqvE j)
    have hdot : ev i ⬝ᵥ ev j = @inner ℝ _ _ (hL.eigenvectorBasis (eqvE i)) (hL.eigenvectorBasis (eqvE j)) := by
      simp [ev, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot, hinner]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, eqvE.injective.ne hij]
  have heig_nn : ∀ i : Fin M, 0 ≤ hL.eigenvalues₀ i := by
    intro i
    have hpsd := lapSimp_posSemidef F
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd
    have h1 := hpsd.2 (ev i)
    simp only [star_trivial] at h1
    rw [hev_eig i, dotProduct_smul, smul_eq_mul, hev_dot i i, if_pos rfl, mul_one] at h1
    exact h1
  let Act : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.val < k ∧ 0 < hL.eigenvalues₀ i)
  let m : ℕ := Act.card
  have hm_le_k : m ≤ k := by
    calc m = Act.card := rfl
      _ = (Act.image Fin.val).card := (Finset.card_image_of_injective Act Fin.val_injective).symm
      _ ≤ (Finset.range k).card := Finset.card_le_card (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
          exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2.1)
      _ = k := Finset.card_range k
  have hsum_eq : sumTopEigs F k = ∑ i ∈ Act, hL.eigenvalues₀ i := by
    unfold sumTopEigs
    have h1 : ∑ i : Fin k, (if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), hL.eigenvalues₀ i := by
      have hfilt : ∑ i : Fin k, (if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < M),
            if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i.val < M <;> simp [h]
      rw [hfilt]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
      · intro j hj
        have hjk : j.val < k := (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.val, hjk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have him : i.val < M := (Finset.mem_filter.1 hi).2
        simp [him]
    rw [h1]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩) ?_
    intro i hi hnot
    have hik : i.val < k := (Finset.mem_filter.1 hi).2
    have hle0 : ¬(0 < hL.eigenvalues₀ i) := fun hpos =>
      hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hik, hpos⟩)
    linarith [heig_nn i]
  let P : Matrix (KSub n r) (KSub n r) ℝ := fun e1 e2 => ∑ i ∈ Act, ev i e1 * ev i e2
  have hPT : Pᵀ = P := by
    ext e1 e2; rw [Matrix.transpose_apply]; dsimp only [P]
    apply Finset.sum_congr rfl; intro i _; ring
  have hP2 : P * P = P := by
    ext e1 e2
    rw [Matrix.mul_apply]; dsimp only [P]
    have hexp : ∀ e : KSub n r,
        (∑ i ∈ Act, ev i e1 * ev i e) * (∑ j ∈ Act, ev j e * ev j e2) =
        ∑ i ∈ Act, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2) := by
      intro e; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    simp_rw [hexp]
    calc ∑ e : KSub n r, ∑ i ∈ Act, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2)
        = ∑ i ∈ Act, ∑ j ∈ Act, (ev i ⬝ᵥ ev j) * (ev i e1 * ev j e2) := by
          rw [Finset.sum_comm]
          have hsw : ∀ i ∈ Act, ∑ e : KSub n r, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2) =
              ∑ j ∈ Act, ∑ e : KSub n r, ev i e1 * ev i e * (ev j e * ev j e2) := fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hsw]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [dotProduct, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ i ∈ Act, ev i e1 * ev i e2 := by
          apply Finset.sum_congr rfl; intro i hi
          simp_rw [hev_dot, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hi, ite_true]
  have hWP : Wmat n r * P = P := by
    have hWev : ∀ i ∈ Act, Wmat n r *ᵥ ev i = ev i := by
      intro i hi
      have hpos : 0 < hL.eigenvalues₀ i := (Finset.mem_filter.1 hi).2.2
      have h1 : hL.eigenvalues₀ i • (Wmat n r *ᵥ ev i) = hL.eigenvalues₀ i • ev i := by
        rw [← Matrix.mulVec_smul, ← hev_eig i, Matrix.mulVec_mulVec, Wmat_mul_lapSimp hr1 hn1 F, hev_eig i]
      exact smul_right_injective _ (ne_of_gt hpos) h1
    ext e1 e2
    rw [Matrix.mul_apply]; dsimp only [P]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have h1 : ∑ e : KSub n r, Wmat n r e1 e * (ev i e * ev i e2) = (Wmat n r *ᵥ ev i) e1 * ev i e2 := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [h1, hWev i hi]
  have hPtr : P.trace = (m : ℝ) := by
    unfold Matrix.trace Matrix.diag
    simp only [P]
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Act, ∑ e : KSub n r, ev i e * ev i e = 1 := fun i _ => by
      simpa [dotProduct] using hev_dot i i
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hm_le_R : m ≤ Rdim n r := by
    have hPW : P * Wmat n r = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    have hWP_sq : (Wmat n r - P) * (Wmat n r - P) = Wmat n r - P := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Wmat_mul_Wmat hr1 hn1, hWP, hPW, hP2]
    have hWP_T : (Wmat n r - P)ᵀ = Wmat n r - P := by simp [Wmat_transpose, hPT]
    have htr_nn : 0 ≤ (Wmat n r - P).trace := by
      rw [← hWP_sq]
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      apply Finset.sum_nonneg; intro e1 _
      apply Finset.sum_nonneg; intro e2 _
      have := congrFun (congrFun hWP_T e2) e1
      simp only [Matrix.transpose_apply] at this
      rw [this]; exact mul_self_nonneg _
    rw [Matrix.trace_sub, Wmat_trace hn1, hPtr] at htr_nn
    have : (m : ℝ) ≤ (Rdim n r : ℝ) := by linarith
    exact_mod_cast this
  have htr_PL : (P * lapSimp F).trace = ∑ i ∈ Act, hL.eigenvalues₀ i := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]; dsimp only [P]
    simp only [Finset.sum_mul]
    have hsw : ∀ e1 : KSub n r, ∑ e2 : KSub n r, ∑ i ∈ Act, ev i e1 * ev i e2 * lapSimp F e2 e1 =
        ∑ i ∈ Act, ∑ e2 : KSub n r, ev i e1 * ev i e2 * lapSimp F e2 e1 := fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have hsym : ∀ e1 e2 : KSub n r, lapSimp F e2 e1 = lapSimp F e1 e2 := fun e1 e2 => by
      have := congrFun (congrFun (lapSimp_isHermitian F) e1) e2
      simpa [Matrix.conjTranspose_apply] using this
    calc ∑ e1 : KSub n r, ∑ e2 : KSub n r, ev i e1 * ev i e2 * lapSimp F e2 e1
        = ev i ⬝ᵥ (lapSimp F *ᵥ ev i) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e1 _
          apply Finset.sum_congr rfl; intro e2 _; rw [hsym e1 e2]; ring
      _ = hL.eigenvalues₀ i := by
          rw [hev_eig i, dotProduct_smul, smul_eq_mul, hev_dot i i, if_pos rfl, mul_one]
  refine ⟨m, hm_le_k, hm_le_R, ?_⟩
  by_cases hm0 : m = 0
  · left
    have hAct_empty : Act = ∅ := Finset.card_eq_zero.1 hm0
    exact ⟨hm0, by rw [hsum_eq, hAct_empty, Finset.sum_empty]⟩
  · right
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    refine ⟨hm1, ?_⟩
    rw [hsum_eq, ← htr_PL]
    exact projector_bound hr hn F m hm1 P hPT hP2 hWP hPtr

/-- Monotonicity of `k ↦ n * k * ((r - 1) * R + k) / (r * R + k)` on `0 ≤ m ≤ k`. -/
private lemma moment_rhs_mono {n r R m k : ℝ} (hn : 0 ≤ n) (hr : 1 ≤ r) (hR : 0 < R)
    (hm : 0 ≤ m) (hmk : m ≤ k) :
    n * m * ((r - 1) * R + m) / (r * R + m) ≤ n * k * ((r - 1) * R + k) / (r * R + k) := by
  have hd1 : 0 < r * R + m := by nlinarith
  have hd2 : 0 < r * R + k := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : n * k * ((r - 1) * R + k) * (r * R + m) -
      n * m * ((r - 1) * R + m) * (r * R + k) =
      n * (k - m) * (r * (r - 1) * R ^ 2 + r * R * (k + m) + k * m) := by ring
  have hnn : 0 ≤ n * (k - m) * (r * (r - 1) * R ^ 2 + r * R * (k + m) + k * m) := by
    have h1 : 0 ≤ k - m := by linarith
    have h2 : 0 ≤ r - 1 := by linarith
    have h3 : 0 ≤ k := by linarith
    have h4 : 0 ≤ r * (r - 1) * R ^ 2 + r * R * (k + m) + k * m := by positivity
    positivity
  linarith

/-! ## Section 5: Main Theorems for All Dimensions `r ≥ 2` -/

/-- Threshold quadratic coefficients `a(n,r)` and `b(n,r)` (Equation 2). -/
def threshA (n r : ℕ) : ℝ :=
  (r : ℝ) * (Rdim n r : ℝ) + 2 * (r : ℝ) - 1 - 2 * (n : ℝ)

def threshB (n r : ℕ) : ℝ :=
  (Rdim n r : ℝ) * ((r : ℝ) * (2 * (r : ℝ) - 1) - 2 * (n : ℝ) * ((r : ℝ) - 1))

/-- **Theorem 1 (All-Dimensional Universal Moment Bound, Equation 1):**
    For all `r ≥ 2`, `n ≥ r + 1`, every `r`-simplex family `F` on `Fin n`, and every `1 ≤ k ≤ R`,
      `S_k(L_F) - |F| ≤ n * k * ((r - 1) * R + k) / (r * R + k)`. -/
theorem lew_moment_bound_general {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) (_hk1 : 1 ≤ k) (_hkR : k ≤ Rdim n r) :
    sumTopEigs F k - (F.card : ℝ) ≤
      (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) /
        ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) := by
  have hR_pos := Rdim_pos hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  obtain ⟨m, hmk, _, hcase⟩ := spectral_reduction hr hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have hrm : (0 : ℝ) ≤ (r : ℝ) - 1 := by linarith
    have hnum : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) := by positivity
    have hden : (0 : ℝ) < (r : ℝ) * (Rdim n r : ℝ) + (k : ℝ) := by nlinarith
    have h2 : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) /
        ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) := div_nonneg hnum (le_of_lt hden)
    linarith
  · exact le_trans hbd (moment_rhs_mono (by positivity) hr1 hR_pos (by positivity) (Nat.cast_le.2 hmk))

/-- **Theorem 2 (Lew's Conjecture 1.5 for All Dimensions `r ≥ 2` at All High Indices):**
    For all `r ≥ 2`, `n ≥ r + 1`, every `r`-simplex family `F` on `Fin n`, and every `k ≥ 1`
    satisfying the exact threshold quadratic `k^2 + threshA n r * k + threshB n r ≥ 0`,
      `S_k(L_F) ≤ |F| + k * (k - 1) / 2 + r * k`. -/
theorem lew_high_indices_general {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) (hk1 : 1 ≤ k)
    (hthresh : 0 ≤ (k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) :
    sumTopEigs F k ≤ (F.card : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨m, hmk, _, hcase⟩ := spectral_reduction hr hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
    have h3 : (0 : ℝ) ≤ (r : ℝ) * (k : ℝ) := by nlinarith
    linarith
  · have h1 := le_trans hbd (moment_rhs_mono (by positivity) hr1 hR_pos (by positivity) (Nat.cast_le.2 hmk))
    have hden : 0 < (r : ℝ) * (Rdim n r : ℝ) + (k : ℝ) := by nlinarith
    have hcomp : (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) /
        ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) ≤
        (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ) := by
      rw [div_le_iff₀ hden]
      have hident : 2 * (((k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ)) *
            ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) -
            (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ))) =
          (k : ℝ) * ((k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) := by
        unfold threshA threshB; ring
      have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) :=
        mul_nonneg (le_of_lt hk_pos) hthresh
      linarith
    linarith

/-- **Theorem 3 (Strict Inequality Above Threshold for All Dimensions `r ≥ 2`):**
    Whenever `k ≥ 1` and `k^2 + threshA n r * k + threshB n r > 0`,
      `S_k(L_F) < |F| + k * (k - 1) / 2 + r * k`. -/
theorem lew_high_indices_general_strict {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) (hk1 : 1 ≤ k)
    (hthresh : 0 < (k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) :
    sumTopEigs F k < (F.card : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  obtain ⟨m, hmk, _, hcase⟩ := spectral_reduction hr hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) / 2 := by nlinarith
    have h3 : (0 : ℝ) < (r : ℝ) * (k : ℝ) := by nlinarith
    linarith
  · have h1 := le_trans hbd (moment_rhs_mono (by positivity) hr1 hR_pos (by positivity) (Nat.cast_le.2 hmk))
    have hden : 0 < (r : ℝ) * (Rdim n r : ℝ) + (k : ℝ) := by nlinarith
    have hcomp : (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ)) /
        ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) <
        (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ) := by
      rw [div_lt_iff₀ hden]
      have hident : 2 * (((k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ)) *
            ((r : ℝ) * (Rdim n r : ℝ) + (k : ℝ)) -
            (n : ℝ) * (k : ℝ) * (((r : ℝ) - 1) * (Rdim n r : ℝ) + (k : ℝ))) =
          (k : ℝ) * ((k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) := by
        unfold threshA threshB; ring
      have hpos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r) :=
        mul_pos hk_pos hthresh
      linarith
    linarith

/-- Binomial lower bound: `(r - 1 + q).choose (r - 1) ≥ 1 + (r - 1) * q` for `r ≥ 1`. -/
private lemma choose_ge_linear (r : ℕ) (hr : 1 ≤ r) :
    ∀ q : ℕ, 1 + (r - 1) * q ≤ (r - 1 + q).choose (r - 1) := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    by_cases hr2 : 2 ≤ r
    · have h1 : r - 1 + (q + 1) = (r - 1 + q) + 1 := by omega
      rw [h1]
      have hstep : (r - 1 + q + 1).choose (r - 1) =
          (r - 1 + q).choose (r - 1) + (r - 1 + q).choose (r - 2) := by
        have hrm : r - 1 = (r - 2) + 1 := by omega
        conv_lhs => rw [hrm]
        rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hrm, add_comm]
      have hsub : r - 1 ≤ (r - 1 + q).choose (r - 2) := by
        have hle : (r - 1).choose (r - 2) ≤ (r - 1 + q).choose (r - 2) :=
          Nat.choose_le_choose (r - 2) (by omega)
        have hval : (r - 1).choose (r - 2) = r - 1 := by
          have : r - 1 = (r - 2) + 1 := by omega
          rw [this, Nat.choose_succ_self_right]
        omega
      rw [hstep]; nlinarith
    · have hr_eq : r = 1 := by omega
      subst hr_eq; simp

/-- **Theorem 4 (Cone Dimension Always Clears the Threshold, Section 5):**
    For all `r ≥ 2`, `n ≥ r + 1`, and every `k ≥ d = (n - 2).choose (r - 1)`,
    `k^2 + threshA n r * k + threshB n r ≥ 0`, so Lew's Conjecture 1.5 holds unconditionally
    for all `k ≥ (n - 2).choose (r - 1)`. -/
theorem lew_high_indices_from_cone_dim {n r : ℕ} (hr : 2 ≤ r) (hn : r + 1 ≤ n)
    (F : Finset (KSub n (r + 1))) (k : ℕ) (hk : (n - 2).choose (r - 1) ≤ k) :
    sumTopEigs F k ≤ (F.card : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 + (r : ℝ) * (k : ℝ) := by
  let d : ℕ := (n - 2).choose (r - 1)
  have hd_pos : 1 ≤ d := Nat.choose_pos (by omega)
  have hk1 : 1 ≤ k := le_trans hd_pos hk
  -- First show d satisfies the threshold quadratic (Equation 8)
  have hrR : (r : ℝ) * (Rdim n r : ℝ) = ((n : ℝ) - 1) * (d : ℝ) := by
    have hnat : r * (n - 1).choose r = (n - 1) * (n - 2).choose (r - 1) := by
      have hn2 : 1 ≤ n - 1 := by omega
      have := succ_mul_choose_eq (n := n - 1) (r := r - 1) hn2
      have h1 : r - 1 + 1 = r := by omega
      have h2 : n - 1 - 1 = n - 2 := by omega
      rwa [h1, h2] at this
    have hcast : (r : ℝ) * ((n - 1).choose r : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).choose (r - 1) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
  have hd_ge : 1 + ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1) ≤ (d : ℝ) := by
    have hnat := choose_ge_linear r (by omega) (n - r - 1)
    have h1 : r - 1 + (n - r - 1) = n - 2 := by omega
    rw [h1] at hnat
    have hcast : (1 : ℝ) + ((r - 1 : ℕ) : ℝ) * ((n - r - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
      Nat.cast_one] at hcast
    exact hcast
  have hqd : 0 ≤ (d : ℝ) ^ 2 + threshA n r * (d : ℝ) + threshB n r := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hR_eq : (Rdim n r : ℝ) = ((n : ℝ) - 1) * (d : ℝ) / (r : ℝ) := by
      rw [eq_div_iff (ne_of_gt hr_pos)]; linarith
    have hfactor : (r : ℝ) * ((d : ℝ) ^ 2 + threshA n r * (d : ℝ) + threshB n r) =
        (n : ℝ) * (d : ℝ) *
          ((r : ℝ) * ((d : ℝ) - 1) - 2 * ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1)) := by
      unfold threshA threshB; rw [hR_eq]; field_simp [ne_of_gt hr_pos]; ring
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hn_ge : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hq_nn : 0 ≤ ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hgap : 0 ≤ (r : ℝ) * ((d : ℝ) - 1) - 2 * ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1) := by
      have h1 : (r : ℝ) * (((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1)) ≤ (r : ℝ) * ((d : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      nlinarith
    have hprod : 0 ≤ (n : ℝ) * (d : ℝ) *
        ((r : ℝ) * ((d : ℝ) - 1) - 2 * ((r : ℝ) - 1) * ((n : ℝ) - (r : ℝ) - 1)) :=
      mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgap
    nlinarith
  -- Since q(t) = t^2 + a*t + b has b ≤ 0 (hence q(0) ≤ 0) and q(d) ≥ 0 for d > 0, q(k) ≥ 0 for all k ≥ d!
  have hb_le : threshB n r ≤ 0 := by
    unfold threshB
    have hR_nn : (0 : ℝ) ≤ (Rdim n r : ℝ) := by positivity
    have hr_ge2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hn_ge : (r : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : (r : ℝ) * (2 * (r : ℝ) - 1) - 2 * (n : ℝ) * ((r : ℝ) - 1) ≤ 0 := by nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos hR_nn h1
  have hqk : 0 ≤ (k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r := by
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hdk : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    -- k * (k^2 + a*k + b) ≥ ... simpler: (d + s)^2 + a(d + s) + b = q(d) + s*(2d + s + a)
    -- and d*(2d + a) = d^2 + (d^2 + a*d + b) - b ≥ d^2 > 0!
    have h2da : 0 ≤ 2 * (d : ℝ) + threshA n r := by nlinarith
    have hexp : (k : ℝ) ^ 2 + threshA n r * (k : ℝ) + threshB n r =
        ((d : ℝ) ^ 2 + threshA n r * (d : ℝ) + threshB n r) +
        ((k : ℝ) - (d : ℝ)) * (2 * (d : ℝ) + threshA n r + ((k : ℝ) - (d : ℝ))) := by ring
    rw [hexp]; nlinarith
  exact lew_high_indices_general hr hn F k hk1 hqk

end LewAllDimensions

/-! ## Gate 3: Axiom Audit -/
#print axioms LewAllDimensions.lew_moment_bound_general
#print axioms LewAllDimensions.lew_high_indices_general
#print axioms LewAllDimensions.lew_high_indices_general_strict
#print axioms LewAllDimensions.lew_high_indices_from_cone_dim

/-! ## Restriction to the lower faces of a complex -/

namespace LewAllDimensions
open Matrix
theorem referee_face_charpoly {n r : ℕ} (F : Finset (KSub n (r+1)))
    (H : Finset (KSub n r))
    (closed : ∀ t ∈ F, ∀ e : KSub n r, e.val ⊆ t.val → e ∈ H) :
    (lapSimp F).charpoly = ((lapSimp F).submatrix
      (fun e : {e // e ∈ H} => e.val) (fun e : {e // e ∈ H} => e.val)).charpoly *
      Polynomial.X ^ Fintype.card {e : KSub n r // e ∉ H} := by
  classical
  let E := Equiv.sumCompl (fun e : KSub n r => e ∈ H)
  let L := lapSimp F
  let A := L.submatrix (fun e : {e // e ∈ H} => e.val) (fun e : {e // e ∈ H} => e.val)
  have row (e j : KSub n r) (h : e ∉ H) : L e j = 0 :=
    Finset.sum_eq_zero fun t ht => by
      rw [Bmat_eq_zero_of_not_sub e t (fun hs => h (closed t ht e hs)), zero_mul]
  have col (i e : KSub n r) (h : e ∉ H) : L i e = 0 := by
    change (∑ t ∈ F, Bmat n r i t * Bmat n r e t) = 0
    exact Finset.sum_eq_zero fun t ht => by
      rw [Bmat_eq_zero_of_not_sub e t (fun hs => h (closed t ht e hs)), mul_zero]
  have blocks : reindex E.symm E.symm L = fromBlocks A 0 0 0 := by
    ext i j
    cases i with
    | inl i => cases j with
               | inl j => rfl
               | inr j => exact col _ _ j.property
    | inr i => cases j <;> exact row _ _ i.property
  rw [← charpoly_reindex E.symm L, blocks, charpoly_fromBlocks_zero₁₂, charpoly_zero]
end LewAllDimensions

open Matrix Polynomial
namespace Referee
theorem sorted_pad {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {M : Matrix ι ι ℝ} {A : Matrix κ κ ℝ} (hM : M.IsHermitian) (hA : A.PosSemidef)
    (q : ℕ) (h : M.charpoly = A.charpoly * X ^ q) :
    List.ofFn hM.eigenvalues₀ = List.ofFn hA.1.eigenvalues₀ ++ List.replicate q 0 := by
  classical
  have vals {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsHermitian) :
      (List.ofFn hT.eigenvalues₀ : Multiset ℝ) = T.charpoly.roots := by
    rw [hT.roots_charpoly_eq_eigenvalues₀, Fin.univ_val_map]
    rfl
  have perm : (List.ofFn hM.eigenvalues₀).Perm (List.ofFn hA.1.eigenvalues₀ ++ List.replicate q 0) := by
    apply Multiset.coe_eq_coe.mp
    rw [← Multiset.coe_add, vals hM, vals hA.1, h, Polynomial.roots_mul
      (mul_ne_zero A.charpoly_monic.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero)), Polynomial.roots_X_pow]
    simp [Multiset.nsmul_singleton, Multiset.coe_replicate]
  apply perm.eq_of_pairwise' (r := (· ≥ ·)) hM.eigenvalues₀_antitone.sortedGE_ofFn.pairwise
  apply List.pairwise_append.mpr
  refine ⟨hA.1.eigenvalues₀_antitone.sortedGE_ofFn.pairwise, ?_, ?_⟩
  · simp
  · intro a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have he : b = 0 := (List.eq_of_mem_replicate hb)
    subst b
    simpa [Matrix.IsHermitian.eigenvalues] using
      hA.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) i)
end Referee

namespace LewAllDimensions
open Matrix
theorem referee_face_spectrum {n r : ℕ} (F : Finset (KSub n (r+1)))
    (H : Finset (KSub n r))
    (closed : ∀ t ∈ F, ∀ e : KSub n r, e.val ⊆ t.val → e ∈ H) :
    let A := (lapSimp F).submatrix
      (fun e : {e // e ∈ H} => e.val) (fun e : {e // e ∈ H} => e.val)
    let hA : A.PosSemidef := (lapSimp_posSemidef F).submatrix _
    List.ofFn (lapSimp_isHermitian F).eigenvalues₀ =
      List.ofFn hA.1.eigenvalues₀ ++ List.replicate (Fintype.card {e : KSub n r // e ∉ H}) 0 :=
  Referee.sorted_pad (lapSimp_isHermitian F) ((lapSimp_posSemidef F).submatrix _) _ (referee_face_charpoly F H closed)
end LewAllDimensions

#print axioms LewAllDimensions.referee_face_charpoly
#print axioms Referee.sorted_pad
#print axioms LewAllDimensions.referee_face_spectrum

namespace LewAllDimensions

-- On the complete triangle family on four vertices, P(2) = 0 and P(3) = 6.
example : sumTopEigs (Finset.univ : Finset (KSub 4 3)) 2 ≤
    ((Finset.univ : Finset (KSub 4 3)).card : ℝ) + 2 * (2 - 1) / 2 + 2 * 2 :=
  lew_high_indices_general (r := 2) (by decide) (by decide) _ 2 (by decide)
    (by norm_num [threshA, threshB, Rdim, Nat.choose])

example : sumTopEigs (Finset.univ : Finset (KSub 4 3)) 3 <
    ((Finset.univ : Finset (KSub 4 3)).card : ℝ) + 3 * (3 - 1) / 2 + 2 * 3 :=
  lew_high_indices_general_strict (r := 2) (by decide) (by decide) _ 3 (by decide)
    (by norm_num [threshA, threshB, Rdim, Nat.choose])

end LewAllDimensions
