import Mathlib

/-!
# Triangle families with triple junctions and equal-link suspensions

For the oriented boundary in Alan Lew's Conjecture 1.5 (arXiv:2508.04209),
this file proves all indices for triangle families on at most six supporting
vertices or of maximum edge degree three. Equal-link suspensions in arbitrary
dimension inherit every base inequality through the specified index.
The vertex labels need not all occur and the spectrum is padded with zeros.
-/

open scoped BigOperators Matrix
open Matrix Polynomial

namespace LewAllDimensions

abbrev KSub (n j : ℕ) := { s : Finset (Fin n) // s.card = j }

def posIn {n : ℕ} (s : Finset (Fin n)) (v : Fin n) : ℕ :=
  (s.filter (· < v)).card

def Cmat (n j : ℕ) : Matrix (KSub n j) (KSub n (j + 1)) ℝ :=
  fun e t => if e.1 ⊆ t.1 then 1 else 0

def Bmat (n r : ℕ) : Matrix (KSub n r) (KSub n (r + 1)) ℝ :=
  fun e t => ∑ v ∈ t.1, if t.1.erase v = e.1 then (-1 : ℝ) ^ (posIn t.1 v) else 0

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

noncomputable def sumTopEigs {n r : ℕ} (F : Finset (KSub n (r + 1))) (k : ℕ) : ℝ :=
  ∑ i : Fin k,
    if h : i.val < Fintype.card (KSub n r) then
      (lapSimp_isHermitian F).eigenvalues₀ ⟨i.val, h⟩
    else 0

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

/-! ## Restricting the lower-face coordinates -/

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

theorem referee_face_spectrum {n r : ℕ} (F : Finset (KSub n (r+1)))
    (H : Finset (KSub n r))
    (closed : ∀ t ∈ F, ∀ e : KSub n r, e.val ⊆ t.val → e ∈ H) :
    let A := (lapSimp F).submatrix
      (fun e : {e // e ∈ H} => e.val) (fun e : {e // e ∈ H} => e.val)
    let hA : A.PosSemidef := (lapSimp_posSemidef F).submatrix _
    List.ofFn (lapSimp_isHermitian F).eigenvalues₀ =
      List.ofFn hA.1.eigenvalues₀ ++ List.replicate (Fintype.card {e : KSub n r // e ∉ H}) 0 :=
  sorted_pad (lapSimp_isHermitian F) ((lapSimp_posSemidef F).submatrix _) _ (referee_face_charpoly F H closed)

/-- Scalar form of the two-plane reinsertion estimate. -/
theorem rotated_plane_bound {c s p q W Y d m : ℝ}
    (unit : c^2 + s^2 = 1) (plane : W + Y ≤ m)
    (rankOne : Y - q^2 ≤ m - d) (bessel : p^2 + q^2 ≤ d) :
    c^2 + 2*c*s*p + s^2*W + Y ≤ m + 1 := by
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr plane),
    mul_nonneg (sq_nonneg c) (sub_nonneg.mpr rankOne),
    mul_nonneg (sq_nonneg c) (sub_nonneg.mpr bessel),
    sq_nonneg (s-c*p), congrArg (· * (m+1-Y)) unit]

/-! ## Passing from the upper Laplacian to the facet Gram matrix -/

private def boundary {n r : ℕ} (F : Finset (KSub n (r+1))) :
    Matrix (KSub n r) F ℝ := fun i j => Bmat n r i j.val

private def gram {n r : ℕ} (F : Finset (KSub n (r+1))) := (boundary F)ᵀ * boundary F

private lemma gram_psd {n r : ℕ} (F : Finset (KSub n (r+1))) : (gram F).PosSemidef := by
  simpa [gram] using Matrix.posSemidef_conjTranspose_mul_self (boundary F)

private lemma lap_eq {n r : ℕ} (F : Finset (KSub n (r+1))) :
    lapSimp F = boundary F * (boundary F)ᵀ := by
  ext i j
  exact (Finset.sum_subtype F (fun _ => Iff.rfl) (fun t => Bmat n r i t * Bmat n r j t))

private def entry (l : List ℝ) (i : ℕ) := l[i]?.getD 0

private lemma entry_pad (l : List ℝ) (z i : ℕ) :
    entry (l ++ List.replicate z 0) i = entry l i := by
  by_cases h : i < l.length
  · simp [entry, List.getElem?_append, h]
  · simp [entry, List.getElem?_append, h, List.getElem?_replicate]
    split <;> rfl

private lemma entry_eq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (h : A.IsHermitian) (i : ℕ) : entry (List.ofFn h.eigenvalues₀) i =
    if hi : i < Fintype.card ι then h.eigenvalues₀ ⟨i,hi⟩ else 0 := by
  by_cases hi : i < Fintype.card ι <;> simp [entry, hi]

private lemma gram_entry {n r : ℕ} (F : Finset (KSub n (r+1))) (i : ℕ) :
    entry (List.ofFn (lapSimp_isHermitian F).eigenvalues₀) i =
    entry (List.ofFn (gram_psd F).1.eigenvalues₀) i := by
  classical
  by_cases hc : Fintype.card F ≤ Fintype.card (KSub n r)
  · have h := Matrix.charpoly_mul_comm_of_le (boundary F) (boundary F)ᵀ hc
    rw [← lap_eq, mul_comm (X ^ _) _] at h
    rw [sorted_pad _ (gram_psd F) _ h, entry_pad]
  · have h := Matrix.charpoly_mul_comm_of_le (boundary F)ᵀ (boundary F) (le_of_not_ge hc)
    rw [← lap_eq, mul_comm (X ^ _) _] at h
    rw [sorted_pad (gram_psd F).1 (lapSimp_posSemidef F) _ h, entry_pad]

private lemma sum_gram {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ) :
    sumTopEigs F k = ∑ i : Fin (Fintype.card F) with i.val < k, (gram_psd F).1.eigenvalues₀ i := by
  classical
  unfold sumTopEigs
  simp_rw [← entry_eq, gram_entry, entry_eq]
  rw [← Finset.sum_filter_of_ne (p := fun i : Fin k => i.val < Fintype.card F) (s := Finset.univ) (f := fun i => if h : i.val < Fintype.card F then (gram_psd F).1.eigenvalues₀ ⟨i.val,h⟩ else 0) (by intro i _ h; by_contra hn; exact h (dif_neg hn))]
  apply Finset.sum_bij (fun (i : Fin k) hi => (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (Fintype.card F)))
  · intro i _; simp [i.isLt]
  · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin (Fintype.card F) → ℕ) h)
  · intro j hj
    exact ⟨⟨j.val,(Finset.mem_filter.mp hj).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩, rfl⟩
  · intro i hi; exact dif_pos (Finset.mem_filter.mp hi).2

/-! ## Ridge degrees and centered spectral moments -/

/-- Number of facets containing a given ridge. -/
def ridgeDegree {n r : ℕ} (F : Finset (KSub n (r+1))) (e : KSub n r) : ℕ :=
  (F.filter (fun t => e.val ⊆ t.val)).card

/-- Each unordered adjacent facet pair contributes two ordered incidences. -/
def twiceRidgePairs {n r : ℕ} (F : Finset (KSub n (r+1))) : ℕ :=
  ∑ e : KSub n r, ridgeDegree F e * (ridgeDegree F e - 1)

private lemma degree_sum {n r : ℕ} (F : Finset (KSub n (r+1))) (e : KSub n r) :
    ∑ t : F, Cmat n r e t.val = (ridgeDegree F e : ℝ) := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl) (fun t => Cmat n r e t)]
  simp [Cmat, ridgeDegree]

private lemma total_degree {n r : ℕ} (F : Finset (KSub n (r+1))) :
    ∑ e : KSub n r, (ridgeDegree F e : ℝ) = F.card * ((r : ℝ)+1) := by
  simp_rw [← degree_sum, Finset.sum_comm (s := (Finset.univ : Finset (KSub n r)))
    (t := (Finset.univ : Finset F)), Cmat_col_sum]
  simp
  ring

private lemma gram_diag {n r : ℕ} (F : Finset (KSub n (r+1))) (t : F) :
    gram F t t = (r : ℝ)+1 := by
  simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, boundary, Bmat_sq_eq_Cmat]
  exact Cmat_col_sum n r t.val

private lemma gram_sqtrace {n r : ℕ} (F : Finset (KSub n (r+1))) :
    ((gram F)^2).trace = F.card*((r : ℝ)+1)^2 + twiceRidgePairs F := by
  classical
  have symmG (i j : F) : gram F j i = gram F i j := (gram_psd F).1.apply i j
  have ent (i j : F) : gram F i j ^ 2 =
      (if i = j then (r : ℝ)*(r+1) else 0) + ∑ e, Cmat n r e i.val * Cmat n r e j.val := by
    simpa [gram, Matrix.mul_apply, boundary, Subtype.val_inj] using kernel_eq_rs_add_Cmat n r i.val j.val
  have pairwiseSum : ∑ i : F, ∑ j : F, ∑ e, Cmat n r e i.val * Cmat n r e j.val =
      ∑ e, (ridgeDegree F e : ℝ)^2 := by
    simp_rw [← degree_sum, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (KSub n r))) (t := (Finset.univ : Finset F))]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  have splitDeg (e : KSub n r) : (ridgeDegree F e : ℝ)^2 =
      (ridgeDegree F e * (ridgeDegree F e - 1) : ℕ) + (ridgeDegree F e : ℝ) := by
    cases h : ridgeDegree F e <;> simp
    ring
  have symmTerm (i j : F) : gram F i j * gram F j i = gram F i j ^ 2 := by rw [symmG i j, sq]
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symmTerm, ent, Finset.sum_add_distrib]
  rw [pairwiseSum]
  simp_rw [splitDeg, Finset.sum_add_distrib, total_degree]
  simp [twiceRidgePairs]
  ring

private lemma eigen_moments {n r : ℕ} (F : Finset (KSub n (r+1))) :
    let evs := (gram_psd F).1.eigenvalues₀
    (∑ i, (evs i - ((r : ℝ)+1))) = 0 ∧
    (∑ i, (evs i - ((r : ℝ)+1))^2) = (twiceRidgePairs F : ℝ) := by
  classical
  let h := (gram_psd F).1
  let eqv := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card F)) : Fin (Fintype.card F) ≃ F)
  have s1 : ∑ i, h.eigenvalues₀ i = (F.card : ℝ)*((r : ℝ)+1) := by
    calc _ = ∑ i, h.eigenvalues i := (eqv.symm.sum_comp h.eigenvalues₀).symm
         _ = (gram F).trace := h.trace_eq_sum_eigenvalues.symm
         _ = _ := by simp [Matrix.trace, gram_diag]; ring
  have s2 : ∑ i, h.eigenvalues₀ i ^ 2 = ((gram F)^2).trace := by
    calc _ = ∑ i, h.eigenvalues i ^ 2 := (eqv.symm.sum_comp (fun i => h.eigenvalues₀ i ^ 2)).symm
         _ = _ := by
           conv_rhs => rw [h.spectral_theorem, ← map_pow, Matrix.diagonal_pow,
             Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
           simp [Matrix.trace_diagonal]
  change (∑ i, (h.eigenvalues₀ i - _)) = 0 ∧ (∑ i, (h.eigenvalues₀ i - _)^2) = _
  constructor
  · simp [Finset.sum_sub_distrib, s1]; ring
  · simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, s1, s2, gram_sqtrace]
    simp
    ring

private lemma centered_moment {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (S : Finset ι) (zero : ∑ i, x i = 0) :
    (Fintype.card ι : ℝ) * (∑ i ∈ S, x i)^2 ≤
    (S.card : ℝ) * (Fintype.card ι - (S.card : ℝ)) * ∑ i, (x i)^2 := by
  have cs (T : Finset ι) : (∑ i ∈ T, x i)^2 ≤ (T.card : ℝ) * ∑ i ∈ T, (x i)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℝ)) x
  have hm := Finset.sum_add_sum_compl S x
  rw [zero] at hm
  have hc : ∑ i ∈ Sᶜ, x i = -(∑ i ∈ S, x i) := by linarith
  have hcs := cs Sᶜ
  rw [hc, neg_sq] at hcs
  have cardC : (Sᶜ.card : ℝ) = Fintype.card ι - (S.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub S.card_le_univ]
  rw [cardC] at hcs
  have hdiff : 0 ≤ (Fintype.card ι : ℝ) - S.card := by rw [← cardC]; positivity
  rw [← Finset.sum_add_sum_compl S (fun i => (x i)^2)]
  nlinarith [mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg S.card),
    mul_le_mul_of_nonneg_left (cs S) hdiff]

private lemma initial_card {m k : ℕ} (hk : k ≤ m) :
    (Finset.univ.filter (fun i : Fin m => i.val < k)).card = k := by
  conv_rhs => rw [← Finset.card_fin k]
  exact Finset.card_bij (fun i hi => (⟨i.val,(Finset.mem_filter.mp hi).2⟩ : Fin k))
    (by simp) (by intro i _ j _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
    (by intro j _; exact ⟨⟨j.val,lt_of_lt_of_le j.isLt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,rfl⟩)

set_option maxHeartbeats 1000000 in
theorem ridge_variance {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ) (hk : k ≤ F.card) :
    (F.card : ℝ) * (sumTopEigs F k - k*((r : ℝ)+1))^2 ≤
    twiceRidgePairs F * (k : ℝ) * (F.card - (k : ℝ)) := by
  classical
  let S := Finset.univ.filter (fun i : Fin (Fintype.card F) => i.val < k)
  have hcard : S.card = k := initial_card (by simpa using hk)
  obtain ⟨h0,h2⟩ := eigen_moments F
  have h := centered_moment (fun i => (gram_psd F).1.eigenvalues₀ i - ((r : ℝ)+1)) S h0
  rw [h2, hcard, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul] at h
  rw [sum_gram]
  rw [Fintype.card_fin] at h
  have hc : (Fintype.card F : ℝ) = (F.card : ℝ) := by simp
  rw [hc] at h
  exact h.trans_eq (by ring)

private lemma saturated {n r : ℕ} (F : Finset (KSub n (r+1))) {k : ℕ} (hk : F.card ≤ k) :
    sumTopEigs F k = F.card * ((r : ℝ)+1) := by
  rw [sum_gram, Finset.filter_true_of_mem (fun i _ => lt_of_lt_of_le i.isLt ((Fintype.card_coe F).symm ▸ hk))]
  have h := (eigen_moments F).1
  rw [Finset.sum_sub_distrib] at h
  simpa [mul_add] using sub_eq_zero.mp h

/-- Lew's bound from the integer ridge-moment test. -/
theorem lew_ridge_moment_criterion {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ)
    (test : (twiceRidgePairs F : ℝ)*k*(F.card-(k : ℝ)) ≤
      F.card * (F.card-(k : ℝ)+(k.choose 2 : ℝ))^2) :
    sumTopEigs F k ≤ F.card + (k.choose 2 : ℝ) + r*(k : ℝ) := by
  by_cases hm : F.card ≤ k
  · rw [saturated F hm]
    have h : (F.card : ℝ) ≤ k := by exact_mod_cast hm
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r), (Nat.cast_nonneg (α := ℝ) (k.choose 2))]
  · have hk := le_of_lt (lt_of_not_ge hm)
    have hpos : (0 : ℝ) < F.card := by exact_mod_cast (by omega : 0 < F.card)
    have h := le_of_mul_le_mul_left ((ridge_variance F k hk).trans test) hpos
    have hnn : 0 ≤ (F.card : ℝ)-k+(k.choose 2 : ℝ) := by
      have hk' : (k : ℝ) ≤ F.card := by exact_mod_cast hk
      linarith [(Nat.cast_nonneg (α := ℝ) (k.choose 2))]
    have hle := (sq_le_sq.mp h).trans_eq (abs_of_nonneg hnn)
    linarith [le_abs_self (sumTopEigs F k - k*((r : ℝ)+1))]

private lemma choose_two (k : ℕ) : 2*(k.choose 2 : ℝ) = (k : ℝ)*(k-1) := by
  cases k with
  | zero => norm_num
  | succ k =>
    have h : (k+1)*k = (k+1).choose 2 * 2 := by simpa using Nat.add_one_mul_choose_eq k 1
    push_cast
    have h' : ((k : ℝ)+1)*k = ((k+1).choose 2 : ℝ)*2 := by exact_mod_cast h
    linarith

/-- The division-free density threshold is meaningful also for the empty family. -/
theorem lew_from_ridge_density {n r : ℕ} (F : Finset (KSub n (r+1))) (k : ℕ)
    (density : (twiceRidgePairs F : ℝ) ≤ 2*F.card*((k : ℝ)-1)) :
    sumTopEigs F k ≤ F.card + (k.choose 2 : ℝ) + r*(k : ℝ) := by
  apply lew_ridge_moment_criterion
  by_cases h : (k : ℝ) ≤ F.card
  · have hd := mul_le_mul_of_nonneg_right density
        (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr h))
    have hc := choose_two k
    nlinarith [mul_nonneg (Nat.cast_nonneg F.card)
        (sq_nonneg ((F.card : ℝ)-k-(k.choose 2 : ℝ))),
      congrArg (· * ((F.card : ℝ)*(F.card-k))) hc]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)

private lemma gram_offdiag {n r : ℕ} (F : Finset (KSub n (r+1))) {i j : F} (h : i ≠ j) :
    gram F i j ^ 2 ≤ 1 := by
  classical
  have hne : i.val ≠ j.val := fun eq => h (Subtype.ext eq)
  have hsq := kernel_eq_rs_add_Cmat n r i.val j.val
  rw [if_neg hne, zero_add] at hsq
  change (∑ e, Bmat n r e i.val * Bmat n r e j.val)^2 ≤ 1
  rw [hsq]
  have uniq := (common_sup_sub_of_inter_card i.val j.val hne).2.1
  by_cases hc : (i.val.val ∩ j.val.val).card = r
  · let e0 : KSub n r := ⟨_,hc⟩
    calc _ ≤ ∑ e : KSub n r, (if e = e0 then (1 : ℝ) else 0) := by
           apply Finset.sum_le_sum
           intro e _
           by_cases hi : e.val ⊆ i.val.val <;> by_cases hj : e.val ⊆ j.val.val
           · have he : e = e0 := Subtype.ext (uniq e hi hj)
             simp only [Cmat, if_pos hi, if_pos hj, if_pos he, mul_one, le_refl]
           all_goals simp [Cmat, hi, hj]; split <;> norm_num
         _ = 1 := by simp
  · have van (e : KSub n r) : Cmat n r e i.val * Cmat n r e j.val = 0 := by
      by_cases hi : e.val ⊆ i.val.val <;> by_cases hj : e.val ⊆ j.val.val
      · exact (hc ((uniq e hi hj) ▸ e.property)).elim
      all_goals simp [Cmat, hi, hj]
    simp [van]

private lemma pairs_le_complete {n r : ℕ} (F : Finset (KSub n (r+1))) :
    (twiceRidgePairs F : ℝ) ≤ F.card*((F.card : ℝ)-1) := by
  classical
  have row (i : F) : ∑ j : F, gram F i j * gram F j i ≤ ((r : ℝ)+1)^2 + (F.card-1 : ℝ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), gram_diag]
    have hc : ((Finset.univ.erase i).card : ℝ) = (F.card : ℝ)-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Nat.cast_sub (by
        have := Finset.card_pos.mpr ⟨i, Finset.mem_univ i⟩; omega)]
      simp
    have h := Finset.sum_le_sum (s := Finset.univ.erase i) (g := fun _ => (1 : ℝ))
      (f := fun j => gram F i j * gram F j i) (fun j hj => by
        rw [show gram F j i = gram F i j from (gram_psd F).1.apply i j, ← sq]
        exact gram_offdiag F (Finset.ne_of_mem_erase hj).symm)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hc] at h
    simpa only [sq] using add_le_add_right h (((r : ℝ)+1)*((r : ℝ)+1))
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  change ((gram F)*(gram F)).trace ≤ _ at h
  rw [← sq, gram_sqtrace] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at h
  linarith

/-- The first-index bound on an arbitrary facet family. -/
theorem lew_index_one_general {n r : ℕ} (_hr : 1 ≤ r) (_hn : r+1 ≤ n)
    (F : Finset (KSub n (r+1))) : sumTopEigs F 1 ≤ F.card + (r : ℝ) := by
  have h := lew_ridge_moment_criterion F 1
  simp only [Nat.choose_eq_zero_of_lt (by decide : 1 < 2), Nat.cast_zero, Nat.cast_one,
    add_zero, mul_one] at h
  apply h
  by_cases hm : F.card = 0
  · have hf := Finset.card_eq_zero.mp hm
    subst F
    simp [twiceRidgePairs, ridgeDegree]
  · have hp : (1 : ℝ) ≤ F.card := by exact_mod_cast (by omega : 1 ≤ F.card)
    nlinarith [mul_le_mul_of_nonneg_right (pairs_le_complete F) (sub_nonneg.mpr hp)]

/-- Density criterion in ratio form for a nonempty family. -/
theorem lew_from_ridge_density_ratio {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : 0 < F.card)
    (k : ℕ) (hk : 1 + (twiceRidgePairs F : ℝ) / (2*F.card) ≤ k) :
    sumTopEigs F k ≤ F.card + (k.choose 2 : ℝ) + r*(k : ℝ) := by
  apply lew_from_ridge_density
  have pos : (0 : ℝ) < 2*F.card := by positivity
  have h := (div_le_iff₀ pos).mp (show (twiceRidgePairs F : ℝ)/(2*F.card) ≤ (k : ℝ)-1 by linarith)
  linarith only [h]

private lemma degree_cap {n : ℕ} (F : Finset (KSub n 3)) (h : ∀ e, ridgeDegree F e ≤ 2) :
    (twiceRidgePairs F : ℝ) ≤ 3 * F.card := by
  have ht := total_degree F
  norm_num at ht
  calc _ = ∑ e, ((ridgeDegree F e * (ridgeDegree F e - 1) : ℕ) : ℝ) := by simp [twiceRidgePairs]
       _ ≤ ∑ e, (ridgeDegree F e : ℝ) := by
         apply Finset.sum_le_sum
         intro e _
         have hd := h e
         exact_mod_cast (show ridgeDegree F e * (ridgeDegree F e - 1) ≤ ridgeDegree F e by
           have := Nat.sub_le_sub_right hd 1
           simpa using Nat.mul_le_mul_left (ridgeDegree F e) this)
       _ = _ := by linarith

theorem surface_from_three {n : ℕ} (F : Finset (KSub n 3)) (h : ∀ e, ridgeDegree F e ≤ 2)
    (k : ℕ) (hk : 3 ≤ k) : sumTopEigs F k ≤ F.card + (k.choose 2 : ℝ) + 2*(k : ℝ) := by
  apply lew_from_ridge_density
  have h' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [degree_cap F h, mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) (sub_nonneg.mpr h')]

/-! ## The full-simplex identity and the support cap -/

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

private lemma upper_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ i : F, i.val.val ⊆ V) : ((V.card : ℝ) • 1 - gram F).PosSemidef := by
  classical
  let D : Matrix F (KSub n (r+2)) ℝ := fun i t => if t.val ⊆ V then Bmat n (r+1) i.val t else 0
  have diag (i : F) : ∑ t : KSub n (r+2), D i t * D i t = (V.card : ℝ)-(r+1) := by
    have cn : ∑ t : KSub n (r+2), D i t * D i t =
        ∑ t : KSub n (r+2) with t.val ⊆ V ∧ i.val.val ⊆ t.val, (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : t.val ⊆ V <;> simp [D, h, Bmat_sq_eq_Cmat, Cmat]
    rw [cn]
    have cnt : (Finset.univ.filter (fun t : KSub n (r+2) => t.val ⊆ V ∧ i.val.val ⊆ t.val)).card =
        (V \ i.val.val).card := by
      symm
      apply Finset.card_bij (fun v hv => (⟨insert v i.val.val, by
        rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2, i.val.property]⟩ : KSub n (r+2)))
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.insert_subset (Finset.mem_sdiff.mp hv).1 (covers i),Finset.subset_insert ..⟩
      · intro x hx y hy eq
        have hxy : insert x i.val.val = insert y i.val.val := congrArg Subtype.val eq
        have : x ∈ insert y i.val.val := hxy ▸ Finset.mem_insert_self x _
        exact (Finset.mem_insert.mp this).resolve_right (Finset.mem_sdiff.mp hx).2
      · intro t ht
        obtain ⟨hs,hsub⟩ := (Finset.mem_filter.mp ht).2
        obtain ⟨v,hv,he⟩ := exists_erase_of_subset i.val t hsub
        exact ⟨v, Finset.mem_sdiff.mpr ⟨hs hv,he ▸ Finset.notMem_erase v t.val⟩,
          Subtype.ext (by change insert v i.val.val = t.val; rw [← he,Finset.insert_erase hv])⟩
    have hle := Finset.card_le_card (covers i)
    rw [i.val.property] at hle
    simp [cnt,Finset.card_sdiff_of_subset (covers i),Nat.cast_sub hle,i.val.property]
  have off (i j : F) (ne : i ≠ j) (t : KSub n (r+2)) :
      D i t * D j t = Bmat n (r+1) i.val t * Bmat n (r+1) j.val t := by
    by_cases hv : t.val ⊆ V
    · simp [D,hv]
    · simp only [D,if_neg hv,zero_mul]
      by_cases hi : i.val.val ⊆ t.val <;> by_cases hj : j.val.val ⊆ t.val
      · have he := (common_sup_sub_of_inter_card i.val j.val (fun e => ne (Subtype.ext e))).1 t hi hj
        exact (hv (he ▸ Finset.union_subset (covers i) (covers j))).elim
      all_goals first | rw [Bmat_eq_zero_of_not_sub _ _ hi,zero_mul] | rw [Bmat_eq_zero_of_not_sub _ _ hj,mul_zero]
  have rel : D * Dᵀ = (V.card : ℝ) • 1 - gram F := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.mul_apply,Matrix.transpose_apply,diag,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.one_apply_eq,smul_eq_mul,mul_one,gram_diag]
    · have h := congrFun (congrFun (BBT_add_DTD_eq_nI n r) i.val) j.val
      have hn : i.val ≠ j.val := fun eq => hij (Subtype.ext eq)
      simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hn,smul_eq_mul,mul_zero] at h
      simp only [Matrix.mul_apply,Matrix.transpose_apply,off i j hij,Matrix.sub_apply,Matrix.smul_apply,
        Matrix.one_apply_ne hij,smul_eq_mul,mul_zero,zero_sub]
      exact eq_neg_of_add_eq_zero_left h
  rw [← rel]
  simpa using Matrix.posSemidef_self_mul_conjTranspose D

private lemma eig_le_cap {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (b : ℝ) (hp : (b • 1 - M).PosSemidef) (i : Fin (Fintype.card ι)) :
    h.eigenvalues₀ i ≤ b := by
  let j := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card ι) ≃ ι) i
  let x : ι → ℝ := (h.eigenvectorBasis j).ofLp
  have he : M *ᵥ x = h.eigenvalues₀ i • x := by
    simpa [x,j,Matrix.IsHermitian.eigenvalues] using h.mulVec_eigenvectorBasis j
  have hn : x ⬝ᵥ x = 1 := by
    have := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal j j
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, if_pos rfl, ite_true, x] using this
  have hb := hp.dotProduct_mulVec_nonneg x
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,he,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,hn,mul_one] at hb
  linarith

theorem sum_support_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ i : F, i.val.val ⊆ V) (k : ℕ) : sumTopEigs F k ≤ (k : ℝ)*V.card := by
  unfold sumTopEigs
  simp_rw [← entry_eq, gram_entry, entry_eq]
  calc _ ≤ ∑ _ : Fin k, (V.card : ℝ) := by
         apply Finset.sum_le_sum
         intro i _
         split
         · exact eig_le_cap _ _ (upper_cap F V covers) _
         · positivity
       _ = _ := by simp

/-! ## Triangle families with edge degrees at most two -/

private def edgesAt {n : ℕ} (t : KSub n 3) (v : Fin n) :=
  Finset.univ.filter (fun e : KSub n 2 => v ∈ e.val ∧ e.val ⊆ t.val)

private lemma two_edges {n : ℕ} (t : KSub n 3) (v : Fin n) :
    (edgesAt t v).card = if v ∈ t.val then 2 else 0 := by
  classical
  by_cases hv : v ∈ t.val
  · rw [if_pos hv]
    have hc : (t.val.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv,t.property]
    conv_rhs => rw [← hc]
    symm
    apply Finset.card_bij (fun x hx => (⟨{v,x},Finset.card_pair (Finset.mem_erase.mp hx).1.symm⟩ : KSub n 2))
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,Finset.insert_subset hv
        (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hx).2)⟩
    · intro x hx y _ eq
      have he : ({v,x} : Finset _) = {v,y} := congrArg Subtype.val eq
      have mem : x ∈ ({v,y} : Finset _) := he ▸ (by simp)
      simpa [(Finset.mem_erase.mp hx).1] using mem
    · intro e he
      obtain ⟨hv',hs⟩ := (Finset.mem_filter.mp he).2
      have hone : (e.val.erase v).card = 1 := by rw [Finset.card_erase_of_mem hv',e.property]
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hone
      have hx' : x ∈ e.val.erase v := hx ▸ Finset.mem_singleton_self x
      refine ⟨x,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx').1,hs (Finset.mem_erase.mp hx').2⟩,Subtype.ext ?_⟩
      change insert v {x} = e.val
      rw [← hx,Finset.insert_erase hv']
  · rw [if_neg hv,Finset.card_eq_zero]
    exact Finset.filter_false_of_mem (fun _ _ ⟨he,hs⟩ => hv (hs he))

private def through {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n) :=
  F.filter (fun t => v ∈ t.val)

private def boundaryEdges {n : ℕ} (F : Finset (KSub n 3)) :=
  Finset.univ.filter (fun e : KSub n 2 => ridgeDegree F e = 1)

private lemma even_boundary {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (v : Fin n) : Even ((boundaryEdges F).filter (fun e => v ∈ e.val)).card := by
  classical
  let I := Finset.univ.filter (fun e : KSub n 2 => v ∈ e.val)
  have incidence : ∑ e ∈ I, ridgeDegree F e = 2*(through F v).card := by
    simp only [ridgeDegree,Finset.card_filter]
    rw [Finset.sum_comm]
    have row (t : KSub n 3) : ∑ e ∈ I, (if e.val ⊆ t.val then 1 else 0 : ℕ) =
        if v ∈ t.val then 2 else 0 := by
      rw [Finset.sum_boole,← two_edges]
      simp only [I,edgesAt,Finset.filter_filter,Nat.cast_id]
    simp_rw [row]
    simp [through, ← Finset.sum_filter,mul_comm]
  let cnt (d : ℕ) := (I.filter (fun e => ridgeDegree F e = d)).card
  have hcnt : ((boundaryEdges F).filter (fun e => v ∈ e.val)).card = cnt 1 := by
    congr 1
    ext e
    simp [I,boundaryEdges,and_comm]
  have decomp : ∑ e ∈ I, ridgeDegree F e = cnt 1 + 2*cnt 2 := by
    have each (e : KSub n 2) : ridgeDegree F e = (if ridgeDegree F e = 1 then 1 else 0) +
        2*(if ridgeDegree F e = 2 then 1 else 0) := by
      have := cap e
      split <;> split <;> omega
    calc _ = ∑ e ∈ I, ((if ridgeDegree F e = 1 then 1 else 0) + 2*(if ridgeDegree F e = 2 then 1 else 0)) :=
             Finset.sum_congr rfl (fun e _ => each e)
         _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp [cnt]
  rw [hcnt,Nat.even_iff]
  omega

/-- The boundary edges have even degree at every vertex, so a nonempty boundary has at least three edges. -/
private lemma boundary_trichotomy {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 2) :
    boundaryEdges F = ∅ ∨ 3 ≤ (boundaryEdges F).card := by
  classical
  by_contra! bad
  have non := bad.1
  have lt := bad.2
  have heven := even_boundary F cap
  have forbid (v : Fin n) (e : KSub n 2) (eq : (boundaryEdges F).filter (fun a => v ∈ a.val) = {e}) : False := by
    have hh := heven v
    rw [eq,Finset.card_singleton,Nat.even_iff] at hh
    omega
  have pos := Finset.card_pos.mpr non
  have cases12 : (boundaryEdges F).card = 1 ∨ (boundaryEdges F).card = 2 := by omega
  rcases cases12 with hc | hc
  · obtain ⟨e,he⟩ := Finset.card_eq_one.mp hc
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < e.val.card by rw [e.property]; decide)
    exact forbid v e (by simp [he,hv])
  · obtain ⟨e,f,hef,he⟩ := Finset.card_eq_two.mp hc
    have hn : ¬ e.val ⊆ f.val := fun h => hef (Subtype.ext (Finset.eq_of_subset_of_card_le h (by rw [e.property,f.property])))
    obtain ⟨v,hv,hf⟩ := Finset.not_subset.mp hn
    exact forbid v e (by rw [he,Finset.filter_insert,if_pos hv,Finset.filter_singleton,if_neg hf]; rfl)

private lemma closed_support {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (closed : boundaryEdges F = ∅) :
    (F.biUnion Subtype.val).card ≤ F.card := by
  classical
  let V := F.biUnion Subtype.val
  have lo (v) (hv : v ∈ V) : 3 ≤ (through F v).card := by
    obtain ⟨t,ht,hvt⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨e,f,hef,hefset⟩ := Finset.card_eq_two.mp (by simpa [hvt] using two_edges t v)
    have other (e : KSub n 2) (he : e ∈ edgesAt t v) :
        ∃ u ∈ through F v, u ≠ t ∧ e.val ⊆ u.val := by
      obtain ⟨hev,hsub⟩ := (Finset.mem_filter.mp he).2
      let T := F.filter (fun u => e.val ⊆ u.val)
      have ht' : t ∈ T := Finset.mem_filter.mpr ⟨ht,hsub⟩
      have pos := Finset.card_pos.mpr ⟨t,ht'⟩
      have hne : ridgeDegree F e ≠ 1 := fun h =>
        Finset.notMem_empty e (closed ▸ (show e ∈ boundaryEdges F from Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      have hcap := cap e
      change T.card ≠ 1 at hne
      have hh : 0 < (T.erase t).card := by rw [Finset.card_erase_of_mem ht']; omega
      obtain ⟨u,hu⟩ := Finset.card_pos.mp hh
      obtain ⟨hne',hu'⟩ := Finset.mem_erase.mp hu
      obtain ⟨huF,heu⟩ := Finset.mem_filter.mp hu'
      exact ⟨u,Finset.mem_filter.mpr ⟨huF,heu hev⟩,hne',heu⟩
    have he : e ∈ edgesAt t v := hefset ▸ (by simp)
    have hf : f ∈ edgesAt t v := hefset ▸ (by simp)
    obtain ⟨u,hu,hut,heu⟩ := other e he
    obtain ⟨w,hw,hwt,hfw⟩ := other f hf
    have huw : u ≠ w := by
      rintro rfl
      have uniq := (common_sup_sub_of_inter_card u t hut).2.1
      exact hef (Subtype.ext ((uniq e heu (Finset.mem_filter.mp he).2.2).trans
        (uniq f hfw (Finset.mem_filter.mp hf).2.2).symm))
    have htmem : t ∈ through F v := Finset.mem_filter.mpr ⟨ht,hvt⟩
    have hsub : ({u,w,t} : Finset _) ⊆ through F v := by simpa [Finset.insert_subset_iff] using And.intro hu (And.intro hw htmem)
    simpa [huw,hut,hwt] using Finset.card_le_card hsub
  have inc : ∑ v ∈ V, (through F v).card = F.card*3 := by
    simp only [through,Finset.card_filter]
    rw [Finset.sum_comm]
    have row (t) (ht : t ∈ F) : ∑ v ∈ V, (if v ∈ t.val then 1 else 0 : ℕ) = 3 := by
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (by
        intro x hx; exact Finset.mem_biUnion.mpr ⟨t,ht,hx⟩),t.property]
      rfl
    rw [Finset.sum_congr rfl row]
    simp
  have bound := Finset.sum_le_sum (s := V) lo
  simp only [Finset.sum_const,smul_eq_mul] at bound
  change V.card ≤ F.card
  omega

private lemma boundary_moment {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 2) :
    twiceRidgePairs F + (boundaryEdges F).card = 3*F.card := by
  have hdeg : ∑ e : KSub n 2, ridgeDegree F e = F.card*3 := by
    have h := total_degree F
    norm_num at h
    exact_mod_cast h
  rw [mul_comm,← hdeg,twiceRidgePairs,boundaryEdges,Finset.card_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  have hc := cap e
  interval_cases hd : ridgeDegree F e <;> decide

theorem second_of_half_density {n r : ℕ} (F : Finset (KSub n (r+1)))
    (hd : 2*twiceRidgePairs F ≤ F.card^2) :
    sumTopEigs F 2 ≤ F.card + 2*(r : ℝ) + 1 := by
  have hb := lew_ridge_moment_criterion F 2
  norm_num [Nat.choose] at hb
  suffices h : (twiceRidgePairs F : ℝ)*2*(F.card-2) ≤ F.card*(F.card-2+1)^2 by
    linarith [hb (by linarith)]
  by_cases hm : (2 : ℝ) ≤ F.card
  · have h' : 2*(twiceRidgePairs F : ℝ) ≤ (F.card : ℝ)^2 := by exact_mod_cast hd
    nlinarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.mpr hm), Nat.cast_nonneg (α := ℝ) F.card]
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)

private lemma surface_second {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 2) :
    sumTopEigs F 2 ≤ F.card + 5 := by
  by_cases large : 6 ≤ F.card
  · have hh : twiceRidgePairs F ≤ 3 * F.card := by exact_mod_cast degree_cap F cap
    have bd := second_of_half_density F (by nlinarith [Nat.mul_le_mul_right F.card large])
    norm_num at bd
    linarith
  rcases boundary_trichotomy F cap with closed | three
  · have h := sum_support_cap F (F.biUnion Subtype.val) (fun i _ hx => Finset.mem_biUnion.mpr ⟨i.val,i.property,hx⟩) 2
    have hm : (F.card : ℝ) ≤ 5 := by exact_mod_cast (by omega : F.card ≤ 5)
    have hs : ((F.biUnion Subtype.val).card : ℝ) ≤ F.card := by exact_mod_cast closed_support F cap closed
    norm_num at h
    linarith
  · have eq := boundary_moment F cap
    have hc := pairs_le_complete F
    have hh : (twiceRidgePairs F : ℝ) + 3 ≤ 3 * F.card := by exact_mod_cast (by omega : twiceRidgePairs F + 3 ≤ 3 * F.card)
    have hb := lew_ridge_moment_criterion F 2
    norm_num [Nat.choose] at hb
    interval_cases hm : F.card <;> norm_num [hm] at hh hc hb ⊢ <;> first | linarith [Nat.cast_nonneg (α := ℝ) (twiceRidgePairs F)] | apply hb; linarith

/-- All indices for triangle complexes of edge degree at most two, including boundary. -/
theorem lew_pseudomanifold_all_indices {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + (k.choose 2 : ℝ) + 2*(k : ℝ) := by
  by_cases high : 3 ≤ k
  · exact surface_from_three F cap k high
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · by_cases hn : 3 ≤ n
    · simpa using lew_index_one_general (r := 2) (by decide) hn F
    · have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t _ => hn (by
        have h := Finset.card_le_univ t.val
        simpa only [Fintype.card_fin,t.property] using h))
      subst F
      rw [saturated _ (by simp)]
      norm_num
  · have h := surface_second F cap
    norm_num [Nat.choose] at *
    linarith

example (k : ℕ) (hk : 1 ≤ k) : sumTopEigs (Finset.univ : Finset (KSub 4 3)) k ≤
    ((Finset.univ : Finset (KSub 4 3)).card : ℝ) + (k.choose 2 : ℝ) + 2*(k : ℝ) :=
  lew_pseudomanifold_all_indices _ (by decide) k hk


private def sharpCone : Finset (KSub 4 3) := Finset.univ.filter (fun t => (0 : Fin 4) ∈ t.val)

/-- The cone over the three edges of a triangle attains equality. -/
theorem sharp_cone_sum : sumTopEigs sharpCone 2 = sharpCone.card + 5 := by
  have hcard : sharpCone.card = 3 := by decide
  have hpairs : twiceRidgePairs sharpCone = 6 := by decide
  let h := (gram_psd sharpCone).1
  have hc : Fintype.card sharpCone = 3 := (Fintype.card_coe _).trans hcard
  let eqv : Fin 3 ≃ Fin (Fintype.card sharpCone) := finCongr hc.symm
  let a (i : Fin 3) := h.eigenvalues₀ (eqv i)
  obtain ⟨h1,h2⟩ := eigen_moments sharpCone
  change (∑ i, (h.eigenvalues₀ i - ((2 : ℝ)+1))) = 0 at h1
  change (∑ i, (h.eigenvalues₀ i - ((2 : ℝ)+1))^2) = (twiceRidgePairs sharpCone : ℝ) at h2
  rw [← eqv.sum_comp (fun i => h.eigenvalues₀ i - ((2 : ℝ)+1))] at h1
  rw [← eqv.sum_comp (fun i => (h.eigenvalues₀ i - ((2 : ℝ)+1))^2)] at h2
  change (∑ i, (a i - (2+1))) = 0 at h1
  change (∑ i, (a i - (2+1))^2) = (twiceRidgePairs sharpCone : ℝ) at h2
  rw [hpairs] at h2
  simp only [Fin.sum_univ_three] at h1 h2
  have cap (i) : a i ≤ 4 := by
    have hb := eig_le_cap h _ (upper_cap sharpCone Finset.univ (fun _ => Finset.subset_univ _)) (eqv i)
    simpa [a,h] using hb
  have order1 : a 1 ≤ a 0 := h.eigenvalues₀_antitone (show eqv 0 ≤ eqv 1 by change (0 : ℕ) ≤ 1; decide)
  have order2 : a 2 ≤ a 1 := h.eigenvalues₀_antitone (show eqv 1 ≤ eqv 2 by change (1 : ℕ) ≤ 2; decide)
  have hmid : a 1 = 4 := by
    by_contra hne
    have pos : 0 < 4-a 1 := by grind [cap 1]
    have pos' : 0 < 4-a 2 := by linarith
    have sumD : (4-a 0)+(4-a 1)+(4-a 2) = 3 := by linarith
    have sqD : ((4-a 0)+(4-a 1)+(4-a 2))^2 = 9 := by rw [sumD]; norm_num
    norm_num at h2
    nlinarith only [h1,h2,sqD,mul_pos pos pos',mul_nonneg (sub_nonneg.mpr (cap 0)) pos.le,
      mul_nonneg (sub_nonneg.mpr (cap 0)) pos'.le]
  have htop : a 0 = 4 := le_antisymm (cap 0) (hmid ▸ order1)
  unfold sumTopEigs
  simp_rw [← entry_eq,gram_entry,entry_eq]
  rw [Fin.sum_univ_two,hcard]
  have h0 : 0 < Fintype.card sharpCone := by omega
  have h1' : 1 < Fintype.card sharpCone := by omega
  change (if hi : 0 < Fintype.card sharpCone then _ else _) + (if hi : 1 < Fintype.card sharpCone then _ else _) = _
  rw [dif_pos h0,dif_pos h1']
  change a 0 + a 1 = _
  rw [htop,hmid]
  norm_num


/-! ## Counting outside a maximum-degree facet -/

/-- Adjacent facets differ by the exchange of exactly one vertex. -/
private def neighbors {n r : ℕ} (F : Finset (KSub n (r+1))) (u : KSub n (r+1)) :=
  F.filter (fun t => (u.val \ t.val).card = 1)

private lemma diff_sym {n r : ℕ} (i j : KSub n r) : (i.val \ j.val).card = (j.val \ i.val).card := by
  have a := Finset.card_sdiff_add_card_inter i.val j.val
  have b := Finset.card_sdiff_add_card_inter j.val i.val
  rw [Finset.inter_comm] at b
  omega

private lemma diff_triangle {α : Type} [DecidableEq α] (X Y Z : Finset α) :
    (X \ Z).card ≤ (X \ Y).card + (Y \ Z).card := by
  apply le_trans (b := ((X \ Y) ∪ (Y \ Z)).card) _ (Finset.card_union_le ..)
  apply Finset.card_le_card
  intro a ha
  simp only [Finset.mem_sdiff,Finset.mem_union] at *
  tauto

private lemma adjacency_sum {n r : ℕ} (F : Finset (KSub n (r+1))) :
    ∑ u ∈ F, (neighbors F u).card = twiceRidgePairs F := by
  classical
  have indicator (u t : KSub n (r+1)) : (if (u.val \ t.val).card = 1 then 1 else 0 : ℕ) =
      ∑ e : KSub n r, (if u ≠ t ∧ e.val ⊆ u.val ∧ e.val ⊆ t.val then 1 else 0) := by
    by_cases hut : u = t
    · subst t; simp
    have uniq := (common_sup_sub_of_inter_card u t hut).2.1
    have hcard := Finset.card_sdiff_add_card_inter u.val t.val
    rw [u.property] at hcard
    by_cases hadj : (u.val \ t.val).card = 1
    · let e0 : KSub n r := ⟨u.val ∩ t.val,by omega⟩
      have iffE (e : KSub n r) : (u ≠ t ∧ e.val ⊆ u.val ∧ e.val ⊆ t.val) ↔ e = e0 :=
        ⟨fun hh => Subtype.ext (uniq e hh.2.1 hh.2.2),fun he => he ▸ ⟨hut,Finset.inter_subset_left,Finset.inter_subset_right⟩⟩
      simp [iffE,hadj]
    · have no (e : KSub n r) : ¬(u ≠ t ∧ e.val ⊆ u.val ∧ e.val ⊆ t.val) := by
        intro hh
        have he := congrArg Finset.card (uniq e hh.2.1 hh.2.2)
        rw [e.property] at he
        omega
      simp [no,hadj]
  let J (e : KSub n r) := F.filter (fun u => e.val ⊆ u.val)
  have row (e : KSub n r) (u : KSub n (r+1)) (hu : u ∈ F) :
      ∑ t ∈ F, (if u ≠ t ∧ e.val ⊆ u.val ∧ e.val ⊆ t.val then 1 else 0 : ℕ) =
      if e.val ⊆ u.val then (J e).card-1 else 0 := by
    by_cases he : e.val ⊆ u.val
    · rw [if_pos he,Finset.sum_boole,← Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hu,he⟩ : u ∈ J e)]
      apply congrArg Finset.card
      ext t
      simp [he,ne_comm,and_comm,and_left_comm,and_assoc]
    · simp [he]
  simp only [neighbors,Finset.card_filter,indicator,twiceRidgePairs]
  simp_rw [Finset.sum_comm (s := F) (t := (Finset.univ : Finset (KSub n r)))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_congr rfl (row e),← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
  rfl

/-- Degree and support obstructions force half density in the terminal family. -/
private theorem terminal_count {n r : ℕ} (F : Finset (KSub n (r+1))) (R : KSub n (r+1))
    (hR : R ∈ F) (top : ∀ U ∈ F, (neighbors F U).card ≤ (neighbors F R).card)
    (degree : ∀ U ∈ F, F.card ≤ (neighbors F U).card + (neighbors F R).card)
    (support : ∀ U ∈ F, F.card + r < (neighbors F U).card + (F.biUnion Subtype.val).card)
    (repeatV : ∀ v ∈ F.biUnion Subtype.val, 2 ≤ (through F v).card)
    (size : F.card ≤ 2*((F.biUnion Subtype.val) \ R.val).card) :
    2 * twiceRidgePairs F ≤ F.card^2 := by
  classical
  let V := F.biUnion Subtype.val
  let O := V \ R.val
  let N := neighbors F R
  let T := (F.erase R) \ N
  have rsub : R.val ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨R,hR,hx⟩
  have vcard : O.card + (r+1) = V.card := by
    rw [← R.property,show O = V \ R.val from rfl,Finset.card_sdiff_of_subset rsub]
    have := Finset.card_le_card rsub
    omega
  have rnot : R ∉ N := by simp [N,neighbors]
  have nsub : N ⊆ F.erase R := by
    intro u hu
    exact Finset.mem_erase.mpr ⟨fun e => rnot (e ▸ hu),(Finset.mem_filter.mp hu).1⟩
  have counts : T.card + N.card + 1 = F.card := by
    have hle := Finset.card_le_card nsub
    have hfpos := Finset.card_pos.mpr ⟨R,hR⟩
    simp only [T,Finset.card_sdiff_of_subset nsub,Finset.card_erase_of_mem hR] at *
    omega
  have out_eq (U) (hU : U ∈ F) : U.val ∩ O = U.val \ R.val := by
    have hsub : U.val ⊆ V := fun x hx => Finset.mem_biUnion.mpr ⟨U,hU,hx⟩
    ext x
    simp only [O,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have two (U) (hU : U ∈ T) : (U.val \ R.val).card = 2 := by
    obtain ⟨h',hn⟩ := Finset.mem_sdiff.mp hU
    obtain ⟨hne,huf⟩ := Finset.mem_erase.mp h'
    have hne1 : (R.val \ U.val).card ≠ 1 := fun he => hn (Finset.mem_filter.mpr ⟨huf,he⟩)
    have nz : (U.val \ R.val).card ≠ 0 := by
      intro hz
      have hs := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hz)
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [U.property,R.property])))
    have sub : neighbors F U ∪ N ⊆ F.erase R := by
      intro t ht
      rcases Finset.mem_union.mp ht with ht | ht
      · obtain ⟨htF,hadj⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_erase.mpr ⟨fun eq => hne1 (diff_sym R U ▸ eq ▸ hadj),htF⟩
      · exact nsub ht
    have hlt := Finset.card_le_card sub
    have sumcard := Finset.card_union_add_card_inter (neighbors F U) N
    have bound := degree U huf
    change F.card ≤ _ + N.card at bound
    rw [Finset.card_erase_of_mem hR] at hlt
    have pos := Finset.card_pos.mpr ⟨R,hR⟩
    have hi : 0 < (neighbors F U ∩ N).card := by omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hi
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hw
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    change (R.val \ w.val).card = 1 at h2
    have tr := diff_triangle U.val w.val R.val
    rw [diff_sym w R,h1,h2] at tr
    rw [diff_sym R U] at hne1
    omega
  have inc : ∑ v ∈ O, (through F v).card = N.card + 2*T.card := by
    simp only [through,Finset.card_filter]
    rw [Finset.sum_comm]
    have frow (u) (hu : u ∈ F) : ∑ v ∈ O, (if v ∈ u.val then 1 else 0 : ℕ) = (u.val \ R.val).card := by
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_comm,out_eq u hu]; rfl
    rw [Finset.sum_congr rfl frow,← Finset.add_sum_erase _ _ hR]
    have valN (u) (hu : u ∈ N) : (u.val \ R.val).card = 1 := (diff_sym u R).trans (Finset.mem_filter.mp hu).2
    rw [← Finset.sum_sdiff nsub,Finset.sum_congr rfl two,Finset.sum_congr rfl valN]
    simp [T, mul_comm,add_comm]
  have hexc : (∑ v ∈ O, ((through F v).card-2)) + 2*O.card = N.card + 2*T.card := by
    rw [← inc, show 2*O.card = ∑ _ ∈ O, 2 by simp [mul_comm], ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact Nat.sub_add_cancel (repeatV v (Finset.mem_sdiff.mp hv).1)
  change F.card ≤ 2*O.card at size
  have hT : 0 < T.card := by omega
  obtain ⟨U,hU⟩ := Finset.card_pos.mp hT
  have hUF := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hU).1).2
  obtain ⟨y,z,hyz,hext⟩ := Finset.card_eq_two.mp (two U hU)
  have hyU : y ∈ U.val \ R.val := hext ▸ (by simp)
  have hzU : z ∈ U.val \ R.val := hext ▸ (by simp)
  have toO (w) (hw : w ∈ U.val \ R.val) : w ∈ O := Finset.mem_sdiff.mpr
    ⟨Finset.mem_biUnion.mpr ⟨U,hUF,(Finset.mem_sdiff.mp hw).1⟩,(Finset.mem_sdiff.mp hw).2⟩
  have union : neighbors F U ⊆ (through F y).erase U ∪ (through F z).erase U := by
    intro w hw
    obtain ⟨hwF,hd⟩ := Finset.mem_filter.mp hw
    have huw : w ≠ U := by rintro rfl; simp at hd
    have either : y ∈ w.val ∨ z ∈ w.val := by
      by_contra! h
      have both : ({y,z} : Finset _) ⊆ U.val \ w.val := by
        exact Finset.insert_subset (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hyU).1,h.1⟩)
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzU).1,h.2⟩))
      have := Finset.card_le_card both
      rw [Finset.card_pair hyz,hd] at this
      omega
    rcases either with hy | hz
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨huw,Finset.mem_filter.mpr ⟨hwF,hy⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨huw,Finset.mem_filter.mpr ⟨hwF,hz⟩⟩)
  have huBd := (Finset.card_le_card union).trans (Finset.card_union_le ..)
  have hym : U ∈ through F y := Finset.mem_filter.mpr ⟨hUF,(Finset.mem_sdiff.mp hyU).1⟩
  have hzm : U ∈ through F z := Finset.mem_filter.mpr ⟨hUF,(Finset.mem_sdiff.mp hzU).1⟩
  rw [Finset.card_erase_of_mem hym,Finset.card_erase_of_mem hzm] at huBd
  have hexpair := Finset.sum_le_sum_of_subset (f := fun v => (through F v).card-2)
    (Finset.insert_subset (toO y hyU) (Finset.singleton_subset_iff.mpr (toO z hzU)))
  simp only [Finset.sum_insert (by simpa using hyz : y ∉ ({z} : Finset _)),Finset.sum_singleton] at hexpair
  have repy := repeatV y (Finset.mem_sdiff.mp (toO y hyU)).1
  have repz := repeatV z (Finset.mem_sdiff.mp (toO z hzU)).1
  have degU := degree U hUF
  have supU := support U hUF
  have maxU := top U hUF
  change F.card ≤ _ + N.card at degU
  change _ ≤ N.card at maxU
  change F.card + r < _ + V.card at supU
  have reg : 2*N.card = F.card := by omega
  rw [← adjacency_sum, pow_two]
  have ds := Finset.sum_le_sum (s := F) top
  change _ ≤ ∑ _ ∈ F, N.card at ds
  simp only [Finset.sum_const,smul_eq_mul] at ds
  nlinarith [Nat.mul_le_mul_left 2 ds,congrArg (F.card * ·) reg]

/-! ## Two-dimensional Rayleigh bounds and facet deletion -/

private def orthPair {ι : Type} [Fintype ι] (x y : ι → ℝ) : Prop :=
  x ⬝ᵥ x = 1 ∧ y ⬝ᵥ y = 1 ∧ x ⬝ᵥ y = 0

private lemma dot_nn {ι : Type} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

private lemma bessel_pair {ι : Type} [Fintype ι] (a x y : ι → ℝ) (h : orthPair x y) :
    (a ⬝ᵥ x)^2 + (a ⬝ᵥ y)^2 ≤ a ⬝ᵥ a := by
  obtain ⟨hx,hy,hxy⟩ := h
  have hh := dot_nn (a - (a ⬝ᵥ x) • x - (a ⬝ᵥ y) • y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hx,hy,hxy,dotProduct_comm y x,dotProduct_comm x a,dotProduct_comm y a] at hh
  linarith only [hh]

private def planeSum {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (x y : ι → ℝ) :=
  x ⬝ᵥ (M *ᵥ x) + y ⬝ᵥ (M *ᵥ y)

private def frameBound {n r : ℕ} (F : Finset (KSub n (r+1))) :=
  ∀ x y : F → ℝ, orthPair x y → planeSum (gram F) x y ≤ F.card + 2*(r : ℝ)+1

private lemma plane_trace_bound {n r : ℕ} (F : Finset (KSub n (r+1))) (x y : F → ℝ) (hh : orthPair x y) :
    planeSum (gram F) x y ≤ F.card*((r : ℝ)+1) := by
  have qr (x : F → ℝ) : x ⬝ᵥ gram F *ᵥ x = ∑ e, ((boundary F e) ⬝ᵥ x)^2 := by
    rw [gram,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
    simp only [dotProduct,Matrix.mulVec,sq]
  unfold planeSum
  rw [qr,qr,← Finset.sum_add_distrib]
  calc _ ≤ ∑ e, boundary F e ⬝ᵥ boundary F e := Finset.sum_le_sum (fun e _ => bessel_pair _ _ _ hh)
       _ = _ := by
         simp only [dotProduct,boundary,Bmat_sq_eq_Cmat]
         rw [Finset.sum_comm]
         simp [Cmat_col_sum]
         ring

private lemma quad_cap {n r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (covers : ∀ i : F, i.val.val ⊆ V) (x : F → ℝ) :
    x ⬝ᵥ gram F *ᵥ x ≤ V.card * (x ⬝ᵥ x) := by
  have h := (upper_cap F V covers).dotProduct_mulVec_nonneg x
  simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  linarith

private lemma plane_of_eigen_bound {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hm : M.IsHermitian) (hd : 2 ≤ Fintype.card ι) (x y : ι → ℝ) (orth : orthPair x y) :
    planeSum M x y ≤ hm.eigenvalues₀ ⟨0,by omega⟩ + hm.eigenvalues₀ ⟨1,by omega⟩ := by
  classical
  let U : Matrix ι ι ℝ := hm.eigenvectorUnitary
  let z (v : ι → ℝ) := Uᵀ *ᵥ v
  have adj (u v : ι → ℝ) : z u ⬝ᵥ z v = u ⬝ᵥ v := by
    have iden : U * Uᵀ = 1 := Unitary.coe_mul_star_self hm.eigenvectorUnitary
    rw [show z u ⬝ᵥ z v = z u ᵥ* Uᵀ ⬝ᵥ v from Matrix.dotProduct_mulVec ..,
      Matrix.vecMul_transpose,show U *ᵥ z u = u by change U *ᵥ (Uᵀ *ᵥ u) = u; rw [Matrix.mulVec_mulVec,iden,Matrix.one_mulVec]]
  have diag (v : ι → ℝ) : v ⬝ᵥ M *ᵥ v = ∑ i, hm.eigenvalues i * (z v i)^2 := by
    conv_lhs => rw [hm.spectral_theorem,Unitary.conjStarAlgAut_apply,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    change z v ⬝ᵥ (Matrix.diagonal hm.eigenvalues *ᵥ z v) = _
    simp only [dotProduct,Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have zp : orthPair (z x) (z y) := ⟨(adj x x).trans orth.1,(adj y y).trans orth.2.1,(adj x y).trans orth.2.2⟩
  let w (i : ι) := (z x i)^2+(z y i)^2
  have ws : ∑ i, w i = 2 := by
    simp only [w,Finset.sum_add_distrib,sq]
    change z x ⬝ᵥ z x + z y ⬝ᵥ z y = 2
    rw [zp.1,zp.2.1]; norm_num
  have cap (i : ι) : w i ≤ 1 := by
    have hh := bessel_pair (Pi.single i 1) _ _ zp
    simpa [w] using hh
  let e := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card ι) ≃ ι)
  let p := e ⟨0,by omega⟩
  let L := hm.eigenvalues₀ ⟨0,by omega⟩
  let S := hm.eigenvalues₀ ⟨1,by omega⟩
  have first : hm.eigenvalues p = L := by simp [p,e,L,Matrix.IsHermitian.eigenvalues]
  have next (i : ι) (hi : i ≠ p) : hm.eigenvalues i ≤ S := by
    have nz : (e.symm i).val ≠ 0 := by
      intro h
      exact hi (e.symm_apply_eq.mp (Fin.ext h))
    exact hm.eigenvalues₀_antitone (show 1 ≤ (e.symm i).val by omega)
  have sl : S ≤ L := hm.eigenvalues₀_antitone (show (0 : ℕ) ≤ 1 by decide)
  have bound := Finset.sum_le_sum (s := Finset.univ.erase p) (fun i hi =>
    mul_le_mul_of_nonneg_right (next i (Finset.ne_of_mem_erase hi)) (show 0 ≤ w i by dsimp [w]; positivity))
  rw [← Finset.mul_sum,Finset.sum_erase_eq_sub (f := w) (Finset.mem_univ p),ws] at bound
  change _ ≤ L+S
  unfold planeSum
  rw [diag,diag,← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  change ∑ i, hm.eigenvalues i * w i ≤ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),first]
  nlinarith [mul_nonneg (sub_nonneg.mpr sl) (sub_nonneg.mpr (cap p))]

private lemma first_two_sum {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : 2 ≤ Fintype.card F) :
    let h := (gram_psd F).1
    sumTopEigs F 2 = h.eigenvalues₀ ⟨0,by omega⟩ + h.eigenvalues₀ ⟨1,by omega⟩ := by
  unfold sumTopEigs
  simp_rw [← entry_eq,gram_entry,entry_eq]
  rw [Fin.sum_univ_two]
  change (if hi : 0 < Fintype.card F then _ else _) + (if hi : 1 < Fintype.card F then _ else _) = _
  rw [dif_pos (by omega),dif_pos (by omega)]
  rfl

private lemma frame_of_second {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : 2 ≤ Fintype.card F)
    (h : sumTopEigs F 2 ≤ F.card+2*(r : ℝ)+1) : frameBound F := by
  rw [first_two_sum F hm] at h
  exact fun x y hh => (plane_of_eigen_bound _ hm x y hh).trans h

private lemma second_of_frame {n r : ℕ} (F : Finset (KSub n (r+1))) (hm : 2 ≤ Fintype.card F)
    (hF : frameBound F) : sumTopEigs F 2 ≤ F.card + 2*(r : ℝ)+1 := by
  rw [first_two_sum F hm]
  let h := (gram_psd F).1
  let eqv := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card F) ≃ F)
  let v (i : Fin (Fintype.card F)) := (h.eigenvectorBasis (eqv i)).ofLp
  have dp (i j) : v i ⬝ᵥ v j = if i=j then 1 else 0 := by
    have hh := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal (eqv j) (eqv i)
    simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,eqv.apply_eq_iff_eq,eq_comm (a := j),v] using hh
  have qr (i) : v i ⬝ᵥ gram F *ᵥ v i = h.eigenvalues₀ i := by
    have h1 := h.mulVec_eigenvectorBasis (eqv i)
    have he : h.eigenvalues (eqv i) = h.eigenvalues₀ i := by simp [Matrix.IsHermitian.eigenvalues,eqv]
    change gram F *ᵥ v i = h.eigenvalues (eqv i) • v i at h1
    rw [h1,he,dotProduct_smul,dp,if_pos rfl,smul_eq_mul,mul_one]
  let i : Fin (Fintype.card F) := ⟨0,by omega⟩
  let j : Fin (Fintype.card F) := ⟨1,by omega⟩
  have ne : i ≠ j := fun e => by have hv := congrArg Fin.val e; contradiction
  have hb := hF (v i) (v j) ⟨by simp only [dp,ite_true],
    by simp only [dp,ite_true],by simp [dp,ne]⟩
  simpa only [planeSum,qr] using hb

private def kernel {n r : ℕ} (i j : KSub n (r+1)) :=
  ∑ e : KSub n r, Bmat n r e i * Bmat n r e j

private lemma kernel_comm {n r : ℕ} (i j : KSub n (r+1)) : kernel i j = kernel j i := by
  simp only [kernel,mul_comm]

private lemma kernel_diag {n r : ℕ} (i : KSub n (r+1)) : kernel i i = (r : ℝ)+1 := by
  simp only [kernel,Bmat_sq_eq_Cmat,Cmat_col_sum]

private lemma kernel_common {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) (e : KSub n r)
    (hi : e.val ⊆ i.val) (hj : e.val ⊆ j.val) : kernel i j = Bmat n r e i * Bmat n r e j := by
  apply Finset.sum_eq_single e
  · intro f _ hf
    by_cases h1 : f.val ⊆ i.val <;> by_cases h2 : f.val ⊆ j.val
    · have uniq := (common_sup_sub_of_inter_card i j ne).2.1
      exact (hf (Subtype.ext ((uniq f h1 h2).trans (uniq e hi hj).symm))).elim
    all_goals first | rw [Bmat_eq_zero_of_not_sub _ _ h1,zero_mul] | rw [Bmat_eq_zero_of_not_sub _ _ h2,mul_zero]
  · simp

private lemma kernel_sq {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) :
    kernel i j ^ 2 = if (i.val \ j.val).card = 1 then 1 else 0 := by
  classical
  have hc := Finset.card_sdiff_add_card_inter i.val j.val
  rw [i.property] at hc
  by_cases hadj : (i.val \ j.val).card = 1
  · let e : KSub n r := ⟨i.val ∩ j.val,by omega⟩
    have hi : e.val ⊆ i.val := Finset.inter_subset_left
    have hj : e.val ⊆ j.val := Finset.inter_subset_right
    rw [if_pos hadj,kernel_common ne e hi hj,mul_pow]
    simp only [sq,Bmat_sq_eq_Cmat,Cmat,if_pos hi,if_pos hj,mul_one]
  · rw [if_neg hadj]
    suffices h : kernel i j = 0 by rw [h]; norm_num
    apply Finset.sum_eq_zero
    intro e _
    by_cases h1 : e.val ⊆ i.val <;> by_cases h2 : e.val ⊆ j.val
    · have he := congrArg Finset.card ((common_sup_sub_of_inter_card i j ne).2.1 e h1 h2)
      rw [e.property] at he
      omega
    all_goals first | rw [Bmat_eq_zero_of_not_sub _ _ h1,zero_mul] | rw [Bmat_eq_zero_of_not_sub _ _ h2,mul_zero]

private lemma kernel_upper {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) (t : KSub n (r+2))
    (hi : i.val ⊆ t.val) (hj : j.val ⊆ t.val) : kernel i j = -(Bmat n (r+1) i t * Bmat n (r+1) j t) := by
  have h := congrFun (congrFun (BBT_add_DTD_eq_nI n r) i) j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne ne,smul_eq_mul,mul_zero] at h
  change (∑ u, Bmat n (r+1) i u * Bmat n (r+1) j u) + kernel i j = 0 at h
  rw [Finset.sum_eq_single t] at h
  · linarith
  · intro u _ hu
    by_cases h1 : i.val ⊆ u.val <;> by_cases h2 : j.val ⊆ u.val
    · have uniq := (common_sup_sub_of_inter_card i j ne).1
      exact (hu (Subtype.ext ((uniq u h1 h2).trans (uniq t hi hj).symm))).elim
    all_goals first | rw [Bmat_eq_zero_of_not_sub _ _ h1,zero_mul] | rw [Bmat_eq_zero_of_not_sub _ _ h2,mul_zero]
  · simp

private lemma kernel_abs {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) :
    |kernel i j| = if (i.val \ j.val).card = 1 then 1 else 0 := by
  have h := kernel_sq ne
  by_cases ha : (i.val \ j.val).card = 1
  · rw [if_pos ha] at h ⊢
    nlinarith only [sq_abs (kernel i j),abs_nonneg (kernel i j),h]
  · rw [if_neg ha] at h ⊢
    simp [sq_eq_zero_iff.mp h]

private lemma ray_row_bound {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ)
    (sym : ∀ i j, M j i = M i j) (b : ℝ) (row : ∀ i, ∑ j, |M i j| ≤ b)
    (x : ι → ℝ) : x ⬝ᵥ M *ᵥ x ≤ b*(x ⬝ᵥ x) := by
  have each (i j : ι) : 2*(x i*(M i j*x j)) ≤ |M i j| *((x i)^2+(x j)^2) := by
    rcases le_or_gt 0 (M i j) with hh | hh
    · rw [abs_of_nonneg hh]
      nlinarith [mul_nonneg hh (sq_nonneg (x i-x j))]
    · rw [abs_of_neg hh]
      nlinarith [mul_nonneg (neg_nonneg.mpr hh.le) (sq_nonneg (x i+x j))]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Finset.sum_le_sum (s := Finset.univ) (fun j _ => each i j))
  simp only [mul_add,Finset.sum_add_distrib,← Finset.mul_sum] at h
  have flip : ∑ i, ∑ j, |M i j| *x j^2 = ∑ i, ∑ j, |M i j| *x i^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [sym _ i]
  rw [flip] at h
  have rowb : (∑ i, ∑ j, |M i j| *x i^2) ≤ ∑ i, b*x i^2 := by
    apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (row i) (sq_nonneg _)
  simp only [← Finset.mul_sum,sq] at rowb
  simp only [sq] at h
  change ∑ i, x i * (∑ j, M i j*x j) ≤ _
  change _ ≤ b*(∑ i, x i*x i)
  linarith only [h,rowb]

private lemma squared_neighbors {n r : ℕ} (F : Finset (KSub n (r+1))) (p : KSub n (r+1)) (hp : p ∉ F) :
    (∑ j : F, (kernel p j.val)^2) = (neighbors F p).card := by
  rw [← Finset.sum_subtype F (fun _ => Iff.rfl) (fun j => kernel p j ^ 2)]
  calc _ = ∑ j ∈ F, (if (p.val \ j.val).card = 1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun j hj => kernel_sq (fun e => hp (e ▸ hj)))
       _ = _ := by simp [neighbors]

/-- Choose a basis of the same plane in which the second vector vanishes at the pivot. -/
private lemma rotate_pair {ι : Type} [Fintype ι] (M : Matrix ι ι ℝ) (p : ι)
    (x y : ι → ℝ) (hh : orthPair x y) :
    ∃ u v, orthPair u v ∧ v p = 0 ∧ planeSum M x y = planeSum M u v := by
  obtain ⟨hx,hy,hxy⟩ := hh
  have coeff : ∃ c s : ℝ, c^2+s^2 = 1 ∧ c*y p-s*x p=0 := by
    by_cases hn : x p ^ 2+y p ^ 2 = 0
    · exact ⟨1,0,by norm_num,by nlinarith [sq_nonneg (x p),sq_nonneg (y p)]⟩
    let d := Real.sqrt (x p ^ 2+y p ^ 2)
    have hd : d^2 = x p ^ 2+y p ^ 2 := Real.sq_sqrt (by positivity)
    have hd0 : d ≠ 0 := by intro he; rw [he] at hd; norm_num at hd; exact hn hd.symm
    exact ⟨x p/d,y p/d,by field_simp; nlinarith only [hd],by ring⟩
  obtain ⟨c,s,hc,hzero⟩ := coeff
  refine ⟨c • x+s • y,c • y-s • x,?_,?_,?_⟩
  · unfold orthPair
    simp only [add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,hx,hy,hxy,dotProduct_comm y x]
    constructor
    · nlinarith only [hc]
    constructor <;> nlinarith only [hc]
  · exact hzero
  · unfold planeSum
    simp only [Matrix.mulVec_add,Matrix.mulVec_sub,Matrix.mulVec_smul,add_dotProduct,
      sub_dotProduct,dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    nlinarith only [congrArg (· * (x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y)) hc]

private def incl {α : Type} [DecidableEq α] {F : Finset α} (p : α) (j : F.erase p) : F :=
  ⟨j.val,Finset.mem_of_mem_erase j.property⟩

private lemma split_at {α : Type} [DecidableEq α] (F : Finset α) (p : F) (f : F → ℝ) :
    ∑ i, f i = f p + ∑ j : F.erase p.val, f (incl p.val j) := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
  congr 1
  symm
  apply Finset.sum_bij (fun j _ => incl p.val j)
  · intro j _
    exact Finset.mem_erase.mpr ⟨fun eq => (Finset.ne_of_mem_erase j.property) (congrArg Subtype.val eq),Finset.mem_univ _⟩
  · intro _ _ _ _ eq; exact Subtype.ext (congrArg (Subtype.val : F → α) eq)
  · intro j hj
    exact ⟨⟨j.val,Finset.mem_erase.mpr ⟨fun eq => Finset.ne_of_mem_erase hj (Subtype.ext eq),j.property⟩⟩,Finset.mem_univ _,rfl⟩
  · intro _ _; rfl

private lemma dot_cut {α : Type} [DecidableEq α] (F : Finset α) (p : F) (x y : F → ℝ) :
    x ⬝ᵥ y = x p*y p + (x ∘ incl p.val) ⬝ᵥ (y ∘ incl p.val) :=
  split_at F p _

private lemma gram_cut {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F) (x : F → ℝ) :
    let y := x ∘ incl p.val
    let a (i : F.erase p.val) := kernel p.val i.val
    x ⬝ᵥ gram F *ᵥ x = ((r : ℝ)+1)*(x p)^2 + 2*x p*(a ⬝ᵥ y) + y ⬝ᵥ gram (F.erase p.val) *ᵥ y := by
  dsimp only
  rw [dot_cut F p]
  have entry (i : F) : (gram F *ᵥ x) i = kernel i.val p.val * x p +
      ∑ j : F.erase p.val, kernel i.val j.val * x (incl p.val j) := split_at F p _
  rw [entry,kernel_diag]
  have rest : (gram F *ᵥ x) ∘ incl p.val =
      x p • (fun i : F.erase p.val => kernel p.val i.val) + gram (F.erase p.val) *ᵥ (x ∘ incl p.val) := by
    funext i
    change (gram F *ᵥ x) (incl p.val i) = _ 
    rw [entry]
    change kernel i.val p.val * x p + _ = x p * kernel p.val i.val + _
    rw [kernel_comm i.val p.val,mul_comm]
    rfl
  rw [rest,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm (x ∘ incl p.val) (fun i => kernel p.val i.val)]
  change x p * (_ + (fun i : F.erase p.val => kernel p.val i.val) ⬝ᵥ (x ∘ incl p.val)) + _ = _
  ring

private def insertTest {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F) : Prop :=
  let E := F.erase p.val
  let a (i : E) := kernel p.val i.val
  ∀ y : E → ℝ, y ⬝ᵥ gram E *ᵥ y - (a ⬝ᵥ y)^2 ≤
      ((F.card : ℝ)+r-(a ⬝ᵥ a))*(y ⬝ᵥ y)

private lemma reinsert {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F)
    (old : frameBound (F.erase p.val)) (ht : insertTest F p) : frameBound F := by
  intro x y hh
  obtain ⟨u,v,hp,zero,eq⟩ := rotate_pair (gram F) p x y hh
  rw [eq]
  let E := F.erase p.val
  let a (i : E) := kernel p.val i.val
  let X := u ∘ incl p.val
  let Y := v ∘ incl p.val
  have hn := hp.1
  have hn' := hp.2.1
  have hperp := hp.2.2
  rw [dot_cut F p] at hn hn' hperp
  change u p * u p + X ⬝ᵥ X = 1 at hn
  change v p * v p + Y ⬝ᵥ Y = 1 at hn'
  change u p * v p + X ⬝ᵥ Y = 0 at hperp
  rw [zero,zero_mul,zero_add] at hn'
  rw [zero,mul_zero,zero_add] at hperp
  have cardEq : (E.card : ℝ)+1 = F.card := by
    have hs := Finset.card_erase_add_one p.property
    exact_mod_cast hs
  have r1 := ht Y
  change Y ⬝ᵥ gram E *ᵥ Y - (a ⬝ᵥ Y)^2 ≤ ((F.card : ℝ)+r-(a ⬝ᵥ a))*(Y ⬝ᵥ Y) at r1
  rw [hn',mul_one] at r1
  unfold planeSum
  rw [gram_cut F p u,gram_cut F p v,zero]
  change ((r : ℝ)+1)*u p^2 + 2*u p*(a ⬝ᵥ X) + X ⬝ᵥ gram E *ᵥ X +
    (((r : ℝ)+1)*0^2 + 2*0*(a ⬝ᵥ Y) + Y ⬝ᵥ gram E *ᵥ Y) ≤ _
  by_cases hz : X ⬝ᵥ X = 0
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a Y
    simp only [sq] at hcs
    change (a ⬝ᵥ Y)*(a ⬝ᵥ Y) ≤ (a ⬝ᵥ a)*(Y ⬝ᵥ Y) at hcs
    rw [hn',mul_one] at hcs
    have xx := dotProduct_self_eq_zero.mp hz
    rw [xx,dotProduct_zero,Matrix.mulVec_zero,zero_dotProduct]
    have hu : u p^2=1 := by nlinarith
    rw [hu]
    nlinarith
  let s := Real.sqrt (X ⬝ᵥ X)
  have ss : s^2 = X ⬝ᵥ X := Real.sq_sqrt (dot_nn X)
  have sn : s ≠ 0 := by intro he; rw [he] at ss; norm_num at ss; exact hz ss.symm
  let w := s⁻¹ • X
  have sw : X = s • w := by simp [w,smul_smul,sn]
  have hw : orthPair w Y := by
    refine ⟨?_,hn',?_⟩
    · dsimp only [w]; rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← ss]; field_simp
    · dsimp only [w]; rw [smul_dotProduct,hperp,smul_zero]
  have op := old w Y hw
  change w ⬝ᵥ gram E *ᵥ w + Y ⬝ᵥ gram E *ᵥ Y ≤ E.card+2*(r : ℝ)+1 at op
  have bb := bessel_pair a w Y hw
  have cert := rotated_plane_bound (c := u p) (s := s) (p := a ⬝ᵥ w) (q := a ⬝ᵥ Y)
    (W := w ⬝ᵥ gram E *ᵥ w - r) (Y := Y ⬝ᵥ gram E *ᵥ Y - r)
    (m := F.card) (d := a ⬝ᵥ a) (by nlinarith only [ss,hn]) (by linarith) (by linarith) bb
  have hcross : a ⬝ᵥ X = s*(a ⬝ᵥ w) := by
    conv_lhs => rw [sw,dotProduct_smul,smul_eq_mul]
  have hquad : X ⬝ᵥ gram E *ᵥ X = s^2*(w ⬝ᵥ gram E *ᵥ w) := by
    conv_lhs => rw [sw,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
    simp only [smul_eq_mul]; ring
  rw [hcross,hquad]
  nlinarith only [cert,congrArg (· * (r : ℝ)) (show (u p)^2+s^2=1 by nlinarith only [ss,hn])]

/-! ## The block estimate and the single-ridge insertion test -/

private lemma block_quad {ι : Type} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    let p : Subtype P → ι := Subtype.val
    let t : {i // ¬P i} → ι := Subtype.val
    let u := x ∘ p
    let v := x ∘ t
    x ⬝ᵥ M *ᵥ x =
      u ⬝ᵥ (M.submatrix p p *ᵥ u) + u ⬝ᵥ (M.submatrix p t *ᵥ v) +
      v ⬝ᵥ (M.submatrix t p *ᵥ u) + v ⬝ᵥ (M.submatrix t t *ᵥ v) := by
  dsimp only
  have col (i : ι) : (M *ᵥ x) i = (∑ j : Subtype P, M i j * x j) + ∑ j : {j // ¬P j}, M i j * x j :=
    (Fintype.sum_subtype_add_sum_subtype P _).symm
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype P]
  simp_rw [col,mul_add,Finset.sum_add_distrib]
  simp only [dotProduct,Matrix.mulVec,Matrix.submatrix_apply,Function.comp_apply]
  ring

private lemma page_block_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (M : Matrix ι ι ℝ) (sym : ∀ i j, M j i = M i j)
    (pp : ∀ i j, P i → P j → M i j = 0)
    (b : ℝ) (hb : b = Fintype.card {i // ¬ P i} + (1 : ℝ))
    (diag : ∀ i : {i // ¬P i}, 0 ≤ M i i ∧ M i i ≤ 1 ∧
      ∑ k : Subtype P, (M k i)^2 ≤ 2)
    (off : ∀ i j : {i // ¬P i}, i ≠ j →
      |b*M i j + ∑ k : Subtype P, M k i*M k j| ≤ b+1) (x : ι → ℝ) :
    x ⬝ᵥ M *ᵥ x ≤ b*(x ⬝ᵥ x) := by
  classical
  let p : Subtype P → ι := Subtype.val
  let t : {i // ¬P i} → ι := Subtype.val
  let u := x ∘ p
  let v := x ∘ t
  let C := M.submatrix p t
  let D := M.submatrix t t
  let A := b • D + Cᵀ*C
  have bp : 0 < b := by rw [hb]; positivity
  have aij (i j) : A i j = b*M (t i) (t j) + ∑ k : Subtype P, M (p k) (t i)*M (p k) (t j) := rfl
  have asym (i j) : A j i = A i j := by simp only [aij,sym (t i) (t j),mul_comm]
  have aBound (i) : ∑ j, |A i j| ≤ b^2 := by
    have ⟨h0,h1,h2⟩ := diag i
    have hnn : 0 ≤ A i i := by rw [aij]; exact add_nonneg (mul_nonneg bp.le h0) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hdiag : A i i ≤ b+2 := by
      simp only [sq] at h2
      rw [aij]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_left h1 bp.le) h2
    have ho := Finset.sum_le_sum (s := Finset.univ.erase i) (fun j hj => off i j (Finset.ne_of_mem_erase hj).symm)
    change ∑ j ∈ Finset.univ.erase i, |A i j| ≤ ∑ _ ∈ Finset.univ.erase i, (b+1) at ho
    have hcard : 1 ≤ Fintype.card {i // ¬P i} := Fintype.card_pos_iff.mpr ⟨i⟩
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Nat.cast_sub hcard,Nat.cast_one] at ho
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),abs_of_nonneg hnn]
    rw [hb] at *
    nlinarith only [hdiag,ho]
  have hA := ray_row_bound A asym _ aBound v
  have cy : v ⬝ᵥ (Cᵀ*C) *ᵥ v = (C *ᵥ v) ⬝ᵥ (C *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  change v ⬝ᵥ (b • D + Cᵀ*C) *ᵥ v ≤ _ at hA
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul,cy] at hA
  have hC := dot_nn (b • u - C *ᵥ v)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (C *ᵥ v) u] at hC
  have mPP : M.submatrix p p = 0 := by ext i j; exact pp i j i.property j.property
  have mTP : M.submatrix t p = Cᵀ := by ext i j; exact sym _ _
  have qEq := block_quad P M x
  change x ⬝ᵥ M *ᵥ x = u ⬝ᵥ M.submatrix p p *ᵥ u + u ⬝ᵥ C *ᵥ v +
      v ⬝ᵥ M.submatrix t p *ᵥ u + v ⬝ᵥ D *ᵥ v at qEq
  rw [mPP,Matrix.zero_mulVec,dotProduct_zero,zero_add,mTP,
    Matrix.dotProduct_mulVec v Cᵀ u,Matrix.vecMul_transpose,dotProduct_comm (C *ᵥ v) u] at qEq
  have nx : x ⬝ᵥ x = u ⬝ᵥ u + v ⬝ᵥ v := (Fintype.sum_subtype_add_sum_subtype P (fun i => x i*x i)).symm
  rw [qEq,nx]
  apply le_of_mul_le_mul_left (a := b) _ bp
  linarith only [hA,hC]

private lemma degree_same_after_erase {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F) :
    neighbors (F.erase p.val) p.val = neighbors F p.val := by
  ext i
  simp only [neighbors,Finset.mem_filter,Finset.mem_erase]
  constructor
  · tauto
  · rintro ⟨hi,h1⟩
    exact ⟨⟨fun e => by subst i; simp at h1,hi⟩,h1⟩

private lemma degree_test {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F) (D : ℕ)
    (maxD : ∀ u ∈ F, (neighbors F u).card ≤ D)
    (small : (neighbors F p.val).card + D < F.card) : insertTest F p := by
  let E := F.erase p.val
  intro x
  let a (i : E) := kernel p.val i.val
  have d : a ⬝ᵥ a = ((neighbors F p.val).card : ℝ) := by
    have hh := squared_neighbors E p.val (Finset.notMem_erase p.val F)
    change _ = ((neighbors (F.erase p.val) p.val).card : ℝ) at hh
    rw [degree_same_after_erase] at hh
    simpa only [a,sq,dotProduct] using hh
  have row (i : E) : ∑ j : E, |gram E i j| ≤ (r : ℝ)+1+D := by
    change ∑ j : E, |kernel i.val j.val| ≤ _
    have hr (j : E) : |kernel i.val j.val| = (if j=i then ((r : ℝ)+1) else 0) +
        (if (i.val.val \ j.val.val).card = 1 then 1 else 0) := by
      by_cases h : j=i
      · subst j; simp [kernel_diag,abs_of_nonneg (by positivity : 0 ≤ (r : ℝ)+1)]
      · rw [if_neg h,zero_add,kernel_abs (fun he => h (Subtype.ext he.symm))]
    simp_rw [hr,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',if_pos (Finset.mem_univ _)]
    rw [← Finset.sum_subtype E (fun _ => Iff.rfl) (fun j => if (i.val.val \ j.val).card = 1 then (1 : ℝ) else 0),Finset.sum_boole]
    have sub : neighbors E i.val ⊆ neighbors F i.val := Finset.filter_subset_filter _ (Finset.erase_subset ..)
    exact add_le_add_right (by exact_mod_cast (Finset.card_le_card sub).trans (maxD i.val (Finset.mem_of_mem_erase i.property))) _
  have h := ray_row_bound (gram E) (fun i j => (gram_psd E).1.apply i j) _ row x
  change x ⬝ᵥ gram E *ᵥ x - (a ⬝ᵥ x)^2 ≤ ((F.card : ℝ)+r-a ⬝ᵥ a)*(x ⬝ᵥ x)
  rw [d]
  have sm : ((neighbors F p.val).card : ℝ) + D + 1 ≤ F.card := by exact_mod_cast small
  nlinarith [mul_nonneg (sub_nonneg.mpr sm) (dot_nn x),sq_nonneg (a ⬝ᵥ x)]

private lemma support_test {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F)
    (small : (F.biUnion Subtype.val).card + (neighbors F p.val).card ≤ F.card+r) : insertTest F p := by
  let E := F.erase p.val
  let V := F.biUnion Subtype.val
  let a (i : E) := kernel p.val i.val
  intro x
  have d : a ⬝ᵥ a = ((neighbors F p.val).card : ℝ) := by
    have hh := squared_neighbors E p.val (Finset.notMem_erase p.val F)
    change _ = ((neighbors (F.erase p.val) p.val).card : ℝ) at hh
    rw [degree_same_after_erase] at hh
    simpa only [a,sq,dotProduct] using hh
  have h := quad_cap E V (fun i _ hx => Finset.mem_biUnion.mpr ⟨i.val,Finset.mem_of_mem_erase i.property,hx⟩) x
  change x ⬝ᵥ gram E *ᵥ x - (a ⬝ᵥ x)^2 ≤ ((F.card : ℝ)+r-a ⬝ᵥ a)*(x ⬝ᵥ x)
  rw [d]
  have sm : (V.card : ℝ) + (neighbors F p.val).card ≤ (F.card : ℝ)+r := by exact_mod_cast small
  nlinarith [mul_nonneg (sub_nonneg.mpr sm) (dot_nn x),sq_nonneg (a ⬝ᵥ x)]

private lemma kernel_nonzero_iff {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) :
    kernel i j ≠ 0 ↔ (i.val \ j.val).card = 1 := by
  have h := kernel_sq ne
  by_cases ha : (i.val \ j.val).card = 1 <;> simp [ha] at h ⊢
  · exact fun eq => by rw [eq] at h; norm_num at h
  · exact h

private lemma off_le_one {n r : ℕ} {i j : KSub n (r+1)} (ne : i ≠ j) : |kernel i j| ≤ 1 := by
  rw [kernel_abs ne]; split <;> norm_num

private lemma page_tip {n r : ℕ} (R : KSub n r) (p : KSub n (r+1)) (hp : R.val ⊆ p.val) :
    ∃ x, x ∉ R.val ∧ p.val = insert x R.val := by
  obtain ⟨x,hx,he⟩ := exists_erase_of_subset R p hp
  exact ⟨x,he ▸ Finset.notMem_erase x p.val,by rw [← he,Finset.insert_erase hx]⟩

private lemma page_hits {n r : ℕ} {R : KSub n r} {p u : KSub n (r+1)} {x : Fin n}
    (tip : p.val = insert x R.val) (_out : x ∉ R.val) (notPage : ¬R.val ⊆ u.val)
    (active : kernel p u ≠ 0) : x ∈ u.val \ R.val ∧ (u.val \ R.val).card = 2 := by
  have ne : p ≠ u := fun eq => notPage (eq ▸ tip ▸ Finset.subset_insert ..)
  have hadj := (kernel_nonzero_iff ne).mp active
  rw [diff_sym] at hadj
  have lt : (u.val ∩ R.val).card < r := by
    have ss : u.val ∩ R.val ⊂ R.val := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right,fun eq =>
      notPage (eq ▸ Finset.inter_subset_left)⟩
    simpa only [R.property] using Finset.card_lt_card ss
  have count := Finset.card_sdiff_add_card_inter u.val R.val
  rw [u.property] at count
  have eq : u.val \ p.val = (u.val \ R.val).erase x := by ext v; simp [tip,and_comm,and_assoc]
  rw [eq] at hadj
  by_cases mem : x ∈ u.val \ R.val
  · rw [Finset.card_erase_of_mem mem] at hadj
    exact ⟨mem,by omega⟩
  · rw [Finset.erase_eq_of_notMem mem] at hadj
    omega

/-- Two common pages put both exterior facets in one coface. Its boundary signs cancel the doubled overlap. -/
private lemma pages_cross {n r : ℕ} (E : Finset (KSub n (r+1))) (R : KSub n r) :
    let P := {i : E // R.val ⊆ i.val.val}
    let T := {i : E // ¬ R.val ⊆ i.val.val}
    let C (p : P) (u : T) := kernel p.val.val u.val.val
    (∀ u : T, ∑ p, (C p u)^2 ≤ 2) ∧
    (∀ (b : ℝ), 1 ≤ b → ∀ u v : T, u ≠ v →
       |b*kernel u.val.val v.val.val + ∑ p, C p u * C p v| ≤ b+1) := by
  classical
  let P := {i : E // R.val ⊆ i.val.val}
  let T := {i : E // ¬R.val ⊆ i.val.val}
  let C (p : P) (u : T) := kernel p.val.val u.val.val
  change (∀ u : T, ∑ p, (C p u)^2 ≤ 2) ∧ _
  let tip (p : P) := Classical.choose (page_tip R p.val.val p.property)
  have spec (p : P) : tip p ∉ R.val ∧ p.val.val.val = insert (tip p) R.val :=
    Classical.choose_spec (page_tip R p.val.val p.property)
  have inj : Function.Injective tip := by
    intro i j eq
    exact Subtype.ext (Subtype.ext (Subtype.ext ((spec i).2.trans (eq ▸ (spec j).2.symm))))
  have hits (p : P) (u : T) (h : C p u ≠ 0) :=
    page_hits (spec p).2 (spec p).1 u.property h
  have nePT (p : P) (u : T) : p.val.val ≠ u.val.val := fun e => u.property (e ▸ p.property)
  let active (u : T) := Finset.univ.filter (fun p : P => C p u ≠ 0)
  have cnt (u : T) : (active u).card ≤ 2 := by
    by_cases hn : (active u).Nonempty
    · obtain ⟨p,hp⟩ := hn
      have eq := (hits p u (Finset.mem_filter.mp hp).2).2
      rw [← eq]
      exact Finset.card_le_card_of_injOn tip (fun i hi => (hits i u (Finset.mem_filter.mp hi).2).1) inj.injOn
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  constructor
  · intro u
    have ind (p : P) : (C p u)^2 = if C p u ≠ 0 then (1 : ℝ) else 0 := by
      change (kernel p.val.val u.val.val)^2 = _
      rw [kernel_sq (nePT p u)]
      simp only [C,kernel_nonzero_iff (nePT p u)]
    simp_rw [ind]
    rw [Finset.sum_boole]
    exact_mod_cast cnt u
  · intro b hb u v huv
    change |b*kernel u.val.val v.val.val + ∑ p : P, C p u*C p v| ≤ b+1
    let I := active u ∩ active v
    have hi (p : P) : p ∈ I ↔ C p u ≠ 0 ∧ C p v ≠ 0 := by simp [I,active]
    have sumI : ∑ p : P, C p u*C p v = ∑ p ∈ I, C p u*C p v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro p _ hp
      by_contra! hn
      exact hp ((hi p).mpr (mul_ne_zero_iff.mp hn))
    rw [sumI]
    have ic : I.card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans (cnt u)
    have ne : u.val.val ≠ v.val.val := fun e => huv (Subtype.ext (Subtype.ext e))
    have K := off_le_one ne
    by_cases few : I.card ≤ 1
    · have cb (p : P) : |C p u*C p v| ≤ 1 := by
        rw [abs_mul]
        simpa using mul_le_mul (off_le_one (nePT p u)) (off_le_one (nePT p v)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have cross := (Finset.abs_sum_le_sum_abs (fun p => C p u*C p v) I).trans
        (Finset.sum_le_sum (fun p _ => cb p))
      have cc : (I.card : ℝ) ≤ 1 := by exact_mod_cast few
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at cross
      exact (abs_add_le ..).trans (add_le_add (by rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ b)]; nlinarith)
        (cross.trans cc))
    · obtain ⟨p,hp,q,hq,pq⟩ := Finset.one_lt_card.mp (lt_of_not_ge few)
      have xy := inj.ne pq
      have exterior (w : T) (hpw : C p w ≠ 0) (hqw : C q w ≠ 0) :
          w.val.val.val \ R.val = {tip p,tip q} := by
        have h₁ := hits p w hpw
        have h₂ := hits q w hqw
        symm
        exact Finset.eq_of_subset_of_card_le (Finset.insert_subset h₁.1 (Finset.singleton_subset_iff.mpr h₂.1))
          (by rw [h₁.2,Finset.card_pair xy])
      let Q : KSub n (r+2) := ⟨insert (tip p) (insert (tip q) R.val), by
        rw [Finset.card_insert_of_notMem (by simp [xy,(spec p).1]),Finset.card_insert_of_notMem (spec q).1,R.property]⟩
      have inside (w : T) (h : w.val.val.val \ R.val = {tip p,tip q}) : w.val.val.val ⊆ Q.val := by
        intro x hx
        by_cases hr : x ∈ R.val
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hr)
        · have hh : x ∈ ({tip p,tip q} : Finset _) := h ▸ Finset.mem_sdiff.mpr ⟨hx,hr⟩
          simp only [Finset.mem_insert,Finset.mem_singleton] at hh
          rcases hh with h | h <;> simp [Q,h]
      have eu := exterior u ((hi p).mp hp).1 ((hi q).mp hq).1
      have ev := exterior v ((hi p).mp hp).2 ((hi q).mp hq).2
      have prod (k : P) (hk : k ∈ I) : C k u*C k v = -kernel u.val.val v.val.val := by
        have htip := (hits k u ((hi k).mp hk).1).1
        rw [eu] at htip
        have hQ : k.val.val.val ⊆ Q.val := by
          rw [(spec k).2]
          apply Finset.insert_subset
          · rcases Finset.mem_insert.mp htip with hh | hh
            · simp [Q,hh]
            · simp [Q,Finset.mem_singleton.mp hh]
          · exact (Finset.subset_insert ..).trans (Finset.subset_insert ..)
        have hk2 := Bmat_sq_eq_Cmat k.val.val Q
        rw [Cmat,if_pos hQ] at hk2
        dsimp only [C]
        rw [kernel_upper (nePT k u) Q hQ (inside u eu),kernel_upper (nePT k v) Q hQ (inside v ev),
          kernel_upper ne Q (inside u eu) (inside v ev)]
        linear_combination (Bmat n (r+1) u.val.val Q * Bmat n (r+1) v.val.val Q) * hk2
      rw [Finset.sum_congr rfl prod,Finset.sum_const,nsmul_eq_mul]
      have cc : (I.card : ℝ) ≤ 2 := by exact_mod_cast ic
      have hAbs : |b-(I.card : ℝ)| ≤ b+1 := abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) I.card]⟩
      rw [show b*kernel u.val.val v.val.val + (I.card : ℝ)* -kernel u.val.val v.val.val =
        (b-I.card)*kernel u.val.val v.val.val by ring,abs_mul]
      exact le_trans (mul_le_mul_of_nonneg_left K (abs_nonneg _)) (by simpa using hAbs)

private lemma single_ridge_test {n r : ℕ} (F : Finset (KSub n (r+1))) (p : F)
    (R : KSub n r) (rp : R.val ⊆ p.val.val)
    (leaf : ∀ i : F.erase p.val, kernel p.val i.val ≠ 0 → R.val ⊆ i.val.val) : insertTest F p := by
  classical
  let E := F.erase p.val
  let P (i : E) := R.val ⊆ i.val.val
  let T := {i : E // ¬P i}
  let a (i : E) := kernel p.val i.val
  let M : Matrix E E ℝ := gram E - (r : ℝ) • 1 - vecMulVec a a
  have sym (i j : E) : M j i = M i j := by
    change kernel j.val i.val - (r : ℝ)*(if j=i then 1 else 0) - a j*a i =
        kernel i.val j.val - (r : ℝ)*(if i=j then 1 else 0) - a i*a j
    rw [kernel_comm j.val i.val,mul_comm (a j) (a i)]
    by_cases he : i=j
    · subst j; rfl
    · simp only [if_neg he,if_neg (Ne.symm he)]
  have bp : Bmat n r R p.val * Bmat n r R p.val = 1 := by rw [Bmat_sq_eq_Cmat,Cmat,if_pos rp]
  have av (i : E) (hi : P i) : a i = Bmat n r R p.val * Bmat n r R i.val :=
    kernel_common (Finset.ne_of_mem_erase i.property).symm R rp hi
  have az (i : E) (hi : ¬P i) : a i = 0 := by by_contra h; exact hi (leaf i h)
  have asq (i : E) (hi : P i) : a i*a i = 1 := by
    have h := Bmat_sq_eq_Cmat R i.val
    rw [Cmat,if_pos hi] at h
    rw [av i hi]
    calc _ = (Bmat n r R p.val * Bmat n r R p.val)*(Bmat n r R i.val * Bmat n r R i.val) := by ring
         _ = 1 := by rw [bp,h,mul_one]
  have pp (i j : E) (hi : P i) (hj : P j) : M i j = 0 := by
    change kernel i.val j.val - (r : ℝ)*(if i=j then 1 else 0)- a i*a j = 0
    by_cases eq : i=j
    · subst j; rw [kernel_diag,if_pos rfl,asq i hi]; ring
    · rw [if_neg eq,kernel_common (fun h => eq (Subtype.ext h)) R hi hj,av i hi,av j hj]
      linear_combination -(Bmat n r R i.val * Bmat n r R j.val) * bp
  have cross (k : Subtype P) (u : T) : M k.val u.val = kernel k.val.val u.val.val := by
    have ne : k.val ≠ u.val := fun he => u.property (he ▸ k.property)
    change kernel k.val.val u.val.val - (r : ℝ)*(if k.val=u.val then 1 else 0) - a k.val*a u.val = _
    rw [if_neg ne,az u.val u.property]; ring
  have tt (u v : T) : M u.val v.val = kernel u.val.val v.val.val - if u=v then (r : ℝ) else 0 := by
    change _ - (r : ℝ)*(if u.val=v.val then 1 else 0) - a u.val*a v.val = _
    rw [az u.val u.property,zero_mul,sub_zero]
    by_cases eq : u = v <;> simp [eq,Subtype.val_inj,gram,kernel,boundary,Matrix.mul_apply]
  let b := (Fintype.card T : ℝ)+1
  obtain ⟨col,off⟩ := pages_cross E R
  have bb : 1 ≤ b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card T)]
  have d : a ⬝ᵥ a = (Fintype.card (Subtype P) : ℝ) := by
    rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype P]
    have one (i : Subtype P) : a i*a i = 1 := asq i i.property
    have zero (i : T) : a i*a i = 0 := by rw [az i.val i.property,zero_mul]
    simp_rw [one,zero]; simp
  have counts : (Fintype.card (Subtype P) : ℝ) + (Fintype.card T : ℝ) + 1 = F.card := by
    have hc := Fintype.sum_subtype_add_sum_subtype P (fun _ => (1 : ℝ))
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe] at hc
    change (Fintype.card (Subtype P) : ℝ) + (Fintype.card T : ℝ) = E.card at hc
    have he : (E.card : ℝ)+1 = F.card := by exact_mod_cast Finset.card_erase_add_one p.property
    linarith
  intro x
  have h := page_block_bound P M sym pp b rfl (by
    intro i
    rw [tt i i,kernel_diag,if_pos rfl]
    simp only [cross]
    exact ⟨by linarith,by linarith,col i⟩) (by
    intro i j ne
    simp only [tt,if_neg ne,sub_zero,cross]
    exact off b bb i j ne) x
  have rank : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    ext i
    change (∑ j, (a i*a j)*x j) = (a ⬝ᵥ x)*a i
    simp only [mul_assoc,← Finset.mul_sum,dotProduct]; ring
  dsimp only [M] at h
  rw [Matrix.sub_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,rank,
    dotProduct_sub,dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm x a] at h
  change x ⬝ᵥ gram E *ᵥ x - (a ⬝ᵥ x)^2 ≤ ((F.card : ℝ)+r-(a ⬝ᵥ a))*(x ⬝ᵥ x)
  rw [d,← counts]
  dsimp [b] at h
  linarith only [h]

private lemma private_vertex_test {n r : ℕ} (F : Finset (KSub n (r+1))) (z : Fin n)
    (hz : (through F z).card = 1) : ∃ p : F, insertTest F p := by
  obtain ⟨f,only⟩ := Finset.card_eq_one.mp hz
  have hf : f ∈ through F z := only ▸ Finset.mem_singleton_self f
  obtain ⟨hF,hzF⟩ := Finset.mem_filter.mp hf
  let p : F := ⟨f,hF⟩
  let R : KSub n r := ⟨f.val.erase z,by rw [Finset.card_erase_of_mem hzF,f.property]; omega⟩
  refine ⟨p,single_ridge_test F p R (Finset.erase_subset ..) ?_⟩
  intro i hn
  have ne : f ≠ i.val := (Finset.ne_of_mem_erase i.property).symm
  have hzi : z ∉ i.val.val := by
    intro h
    have mem : i.val ∈ through F z := Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase i.property,h⟩
    rw [only,Finset.mem_singleton] at mem
    exact ne mem.symm
  have hc := (kernel_nonzero_iff ne).mp hn
  have hs : ({z} : Finset _) ⊆ f.val \ i.val.val :=
    Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hzF,hzi⟩)
  have he : f.val \ i.val.val = {z} :=
    (Finset.eq_of_subset_of_card_le hs (by rw [hc,Finset.card_singleton])).symm
  intro x hx
  by_contra h
  have mem : x ∈ f.val \ i.val.val := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2,h⟩
  rw [he,Finset.mem_singleton] at mem
  exact (Finset.mem_erase.mp hx).1 mem

/-- The second-index inequality for every family of distinct oriented simplices. -/
theorem lew_second_index_general {n r : ℕ} (_hr : 2 ≤ r) (_hn : r+1 ≤ n)
    (F : Finset (KSub n (r+1))) : sumTopEigs F 2 ≤ F.card + 2*(r : ℝ)+1 := by
  classical
  by_cases small : F.card ≤ 2
  · rw [saturated F small]
    have hs : (F.card : ℝ) ≤ 2 := by exact_mod_cast small
    nlinarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) r)]
  apply second_of_frame F (by simpa using (by omega : 2 ≤ F.card))
  clear small
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases small : F.card ≤ 2
    · intro x y h
      have hs : (F.card : ℝ) ≤ 2 := by exact_mod_cast small
      nlinarith [plane_trace_bound F x y h,mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) r)]
    have old (p : F) := ih (F.erase p.val) (Finset.erase_ssubset p.property)
    by_contra hf
    have fails (p : F) : ¬insertTest F p := fun test => hf (reinsert F p (old p) test)
    let V := F.biUnion Subtype.val
    have repv (v) (hv : v ∈ V) : 2 ≤ (through F v).card := by
      obtain ⟨u,hu,hv'⟩ := Finset.mem_biUnion.mp hv
      have hpos := Finset.card_pos.mpr (show (through F v).Nonempty from ⟨u,Finset.mem_filter.mpr ⟨hu,hv'⟩⟩)
      by_contra! h
      obtain ⟨p,hp⟩ := private_vertex_test F v (by omega)
      exact fails p hp
    obtain ⟨R,hR,top⟩ := Finset.exists_max_image F (fun i => (neighbors F i).card)
      (Finset.card_pos.mp (by omega))
    have deg (i) (hi : i ∈ F) : F.card ≤ (neighbors F i).card + (neighbors F R).card := by
      by_contra! h
      exact fails ⟨i,hi⟩ (degree_test F ⟨i,hi⟩ _ top h)
    have sup (i) (hi : i ∈ F) : F.card+r < (neighbors F i).card + V.card := by
      by_contra! h
      exact fails ⟨i,hi⟩ (support_test F ⟨i,hi⟩ (by change V.card + (neighbors F i).card ≤ F.card + r; omega))
    have num : 2 ≤ Fintype.card F := by simpa using (by omega : 2 ≤ F.card)
    have sFail := mt (frame_of_second F num) hf
    have sc := sum_support_cap F V (fun i _ hv => Finset.mem_biUnion.mpr ⟨i.val,i.property,hv⟩) 2
    have supportLarge : F.card + 2*r+1 < 2*V.card := by
      exact_mod_cast lt_of_lt_of_le (lt_of_not_ge sFail) sc
    have rsub : R.val ⊆ V := fun _ hv => Finset.mem_biUnion.mpr ⟨R,hR,hv⟩
    have hle := Finset.card_le_card rsub
    have outside : F.card ≤ 2*(V \ R.val).card := by
      rw [Finset.card_sdiff_of_subset rsub,R.property]
      rw [R.property] at hle
      omega
    exact hf (frame_of_second F num (second_of_half_density F (terminal_count F R hR top deg sup repv outside)))


/-- The cone with apex zero over the diamond graph on vertices one through four. -/
def diamondCone : Finset (KSub 5 3) :=
  Finset.univ.filter (fun t => 0 ∈ t.val ∧ (1 ∈ t.val ∨ 2 ∈ t.val))

private def signedInt {n r : ℕ} (e : KSub n r) (t : KSub n (r+1)) : ℤ :=
  ∑ v ∈ t.val, if t.val.erase v = e.val then (-1 : ℤ)^posIn t.val v else 0

private def diamondGram : Matrix diamondCone diamondCone ℤ :=
  fun i j => ∑ e : KSub 5 2, signedInt e i.val * signedInt e j.val

private def diamondX (i : diamondCone) : ℤ :=
  if 1 ∈ i.val.val ∧ 2 ∈ i.val.val then 0 else 1

private def diamondY (i : diamondCone) : ℤ :=
  if 1 ∈ i.val.val then (if 2 ∈ i.val.val then 2 else 1) else -1

/-- The five-facet cone attains the second-index bound. -/
theorem diamond_cone_sharp : sumTopEigs diamondCone 2 = diamondCone.card + 5 := by
  let x (i : diamondCone) : ℝ := diamondX i
  let y (i : diamondCone) : ℝ := diamondY i
  have castB (e : KSub 5 2) (t : KSub 5 3) : Bmat 5 2 e t = (signedInt e t : ℝ) := by
    simp [Bmat,signedInt]
  have castG (i j : diamondCone) : gram diamondCone i j = (diamondGram i j : ℝ) := by
    simp [gram,boundary,Matrix.mul_apply,castB,diamondGram]
  have nx : x ⬝ᵥ x = 4 := by
    have h : diamondX ⬝ᵥ diamondX = 4 := by decide
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,x] using congrArg (Int.cast : ℤ → ℝ) h
  have ny : y ⬝ᵥ y = 8 := by
    have h : diamondY ⬝ᵥ diamondY = 8 := by decide
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_ofNat,y] using congrArg (Int.cast : ℤ → ℝ) h
  have xy : x ⬝ᵥ y = 0 := by
    have h : diamondX ⬝ᵥ diamondY = 0 := by decide
    simpa only [dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_zero,x,y] using congrArg (Int.cast : ℤ → ℝ) h
  have eig (z : diamondCone → ℤ) (hz : ∀ i, (diamondGram *ᵥ z) i = 5*z i) :
      gram diamondCone *ᵥ (fun i => (z i : ℝ)) = (5 : ℝ) • (fun i => (z i : ℝ)) := by
    ext i
    simpa only [Matrix.mulVec,dotProduct,castG,Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,
      Int.cast_ofNat] using congrArg (Int.cast : ℤ → ℝ) (hz i)
  have ex := eig diamondX (by decide)
  have ey := eig diamondY (by decide)
  change gram diamondCone *ᵥ x = (5 : ℝ) • x at ex
  change gram diamondCone *ᵥ y = (5 : ℝ) • y at ey
  let u := (2 : ℝ)⁻¹ • x
  let v := (Real.sqrt 8)⁻¹ • y
  have sq8 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  have vn : Real.sqrt 8 ≠ 0 := by positivity
  have hpair : orthPair u v := by
    unfold orthPair u v
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,nx,ny,xy,mul_zero,and_true]
    constructor
    · norm_num
    · field_simp; nlinarith only [sq8]
  have eu : gram diamondCone *ᵥ u = (5 : ℝ) • u := by
    unfold u; rw [Matrix.mulVec_smul,ex,smul_comm]
  have ev : gram diamondCone *ᵥ v = (5 : ℝ) • v := by
    unfold v; rw [Matrix.mulVec_smul,ey,smul_comm]
  have card : diamondCone.card = 5 := by decide
  have size : 2 ≤ Fintype.card diamondCone := by simp [card]
  have lower := plane_of_eigen_bound (gram_psd diamondCone).1 size u v hpair
  rw [← first_two_sum diamondCone size,planeSum,eu,ev,dotProduct_smul (5 : ℝ) u u,dotProduct_smul (5 : ℝ) v v,hpair.1,hpair.2.1] at lower
  have upper := lew_second_index_general (r := 2) (by decide) (by decide) diamondCone
  rw [card] at upper ⊢
  norm_num at lower upper ⊢
  linarith


open scoped Kronecker

private def deletionGram {n : ℕ} (t u : Finset (Fin n)) : ℝ :=
  ∑ v ∈ t, ∑ w ∈ u, if t.erase v = u.erase w then
    (-1 : ℝ)^posIn t v * (-1 : ℝ)^posIn u w else 0

private lemma kernel_deletions {n r : ℕ} (t u : KSub n (r+1)) :
    kernel t u = deletionGram t.val u.val := by
  classical
  unfold kernel Bmat deletionGram
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  let e : KSub n r := ⟨t.val.erase v, by rw [Finset.card_erase_of_mem hv,t.property]; omega⟩
  rw [Finset.sum_eq_single e]
  · rw [if_pos (show t.val.erase v = e.val from rfl), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    by_cases he : t.val.erase v = u.val.erase w
    · simp [e,he]
    · simp [e,he,Ne.symm he]
  · intro j _ hj
    rw [if_neg (fun he => hj (Subtype.ext he.symm)), zero_mul]
  · simp


private def faceMap {n m j : ℕ} (e : Fin n ↪ Fin m) : KSub n j ↪ KSub m j where
  toFun t := ⟨t.val.map e,by simp [t.property]⟩
  inj' _ _ he := Subtype.ext (Finset.map_injective e (congrArg Subtype.val he))

private lemma sorted_gram_map {n m : ℕ} (e : Fin n ↪o Fin m) (s t : Finset (Fin n)) :
    deletionGram (s.map e.toEmbedding) (t.map e.toEmbedding) = deletionGram s t := by
  have pos (f : Finset (Fin n)) (v : Fin n) : posIn (f.map e.toEmbedding) (e v) = posIn f v := by
    simp [posIn, Finset.filter_map]
  have erase (f : Finset (Fin n)) (v : Fin n) :
      (f.map e.toEmbedding).erase (e v) = (f.erase v).map e.toEmbedding :=
    (Finset.map_erase e.toEmbedding f v).symm
  unfold deletionGram
  simp only [Finset.sum_map,RelEmbedding.coe_toEmbedding,erase,Finset.map_inj,pos]

private lemma sums_of_gram_charpoly {n m r : ℕ} (F : Finset (KSub n (r+1)))
    (G : Finset (KSub m (r+1))) (eq : (gram F).charpoly = (gram G).charpoly) (k : ℕ) :
    sumTopEigs F k = sumTopEigs G k := by
  have spec := sorted_pad (gram_psd F).1 (gram_psd G) 0 (by simpa using eq)
  simp only [List.replicate_zero,List.append_nil] at spec
  unfold sumTopEigs
  simp_rw [← entry_eq,gram_entry,spec]

private lemma map_sums {n m r : ℕ} (e : Fin n ↪o Fin m) (F : Finset (KSub n (r+1))) (k : ℕ) :
    sumTopEigs (F.map (faceMap e.toEmbedding)) k = sumTopEigs F k := by
  apply sums_of_gram_charpoly
  let u := Finset.equivMap (faceMap e.toEmbedding) F
  rw [← Matrix.charpoly_reindex u.symm (gram _)]
  congr 1
  ext i j
  change kernel (faceMap e.toEmbedding i.val) (faceMap e.toEmbedding j.val) = kernel i.val j.val
  simp only [kernel_deletions]
  exact sorted_gram_map e _ _

private lemma compress_family {n m r : ℕ} (F : Finset (KSub n (r+1))) (V : Finset (Fin n))
    (hc : V.card = m) (covers : ∀ t ∈ F, t.val ⊆ V) :
    ∃ G : Finset (KSub m (r+1)), G.card = F.card ∧ ∀ k, sumTopEigs F k = sumTopEigs G k := by
  classical
  let e := V.orderEmbOfFin hc
  let f : KSub m (r+1) ↪ KSub n (r+1) := faceMap e.toEmbedding
  let G := F.preimage f f.injective.injOn
  have covered (t : KSub n (r+1)) (ht : t ∈ F) : t ∈ Set.range f := by
    have inside (x) (hx : x ∈ t.val) : x ∈ Set.range e := by
      rw [show Set.range e = V from V.range_orderEmbOfFin hc]
      exact covers t ht hx
    let u := t.val.preimage e e.injective.injOn
    have eq : u.map e.toEmbedding = t.val := by
      rw [Finset.map_eq_image]
      change (t.val.preimage e _).image e = t.val
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem inside
    have size : u.card = r+1 := by simpa using congrArg Finset.card eq |>.trans t.property
    exact ⟨⟨u,size⟩,Subtype.ext eq⟩
  have eq : G.map f = F := by
    rw [Finset.map_eq_image,Finset.image_preimage]
    exact Finset.filter_true_of_mem covered
  exact ⟨G,by rw [← eq,Finset.card_map],fun k => eq ▸ map_sums e G k⟩

private def sixFace : Fin 20 → KSub 6 3 :=
  ![⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩, ⟨{0, 1, 5}, by decide⟩, ⟨{0, 2, 3}, by decide⟩, ⟨{0, 2, 4}, by decide⟩, ⟨{0, 2, 5}, by decide⟩, ⟨{0, 3, 4}, by decide⟩, ⟨{0, 3, 5}, by decide⟩, ⟨{0, 4, 5}, by decide⟩, ⟨{1, 2, 3}, by decide⟩, ⟨{1, 2, 4}, by decide⟩, ⟨{1, 2, 5}, by decide⟩, ⟨{1, 3, 4}, by decide⟩, ⟨{1, 3, 5}, by decide⟩, ⟨{1, 4, 5}, by decide⟩, ⟨{2, 3, 4}, by decide⟩, ⟨{2, 3, 5}, by decide⟩, ⟨{2, 4, 5}, by decide⟩, ⟨{3, 4, 5}, by decide⟩]
private noncomputable def sixEnum : Fin 20 ≃ KSub 6 3 :=
  Equiv.ofBijective sixFace ⟨show ∀ i j, sixFace i = sixFace j → i=j by decide +kernel,
    show ∀ t, ∃ i, sixFace i=t by decide +kernel⟩

private def fullSix : Matrix (Fin 20) (Fin 20) ℤ :=
  ![![3, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![1, 3, 1, 1, 1, 0, 0, -1, -1, 0, -1, 0, 0, 1, 1, 0, 0, 0, 0, 0], ![1, 1, 3, 1, 0, 1, 0, 1, 0, -1, 0, -1, 0, -1, 0, 1, 0, 0, 0, 0], ![1, 1, 1, 3, 0, 0, 1, 0, 1, 1, 0, 0, -1, 0, -1, -1, 0, 0, 0, 0], ![-1, 1, 0, 0, 3, 1, 1, -1, -1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], ![-1, 0, 1, 0, 1, 3, 1, 1, 0, -1, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0], ![-1, 0, 0, 1, 1, 1, 3, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0], ![0, -1, 1, 0, -1, 1, 0, 3, 1, -1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1], ![0, -1, 0, 1, -1, 0, 1, 1, 3, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, -1], ![0, 0, -1, 1, 0, -1, 1, -1, 1, 3, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1], ![1, -1, 0, 0, 1, 0, 0, 0, 0, 0, 3, 1, 1, -1, -1, 0, 1, 1, 0, 0], ![1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 3, 1, 1, 0, -1, -1, 0, 1, 0], ![1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 1, 3, 0, 1, 1, 0, -1, -1, 0], ![0, 1, -1, 0, 0, 0, 0, 1, 0, 0, -1, 1, 0, 3, 1, -1, 1, 0, 0, 1], ![0, 1, 0, -1, 0, 0, 0, 0, 1, 0, -1, 0, 1, 1, 3, 1, 0, 1, 0, -1], ![0, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 1, 3, 0, 0, 1, 1], ![0, 0, 0, 0, 1, -1, 0, 1, 0, 0, 1, -1, 0, 1, 0, 0, 3, 1, -1, 1], ![0, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 1, 3, 1, -1], ![0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 1, -1, 0, 0, 1, -1, 1, 3, 1], ![0, 0, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 1, -1, 1, 1, -1, 1, 3]]

private def permFaces : Fin 8 → Fin 20 → Fin 20 :=
  ![![1, 7, 8, 4, 13, 14, 10, 19, 16, 17, 2, 3, 0, 9, 5, 6, 15, 11, 12, 18], ![2, 0, 1, 3, 5, 7, 9, 4, 6, 8, 11, 13, 15, 10, 12, 14, 16, 18, 19, 17], ![0, 6, 4, 5, 3, 1, 2, 8, 9, 7, 12, 10, 11, 17, 18, 16, 14, 15, 13, 19], ![0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 12, 11, 14, 13, 15, 17, 16, 18, 19], ![0, 2, 1, 3, 11, 10, 12, 13, 15, 14, 5, 4, 6, 7, 9, 8, 16, 18, 17, 19], ![1, 4, 7, 8, 0, 2, 3, 5, 6, 9, 10, 13, 14, 16, 17, 19, 11, 12, 15, 18], ![1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 15, 16, 17, 19, 18], ![0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 18, 13, 14, 15, 19]]

private def invFaces : Fin 8 → Fin 20 → Fin 20 :=
  ![![12, 0, 10, 11, 3, 14, 15, 1, 2, 13, 6, 17, 18, 4, 5, 16, 8, 9, 19, 7], ![1, 2, 0, 3, 7, 4, 8, 5, 9, 6, 13, 10, 14, 11, 15, 12, 16, 19, 17, 18], ![0, 5, 6, 4, 2, 3, 1, 9, 7, 8, 11, 12, 10, 18, 16, 17, 15, 13, 14, 19], ![0, 1, 3, 2, 4, 6, 5, 8, 7, 9, 10, 12, 11, 14, 13, 15, 17, 16, 18, 19], ![0, 2, 1, 3, 11, 10, 12, 13, 15, 14, 5, 4, 6, 7, 9, 8, 16, 18, 17, 19], ![4, 0, 5, 6, 1, 7, 8, 2, 3, 9, 10, 16, 17, 11, 12, 18, 13, 14, 19, 15], ![1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 15, 16, 17, 19, 18], ![0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 18, 13, 14, 15, 19]]

private def switchSign : Fin 8 → Fin 20 → ℤ :=
  ![![1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, 1], ![1, 1, 1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1, 1, 1, -1, -1, 1], ![-1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1, -1, -1, -1, -1, 1, -1, -1, 1, 1], ![1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1], ![-1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1], ![-1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1], ![1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, 1, 1], ![-1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1]]

private def exceptions : List ℕ := [127, 191, 255, 495, 1151, 1207, 1215, 1719, 3127, 3135, 3255, 11443]

private def signedSix (i j : Fin 20) : ℤ :=
  ∑ e : KSub 6 2, signedInt e (sixFace i) * signedInt e (sixFace j)

private def gramEntryOK (i j : Fin 20) : Bool := signedSix i j == fullSix i j

private lemma six_gram_entries (i j : Fin 20) : signedSix i j = fullSix i j :=
  eq_of_beq ((show ∀ x y : Fin 20, gramEntryOK x y = true by decide +kernel) i j)

private lemma fullSix_spec (i j : Fin 20) : kernel (sixFace i) (sixFace j) = (fullSix i j : ℝ) := by
  simpa [kernel,Bmat,signedSix,signedInt,apply_ite] using congrArg (Int.cast : ℤ → ℝ) (six_gram_entries i j)

private def moveEquiv (p : Fin 8) : Fin 20 ≃ Fin 20 where
  toFun := permFaces p
  invFun := invFaces p
  left_inv := (show ∀ p i, invFaces p (permFaces p i) = i by decide +kernel) p
  right_inv := (show ∀ p i, permFaces p (invFaces p i) = i by decide +kernel) p

private noncomputable def moveFaces (p : Fin 8) : KSub 6 3 ≃ KSub 6 3 :=
  sixEnum.symm.trans ((moveEquiv p).trans sixEnum)

private lemma move_sums (F : Finset (KSub 6 3)) (p : Fin 8) (k : ℕ) :
    sumTopEigs (F.map (moveFaces p).toEmbedding) k = sumTopEigs F k := by
  classical
  let u := Finset.equivMap (moveFaces p).toEmbedding F
  let sign (i : F) : ℝ := switchSign p (sixEnum.symm i.val)
  let D := Matrix.diagonal sign
  have sg : ∀ p i, switchSign p i * switchSign p i = 1 := by decide +kernel
  have comp : ∀ p i j, fullSix (permFaces p i) (permFaces p j) =
      switchSign p i * fullSix i j * switchSign p j := by decide +kernel
  have repr : reindex u.symm u.symm (gram (F.map (moveFaces p).toEmbedding)) = D*gram F*D := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    change kernel (moveFaces p i.val) (moveFaces p j.val) =
      sign i * kernel i.val j.val * sign j
    let x := sixEnum.symm i.val
    let y := sixEnum.symm j.val
    have ex : i.val = sixFace x := (sixEnum.apply_symm_apply _).symm
    have ey : j.val = sixFace y := (sixEnum.apply_symm_apply _).symm
    change kernel (sixFace (permFaces p x)) (sixFace (permFaces p y)) = _
    rw [ex,ey,fullSix_spec,fullSix_spec]
    change (fullSix (permFaces p x) (permFaces p y) : ℝ) = (switchSign p x : ℝ) * (fullSix x y : ℝ) * (switchSign p y : ℝ)
    exact_mod_cast comp p x y
  have dd : D*D=1 := by
    rw [Matrix.diagonal_mul_diagonal]
    have hh : sign * sign = 1 := funext fun i => by
      change (switchSign p (sixEnum.symm i.val) : ℝ) * (switchSign p (sixEnum.symm i.val) : ℝ) = 1
      exact_mod_cast sg p (sixEnum.symm i.val)
    change diagonal (sign * sign) = 1
    rw [hh]
    exact Matrix.diagonal_one
  apply sums_of_gram_charpoly
  rw [← Matrix.charpoly_reindex u.symm (gram _),repr,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,dd,Matrix.one_mul]


private lemma degree_three_density {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 3) : (twiceRidgePairs F : ℝ) ≤ 6 * F.card := by
  calc _ = ∑ e, ((ridgeDegree F e * (ridgeDegree F e - 1) : ℕ) : ℝ) := by simp [twiceRidgePairs]
       _ ≤ ∑ e, (ridgeDegree F e : ℝ) * 2 := by
         apply Finset.sum_le_sum
         intro e _
         exact_mod_cast Nat.mul_le_mul_left (ridgeDegree F e) (show ridgeDegree F e - 1 ≤ 2 by
           have := cap e
           omega)
       _ = _ := by rw [← Finset.sum_mul, total_degree]; norm_num; ring

private lemma triangle_low_indices {n : ℕ} (F : Finset (KSub n 3)) (k : ℕ)
    (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    sumTopEigs F k ≤ F.card + 2 * (k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases emp : F.card = 0
  · rw [saturated F (by omega), emp]
    simp; positivity
  obtain ⟨t,_⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero emp)
  have hn : 3 ≤ n := by simpa [t.property] using Finset.card_le_univ t.val
  interval_cases k
  · simpa using lew_index_one_general (r := 2) (by decide) hn F
  · simpa using lew_second_index_general (r := 2) (by decide) hn F

theorem lew_edge_degree_three_from_four {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 3) (k : ℕ) (hk : 4 ≤ k) :
    sumTopEigs F k ≤ F.card + 2 * (k : ℝ) + (k.choose 2 : ℝ) := by
  have hh : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have bound := lew_from_ridge_density F k (by
    nlinarith [degree_three_density F cap,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) (sub_nonneg.mpr hh)])
  norm_num at bound
  linarith

private lemma third_small {n : ℕ} (F : Finset (KSub n 3)) (hm : F.card ≤ 5) :
    sumTopEigs F 3 ≤ F.card + 9 := by
  have t := pairs_le_complete F
  have b := lew_ridge_moment_criterion F 3
  norm_num [Nat.choose] at b
  by_cases hs : F.card < 3
  · rw [saturated F (by omega)]
    have h : (F.card : ℝ) < 3 := by exact_mod_cast hs
    norm_num; linarith
  generalize he : F.card = m at *
  interval_cases m <;> norm_num at * <;> first | assumption | (apply b; exact_mod_cast (by omega))

theorem lew_third_index_edge_degree_three_large {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 3) (hm : 15 ≤ F.card) :
    sumTopEigs F 3 ≤ F.card + 9 := by
  have h : (15 : ℝ) ≤ F.card := by exact_mod_cast hm
  have b := lew_ridge_moment_criterion F 3
  norm_num [Nat.choose] at b
  suffices hh : (twiceRidgePairs F : ℝ) * 3 * (F.card - 3) ≤ F.card * (F.card : ℝ)^2 by
    linarith [b hh]
  have poly : 18 * ((F.card : ℝ)-3) ≤ (F.card : ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (F.card : ℝ)-15 by linarith) (show 0 ≤ (F.card : ℝ)-3 by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left poly (Nat.cast_nonneg (α := ℝ) F.card),
    mul_le_mul_of_nonneg_right (degree_three_density F cap) (show 0 ≤ 3*((F.card : ℝ)-3) by linarith)]

private lemma small_card_high {n : ℕ} (F : Finset (KSub n 3)) (k : ℕ)
    (_hk : 4 ≤ k) (hm : F.card ≤ 2*k-1) :
    sumTopEigs F k ≤ F.card + 2 * (k : ℝ) + (k.choose 2 : ℝ) := by
  have h : (F.card : ℝ) ≤ 2*(k : ℝ)-1 := by
    have hh : (F.card : ℝ) + 1 ≤ 2*(k : ℝ) := by exact_mod_cast (show F.card + 1 ≤ 2*k by omega)
    linarith
  have b := lew_from_ridge_density F k (by
    nlinarith [pairs_le_complete F, mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) (sub_nonneg.mpr h)])
  norm_num at b
  linarith

theorem lew_five_vertices_all_indices {n : ℕ} (F : Finset (KSub n 3))
    (hv : (F.biUnion Subtype.val).card ≤ 5) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 2 * (k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases low : k ≤ 2
  · exact triangle_low_indices F k hk low
  have cap := sum_support_cap F (F.biUnion Subtype.val)
    (fun i _ hi => Finset.mem_biUnion.mpr ⟨i.val,i.property,hi⟩) k
  have v : ((F.biUnion Subtype.val).card : ℝ) ≤ 5 := by exact_mod_cast hv
  have sc := cap.trans (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg k))
  by_cases third : k = 3
  · subst k
    norm_num [Nat.choose] at *
    by_cases small : F.card ≤ 5
    · linarith [third_small F small]
    have hh : (6 : ℝ) ≤ F.card := by exact_mod_cast (by omega : 6 ≤ F.card)
    linarith
  have h4 : 4 ≤ k := by omega
  by_cases few : F.card ≤ 2*k-1
  · exact small_card_high F k h4 few
  have hm : 2*(k : ℝ) ≤ F.card := by exact_mod_cast (by omega : 2*k ≤ F.card)
  have hr : (4 : ℝ) ≤ k := by exact_mod_cast h4
  nlinarith [choose_two k, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (show 0 ≤ (k : ℝ)-3 by linarith)]


/-- A rational change of basis certifies a complete ordered Gram spectrum. -/
private lemma certified_spectrum {n r m : ℕ} (F : Finset (KSub n (r+1)))
    (d : Fin m → ℚ) (U : Matrix F (Fin m) ℚ) (V : Matrix (Fin m) F ℚ)
    (hm : F.card = m) (hd : Antitone d)
    (hu : U * V = 1) (hv : V * U = 1)
    (diagonalizes : (Matrix.of (fun i j : F => ((∑ e : KSub n r, signedInt e i.val * signedInt e j.val : ℤ) : ℚ))) * U = U * diagonal d) :
    List.ofFn (gram_psd F).1.eigenvalues₀ = List.ofFn (fun i => (d i : ℝ)) := by
  classical
  let u := U.map (Rat.castHom ℝ)
  let v := V.map (Rat.castHom ℝ)
  have uv : u*v = 1 := by
    ext i j
    simpa [u,v,Matrix.mul_apply,Matrix.one_apply,apply_ite] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hu i) j)
  have vu : v*u = 1 := by
    ext i j
    simpa [u,v,Matrix.mul_apply,Matrix.one_apply,apply_ite] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun hv i) j)
  have de : gram F * u = u * diagonal (fun i => (d i : ℝ)) := by
    have eq := congrArg (Matrix.map · (Rat.castHom ℝ)) diagonalizes
    ext i j
    have := congrFun (congrFun eq i) j
    simpa [gram,boundary,u,Matrix.of_apply,Matrix.mul_apply,Matrix.diagonal_apply,Bmat,signedInt,apply_ite] using this
  have size : Fintype.card F = Fintype.card (Fin m) := by simpa using hm
  have cp := Matrix.charpoly_mul_comm_of_le u (diagonal (fun i => (d i : ℝ)) * v) size.ge
  rw [← Matrix.mul_assoc,← de,Matrix.mul_assoc,uv,Matrix.mul_one,
    Matrix.mul_assoc,vu,Matrix.mul_one,size,Nat.sub_self,pow_zero,one_mul,Matrix.charpoly_diagonal] at cp
  let values := List.ofFn fun i => (d i : ℝ)
  have roots : (gram F).charpoly.roots = (values : Multiset ℝ) := by
    rw [cp]
    have eq := Polynomial.roots_multiset_prod_X_sub_C (values : Multiset ℝ)
    unfold values at eq ⊢
    rw [← Fin.univ_val_map] at eq ⊢
    simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using eq
  have perm : (List.ofFn (gram_psd F).1.eigenvalues₀).Perm values := by
    apply Multiset.coe_eq_coe.mp
    rw [← roots,(gram_psd F).1.roots_charpoly_eq_eigenvalues₀,Fin.univ_val_map]
    rfl
  exact perm.eq_of_pairwise' (r := (· ≥ ·))
    (gram_psd F).1.eigenvalues₀_antitone.sortedGE_ofFn.pairwise
    (show Antitone (fun i => (d i : ℝ)) from fun _ _ h => by simpa only [Rat.cast_le] using hd h).sortedGE_ofFn.pairwise

private lemma top_of_spectrum {n r : ℕ} {F : Finset (KSub n (r+1))} {l : List ℝ}
    (spectrum : List.ofFn (gram_psd F).1.eigenvalues₀ = l) (k : ℕ) :
    sumTopEigs F k = ∑ i : Fin k, entry l i.val := by
  unfold sumTopEigs
  simp_rw [← entry_eq, gram_entry, spectrum]


private def facetCode {n r : ℕ} (t : KSub n r) : ℕ := ∑ v ∈ t.val, 2^v.val

def threePageBook : Finset (KSub 5 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19] : List ℕ)

private def threePageBookIndex (i : threePageBook) : Fin 3 :=
  ⟨([7, 11, 19] : List ℕ).idxOf (facetCode i.val) % 3, Nat.mod_lt _ (by decide)⟩

private lemma threePageBookSpectrum :
    List.ofFn (gram_psd threePageBook).1.eigenvalues₀ = ([5, 2, 2] : List ℝ) := by
  let d : Fin 3 → ℚ := ![5, 2, 2]
  let X : Matrix (Fin 3) (Fin 3) ℚ := ![![1, -1, -1], ![1, 1, 0], ![1, 0, 1]]
  let Y : Matrix (Fin 3) (Fin 3) ℚ := ![![1/3, 1/3, 1/3], ![-1/3, 2/3, -1/3], ![-1/3, -1/3, 2/3]]
  let U : Matrix threePageBook (Fin 3) ℚ := fun i j => X (threePageBookIndex i) j
  let V : Matrix (Fin 3) threePageBook ℚ := fun i j => Y i (threePageBookIndex j)
  have spectrum := certified_spectrum threePageBook d U V (by decide)
    (show ∀ i j : Fin 3, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

theorem three_page_book_witness :
    threePageBook.card = 3 ∧ (∀ e, ridgeDegree threePageBook e ≤ 3) ∧
    ridgeDegree threePageBook ⟨{0,1}, by decide⟩ = 3 ∧
    sumTopEigs threePageBook 1 = 5 ∧ sumTopEigs threePageBook 2 = 7 ∧
    sumTopEigs threePageBook 3 = 9 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    rw [top_of_spectrum threePageBookSpectrum] <;>
    norm_num [Fin.sum_univ_succ, entry, Fin.succ]

theorem diamond_triple_junction :
    diamondCone.card = 5 ∧ (∀ e, ridgeDegree diamondCone e ≤ 3) ∧
    ridgeDegree diamondCone ⟨{0,1}, by decide⟩ = 3 ∧ sumTopEigs diamondCone 2 = 10 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [diamond_cone_sharp, show diamondCone.card = 5 by decide]
  norm_num


private def family127 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 37] : List ℕ)

private def family127Index (i : family127) : Fin 7 :=
  ⟨([7, 11, 19, 35, 13, 21, 37] : List ℕ).idxOf (facetCode i.val) % 7, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family127Spectrum :
    List.ofFn (gram_psd family127).1.eigenvalues₀ = ([6, 6, 3, 3, 1, 1, 1] : List ℝ) := by
  let d : Fin 7 → ℚ := ![6, 6, 3, 3, 1, 1, 1]
  let X : Matrix (Fin 7) (Fin 7) ℚ := ![![1, -1, 0, 0, 1, 1, 1], ![1, 0, -1, -1, -1, 0, 0], ![1, 0, 1, 0, 0, -1, 0], ![1, 0, 0, 1, 0, 0, -1], ![0, 1, -1, -1, 1, 0, 0], ![0, 1, 1, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0, 1]]
  let Y : Matrix (Fin 7) (Fin 7) ℚ := ![![1/5, 4/15, 4/15, 4/15, 1/15, 1/15, 1/15], ![-1/5, 1/15, 1/15, 1/15, 4/15, 4/15, 4/15], ![0, -1/6, 1/3, -1/6, -1/6, 1/3, -1/6], ![0, -1/6, -1/6, 1/3, -1/6, -1/6, 1/3], ![1/5, -2/5, 1/10, 1/10, 2/5, -1/10, -1/10], ![1/5, 1/10, -2/5, 1/10, -1/10, 2/5, -1/10], ![1/5, 1/10, 1/10, -2/5, -1/10, -1/10, 2/5]]
  let U : Matrix family127 (Fin 7) ℚ := fun i j => X (family127Index i) j
  let V : Matrix (Fin 7) family127 ℚ := fun i j => Y i (family127Index j)
  have spectrum := certified_spectrum family127 d U V (by decide)
    (show ∀ i j : Fin 7, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family191 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 25] : List ℕ)

private def family191Index (i : family191) : Fin 7 :=
  ⟨([7, 11, 19, 35, 13, 21, 25] : List ℕ).idxOf (facetCode i.val) % 7, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family191Spectrum :
    List.ofFn (gram_psd family191).1.eigenvalues₀ = ([6, 5, 5, 2, 1, 1, 1] : List ℝ) := by
  let d : Fin 7 → ℚ := ![6, 5, 5, 2, 1, 1, 1]
  let X : Matrix (Fin 7) (Fin 7) ℚ := ![![1, -2/3, 1/3, -1/3, 1, 1, 0], ![1, 1/3, -2/3, -1/3, -1, 0, 1], ![1, 1/3, 1/3, -1/3, 0, -1, -1], ![1, 0, 0, 1, 0, 0, 0], ![0, 1, -1, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 1]]
  let Y : Matrix (Fin 7) (Fin 7) ℚ := ![![1/4, 1/4, 1/4, 1/4, 0, 0, 0], ![-1/4, 0, 1/4, 0, 1/4, 1/2, 1/4], ![0, -1/4, 1/4, 0, -1/4, 1/4, 1/2], ![-1/4, -1/4, -1/4, 3/4, 0, 0, 0], ![1/4, -1/4, 0, 0, 1/2, -1/4, 1/4], ![1/4, 0, -1/4, 0, -1/4, 1/2, -1/4], ![0, 1/4, -1/4, 0, 1/4, -1/4, 1/2]]
  let U : Matrix family191 (Fin 7) ℚ := fun i j => X (family191Index i) j
  let V : Matrix (Fin 7) family191 ℚ := fun i j => Y i (family191Index j)
  have spectrum := certified_spectrum family191 d U V (by decide)
    (show ∀ i j : Fin 7, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family255 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 37, 25] : List ℕ)

private def family255Index (i : family255) : Fin 8 :=
  ⟨([7, 11, 19, 35, 13, 21, 37, 25] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family255Spectrum :
    List.ofFn (gram_psd family255).1.eigenvalues₀ = ([6, 6, 5, 3, 1, 1, 1, 1] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 6, 5, 3, 1, 1, 1, 1]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -1, 0, 0, 1, 1, 1, 0], ![1, 0, -1/2, -1/2, -1, 0, 0, 1], ![1, 0, 1/2, -1/2, 0, -1, 0, -1], ![1, 0, 0, 1, 0, 0, -1, 0], ![0, 1, -1/2, -1/2, 1, 0, 0, 0], ![0, 1, 1/2, -1/2, 0, 1, 0, 0], ![0, 1, 0, 1, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/5, 4/15, 4/15, 4/15, 1/15, 1/15, 1/15, 0], ![-1/5, 1/15, 1/15, 1/15, 4/15, 4/15, 4/15, 0], ![0, -1/4, 1/4, 0, -1/4, 1/4, 0, 1/2], ![0, -1/6, -1/6, 1/3, -1/6, -1/6, 1/3, 0], ![1/5, -11/40, -1/40, 1/10, 21/40, -9/40, -1/10, 1/4], ![1/5, -1/40, -11/40, 1/10, -9/40, 21/40, -1/10, -1/4], ![1/5, 1/10, 1/10, -2/5, -1/10, -1/10, 2/5, 0], ![0, 1/4, -1/4, 0, 1/4, -1/4, 0, 1/2]]
  let U : Matrix family255 (Fin 8) ℚ := fun i j => X (family255Index i) j
  let V : Matrix (Fin 8) family255 ℚ := fun i j => Y i (family255Index j)
  have spectrum := certified_spectrum family255 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family495 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 21, 37, 25, 41] : List ℕ)

private def family495Index (i : family495) : Fin 8 :=
  ⟨([7, 11, 19, 35, 21, 37, 25, 41] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family495Spectrum :
    List.ofFn (gram_psd family495).1.eigenvalues₀ = ([6, 6, 4, 4, 1, 1, 1, 1] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 6, 4, 4, 1, 1, 1, 1]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -1, 1/2, 1/2, 1, 1, 0, 0], ![1, -1, -1/2, -1/2, 0, 0, 1, 1], ![1, 0, 1/2, -1/2, -1, 0, -1, 0], ![1, 0, -1/2, 1/2, 0, -1, 0, -1], ![0, 1, 0, -1, 1, 0, 0, 0], ![0, 1, -1, 0, 0, 1, 0, 0], ![0, 1, 1, 0, 0, 0, 1, 0], ![0, 1, 0, 1, 0, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/5, 1/5, 3/10, 3/10, 1/10, 1/10, 1/10, 1/10], ![-1/10, -1/10, 1/10, 1/10, 1/5, 1/5, 1/5, 1/5], ![1/6, -1/6, 1/6, -1/6, 0, -1/3, 1/3, 0], ![1/6, -1/6, -1/6, 1/6, -1/3, 0, 0, 1/3], ![4/15, -1/15, -4/15, 1/15, 7/15, -1/5, -1/5, 2/15], ![4/15, -1/15, 1/15, -4/15, -1/5, 7/15, 2/15, -1/5], ![-1/15, 4/15, -4/15, 1/15, -1/5, 2/15, 7/15, -1/5], ![-1/15, 4/15, 1/15, -4/15, 2/15, -1/5, -1/5, 7/15]]
  let U : Matrix family495 (Fin 8) ℚ := fun i j => X (family495Index i) j
  let V : Matrix (Fin 8) family495 ℚ := fun i j => Y i (family495Index j)
  have spectrum := certified_spectrum family495 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family1151 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 37, 14] : List ℕ)

private def family1151Index (i : family1151) : Fin 8 :=
  ⟨([7, 11, 19, 35, 13, 21, 37, 14] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family1151Spectrum :
    List.ofFn (gram_psd family1151).1.eigenvalues₀ = ([6, 6, 4, 3, 3, 1, 1, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 6, 4, 3, 3, 1, 1, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -1, 1/3, 0, 0, 2/3, 2/3, -1], ![1, 0, -1/3, -1, -1, 1/3, 1/3, 1], ![1, 0, 0, 1, 0, -1, 0, 0], ![1, 0, 0, 0, 1, 0, -1, 0], ![0, 1, 1/3, -1, -1, -1/3, -1/3, -1], ![0, 1, 0, 1, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/5, 4/15, 4/15, 4/15, 1/15, 1/15, 1/15, 0], ![-1/5, 1/15, 1/15, 1/15, 4/15, 4/15, 4/15, 0], ![1/4, -1/4, 0, 0, 1/4, 0, 0, 3/4], ![0, -1/6, 1/3, -1/6, -1/6, 1/3, -1/6, 0], ![0, -1/6, -1/6, 1/3, -1/6, -1/6, 1/3, 0], ![1/5, 1/10, -2/5, 1/10, -1/10, 2/5, -1/10, 0], ![1/5, 1/10, 1/10, -2/5, -1/10, -1/10, 2/5, 0], ![-1/4, 1/4, 0, 0, -1/4, 0, 0, 1/4]]
  let U : Matrix family1151 (Fin 8) ℚ := fun i j => X (family1151Index i) j
  let V : Matrix (Fin 8) family1151 ℚ := fun i j => Y i (family1151Index j)
  have spectrum := certified_spectrum family1151 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family1207 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 13, 21, 25, 14] : List ℕ)

private def family1207Index (i : family1207) : Fin 7 :=
  ⟨([7, 11, 19, 13, 21, 25, 14] : List ℕ).idxOf (facetCode i.val) % 7, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family1207Spectrum :
    List.ofFn (gram_psd family1207).1.eigenvalues₀ = ([5, 5, 5, 4, 1, 1, 0] : List ℝ) := by
  let d : Fin 7 → ℚ := ![5, 5, 5, 4, 1, 1, 0]
  let X : Matrix (Fin 7) (Fin 7) ℚ := ![![1, -1, 0, 1/3, 2/3, 1/3, -1], ![1, 0, -1, -1/3, 1/3, 2/3, 1], ![1, 0, 0, 0, -1, -1, 0], ![0, 1, -1, 1/3, -1/3, 1/3, -1], ![0, 1, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 1]]
  let Y : Matrix (Fin 7) (Fin 7) ℚ := ![![1/4, 1/4, 1/2, 0, 1/4, 1/4, 0], ![-1/4, 0, 1/4, 1/4, 1/2, 1/4, 0], ![0, -1/4, 1/4, -1/4, 1/4, 1/2, 0], ![1/4, -1/4, 0, 1/4, 0, 0, 3/4], ![1/4, 0, -1/4, -1/4, 1/2, -1/4, 0], ![0, 1/4, -1/4, 1/4, -1/4, 1/2, 0], ![-1/4, 1/4, 0, -1/4, 0, 0, 1/4]]
  let U : Matrix family1207 (Fin 7) ℚ := fun i j => X (family1207Index i) j
  let V : Matrix (Fin 7) family1207 ℚ := fun i j => Y i (family1207Index j)
  have spectrum := certified_spectrum family1207 d U V (by decide)
    (show ∀ i j : Fin 7, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family1215 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 25, 14] : List ℕ)

private def family1215Index (i : family1215) : Fin 8 :=
  ⟨([7, 11, 19, 35, 13, 21, 25, 14] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family1215Spectrum :
    List.ofFn (gram_psd family1215).1.eigenvalues₀ = ([6, 5, 5, 4, 2, 1, 1, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 5, 5, 4, 2, 1, 1, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -2/3, 1/3, 1/3, -1/3, 2/3, 1/3, -1], ![1, 1/3, -2/3, -1/3, -1/3, 1/3, 2/3, 1], ![1, 1/3, 1/3, 0, -1/3, -1, -1, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![0, 1, -1, 1/3, 0, -1/3, 1/3, -1], ![0, 1, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/4, 1/4, 1/4, 1/4, 0, 0, 0, 0], ![-1/4, 0, 1/4, 0, 1/4, 1/2, 1/4, 0], ![0, -1/4, 1/4, 0, -1/4, 1/4, 1/2, 0], ![1/4, -1/4, 0, 0, 1/4, 0, 0, 3/4], ![-1/4, -1/4, -1/4, 3/4, 0, 0, 0, 0], ![1/4, 0, -1/4, 0, -1/4, 1/2, -1/4, 0], ![0, 1/4, -1/4, 0, 1/4, -1/4, 1/2, 0], ![-1/4, 1/4, 0, 0, -1/4, 0, 0, 1/4]]
  let U : Matrix family1215 (Fin 8) ℚ := fun i j => X (family1215Index i) j
  let V : Matrix (Fin 8) family1215 ℚ := fun i j => Y i (family1215Index j)
  have spectrum := certified_spectrum family1215 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family1719 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 13, 21, 25, 49, 14] : List ℕ)

private def family1719Index (i : family1719) : Fin 8 :=
  ⟨([7, 11, 19, 13, 21, 25, 49, 14] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family1719Spectrum :
    List.ofFn (gram_psd family1719).1.eigenvalues₀ = ([6, 5, 5, 4, 2, 1, 1, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 5, 5, 4, 2, 1, 1, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![0, -2, -1, 1/3, 0, 2/3, 1/3, -1], ![0, -1, -2, -1/3, 0, 1/3, 2/3, 1], ![-1, -1, -1, 0, 1/3, -1, -1, 0], ![0, 1, -1, 1/3, 0, -1/3, 1/3, -1], ![-1, 1, 0, 0, 1/3, 1, 0, 0], ![-1, 0, 1, 0, 1/3, 0, 1, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![0, 0, -1/4, 0, -1/4, -1/4, 1/4, 0], ![-1/4, 0, -1/12, 1/4, 1/6, -1/12, 0, 0], ![0, -1/4, -1/12, -1/4, -1/12, 1/6, 0, 0], ![1/4, -1/4, 0, 1/4, 0, 0, 0, 3/4], ![0, 0, 1/4, 0, 1/4, 1/4, 3/4, 0], ![1/4, 0, -1/4, -1/4, 1/2, -1/4, 0, 0], ![0, 1/4, -1/4, 1/4, -1/4, 1/2, 0, 0], ![-1/4, 1/4, 0, -1/4, 0, 0, 0, 1/4]]
  let U : Matrix family1719 (Fin 8) ℚ := fun i j => X (family1719Index i) j
  let V : Matrix (Fin 8) family1719 ℚ := fun i j => Y i (family1719Index j)
  have spectrum := certified_spectrum family1719 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family3127 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 13, 21, 14, 22] : List ℕ)

private def family3127Index (i : family3127) : Fin 7 :=
  ⟨([7, 11, 19, 13, 21, 14, 22] : List ℕ).idxOf (facetCode i.val) % 7, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family3127Spectrum :
    List.ofFn (gram_psd family3127).1.eigenvalues₀ = ([5, 5, 5, 3, 3, 0, 0] : List ℝ) := by
  let d : Fin 7 → ℚ := ![5, 5, 5, 3, 3, 0, 0]
  let X : Matrix (Fin 7) (Fin 7) ℚ := ![![1, -1, 1, 0, 0, -1, -1], ![1, 0, 0, -1, 1, 1, 0], ![1, 0, 0, 1, -1, 0, 1], ![0, 1, 0, -1, 0, -1, 0], ![0, 1, 0, 1, 0, 0, -1], ![0, 0, 1, 0, -1, 1, 0], ![0, 0, 1, 0, 1, 0, 1]]
  let Y : Matrix (Fin 7) (Fin 7) ℚ := ![![1/5, 2/5, 2/5, 1/10, 1/10, -1/10, -1/10], ![-1/5, 1/10, 1/10, 2/5, 2/5, 1/10, 1/10], ![1/5, -1/10, -1/10, 1/10, 1/10, 2/5, 2/5], ![0, -1/6, 1/6, -1/3, 1/3, -1/6, 1/6], ![0, 1/6, -1/6, -1/6, 1/6, -1/3, 1/3], ![-1/5, 4/15, -1/15, -4/15, 1/15, 4/15, -1/15], ![-1/5, -1/15, 4/15, 1/15, -4/15, -1/15, 4/15]]
  let U : Matrix family3127 (Fin 7) ℚ := fun i j => X (family3127Index i) j
  let V : Matrix (Fin 7) family3127 ℚ := fun i j => Y i (family3127Index j)
  have spectrum := certified_spectrum family3127 d U V (by decide)
    (show ∀ i j : Fin 7, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family3135 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 35, 13, 21, 14, 22] : List ℕ)

private def family3135Index (i : family3135) : Fin 8 :=
  ⟨([7, 11, 19, 35, 13, 21, 14, 22] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family3135Spectrum :
    List.ofFn (gram_psd family3135).1.eigenvalues₀ = ([6, 5, 5, 3, 3, 2, 0, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![6, 5, 5, 3, 3, 2, 0, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -2/3, 2/3, 0, 0, -1/3, -1, -1], ![1, 1/3, -1/3, -1, 1, -1/3, 1, 0], ![1, 1/3, -1/3, 1, -1, -1/3, 0, 1], ![1, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, -1, 0, 0, -1, 0], ![0, 1, 0, 1, 0, 0, 0, -1], ![0, 0, 1, 0, -1, 0, 1, 0], ![0, 0, 1, 0, 1, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/4, 1/4, 1/4, 1/4, 0, 0, 0, 0], ![-1/5, 1/10, 1/10, 0, 2/5, 2/5, 1/10, 1/10], ![1/5, -1/10, -1/10, 0, 1/10, 1/10, 2/5, 2/5], ![0, -1/6, 1/6, 0, -1/3, 1/3, -1/6, 1/6], ![0, 1/6, -1/6, 0, -1/6, 1/6, -1/3, 1/3], ![-1/4, -1/4, -1/4, 3/4, 0, 0, 0, 0], ![-1/5, 4/15, -1/15, 0, -4/15, 1/15, 4/15, -1/15], ![-1/5, -1/15, 4/15, 0, 1/15, -4/15, -1/15, 4/15]]
  let U : Matrix family3135 (Fin 8) ℚ := fun i j => X (family3135Index i) j
  let V : Matrix (Fin 8) family3135 ℚ := fun i j => Y i (family3135Index j)
  have spectrum := certified_spectrum family3135 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family3255 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 19, 13, 21, 25, 14, 22] : List ℕ)

private def family3255Index (i : family3255) : Fin 8 :=
  ⟨([7, 11, 19, 13, 21, 25, 14, 22] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family3255Spectrum :
    List.ofFn (gram_psd family3255).1.eigenvalues₀ = ([5, 5, 5, 5, 3, 1, 0, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![5, 5, 5, 5, 3, 1, 0, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![1, -1, 0, 1, 0, 0, -1, -1], ![1, 0, -1, 0, 1/2, 1/2, 1, 0], ![1, 0, 0, 0, -1/2, -1/2, 0, 1], ![0, 1, -1, 0, -1/2, 1/2, -1, 0], ![0, 1, 0, 0, 1/2, -1/2, 0, -1], ![0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 1, -1, 0, 1, 0], ![0, 0, 0, 1, 1, 0, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![1/5, 11/40, 21/40, -1/40, 9/40, 1/4, -1/10, -1/10], ![-1/5, -1/40, 9/40, 11/40, 21/40, 1/4, 1/10, 1/10], ![0, -1/4, 1/4, -1/4, 1/4, 1/2, 0, 0], ![1/5, -1/10, -1/10, 1/10, 1/10, 0, 2/5, 2/5], ![0, 1/6, -1/6, -1/6, 1/6, 0, -1/3, 1/3], ![0, 1/4, -1/4, 1/4, -1/4, 1/2, 0, 0], ![-1/5, 4/15, -1/15, -4/15, 1/15, 0, 4/15, -1/15], ![-1/5, -1/15, 4/15, 1/15, -4/15, 0, -1/15, 4/15]]
  let U : Matrix family3255 (Fin 8) ℚ := fun i j => X (family3255Index i) j
  let V : Matrix (Fin 8) family3255 ℚ := fun i j => Y i (family3255Index j)
  have spectrum := certified_spectrum family3255 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]

private def family11443 : Finset (KSub 6 3) :=
  Finset.univ.filter fun t => facetCode t ∈ ([7, 11, 13, 21, 25, 14, 22, 26] : List ℕ)

private def family11443Index (i : family11443) : Fin 8 :=
  ⟨([7, 11, 13, 21, 25, 14, 22, 26] : List ℕ).idxOf (facetCode i.val) % 8, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 10000 in
private lemma family11443Spectrum :
    List.ofFn (gram_psd family11443).1.eigenvalues₀ = ([5, 5, 5, 5, 2, 2, 0, 0] : List ℝ) := by
  let d : Fin 8 → ℚ := ![5, 5, 5, 5, 2, 2, 0, 0]
  let X : Matrix (Fin 8) (Fin 8) ℚ := ![![-1, 0, 1, 0, -1/2, -1/2, -1, 1], ![0, -1, 0, 1, -1/2, -1/2, 1, -1], ![1, -1, 0, 0, -1/2, 1/2, -1, 0], ![1, 0, 0, 0, 0, -1, 0, 1], ![0, 1, 0, 0, -1, 0, 0, -1], ![0, 0, 1, -1, -1/2, 1/2, 1, 0], ![0, 0, 1, 0, 1, 0, 0, -1], ![0, 0, 0, 1, 0, 1, 0, 1]]
  let Y : Matrix (Fin 8) (Fin 8) ℚ := ![![-4/15, -1/15, 4/15, 7/15, 1/5, 1/15, 1/5, 2/15], ![-1/15, -4/15, -4/15, 1/5, 7/15, -1/15, 2/15, 1/5], ![4/15, 1/15, 1/15, 1/5, 2/15, 4/15, 7/15, 1/5], ![1/15, 4/15, -1/15, 2/15, 1/5, -4/15, 1/5, 7/15], ![-1/6, -1/6, -1/6, 0, -1/3, -1/6, 1/3, 0], ![-1/6, -1/6, 1/6, -1/3, 0, 1/6, 0, 1/3], ![-1/5, 1/5, -3/10, 1/10, -1/10, 3/10, -1/10, 1/10], ![1/10, -1/10, -1/10, 1/5, -1/5, 1/10, -1/5, 1/5]]
  let U : Matrix family11443 (Fin 8) ℚ := fun i j => X (family11443Index i) j
  let V : Matrix (Fin 8) family11443 ℚ := fun i j => Y i (family11443Index j)
  have spectrum := certified_spectrum family11443 d U V (by decide)
    (show ∀ i j : Fin 8, i ≤ j → d j ≤ d i by decide)
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.one_apply]; decide +kernel))
    (Matrix.ext (by simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply]; decide +kernel))
  rw [spectrum]
  norm_num [List.ofFn_succ, d, Fin.succ]
namespace Census

-- Truth tables packed into words. Each position is a separate assignment.
private def width : ℕ → ℕ
  | 0 => 1
  | n+1 => width n + width n

private def planes : (n : ℕ) → List (BitVec (width n))
  | 0 => []
  | n+1 => (planes n).map (fun v => v ++ v) ++ [BitVec.allOnes (width n) ++ 0#(width n)]

private def readBits {w : ℕ} (i : Fin w) (v : List (BitVec w)) : List Bool :=
  v.map (·.getLsbD i.val)

private lemma assignments (l : List Bool) (n : ℕ) (hn : l.length = n) : ∃ i : Fin (width n), readBits i (planes n) = l := by
  induction l using List.reverseRecOn generalizing n with
  | nil => subst n; exact ⟨⟨0,by decide⟩,rfl⟩
  | append_singleton l b ih =>
    obtain ⟨i,hi⟩ := ih l.length rfl
    let w := width l.length
    have lt : i.val < w := i.isLt
    simp only [List.length_append,List.length_singleton] at hn
    subst n
    rw [planes]
    cases b with
    | false =>
      refine ⟨⟨i.val,show i.val < w+w by omega⟩,?_⟩
      change List.map (fun x : BitVec (w+w) => x.getLsbD i.val) _ = _
      simpa only [readBits,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,BitVec.getLsbD_append,
        if_pos i.isLt,BitVec.getLsbD_zero,List.append_cancel_right_eq] using hi
    | true =>
      have sum : ¬ w+i.val < width l.length := by dsimp [w]; omega
      refine ⟨⟨w+i.val,show w+i.val < w+w by omega⟩,?_⟩
      change List.map (fun x : BitVec (w+w) => x.getLsbD (w+i.val)) _ = _
      simpa only [readBits,List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,BitVec.getLsbD_append,
        if_neg sum,show w+i.val - width l.length = i.val by dsimp [w]; omega,BitVec.getLsbD_allOnes,decide_eq_true i.isLt,List.append_cancel_right_eq] using hi

private def value : List Bool → ℕ
  | [] => 0
  | b::bs => b.toNat + 2 * value bs

-- A ripple carry adds a single membership flag. A zero carry terminates early.
private def increment {w : ℕ} (c : BitVec w) : List (BitVec w) → List (BitVec w)
  | [] => [c]
  | b::bs => (b ^^^ c) :: (if b &&& c = 0 then bs else increment (b &&& c) bs)

private lemma increment_at {w : ℕ} (i : Fin w) (c : BitVec w) (xs : List (BitVec w)) :
    value (readBits i (increment c xs)) = (c.getLsbD i.val).toNat + value (readBits i xs) := by
  induction xs generalizing c with
  | nil => simp [increment,readBits,value]
  | cons b bs ih =>
    simp only [increment,readBits,List.map_cons,value,BitVec.getLsbD_xor]
    split
    next he =>
      have z := congrArg (fun v : BitVec w => v.getLsbD i.val) he
      simp only [BitVec.getLsbD_and] at z
      rw [show (0 : BitVec w).getLsbD i.val = false by simp] at z
      cases hb : b.getLsbD i.val <;> cases hc : c.getLsbD i.val <;> rw [hb,hc] at z <;> simp_all
    next _ =>
      change _ + 2*value (readBits i (increment (b &&& c) bs)) = _
      rw [ih]
      simp only [BitVec.getLsbD_and]
      cases b.getLsbD i.val <;> cases c.getLsbD i.val <;> simp [readBits]; omega

private def countBits {w : ℕ} : List (BitVec w) → List (BitVec w)
  | [] => []
  | v::vs => increment v (countBits vs)

private lemma count_at {w : ℕ} (i : Fin w) (vs : List (BitVec w)) :
    value (readBits i (countBits vs)) = ((readBits i vs).map Bool.toNat).sum := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [countBits,increment_at,ih]; rfl

-- Encode the natural number n as constant bit planes, least significant first.
private def constantBits (w len n : ℕ) : List (BitVec w) :=
  (List.range len).map fun j => if n.testBit j then BitVec.allOnes w else 0

-- Compare two binary numbers, treating absent high bits as zeros.
private def compareBits {w : ℕ} : List (BitVec w) → List (BitVec w) → BitVec w × BitVec w
  | [], [] => (BitVec.allOnes w, 0)
  | a::as, [] =>
    ((~~~a) &&& (compareBits as []).1, (compareBits as []).2)
  | [], b::bs =>
    ((~~~b) &&& (compareBits [] bs).1, (compareBits [] bs).2 ||| (b &&& (compareBits [] bs).1))
  | a::as, b::bs =>
    ((~~~(a ^^^ b)) &&& (compareBits as bs).1, (compareBits as bs).2 ||| ((~~~a) &&& b &&& (compareBits as bs).1))
termination_by xs ys => xs.length + ys.length

private lemma compare_at {w : ℕ} (i : Fin w) (xs ys : List (BitVec w)) :
    let r := compareBits xs ys
    (r.1.getLsbD i.val = decide (value (readBits i xs) = value (readBits i ys))) ∧
    (r.2.getLsbD i.val = decide (value (readBits i xs) < value (readBits i ys))) := by
  induction xs,ys using compareBits.induct (w := w) with
  | case1 => simp [compareBits,i.isLt,readBits,value]
  | case2 a as ih =>
    simp only [compareBits,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and,ih.1,ih.2,
      readBits,List.map_cons,List.map_nil,value]
    cases a.getLsbD i.val <;> simp
  | case3 b bs ih =>
    simp only [compareBits,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_or,i.isLt,decide_true,Bool.true_and,ih.1,ih.2,
      readBits,List.map_cons,List.map_nil,value]
    cases b.getLsbD i.val <;> simp <;> omega
  | case4 a as b bs ih =>
    simp only [compareBits,BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_xor,
      BitVec.getLsbD_or,i.isLt,decide_true,Bool.true_and,ih.1,ih.2,readBits,List.map_cons,value]
    cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> simp <;> try omega
    all_goals rw [← Bool.decide_or,decide_eq_decide]; omega

private def literal (w n : ℕ) := n.bits.map fun b => if b then BitVec.allOnes w else 0

private lemma value_bits (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih =>
    rw [Nat.bits_append_bit n b h,value,ih]
    cases b <;> simp [Nat.bit]; omega

private lemma literal_at {w : ℕ} (i : Fin w) (n : ℕ) : value (readBits i (literal w n)) = n := by
  have f (b : Bool) : (if b then BitVec.allOnes w else (0 : BitVec w)).getLsbD i.val = b := by
    cases b <;> simp [i.isLt]
  simpa only [readBits,literal,List.map_map,Function.comp_def,f,List.map_id_fun',id_eq] using value_bits n

private def edgeWords {w : ℕ} (v : Fin 20 → BitVec w) :=
  (List.ofFn fun i : Fin 20 => List.ofFn fun j : Fin 20 =>
    if ((sixFace i).val \ (sixFace j).val).card = 1 then v i &&& v j else 0).flatten

private def obstacle (m d : ℕ) : Prop :=
  (m=6 ∧ 24<d) ∨ (m=7 ∧ 28<d) ∨ (m=8 ∧ 34<d) ∨ (m=9 ∧ 54<d)

private def denseWord {w : ℕ} (v : Fin 20 → BitVec w) : BitVec w :=
  let m := countBits (List.ofFn v)
  let d := countBits (edgeWords v)
  let test x y := (compareBits m (literal w x)).1 &&& (compareBits (literal w y) d).2
  test 6 24 ||| test 7 28 ||| test 8 34 ||| test 9 54

private def options {w : ℕ} (v : Fin 20 → BitVec w) : List (BitVec w) :=
  (exceptions.map fun n => (compareBits (List.ofFn v) (literal w n)).1) ++
  (List.ofFn fun p : Fin 8 => (compareBits (List.ofFn fun j => v (invFaces p j)) (List.ofFn v)).2)

private def someWord {w : ℕ} (l : List (BitVec w)) : BitVec w := l.foldr (· ||| ·) 0
private lemma some_at {w : ℕ} (i : Fin w) (l : List (BitVec w)) :
    (someWord l).getLsbD i.val = true ↔ ∃ v ∈ l, v.getLsbD i.val = true := by
  induction l with
  | nil => simp [someWord]
  | cons b bs ih => simp [someWord] at ih ⊢; rw [ih]

private def allInputs (j : Fin 20) : BitVec (width 20) := (planes 20)[j.val]!

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
private lemma six_truth_table : denseWord allInputs &&& ~~~(someWord (options allInputs)) = 0 := by
  decide +kernel

private def flags (F : Finset (KSub 6 3)) (j : Fin 20) : Bool := decide (sixFace j ∈ F)
private def code (F : Finset (KSub 6 3)) := value (List.ofFn (flags F))

private lemma listSum {d : ℕ} (f : Fin d → ℕ) : (List.ofFn f).sum = ∑ i, f i := by
  induction d with
  | zero => simp
  | succ d ih => rw [List.ofFn_succ,List.sum_cons,Fin.sum_univ_succ,ih]

private lemma read_count {w : ℕ} (i : Fin w) (v : Fin 20 → BitVec w) (F : Finset (KSub 6 3))
    (evalBits : ∀ j, (v j).getLsbD i.val = flags F j) :
    value (readBits i (countBits (List.ofFn v))) = F.card := by
  rw [count_at]
  simp only [readBits,List.map_ofFn,Function.comp_def,evalBits,listSum]
  change (∑ j : Fin 20, (decide (sixEnum j ∈ F)).toNat) = F.card
  rw [sixEnum.sum_comp (fun t => (decide (t ∈ F)).toNat)]
  simp [Bool.toNat,Bool.cond_decide]

private lemma read_pairs {w : ℕ} (i : Fin w) (v : Fin 20 → BitVec w) (F : Finset (KSub 6 3))
    (evalBits : ∀ j, (v j).getLsbD i.val = flags F j) :
    value (readBits i (countBits (edgeWords v))) = twiceRidgePairs F := by
  rw [count_at,← adjacency_sum]
  have bit (j l : Fin 20) : ((if ((sixFace j).val \ (sixFace l).val).card=1 then
      v j &&& v l else 0).getLsbD i.val).toNat = if sixFace j ∈ F ∧ sixFace l ∈ F ∧
      ((sixFace j).val \ (sixFace l).val).card=1 then 1 else 0 := by
    by_cases he : ((sixFace j).val \ (sixFace l).val).card=1 <;>
      simp only [he,ite_true,ite_false,BitVec.getLsbD_and,evalBits,flags] <;>
      split_ifs <;> simp_all
  simp only [readBits,edgeWords,List.map_flatten,List.map_ofFn,Function.comp_def,
    List.sum_flatten,bit,listSum]
  let g (s t : KSub 6 3) : ℕ := if s ∈ F ∧ t ∈ F ∧ (s.val \ t.val).card=1 then 1 else 0
  change (∑ j, ∑ l, g (sixEnum j) (sixEnum l)) = _
  simp_rw [sixEnum.sum_comp]
  rw [sixEnum.sum_comp (fun t => ∑ j, g t j)]
  have row (s : KSub 6 3) : ∑ t, g s t = if s ∈ F then (neighbors F s).card else 0 := by
    by_cases h : s ∈ F
    · simp [g,h,neighbors]
      congr 1
      ext t
      simp
    · simp [g,h]
  simp_rw [row]
  simp

private lemma find_assignment (F : Finset (KSub 6 3)) :
    ∃ i : Fin (width 20), ∀ j, (allInputs j).getLsbD i.val = flags F j := by
  obtain ⟨i,hi⟩ := assignments (List.ofFn (flags F)) 20 (by simp)
  refine ⟨i,fun j => ?_⟩
  have len : (planes 20).length = 20 := by decide +kernel
  have found := congrArg (fun l : List Bool => l[j.val]?) hi
  have hj : j.val < (planes 20).length := len.symm ▸ j.isLt
  simp only [readBits,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,
    List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.some.injEq] at found
  simpa only [allInputs,getElem!_pos (planes 20) j.val hj] using found

private lemma move_code (F : Finset (KSub 6 3)) (p : Fin 8) :
    code (F.map (moveFaces p).toEmbedding) = value (List.ofFn (fun j => flags F (invFaces p j))) := by
  unfold code
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold flags
  rw [decide_eq_decide]
  change sixEnum i ∈ F.map (moveFaces p).toEmbedding ↔ sixEnum ((moveEquiv p).symm i) ∈ F
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x,hx,he⟩
    have h := congrArg (moveFaces p).symm he
    have hx' : x = sixEnum ((moveEquiv p).symm i) := by simpa [moveFaces] using h
    exact hx' ▸ hx
  · intro h
    refine ⟨_,h,?_⟩
    simp [moveFaces]

set_option maxHeartbeats 1500000 in
private lemma six_alternatives (F : Finset (KSub 6 3)) (bad : obstacle F.card (twiceRidgePairs F)) :
    code F ∈ exceptions ∨ ∃ p : Fin 8, code (F.map (moveFaces p).toEmbedding) < code F := by
  obtain ⟨i,hi⟩ := find_assignment F
  have dense : (denseWord allInputs).getLsbD i.val = true := by
    simpa only [obstacle,or_assoc,denseWord,BitVec.getLsbD_or,BitVec.getLsbD_and,(compare_at ..).1,(compare_at ..).2,
      read_count i _ F hi,read_pairs i _ F hi,literal_at,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] using bad
  have cannot := congrArg (fun x : BitVec (width 20) => x.getLsbD i.val) six_truth_table
  have yes : (someWord (options allInputs)).getLsbD i.val = true := by
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_not, i.isLt, decide_true,Bool.true_and,dense,
      show (0 : BitVec (width 20)).getLsbD i.val = false by simp,Bool.not_eq_false'] using cannot
  obtain ⟨v,hv,hy⟩ := (some_at i _).mp yes
  rcases List.mem_append.mp hv with hc|hp
  · obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hc
    have eqn := (compare_at i (List.ofFn allInputs) (literal _ n)).1
    rw [eqn,literal_at,decide_eq_true_eq] at hy
    have eq : code F = n := by simpa only [readBits,List.map_ofFn,Function.comp_def,hi,code] using hy
    exact Or.inl (eq ▸ hn)
  · obtain ⟨p,rfl⟩ := List.mem_ofFn.mp hp
    refine Or.inr ⟨p,?_⟩
    have eqn := (compare_at i (List.ofFn fun j => allInputs (invFaces p j)) (List.ofFn allInputs)).2
    rw [eqn,decide_eq_true_eq] at hy
    rw [move_code]
    simpa only [code,readBits,List.map_ofFn,Function.comp_def,hi] using hy

private lemma value_injective {a b : List Bool} (len : a.length=b.length) (eq : value a=value b) : a=b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      simp only [List.length_cons,Nat.succ_inj] at len
      change x.toNat + 2*value xs = y.toNat + 2*value ys at eq
      cases x <;> cases y <;> simp at eq ⊢ <;> first | exact ih len (by omega) | omega

private lemma code_inj : Function.Injective code := by
  intro F G h
  have eq := value_injective (a := List.ofFn (flags F)) (b := List.ofFn (flags G)) (by simp) h
  have point := List.ofFn_inj.mp eq
  ext t
  obtain ⟨j,rfl⟩ := sixEnum.surjective t
  exact decide_eq_decide.mp (congrFun point j)

private lemma hard_sums (F : Finset (KSub 6 3)) (hard : code F ∈ exceptions) (k : ℕ) (hk : k=3 ∨ k=4) :
    sumTopEigs F k ≤ F.card + 2*(k : ℝ) + (k.choose 2 : ℝ) := by
  simp only [exceptions,List.mem_cons,List.not_mem_nil,or_false] at hard
  rcases hard with h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : F = family127 := code_inj (h.trans (show code family127 = 127 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family127Spectrum,show family127.card = 7 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family191 := code_inj (h.trans (show code family191 = 191 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family191Spectrum,show family191.card = 7 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family255 := code_inj (h.trans (show code family255 = 255 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family255Spectrum,show family255.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family495 := code_inj (h.trans (show code family495 = 495 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family495Spectrum,show family495.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family1151 := code_inj (h.trans (show code family1151 = 1151 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family1151Spectrum,show family1151.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family1207 := code_inj (h.trans (show code family1207 = 1207 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family1207Spectrum,show family1207.card = 7 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family1215 := code_inj (h.trans (show code family1215 = 1215 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family1215Spectrum,show family1215.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family1719 := code_inj (h.trans (show code family1719 = 1719 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family1719Spectrum,show family1719.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family3127 := code_inj (h.trans (show code family3127 = 3127 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family3127Spectrum,show family3127.card = 7 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family3135 := code_inj (h.trans (show code family3135 = 3135 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family3135Spectrum,show family3135.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family3255 := code_inj (h.trans (show code family3255 = 3255 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family3255Spectrum,show family3255.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]
  · have eq : F = family11443 := code_inj (h.trans (show code family11443 = 11443 by decide +kernel).symm)
    subst F
    rcases hk with rfl|rfl <;> rw [top_of_spectrum family11443Spectrum,show family11443.card = 8 by decide +kernel] <;>
      norm_num [Nat.choose,Fin.sum_univ_succ,entry,Fin.succ]


set_option maxHeartbeats 1000000 in
private lemma six_canonical (F : Finset (KSub 6 3)) (k : ℕ) (hk : k=3 ∨ k=4)
    ( hmin : ∀ G : Finset (KSub 6 3), code G < code F →
      sumTopEigs G k ≤ G.card + 2*(k : ℝ) + (k.choose 2 : ℝ)) :
    sumTopEigs F k ≤ F.card + 2*(k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases bad : obstacle F.card (twiceRidgePairs F)
  · rcases six_alternatives F bad with hard | ⟨p,lower⟩
    · exact hard_sums F hard k hk
    · simpa only [move_sums,Finset.card_map] using hmin _ lower
  have cap := sum_support_cap F Finset.univ (fun t => Finset.subset_univ t.val.val) k
  simp only [Finset.card_univ,Fintype.card_fin] at cap
  rcases hk with rfl|rfl
  · by_cases small : F.card ≤ 5
    · norm_num [Nat.choose] at *; linarith [third_small F small]
    by_cases big : 9 ≤ F.card
    · have hb : (9 : ℝ) ≤ F.card := by exact_mod_cast big
      norm_num [Nat.choose] at cap ⊢; linarith
    have moment := lew_ridge_moment_criterion F 3
    generalize hm : F.card = m at *
    have range : 6 ≤ m := by omega
    have endRange : m ≤ 8 := by omega
    interval_cases m <;> norm_num [Nat.choose,obstacle] at bad moment ⊢ <;> apply moment <;> exact_mod_cast (by omega)
  · by_cases small : F.card ≤ 7
    · exact small_card_high F 4 (by decide) small
    by_cases big : 10 ≤ F.card
    · have hb : (10 : ℝ) ≤ F.card := by exact_mod_cast big
      norm_num [Nat.choose] at cap ⊢; linarith
    have moment := lew_ridge_moment_criterion F 4
    generalize hm : F.card = m at *
    have range : 8 ≤ m := by omega
    have endRange : m ≤ 9 := by omega
    interval_cases m <;> norm_num [Nat.choose,obstacle] at bad moment ⊢ <;> apply moment <;> exact_mod_cast (by omega)

private lemma six_fixed (F : Finset (KSub 6 3)) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 2*(k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases low : k ≤ 2
  · exact triangle_low_indices F k hk low
  by_cases mid : k=3 ∨ k=4
  · exact (measure code).wf.induction F (fun G ih => six_canonical G k mid ih)
  by_cases small : F.card ≤ 2*k-1
  · exact small_card_high F k (by omega) small
  have hm : 2*(k : ℝ) ≤ F.card := by exact_mod_cast (by omega : 2*k ≤ F.card)
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast (by omega : 5 ≤ k)
  have cap := sum_support_cap F Finset.univ (fun t => Finset.subset_univ t.val.val) k
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] at cap
  nlinarith [choose_two k,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sub_nonneg.mpr hk')]

end Census

/-- All positive indices for at most six supporting vertices, in any ambient simplex. -/
theorem lew_six_vertices_all_indices {n : ℕ} (F : Finset (KSub n 3))
    (hv : (F.biUnion Subtype.val).card ≤ 6) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 2 * (k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases h : (F.biUnion Subtype.val).card ≤ 5
  · exact lew_five_vertices_all_indices F h k hk
  obtain ⟨G,size,sums⟩ := compress_family F (F.biUnion Subtype.val) (by omega : _ = 6)
    (fun t ht x hx => Finset.mem_biUnion.mpr ⟨t,ht,hx⟩)
  simpa only [sums,size] using (show sumTopEigs G k ≤ F.card + 2*(k : ℝ) + (k.choose 2 : ℝ) by
    simpa only [size] using Census.six_fixed G k hk)

private def baseEmb (h n : ℕ) : Fin n ↪ Fin (h+n) :=
  ⟨Fin.natAdd h, fun _ _ e => Fin.ext (by have hh := congrArg Fin.val e; simp at hh; exact hh)⟩

private def tip {h n : ℕ} (a : Fin h) : Fin (h+n) := Fin.castAdd n a
private def liftSet {n : ℕ} (h : ℕ) (t : Finset (Fin n)) := t.map (baseEmb h n)
private def page {n h : ℕ} (a : Fin h) (t : Finset (Fin n)) :=
  insert (tip (n := n) a) (liftSet h t)

private lemma tip_lt {n h : ℕ} (a : Fin h) (x : Fin n) : tip a < baseEmb h n x := by
  change a.val < h+x.val
  omega

private lemma tip_ne {n h : ℕ} (a : Fin h) (x : Fin n) : tip a ≠ baseEmb h n x :=
  (tip_lt a x).ne

private lemma tip_inj {n h : ℕ} {a b : Fin h} : tip (n := n) a = tip b ↔ a = b := by
  exact ⟨fun e => Fin.ext (congrArg (Fin.val : Fin (h+n) → ℕ) e), congrArg _⟩

private lemma tip_absent {n h : ℕ} (a : Fin h) (s : Finset (Fin n)) :
    tip (n := n) a ∉ liftSet h s := by
  rintro hh
  obtain ⟨x,_,hx⟩ := Finset.mem_map.mp hh
  exact tip_ne a x hx.symm

private lemma page_eq {n h : ℕ} (a b : Fin h) (s t : Finset (Fin n)) :
    page a s = page b t ↔ a = b ∧ s = t := by
  constructor
  · intro he
    have mem : tip (n := n) a ∈ page b t := he ▸ Finset.mem_insert_self ..
    have hab := tip_inj.mp ((Finset.mem_insert.mp mem).resolve_right (tip_absent a t))
    subst b
    have := congrArg (Finset.erase · (tip (n := n) a)) he
    simp only [page,Finset.erase_insert_eq_erase,Finset.erase_eq_of_notMem (tip_absent a _)] at this
    exact ⟨rfl,Finset.map_injective (baseEmb h n) this⟩
  · rintro ⟨rfl,rfl⟩; rfl

private lemma lift_ne_page {n h : ℕ} (s : Finset (Fin n)) (a : Fin h) (t : Finset (Fin n)) :
    liftSet h s ≠ page a t := fun he => tip_absent a s (he ▸ Finset.mem_insert_self ..)

private lemma page_pos_tip {n h : ℕ} (a : Fin h) (s : Finset (Fin n)) :
    posIn (page a s) (tip a) = 0 := by
  simp [posIn,page,liftSet]
  exact fun x _ => (tip_lt a x).le

private lemma page_pos_base {n h : ℕ} (a : Fin h) (s : Finset (Fin n)) (v : Fin n) :
    posIn (page a s) (baseEmb h n v) = posIn s v + 1 := by
  have hlt (x y : Fin n) : baseEmb h n x < baseEmb h n y ↔ x < y := by
    change h+x.val < h+y.val ↔ x.val < y.val
    omega
  simp [posIn,page,Finset.filter_insert,tip_lt,liftSet,Finset.filter_map,hlt]
  change (insert (tip a) (liftSet h (s.filter (· < v)))).card = _
  rw [Finset.card_insert_of_notMem (tip_absent a _), liftSet, Finset.card_map]

private lemma page_erase_base {n h : ℕ} (a : Fin h) (s : Finset (Fin n)) (v : Fin n) :
    (page a s).erase (baseEmb h n v) = page a (s.erase v) := by
  simp [page,Finset.erase_insert_of_ne (tip_ne a v),liftSet]

private lemma page_erase_tip {n h : ℕ} (a : Fin h) (s : Finset (Fin n)) :
    (page a s).erase (tip a) = liftSet h s := by
  simp [page,Finset.erase_eq_of_notMem (tip_absent a s)]

private lemma page_kernel {n h : ℕ} (a b : Fin h) (s t : Finset (Fin n)) :
    deletionGram (page a s) (page b t) =
    (if a=b then deletionGram s t else 0) + (if s=t then 1 else 0) := by
  have sumPage {α : Type} [AddCommMonoid α] (c : Fin h) (f : Fin (h+n) → α) (u : Finset (Fin n)) :
      ∑ v ∈ page c u, f v = f (tip c) + ∑ v ∈ u, f (baseEmb h n v) := by
    rw [page,Finset.sum_insert (tip_absent c u),liftSet,Finset.sum_map]
  unfold deletionGram
  simp_rw [sumPage, page_erase_tip,page_erase_base,page_pos_tip,page_pos_base]
  have ne (c : Fin h) (u v : Finset (Fin n)) : page c u ≠ liftSet h v := (lift_ne_page v c u).symm
  have leq (u v : Finset (Fin n)) : liftSet h u = liftSet h v ↔ u = v := Finset.map_inj
  simp only [leq,pow_zero,mul_one,one_mul]
  by_cases hab : a = b <;> simp [hab, page_eq,lift_ne_page,ne,pow_succ,add_comm]

private def pageEmb {n r h : ℕ} : (Fin h × KSub n (r+1)) ↪ KSub (h+n) (r+1+1) where
  toFun x := ⟨page x.1 x.2.val, by
    rw [page,Finset.card_insert_of_notMem (tip_absent x.1 x.2.val),liftSet,Finset.card_map,x.2.property]⟩
  inj' := by
    rintro ⟨a,s⟩ ⟨b,t⟩ he
    obtain ⟨rfl,hh⟩ := (page_eq a b s.val t.val).mp (congrArg Subtype.val he)
    exact Prod.ext rfl (Subtype.ext hh)

/-- Attach each of the first h vertices separately to each shifted base facet. -/
def multiSusp {n r : ℕ} (h : ℕ) (G : Finset (KSub n (r+1))) :
    Finset (KSub (h+n) (r+1+1)) := (Finset.univ ×ˢ G).map pageEmb

private noncomputable def pagesEquiv {n r h : ℕ} (G : Finset (KSub n (r+1))) :
    (Fin h × G) ≃ multiSusp h G where
  toFun x := ⟨pageEmb (x.1,x.2.val), Finset.mem_map.mpr ⟨_, by simp, rfl⟩⟩
  invFun x := ((Finset.mem_map.mp x.property).choose.1,
    ⟨_, (Finset.mem_product.mp (Finset.mem_map.mp x.property).choose_spec.1).2⟩)
  left_inv x := by
    let y : multiSusp h G := ⟨pageEmb (x.1,x.2.val), Finset.mem_map.mpr ⟨_,by simp,rfl⟩⟩
    have eq := pageEmb.injective (Finset.mem_map.mp y.property).choose_spec.2
    exact Prod.ext (congrArg (Prod.fst : Fin h × KSub n (r+1) → Fin h) eq) (Subtype.ext (congrArg (Prod.snd : Fin h × KSub n (r+1) → KSub n (r+1)) eq))
  right_inv x := Subtype.ext (Finset.mem_map.mp x.property).choose_spec.2


private lemma choose_add_two (p q : ℕ) : ((p+q).choose 2 : ℝ) =
    (p.choose 2 : ℝ) + (q.choose 2 : ℝ) + (p : ℝ)*q := by
  have eq := choose_two (p+q)
  push_cast at eq
  nlinarith only [choose_two p,choose_two q,eq]

/-- Each additional ordinary copy pays for one unit of the shift on each of the
selected modes of the distinguished copy. -/
private lemma ordinary_copies {ι : Type} [DecidableEq ι] (s p r : ℕ)
    (hp : p ≤ s) (q : ι → ℕ) (z : ι → ℝ) (T : Finset ι)
    (hz : ∀ i ∈ T, z i ≤ (if q i = 0 then 0 else (s : ℝ)) +
      r * (q i : ℝ) + ((q i).choose 2 : ℝ)) :
    (∑ i ∈ T, z i) + T.card * (p : ℝ) + (p.choose 2 : ℝ) ≤
      T.card * (s : ℝ) + (r+1 : ℝ) * (∑ i ∈ T, (q i : ℝ)) +
      ((p + ∑ i ∈ T, q i).choose 2 : ℝ) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have ih' := ih (fun j hj => hz j (Finset.mem_insert_of_mem hj))
    have hx := hz i (Finset.mem_insert_self ..)
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [show p+(q i+∑ j ∈ T,q j) = (p+∑ j ∈ T,q j)+q i by omega, choose_add_two]
    push_cast
    by_cases h : q i = 0
    · simp [h] at hx ⊢
      have hps : (p : ℝ) ≤ s := by exact_mod_cast hp
      linarith
    · rw [if_neg h] at hx
      have hq : (1 : ℝ) ≤ q i := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)
      nlinarith only [hx, ih', Nat.cast_nonneg (α := ℝ) (q i),
        mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hq),
        mul_nonneg (Finset.sum_nonneg (s := T) (fun j _ => Nat.cast_nonneg (α := ℝ) (q j)))
          (Nat.cast_nonneg (α := ℝ) (q i))]

private lemma embedding_position {m n : ℕ} (e : Fin m ↪o Fin n) (i : Fin m) : i.val ≤ (e i).val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hh : (e i.castSucc).val < (e i.succ).val := e.strictMono Fin.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hh)

private lemma subset_eigen_sum {n r : ℕ} (F : Finset (KSub n (r+1)))
    (S : Finset (Fin (Fintype.card F))) :
    ∑ i ∈ S, (gram_psd F).1.eigenvalues₀ i ≤ sumTopEigs F S.card := by
  classical
  let a := (gram_psd F).1.eigenvalues₀
  let e := S.orderEmbOfFin rfl
  have mono := embedding_position e
  have hc : S.card ≤ Fintype.card F := by simpa using S.card_le_univ
  change ∑ i ∈ S, a i ≤ _
  rw [← S.map_orderEmbOfFin_univ rfl,Finset.sum_map]
  conv_rhs => rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  unfold sumTopEigs
  simp_rw [← entry_eq,gram_entry,entry_eq]
  apply Finset.sum_le_sum
  intro i _
  rw [dif_pos (lt_of_lt_of_le i.isLt hc)]
  exact (gram_psd F).1.eigenvalues₀_antitone (mono i)

/-- Every selection of modes of the equal-link spectrum satisfies the Lew
bound, assuming the base inequalities up to the size of the selection. -/
theorem equal_link_mode_bound {n r h : ℕ} (G : Finset (KSub n (r+1)))
    (a : Fin h) (S : Fin h → Finset (Fin (Fintype.card G))) (k : ℕ)
    (slots : ∑ i, (S i).card = k)
    (base : ∀ j, 1 ≤ j → j ≤ k → sumTopEigs G j ≤ G.card + r*(j : ℝ) + (j.choose 2 : ℝ)) :
    (∑ i, ∑ j ∈ S i, (gram_psd G).1.eigenvalues₀ j) + h * ((S a).card : ℝ) ≤
      h * (G.card : ℝ) + ((r : ℝ)+1)*k + (k.choose 2 : ℝ) := by
  classical
  let q := fun i => (S i).card
  let z := fun i => ∑ j ∈ S i, (gram_psd G).1.eigenvalues₀ j
  let T := Finset.univ.erase a
  have qq (i) : q i ≤ k := by
    rw [← slots]; exact Finset.single_le_sum (fun j _ => Nat.zero_le (q j)) (Finset.mem_univ i)
  have hz (i) : z i ≤ (if q i = 0 then 0 else (G.card : ℝ)) + r*(q i : ℝ) +
      ((q i).choose 2 : ℝ) := by
    by_cases hq : q i = 0
    · have hs : S i = ∅ := Finset.card_eq_zero.mp hq
      simp [z, q, hs]
    · rw [if_neg hq]
      exact (subset_eigen_sum G (S i)).trans (base _ (Nat.one_le_iff_ne_zero.mpr hq) (qq i))
  have hp : q a ≤ G.card := by simpa [q] using (S a).card_le_univ
  have ord := ordinary_copies G.card (q a) r hp q z T (fun i _ => hz i)
  have ha := hz a
  have ha' : z a ≤ G.card + r*(q a : ℝ) + ((q a).choose 2 : ℝ) := by
    split at ha <;> linarith [Nat.cast_nonneg (α := ℝ) G.card]
  have splitq : q a + ∑ i ∈ T, q i = k := by
    rw [← slots]; exact Finset.add_sum_erase _ _ (Finset.mem_univ a)
  have splitr : (q a : ℝ) + ∑ i ∈ T, (q i : ℝ) = k := by exact_mod_cast splitq
  have card : T.card + 1 = h := by
    have hh := Finset.card_erase_add_one (Finset.mem_univ a)
    simpa [T] using hh
  have cardr : (T.card : ℝ) + 1 = h := by exact_mod_cast card
  rw [splitq] at ord
  change (∑ i, z i) + h * (q a : ℝ) ≤ _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  change z a + (∑ i ∈ T, z i) + h * (q a : ℝ) ≤ _
  rw [← cardr,← splitr]
  linarith only [ha',ord]


private def ones (h : ℕ) : Matrix (Fin h) (Fin h) ℝ := fun _ _ => 1
private def blockGram {ι : Type} [DecidableEq ι] (h : ℕ) (M : Matrix ι ι ℝ) :=
  ((1 : Matrix (Fin h) (Fin h) ℝ) ⊗ₖ M) + ((ones h) ⊗ₖ (1 : Matrix ι ι ℝ))

private lemma apex_basis {h : ℕ} (a : Fin h) :
    ∃ U V : Matrix (Fin h) (Fin h) ℝ, U*V=1 ∧ V*U=1 ∧
      ones h * U = U * diagonal (fun j => if j=a then (h : ℝ) else 0) := by
  let U : Matrix (Fin h) (Fin h) ℝ := fun i j => if j=a then 1 else
    (if i=j then 1 else 0) - (if i=a then 1 else 0)
  let V : Matrix (Fin h) (Fin h) ℝ := fun i j => if i=a then (h : ℝ)⁻¹ else
    (if i=j then 1 else 0) - (h : ℝ)⁻¹
  have hp : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt a.isLt))
  have col (j : Fin h) : ∑ i, U i j = if j=a then h else 0 := by
    by_cases hj : j=a <;> simp [U,hj,Finset.sum_sub_distrib]
  have vu : V*U = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i=a
    · simp [V,hi,← Finset.mul_sum,col,Matrix.one_apply,eq_comm,hp]
    · simp only [V,if_neg hi,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,col,ite_mul,
        one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      by_cases hj : j=a <;> simp [U,hj,hi,Matrix.one_apply,hp]
  refine ⟨U,V, mul_eq_one_comm.mp vu, vu, ?_⟩
  ext i j
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  simp only [ones,one_mul,col]
  by_cases hj : j=a <;> simp [U,hj]

private lemma modal_roots {ι : Type} [Fintype ι] [DecidableEq ι] {h : ℕ}
    (a : Fin h) (M : Matrix ι ι ℝ) (hm : M.IsHermitian) :
    (blockGram h M).charpoly.roots = Finset.univ.val.map
      (fun p : Fin h × ι => hm.eigenvalues p.2 + (if p.1=a then (h : ℝ) else 0)) := by
  classical
  obtain ⟨U,V,uv,vu,ju⟩ := apex_basis a
  let B : Matrix ι ι ℝ := hm.eigenvectorUnitary
  let C : Matrix ι ι ℝ := star B
  have bc : B*C=1 := Unitary.coe_mul_star_self hm.eigenvectorUnitary
  have cb : C*B=1 := Unitary.coe_star_mul_self hm.eigenvectorUnitary
  have mb : M*B = B*diagonal hm.eigenvalues := by
    conv_lhs => rw [hm.spectral_theorem,Unitary.conjStarAlgAut_apply]
    change (B*diagonal hm.eigenvalues*C)*B = _
    rw [Matrix.mul_assoc,cb,Matrix.mul_one]
  let S := U ⊗ₖ B
  let T := V ⊗ₖ C
  have st : S*T=1 := by rw [show S*T=(U*V) ⊗ₖ (B*C) from (mul_kronecker_mul ..).symm,uv,bc,one_kronecker_one]
  have ts : T*S=1 := by rw [show T*S=(V*U) ⊗ₖ (C*B) from (mul_kronecker_mul ..).symm,vu,cb,one_kronecker_one]
  let d := fun p : Fin h × ι => hm.eigenvalues p.2 + (if p.1=a then (h : ℝ) else 0)
  have dd : diagonal d = ((1 : Matrix (Fin h) (Fin h) ℝ) ⊗ₖ diagonal hm.eigenvalues) +
      (diagonal (fun i => if i=a then (h : ℝ) else 0) ⊗ₖ (1 : Matrix ι ι ℝ)) := by
    rw [← diagonal_one,← diagonal_one,diagonal_kronecker_diagonal,diagonal_kronecker_diagonal,← diagonal_add]
    simp only [one_mul,mul_one]
  have ds : blockGram h M * S = S * diagonal d := by
    dsimp only [S]
    rw [blockGram,dd,Matrix.add_mul,Matrix.mul_add]
    simp only [← mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,mb,ju]
  have fact : blockGram h M = S*(diagonal d*T) := by
    rw [← Matrix.mul_assoc,← ds,Matrix.mul_assoc,st,Matrix.mul_one]
  rw [fact, Matrix.charpoly_mul_comm,Matrix.mul_assoc,ts,Matrix.mul_one,Matrix.charpoly_diagonal]
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)


private lemma gram_modes {n r h : ℕ} (G : Finset (KSub n (r+1))) (a : Fin h) :
    (gram (multiSusp h G)).charpoly.roots = Finset.univ.val.map
      (fun p : Fin h × G => (gram_psd G).1.eigenvalues p.2 + if p.1=a then (h : ℝ) else 0) := by
  let e := pagesEquiv (h := h) G
  have repr : reindex e.symm e.symm (gram (multiSusp h G)) = blockGram h (gram G) := by
    ext ⟨b,s⟩ ⟨c,t⟩
    change kernel (pageEmb (b,s.val)) (pageEmb (c,t.val)) = _
    rw [kernel_deletions]
    change deletionGram (page b s.val.val) (page c t.val.val) = _
    rw [page_kernel]
    change _ = (1 : Matrix (Fin h) (Fin h) ℝ) b c * kernel s.val t.val +
      1 * (1 : Matrix G G ℝ) s t
    rw [kernel_deletions]
    have eq : s.val.val=t.val.val ↔ s=t := ⟨fun h => Subtype.ext (Subtype.ext h), fun h => h ▸ rfl⟩
    by_cases hbc : b=c <;> by_cases hst : s=t <;> simp [hbc,hst,eq,Matrix.one_apply]
  rw [← Matrix.charpoly_reindex e.symm (gram (multiSusp h G)),repr]
  exact modal_roots a _ (gram_psd G).1

private lemma matching_modes {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ)
    (eq : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : α ≃ β, ∀ i, g (e i) = f i := by
  classical
  have card (v : ℝ) : Fintype.card {i // f i = v} = Fintype.card {j // g j = v} := by
    have counts := congrArg (Multiset.count v) eq
    simpa [Multiset.count_map,← Finset.filter_val,Fintype.card_subtype,eq_comm (a := v)] using counts
  let family v := Fintype.equivOfCardEq (card v)
  exact ⟨Equiv.ofFiberEquiv family,Equiv.ofFiberEquiv_map family⟩

/-- An equal-link suspension inherits the base inequalities through index k. -/
theorem lew_equal_link_suspension {n r h : ℕ} (G : Finset (KSub n (r+1)))
    (hh : 1 ≤ h) (k : ℕ) (_hk : 1 ≤ k)
    (base : ∀ j, 1 ≤ j → j ≤ k → sumTopEigs G j ≤ G.card + r*(j : ℝ) + (j.choose 2 : ℝ)) :
    sumTopEigs (multiSusp h G) k ≤ (multiSusp h G).card + ((r : ℝ)+1)*k + (k.choose 2 : ℝ) := by
  classical
  let F := multiSusp h G
  have size : F.card = h*G.card := by simp [F,multiSusp]
  by_cases small : F.card ≤ k
  · rw [saturated F small]
    have hc : (F.card : ℝ) ≤ k := by exact_mod_cast small
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (r : ℝ)+1 by positivity),Nat.cast_nonneg (α := ℝ) (k.choose 2)]
  let a : Fin h := ⟨0,by omega⟩
  let f := (gram_psd F).1.eigenvalues₀
  let b := (gram_psd G).1.eigenvalues
  let g := fun p : Fin h × G => b p.2 + if p.1=a then (h : ℝ) else 0
  have eq : Finset.univ.val.map f = Finset.univ.val.map g := by
    exact (gram_psd F).1.roots_charpoly_eq_eigenvalues₀.symm.trans (gram_modes G a)
  obtain ⟨e,he⟩ := matching_modes f g eq
  let D := Finset.univ.filter (fun i : Fin (Fintype.card F) => i.val < k)
  let P := D.map e.toEmbedding
  let fiber (i : Fin h) := Finset.univ.filter (fun j : G => (i,j) ∈ P)
  let ord := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card G) ≃ G)
  let S (i : Fin h) := (fiber i).map ord.symm.toEmbedding
  have split (w : Fin h × G → ℝ) : ∑ p ∈ P, w p = ∑ i, ∑ j ∈ fiber i, w (i,j) := by
    calc _ = ∑ p : Fin h × G, if p ∈ P then w p else 0 := by simp
         _ = _ := by rw [Fintype.sum_prod_type]; simp [fiber,Finset.sum_filter]
  have cnt : ∑ i, (S i).card = k := by
    have count := split (fun _ => 1)
    have hc : D.card = k := initial_card (by simpa using (by omega : k ≤ F.card))
    simp [P,hc] at count
    simpa [S] using (show ∑ i, (fiber i).card = k by exact_mod_cast count.symm)
  have val : sumTopEigs F k = ∑ p ∈ P, g p := by
    rw [sum_gram,Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => (he i).symm)
  change sumTopEigs F k ≤ _
  rw [val,split]
  have sums : (∑ i, ∑ j ∈ fiber i, g (i,j)) =
      (∑ i, ∑ j ∈ S i, (gram_psd G).1.eigenvalues₀ j) + h*((S a).card : ℝ) := by
    simp [S,g,b,Matrix.IsHermitian.eigenvalues,ord,Finset.sum_add_distrib]
    rw [Finset.sum_eq_single a]
    · simp [mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  rw [sums]
  have bound := equal_link_mode_bound G a S k cnt base
  simpa [F,multiSusp] using bound


/-! ## Vertex links and the third-index density window -/

private def lowEdges {n : ℕ} (F : Finset (KSub n 3)) :=
  Finset.univ.filter (fun e : KSub n 2 => 0 < ridgeDegree F e ∧ ridgeDegree F e < 3)
private def lightAt {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n) :=
  (lowEdges F).filter (fun e => v ∈ e.val)
private def fullAt {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n) :=
  Finset.univ.filter (fun e : KSub n 2 => v ∈ e.val ∧ ridgeDegree F e = 3)
private def pencil {n : ℕ} (F : Finset (KSub n 3)) (e : KSub n 2) :=
  F.filter (fun t => e.val ⊆ t.val)

private lemma two_lines {α : Type} [DecidableEq α] {A B V : Finset α} (ha : A ⊆ V) (hb : B ⊆ V)
    (hab : (A ∩ B).card ≤ 1) : A.card+B.card ≤ V.card+1 := by
  have := Finset.card_union_add_card_inter A B
  have := Finset.card_le_card (Finset.union_subset ha hb)
  omega

private lemma three_lines {α : Type} [DecidableEq α] {A B C V : Finset α}
    (ha : A ⊆ V) (hb : B ⊆ V) (hc : C ⊆ V)
    (hab : (A ∩ B).card ≤ 1) (hac : (A ∩ C).card ≤ 1) (hbc : (B ∩ C).card ≤ 1) :
    A.card+B.card+C.card ≤ V.card+3 := by
  have both : ((A ∪ B) ∩ C).card ≤ 2 := by
    rw [Finset.union_inter_distrib_right]
    have := Finset.card_union_le (A∩C) (B∩C)
    omega
  have := Finset.card_union_add_card_inter A B
  have := Finset.card_union_add_card_inter (A ∪ B) C
  have := Finset.card_le_card (Finset.union_subset (Finset.union_subset ha hb) hc)
  omega

private lemma pencil_meet {n : ℕ} (F : Finset (KSub n 3)) {e f : KSub n 2} (ne : e≠f) :
    (pencil F e ∩ pencil F f).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro a b ha hb
  by_contra hab
  have uniq := (common_sup_sub_of_inter_card a b hab).2.1
  simp only [pencil,Finset.mem_inter,Finset.mem_filter] at ha hb
  exact ne (Subtype.ext ((uniq e ha.1.2 hb.1.2).trans (uniq f ha.2.2 hb.2.2).symm))

private lemma link_balance {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n) (cap : ∀ e, ridgeDegree F e ≤ 3) :
    let g := (through F v).card
    let l := (lightAt F v).card
    let s := (fullAt F v).card
    3*s+l ≤ 2*g ∧ 2*g ≤ 3*s+2*l := by
  let I := Finset.univ.filter (fun e : KSub n 2 => v ∈ e.val)
  have inc : ∑ e ∈ I, ridgeDegree F e = 2*(through F v).card := by
    simp only [ridgeDegree,Finset.card_filter]
    rw [Finset.sum_comm]
    have row (t : KSub n 3) : ∑ e ∈ I, (if e.val ⊆ t.val then 1 else 0 : ℕ) =
        if v ∈ t.val then 2 else 0 := by
      rw [Finset.sum_boole,← two_edges]
      simp only [I,edgesAt,Finset.filter_filter,Nat.cast_id]
    simp_rw [row]
    simp [through,← Finset.sum_filter,mul_comm]
  let L (e : KSub n 2) : ℕ := if 0<ridgeDegree F e ∧ ridgeDegree F e<3 then 1 else 0
  let S (e : KSub n 2) : ℕ := if ridgeDegree F e=3 then 1 else 0
  have lc : ∑ e ∈ I, L e = (lightAt F v).card := by
    simp [L,I,lightAt,lowEdges,Finset.filter_filter,and_comm]
  have sc : ∑ e ∈ I, S e = (fullAt F v).card := by simp [S,I,fullAt,Finset.filter_filter]
  have localBound (e) : 3*S e+L e ≤ ridgeDegree F e ∧ ridgeDegree F e ≤ 3*S e+2*L e := by
    have := cap e
    dsimp [S,L]
    split <;> split <;> omega
  have lo := Finset.sum_le_sum (s := I) (fun e _ => (localBound e).1)
  have hi := Finset.sum_le_sum (s := I) (fun e _ => (localBound e).2)
  simpa only [Finset.sum_add_distrib,← Finset.mul_sum,lc,sc,inc] using And.intro lo hi

private lemma link_sizes {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n) (cap : ∀ e, ridgeDegree F e ≤ 3)
    (rep : 2 ≤ (through F v).card) :
    let g := (through F v).card
    let l := (lightAt F v).card
    let s := (fullAt F v).card
    3 ≤ s+l ∧ (1 ≤ s → 4 ≤ s+l) ∧ (2 ≤ s → 5 ≤ g) ∧ (3 ≤ s → 6 ≤ g) := by
  classical
  let T := through F v
  let L := lightAt F v
  let S := fullAt F v
  let R := S ∪ L
  have dc : Disjoint S L := by
    apply Finset.disjoint_left.mpr
    intro e hs hl
    have a := (Finset.mem_filter.mp hs).2.2
    have b := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).2.2
    omega
  have card : R.card = S.card+L.card := Finset.card_union_of_disjoint dc
  have edgeSub {t} (ht : t ∈ T) : edgesAt t v ⊆ R := by
    intro e he
    obtain ⟨hv,hs⟩ := (Finset.mem_filter.mp he).2
    have hd : 0<ridgeDegree F e := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hs⟩⟩
    by_cases full : ridgeDegree F e = 3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,full⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd,by have := cap e;omega⟩,hv⟩)
  have pair {t} (ht : t ∈ T) : (edgesAt t v).card=2 := by simp [two_edges,(Finset.mem_filter.mp ht).2]
  have meet {a b : KSub n 3} (h : a≠b) : (edgesAt a v ∩ edgesAt b v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro e f he hf
    have uniq := (common_sup_sub_of_inter_card a b h).2.1
    simp only [edgesAt,Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and] at he hf
    exact Subtype.ext ((uniq e he.1.2 he.2.2).trans (uniq f hf.1.2 hf.2.2).symm)
  have pSub {e} (he : e∈S) : pencil F e ⊆ T := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp he).2.1⟩
  have pCard {e} (he : e∈S) : (pencil F e).card=3 := (Finset.mem_filter.mp he).2.2
  change 3≤S.card+L.card ∧ (1≤S.card → 4≤S.card+L.card) ∧ (2≤S.card → 5≤T.card) ∧ (3≤S.card → 6≤T.card)
  refine ⟨?_,?_,?_,?_⟩
  · obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp rep
    have h := two_lines (edgeSub ha) (edgeSub hb) (meet ne)
    rw [pair ha,pair hb,card] at h
    omega
  · intro pos
    obtain ⟨e,he⟩ := Finset.card_pos.mp pos
    have hE (t : pencil F e) : e ∈ edgesAt t.val v := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1,(Finset.mem_filter.mp t.property).2⟩
    have other (t : pencil F e) : ((edgesAt t.val v).erase e).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem (hE t),pair (pSub he t.property)]
      decide
    let pick (t : pencil F e) := (other t).choose
    have mem (t) : pick t ∈ (edgesAt t.val v).erase e := (other t).choose_spec
    have inject : Function.Injective pick := by
      intro x y eq
      by_contra hxy
      have both := Finset.card_le_one.mp (meet (show x.val ≠ y.val from fun hh => hxy (Subtype.ext hh)))
      exact (Finset.ne_of_mem_erase (mem x)) (both (pick x)
        (Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase (mem x),eq ▸ Finset.mem_of_mem_erase (mem y)⟩)
        e (Finset.mem_inter.mpr ⟨hE x,hE y⟩))
    let emb : pencil F e ↪ R.erase e := ⟨fun t => ⟨pick t,Finset.mem_erase.mpr
      ⟨Finset.ne_of_mem_erase (mem t),edgeSub (pSub he t.property) (Finset.mem_of_mem_erase (mem t))⟩⟩,
      fun _ _ hh => inject (congrArg Subtype.val hh)⟩
    have le := Fintype.card_le_of_embedding emb
    have her : e ∈ R := Finset.mem_union_left L he
    simp only [Fintype.card_coe,pCard he,Finset.card_erase_of_mem her,card] at le
    omega
  · intro h
    obtain ⟨e,he,f,hf,ne⟩ := Finset.one_lt_card.mp h
    have := two_lines (pSub he) (pSub hf) (pencil_meet F ne)
    rw [pCard he,pCard hf] at this
    omega
  · intro h
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
    have := three_lines (pSub ha) (pSub hb) (pSub hc) (pencil_meet F hab) (pencil_meet F hac) (pencil_meet F hbc)
    have := pCard ha
    have := pCard hb
    have := pCard hc
    omega

private lemma link_estimates {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n) (cap : ∀ e, ridgeDegree F e ≤ 3)
    (rep : 2 ≤ (through F v).card) :
    18 ≤ 3*(through F v).card+4*(lightAt F v).card ∧
    (27 ≤ 3*(through F v).card+7*(lightAt F v).card ∨
      (through F v).card=6 ∧ (lightAt F v).card=0) := by
  obtain ⟨lo,hi⟩ := link_balance F v cap
  obtain ⟨p,q,r,s⟩ := link_sizes F v cap rep
  by_cases big : 9 ≤ (through F v).card
  · omega
  generalize hg : (through F v).card = g at *
  interval_cases g <;> omega

private lemma low_account {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 3) :
    twiceRidgePairs F + 2*(lowEdges F).card = 6*F.card := by
  have total : ∑ e : KSub n 2, ridgeDegree F e = 3*F.card := by
    have := total_degree F
    norm_num at this
    exact_mod_cast this.trans (mul_comm ..)
  have each (e : KSub n 2) : ridgeDegree F e*(ridgeDegree F e-1) +
      2*(if 0<ridgeDegree F e ∧ ridgeDegree F e<3 then 1 else 0) = 2*ridgeDegree F e := by
    have bound := cap e
    generalize ridgeDegree F e = d at *
    interval_cases d <;> decide
  have sum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => each e)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_boole,total] at sum
  change (∑ e, ridgeDegree F e*(ridgeDegree F e-1)) + 2*(lowEdges F).card = _
  change (∑ e, ridgeDegree F e*(ridgeDegree F e-1)) + 2*(lowEdges F).card = _ at sum
  omega

private lemma total_local_counts {n : ℕ} (F : Finset (KSub n 3)) :
    let V := F.biUnion Subtype.val
    (∑ v ∈ V, (through F v).card) = 3*F.card ∧
    (∑ v ∈ V, (lightAt F v).card) = 2*(lowEdges F).card := by
  let V := F.biUnion Subtype.val
  constructor
  · simp only [through,Finset.card_filter]
    rw [Finset.sum_comm]
    have row (t) (ht : t ∈ F) : ∑ v ∈ V, (if v ∈ t.val then 1 else 0 : ℕ) = 3 := by
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (by
        intro x hx; exact Finset.mem_biUnion.mpr ⟨t,ht,hx⟩),t.property]; rfl
    rw [Finset.sum_congr rfl row]
    simp [mul_comm]
  · simp only [lightAt,Finset.card_filter]
    rw [Finset.sum_comm]
    have row (e) (he : e ∈ lowEdges F) : ∑ v ∈ V, (if v ∈ e.val then 1 else 0 : ℕ) = 2 := by
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (Finset.mem_filter.mp he).2.1
      rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (by
        intro x hx
        exact Finset.mem_biUnion.mpr ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2 hx⟩),e.property]
      rfl
    rw [Finset.sum_congr rfl row]
    simp [mul_comm]

private lemma private_low_degree {n : ℕ} (F : Finset (KSub n 3)) (v : Fin n)
    (unique : (through F v).card=1) (cap : ∀ e, ridgeDegree F e ≤ 3) :
    ∃ p : F, (neighbors F p.val).card ≤ 2 := by
  obtain ⟨t,only⟩ := Finset.card_eq_one.mp unique
  have ht : t ∈ through F v := only ▸ Finset.mem_singleton_self t
  obtain ⟨hF,hv⟩ := Finset.mem_filter.mp ht
  let R : KSub n 2 := ⟨t.val.erase v,by rw [Finset.card_erase_of_mem hv,t.property]⟩
  refine ⟨⟨t,hF⟩,?_⟩
  have hinc : neighbors F t ⊆ (pencil F R).erase t := by
    intro s hs
    obtain ⟨hsF,hadj⟩ := Finset.mem_filter.mp hs
    have ne : s≠t := by rintro rfl; simp at hadj
    have nov : v ∉ s.val := fun hh => ne (Finset.mem_singleton.mp (only ▸ (Finset.mem_filter.mpr ⟨hsF,hh⟩ : s∈through F v)))
    have eq : t.val \ s.val = {v} :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hv,nov⟩))
        (by simp [hadj]) |>.symm
    refine Finset.mem_erase.mpr ⟨ne,Finset.mem_filter.mpr ⟨hsF,?_⟩⟩
    intro x hx
    by_contra h
    exact (Finset.mem_erase.mp hx).1 (Finset.mem_singleton.mp (eq ▸ Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2,h⟩))
  have mem : t ∈ pencil F R := Finset.mem_filter.mpr ⟨hF,Finset.erase_subset ..⟩
  have bound := Finset.card_le_card hinc
  rw [Finset.card_erase_of_mem mem] at bound
  change (neighbors F t).card ≤ 2
  have size : (pencil F R).card ≤ 3 := cap R
  omega

private lemma window_arithmetic (m d l v : ℕ) (size : 6 ≤ m ∧ m ≤ 14)
    (budget : d+2*l=6*m) (density : m^3 < 3*d*(m-3))
    (localBound : 18*v ≤ 9*m+8*l) (vertices : 7 ≤ v) (supportLarge : m+9 < 3*v) :
    v=7 ∧ (m=9 ∧ l≤6 ∨ m=10 ∧ l≤6 ∨ m=11 ∧ l≤5) ∧ 9*m+14*l<27*v := by
  obtain ⟨lo,hi⟩ := size
  interval_cases m <;> norm_num at * <;> omega

private lemma anchored_window {n : ℕ} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 3)
    (mrange : 6 ≤ F.card ∧ F.card ≤ 14)
    (rep : ∀ v ∈ F.biUnion Subtype.val, 2 ≤ (through F v).card)
    (big : 7 ≤ (F.biUnion Subtype.val).card)
    (fail : ¬sumTopEigs F 3 ≤ F.card+9) :
    (F.biUnion Subtype.val).card=7 ∧
    ((F.card=9 ∧ (lowEdges F).card≤6) ∨ (F.card=10 ∧ (lowEdges F).card≤6) ∨
      (F.card=11 ∧ (lowEdges F).card≤5)) ∧
    ∃ v ∈ F.biUnion Subtype.val, (through F v).card=6 ∧ (lightAt F v).card=0 := by
  let V := F.biUnion Subtype.val
  obtain ⟨g,l⟩ := total_local_counts F
  change (∑ v ∈ V, (through F v).card) = _ at g
  change (∑ v ∈ V, (lightAt F v).card) = _ at l
  have bound := Finset.sum_le_sum (s := V) (fun v hv => (link_estimates F v cap (rep v hv)).1)
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,g,l] at bound
  have sc := sum_support_cap F V (fun i x hx => Finset.mem_biUnion.mpr ⟨i.val,i.property,hx⟩) 3
  have sl : F.card+9 < 3*V.card := by exact_mod_cast lt_of_lt_of_le (lt_of_not_ge fail) sc
  have density : F.card^3 < 3*twiceRidgePairs F*(F.card-3) := by
    by_contra! hh
    have cast : ((3:ℝ)*twiceRidgePairs F)*((F.card:ℝ)-3) ≤ (F.card : ℝ)^3 := by
      have hr : 3 ≤ F.card := by omega
      exact_mod_cast hh
    have crit := lew_ridge_moment_criterion F 3
    norm_num [Nat.choose] at crit
    exact fail (by linarith [crit (by nlinarith only [cast])])
  obtain ⟨size,win,need⟩ := window_arithmetic F.card (twiceRidgePairs F) (lowEdges F).card V.card mrange
    (low_account F cap) density (by omega) big sl
  refine ⟨size,win,?_⟩
  by_contra! negligible
  have allHigh (v) (hv : v ∈ V) : 27 ≤ 3*(through F v).card+7*(lightAt F v).card := by
    exact (link_estimates F v cap (rep v hv)).2.resolve_right (by
      rintro ⟨a,b⟩; exact negligible v hv a b)
  have sum := Finset.sum_le_sum (s := V) allHigh
  simp only [Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,g,l] at sum
  omega


/-! ## Reinsertion of a facet of adjacency degree at most two -/

private noncomputable def mode {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (i : Fin (Fintype.card ι)) : ι → ℝ :=
  (h.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i)).ofLp

private lemma mode_unit {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (i : Fin (Fintype.card ι)) : mode h i ⬝ᵥ mode h i = 1 := by
  let j := Fintype.equivOfCardEq (Fintype.card_fin _) i
  have := orthonormal_iff_ite.mp h.eigenvectorBasis.orthonormal j j
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,if_pos rfl,ite_true,mode,j] using this

private lemma mode_value {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (i : Fin (Fintype.card ι)) :
    mode h i ⬝ᵥ M *ᵥ mode h i = h.eigenvalues₀ i := by
  have eig : M *ᵥ mode h i = h.eigenvalues₀ i • mode h i := by
    simpa [mode,Matrix.IsHermitian.eigenvalues] using
      h.mulVec_eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i)
  rw [eig,dotProduct_smul,smul_eq_mul,mode_unit,mul_one]

private lemma mode_expansion {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (x : ι → ℝ) :
    (∑ i, (mode h i ⬝ᵥ x)^2) = x ⬝ᵥ x ∧
    (∑ i, h.eigenvalues₀ i * (mode h i ⬝ᵥ x)^2) = x ⬝ᵥ M *ᵥ x := by
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  let e := (Fintype.equivOfCardEq (Fintype.card_fin _) : Fin (Fintype.card ι) ≃ ι)
  let y := Uᵀ *ᵥ x
  have coord (i) : mode h i ⬝ᵥ x = y (e i) := by rfl
  have ev (i) : h.eigenvalues₀ i = h.eigenvalues (e i) := by simp [Matrix.IsHermitian.eigenvalues,e]
  simp_rw [coord,ev]
  rw [e.sum_comp (fun i => (y i)^2),e.sum_comp (fun i => h.eigenvalues i * (y i)^2)]
  have iden : U*Uᵀ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  constructor
  ·
    simp only [sq]
    change y ⬝ᵥ (Uᵀ *ᵥ x) = _
    rw [Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,show U *ᵥ y = x by
      change U *ᵥ (Uᵀ *ᵥ x) = x; rw [Matrix.mulVec_mulVec,iden,Matrix.one_mulVec]]
  · conv_rhs => rw [h.spectral_theorem,Unitary.conjStarAlgAut_apply,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose]
    change _ = y ⬝ᵥ (Matrix.diagonal h.eigenvalues *ᵥ y)
    simp only [dotProduct,Matrix.mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma bessel_three {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (size : 3 ≤ Fintype.card ι) (x : ι → ℝ) :
    (∑ i : Fin 3, (x ⬝ᵥ mode h (Fin.castLE size i))^2) ≤ x ⬝ᵥ x := by
  rw [← (mode_expansion h x).1]
  simp_rw [dotProduct_comm x]
  let emb := Fin.castLEEmb size
  calc _ = ∑ i ∈ Finset.univ.map emb, (mode h i ⬝ᵥ x)^2 := by rw [Finset.sum_map]; rfl
       _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _

private lemma top_three_formula {n r : ℕ} (F : Finset (KSub n (r+1))) (size : 3 ≤ Fintype.card F) :
    sumTopEigs F 3 = ∑ i : Fin 3, (gram_psd F).1.eigenvalues₀ (Fin.castLE size i) := by
  unfold sumTopEigs
  simp_rw [← entry_eq,gram_entry,entry_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos (lt_of_lt_of_le i.isLt size)]; rfl

private lemma clip_third {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (size : 3 ≤ Fintype.card ι) (x : ι → ℝ) :
    let f (i : Fin 3) := Fin.castLE size i
    let e (i : Fin 3) := h.eigenvalues₀ (f i)
    x ⬝ᵥ M *ᵥ x ≤ e 2 * (x ⬝ᵥ x) +
      (e 0-e 2)*(mode h (f 0) ⬝ᵥ x)^2 + (e 1-e 2)*(mode h (f 1) ⬝ᵥ x)^2 := by
  dsimp only
  let a : Fin (Fintype.card ι) := ⟨0,by omega⟩
  let b : Fin (Fintype.card ι) := ⟨1,by omega⟩
  let c : Fin (Fintype.card ι) := ⟨2,by omega⟩
  let v (i) := (mode h i ⬝ᵥ x)^2
  let e := h.eigenvalues₀
  have point (j) : e j*v j ≤ e c*v j + (if j=a then (e a-e c)*v a else 0) +
      (if j=b then (e b-e c)*v b else 0) := by
    have ne : a ≠ b := by intro eq; have := congrArg Fin.val eq; simp [a,b] at this
    by_cases ha : j=a <;> by_cases hb : j=b
    · exact (ne (ha.symm.trans hb)).elim
    · simp [ha,ne]; ring_nf; rfl
    · simp [hb,Ne.symm ne]; ring_nf; rfl
    · simp only [if_neg ha,if_neg hb,add_zero]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply h.eigenvalues₀_antitone
      have h0 : j.val ≠ 0 := fun hj => ha (Fin.ext hj)
      have h1 : j.val ≠ 1 := fun hj => hb (Fin.ext hj)
      change 2 ≤ j.val
      omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum] at sum
  obtain ⟨norm,quad⟩ := mode_expansion h x
  rw [← norm,← quad]
  exact sum

private def extendAt {α : Type} [DecidableEq α] {F : Finset α} (p : F) (t : ℝ)
    (v : F.erase p.val → ℝ) (i : F) : ℝ :=
  if h : i.val=p.val then t else v ⟨i.val,Finset.mem_erase.mpr ⟨h,i.property⟩⟩

private lemma extend_dot {α : Type} [DecidableEq α] {F : Finset α} (p : F) (t : ℝ)
    (v : F.erase p.val → ℝ) (x : F → ℝ) :
    extendAt p t v ⬝ᵥ x = t*x p + v ⬝ᵥ (x ∘ incl p.val) := by
  have cut : extendAt p t v ∘ incl p.val = v := funext fun j => dif_neg (Finset.ne_of_mem_erase j.property)
  rw [dot_cut F p,cut,show extendAt p t v p = t from dif_pos rfl]

private lemma extend_norm {α : Type} [DecidableEq α] {F : Finset α} (p : F) (t : ℝ)
    (v : F.erase p.val → ℝ) :
    extendAt p t v ⬝ᵥ extendAt p t v = t^2 + v ⬝ᵥ v := by
  rw [extend_dot,show extendAt p t v p = t from dif_pos rfl,
    show extendAt p t v ∘ incl p.val = v from funext fun j => dif_neg (Finset.ne_of_mem_erase j.property),sq]

private lemma arrow_majorant (t d z y b : ℝ) (ht : 0<t) (hd : 0≤d) (hb : d ≤ t*(t-b)) :
    b*z^2 + 2*z*y ≤ (t/(t^2+d))*(t*z+y)^2 := by
  have den : 0<t*(t^2+d) := by positivity
  apply le_of_mul_le_mul_left (a := t*(t^2+d)) _ den
  have clearDen : t*(t^2+d)*((t/(t^2+d))*(t*z+y)^2) = t^2*(t*z+y)^2 := by
    field_simp
  rw [clearDen]
  nlinarith only [sq_nonneg (d*z-t*y),
    mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg (show 0≤t^2+d by positivity) (sq_nonneg z))]

private lemma low_facet_third {n : ℕ} (F : Finset (KSub n 3)) (p : F)
    (hm : 4 ≤ F.card) (small : (neighbors F p.val).card ≤ 2)
    (old : sumTopEigs (F.erase p.val) 3 ≤ (F.erase p.val).card + 9) :
    sumTopEigs F 3 ≤ F.card + 9 := by
  let E := F.erase p.val
  have card : E.card + 1 = F.card := Finset.card_erase_add_one p.property
  have dimE : 3 ≤ Fintype.card E := by simp; omega
  have dimF : 3 ≤ Fintype.card F := by simp; omega
  let f := Fin.castLE dimE
  let H := (gram_psd E).1
  let e (i : Fin 3) := H.eigenvalues₀ (f i)
  let a (j : E) := kernel p.val j.val
  let d := a ⬝ᵥ a
  have dn : 0≤d := dot_nn _
  have db : d≤2 := by
    change (∑ j : E, a j*a j) ≤ _
    simp only [← sq,a]
    rw [squared_neighbors _ _ (Finset.notMem_erase p.val F),degree_same_after_erase F p]
    exact_mod_cast small
  have cardr : (E.card : ℝ)+1=F.card := by exact_mod_cast card
  have hn : 3≤n := by simpa [p.val.property] using Finset.card_le_univ p.val.val
  have two := lew_second_index_general (r := 2) (by decide) hn E
  have three : sumTopEigs E 3 ≤ E.card+9 := old
  rw [top_three_formula E dimE,Fin.sum_univ_three] at three
  rw [first_two_sum E (le_trans (by decide : 2 ≤ 3) dimE)] at two
  change e 0 + e 1 + e 2 ≤ _ at three
  change e 0 + e 1 ≤ (E.card : ℝ)+2*2+1 at two
  let t : ℝ := F.card+9-e 0-e 1-e 2
  have ht : 1≤t := by dsimp [t]; linarith
  have hb : 2 ≤ t-(3-e 2) := by dsimp [t]; linarith
  have hprod : d≤t*(t-(3-e 2)) := by
    nlinarith only [db,ht,hb,mul_nonneg (sub_nonneg.mpr ht) (show 0≤t-(3-e 2) by linarith)]
  let u (i : Fin 3) := mode H (f i)
  let A := extendAt p t a
  let U (i : Fin 3) := extendAt p 0 (u i)
  let c := t/(t^2+d)
  have cp : 0 ≤ c := div_nonneg (by linarith) (by positivity)
  have point (x : F → ℝ) : x ⬝ᵥ gram F *ᵥ x ≤ e 2*(x ⬝ᵥ x) +
      (e 0-e 2)*(U 0 ⬝ᵥ x)^2 + (e 1-e 2)*(U 1 ⬝ᵥ x)^2 + c*(A ⬝ᵥ x)^2 := by
    have clip := clip_third H dimE (x ∘ incl p.val)
    change _ ≤ e 2 * _ + (e 0-e 2)*(u 0 ⬝ᵥ _)^2 + (e 1-e 2)*(u 1 ⬝ᵥ _)^2 at clip
    have arrow := arrow_majorant t d (x p) (a ⬝ᵥ (x ∘ incl p.val)) (3-e 2) (by linarith) dn hprod
    rw [gram_cut F p x,dot_cut F p x x]
    simp only [U,A,extend_dot,zero_mul,zero_add]
    change (2+1)*(x p)^2 + 2*x p*(a ⬝ᵥ (x ∘ incl p.val)) + _ ≤ _
    dsimp only [c]
    nlinarith only [clip,arrow]
  let x (j : Fin 3) := mode (gram_psd F).1 (Fin.castLE dimF j)
  have summ := Finset.sum_le_sum (s := Finset.univ) (fun j _ => point (x j))
  have nu (i) : U i ⬝ᵥ U i = 1 := by rw [extend_norm,mode_unit]; norm_num
  have na : A ⬝ᵥ A = t^2+d := extend_norm ..
  have upper (i) : ∑ j, (U i ⬝ᵥ x j)^2 ≤ 1 := (bessel_three (gram_psd F).1 dimF _).trans_eq (nu i)
  have upperA : ∑ j, (A ⬝ᵥ x j)^2 ≤ t^2+d := (bessel_three (gram_psd F).1 dimF _).trans_eq na
  have pos (i : Fin 3) : 0≤e i-e 2 := sub_nonneg.mpr (H.eigenvalues₀_antitone (show f i ≤ f 2 by
    change i.val ≤ 2; omega))
  have cancel : c*(t^2+d) = t := by dsimp [c]; field_simp
  simp only [Finset.sum_add_distrib,← Finset.mul_sum, x,mode_unit,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,mode_value] at summ
  rw [top_three_formula F dimF]
  change (∑ j, (gram_psd F).1.eigenvalues₀ (Fin.castLE dimF j)) ≤ _
  have z0 := mul_le_mul_of_nonneg_left (upper 0) (pos 0)
  have z1 := mul_le_mul_of_nonneg_left (upper 1) (pos 1)
  have za := mul_le_mul_of_nonneg_left upperA cp
  norm_num only [Nat.cast_ofNat] at summ
  dsimp only [x] at z0 z1 za
  rw [cancel] at za
  linarith only [summ,z0,z1,za,show t=F.card+9-e 0-e 1-e 2 from rfl]

/-! ## Exhaustion of the forced seven-vertex link -/
namespace Census
private def face7 : Fin 35 → KSub 7 3 :=
  ![⟨{0, 1, 2}, by decide⟩, ⟨{0, 1, 3}, by decide⟩, ⟨{0, 1, 4}, by decide⟩, ⟨{0, 1, 5}, by decide⟩, ⟨{0, 2, 3}, by decide⟩, ⟨{0, 2, 4}, by decide⟩, ⟨{0, 2, 5}, by decide⟩, ⟨{0, 3, 4}, by decide⟩, ⟨{0, 3, 5}, by decide⟩, ⟨{0, 4, 5}, by decide⟩, ⟨{1, 2, 3}, by decide⟩, ⟨{1, 2, 4}, by decide⟩, ⟨{1, 2, 5}, by decide⟩, ⟨{1, 3, 4}, by decide⟩, ⟨{1, 3, 5}, by decide⟩, ⟨{1, 4, 5}, by decide⟩, ⟨{2, 3, 4}, by decide⟩, ⟨{2, 3, 5}, by decide⟩, ⟨{2, 4, 5}, by decide⟩, ⟨{3, 4, 5}, by decide⟩, ⟨{0, 1, 6}, by decide⟩, ⟨{0, 2, 6}, by decide⟩, ⟨{0, 3, 6}, by decide⟩, ⟨{0, 4, 6}, by decide⟩, ⟨{0, 5, 6}, by decide⟩, ⟨{1, 2, 6}, by decide⟩, ⟨{1, 3, 6}, by decide⟩, ⟨{1, 4, 6}, by decide⟩, ⟨{1, 5, 6}, by decide⟩, ⟨{2, 3, 6}, by decide⟩, ⟨{2, 4, 6}, by decide⟩, ⟨{2, 5, 6}, by decide⟩, ⟨{3, 4, 6}, by decide⟩, ⟨{3, 5, 6}, by decide⟩, ⟨{4, 5, 6}, by decide⟩]
private noncomputable def face7Enum : Fin 35 ≃ KSub 7 3 :=
  Equiv.ofBijective face7 ⟨show ∀ i j, face7 i = face7 j → i=j by decide +kernel,
    show ∀ t, ∃ i, face7 i=t by decide +kernel⟩
private def edge7 : Fin 21 → KSub 7 2 :=
  ![⟨{0, 1}, by decide⟩, ⟨{0, 2}, by decide⟩, ⟨{0, 3}, by decide⟩, ⟨{0, 4}, by decide⟩, ⟨{0, 5}, by decide⟩, ⟨{0, 6}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1, 4}, by decide⟩, ⟨{1, 5}, by decide⟩, ⟨{1, 6}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{2, 4}, by decide⟩, ⟨{2, 5}, by decide⟩, ⟨{2, 6}, by decide⟩, ⟨{3, 4}, by decide⟩, ⟨{3, 5}, by decide⟩, ⟨{3, 6}, by decide⟩, ⟨{4, 5}, by decide⟩, ⟨{4, 6}, by decide⟩, ⟨{5, 6}, by decide⟩]
private noncomputable def edge7Enum : Fin 21 ≃ KSub 7 2 :=
  Equiv.ofBijective edge7 ⟨show ∀ i j, edge7 i = edge7 j → i=j by decide +kernel,
    show ∀ t, ∃ i, edge7 i=t by decide +kernel⟩
private def spokes := Finset.univ.filter (fun e : KSub 7 2 => (6 : Fin 7) ∈ e.val)
private def starQ (S : Finset (KSub 7 2)) := Finset.univ.filter (fun t : KSub 7 3 =>
  (6 : Fin 7) ∈ t.val ∧ edgesAt t 6 ⊆ S)
private def anchors := spokes.powersetCard 4
private def input7 (S : Finset (KSub 7 2)) (j : Fin 35) : BitVec (width 20) :=
  if h : j.val < 20 then allInputs ⟨j.val,h⟩ else if face7 j ∈ starQ S then BitVec.allOnes _ else 0
private def number7 {w : ℕ} (v : Fin 35 → BitVec w) (p : KSub 7 3 → Bool) :=
  countBits (List.ofFn fun j => if p (face7 j) then v j else 0)
private def isNum {w} (z : List (BitVec w)) (t : ℕ) := (compareBits z (literal w t)).1
private def above {w} (z : List (BitVec w)) (t : ℕ) := (compareBits (literal w t) z).2
private def bad7 {w} (v : Fin 35 → BitVec w) : BitVec w :=
  let m := number7 v (fun _ => true)
  let d (j : Fin 21) := number7 v (fun t => decide ((edge7 j).val ⊆ t.val))
  let g (x : Fin 7) := number7 v (fun t => decide (x ∈ t.val))
  let l := countBits (List.ofFn fun j => isNum (d j) 1 ||| isNum (d j) 2)
  let high := someWord (List.ofFn fun j => above (d j) 3)
  let few := someWord (List.ofFn fun x => (compareBits (g x) (literal w 2)).2)
  let win := ((isNum m 9 ||| isNum m 10) &&& ~~~(above l 6)) ||| (isNum m 11 &&& ~~~(above l 5))
  win &&& ~~~(high ||| few)

private def spokes0 : Finset (KSub 7 2) := spokes.filter (fun e => ∀ x ∈ e.val, x=6 ∨ x.val<4)
private def renum : Fin 15 → Fin 7 → Fin 7 :=
  ![![0, 1, 2, 3, 4, 5, 6], ![0, 1, 2, 4, 3, 5, 6], ![0, 1, 2, 5, 3, 4, 6], ![0, 1, 3, 4, 2, 5, 6], ![0, 1, 3, 5, 2, 4, 6], ![0, 1, 4, 5, 2, 3, 6], ![0, 2, 3, 4, 1, 5, 6], ![0, 2, 3, 5, 1, 4, 6], ![0, 2, 4, 5, 1, 3, 6], ![0, 3, 4, 5, 1, 2, 6], ![1, 2, 3, 4, 0, 5, 6], ![1, 2, 3, 5, 0, 4, 6], ![1, 2, 4, 5, 0, 3, 6], ![1, 3, 4, 5, 0, 2, 6], ![2, 3, 4, 5, 0, 1, 6]]
private def renEmb (i : Fin 15) : Fin 7 ↪ Fin 7 :=
  ⟨renum i, (show ∀ i x y, renum i x=renum i y → x=y by decide +kernel) i⟩
private def spokesAt (i : Fin 15) := spokes0.map (faceMap (renEmb i))
private lemma anchor_list : anchors = Finset.univ.image spokesAt := by decide +kernel
private lemma star_card (S) (hs : S ∈ anchors) : (starQ S).card=6 := by
  rw [anchor_list] at hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact (show ∀ i, (starQ (spokesAt i)).card=6 by decide +kernel) i
private lemma renum_star (S) (hs : S ∈ anchors) : ∃ i : Fin 15,
    ∀ t : KSub 7 3, faceMap (renEmb i) t ∈ starQ S ↔ t ∈ starQ spokes0 := by
  rw [anchor_list] at hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨i,(show ∀ i t, faceMap (renEmb i) t ∈ starQ (spokesAt i) ↔ t ∈ starQ spokes0 by decide +kernel) i⟩
private lemma renum_tip : ∀ i, renum i 6=6 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private lemma anchored_table : bad7 (input7 spokes0)=0 := by decide +kernel

private lemma number7_at {w} (i : Fin w) (v : Fin 35 → BitVec w) (H : Finset (KSub 7 3))
    (bits : ∀ j, (v j).getLsbD i.val = decide (face7 j ∈ H)) (p : KSub 7 3 → Bool) :
    value (readBits i (number7 v p)) = (H.filter fun t => p t).card := by
  rw [number7,count_at]
  have bit (j : Fin 35) : ((if p (face7 j) then v j else 0).getLsbD i.val).toNat =
      (decide (face7 j ∈ H.filter (fun t => p t))).toNat := by
    cases e : p (face7 j)
    · simp [e]
    · simp only [ite_true,bits,Finset.mem_filter,e,and_true]
  simp only [readBits,List.map_ofFn,Function.comp_def,bit,listSum]
  change (∑ j, (decide (face7Enum j ∈ _)).toNat) = _
  rw [face7Enum.sum_comp (fun t => (decide (t ∈ H.filter (fun x => p x))).toNat)]
  generalize H.filter (fun x => p x = true) = T
  simp [Bool.toNat,Bool.cond_decide]

private lemma chosen7 (H : Finset (KSub 7 3)) (S : Finset (KSub 7 2)) (star : through H 6 = starQ S) :
    ∃ i : Fin (width 20), ∀ j, (input7 S j).getLsbD i.val = decide (face7 j ∈ H) := by
  let f (j : Fin 20) := decide (face7 ⟨j.val,by omega⟩ ∈ H)
  obtain ⟨i,hi⟩ := assignments (List.ofFn f) 20 (by simp)
  have len : (planes 20).length = 20 := by decide +kernel
  have atI (j : Fin 20) : (allInputs j).getLsbD i.val = f j := by
    have found := congrArg (fun l : List Bool => l[j.val]?) hi
    have hj : j.val < (planes 20).length := len.symm ▸ j.isLt
    simp only [readBits,List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,
      List.getElem?_ofFn,Fin.is_lt,dif_pos,Option.some.injEq] at found
    simpa only [allInputs,getElem!_pos (planes 20) j.val hj] using found
  refine ⟨i,fun j => ?_⟩
  by_cases hj : j.val < 20
  · simpa only [input7,dif_pos hj] using atI ⟨j.val,hj⟩
  · have through6 : ∀ j : Fin 35, ¬ j.val<20 → (6 : Fin 7)∈(face7 j).val := by decide +kernel
    have eq : face7 j ∈ starQ S ↔ face7 j ∈ H := by rw [← star]; simp [through,through6 j hj]
    by_cases mem : face7 j ∈ H <;> simp [input7,hj,eq,mem,i.isLt]

private lemma bad7_at (H : Finset (KSub 7 3)) (cap : ∀ e, ridgeDegree H e ≤ 3)
    (rep : ∀ x, 2 ≤ (through H x).card)
    (win : H.card=9 ∧ (lowEdges H).card≤6 ∨ H.card=10 ∧ (lowEdges H).card≤6 ∨
       H.card=11 ∧ (lowEdges H).card≤5) (star : through H 6=starQ spokes0) : False := by
  obtain ⟨i,bits⟩ := chosen7 H spokes0 star
  let v := input7 spokes0
  let d (j : Fin 21) := number7 v (fun t => decide ((edge7 j).val ⊆ t.val))
  let g (x : Fin 7) := number7 v (fun t => decide (x ∈ t.val))
  let l := countBits (List.ofFn fun j => isNum (d j) 1 ||| isNum (d j) 2)
  have nm : value (readBits i (number7 v (fun _ => true)))=H.card := by simp [number7_at i v H bits]
  have nd (j) : value (readBits i (d j)) = ridgeDegree H (edge7 j) := by
    simp [d,number7_at i v H bits,ridgeDegree]
  have ng (x) : value (readBits i (g x)) = (through H x).card := by
    simp [g,number7_at i v H bits,through]
  have lb (j) : ((isNum (d j) 1 ||| isNum (d j) 2).getLsbD i.val).toNat =
      (decide (edge7 j ∈ lowEdges H)).toNat := by
    simp only [isNum,BitVec.getLsbD_or,(compare_at ..).1,nd,literal_at,lowEdges,Finset.mem_filter,Finset.mem_univ,true_and]
    generalize ridgeDegree H (edge7 j) = z
    by_cases h : z=1 <;> by_cases k : z=2 <;> simp [h,k,show (0<z ∧ z<3) ↔ z=1 ∨ z=2 by omega]
  have nl : value (readBits i l) = (lowEdges H).card := by
    unfold l
    rw [count_at]
    simp only [readBits,List.map_ofFn,Function.comp_def,lb,listSum]
    change (∑ j, (decide (edge7Enum j ∈ lowEdges H)).toNat) = _
    rw [edge7Enum.sum_comp (fun t => (decide (t∈lowEdges H)).toNat)]
    generalize lowEdges H = T
    simp [Bool.toNat,Bool.cond_decide]
  let hiWord := someWord (List.ofFn fun j => above (d j) 3)
  let fewWord := someWord (List.ofFn fun x => (compareBits (g x) (literal _ 2)).2)
  have high : hiWord.getLsbD i.val = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨_,hb,h⟩ := (some_at i _).mp hh
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    simp only [above,(compare_at ..).2,nd,literal_at,decide_eq_true_eq] at h
    exact (Nat.not_lt_of_ge (cap _)) h
  have few : fewWord.getLsbD i.val = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    obtain ⟨_,hb,h⟩ := (some_at i _).mp hh
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp hb
    simp only [(compare_at ..).2,ng,literal_at,decide_eq_true_eq] at h
    exact (Nat.not_lt_of_ge (rep _)) h
  have zero := congrArg (fun z : BitVec (width 20) => z.getLsbD i.val) anchored_table
  change (((((isNum (number7 v (fun _ => true)) 9 ||| isNum (number7 v (fun _ => true)) 10) &&& ~~~(above l 6)) |||
    (isNum (number7 v (fun _ => true)) 11 &&& ~~~(above l 5))) &&& ~~~(hiWord ||| fewWord))).getLsbD i.val = _ at zero
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_or,i.isLt,decide_true,
    Bool.true_and,high,few,isNum,above,(compare_at ..).1,(compare_at ..).2,nm,nl,literal_at] at zero
  rcases win with ⟨hm,hl⟩|⟨hm,hl⟩|⟨hm,hl⟩ <;> simp [hm] at zero <;> omega

end Census

private lemma relabel_at {n} (F : Finset (KSub n 3)) (v : Fin n)
    (hv : v ∈ F.biUnion Subtype.val) (size : (F.biUnion Subtype.val).card=7) :
    ∃ (E : Fin 7 ↪ Fin n) (H : Finset (KSub 7 3)), E 6=v ∧ H.map (faceMap E)=F ∧
      ∀ x, E x ∈ F.biUnion Subtype.val := by
  classical
  let V := F.biUnion Subtype.val
  let u := V.orderEmbOfFin size
  have ran : Set.range u = V := V.range_orderEmbOfFin size
  obtain ⟨a,ha⟩ : ∃ a, u a=v := by exact (show v ∈ Set.range u from ran ▸ hv)
  let π := Equiv.swap (6 : Fin 7) a
  let E := π.toEmbedding.trans u.toEmbedding
  have ev : E 6=v := by simpa [E,π] using ha
  have rangeE : Set.range E = V := by
    change Set.range (u ∘ π) = _
    rw [Set.range_comp,Equiv.range_eq_univ,Set.image_univ,ran]
  let f : KSub 7 3 ↪ KSub n 3 := faceMap E
  let H := F.preimage f f.injective.injOn
  have covered (t : KSub n 3) (ht : t∈F) : t ∈ Set.range f := by
    have inside (x) (hx : x ∈ t.val) : x ∈ Set.range E := rangeE ▸ Finset.mem_biUnion.mpr ⟨t,ht,hx⟩
    let s := t.val.preimage E E.injective.injOn
    have eq : s.map E = t.val := by
      rw [Finset.map_eq_image]
      change (t.val.preimage E _).image E = t.val
      rw [Finset.image_preimage]
      exact Finset.filter_true_of_mem inside
    have card : s.card=3 := by simpa using (congrArg Finset.card eq).trans t.property
    exact ⟨⟨s,card⟩,Subtype.ext eq⟩
  refine ⟨E,H,ev,?_,fun x => (show E x ∈ (V : Set _) by rw [← rangeE]; exact Set.mem_range_self x)⟩
  rw [Finset.map_eq_image,Finset.image_preimage]
  exact Finset.filter_true_of_mem covered

private lemma map_degree {n m} (E : Fin n ↪ Fin m) (H : Finset (KSub n 3)) (e : KSub n 2) :
    ridgeDegree (H.map (faceMap E)) (faceMap E e) = ridgeDegree H e := by
  unfold ridgeDegree
  rw [Finset.filter_map,Finset.card_map]
  change (H.filter fun t => e.val.map E ⊆ t.val.map E).card = _
  simp

private lemma map_through {n m} (E : Fin n ↪ Fin m) (H : Finset (KSub n 3)) (x : Fin n) :
    (through (H.map (faceMap E)) (E x)).card = (through H x).card := by
  unfold through
  rw [Finset.filter_map,Finset.card_map]
  change (H.filter fun t => E x ∈ t.val.map E).card = _
  simp

private lemma map_low_edges {n m} (E : Fin n ↪ Fin m) (H : Finset (KSub n 3)) :
    (lowEdges H).map (faceMap E) ⊆ lowEdges (H.map (faceMap E)) := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp he
  simpa [lowEdges,map_degree] using hq

private lemma anchor_shape (H : Finset (KSub 7 3)) (cap : ∀ e, ridgeDegree H e ≤ 3)
    (g : (through H 6).card=6) (l : (lightAt H 6).card=0) :
    ∃ S ∈ Census.anchors, through H 6 = Census.starQ S := by
  let S := fullAt H 6
  have ⟨lo,hi⟩ := link_balance H 6 cap
  have hS : S ∈ Census.anchors := Finset.mem_powersetCard.mpr ⟨fun e he =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp he).2.1⟩,by
      change (fullAt H 6).card=4; omega⟩
  refine ⟨S,hS, Finset.eq_of_subset_of_card_le ?_ (by rw [Census.star_card S hS,g])⟩
  intro t ht
  obtain ⟨hm,hv⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,?_⟩
  intro e he
  obtain ⟨ev,et⟩ := (Finset.mem_filter.mp he).2
  have pos : 0 < ridgeDegree H e := Finset.card_pos.mpr ⟨t,Finset.mem_filter.mpr ⟨hm,et⟩⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,ev,?_⟩
  have bound := cap e
  by_contra ne
  have mem : e ∈ lightAt H 6 := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos,by omega⟩,ev⟩
  have := Finset.card_pos.mpr ⟨_,mem⟩
  omega

private def smallWindow {n} (H : Finset (KSub n 3)) :=
  H.card=9 ∧ (lowEdges H).card≤6 ∨ H.card=10 ∧ (lowEdges H).card≤6 ∨ H.card=11 ∧ (lowEdges H).card≤5

private lemma pull_window {n m} (E : Fin n ↪ Fin m) (H : Finset (KSub n 3))
    (win : smallWindow (H.map (faceMap E))) : smallWindow H := by
  have le := Finset.card_le_card (map_low_edges E H)
  simp only [Finset.card_map] at le
  simp only [smallWindow,Finset.card_map] at win ⊢
  omega

private lemma no_window {n} (F : Finset (KSub n 3)) (cap : ∀ e, ridgeDegree F e ≤ 3)
    (size : (F.biUnion Subtype.val).card=7)
    (rep : ∀ x ∈ F.biUnion Subtype.val, 2 ≤ (through F x).card)
    (win : smallWindow F) (v : Fin n) (hv : v∈F.biUnion Subtype.val)
    (g : (through F v).card=6) (l : (lightAt F v).card=0) : False := by
  obtain ⟨E,H,ev,eq,covered⟩ := relabel_at F v hv size
  subst F
  have capH (e) : ridgeDegree H e ≤ 3 := by rw [← map_degree E]; exact cap _
  have repH (x) : 2 ≤ (through H x).card := by rw [← map_through E]; exact rep _ (covered x)
  have gH : (through H 6).card=6 := by rw [← map_through E,ev,g]
  have lH : (lightAt H 6).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hl,he6⟩ := Finset.mem_filter.mp he
    have ll := map_low_edges E H (Finset.mem_map.mpr ⟨e,hl,rfl⟩)
    have em : v ∈ (faceMap E e).val := ev ▸ Finset.mem_map.mpr ⟨6,he6,rfl⟩
    have mem : faceMap E e ∈ lightAt (H.map (faceMap E)) v := Finset.mem_filter.mpr ⟨ll,em⟩
    exact (Finset.card_ne_zero_of_mem mem) l
  obtain ⟨S,hS,star⟩ := anchor_shape H capH gH lH
  obtain ⟨a,ha⟩ := Census.renum_star S hS
  let u := Census.renEmb a
  let f := faceMap (j := 3) u
  let K := H.preimage f f.injective.injOn
  have perm : Function.Surjective f := Finite.surjective_of_injective f.injective
  have eqK : K.map f=H := by
    rw [Finset.map_eq_image,Finset.image_preimage]
    exact Finset.filter_true_of_mem (fun t _ => perm t)
  have capK (e) : ridgeDegree K e ≤ 3 := by rw [← map_degree u,show K.map (faceMap u)=H from eqK]; exact capH _
  have repK (x) : 2 ≤ (through K x).card := by rw [← map_through u,show K.map (faceMap u)=H from eqK]; exact repH _
  have winK := pull_window u K (eqK.symm ▸ pull_window E H win)
  apply Census.bad7_at K capK repK winK
  ext t
  have member : f t∈H ↔ t∈K := by rw [← eqK]; exact Finset.mem_map' f
  have tip : u 6=6 := Census.renum_tip a
  have apex : (6 : Fin 7)∈(f t).val ↔ (6 : Fin 7)∈t.val := by
    change (6 : Fin 7)∈t.val.map u ↔ _
    conv_lhs => rw [← tip]
    exact Finset.mem_map' u
  rw [← ha t,← star]
  simp only [through,Finset.mem_filter]
  exact and_congr member.symm apex.symm

/-- The third eigenvalue-sum inequality for triangle families of maximum edge degree three. -/
theorem lew_third_index_edge_degree_three {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 3) : sumTopEigs F 3 ≤ F.card + 9 := by
  induction F using Finset.strongInduction with
  | H F ih =>
    by_cases small : F.card≤5
    · exact third_small F small
    by_cases large : 15≤F.card
    · exact lew_third_index_edge_degree_three_large F cap large
    by_cases six : (F.biUnion Subtype.val).card≤6
    · have h := lew_six_vertices_all_indices F six 3 (by decide)
      norm_num [Nat.choose] at h
      linarith
    by_contra fail
    have rep (v) (hv : v∈F.biUnion Subtype.val) : 2≤(through F v).card := by
      obtain ⟨t,ht,hm⟩ := Finset.mem_biUnion.mp hv
      have pos := Finset.card_pos.mpr (show (through F v).Nonempty from ⟨t,Finset.mem_filter.mpr ⟨ht,hm⟩⟩)
      by_contra! h
      obtain ⟨p,hp⟩ := private_low_degree F v (by omega) cap
      have cap' (e) : ridgeDegree (F.erase p.val) e ≤ 3 := le_trans
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset ..))) (cap e)
      exact fail (low_facet_third F p (by omega) hp (ih _ (Finset.erase_ssubset p.property) cap'))
    obtain ⟨size,win,v,hv,hg,hl⟩ := anchored_window F cap ⟨by omega,by omega⟩ rep (by omega) fail
    exact no_window F cap size rep win v hv hg hl

/-- Lew's inequality at every positive index for all triangle families of edge degree at most three. -/
theorem lew_edge_degree_three_all_indices {n : ℕ} (F : Finset (KSub n 3))
    (cap : ∀ e, ridgeDegree F e ≤ 3) (k : ℕ) (hk : 1≤k) :
    sumTopEigs F k ≤ F.card + 2*(k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases low : k≤2
  · exact triangle_low_indices F k hk low
  by_cases mid : k=3
  · subst k
    have h := lew_third_index_edge_degree_three F cap
    norm_num [Nat.choose] at *
    linarith
  exact lew_edge_degree_three_from_four F cap k (by omega)

/-! ## Both spectral tails of the three exceptional eight-facet families -/

/-- The three exceptional eight-triangle families in lexicographic mask coordinates. -/
def exceptionalTriangleFamily : Fin 3 → Finset (KSub 6 3) :=
  ![family1719,family1215,family1151]

/-- A signed multiple of the centered triangle Gram matrix. -/
private def signedMatrix {n} (F : Finset (KSub n 3)) (a : ℝ) :=
  a • gram F + (-3*a) • (1 : Matrix F F ℝ)

private lemma signedHermitian {n} (F : Finset (KSub n 3)) (a : ℝ) : (signedMatrix F a).IsHermitian := by
  unfold signedMatrix Matrix.IsHermitian
  have h : (gram F)ᵀ = gram F := (gram_psd F).1.eq
  simp [h]

noncomputable def signedThirdSum {n} (F : Finset (KSub n 3)) (a : ℝ) :=
  ((List.ofFn (signedHermitian F a).eigenvalues₀).take 3).sum

private lemma signedRoots {n} (F : Finset (KSub n 3)) (a : ℝ) :
    (signedMatrix F a).charpoly.roots =
      ((List.ofFn (gram_psd F).1.eigenvalues₀ : Multiset ℝ).map (fun x => a*x+(-3*a))) := by
  let H := (gram_psd F).1
  let U : Matrix F F ℝ := H.eigenvectorUnitary
  let V := star U
  have uv : U*V=1 := Unitary.coe_mul_star_self H.eigenvectorUnitary
  have vu : V*U=1 := Unitary.coe_star_mul_self H.eigenvectorUnitary
  have rep : gram F = U*diagonal H.eigenvalues*V := H.spectral_theorem
  let d := fun i => a*H.eigenvalues i+(-3*a)
  have dd : diagonal d = a • diagonal H.eigenvalues + (-3*a) • (1 : Matrix F F ℝ) := by
    ext i j
    by_cases he : i=j <;> simp [he,d]
  have fact : signedMatrix F a = U*(diagonal d*V) := by
    rw [signedMatrix,dd,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.mul_smul,Matrix.one_mul,← Matrix.mul_assoc,← rep,uv]
  have rt : (signedMatrix F a).charpoly.roots = Finset.univ.val.map d := by
    rw [fact, Matrix.charpoly_mul_comm,Matrix.mul_assoc,vu,Matrix.mul_one,Matrix.charpoly_diagonal]
    simpa only [Multiset.map_map,Function.comp_def,Finset.prod] using
      Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)
  refine rt.trans ?_
  have hv : Finset.univ.val.map H.eigenvalues = (List.ofFn H.eigenvalues₀ : Multiset ℝ) := by
    have r := H.roots_charpoly_eq_eigenvalues.symm.trans H.roots_charpoly_eq_eigenvalues₀
    change Finset.univ.val.map H.eigenvalues = Finset.univ.val.map H.eigenvalues₀ at r
    rw [Fin.univ_val_map] at r
    exact r
  rw [← hv,Multiset.map_map]
  rfl

private lemma signedThirdSum_eq {n} (F : Finset (KSub n 3)) (a : ℝ) (s result : List ℝ)
    (hs : List.ofFn (gram_psd F).1.eigenvalues₀=s)
    (perm : (s.map (fun x => a*x+(-3*a))).Perm result) (order : result.Pairwise (·≥·)) :
    signedThirdSum F a = (result.take 3).sum := by
  have eqm : (List.ofFn (signedHermitian F a).eigenvalues₀ : Multiset ℝ) = result := by
    have roots := (signedHermitian F a).roots_charpoly_eq_eigenvalues₀.symm
    change Finset.univ.val.map (signedHermitian F a).eigenvalues₀ = _ at roots
    rw [Fin.univ_val_map] at roots
    rw [roots,signedRoots,hs,Multiset.map_coe]
    exact Multiset.coe_eq_coe.mpr perm
  have eq := (Multiset.coe_eq_coe.mp eqm).eq_of_pairwise' (r := (·≥·))
    (signedHermitian F a).eigenvalues₀_antitone.sortedGE_ofFn.pairwise order
  unfold signedThirdSum
  rw [eq]

/-- Both signed third sums are exactly seven for each of the three exceptional families. -/
theorem exceptional_signed_third_sums (i : Fin 3) :
    signedThirdSum (exceptionalTriangleFamily i) 1 = 7 ∧
    signedThirdSum (exceptionalTriangleFamily i) (-1) = 7 := by
  let P (F : Finset (KSub 6 3)) := signedThirdSum F 1=7 ∧ signedThirdSum F (-1)=7
  change P _
  fin_cases i
  · change P family1719
    constructor
    · rw [signedThirdSum_eq _ 1 _ [3, 2, 2, 1, -1, -2, -2, -3] family1719Spectrum (by norm_num) (by norm_num)]
      norm_num
    · rw [signedThirdSum_eq _ (-1) _ [3, 2, 2, 1, -1, -2, -2, -3] family1719Spectrum (by
        apply List.Perm.trans (List.reverse_perm _).symm
        norm_num) (by norm_num)]
      norm_num
  · change P family1215
    constructor
    · rw [signedThirdSum_eq _ 1 _ [3, 2, 2, 1, -1, -2, -2, -3] family1215Spectrum (by norm_num) (by norm_num)]
      norm_num
    · rw [signedThirdSum_eq _ (-1) _ [3, 2, 2, 1, -1, -2, -2, -3] family1215Spectrum (by
        apply List.Perm.trans (List.reverse_perm _).symm
        norm_num) (by norm_num)]
      norm_num
  · change P family1151
    constructor
    · rw [signedThirdSum_eq _ 1 _ [3, 3, 1, 0, 0, -2, -2, -3] family1151Spectrum (by norm_num) (by norm_num)]
      norm_num
    · rw [signedThirdSum_eq _ (-1) _ [3, 2, 2, 0, 0, -1, -3, -3] family1151Spectrum (by
        apply List.Perm.trans (List.reverse_perm _).symm
        norm_num) (by norm_num)]
      norm_num

/-! ## Higher-dimensional pseudomanifolds and 3-manifolds -/

private lemma degree_cap_general {n r : ℕ} (F : Finset (KSub n (r+1)))
    (h : ∀ e, ridgeDegree F e ≤ 2) :
    (twiceRidgePairs F : ℝ) ≤ ((r : ℝ) + 1) * F.card := by
  have ht := total_degree F
  calc _ = ∑ e, ((ridgeDegree F e * (ridgeDegree F e - 1) : ℕ) : ℝ) := by simp [twiceRidgePairs]
       _ ≤ ∑ e, (ridgeDegree F e : ℝ) := by
         apply Finset.sum_le_sum
         intro e _
         have hd := h e
         exact_mod_cast (show ridgeDegree F e * (ridgeDegree F e - 1) ≤ ridgeDegree F e by
           have := Nat.sub_le_sub_right hd 1
           simpa using Nat.mul_le_mul_left (ridgeDegree F e) this)
       _ = _ := by linarith

/-- Every r-pseudomanifold (ridge degree at most two) satisfies Lew's inequality whenever r + 3 ≤ 2k. -/
theorem lew_pseudomanifold_high_indices_general {n r : ℕ} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : r + 3 ≤ 2 * k) :
    sumTopEigs F k ≤ F.card + r * (k : ℝ) + (k.choose 2 : ℝ) := by
  have h := lew_from_ridge_density F k (by
    have hk' : (r : ℝ) + 3 ≤ 2 * (k : ℝ) := by exact_mod_cast hk
    nlinarith [degree_cap_general F cap,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) - ((r : ℝ) + 3))])
  linarith

/-- Every 3-dimensional pseudomanifold (tetrahedral family with triangle degree at most two,
including 3-manifolds with or without boundary) satisfies Lew's inequality at every positive index. -/
theorem lew_three_pseudomanifold_all_indices {n : ℕ} (F : Finset (KSub n 4))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 3 * (k : ℝ) + (k.choose 2 : ℝ) := by
  by_cases high : 3 ≤ k
  · exact lew_pseudomanifold_high_indices_general (r := 3) F cap k (by omega)
  have h : k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl
  · by_cases hn : 4 ≤ n
    · have h1 := lew_index_one_general (r := 3) (by decide) hn F
      norm_num [Nat.choose] at *
      linarith
    · have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t _ => hn (by
        have hc := Finset.card_le_univ t.val
        simpa only [Fintype.card_fin, t.property] using hc))
      subst F
      rw [saturated _ (by simp)]
      norm_num
  · by_cases hn : 4 ≤ n
    · have h2 := lew_second_index_general (r := 3) (by decide) hn F
      norm_num [Nat.choose] at *
      linarith
    · have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t _ => hn (by
        have hc := Finset.card_le_univ t.val
        simpa only [Fintype.card_fin, t.property] using hc))
      subst F
      rw [saturated _ (by simp)]
      norm_num

example (k : ℕ) (hk : 1 ≤ k) : sumTopEigs (Finset.univ : Finset (KSub 5 4)) k ≤
    ((Finset.univ : Finset (KSub 5 4)).card : ℝ) + 3 * (k : ℝ) + (k.choose 2 : ℝ) :=
  lew_three_pseudomanifold_all_indices _ (by decide) k hk

end LewAllDimensions

#print axioms LewAllDimensions.referee_face_charpoly
#print axioms LewAllDimensions.sorted_pad
#print axioms LewAllDimensions.referee_face_spectrum
#print axioms LewAllDimensions.rotated_plane_bound
#print axioms LewAllDimensions.ridge_variance
#print axioms LewAllDimensions.lew_ridge_moment_criterion
#print axioms LewAllDimensions.lew_from_ridge_density
#print axioms LewAllDimensions.lew_index_one_general
#print axioms LewAllDimensions.lew_from_ridge_density_ratio
#print axioms LewAllDimensions.surface_from_three
#print axioms LewAllDimensions.sum_support_cap
#print axioms LewAllDimensions.second_of_half_density
#print axioms LewAllDimensions.lew_pseudomanifold_all_indices
#print axioms LewAllDimensions.sharp_cone_sum
#print axioms LewAllDimensions.lew_second_index_general
#print axioms LewAllDimensions.diamond_cone_sharp
#print axioms LewAllDimensions.lew_edge_degree_three_from_four
#print axioms LewAllDimensions.lew_third_index_edge_degree_three_large
#print axioms LewAllDimensions.lew_five_vertices_all_indices
#print axioms LewAllDimensions.three_page_book_witness
#print axioms LewAllDimensions.diamond_triple_junction
#print axioms LewAllDimensions.lew_six_vertices_all_indices
#print axioms LewAllDimensions.equal_link_mode_bound
#print axioms LewAllDimensions.lew_equal_link_suspension
#print axioms LewAllDimensions.lew_third_index_edge_degree_three
#print axioms LewAllDimensions.lew_edge_degree_three_all_indices
#print axioms LewAllDimensions.exceptional_signed_third_sums
#print axioms LewAllDimensions.lew_pseudomanifold_high_indices_general
#print axioms LewAllDimensions.lew_three_pseudomanifold_all_indices
