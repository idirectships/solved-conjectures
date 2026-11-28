import Mathlib

/-!
# All-index Lew bounds for simplicial pseudomanifolds through dimension fifteen

The operator and general first, second and high-index proofs are inherited from
the LewAllDimensions development. The new argument starts at "Simplex cliques".
See paper.tex for the signed clique, walk-count and scalar certificate arguments.
Source conjecture: A. Lew, arXiv:2508.04209v1, Conjecture 1.5.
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

theorem rotated_plane_bound {c s p q W Y d m : ℝ}
    (unit : c^2 + s^2 = 1) (plane : W + Y ≤ m)
    (rankOne : Y - q^2 ≤ m - d) (bessel : p^2 + q^2 ≤ d) :
    c^2 + 2*c*s*p + s^2*W + Y ≤ m + 1 := by
  nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr plane),
    mul_nonneg (sq_nonneg c) (sub_nonneg.mpr rankOne),
    mul_nonneg (sq_nonneg c) (sub_nonneg.mpr bessel),
    sq_nonneg (s-c*p), congrArg (· * (m+1-Y)) unit]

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

def ridgeDegree {n r : ℕ} (F : Finset (KSub n (r+1))) (e : KSub n r) : ℕ :=
  (F.filter (fun t => e.val ⊆ t.val)).card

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

private def through {n r : ℕ} (F : Finset (KSub n (r+1))) (v : Fin n) :=
  F.filter (fun t => v ∈ t.val)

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

/-- Facets adjacent to a given facet by a one-vertex exchange. -/
def neighbors {n r : ℕ} (F : Finset (KSub n (r+1))) (u : KSub n (r+1)) :=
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

private noncomputable def mode {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (h : M.IsHermitian) (i : Fin (Fintype.card ι)) : ι → ℝ :=
  (h.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i)).ofLp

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

theorem lew_pseudomanifold_high_indices_general {n r : ℕ} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : r + 3 ≤ 2 * k) :
    sumTopEigs F k ≤ F.card + r * (k : ℝ) + (k.choose 2 : ℝ) := by
  have h := lew_from_ridge_density F k (by
    have hk' : (r : ℝ) + 3 ≤ 2 * (k : ℝ) := by exact_mod_cast hk
    nlinarith [degree_cap_general F cap,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) F.card) (by linarith : (0 : ℝ) ≤ 2 * (k : ℝ) - ((r : ℝ) + 3))])
  linarith

/-! ## Simplex cliques and common neighbors -/

/-- Selected facets lying in a prescribed simplex. -/
def simplexFacets {n r} (F : Finset (KSub n (r+1))) (S : Finset (Fin n)) :=
  F.filter (fun u => u.val ⊆ S)

private lemma neighbor_ne {n r} {F : Finset (KSub n (r+1))} {u f} (h : f ∈ neighbors F u) :
    f ≠ u := by
  rintro rfl
  simp [neighbors] at h

private lemma unique_across {n r} {F : Finset (KSub n (r+1))}
    (cap : ∀ e, ridgeDegree F e ≤ 2) {u f g : KSub n (r+1)} (hu : u ∈ F)
    (hf : f ∈ neighbors F u) (hg : g ∈ neighbors F u) {x : Fin n}
    (hxf : x ∈ u.val \ f.val) (hxg : x ∈ u.val \ g.val) : f = g := by
  have hx := (Finset.mem_sdiff.mp hxf).1
  let e : KSub n r := ⟨u.val.erase x, by rw [Finset.card_erase_of_mem hx,u.property]; omega⟩
  have sub (w : KSub n (r+1)) (hw : w ∈ neighbors F u) (h : x ∈ u.val \ w.val) : e.val ⊆ w.val := by
    have one := (Finset.mem_filter.mp hw).2
    have eq := Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h) (by simpa using one.le)
    intro y hy
    by_contra no
    have mem : y ∈ u.val \ w.val := Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hy).2,no⟩
    exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp (eq.symm ▸ mem))
  by_contra hfg
  have hs : ({f,g,u} : Finset _) ⊆ F.filter (fun w => e.val ⊆ w.val) := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,Finset.mem_filter]
    exact ⟨⟨(Finset.mem_filter.mp hf).1,sub f hf hxf⟩,⟨(Finset.mem_filter.mp hg).1,sub g hg hxg⟩,
      hu,Finset.erase_subset ..⟩
  have hc := Finset.card_le_card hs
  change _ ≤ ridgeDegree F e at hc
  simp [hfg,neighbor_ne hf,neighbor_ne hg] at hc
  exact (by have := cap e; omega)

/-- An exterior facet has at most one neighbor among the facets supported on S. -/
theorem sphere_clique_outside {n r} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (S : Finset (Fin n)) (u : KSub n (r+1))
    (hu : u ∈ F) (hout : ¬ u.val ⊆ S) :
    (neighbors F u ∩ simplexFacets F S).card ≤ 1 := by
  obtain ⟨x,hx,no⟩ := Finset.not_subset.mp hout
  apply Finset.card_le_one.mpr
  intro f hf g hg
  obtain ⟨af,sf⟩ := Finset.mem_inter.mp hf
  obtain ⟨ag,sg⟩ := Finset.mem_inter.mp hg
  exact unique_across cap hu af ag (Finset.mem_sdiff.mpr ⟨hx,fun h => no ((Finset.mem_filter.mp sf).2 h)⟩)
    (Finset.mem_sdiff.mpr ⟨hx,fun h => no ((Finset.mem_filter.mp sg).2 h)⟩)

/-- A triangle of adjacent facets is supported on the union of either adjacent pair. -/
theorem sphere_clique_triangle {n r} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) {u v w : KSub n (r+1)}
    (hw : w ∈ F) (huv : u ≠ v) (hu : u ∈ neighbors F w) (hv : v ∈ neighbors F w) :
    w.val ⊆ u.val ∪ v.val := by
  by_contra no
  have h := Finset.card_le_one.mp (sphere_clique_outside F cap _ w hw no)
  exact huv (h _ (Finset.mem_inter.mpr ⟨hu,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1,
    Finset.subset_union_left⟩⟩) _ (Finset.mem_inter.mpr ⟨hv,Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hv).1,Finset.subset_union_right⟩⟩))

/-- Two distinct nonadjacent facets have at most two common neighbors. -/
theorem two_common_neighbors {n r} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) {u v : KSub n (r+1)}
    (hu : u ∈ F) (hne : u ≠ v) (hn : (u.val \ v.val).card ≠ 1) :
    (neighbors F u ∩ neighbors F v).card ≤ 2 := by
  classical
  let C := neighbors F u ∩ neighbors F v
  by_cases hC : C.Nonempty
  · have hd : 2 ≤ (u.val \ v.val).card := by
      have nz : (u.val \ v.val).card ≠ 0 := by
        intro z
        have hs := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp z)
        exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hs (by rw [u.property,v.property])))
      omega
    have ex (f) (hf : f ∈ C) : ∃ x ∈ u.val \ v.val, x ∈ u.val \ f.val := by
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hf
      have h1 := (Finset.mem_filter.mp ha).2
      have h2 := (Finset.mem_filter.mp hb).2
      rw [diff_sym v f] at h2
      obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h1
      have mem : x ∈ u.val \ f.val := hx ▸ Finset.mem_singleton_self _
      refine ⟨x,Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp mem).1,?_⟩,mem⟩
      intro hxv
      have sub : u.val \ v.val ⊆ f.val \ v.val := by
        intro y hy
        obtain ⟨hyu,hyv⟩ := Finset.mem_sdiff.mp hy
        refine Finset.mem_sdiff.mpr ⟨?_,hyv⟩
        by_contra hyf
        have he := Finset.mem_sdiff.mpr ⟨hyu,hyf⟩
        exact hyv ((Finset.mem_singleton.mp (hx ▸ he)) ▸ hxv)
      have := Finset.card_le_card sub
      omega
    obtain ⟨f,hf⟩ := hC
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hf
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    have dist := diff_triangle u.val f.val v.val
    rw [← diff_sym v f] at dist
    change C.card ≤ 2
    apply le_trans (b := (u.val \ v.val).card) _ (by omega)
    have chooseAll (w : KSub n (r+1)) : ∃ x, w ∈ C → x ∈ u.val \ v.val ∧ x ∈ u.val \ w.val := by
      by_cases hw : w ∈ C
      · obtain ⟨x,hx,hy⟩ := ex w hw
        exact ⟨x,fun _ => ⟨hx,hy⟩⟩
      · obtain ⟨x,_,_⟩ := ex f hf
        exact ⟨x,fun h => (hw h).elim⟩
    choose label spec using chooseAll
    exact Finset.card_le_card_of_injOn label (fun w hw => (spec w hw).1) (by
      intro a ha b hb eq
      exact unique_across cap hu (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1
        (spec a ha).2 (eq ▸ (spec b hb).2))
  · change C.card ≤ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hC]

/-! ## Ordered walks of length two -/

private lemma adj_flip {n r} {F : Finset (KSub n (r+1))} {i j} (hi : i ∈ F) (hj : j ∈ F) :
    i ∈ neighbors F j ↔ j ∈ neighbors F i := by simp [neighbors,hi,hj,diff_sym j i]

private lemma adjacent_count {n r} (F : Finset (KSub n (r+1))) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (c : ℕ) (mx : ∀ S : KSub n (r+2), (simplexFacets F S.val).card ≤ c)
    {i j} (hi : i ∈ F) (hj : j ∈ neighbors F i) :
    (neighbors F i ∩ neighbors F j).card + 2 ≤ c := by
  have hh := Finset.mem_filter.mp hj
  have hij : i ≠ j := by rintro rfl; simp [neighbors] at hj
  let S : KSub n (r+2) := ⟨i.val ∪ j.val,by
    have := Finset.card_union_add_card_inter i.val j.val
    have := Finset.card_sdiff_add_card_inter i.val j.val
    rw [i.property,j.property] at *; omega⟩
  let C := neighbors F i ∩ neighbors F j
  have sub : insert i (insert j C) ⊆ simplexFacets F S.val := by
    simp only [Finset.insert_subset_iff]
    refine ⟨Finset.mem_filter.mpr ⟨hi,Finset.subset_union_left⟩,
      Finset.mem_filter.mpr ⟨hh.1,Finset.subset_union_right⟩,?_⟩
    intro w hw
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hw
    have hwF := (Finset.mem_filter.mp ha).1
    exact Finset.mem_filter.mpr ⟨hwF,sphere_clique_triangle F cap hwF hij
      ((adj_flip hi hwF).mpr ha) ((adj_flip hh.1 hwF).mpr hb)⟩
  have hc := (Finset.card_le_card sub).trans (mx S)
  simpa [C,hij,neighbors, Nat.add_assoc] using hc

/-- Counting ordered walks of length two, with a separate bound for adjacent endpoints. -/
theorem clique_path_bound {n r} (F : Finset (KSub n (r+1))) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (c : ℕ) (mx : ∀ S : KSub n (r+2), (simplexFacets F S.val).card ≤ c) :
    (twiceRidgePairs F : ℝ)^2 ≤ F.card*((c-3 : ℝ)*twiceRidgePairs F + 2*F.card*(F.card-1)) := by
  classical
  let a (i j : KSub n (r+1)) : ℝ := if j ∈ neighbors F i then 1 else 0
  let d (i : KSub n (r+1)) : ℝ := (neighbors F i).card
  have row (i) : ∑ j ∈ F, a i j = d i := by
    simp only [a,d,Finset.sum_boole,Finset.filter_mem_eq_inter]
    rw [Finset.inter_eq_right.mpr (show neighbors F i ⊆ F from Finset.filter_subset ..)]
  have symm (i) (hi : i ∈ F) (j) (hj : j ∈ F) : a i j = a j i := by
    simp only [a,adj_flip hi hj]
  have total : ∑ i ∈ F, d i = twiceRidgePairs F := by dsimp [d]; exact_mod_cast adjacency_sum F
  have codeg (i j) : ∑ w ∈ F, a i w*a j w = ((neighbors F i ∩ neighbors F j).card : ℝ) := by
    have term (w) : a i w * a j w = if w ∈ neighbors F i ∩ neighbors F j then 1 else 0 := by
      by_cases h : w ∈ neighbors F i <;> by_cases g : w ∈ neighbors F j <;> simp [a,h,g]
    simp_rw [term]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr
      (Finset.inter_subset_left.trans (show neighbors F i ⊆ F from Finset.filter_subset ..))]
  have per (i) (hi : i ∈ F) (j) (hj : j ∈ F) :
      ∑ w ∈ F, a i w*a j w ≤ 2 + (if i=j then d i-2 else 0) + ((c:ℝ)-4)*a i j := by
    rw [codeg]
    by_cases eq : i=j
    · subst j; simp [a,d,neighbors]
    by_cases edge : j ∈ neighbors F i
    · have h := adjacent_count F cap c mx hi edge
      have h' : ((neighbors F i ∩ neighbors F j).card : ℝ)+2 ≤ c := by exact_mod_cast h
      simp [eq,a,edge]; linarith
    · have hn : (i.val \ j.val).card ≠ 1 := fun h => edge (Finset.mem_filter.mpr ⟨hj,h⟩)
      simpa [eq,a,edge] using (show ((neighbors F i ∩ neighbors F j).card : ℝ) ≤ 2 by
        exact_mod_cast two_common_neighbors F cap hi eq hn)
  have layer (i) (hi : i ∈ F) :
      ∑ j ∈ F, ∑ w ∈ F, a i w*a j w ≤ 2*F.card + (d i-2) + ((c:ℝ)-4)*d i := by
    apply (Finset.sum_le_sum (fun j hj => per i hi j hj)).trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,row]
    simp [hi,mul_comm]
  have walk (i) : ∑ j ∈ F, ∑ w ∈ F, a i w*a j w = ∑ w ∈ F, a i w*d w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.mul_sum, ← row]
    congr 1
    exact Finset.sum_congr rfl fun j hj => symm j hj w hw
  have walks : ∑ i ∈ F, ∑ w ∈ F, a i w*d w = ∑ w ∈ F, (d w)^2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w hw
    rw [← Finset.sum_mul,sq,← row w]
    congr 1
    exact Finset.sum_congr rfl fun i hi => symm i hi w hw
  have bound := Finset.sum_le_sum (fun i hi => layer i hi)
  simp_rw [walk] at bound
  rw [walks] at bound
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,total] at bound
  have cs := Finset.sum_mul_sq_le_sq_mul_sq F (fun _ => (1:ℝ)) d
  simp [total] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left (by linarith only [bound]) (by positivity))

/-! ## Deleting simplex cliques -/

private def between {n r} (P Q : Finset (KSub n (r+1))) :=
  ∑ u ∈ P, (neighbors Q u).card

private lemma between_swap {n r} (P Q : Finset (KSub n (r+1))) : between P Q = between Q P := by
  simp only [between,neighbors,Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by rw [diff_sym j i]

private lemma restrict_degree {n r} {P F : Finset (KSub n (r+1))} (sub : P ⊆ F)
    (cap : ∀ e, ridgeDegree F e ≤ 2) : ∀ e, ridgeDegree P e ≤ 2 := fun e =>
  (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (cap e)

private lemma complete_nat {n r} (F : Finset (KSub n (r+1))) :
    twiceRidgePairs F ≤ F.card*(F.card-1) := by
  by_cases pos : 1 ≤ F.card
  · exact_mod_cast (show (twiceRidgePairs F:ℝ) ≤ F.card*((F.card-1:ℕ):ℝ) by
      simpa [Nat.cast_sub pos] using pairs_le_complete F)
  · have emp := Finset.card_eq_zero.mp (show F.card = 0 by omega)
    simp [emp,twiceRidgePairs,ridgeDegree]

private lemma bounded_clique_size {n r} (F : Finset (KSub n (r+1))) (S : KSub n (r+2)) :
    (simplexFacets F S.val).card ≤ r+2 := by
  have h := Finset.sum_le_univ_sum_of_nonneg (s:=F) (f:=fun i => Cmat n (r+1) i S)
    (fun i => by unfold Cmat; split <;> norm_num)
  rw [Cmat_col_sum] at h
  simp only [Cmat,Finset.sum_boole] at h
  change (F.filter _).card ≤ r+2
  exact_mod_cast (show (((F.filter (fun i => i.val ⊆ S.val)).card):ℝ) ≤ (r:ℝ)+2 by
    push_cast at h; linarith)

/-- Removing the facets in a simplex costs at most two ordered cross incidences per exterior facet. -/
theorem simplex_peel_bound {n r} (F : Finset (KSub n (r+1))) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (S : KSub n (r+2)) :
    let U := simplexFacets F S.val
    let G := F \ U
    twiceRidgePairs F ≤ U.card*(U.card-1) + 2*G.card + twiceRidgePairs G := by
  classical
  let U := simplexFacets F S.val
  let G := F \ U
  have sub : U ⊆ F := Finset.filter_subset ..
  have disj : Disjoint U G := Finset.disjoint_sdiff
  have un : U ∪ G = F := Finset.union_sdiff_of_subset sub
  have split (Q) : between F Q = between U Q + between G Q := by
    unfold between
    conv_lhs => arg 1; rw [← un]
    exact Finset.sum_union disj
  have split' (Q) : between Q F = between Q U + between Q G := by
    simpa only [between_swap Q F,between_swap Q U,between_swap Q G] using split Q
  have cross : between G U ≤ G.card := by
    have row (i) (hi : i ∈ G) : (neighbors U i).card ≤ 1 := by
      obtain ⟨hiF,hiU⟩ := Finset.mem_sdiff.mp hi
      have eq : neighbors U i = neighbors F i ∩ simplexFacets F S.val := by
        ext j; simp [neighbors,U,simplexFacets,and_comm,and_left_comm]
      rw [eq]
      exact sphere_clique_outside F cap _ i hiF (fun h => hiU (Finset.mem_filter.mpr ⟨hiF,h⟩))
    simpa [between] using Finset.sum_le_sum (s:=G) row
  have diag (P : Finset (KSub n (r+1))) : between P P = twiceRidgePairs P := adjacency_sum P
  change _ ≤ U.card*(U.card-1)+2*G.card+twiceRidgePairs G
  rw [← diag F,split,split',split',diag U,diag G,between_swap U G]
  have := complete_nat U
  omega

private lemma max_peel {n r} (F : Finset (KSub n (r+1))) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (S : KSub n (r+2)) (mx : ∀ V : KSub n (r+2), (simplexFacets F V.val).card ≤ (simplexFacets F S.val).card) :
    let c := (simplexFacets F S.val).card
    let m := F.card
    let q := m-c
    ∃ b E₁ E₂ : ℕ, b ≤ c ∧ b ≤ q ∧
      twiceRidgePairs F ≤ c*(c-1)+2*q+E₁ ∧ E₁ ≤ q*(q-1) ∧
      E₁^2+3*q*E₁+2*q^2 ≤ q*b*E₁+2*q^3 ∧
      E₁ ≤ b*(b-1)+2*(q-b)+E₂ ∧ E₂ ≤ (q-b)*(q-b-1) ∧
      E₂^2+3*(q-b)*E₂+2*(q-b)^2 ≤ (q-b)*b*E₂+2*(q-b)^3 := by
  classical
  let U := simplexFacets F S.val
  let G := F \ U
  have gs : G ⊆ F := Finset.sdiff_subset
  have gc : G.card = F.card-U.card := Finset.card_sdiff_of_subset (Finset.filter_subset ..)
  obtain ⟨V,_,mv⟩ := Finset.exists_max_image Finset.univ (fun V : KSub n (r+2) =>
    (simplexFacets G V.val).card) ⟨S,Finset.mem_univ _⟩
  let W := simplexFacets G V.val
  let H := G \ W
  have hs : H ⊆ G := Finset.sdiff_subset
  have hc : H.card = G.card-W.card := Finset.card_sdiff_of_subset (Finset.filter_subset ..)
  have cm (A B : Finset (KSub n (r+1))) (ab : A ⊆ B) (Z : KSub n (r+2)) :
      (simplexFacets A Z.val).card ≤ (simplexFacets B Z.val).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ ab)
  have path (P : Finset (KSub n (r+1))) (hp : P ⊆ G) :
      (twiceRidgePairs P)^2+3*P.card*twiceRidgePairs P+2*P.card^2 ≤
      P.card*W.card*twiceRidgePairs P+2*P.card^3 := by
    have h := clique_path_bound P (restrict_degree (hp.trans gs) cap) W.card
      (fun Z => (cm P G hp Z).trans (mv Z (Finset.mem_univ _)))
    exact_mod_cast (show (twiceRidgePairs P:ℝ)^2+3*P.card*twiceRidgePairs P+2*(P.card:ℝ)^2 ≤
      P.card*W.card*(twiceRidgePairs P:ℝ)+2*(P.card:ℝ)^3 by linarith only [h])
  change ∃ b E₁ E₂, b ≤ U.card ∧ _
  refine ⟨W.card,twiceRidgePairs G,twiceRidgePairs H,(cm G F gs V).trans (mx V),?_⟩
  rw [← gc]
  refine ⟨Finset.card_le_card (Finset.filter_subset ..),simplex_peel_bound F cap S,complete_nat G,
    path G (fun _ h => h),?_⟩
  rw [← hc]
  exact ⟨simplex_peel_bound G (restrict_degree gs cap) V,complete_nat H,path H hs⟩

/-! ## A negative centered mode and the remaining second moment -/

/-- The last centered eigenvalue is at most one minus the number of facets in a simplex. -/
theorem simplex_least_mode {n r} (F : Finset (KSub n (r+1))) (S : KSub n (r+2))
    (hc : 0 < (simplexFacets F S.val).card) (b : Fin (Fintype.card F))
    (last : ∀ i, i ≤ b) :
    (gram_psd F).1.eigenvalues₀ b - ((r:ℝ)+1) ≤ 1 - ((simplexFacets F S.val).card : ℝ) := by
  classical
  let x (i : F) := Bmat n (r+1) i.val S
  let c : ℝ := (simplexFacets F S.val).card
  have square (i : F) : x i*x i = if i.val.val ⊆ S.val then 1 else 0 :=
    Bmat_sq_eq_Cmat _ _
  have norm : x ⬝ᵥ x = c := by
    simp only [dotProduct,square]
    rw [← Finset.sum_subtype F (fun _ => Iff.rfl) (fun i => if i.val ⊆ S.val then (1:ℝ) else 0)]
    simp [c,simplexFacets]
  have row (i : F) (hi : i.val.val ⊆ S.val) : (gram F *ᵥ x) i = ((r:ℝ)+2-c)*x i := by
    have ent (j : F) : gram F i j * x j =
        (if j=i then ((r:ℝ)+2)*x i else 0) - x i*(x j*x j) := by
      by_cases eq : j=i
      · subst j; rw [if_pos rfl,gram_diag,square i,if_pos hi]; ring
      rw [if_neg eq]
      by_cases hj : j.val.val ⊆ S.val
      · have ne : i.val ≠ j.val := fun h => eq (Subtype.ext h.symm)
        change kernel i.val j.val*x j = _
        rw [kernel_upper ne S hi hj]
        change -(x i*x j)*x j = _
        ring
      · have z : x j = 0 := Bmat_eq_zero_of_not_sub _ _ hj
        rw [z]; ring
    change ∑ j, gram F i j * x j = _
    simp_rw [ent]
    rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_univ _),← Finset.mul_sum]
    change _ - x i*(x ⬝ᵥ x) = _
    rw [norm]; ring
  have quad : x ⬝ᵥ (gram F *ᵥ x) = ((r:ℝ)+2-c)*c := by
    conv_rhs => rhs; rw [← norm]
    unfold dotProduct
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hs : i.val.val ⊆ S.val
    · rw [row i hs]; ring
    · rw [show x i=0 from Bmat_eq_zero_of_not_sub _ _ hs]; ring
  let h := (gram_psd F).1
  obtain ⟨h1,h2⟩ := mode_expansion h x
  have low := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_right (h.eigenvalues₀_antitone (last i)) (sq_nonneg (mode h i ⬝ᵥ x)))
  rw [← Finset.mul_sum,h1,h2,norm,quad] at low
  have pos : 0 < c := by dsimp [c]; exact_mod_cast hc
  have := le_of_mul_le_mul_right low pos
  change h.eigenvalues₀ b - _ ≤ 1-c
  linarith

private lemma split_energy {ι : Type} [Fintype ι] [DecidableEq ι] (x : ι → ℝ)
    (H : Finset ι) (b : ι) (hb : b ∉ H) (zero : ∑ i, x i = 0)
    (T L : ℝ) (hT : T < ∑ i ∈ H, x i) (low : x b ≤ -L)
    (k q : ℝ) (hk : 0 < k) (hq : 0 < q)
    (hc : (H.card : ℝ) = k) (qc : ((Hᶜ.erase b).card : ℝ) = q)
    (hTpos : 0 < T) (hL : L ≤ T) (strength : T ≤ L*(q+1)) :
    T^2*q+k*L^2*q+k*(T-L)^2 < (∑ i, (x i)^2)*k*q := by
  classical
  let a := T/k
  let d := (L-T)/q
  have ha : 0 < a := div_pos hTpos hk
  have hd : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hL) hq.le
  have hl : 0 ≤ L+d := by
    dsimp [d]
    have z : -L ≤ (L-T)/q := (le_div_iff₀ hq).mpr (by nlinarith only [strength])
    linarith
  let J := Hᶜ.erase b
  have splitSum (f : ι → ℝ) : ∑ i ∈ H, f i + ∑ i ∈ J, f i + f b = ∑ i, f i := by
    rw [add_assoc,Finset.sum_erase_add _ _ (Finset.mem_compl.mpr hb),Finset.sum_add_sum_compl]
  have tangent (A : Finset ι) (s : ℝ) :
      2*s*(∑ i ∈ A, x i) - A.card*s^2 ≤ ∑ i ∈ A, (x i)^2 := by
    have t := Finset.sum_nonneg (s := A) (fun i _ => sq_nonneg (x i-s))
    simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at t
    linarith
  have top := tangent H a
  have mid := tangent J d
  rw [hc] at top
  change (J.card : ℝ) = q at qc
  rw [qc] at mid
  have sums := splitSum x
  rw [zero] at sums
  have sqs := splitSum (fun i => (x i)^2)
  have gap := mul_lt_mul_of_pos_left hT (show 0 < 2*(a-d) by linarith)
  have bot := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*(L+d) by linarith)
  have cancel := congrArg (fun y : ℝ => 2*d*y) sums
  have energy : 2*a*T - 2*d*T + 2*(L+d)*L - k*a^2-q*d^2-L^2 < ∑ i, (x i)^2 := by
    nlinarith only [top,mid,sqs,gap,bot,sq_nonneg (x b+L),cancel]
  have scale := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right energy hk) hq
  apply lt_of_eq_of_lt _ scale
  dsimp [a,d]
  field_simp
  ring

/-! ## Integer bounds on the remaining index window -/

private def target (m k : ℕ) := m-k+k.choose 2
private def threshold (m k c : ℕ) :=
  let T := target m k
  let L := c-1
  let q := m-k-1
  let basic := m*T^2 / (k*(m-k))
  if 1 ≤ c ∧ 0 < q ∧ L ≤ T ∧ T ≤ L*(m-k) then
    max basic ((T^2*q + k*L^2*q + k*(T-L)^2)/(k*q))
  else basic

private def exceeds (m c a : ℕ) : Bool :=
  decide (a > m*(m-1) ∨ (m*c ≤ 2*a+3*m ∧ m*c*a+2*m^3 < a^2+3*m*a+2*m^2))

private def accepted (m k c : ℕ) : Bool :=
  let a := threshold m k c + 1
  let q := m-c
  let a₁ := a-(c*(c-1)+2*q)
  decide (a > 16*m) || exceeds m c a ||
    decide (∀ b : Fin 18, b.val ≤ c → b.val ≤ q →
      exceeds q b.val a₁ || exceeds (q-b.val) b.val (a₁-(b.val*(b.val-1)+2*(q-b.val))))

private lemma below (m c E a : ℕ) (ha : a ≤ E) (hc : E ≤ m*(m-1))
    (hp : E^2+3*m*E+2*m^2 ≤ m*c*E+2*m^3) : exceeds m c a = false := by
  simp only [exceeds,decide_eq_false_iff_not]
  rintro (h | ⟨s,t⟩)
  · omega
  · have inc := Nat.mul_le_mul_right (E-a) s
    have eq := Nat.sub_add_cancel ha
    zify at hp t inc eq ⊢
    nlinarith only [hp,t,inc,congrArg (fun y : ℤ => y*(2*(a:ℤ)+3*(m:ℤ)-m*c)) eq,
      sq_nonneg ((E:ℤ)-a)]

-- The finite table has only facet counts, indices and simplex sizes.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem scalar_table :
    ∀ k : Fin 9, 3 ≤ k.val → ∀ m : Fin 129, k.val < m.val → m.val < 16*k.val →
      ∀ c : Fin 18, c.val ≤ m.val → accepted m.val k.val c.val = true := by decide +kernel

private lemma scalar_alternative (m k c E : ℕ) (hk : 3 ≤ k ∧ k ≤ 8)
    (hm : k < m ∧ m < 16*k) (hc : c ≤ m) (cd : c ≤ 17)
    (deg : E ≤ 16*m) (complete : E ≤ m*(m-1))
    (paths : E^2 + 3*m*E + 2*m^2 ≤ m*c*E + 2*m^3)
    (peel : let q := m-c
      ∃ b E₁ E₂ : ℕ, b ≤ c ∧ b ≤ q ∧ E ≤ c*(c-1)+2*q+E₁ ∧ E₁ ≤ q*(q-1) ∧
      E₁^2+3*q*E₁+2*q^2 ≤ q*b*E₁+2*q^3 ∧
      E₁ ≤ b*(b-1)+2*(q-b)+E₂ ∧ E₂ ≤ (q-b)*(q-b-1) ∧
      E₂^2+3*(q-b)*E₂+2*(q-b)^2 ≤ (q-b)*b*E₂+2*(q-b)^3) :
    E*k*(m-k) ≤ m*(target m k)^2 ∨
    (0 < c ∧ k+1 < m ∧ c-1 ≤ target m k ∧ target m k ≤ (c-1)*(m-k) ∧
      E*k*(m-k-1) ≤ (target m k)^2*(m-k-1) + k*(c-1)^2*(m-k-1) + k*(target m k-(c-1))^2) := by
  have cert := scalar_table ⟨k,by omega⟩ hk.1 ⟨m,by omega⟩ hm.1 hm.2 ⟨c,by omega⟩ hc
  let a := threshold m k c + 1
  have bound : E ≤ threshold m k c := by
    by_contra! h
    have ha : a ≤ E := h
    let q := m-c
    let a₁ := a-(c*(c-1)+2*q)
    obtain ⟨b,E₁,E₂,bc,bq,p₀,h₁,w₁,p₁,h₂,w₂⟩ := peel
    have lo₁ : a₁ ≤ E₁ := by dsimp [a₁,q]; omega
    have lo₂ : a₁-(b*(b-1)+2*(q-b)) ≤ E₂ := by omega
    have ae : ¬ a > 16*m := by omega
    have cert' : decide (a > 16*m) || exceeds m c a ||
      decide (∀ j : Fin 18, j.val ≤ c → j.val ≤ q →
        exceeds q j.val a₁ || exceeds (q-j.val) j.val (a₁-(j.val*(j.val-1)+2*(q-j.val)))) := cert
    simp only [decide_eq_false ae,below m c E a ha complete paths,Bool.false_or,decide_eq_true_eq] at cert'
    have no := cert' ⟨b,by omega⟩ bc bq
    change (exceeds q b a₁ || exceeds (q-b) b _) = true at no
    rw [below q b E₁ _ lo₁ h₁ w₁,below (q-b) b E₂ _ lo₂ h₂ w₂] at no
    contradiction
  have bpos : 0 < k*(m-k) := Nat.mul_pos (by omega) (by omega)
  dsimp only [threshold] at bound
  split at bound
  · rename_i hs
    rcases le_max_iff.mp bound with h | h
    · left; rw [mul_assoc]; exact (Nat.le_div_iff_mul_le bpos).mp h
    · right
      refine ⟨by omega,by omega,hs.2.2.1,hs.2.2.2,?_⟩
      rw [mul_assoc]
      exact (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hs.2.1)).mp h
  · left; rw [mul_assoc]; exact (Nat.le_div_iff_mul_le bpos).mp bound

/-! ## All positive indices -/

private lemma middle_indices {n r} (F : Finset (KSub n (r+1))) (cap : ∀ e, ridgeDegree F e ≤ 2)
    (hr : r ≤ 15) (k : ℕ) (hk : 3 ≤ k ∧ k ≤ 8) :
    sumTopEigs F k ≤ F.card + r*(k:ℝ) + (k.choose 2 : ℝ) := by
  classical
  let m := F.card
  let E := twiceRidgePairs F
  have choose : k ≤ k.choose 2 := by obtain ⟨_,_⟩ := hk; interval_cases k <;> decide
  have kr : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hchoose : (k:ℝ) ≤ k.choose 2 := by exact_mod_cast choose
  by_cases sat : m ≤ k
  · rw [saturated F sat]
    have h : (F.card:ℝ) ≤ k := by exact_mod_cast sat
    nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
  have km : k ≤ m := by omega
  have km' : (k:ℝ) ≤ m := by exact_mod_cast km
  let T := target m k
  have valT : (T:ℝ) = m - (k:ℝ) + k.choose 2 := by simp [T,target,Nat.cast_sub km]
  have mT : (m:ℝ) ≤ T := by linarith
  have deg : (E:ℝ) ≤ 16*m := by
    have h : (r:ℝ) ≤ 15 := by exact_mod_cast hr
    nlinarith only [degree_cap_general F cap, mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m),
      show F.card = m from rfl, show twiceRidgePairs F = E from rfl]
  have basic (test : (E:ℝ)*k*(m-(k:ℝ)) ≤ m*(T:ℝ)^2) :
      sumTopEigs F k ≤ F.card + r*(k:ℝ) + (k.choose 2 : ℝ) := by
    rw [valT] at test
    linarith only [lew_ridge_moment_criterion F k test]
  by_cases large : 16*k ≤ m
  · apply basic
    have h : 16*(k:ℝ) ≤ m := by exact_mod_cast large
    calc (E:ℝ)*k*(m-(k:ℝ)) ≤ (16*m)*k*m :=
           mul_le_mul (mul_le_mul_of_nonneg_right deg kr.le) (by linarith)
             (by linarith) (by positivity)
         _ ≤ m*(T:ℝ)^2 := by
           nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (m:ℝ)),
             mul_le_mul_of_nonneg_left (mul_self_le_mul_self (Nat.cast_nonneg m) mT) (Nat.cast_nonneg m)]
  by_cases hn : r+2 ≤ n
  swap
  · have h := sum_support_cap F Finset.univ (fun _ => Finset.subset_univ _) k
    simp only [Finset.card_univ,Fintype.card_fin] at h
    have hn' : (n:ℝ) ≤ (r:ℝ)+1 := by exact_mod_cast (by omega : n ≤ r+1)
    change _ ≤ (m:ℝ)+_+_
    nlinarith [mul_le_mul_of_nonneg_left hn' kr.le]
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (show r+2 ≤ Finset.univ.card by simpa using hn)
  obtain ⟨S,_,top⟩ := Finset.exists_max_image Finset.univ
    (fun S : KSub n (r+2) => (simplexFacets F S.val).card) ⟨⟨s,hs⟩,Finset.mem_univ _⟩
  let c := (simplexFacets F S.val).card
  have path := clique_path_bound F cap c (fun U => top U (Finset.mem_univ _))
  change (E:ℝ)^2 ≤ (m:ℝ)*(_*E+2*m*(m-1)) at path
  have path' : (E:ℝ)^2+3*m*E+2*(m:ℝ)^2 ≤ m*c*E+2*(m:ℝ)^3 := by linarith only [path]
  have complete : E ≤ m*(m-1) := by
    have h := pairs_le_complete F
    change (E:ℝ) ≤ (m:ℝ)*((m:ℝ)-1) at h
    exact_mod_cast (show (E:ℝ) ≤ (m:ℝ)*((m-1:ℕ):ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; simpa using h)
  rcases scalar_alternative m k c E hk ⟨by omega,by omega⟩
    (Finset.card_le_card (Finset.filter_subset ..)) (by have := bounded_clique_size F S; change c ≤ r+2 at this; omega)
    (by exact_mod_cast deg) complete
    (by exact_mod_cast path') (max_peel F cap S (fun V => top V (Finset.mem_univ _))) with test | ⟨cp,gap,ltar,strong,test⟩
  · apply basic
    exact_mod_cast (show (E:ℝ)*k*(m-(k:ℝ)) ≤ m*(T:ℝ)^2 by
      simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub km] using
        (Nat.cast_le (α:=ℝ)).mpr test)
  let b : Fin (Fintype.card F) := ⟨m-1,by rw [Fintype.card_coe]; change m - 1 < m; omega⟩
  let H := Finset.univ.filter (fun i : Fin (Fintype.card F) => i.val < k)
  let x (i : Fin (Fintype.card F)) := (gram_psd F).1.eigenvalues₀ i - ((r:ℝ)+1)
  have cardH : H.card = k := initial_card (by simpa using km)
  have hb : b ∉ H := by simp only [H,Finset.mem_filter,Finset.mem_univ,true_and,b]; omega
  have hq : (Hᶜ.erase b).card = m-k-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hb),Finset.card_compl,cardH,Fintype.card_fin,
      Fintype.card_coe]
  have last := simplex_least_mode F S cp b (fun i => (show i.val ≤ m-1 by
    have h := i.isLt; have hc : Fintype.card F = m := Fintype.card_coe F; omega))
  change x b ≤ 1-(c:ℝ) at last
  have sumH : ∑ i ∈ H, x i = sumTopEigs F k - k*((r:ℝ)+1) := by
    simp only [x,Finset.sum_sub_distrib,Finset.sum_const,cardH,nsmul_eq_mul,sum_gram,H]
  obtain ⟨zero,squares⟩ := eigen_moments F
  by_contra! bad
  have tpos : 0 < (T:ℝ) := by linarith
  have g' : (k:ℝ)+1 < m := by exact_mod_cast gap
  have lval : ((c-1:ℕ):ℝ) = (c:ℝ)-1 := by rw [Nat.cast_sub cp,Nat.cast_one]
  have L : (c:ℝ)-1 ≤ T := by simpa only [lval] using (Nat.cast_le (α:=ℝ)).mpr ltar
  have strength : (T:ℝ) ≤ ((c:ℝ)-1)*((m:ℝ)-k) := by
    simpa only [Nat.cast_mul,lval,Nat.cast_sub km] using (Nat.cast_le (α:=ℝ)).mpr strong
  have qt : ((m-k-1:ℕ):ℝ) = (m:ℝ)-k-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m-k),Nat.cast_sub km,Nat.cast_one]
  have energy := split_energy x H b hb zero T ((c:ℝ)-1) (by
    rw [sumH,valT]; change (m:ℝ)+_+_ < _ at bad; linarith) (by linarith only [last])
    k ((m:ℝ)-k-1) kr (by linarith) (by exact_mod_cast cardH)
    (by rw [hq,qt]) tpos L (by linarith only [strength])
  change (∑ i, (x i)^2) = (E:ℝ) at squares
  rw [squares] at energy
  have upper := (Nat.cast_le (α:=ℝ)).mpr test
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,qt,Nat.cast_sub ltar,lval] at upper
  exact (not_lt_of_ge upper) energy

/-- Lew's inequality at every positive index in dimensions two through fifteen. -/
theorem lew_pseudomanifold_all_indices_through_fifteen {n r} (F : Finset (KSub n (r+1)))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (hr : 2 ≤ r ∧ r ≤ 15) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + r*(k:ℝ) + (k.choose 2 : ℝ) := by
  by_cases hi : r+3 ≤ 2*k
  · exact lew_pseudomanifold_high_indices_general F cap k hi
  by_cases mid : 3 ≤ k
  · exact middle_indices F cap hr.2 k ⟨mid,by omega⟩
  by_cases hn : r+1 ≤ n
  · rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
    · simpa using lew_index_one_general (by omega) hn F
    · have h := lew_second_index_general hr.1 hn F
      norm_num [Nat.choose] at *; linarith
  · have hf : F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun t _ => hn (by
      have hc := Finset.card_le_univ t.val
      simpa only [Fintype.card_fin,t.property] using hc))
    subst F
    rw [saturated _ (by simp)]
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul,zero_add]
    positivity

theorem lew_four_pseudomanifold_all_indices {n} (F : Finset (KSub n 5))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 4*(k:ℝ) + (k.choose 2 : ℝ) :=
  lew_pseudomanifold_all_indices_through_fifteen (r:=4) F cap (by decide) k hk

theorem lew_five_pseudomanifold_all_indices {n} (F : Finset (KSub n 6))
    (cap : ∀ e, ridgeDegree F e ≤ 2) (k : ℕ) (hk : 1 ≤ k) :
    sumTopEigs F k ≤ F.card + 5*(k:ℝ) + (k.choose 2 : ℝ) :=
  lew_pseudomanifold_all_indices_through_fifteen (r:=5) F cap (by decide) k hk

/-! ## Sharpness and the boundary of the 5-simplex -/

private lemma simplex_top_except_last {r k} (F : Finset (KSub (r+2) (r+1))) (size : F.card=k+1) :
    sumTopEigs F k = (k:ℝ)*((r:ℝ)+2) := by
  classical
  let S : KSub (r+2) (r+2) := ⟨Finset.univ,by simp⟩
  have allF : simplexFacets F S.val = F := by simp [simplexFacets,S]
  have mc : Fintype.card F = k+1 := (Fintype.card_coe _).trans size
  let b : Fin (Fintype.card F) := ⟨k,by omega⟩
  have bot := simplex_least_mode F S (by rw [allF,size]; omega) b
    (fun i => (show i.val ≤ k by have := i.isLt; omega))
  rw [allF,size,Nat.cast_add,Nat.cast_one] at bot
  have erase : Finset.univ.filter (fun i : Fin (Fintype.card F) => i.val < k) = Finset.univ.erase b := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    have eq : i = b ↔ i.val = k := Fin.ext_iff
    have := i.isLt
    omega
  have trace := (eigen_moments F).1
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,mc,
    nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at trace
  have sum := Finset.sum_erase_add Finset.univ (gram_psd F).1.eigenvalues₀ (Finset.mem_univ b)
  have cap := sum_support_cap F Finset.univ (fun _ => Finset.subset_univ _) k
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at cap
  rw [sum_gram,erase] at cap ⊢
  linarith

/-- Two 4-simplices sharing a tetrahedron. -/
def gluedFourBalls : Finset (KSub 6 5) :=
  {⟨{0,1,2,3,4},by decide⟩,⟨{0,1,2,3,5},by decide⟩}

theorem glued_four_balls_sharp : gluedFourBalls.card = 2 ∧
    (∀ e, ridgeDegree gluedFourBalls e ≤ 2) ∧
    ridgeDegree gluedFourBalls ⟨{0,1,2,3},by decide⟩ = 2 ∧
    sumTopEigs gluedFourBalls 1 = gluedFourBalls.card + 4 := by
  have hc : gluedFourBalls.card = 2 := by decide +kernel
  refine ⟨hc,by decide +kernel,by decide +kernel,?_⟩
  rw [simplex_top_except_last (r:=4) (k:=1) _ hc,hc]
  norm_num

/-- All six facets of the boundary of the 5-simplex, with its top five modes. -/
theorem four_sphere_witness :
    let F := (Finset.univ : Finset (KSub 6 5))
    F.card = 6 ∧ (∀ e, ridgeDegree F e = 2) ∧ sumTopEigs F 5 = 30 := by
  let F := (Finset.univ : Finset (KSub 6 5))
  have hc : F.card = 6 := by decide +kernel
  refine ⟨hc,by decide +kernel,?_⟩
  change sumTopEigs F 5 = 30
  rw [simplex_top_except_last (r:=4) (k:=5) _ hc]
  norm_num

end LewAllDimensions

#print axioms LewAllDimensions.referee_face_charpoly
#print axioms LewAllDimensions.sorted_pad
#print axioms LewAllDimensions.referee_face_spectrum
#print axioms LewAllDimensions.rotated_plane_bound
#print axioms LewAllDimensions.ridge_variance
#print axioms LewAllDimensions.lew_ridge_moment_criterion
#print axioms LewAllDimensions.lew_from_ridge_density
#print axioms LewAllDimensions.lew_index_one_general
#print axioms LewAllDimensions.sum_support_cap
#print axioms LewAllDimensions.second_of_half_density
#print axioms LewAllDimensions.lew_second_index_general
#print axioms LewAllDimensions.lew_pseudomanifold_high_indices_general
#print axioms LewAllDimensions.sphere_clique_outside
#print axioms LewAllDimensions.sphere_clique_triangle
#print axioms LewAllDimensions.two_common_neighbors
#print axioms LewAllDimensions.clique_path_bound
#print axioms LewAllDimensions.simplex_peel_bound
#print axioms LewAllDimensions.simplex_least_mode
#print axioms LewAllDimensions.lew_pseudomanifold_all_indices_through_fifteen
#print axioms LewAllDimensions.lew_four_pseudomanifold_all_indices
#print axioms LewAllDimensions.lew_five_pseudomanifold_all_indices
#print axioms LewAllDimensions.glued_four_balls_sharp
#print axioms LewAllDimensions.four_sphere_witness
