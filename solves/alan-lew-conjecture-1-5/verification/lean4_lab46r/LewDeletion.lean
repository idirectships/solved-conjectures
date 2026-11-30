import Base10

open LewScissorsAndBookCovers
open Matrix hiding gram

namespace LewLab9

abbrev Spoke {n : ℕ} (v : Fin n) (d : ℕ) := {e : KSub n d // v ∈ e.val}
abbrev BaseRidge {n : ℕ} (v : Fin n) (d : ℕ) := {e : KSub n d // v ∉ e.val}
abbrev Star {n d : ℕ} (F : Finset (KSub n d)) (v : Fin n) := {t : F // v ∈ t.val.val}
abbrev Deletion {n d : ℕ} (F : Finset (KSub n d)) (v : Fin n) := {t : F // v ∉ t.val.val}

def removeVertex {n d : ℕ} {v : Fin n} (f : KSub n (d+1)) (hv : v ∈ f.val) : KSub n d :=
  ⟨f.val.erase v, by rw [Finset.card_erase_of_mem hv, f.property]; omega⟩

def apexSign {n d : ℕ} (v : Fin n) (f : KSub n d) : ℝ := (-1) ^ posIn f.val v

theorem apexSign_square {n d : ℕ} (v : Fin n) (f : KSub n d) :
    apexSign v f * apexSign v f = 1 := by simp [apexSign, ← mul_pow]

/-- Reorient a spoke row and star column to put any chosen vertex first. -/
theorem spoke_incidence {n d : ℕ} (v : Fin n) (e : Spoke v (d+1)) (t : Spoke v (d+2)) :
    apexSign v e.val * Bmat n (d+1) e.val t.val * apexSign v t.val =
      - Bmat n d (removeVertex e.val e.property) (removeVertex t.val t.property) := by
  by_cases sub : e.val.val ⊆ t.val.val
  · obtain ⟨w,hw,er⟩ := exists_erase_of_subset e.val t.val sub
    have ne : w ≠ v := fun eq => Finset.notMem_erase w t.val.val (er ▸ eq ▸ e.property)
    have wlink : w ∈ (removeVertex t.val t.property).val := Finset.mem_erase.mpr ⟨ne,hw⟩
    have erlink : (removeVertex t.val t.property).val.erase w =
        (removeVertex e.val e.property).val := by
      change (t.val.val.erase v).erase w = e.val.val.erase v
      rw [← er]
      ext x
      simp only [Finset.mem_erase]; tauto
    rw [Bmat_of_erase _ _ w hw er, Bmat_of_erase _ _ w wlink erlink]
    have flip := sign_flip_sum hw t.property ne
    rw [er] at flip
    change (-1 : ℝ)^posIn e.val.val v * _ * (-1)^posIn t.val.val v =
      -((-1)^posIn (t.val.val.erase v) w)
    have sqv := apexSign_square v t.val
    unfold apexSign at sqv
    linear_combination ((-1 : ℝ)^posIn t.val.val v) * flip -
      ((-1 : ℝ)^posIn (t.val.val.erase v) w) * sqv
  · have off : ¬(removeVertex e.val e.property).val ⊆ (removeVertex t.val t.property).val := by
      intro hs
      apply sub
      intro x hx
      by_cases eq : x = v
      · exact eq ▸ t.property
      · exact (Finset.mem_erase.mp (hs (Finset.mem_erase.mpr ⟨eq,hx⟩))).2
    rw [Bmat_eq_zero_of_not_sub _ _ sub, Bmat_eq_zero_of_not_sub _ _ off]
    ring

theorem base_star_incidence {n d : ℕ} (v : Fin n) (e : BaseRidge v d) (t : Spoke v (d+1)) :
    Bmat n d e.val t.val * apexSign v t.val =
      if e.val = removeVertex t.val t.property then 1 else 0 := by
  split_ifs with eq
  · rw [eq, Bmat_of_erase _ _ v t.property rfl]
    exact apexSign_square v t.val
  · have off : ¬ e.val.val ⊆ t.val.val := by
      intro sub
      apply eq
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le _ (by rw [e.val.property,(removeVertex t.val t.property).property])
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun q => e.property (q ▸ hx),sub hx⟩
    rw [Bmat_eq_zero_of_not_sub _ _ off,zero_mul]

section Blocks
variable {n d : ℕ} (F : Finset (KSub n (d+2))) (v : Fin n)

def ridgeSplit := Equiv.sumCompl (fun e : KSub n (d+1) => v ∈ e.val)
def facetSplit := Equiv.sumCompl (fun t : F => v ∈ t.val.val)

def linkBoundary : Matrix (Spoke v (d+1)) (Star F v) ℝ := fun e t =>
  Bmat n d (removeVertex e.val e.property) (removeVertex t.val.val t.property)

def inclusion : Matrix (BaseRidge v (d+1)) (Star F v) ℝ := fun e t =>
  if e.val = removeVertex t.val.val t.property then 1 else 0

def deletionBoundary : Matrix (BaseRidge v (d+1)) (Deletion F v) ℝ := fun e t => Bmat n (d+1) e.val t.val.val

def rowGauge : Matrix (Spoke v (d+1) ⊕ BaseRidge v (d+1)) (Spoke v (d+1) ⊕ BaseRidge v (d+1)) ℝ :=
  diagonal (Sum.elim (fun e => apexSign v e.val) (fun _ => 1))

def columnGauge : Matrix (Star F v ⊕ Deletion F v) (Star F v ⊕ Deletion F v) ℝ :=
  diagonal (Sum.elim (fun t => apexSign v t.val.val) (fun _ => 1))

def splitBoundary := fromBlocks (-linkBoundary F v) 0 (inclusion F v) (deletionBoundary F v)

/-- The native signed boundary, with the chosen vertex first in both orientations. -/
theorem vertex_star_boundary :
    rowGauge (d := d) v * (boundary F).submatrix (ridgeSplit (d := d) v) (facetSplit F v) *
      columnGauge F v = splitBoundary F v := by
  ext i j
  simp only [rowGauge, columnGauge, mul_diagonal, diagonal_mul, submatrix_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact spoke_incidence v i ⟨j.val.val,j.property⟩
  · change apexSign v i.val * Bmat n _ i.val j.val.val * 1 = 0
    rw [Bmat_eq_zero_of_not_sub _ _ (fun hs => j.property (hs i.property)), mul_zero, zero_mul]
  · change 1 * Bmat n (d+1) i.val j.val.val * apexSign v j.val.val = _
    rw [one_mul]
    exact base_star_incidence v i ⟨j.val.val,j.property⟩
  · change 1 * _ * 1 = _
    simp only [one_mul, mul_one]; rfl

theorem inclusion_isometry : (inclusion F v)ᵀ * inclusion F v = 1 := by
  classical
  ext i j
  let e : BaseRidge v (d+1) := ⟨removeVertex i.val.val i.property, Finset.notMem_erase v i.val.val.val⟩
  rw [mul_apply, Finset.sum_eq_single e]
  · have inj : removeVertex i.val.val i.property = removeVertex j.val.val j.property ↔ i = j := by
      constructor
      · intro eq
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        simpa [removeVertex, Finset.insert_erase i.property, Finset.insert_erase j.property] using
          congrArg (fun f : KSub n (d+1) => insert v f.val) eq
      · rintro rfl; rfl
    simp [inclusion, e, Matrix.one_apply, inj]
  · intro x _ off
    have ne : x.val ≠ removeVertex i.val.val i.property := fun eq => off (Subtype.ext eq)
    simp [inclusion, ne]
  · simp

theorem vertex_star_laplacian :
    splitBoundary F v * (splitBoundary F v)ᵀ =
      fromBlocks (linkBoundary F v * (linkBoundary F v)ᵀ)
        (-(linkBoundary F v * (inclusion F v)ᵀ))
        (-(inclusion F v * (linkBoundary F v)ᵀ))
        (inclusion F v * (inclusion F v)ᵀ + deletionBoundary F v * (deletionBoundary F v)ᵀ) := by
  simp [splitBoundary, fromBlocks_transpose, fromBlocks_multiply]

def crossBlock := (inclusion F v)ᵀ * deletionBoundary F v

theorem vertex_star_gram :
    (splitBoundary F v)ᵀ * splitBoundary F v =
      fromBlocks (1 + (linkBoundary F v)ᵀ * linkBoundary F v) (crossBlock F v)
        (crossBlock F v)ᵀ ((deletionBoundary F v)ᵀ * deletionBoundary F v) := by
  simp only [splitBoundary, fromBlocks_transpose, fromBlocks_multiply, transpose_neg,
    transpose_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
    inclusion_isometry, crossBlock, transpose_mul, transpose_transpose]
  rw [add_comm _ 1]

theorem rowGauge_involution : rowGauge (d := d) v * rowGauge v = 1 := by
  rw [rowGauge, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg diagonal
  funext i
  cases i with
  | inl i => exact apexSign_square v i.val
  | inr i => exact one_mul _

theorem columnGauge_involution : columnGauge F v * columnGauge F v = 1 := by
  rw [columnGauge, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg diagonal
  funext i
  cases i with
  | inl i => exact apexSign_square v i.val.val
  | inr i => exact one_mul _

theorem native_split_gram :
    (splitBoundary F v)ᵀ * splitBoundary F v =
      columnGauge F v * (gram F).submatrix (facetSplit F v) (facetSplit F v) * columnGauge F v := by
  let B := (boundary F).submatrix (ridgeSplit (d := d) v) (facetSplit F v)
  have bt : Bᵀ * B = (gram F).submatrix (facetSplit F v) (facetSplit F v) := by
    rw [show Bᵀ = (boundary F)ᵀ.submatrix (facetSplit F v) (ridgeSplit (d := d) v) from rfl]
    exact Matrix.submatrix_mul_equiv .. 
  rw [← vertex_star_boundary]
  change (rowGauge v * B * columnGauge F v)ᵀ * (rowGauge v * B * columnGauge F v) = _
  simp only [transpose_mul, show (rowGauge (d := d) v)ᵀ = rowGauge v from diagonal_transpose _,
    show (columnGauge F v)ᵀ = columnGauge F v from diagonal_transpose _, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (rowGauge v) (rowGauge v), rowGauge_involution, Matrix.one_mul,
    ← Matrix.mul_assoc Bᵀ B, bt]

theorem native_split_laplacian :
    splitBoundary F v * (splitBoundary F v)ᵀ =
      rowGauge v * (lapSimp F).submatrix (ridgeSplit (d := d) v) (ridgeSplit (d := d) v) * rowGauge v := by
  let B := (boundary F).submatrix (ridgeSplit (d := d) v) (facetSplit F v)
  have bt : B * Bᵀ = (lapSimp F).submatrix (ridgeSplit (d := d) v) (ridgeSplit (d := d) v) := by
    rw [lap_eq, show Bᵀ = (boundary F)ᵀ.submatrix (facetSplit F v) (ridgeSplit (d := d) v) from rfl]
    exact Matrix.submatrix_mul_equiv ..
  rw [← vertex_star_boundary]
  change (rowGauge v * B * columnGauge F v) * (rowGauge v * B * columnGauge F v)ᵀ = _
  simp only [transpose_mul, show (rowGauge (d := d) v)ᵀ = rowGauge v from diagonal_transpose _,
    show (columnGauge F v)ᵀ = columnGauge F v from diagonal_transpose _, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (columnGauge F v) (columnGauge F v), columnGauge_involution, Matrix.one_mul,
    ← Matrix.mul_assoc B Bᵀ, bt]

def starPivot (z : ℝ) : Matrix (Star F v) (Star F v) ℝ :=
  z • 1 - (1 + (linkBoundary F v)ᵀ * linkBoundary F v)

def deletionPivot (z : ℝ) : Matrix (Deletion F v) (Deletion F v) ℝ :=
  z • 1 - (deletionBoundary F v)ᵀ * deletionBoundary F v

theorem shifted_star_blocks (z : ℝ) :
    z • 1 - (splitBoundary F v)ᵀ * splitBoundary F v =
      fromBlocks (starPivot F v z) (-crossBlock F v) (-(crossBlock F v)ᵀ) (deletionPivot F v z) := by
  rw [vertex_star_gram]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply, starPivot, deletionPivot]

theorem signed_schur_det (z : ℝ) [Invertible (starPivot F v z)] :
    (z • 1 - (splitBoundary F v)ᵀ * splitBoundary F v).det =
      (starPivot F v z).det * (deletionPivot F v z -
        (crossBlock F v)ᵀ * (starPivot F v z)⁻¹ * crossBlock F v).det := by
  rw [shifted_star_blocks, Matrix.det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem signed_schur_cap (z : ℝ) (hp : (starPivot F v z).PosDef) :
    (z • 1 - (splitBoundary F v)ᵀ * splitBoundary F v).PosSemidef ↔
      (deletionPivot F v z - (crossBlock F v)ᵀ * (starPivot F v z)⁻¹ * crossBlock F v).PosSemidef := by
  classical
  let := hp.isUnit.invertible
  rw [shifted_star_blocks]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_neg, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg] using Matrix.PosDef.fromBlocks₁₁ (-crossBlock F v) (deletionPivot F v z) hp

private theorem gauge_shift (z : ℝ) :
    z • 1 - (splitBoundary F v)ᵀ * splitBoundary F v =
      columnGauge F v * (z • 1 - gram F).submatrix (facetSplit F v) (facetSplit F v) * columnGauge F v := by
  rw [native_split_gram]
  simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one_equiv]
  rw [Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, columnGauge_involution]

theorem native_signed_schur_det (z : ℝ) [Invertible (starPivot F v z)] :
    (z • 1 - gram F).det = (starPivot F v z).det * (deletionPivot F v z -
      (crossBlock F v)ᵀ * (starPivot F v z)⁻¹ * crossBlock F v).det := by
  have eq := signed_schur_det F v z
  rw [gauge_shift, det_mul_comm, ← Matrix.mul_assoc, columnGauge_involution, Matrix.one_mul,
    det_submatrix_equiv_self] at eq
  exact eq

theorem native_signed_schur_cap (z : ℝ) (hp : (starPivot F v z).PosDef) :
    (z • 1 - gram F).PosSemidef ↔
      (deletionPivot F v z - (crossBlock F v)ᵀ * (starPivot F v z)⁻¹ * crossBlock F v).PosSemidef := by
  have cap := signed_schur_cap F v z hp
  rw [gauge_shift] at cap
  let D := columnGauge F v
  let M := (z • 1 - gram F).submatrix (facetSplit F v) (facetSplit F v)
  have symm : Dᴴ = D := (conjTranspose_eq_transpose_of_trivial _).trans (diagonal_transpose _)
  have iso : D*D = 1 := columnGauge_involution F v
  have changeGauge (A : Matrix _ _ ℝ) (hA : A.PosSemidef) : (D*A*D).PosSemidef := by
    simpa only [symm] using hA.conjTranspose_mul_mul_same D
  rw [← posSemidef_submatrix_equiv (facetSplit F v)]
  change M.PosSemidef ↔ _
  refine (Iff.intro (changeGauge M) (fun p => ?_)).trans cap
  have bb := changeGauge (D*M*D) p
  simp only [← Matrix.mul_assoc, iso, Matrix.one_mul] at bb
  rw [Matrix.mul_assoc, iso, Matrix.mul_one] at bb
  exact bb

/-- The spoke equation for a signed ridge eigenvector, at every real eigenvalue. -/
theorem spoke_eigen_equation (z : ℝ) (x : Spoke v (d+1) ⊕ BaseRidge v (d+1) → ℝ)
    (hx : (splitBoundary F v * (splitBoundary F v)ᵀ) *ᵥ x = z • x) :
    (linkBoundary F v * (linkBoundary F v)ᵀ) *ᵥ (x ∘ Sum.inl) -
      (linkBoundary F v * (inclusion F v)ᵀ) *ᵥ (x ∘ Sum.inr) = z • (x ∘ Sum.inl) := by
  rw [vertex_star_laplacian, fromBlocks_mulVec] at hx
  funext i
  simpa [sub_eq_add_neg, Matrix.neg_mulVec] using congrFun hx (.inl i)

/-- The actual link is the family of erased star facets, with inherited vertex order. -/
def linkEmbedding : Star F v ↪ KSub n (d+1) where
  toFun t := removeVertex t.val.val t.property
  inj' := by
    intro i j eq
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    simpa [removeVertex, Finset.insert_erase i.property, Finset.insert_erase j.property] using
      congrArg (fun f : KSub n (d+1) => insert v f.val) eq

def vertexLink := Finset.univ.map (linkEmbedding F v)

theorem link_laplacian :
    linkBoundary F v * (linkBoundary F v)ᵀ = (lapSimp (vertexLink F v)).submatrix
      (fun e : Spoke v (d+1) => removeVertex e.val e.property)
      (fun e : Spoke v (d+1) => removeVertex e.val e.property) := by
  ext i j
  simp [lapSimp, vertexLink, linkEmbedding, Matrix.mul_apply, linkBoundary]
  rfl

theorem deletion_laplacian :
    deletionBoundary F v * (deletionBoundary F v)ᵀ =
      (lapSimp (F.filter (fun t => v ∉ t.val))).submatrix Subtype.val Subtype.val := by
  ext i j
  let w (t : KSub n (d+2)) := Bmat n (d+1) i.val t * Bmat n (d+1) j.val t
  change (∑ t : Deletion F v, w t.val.val) = ∑ t ∈ F.filter _, w t
  rw [Finset.sum_filter, ← Finset.sum_coe_sort F]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) (fun t : F => w t.val)).symm

theorem star_deletion_sum :
    lapSimp F = lapSimp (F.filter (fun t => v ∈ t.val)) +
      lapSimp (F.filter (fun t => v ∉ t.val)) := by
  ext i j
  exact (Finset.sum_filter_add_sum_filter_not ..).symm

/-- Schur deletion on ridge coordinates, eliminating the actual link Laplacian. -/
theorem link_schur_det (z : ℝ)
    [Invertible (z • 1 - linkBoundary F v * (linkBoundary F v)ᵀ)] :
    let D := linkBoundary F v
    let J := inclusion F v
    let B := deletionBoundary F v
    let A : Matrix (Spoke v (d+1)) (Spoke v (d+1)) ℝ := z • 1 - D*Dᵀ
    (z • 1 - splitBoundary F v * (splitBoundary F v)ᵀ).det =
      A.det * (z • 1 - B*Bᵀ - J*((1 : Matrix (Star F v) (Star F v) ℝ) + Dᵀ*A⁻¹*D)*Jᵀ).det := by
  dsimp only
  let D := linkBoundary F v
  let J := inclusion F v
  let B := deletionBoundary F v
  let A := z • 1 - D*Dᵀ
  have block : z • 1 - splitBoundary F v * (splitBoundary F v)ᵀ =
      fromBlocks A (D*Jᵀ) (J*Dᵀ) (z • 1 - (J*Jᵀ + B*Bᵀ)) := by
    rw [vertex_star_laplacian]
    ext (i|i) (j|j) <;> simp [A,D,J,B, Matrix.one_apply]
  rw [block, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 1
  apply congrArg Matrix.det
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc, A,D,J,B]
  abel

end Blocks
end LewLab9
