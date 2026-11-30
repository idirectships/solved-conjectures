import Base10

open LewScissorsAndBookCovers
open Matrix hiding gram

namespace LewLab9

/-- Complement each simplex in the same labelled ground set. -/
def faceComplement {n a b : ℕ} (h : a + b = n) : KSub n a ≃ KSub n b where
  toFun f := ⟨f.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, f.property]; omega⟩
  invFun f := ⟨f.valᶜ, by rw [Finset.card_compl, Fintype.card_fin, f.property]; omega⟩
  left_inv f := Subtype.ext (compl_compl _)
  right_inv f := Subtype.ext (compl_compl _)

/-- Diagonal change of orientation in zero-based vertex labels. -/
def faceSign {n a : ℕ} (f : KSub n a) : ℝ := (-1) ^ (∑ v ∈ f.val, v.val)

theorem faceSign_square {n a : ℕ} (f : KSub n a) : faceSign f * faceSign f = 1 := by
  simp [faceSign, ← mul_pow]

private theorem pos_partition {n : ℕ} (s : Finset (Fin n)) (v : Fin n) :
    posIn s v + posIn sᶜ v = v.val := by
  have dis : Disjoint (s.filter (· < v)) (sᶜ.filter (· < v)) :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_compl.mp (Finset.mem_filter.mp k).1)
      (Finset.mem_filter.mp h).1
  have u : s.filter (· < v) ∪ sᶜ.filter (· < v) = Finset.Iio v := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_Iio]
    tauto
  rw [posIn, posIn, ← Finset.card_union_of_disjoint dis, u, Fin.card_Iio]

/-- The two incidence signs across a complementary cover, including both face gauges. -/
theorem complementary_incidence {n a b : ℕ} (h : a + 1 + b = n)
    (e : KSub n a) (t : KSub n (a+1)) :
    Bmat n b (faceComplement h t) (faceComplement (b := b+1) (by omega) e) =
      faceSign t * faceSign e * Bmat n a e t := by
  classical
  by_cases sub : e.val ⊆ t.val
  · obtain ⟨v,hv,er⟩ := exists_erase_of_subset e t sub
    have ve : v ∉ e.val := er ▸ Finset.notMem_erase _ _
    have dual : e.valᶜ.erase v = t.valᶜ := by
      rw [← er]
      ext x
      simp only [Finset.mem_erase, Finset.mem_compl]
      by_cases eq : x = v
      · subst x; simp [hv]
      · simp [eq]
    rw [Bmat_of_erase _ _ v (Finset.mem_compl.mpr ve) dual, Bmat_of_erase _ _ v hv er]
    change (-1 : ℝ)^posIn e.valᶜ v = _
    have pos : posIn e.val v = posIn t.val v := by
      rw [← er, posIn, posIn]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨ne_of_lt h.2,h.1⟩,h.2⟩⟩
    have partition := pos_partition e.val v
    rw [pos] at partition
    have weight := Finset.sum_erase_add t.val (fun x : Fin n => x.val) hv
    rw [er] at weight
    unfold faceSign
    rw [← weight, pow_add, ← partition, pow_add]
    have sqsign (k : ℕ) : (-1 : ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; simp
    linear_combination (-( (-1 : ℝ)^posIn e.valᶜ v) * ((-1 : ℝ)^posIn t.val v)^2) * sqsign (∑ x ∈ e.val, x.val) - ((-1 : ℝ)^posIn e.valᶜ v) * sqsign (posIn t.val v)
  · have dual : ¬ (faceComplement h t).val ⊆
        (faceComplement (b := b+1) (by omega) e).val := by
      change ¬ t.valᶜ ≤ e.valᶜ
      exact fun hs => sub (compl_le_compl_iff_le.mp hs)
    rw [Bmat_eq_zero_of_not_sub _ _ sub, Bmat_eq_zero_of_not_sub _ _ dual, mul_zero]

section FacetDuality

variable {n r s : ℕ} (h : (r+1)+(s+1) = n) (F : Finset (KSub n (r+1)))

def dualFamily := F.map (faceComplement h).toEmbedding

noncomputable def dualIndex : F ≃ dualFamily h F := F.equivMap (faceComplement h).toEmbedding

def signature : Matrix F F ℝ := diagonal fun i => faceSign i.val

theorem signature_involution : signature F * signature F = 1 := by
  rw [signature, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun _ => faceSign_square _)

/-- The dual Gram pulled back to the original family and its original orientation. -/
noncomputable def signedDualGram : Matrix F F ℝ :=
  signature F * (gram (dualFamily h F)).submatrix (dualIndex h F) (dualIndex h F) * signature F

theorem facet_complementation : gram F + signedDualGram h F = (n : ℝ) • 1 := by
  ext i j
  have hodge := congrFun (congrFun (BBT_add_DTD_eq_nI n r) i.val) j.val
  let c := faceComplement (a := r+2) (b := s) (by omega : r+2+s=n)
  have dual : signedDualGram h F i j = ∑ u, Bmat n (r+1) i.val u * Bmat n (r+1) j.val u := by
    simp only [signedDualGram, signature, mul_diagonal, diagonal_mul, submatrix_apply]
    change faceSign i.val * (∑ e, Bmat n s e (faceComplement h i.val) *
      Bmat n s e (faceComplement h j.val)) * faceSign j.val = _
    rw [← c.sum_comp (fun e => Bmat n s e (faceComplement h i.val) * Bmat n s e (faceComplement h j.val)),
      Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    change faceSign i.val * (Bmat n s (c u) _ * Bmat n s (c u) _) * faceSign j.val = _
    rw [complementary_incidence (a := r+1) (b := s) (by omega) i.val u,
        complementary_incidence (a := r+1) (b := s) (by omega) j.val u]
    calc _ = (faceSign i.val * faceSign i.val) * (faceSign j.val * faceSign j.val) *
             (faceSign u * faceSign u) * (Bmat n (r+1) i.val u * Bmat n (r+1) j.val u) := by ring
         _ = _ := by simp only [faceSign_square, one_mul]
  rw [Matrix.add_apply, dual, add_comm]
  simpa only [Matrix.add_apply, gram, boundary, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, Subtype.coe_inj] using hodge

/-- After removal of their facet-size diagonals the two signed operators are opposites. -/
theorem centered_grams :
    gram F - ((r+1 : ℕ) : ℝ) • 1 = -(signedDualGram h F - ((s+1 : ℕ) : ℝ) • 1) := by
  have hh : (n : ℝ) = (r+1 : ℕ) + ((s+1 : ℕ) : ℝ) := by exact_mod_cast h.symm
  have eq := facet_complementation h F
  rw [hh, add_smul] at eq
  rw [eq_sub_of_add_eq eq]
  abel

/-- Every facet-space test plane sees complementary compressed Grams. -/
theorem complement_frame {k : ℕ} (X : Matrix F (Fin k) ℝ) (iso : Xᵀ * X = 1) :
    Xᵀ * gram F * X + Xᵀ * signedDualGram h F * X = (n : ℝ) • 1 := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, facet_complementation, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, iso]

end FacetDuality

/-- A facet with empty vertex complement spans the whole ground set. -/
theorem full_facet_gram {r : ℕ} (F : Finset (KSub (r+1) (r+1))) :
    gram F = ((r+1 : ℕ) : ℝ) • 1 := by
  ext i j
  have univ (x : F) : x.val.val = Finset.univ :=
    x.val.val.eq_univ_of_card (by rw [x.val.property, Fintype.card_fin])
  have eq : i = j := Subtype.ext (Subtype.ext ((univ i).trans (univ j).symm))
  subst j
  simp [gram_diag]

end LewLab9
