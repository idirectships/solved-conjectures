import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Inertia and congruence of real symmetric matrices

Formalizes spectral inertia, maximal positive/negative subspace characterizations, Ostrowski's
quantitative congruence theorem, Sylvester's law of inertia, and the classification of real
symmetric `Fin n × Fin n` matrices up to invertible congruence (complex Hermitian matrices are out
of scope).

Eigenvalues are indexed in decreasing order, with multiplicity. Spectral subspaces give the
extremal dimensions and the variational estimates used below. All results allow the empty matrix
(`n = 0`).
-/

noncomputable section

open Matrix Module

namespace SylvesterInertia

local notation "Space" d:arg => EuclideanSpace ℝ (Fin d)

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- The eigenvalues in decreasing order, counted with multiplicity. Index `0` is the largest. -/
def eigVal (hA : A.IsHermitian) (k : Fin n) : ℝ :=
  hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm)

/-- The ordered eigenvalues are antitone (non-increasing) in the zero-based index. -/
theorem eigVal_antitone (hA : A.IsHermitian) : Antitone (eigVal hA) :=
  fun _ _ h => hA.eigenvalues₀_antitone h

/-- Agrees with Mathlib's `IsHermitian.eigenvalues` after reindexing
`Fin n ≃ Fin (card (Fin n))`. -/
theorem eigVal_eq_eigenvalues (hA : A.IsHermitian) (k : Fin n) :
    eigVal hA k = hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _))
      (k.cast (Fintype.card_fin n).symm)) := by
  simp [IsHermitian.eigenvalues, eigVal]

/-- The Rayleigh quotient `⟨x, Ax⟩ / ‖x‖²`, with value zero at the origin. -/
def rayleigh (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (toEuclideanLin A x) / ‖x‖ ^ 2

/-- The orthonormal eigenbasis reindexed by decreasing eigenvalue. -/
def orderedEigenbasis (hA : A.IsHermitian) : OrthonormalBasis (Fin n) ℝ (Space n) :=
  hA.eigenvectorBasis.reindex
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n)))

/-- Each vector in `orderedEigenbasis hA` is an eigenvector for its corresponding `eigVal`. -/
theorem apply_orderedEigenbasis (hA : A.IsHermitian) (i : Fin n) :
    toEuclideanLin A (orderedEigenbasis hA i) = eigVal hA i • orderedEigenbasis hA i := by
  simp only [orderedEigenbasis, IsHermitian.eigenvectorBasis, OrthonormalBasis.reindex_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  exact (isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis _ _

private theorem sum_coordinates_sq (hA : A.IsHermitian) (x : Space n) :
    ∑ i, inner ℝ (orderedEigenbasis hA i) x ^ 2 = ‖x‖ ^ 2 := by
  simpa [Real.norm_eq_abs] using (orderedEigenbasis hA).sum_sq_norm_inner_right x

/-- The quadratic form is the sum of eigenvalues weighted by squared eigenbasis coordinates. -/
theorem quadratic_spectral_expansion (hA : A.IsHermitian) (x : Space n) :
    inner ℝ x (toEuclideanLin A x) =
      ∑ i, eigVal hA i * inner ℝ (orderedEigenbasis hA i) x ^ 2 := by
  rw [← (orderedEigenbasis hA).sum_inner_mul_inner x (toEuclideanLin A x)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hA) (orderedEigenbasis hA i) x,
    apply_orderedEigenbasis, real_inner_smul_left, real_inner_comm x]
  ring

/-- The span of the eigenvectors whose indices belong to a finite set. -/
private def spectralSpan (hA : A.IsHermitian) (s : Finset (Fin n)) : Submodule ℝ (Space n) :=
  Submodule.span ℝ (orderedEigenbasis hA '' (s : Set (Fin n)))

private theorem finrank_spectralSpan (hA : A.IsHermitian) (s : Finset (Fin n)) :
    finrank ℝ (spectralSpan hA s) = s.card := by
  rw [spectralSpan, Set.image_eq_range, finrank_span_eq_card]
  · simp
  · exact (orderedEigenbasis hA).orthonormal.linearIndependent.comp _ Subtype.val_injective

private theorem coordinate_eq_zero (hA : A.IsHermitian) {s : Finset (Fin n)}
    {x : Space n} (hx : x ∈ spectralSpan hA s) {i : Fin n} (hi : i ∉ s) :
    inner ℝ (orderedEigenbasis hA i) x = 0 := by
  let b := orderedEigenbasis hA
  have hs := (b.toBasis.mem_span_image (s := (s : Set (Fin n)))).mp hx
  rw [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]
  exact not_ne_iff.mp fun h => hi (hs (Finsupp.mem_support_iff.mpr h))

private theorem weighted_bounds (hA : A.IsHermitian) (s : Finset (Fin n))
    (x : Space n) (hx : x ∈ spectralSpan hA s) (hx₀ : x ≠ 0) {a b : ℝ}
    (ha : ∀ i ∈ s, a ≤ eigVal hA i) (hb : ∀ i ∈ s, eigVal hA i ≤ b) :
    a ≤ rayleigh A x ∧ rayleigh A x ≤ b := by
  have hp : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) _
  rw [rayleigh, le_div_iff₀ hp, div_le_iff₀ hp, quadratic_spectral_expansion hA,
    ← sum_coordinates_sq hA, Finset.mul_sum, Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;> intro i _
  · by_cases hi : i ∈ s
    · exact mul_le_mul_of_nonneg_right (ha i hi) (sq_nonneg _)
    · simp [coordinate_eq_zero hA hx hi]
  · by_cases hi : i ∈ s
    · exact mul_le_mul_of_nonneg_right (hb i hi) (sq_nonneg _)
    · simp [coordinate_eq_zero hA hx hi]

/-- The first `k + 1` eigenvectors realize the lower Rayleigh bound. -/
theorem max_min_witness (hA : A.IsHermitian) (k : Fin n) :
    ∃ W : Submodule ℝ (Space n), finrank ℝ W = k.val + 1 ∧
      ∀ x ∈ W, x ≠ 0 → eigVal hA k ≤ rayleigh A x := by
  refine ⟨spectralSpan hA (Finset.Iic k), by rw [finrank_spectralSpan, Fin.card_Iic], ?_⟩
  intro x hx hx₀
  let first : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
  exact (weighted_bounds hA _ x hx hx₀ (fun _ hi => eigVal_antitone hA (Finset.mem_Iic.mp hi))
    (fun i _ => eigVal_antitone hA (show first ≤ i from Nat.zero_le _))).1

/-- The final `n - k` eigenvectors realize the upper Rayleigh bound. -/
theorem min_max_witness (hA : A.IsHermitian) (k : Fin n) :
    ∃ V : Submodule ℝ (Space n), finrank ℝ V = n - k.val ∧
      ∀ x ∈ V, x ≠ 0 → rayleigh A x ≤ eigVal hA k := by
  refine ⟨spectralSpan hA (Finset.Ici k), by rw [finrank_spectralSpan, Fin.card_Ici], ?_⟩
  intro x hx hx₀
  let last : Fin n := ⟨n - 1, by have := k.isLt; omega⟩
  exact (weighted_bounds hA _ x hx hx₀
    (fun i _ => eigVal_antitone hA (show i ≤ last from Nat.le_sub_one_of_lt i.isLt))
    (fun _ hi => eigVal_antitone hA (Finset.mem_Ici.mp hi))).2

private theorem intersection_dimension (U V : Submodule ℝ (Space n)) :
    finrank ℝ U + finrank ℝ V ≤ n + finrank ℝ (U ⊓ V : Submodule ℝ (Space n)) := by
  rw [← U.finrank_sup_add_finrank_inf_eq V]
  exact Nat.add_le_add_right ((U ⊔ V).finrank_le.trans_eq finrank_euclideanSpace_fin) _

private theorem common_vector (U V : Submodule ℝ (Space n))
    (h : n < finrank ℝ U + finrank ℝ V) : ∃ x ∈ U, x ∈ V ∧ x ≠ 0 := by
  have hd := intersection_dimension U V
  have hne : U ⊓ V ≠ ⊥ := by
    intro he
    rw [he, finrank_bot] at hd
    omega
  obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨x, hx.1, hx.2, hx₀⟩

/-- Every subspace of dimension at least `k + 1` contains a nonzero vector with Rayleigh quotient
at most `eigVal hA k`. -/
theorem max_min_bound (hA : A.IsHermitian) (k : Fin n) (W : Submodule ℝ (Space n))
    (hW : k.val + 1 ≤ finrank ℝ W) :
    ∃ x ∈ W, x ≠ 0 ∧ rayleigh A x ≤ eigVal hA k := by
  obtain ⟨V, hV, hv⟩ := min_max_witness hA k
  obtain ⟨x, hx, hy, hx₀⟩ := common_vector W V (by omega)
  exact ⟨x, hx, hx₀, hv x hy hx₀⟩

/-- Every subspace of dimension at least `n - k` contains a nonzero vector with Rayleigh quotient
at least `eigVal hA k`. -/
theorem min_max_bound (hA : A.IsHermitian) (k : Fin n) (V : Submodule ℝ (Space n))
    (hV : n - k.val ≤ finrank ℝ V) :
    ∃ x ∈ V, x ≠ 0 ∧ eigVal hA k ≤ rayleigh A x := by
  obtain ⟨W, hW, hw⟩ := max_min_witness hA k
  obtain ⟨x, hx, hy, hx₀⟩ := common_vector V W (by omega)
  exact ⟨x, hx, hx₀, hw x hy hx₀⟩

/-! ## Sign counts and extremal dimensions -/

/-- Number of strictly positive eigenvalues with multiplicity. -/
def posInertia (hA : A.IsHermitian) : ℕ := (Finset.univ.filter (0 < eigVal hA ·)).card

/-- Number of strictly negative eigenvalues with multiplicity. -/
def negInertia (hA : A.IsHermitian) : ℕ := (Finset.univ.filter (eigVal hA · < 0)).card

/-- Multiplicity of the eigenvalue zero. -/
def zeroInertia (hA : A.IsHermitian) : ℕ := (Finset.univ.filter (eigVal hA · = 0)).card

/-- The signed difference of the positive and negative indices of inertia. -/
def signature (hA : A.IsHermitian) : ℤ := (posInertia hA : ℤ) - negInertia hA

/-- The three spectral multiplicities sum to the ambient dimension. -/
theorem posInertia_add_negInertia_add_zeroInertia (hA : A.IsHermitian) :
    posInertia hA + negInertia hA + zeroInertia hA = n := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (0 < eigVal hA ·))
  have h' := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (¬ 0 < eigVal hA ·)) (p := (eigVal hA · < 0))
  simp only [Finset.filter_filter] at h'
  have hn (x : ℝ) : (¬ 0 < x) ∧ x < 0 ↔ x < 0 := by grind
  have hz (x : ℝ) : (¬ 0 < x) ∧ ¬ x < 0 ↔ x = 0 := by grind
  simp only [hn, hz] at h'
  simpa [posInertia, negInertia, zeroInertia, Nat.add_assoc, h'] using h

private theorem pos_index (hA : A.IsHermitian) (i : Fin n) :
    0 < eigVal hA i ↔ i.val < posInertia hA := by
  constructor
  · intro hi
    have h := Finset.card_le_card (show Finset.Iic i ⊆ Finset.univ.filter (0 < eigVal hA ·) by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le
        (eigVal_antitone hA (Finset.mem_Iic.mp hj))⟩)
    rwa [Fin.card_Iic] at h
  · contrapose!
    intro hi
    have h := Finset.card_le_card (show Finset.univ.filter (0 < eigVal hA ·) ⊆ Finset.Iio i by
      intro j hj
      exact Finset.mem_Iio.mpr (lt_of_not_ge fun hij =>
        (Finset.mem_filter.mp hj).2.not_ge ((eigVal_antitone hA hij).trans hi)))
    rwa [Fin.card_Iio] at h

private theorem neg_index (hA : A.IsHermitian) (i : Fin n) :
    eigVal hA i < 0 ↔ n - negInertia hA ≤ i.val := by
  have ht := posInertia_add_negInertia_add_zeroInertia hA
  constructor
  · intro hi
    have h := Finset.card_le_card (show Finset.Ici i ⊆ Finset.univ.filter (eigVal hA · < 0) by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eigVal_antitone hA
        (Finset.mem_Ici.mp hj)).trans_lt hi⟩)
    rw [Fin.card_Ici] at h
    change n - i.val ≤ negInertia hA at h
    omega
  · contrapose!
    intro hi
    have h := Finset.card_le_card (show Finset.univ.filter (eigVal hA · < 0) ⊆ Finset.Ioi i by
      intro j hj
      exact Finset.mem_Ioi.mpr (lt_of_not_ge fun hji =>
        (Finset.mem_filter.mp hj).2.not_ge (hi.trans (eigVal_antitone hA hji))))
    rw [Fin.card_Ioi] at h
    change negInertia hA ≤ _ at h
    have := i.isLt
    omega

/-- A positive-definite subspace attaining the positive index. -/
theorem exists_pos_subspace (hA : A.IsHermitian) :
    ∃ W : Submodule ℝ (Space n), finrank ℝ W = posInertia hA ∧
      ∀ x ∈ W, x ≠ 0 → 0 < inner ℝ x (toEuclideanLin A x) := by
  by_cases hz : posInertia hA = 0
  · exact ⟨⊥, by simp [hz], by simp⟩
  have ht := posInertia_add_negInertia_add_zeroInertia hA
  let k : Fin n := ⟨posInertia hA - 1, by omega⟩
  obtain ⟨W, hd, hw⟩ := max_min_witness hA k
  refine ⟨W, hd.trans (by dsimp [k]; omega), fun x hx hx₀ => ?_⟩
  have hp := ((pos_index hA k).mpr (by dsimp [k]; omega)).trans_le (hw x hx hx₀)
  exact (div_pos_iff_of_pos_right (pow_pos (norm_pos_iff.mpr hx₀) 2)).mp hp

/-- Every positive-definite subspace has dimension at most the positive index. -/
theorem finrank_le_posInertia (hA : A.IsHermitian) (W : Submodule ℝ (Space n))
    (hw : ∀ x ∈ W, x ≠ 0 → 0 < inner ℝ x (toEuclideanLin A x)) :
    finrank ℝ W ≤ posInertia hA := by
  by_contra! h
  have hd := W.finrank_le.trans_eq finrank_euclideanSpace_fin
  let k : Fin n := ⟨posInertia hA, by omega⟩
  obtain ⟨x, hx, hx₀, hb⟩ := max_min_bound hA k W h
  have hp : 0 < rayleigh A x := div_pos (hw x hx hx₀) (pow_pos (norm_pos_iff.mpr hx₀) _)
  exact (Nat.lt_irrefl _) ((pos_index hA k).mp (hp.trans_le hb))

/-- The positive index is the greatest dimension attained by a positive-definite subspace. -/
theorem posInertia_eq_max_pos_subspace (hA : A.IsHermitian) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℝ (Space n), finrank ℝ W = d ∧
      ∀ x ∈ W, x ≠ 0 → 0 < inner ℝ x (toEuclideanLin A x)} (posInertia hA) :=
  ⟨exists_pos_subspace hA, fun _ ⟨W, hd, hw⟩ => hd ▸ finrank_le_posInertia hA W hw⟩

/-- A negative-definite subspace attaining the negative index. -/
theorem exists_neg_subspace (hA : A.IsHermitian) :
    ∃ W : Submodule ℝ (Space n), finrank ℝ W = negInertia hA ∧
      ∀ x ∈ W, x ≠ 0 → inner ℝ x (toEuclideanLin A x) < 0 := by
  by_cases hz : negInertia hA = 0
  · exact ⟨⊥, by simp [hz], by simp⟩
  have ht := posInertia_add_negInertia_add_zeroInertia hA
  let k : Fin n := ⟨n - negInertia hA, by omega⟩
  obtain ⟨W, hd, hw⟩ := min_max_witness hA k
  refine ⟨W, hd.trans (by dsimp [k]; omega), fun x hx hx₀ => ?_⟩
  have hp := (hw x hx hx₀).trans_lt ((neg_index hA k).mpr le_rfl)
  simpa using (div_lt_iff₀ (pow_pos (norm_pos_iff.mpr hx₀) 2)).mp hp

/-- Every negative-definite subspace has dimension at most the negative index. -/
theorem finrank_le_negInertia (hA : A.IsHermitian) (W : Submodule ℝ (Space n))
    (hw : ∀ x ∈ W, x ≠ 0 → inner ℝ x (toEuclideanLin A x) < 0) :
    finrank ℝ W ≤ negInertia hA := by
  by_contra! h
  have hd := W.finrank_le.trans_eq finrank_euclideanSpace_fin
  let k : Fin n := ⟨n - negInertia hA - 1, by omega⟩
  obtain ⟨x, hx, hx₀, hb⟩ := min_max_bound hA k W (by dsimp [k]; omega)
  have hp : rayleigh A x < 0 :=
    div_neg_of_neg_of_pos (hw x hx hx₀) (pow_pos (norm_pos_iff.mpr hx₀) _)
  have := (neg_index hA k).mp (hb.trans_lt hp)
  dsimp [k] at this
  omega

/-- The negative index is the greatest dimension attained by a negative-definite subspace. -/
theorem negInertia_eq_max_neg_subspace (hA : A.IsHermitian) :
    IsGreatest {d : ℕ | ∃ W : Submodule ℝ (Space n), finrank ℝ W = d ∧
      ∀ x ∈ W, x ≠ 0 → inner ℝ x (toEuclideanLin A x) < 0} (negInertia hA) :=
  ⟨exists_neg_subspace hA, fun _ ⟨W, hd, hw⟩ => hd ▸ finrank_le_negInertia hA W hw⟩

/-- Negation exchanges the positive and negative indices. -/
theorem posInertia_neg (hA : A.IsHermitian) : posInertia hA.neg = negInertia hA := by
  apply (posInertia_eq_max_pos_subspace hA.neg).unique
  simpa [inner_neg_right] using negInertia_eq_max_neg_subspace hA

/-- The negative index of the negated form equals the original positive index. -/
theorem negInertia_neg (hA : A.IsHermitian) : negInertia hA.neg = posInertia hA := by
  apply (negInertia_eq_max_neg_subspace hA.neg).unique
  simpa [inner_neg_right] using posInertia_eq_max_pos_subspace hA

/-- Negation preserves nullity. -/
theorem zeroInertia_neg (hA : A.IsHermitian) : zeroInertia hA.neg = zeroInertia hA := by
  have ht := posInertia_add_negInertia_add_zeroInertia hA.neg
  rw [posInertia_neg hA, negInertia_neg hA] at ht
  have := posInertia_add_negInertia_add_zeroInertia hA
  omega

/-- Negation reverses the signature. -/
theorem signature_neg (hA : A.IsHermitian) : signature hA.neg = -signature hA := by
  simp [signature, posInertia_neg hA, negInertia_neg hA]

/-- The zero index equals the nullity of `A`, i.e., `dim (ker (toEuclideanLin A))`. -/
theorem zeroInertia_eq_finrank_ker (hA : A.IsHermitian) :
    zeroInertia hA = finrank ℝ (LinearMap.ker (toEuclideanLin A)) := by
  let s := Finset.univ.filter (eigVal hA · = 0)
  suffices spectralSpan hA s = LinearMap.ker (toEuclideanLin A) by
    rw [← this, finrank_spectralSpan]; rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    change toEuclideanLin A (orderedEigenbasis hA i) = 0
    rw [apply_orderedEigenbasis, (Finset.mem_filter.mp hi).2, zero_smul]
  · intro x hx
    let b := orderedEigenbasis hA
    apply b.toBasis.mem_span_image.mpr
    intro i hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have hc := Finsupp.mem_support_iff.mp hi
    have he := (isSymmetric_toEuclideanLin_iff.mpr hA) (b i) x
    change inner ℝ (toEuclideanLin A (orderedEigenbasis hA i)) x = _ at he
    rw [apply_orderedEigenbasis, real_inner_smul_left, LinearMap.mem_ker.mp hx,
      inner_zero_right] at he
    apply (mul_eq_zero.mp he).resolve_right
    change inner ℝ (b i) x ≠ 0
    rwa [← b.repr_apply_apply, ← b.coe_toBasis_repr_apply]

/-! ## Definiteness and change of variables -/

private def spectralIndex : Fin n ≃ Fin n :=
  (finCongr (Fintype.card_fin n).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

private theorem eigVal_index (hA : A.IsHermitian) (i : Fin n) :
    eigVal hA i = hA.eigenvalues (spectralIndex i) := eigVal_eq_eigenvalues hA i

/-- A real matrix is positive definite exactly when its positive index is full. -/
theorem posDef_iff_posInertia_eq :
    A.PosDef ↔ ∃ hA : A.IsHermitian, posInertia hA = n := by
  constructor
  · intro h
    refine ⟨h.isHermitian, ?_⟩
    have hp (i : Fin n) : 0 < eigVal h.isHermitian i := by
      rw [eigVal_index]; exact h.eigenvalues_pos _
    simp [posInertia, hp]
  · rintro ⟨h, hd⟩
    apply h.posDef_iff_eigenvalues_pos.mpr
    intro j
    obtain ⟨i, rfl⟩ := spectralIndex.surjective j
    rw [← eigVal_index, pos_index, hd]
    exact i.isLt

/-- Positive semidefiniteness is equivalent to the absence of negative eigenvalues. -/
theorem posSemidef_iff_negInertia_eq_zero :
    A.PosSemidef ↔ ∃ hA : A.IsHermitian, negInertia hA = 0 := by
  constructor
  · intro h
    refine ⟨h.isHermitian, ?_⟩
    have hn (i : Fin n) : ¬ eigVal h.isHermitian i < 0 := by
      rw [eigVal_index]; exact (h.eigenvalues_nonneg _).not_gt
    simp [negInertia, hn]
  · rintro ⟨h, hd⟩
    apply h.posSemidef_iff_eigenvalues_nonneg.mpr
    intro j
    obtain ⟨i, rfl⟩ := spectralIndex.surjective j
    rw [Pi.zero_apply, ← eigVal_index, ← not_lt, neg_index, hd, Nat.sub_zero]
    exact i.isLt.not_ge

/-- Real congruence preserves symmetry for every change-of-variables matrix. -/
theorem isHermitian_congruence (hA : A.IsHermitian) (P : Matrix (Fin n) (Fin n) ℝ) :
    (Pᵀ * A * P).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_mul P hA

variable {P : Matrix (Fin n) (Fin n) ℝ}

/-- Positive definiteness is invariant under invertible congruence. -/
theorem posDef_congruence_iff (hP : IsUnit P) : A.PosDef ↔ (Pᵀ * A * P).PosDef := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := A) hP).symm

/-- An invertible change of variables preserves positive definiteness. -/
theorem posDef_congruence (hA : A.PosDef) (hP : IsUnit P) : (Pᵀ * A * P).PosDef :=
  (posDef_congruence_iff hP).mp hA

/-- Positive semidefiniteness is invariant under invertible congruence. -/
theorem posSemidef_congruence_iff (hP : IsUnit P) : A.PosSemidef ↔ (Pᵀ * A * P).PosSemidef := by
  simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    (Matrix.IsUnit.posSemidef_star_left_conjugate_iff (x := A) hP).symm

private theorem quadratic_congruence (A P : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    inner ℝ x (toEuclideanLin (Pᵀ * A * P) x) =
      inner ℝ (toEuclideanLin P x) (toEuclideanLin A (toEuclideanLin P x)) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ofLp_toLpLin, toLin'_apply]
  rw [dotProduct_comm _ x.ofLp, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec]

private def changeOfVariables (P : Matrix (Fin n) (Fin n) ℝ) (hP : IsUnit P) :
    Space n ≃ₗ[ℝ] Space n :=
  LinearEquiv.ofBijective (toEuclideanLin P) (by
    have hi : Function.Injective (toEuclideanLin P) := by
      intro x y h
      apply (WithLp.linearEquiv 2 ℝ _).injective
      exact mulVec_injective_of_isUnit hP (congrArg WithLp.ofLp h)
    exact ⟨hi, (LinearMap.injective_iff_surjective).mp hi⟩)

/-! ## Ostrowski's quantitative congruence theorem -/

/-- The Gram matrix `Pᵀ * P` of any real change-of-variables matrix is symmetric. -/
theorem isHermitian_gram (P : Matrix (Fin n) (Fin n) ℝ) : (Pᵀ * P).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isHermitian_conjTranspose_mul_self P

private def firstIndex (k : Fin n) : Fin n := ⟨0, Nat.zero_lt_of_lt k.isLt⟩
private def lastIndex (k : Fin n) : Fin n := ⟨n - 1, by have := k.isLt; omega⟩

private theorem gram_ratio (P : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    rayleigh (Pᵀ * P) x = ‖toEuclideanLin P x‖ ^ 2 / ‖x‖ ^ 2 := by
  have h := quadratic_congruence 1 P x
  simpa [rayleigh, mul_one, real_inner_self_eq_norm_sq, toEuclideanLin] using
    congrArg (· / ‖x‖ ^ 2) h

private theorem rayleigh_congruence (A P : Matrix (Fin n) (Fin n) ℝ) (x : Space n)
    (hy : toEuclideanLin P x ≠ 0) :
    rayleigh (Pᵀ * A * P) x = rayleigh (Pᵀ * P) x * rayleigh A (toEuclideanLin P x) := by
  rw [gram_ratio, rayleigh, rayleigh, quadratic_congruence]
  field_simp [norm_ne_zero_iff.mpr hy]

private theorem gram_bounds (P : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) (x : Space n)
    (hx : x ≠ 0) :
    eigVal (isHermitian_gram P) (lastIndex k) ≤ rayleigh (Pᵀ * P) x ∧
    rayleigh (Pᵀ * P) x ≤ eigVal (isHermitian_gram P) (firstIndex k) := by
  let h := isHermitian_gram P
  have hmem : x ∈ spectralSpan h Finset.univ := by
    rw [spectralSpan, Finset.coe_univ, Set.image_univ]
    change x ∈ Submodule.span ℝ (Set.range (orderedEigenbasis h).toBasis)
    rw [Basis.span_eq]; exact Submodule.mem_top
  exact weighted_bounds h _ x hmem hx
    (fun i _ => eigVal_antitone h (show i ≤ lastIndex k from Nat.le_sub_one_of_lt i.isLt))
    (fun i _ => eigVal_antitone h (show firstIndex k ≤ i from Nat.zero_le _))

/-- The two variational comparisons can use different nonzero test vectors. -/
private theorem comparison_vectors (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n) :
    (∃ x : Space n, x ≠ 0 ∧ rayleigh (Pᵀ * P) x * eigVal hA k ≤
      eigVal (isHermitian_congruence hA P) k) ∧
    (∃ x : Space n, x ≠ 0 ∧ eigVal (isHermitian_congruence hA P) k ≤
      rayleigh (Pᵀ * P) x * eigVal hA k) := by
  let e := changeOfVariables P hP
  let hC := isHermitian_congruence hA P
  have ht (x : Space n) (hx : e x ≠ 0) :
      rayleigh (Pᵀ * A * P) x = rayleigh (Pᵀ * P) x * rayleigh A (e x) :=
    rayleigh_congruence A P x hx
  have hg (x : Space n) : 0 ≤ rayleigh (Pᵀ * P) x := by rw [gram_ratio]; positivity
  constructor
  · obtain ⟨W, hd, hw⟩ := min_max_witness hC k
    obtain ⟨_, ⟨x, hx, rfl⟩, hy, ha⟩ := min_max_bound hA k (W.map e.toLinearMap)
      (by rw [e.finrank_map_eq, hd])
    have hx₀ : x ≠ 0 := fun hh => hy (hh ▸ e.map_zero)
    refine ⟨x, hx₀, (mul_le_mul_of_nonneg_left ha (hg x)).trans ?_⟩
    exact (ht x hy).ge.trans (hw x hx hx₀)
  · obtain ⟨W, hd, hw⟩ := max_min_witness hC k
    obtain ⟨_, ⟨x, hx, rfl⟩, hy, ha⟩ := max_min_bound hA k (W.map e.toLinearMap)
      (by rw [e.finrank_map_eq, hd])
    have hx₀ : x ≠ 0 := fun hh => hy (hh ▸ e.map_zero)
    refine ⟨x, hx₀, (hw x hx hx₀).trans ?_⟩
    rw [ht x hy]
    exact mul_le_mul_of_nonneg_left ha (hg x)

/-- Each ordered eigenvalue is multiplied by a factor between the extreme Gram eigenvalues. -/
theorem ostrowski_congruence (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n) :
    ∃ θ : ℝ, eigVal (isHermitian_gram P) ⟨n - 1, by have := k.isLt; omega⟩ ≤ θ ∧
      θ ≤ eigVal (isHermitian_gram P) ⟨0, Nat.zero_lt_of_lt k.isLt⟩ ∧
      eigVal (isHermitian_congruence hA P) k = θ * eigVal hA k := by
  obtain ⟨⟨x, hx, hl⟩, ⟨y, hy, hu⟩⟩ := comparison_vectors hA hP k
  obtain ⟨xl, xu⟩ := gram_bounds P k x hx
  obtain ⟨yl, yu⟩ := gram_bounds P k y hy
  rcases lt_trichotomy 0 (eigVal hA k) with hp | hz | hn
  · refine ⟨_ / eigVal hA k, xl.trans ((le_div_iff₀ hp).mpr hl),
      ((div_le_iff₀ hp).mpr hu).trans yu, ?_⟩
    rw [div_mul_cancel₀ _ hp.ne']
  · refine ⟨_, xl, xu, ?_⟩
    rw [← hz, mul_zero] at hl hu ⊢
    exact le_antisymm hu hl
  · refine ⟨_ / eigVal hA k, yl.trans ((le_div_iff_of_neg hn).mpr hu),
      ((div_le_iff_of_neg hn).mpr hl).trans xu, ?_⟩
    rw [div_mul_cancel₀ _ hn.ne]

/-- Congruence bounds at a nonnegative eigenvalue. -/
theorem ostrowski_congruence_of_nonneg (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n)
    (hk : 0 ≤ eigVal hA k) :
    eigVal (isHermitian_gram P) ⟨n - 1, by have := k.isLt; omega⟩ * eigVal hA k ≤
      eigVal (isHermitian_congruence hA P) k ∧
    eigVal (isHermitian_congruence hA P) k ≤
      eigVal (isHermitian_gram P) ⟨0, Nat.zero_lt_of_lt k.isLt⟩ * eigVal hA k := by
  obtain ⟨θ, hl, hu, he⟩ := ostrowski_congruence hA hP k
  rw [he]
  exact ⟨mul_le_mul_of_nonneg_right hl hk, mul_le_mul_of_nonneg_right hu hk⟩

/-- Congruence bounds at a nonpositive eigenvalue. -/
theorem ostrowski_congruence_of_nonpos (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n)
    (hk : eigVal hA k ≤ 0) :
    eigVal (isHermitian_gram P) ⟨0, Nat.zero_lt_of_lt k.isLt⟩ * eigVal hA k ≤
      eigVal (isHermitian_congruence hA P) k ∧
    eigVal (isHermitian_congruence hA P) k ≤
      eigVal (isHermitian_gram P) ⟨n - 1, by have := k.isLt; omega⟩ * eigVal hA k := by
  obtain ⟨θ, hl, hu, he⟩ := ostrowski_congruence hA hP k
  rw [he]
  exact ⟨mul_le_mul_of_nonpos_right hu hk, mul_le_mul_of_nonpos_right hl hk⟩

/-- The two endpoint products bound the congruent eigenvalue for either sign. -/
theorem ostrowski_congruence_min_max (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n) :
    let a := eigVal (isHermitian_gram P) ⟨n - 1, by have := k.isLt; omega⟩ * eigVal hA k
    let b := eigVal (isHermitian_gram P) ⟨0, Nat.zero_lt_of_lt k.isLt⟩ * eigVal hA k
    min a b ≤ eigVal (isHermitian_congruence hA P) k ∧
      eigVal (isHermitian_congruence hA P) k ≤ max a b := by
  rcases le_total 0 (eigVal hA k) with hp | hn
  · obtain ⟨hl, hu⟩ := ostrowski_congruence_of_nonneg hA hP k hp
    exact ⟨(min_le_left _ _).trans hl, hu.trans (le_max_right _ _)⟩
  · obtain ⟨hl, hu⟩ := ostrowski_congruence_of_nonpos hA hP k hn
    exact ⟨(min_le_right _ _).trans hl, hu.trans (le_max_left _ _)⟩

/-! ## Sylvester's law of inertia -/

private theorem positive_factor (hA : A.IsHermitian) (hP : IsUnit P) (k : Fin n) :
    ∃ θ : ℝ, 0 < θ ∧ eigVal (isHermitian_congruence hA P) k = θ * eigVal hA k := by
  obtain ⟨θ, hl, _, he⟩ := ostrowski_congruence hA hP k
  have hg : (Pᵀ * P).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self P (mulVec_injective_of_isUnit hP)
  rw [eigVal_index] at hl
  exact ⟨θ, (hg.eigenvalues_pos _).trans_le hl, he⟩

/-- Invertible congruence preserves the positive index. -/
theorem posInertia_congruence (hA : A.IsHermitian) (hP : IsUnit P) :
    posInertia (isHermitian_congruence hA P) = posInertia hA := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro k _
  obtain ⟨θ, hp, he⟩ := positive_factor hA hP k
  simp only [he, mul_pos_iff_of_pos_left hp]

/-- Invertible congruence preserves the negative index. -/
theorem negInertia_congruence (hA : A.IsHermitian) (hP : IsUnit P) :
    negInertia (isHermitian_congruence hA P) = negInertia hA := by
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro k _
  obtain ⟨θ, hp, he⟩ := positive_factor hA hP k
  rw [he]
  constructor
  · exact fun h => lt_of_not_ge fun hk => h.not_ge (mul_nonneg hp.le hk)
  · exact mul_neg_of_pos_of_neg hp

/-- Invertible congruence preserves the zero index. -/
theorem zeroInertia_congruence (hA : A.IsHermitian) (hP : IsUnit P) :
    zeroInertia (isHermitian_congruence hA P) = zeroInertia hA := by
  have ht := posInertia_add_negInertia_add_zeroInertia (isHermitian_congruence hA P)
  rw [posInertia_congruence hA hP, negInertia_congruence hA hP] at ht
  have := posInertia_add_negInertia_add_zeroInertia hA
  omega

/-- Invertible congruence preserves the signature. -/
theorem signature_congruence (hA : A.IsHermitian) (hP : IsUnit P) :
    signature (isHermitian_congruence hA P) = signature hA := by
  simp only [signature, posInertia_congruence hA hP, negInertia_congruence hA hP]

/-! ## Classification by the canonical diagonal form -/

/-- The `n × n` diagonal signature matrix with `p` entries equal to `1`, `m` entries equal to `-1`,
and the remaining entries `0` (intended for `p + m ≤ n`; truncated at `n` otherwise). -/
def canonicalSignatureMatrix (p m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i : Fin n => if i.val < p then 1 else if i.val < p + m then -1 else 0)

/-- Reverse the suffix after the positive eigenvalues. This moves the negative
eigenvalues ahead of the zeros while leaving all positive eigenvectors in place. -/
private def suffixIndex (p : ℕ) (i : Fin n) : Fin n :=
  if h : i.val < p then i else ⟨n + p - 1 - i.val, by have := i.isLt; omega⟩

private theorem suffix_involutive (p : ℕ) : Function.Involutive (@suffixIndex n p) := by
  intro i
  have := i.isLt
  apply Fin.ext
  simp only [suffixIndex]
  split_ifs <;> simp_all <;> omega

private def normalizeScale (t : ℝ) : ℝ := if t = 0 then 1 else (Real.sqrt |t|)⁻¹

private theorem normalizeScale_ne_zero (t : ℝ) : normalizeScale t ≠ 0 := by
  by_cases h : t = 0
  · simp [normalizeScale, h]
  · simp [normalizeScale, h]

private theorem normalized_entry (t : ℝ) : normalizeScale t * t * normalizeScale t =
    if 0 < t then 1 else if t < 0 then -1 else 0 := by
  rcases lt_trichotomy 0 t with hp | hz | hn
  · simp only [normalizeScale, ite_eq_right hp.ne', ite_eq_left hp, abs_of_pos hp]
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  · simp [← hz, normalizeScale]
  · simp only [normalizeScale, ite_eq_right hn.ne, ite_eq_right hn.not_gt, ite_eq_left hn,
      abs_of_neg hn]
    field_simp [(Real.sqrt_pos.mpr (neg_pos.mpr hn)).ne']
    nlinarith [Real.sq_sqrt (neg_nonneg.mpr hn.le)]

private theorem congruence_mul (A Q S : Matrix (Fin n) (Fin n) ℝ) :
    (Q * S)ᵀ * A * (Q * S) = Sᵀ * (Qᵀ * A * Q) * S := by
  simp only [transpose_mul, mul_assoc]

/-- Diagonalization by an arbitrary permutation of the ordered orthonormal eigenbasis. -/
private theorem diagonalize_reindexed (hA : A.IsHermitian) (e : Equiv.Perm (Fin n)) :
    ∃ Q : Matrix (Fin n) (Fin n) ℝ, IsUnit Q ∧
      Qᵀ * A * Q = diagonal fun j => eigVal hA (e j) := by
  let b := (orderedEigenbasis hA).reindex e.symm
  let a := EuclideanSpace.basisFun (Fin n) ℝ
  let Q := a.toBasis.toMatrix b.toBasis
  have hQ : Q ∈ unitaryGroup (Fin n) ℝ := a.toMatrix_orthonormalBasis_mem_unitary b
  have horth : Qᵀ * Q = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hQ.1
  refine ⟨Q, Unitary.isUnit_coe (U := ⟨Q, hQ⟩), ?_⟩
  have hev : A * Q = Q * diagonal (fun j => eigVal hA (e j)) := by
    ext i j
    rw [mul_diagonal]
    change (toEuclideanLin A (b j)) i = b j i * eigVal hA (e j)
    have hj : b j = orderedEigenbasis hA (e j) := (orderedEigenbasis hA).reindex_apply e.symm j
    rw [hj, apply_orderedEigenbasis, mul_comm]
    rfl
  rw [mul_assoc, hev, ← mul_assoc, horth, one_mul]

/-- Every symmetric matrix is congruent to the diagonal form determined by its inertia. -/
theorem congruent_canonicalSignatureMatrix (hA : A.IsHermitian) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧
      Pᵀ * A * P = canonicalSignatureMatrix (posInertia hA) (negInertia hA) n := by
  let p := posInertia hA
  let m := negInertia hA
  let e : Equiv.Perm (Fin n) := (suffix_involutive p).toPerm _
  let d (i : Fin n) := eigVal hA (e i)
  have ht : p + m ≤ n := by have := posInertia_add_negInertia_add_zeroInertia hA; omega
  have hp (i : Fin n) : 0 < d i ↔ i.val < p := by
    change 0 < eigVal hA (suffixIndex p i) ↔ _
    rw [pos_index]
    change (suffixIndex p i).val < p ↔ _
    have := i.isLt
    unfold suffixIndex
    split_ifs <;> simp_all
    omega
  have hm (i : Fin n) (hi : ¬ i.val < p) : d i < 0 ↔ i.val < p + m := by
    change eigVal hA (suffixIndex p i) < 0 ↔ _
    rw [neg_index]
    change n - m ≤ (suffixIndex p i).val ↔ _
    simp only [suffixIndex, dite_eq_right hi]
    have := i.isLt
    omega
  obtain ⟨Q, hQ, hdiag⟩ := diagonalize_reindexed hA e
  let S := diagonal (fun i => normalizeScale (d i))
  have hS : IsUnit S := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
    isUnit_iff_ne_zero.mpr (normalizeScale_ne_zero (d i)))
  refine ⟨Q * S, hQ.mul hS, ?_⟩
  rw [congruence_mul, hdiag]
  change Sᵀ * diagonal d * S = _
  simp only [S, diagonal_transpose, diagonal_mul_diagonal, canonicalSignatureMatrix]
  apply congrArg diagonal
  funext i
  simp only [normalized_entry, hp i]
  change (if i.val < p then 1 else if d i < 0 then -1 else 0) =
    (if i.val < p then 1 else if i.val < p + m then -1 else 0)
  by_cases hi : i.val < p
  · simp [hi]
  · simp [hi, hm i hi]

/-- Two real symmetric matrices are congruent exactly when their inertia triples agree. -/
theorem congruent_iff_same_inertia (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ Pᵀ * A * P = B) ↔
      posInertia hA = posInertia hB ∧ negInertia hA = negInertia hB ∧
      zeroInertia hA = zeroInertia hB := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨(posInertia_congruence hA hP).symm, (negInertia_congruence hA hP).symm,
      (zeroInertia_congruence hA hP).symm⟩
  · rintro ⟨hp, hm, _⟩
    obtain ⟨P, hP, hPA⟩ := congruent_canonicalSignatureMatrix hA
    obtain ⟨Q, ⟨u, rfl⟩, hQB⟩ := congruent_canonicalSignatureMatrix hB
    let V := (↑u⁻¹ : Matrix (Fin n) (Fin n) ℝ)
    refine ⟨P * V, hP.mul u⁻¹.isUnit, ?_⟩
    rw [congruence_mul, hPA, hp, hm, ← hQB, ← congruence_mul]
    simp [V]

end SylvesterInertia
