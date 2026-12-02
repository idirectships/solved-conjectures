import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational eigenvalue inequalities for real symmetric matrices

Scope: real symmetric (`IsHermitian` over `ℝ`) `n × n` matrices. Eigenvalues are numbered from
zero in decreasing order with multiplicity (`eigVal hA 0` is the largest). The Rayleigh
quotient `⟨x, Ax⟩ / ‖x‖²` is taken to be `0` at `x = 0`.

Contents: spectral expansion of the Rayleigh quotient; Courant–Fischer max-min and min-max
principles (with attaining subspaces); Weyl monotonicity, sum inequalities, and perturbation
bounds in the Euclidean operator norm; `‖A‖ = max |λ₀| |λₙ₋₁|`; and Cauchy interlacing for
principal submatrices. Initial and final segments of an orthonormal eigenbasis realize the two
Courant–Fischer extrema; dimension estimates for subspace intersections give the sum
inequalities and interlacing. All `k : Fin n` statements are trivially empty when `n = 0`.
-/

noncomputable section

open Matrix Module

namespace MatrixWeyl

local notation "Space" d:arg => EuclideanSpace ℝ (Fin d)

variable {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}

/-- The eigenvalues in decreasing order, counted with multiplicity. Index `0` is the largest. -/
def eigVal (hA : A.IsHermitian) (k : Fin n) : ℝ :=
  hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm)

/-- The ordered eigenvalues are antitone (non-increasing) in the zero-based index. -/
theorem eigVal_antitone (hA : A.IsHermitian) : Antitone (eigVal hA) :=
  fun _ _ h => hA.eigenvalues₀_antitone h

/-- Agrees with Mathlib's `IsHermitian.eigenvalues` after reindexing `Fin n ≃ Fin (card (Fin n))`. -/
theorem eigVal_eq_eigenvalues (hA : A.IsHermitian) (k : Fin n) :
    eigVal hA k = hA.eigenvalues ((Fintype.equivOfCardEq (Fintype.card_fin _))
      (k.cast (Fintype.card_fin n).symm)) := by
  simp [IsHermitian.eigenvalues, eigVal]

/-- The Rayleigh quotient `⟨x, Ax⟩ / ‖x‖²`; by Lean's `x / 0 = 0` convention it is `0` at `x = 0`. -/
def rayleigh (A : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x (toEuclideanLin A x) / ‖x‖ ^ 2

/-- Expresses the Rayleigh quotient in standard coordinate dot products. -/
theorem rayleigh_eq_dotProduct (x : Space n) :
    rayleigh A x = (x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)) / (x.ofLp ⬝ᵥ x.ofLp) := by
  rw [rayleigh, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm, toLpLin_apply]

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

/-- The Rayleigh quotient expressed as a weighted average of eigenvalues in the eigenbasis. -/
theorem rayleigh_spectral_expansion (hA : A.IsHermitian) (x : Space n) :
    rayleigh A x = (∑ i, eigVal hA i * inner ℝ (orderedEigenbasis hA i) x ^ 2) /
      (∑ i, inner ℝ (orderedEigenbasis hA i) x ^ 2) := by
  rw [rayleigh, quadratic_spectral_expansion hA, sum_coordinates_sq]

/-! ## Courant–Fischer variational principles -/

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

/-- Courant–Fischer max-min principle: `λ_k(A)` is the greatest uniform lower bound on the
Rayleigh quotient over nonzero vectors in a subspace of dimension `k + 1` (attained). -/
theorem courant_fischer_max_min (hA : A.IsHermitian) (k : Fin n) :
    eigVal hA k = sSup {a : ℝ | ∃ W : Submodule ℝ (Space n), finrank ℝ W = k.val + 1 ∧
      ∀ x ∈ W, x ≠ 0 → a ≤ rayleigh A x} := by
  symm
  apply IsGreatest.csSup_eq
  refine ⟨max_min_witness hA k, ?_⟩
  rintro a ⟨W, hW, ha⟩
  obtain ⟨x, hx, hx₀, hk⟩ := max_min_bound hA k W hW.ge
  exact (ha x hx hx₀).trans hk

/-- Courant–Fischer min-max principle: `λ_k(A)` is the least uniform upper bound on the
Rayleigh quotient over nonzero vectors in a subspace of dimension `n - k` (attained). -/
theorem courant_fischer_min_max (hA : A.IsHermitian) (k : Fin n) :
    eigVal hA k = sInf {b : ℝ | ∃ V : Submodule ℝ (Space n), finrank ℝ V = n - k.val ∧
      ∀ x ∈ V, x ≠ 0 → rayleigh A x ≤ b} := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨min_max_witness hA k, ?_⟩
  rintro b ⟨V, hV, hb⟩
  obtain ⟨x, hx, hx₀, hk⟩ := min_max_bound hA k V hV.ge
  exact hk.trans (hb x hx hx₀)

/-! ## Weyl inequalities -/

/-- Additivity of the Rayleigh quotient in the matrix argument. -/
theorem rayleigh_add (A B : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    rayleigh (A + B) x = rayleigh A x + rayleigh B x := by
  simp [rayleigh, inner_add_right, add_div]

/-- Monotonicity of the Rayleigh quotient in the Loewner order (`B - A` positive semidefinite). -/
theorem rayleigh_mono (h : (B - A).PosSemidef) (x : Space n) :
    rayleigh A x ≤ rayleigh B x := by
  have hp := h.dotProduct_mulVec_nonneg x.ofLp
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at hp
  rw [rayleigh_eq_dotProduct, rayleigh_eq_dotProduct]
  exact div_le_div_of_nonneg_right hp (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))

/-- Loewner monotonicity: if `B - A` is positive semidefinite, then `λ_k(A) ≤ λ_k(B)` for all `k`. -/
theorem weyl_mono (hA : A.IsHermitian) (hB : B.IsHermitian) (h : (B - A).PosSemidef)
    (k : Fin n) : eigVal hA k ≤ eigVal hB k := by
  obtain ⟨W, hW, hw⟩ := max_min_witness hA k
  obtain ⟨x, hx, hx₀, hb⟩ := max_min_bound hB k W hW.ge
  exact (hw x hx hx₀).trans ((rayleigh_mono h x).trans hb)

/-- Restates `weyl_mono` directly in terms of Mathlib's `IsHermitian.eigenvalues₀`. -/
theorem weyl_mono_eigenvalues₀ (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (B - A).PosSemidef) (k : Fin (Fintype.card (Fin n))) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k :=
  weyl_mono hA hB h (k.cast (Fintype.card_fin n))

/-- Upper Weyl sum inequality: `λ_{i+j}(A + B) ≤ λ_i(A) + λ_j(B)` for `i + j < n`
(zero-based indexing; the 1-based form is `λ_{i+j-1}`). -/
theorem weyl_sum_upper (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : Fin n) (hij : i.val + j.val < n) :
    eigVal (hA.add hB) ⟨i.val + j.val, hij⟩ ≤ eigVal hA i + eigVal hB j := by
  obtain ⟨U, hU, hu⟩ := min_max_witness hA i
  obtain ⟨V, hV, hv⟩ := min_max_witness hB j
  let k : Fin n := ⟨i.val + j.val, hij⟩
  have hd := intersection_dimension U V
  obtain ⟨x, hx, hx₀, hk⟩ := min_max_bound (hA.add hB) k (U ⊓ V)
    (by dsimp [k]; omega)
  rw [rayleigh_add] at hk
  exact hk.trans (add_le_add (hu x hx.1 hx₀) (hv x hx.2 hx₀))

/-- Lower Weyl sum inequality: `λ_i(A) + λ_j(B) ≤ λ_{i+j-(n-1)}(A + B)` for `i + j ≥ n - 1`
(zero-based indexing). -/
theorem weyl_sum_lower (hA : A.IsHermitian) (hB : B.IsHermitian)
    (i j : Fin n) (hij : n - 1 ≤ i.val + j.val) :
    eigVal hA i + eigVal hB j ≤
      eigVal (hA.add hB) ⟨i.val + j.val - (n - 1), by have := i.isLt; have := j.isLt; omega⟩ := by
  obtain ⟨U, hU, hu⟩ := max_min_witness hA i
  obtain ⟨V, hV, hv⟩ := max_min_witness hB j
  let k : Fin n := ⟨i.val + j.val - (n - 1), by have := i.isLt; have := j.isLt; omega⟩
  have hd := intersection_dimension U V
  obtain ⟨x, hx, hx₀, hk⟩ := max_min_bound (hA.add hB) k (U ⊓ V)
    (by dsimp [k]; have := i.isLt; omega)
  rw [rayleigh_add] at hk
  exact (add_le_add (hu x hx.1 hx₀) (hv x hx.2 hx₀)).trans hk

/-- Extreme Weyl sum bounds: `λ_k(A) + λ_{n-1}(B) ≤ λ_k(A + B) ≤ λ_k(A) + λ_0(B)`. -/
theorem weyl_sum_extremes (hA : A.IsHermitian) (hB : B.IsHermitian) (k : Fin n) :
    eigVal hA k + eigVal hB ⟨n - 1, by have := k.isLt; omega⟩ ≤ eigVal (hA.add hB) k ∧
      eigVal (hA.add hB) k ≤ eigVal hA k + eigVal hB ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := by
  constructor
  · simpa using weyl_sum_lower hA hB k ⟨n - 1, by have := k.isLt; omega⟩ (by simp)
  · simpa using weyl_sum_upper hA hB k ⟨0, Nat.zero_lt_of_lt k.isLt⟩ (by simp)

/-- On a unit eigenvector the quotient equals its eigenvalue. -/
theorem rayleigh_orderedEigenbasis (hA : A.IsHermitian) (i : Fin n) :
    rayleigh A (orderedEigenbasis hA i) = eigVal hA i := by
  simp [rayleigh, apply_orderedEigenbasis, real_inner_smul_right,
    (orderedEigenbasis hA).orthonormal.norm_eq_one]

private theorem rayleigh_eq_continuous (x : Space n) :
    rayleigh A x = (toEuclideanLin A).toContinuousLinearMap.rayleighQuotient x := by
  rw [rayleigh, ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    real_inner_comm]
  rfl

/-- The Euclidean operator norm bounds the absolute Rayleigh quotient at every vector. -/
theorem abs_rayleigh_le_opNorm (A : Matrix (Fin n) (Fin n) ℝ) (x : Space n) :
    |rayleigh A x| ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ := by
  rw [rayleigh_eq_continuous]
  exact ContinuousLinearMap.rayleighQuotient_le_norm _ _

/-- Every eigenvalue magnitude is bounded by the Euclidean operator norm. -/
theorem abs_eigVal_le_opNorm (hA : A.IsHermitian) (i : Fin n) :
    |eigVal hA i| ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ := by
  rw [← rayleigh_orderedEigenbasis hA i]
  exact abs_rayleigh_le_opNorm _ _

/-- For `n > 0`, the Euclidean operator norm of a symmetric matrix equals
`max |λ_0| |λ_{n-1}|`, its largest eigenvalue magnitude. -/
theorem opNorm_eq_max_abs_eigVal (hA : A.IsHermitian) (hn : 0 < n) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ =
      max |eigVal hA ⟨0, hn⟩| |eigVal hA ⟨n - 1, by omega⟩| := by
  apply le_antisymm _ (max_le (abs_eigVal_le_opNorm hA _) (abs_eigVal_le_opNorm hA _))
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _
    (isSymmetric_toEuclideanLin_iff.mpr hA)]
  apply ciSup_le
  intro x
  rw [← rayleigh_eq_continuous]
  by_cases hx : x = 0
  · simp only [hx, rayleigh, map_zero, inner_zero_left, norm_zero, zero_div, abs_zero]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hmem : x ∈ spectralSpan hA Finset.univ := by
    rw [spectralSpan, Finset.coe_univ, Set.image_univ]
    change x ∈ Submodule.span ℝ (Set.range (orderedEigenbasis hA).toBasis)
    rw [Basis.span_eq]
    exact Submodule.mem_top
  obtain ⟨hl, hu⟩ := weighted_bounds hA _ x hmem hx
    (fun i _ => eigVal_antitone hA (show i ≤ ⟨n - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt))
    (fun i _ => eigVal_antitone hA (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le _))
  exact abs_le.mpr ⟨(neg_le.mpr ((neg_le_abs _).trans (le_max_right _ _))).trans hl,
    hu.trans ((le_abs_self _).trans (le_max_left _ _))⟩

variable {E : Matrix (Fin n) (Fin n) ℝ}

/-- Weyl perturbation bound: `|λ_k(A + E) - λ_k(A)| ≤ ‖E‖`, where `‖E‖` is the Euclidean
(spectral) operator norm. -/
theorem weyl_perturbation (hA : A.IsHermitian) (hE : E.IsHermitian) (k : Fin n) :
    |eigVal (hA.add hE) k - eigVal hA k| ≤ ‖(toEuclideanLin E).toContinuousLinearMap‖ := by
  obtain ⟨hl, hu⟩ := weyl_sum_extremes hA hE k
  have hlast := (abs_le.mp (abs_eigVal_le_opNorm hE ⟨n - 1, by have := k.isLt; omega⟩)).1
  have hfirst := (abs_le.mp (abs_eigVal_le_opNorm hE ⟨0, Nat.zero_lt_of_lt k.isLt⟩)).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Restates `weyl_perturbation` directly in terms of Mathlib's `IsHermitian.eigenvalues₀`. -/
theorem weyl_perturbation_eigenvalues₀ (hA : A.IsHermitian) (hE : E.IsHermitian)
    (k : Fin (Fintype.card (Fin n))) :
    |(hA.add hE).eigenvalues₀ k - hA.eigenvalues₀ k| ≤ ‖(toEuclideanLin E).toContinuousLinearMap‖ :=
  weyl_perturbation hA hE (k.cast (Fintype.card_fin n))

/-! ## Cauchy interlacing -/

section Compression

variable {m : ℕ}

/-- Restriction to the selected coordinates, represented in the standard bases. -/
private def restrictionMatrix (f : Fin m ↪ Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ).submatrix f id

private theorem restriction_mul (f : Fin m ↪ Fin n) {p : ℕ}
    (C : Matrix (Fin n) (Fin p) ℝ) (i : Fin m) (j : Fin p) :
    (restrictionMatrix f * C) i j = C (f i) j := by
  simp [restrictionMatrix, Matrix.mul_apply, Matrix.one_apply, ite_mul]

private theorem compression_eq (f : Fin m ↪ Fin n) :
    restrictionMatrix f * A * (restrictionMatrix f)ᵀ = A.submatrix f f := by
  ext i j
  simp [Matrix.mul_apply, restrictionMatrix, Matrix.one_apply, ite_mul, mul_ite]

private theorem restriction_mul_transpose (f : Fin m ↪ Fin n) :
    restrictionMatrix f * (restrictionMatrix f)ᵀ = 1 := by
  ext i j
  rw [restriction_mul]
  simp [restrictionMatrix, Matrix.one_apply, eq_comm]

/-- Extension by zero from the selected coordinates. -/
private def coordinateInclusion (f : Fin m ↪ Fin n) : Space m →ₗ[ℝ] Space n :=
  toEuclideanLin (restrictionMatrix f)ᵀ

private theorem coordinateInclusion_injective (f : Fin m ↪ Fin n) :
    Function.Injective (coordinateInclusion f) := by
  apply Function.LeftInverse.injective (g := toEuclideanLin (restrictionMatrix f))
  intro x
  simp [coordinateInclusion, toLpLin_apply, mulVec_mulVec, restriction_mul_transpose]

private theorem rayleigh_compression (f : Fin m ↪ Fin n) (x : Space m) :
    rayleigh A (coordinateInclusion f x) = rayleigh (A.submatrix f f) x := by
  let P := restrictionMatrix f
  rw [rayleigh_eq_dotProduct, rayleigh_eq_dotProduct]
  change ((Pᵀ *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ Pᵀ *ᵥ x.ofLp)) / ((Pᵀ *ᵥ x.ofLp) ⬝ᵥ (Pᵀ *ᵥ x.ofLp)) = _
  rw [dotProduct_comm (Pᵀ *ᵥ x.ofLp) (A *ᵥ _), dotProduct_transpose_mulVec,
    dotProduct_transpose_mulVec, mulVec_mulVec _ P A, mulVec_mulVec, mulVec_mulVec,
    compression_eq, restriction_mul_transpose, one_mulVec]

/-- Cauchy interlacing for a principal submatrix `A.submatrix f f` selected by any injection
`f : Fin m ↪ Fin n`: `λ_{k+(n-m)}(A) ≤ λ_k(A_f) ≤ λ_k(A)` for `k : Fin m`. The side conditions
`hk` and `hk₂` hold automatically since `k < m ≤ n` and only supply the `Fin n` indices. -/
theorem cauchy_interlacing (hA : A.IsHermitian) (f : Fin m ↪ Fin n) (k : Fin m)
    (hk : k.val + (n - m) < n) (hk₂ : k.val < n) :
    eigVal hA ⟨k.val + (n - m), hk⟩ ≤ eigVal (hA.submatrix f) k ∧
      eigVal (hA.submatrix f) k ≤ eigVal hA ⟨k.val, hk₂⟩ := by
  let L := coordinateInclusion f
  have hdim (W : Submodule ℝ (Space m)) : finrank ℝ (W.map L) = finrank ℝ W :=
    (W.equivMapOfInjective L (coordinateInclusion_injective f)).finrank_eq.symm
  have hne {x : Space m} (hx : L x ≠ 0) : x ≠ 0 := fun h => hx (h ▸ L.map_zero)
  have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding f
  constructor
  · obtain ⟨V, hV, hv⟩ := min_max_witness (hA.submatrix f) k
    obtain ⟨_, ⟨x, hx, rfl⟩, hx₀, hl⟩ := min_max_bound hA ⟨_, hk⟩ (V.map L)
      (by rw [hdim, hV]; dsimp; omega)
    exact hl.trans ((rayleigh_compression f x).le.trans (hv x hx (hne hx₀)))
  · obtain ⟨W, hW, hw⟩ := max_min_witness (hA.submatrix f) k
    obtain ⟨_, ⟨x, hx, rfl⟩, hx₀, hu⟩ := max_min_bound hA ⟨_, hk₂⟩ (W.map L)
      (by rw [hdim, hW])
    exact (hw x hx (hne hx₀)).trans ((rayleigh_compression f x).ge.trans hu)

/-- Deleting row `r` and column `r` of an `(n + 1) × (n + 1)` symmetric matrix interlaces
consecutive eigenvalues: `λ_{k+1}(A) ≤ λ_k(A_r) ≤ λ_k(A)`. -/
theorem cauchy_interlacing_delete {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (r : Fin (n + 1)) (k : Fin n) :
    eigVal hA k.succ ≤ eigVal (hA.submatrix r.succAbove) k ∧
      eigVal (hA.submatrix r.succAbove) k ≤ eigVal hA k.castSucc := by
  let f : Fin n ↪ Fin (n + 1) := ⟨r.succAbove, r.succAboveEmb.injective⟩
  have h := cauchy_interlacing hA f k (by have := k.isLt; omega) k.castSucc.isLt
  have he : (⟨k.val + (n + 1 - n), by have := k.isLt; omega⟩ : Fin (n + 1)) = k.succ :=
    Fin.ext (by simp)
  rw [he] at h
  exact h

/-- Restates `cauchy_interlacing_delete` directly in terms of Mathlib's `IsHermitian.eigenvalues₀`. -/
theorem cauchy_interlacing_delete_eigenvalues₀ {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : A.IsHermitian) (r : Fin (n + 1)) (k : Fin n) :
    hA.eigenvalues₀ (k.succ.cast (Fintype.card_fin _).symm) ≤
        (hA.submatrix r.succAbove).eigenvalues₀ (k.cast (Fintype.card_fin _).symm) ∧
      (hA.submatrix r.succAbove).eigenvalues₀ (k.cast (Fintype.card_fin _).symm) ≤
        hA.eigenvalues₀ (k.castSucc.cast (Fintype.card_fin _).symm) :=
  cauchy_interlacing_delete hA r k

end Compression

end MatrixWeyl
