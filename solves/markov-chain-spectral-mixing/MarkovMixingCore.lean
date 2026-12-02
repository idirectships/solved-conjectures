import Mathlib

/-!
# Spectral mixing for finite reversible Markov chains

Transition matrices `P` act on observables on the left (`P *ᵥ f`, column-vector convention)
and on distributions on the right (`π ᵥ* P`, row-vector convention).
Conjugation by `diag(√π)` carries the `L²(π)` inner product to the Euclidean dot product,
turning a reversible transition matrix into a real symmetric matrix `symmMatrix P π`.
-/

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

namespace MarkovMixing

variable {V : Type*}

/-- Pointwise strict positivity of a weight function `π`. -/
def IsStrictlyPos (π : V → ℝ) : Prop := ∀ x, 0 < π x

/-- Detailed balance (`π x * P x y = π y * P y x`) without positivity or normalization assumptions. -/
def IsReversible (P : Matrix V V ℝ) (π : V → ℝ) : Prop :=
  ∀ x y, π x * P x y = π y * P y x

variable [Fintype V]

/-- Row-stochasticity: nonnegative entries with every row summing to `1`. -/
def IsStochastic (P : Matrix V V ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

/-- Finite probability distribution: nonnegative weights summing to `1`. -/
def IsProbDist (π : V → ℝ) : Prop := (∀ x, 0 ≤ π x) ∧ ∑ x, π x = 1

/-- Weighted inner product `⟨f, g⟩_π = ∑ x, π x * f x * g x`. -/
def πInner (π f g : V → ℝ) : ℝ := ∑ x, π x * f x * g x

/-- Weighted expectation `E_π[f] = ∑ x, π x * f x`. -/
def πMean (π f : V → ℝ) : ℝ := ∑ x, π x * f x

/-- Squared `L²(π)` norm `‖f‖_{L²(π)}² = ∑ x, π x * (f x)²`. -/
def πNormSq (π f : V → ℝ) : ℝ := ∑ x, π x * (f x) ^ 2

/-- Weighted variance `Var_π(f) = ∑ x, π x * (f x - E_π[f])²`. -/
def πVar (π f : V → ℝ) : ℝ := ∑ x, π x * (f x - πMean π f) ^ 2

/-- Total variation distance `TV(μ, ν) = (1 / 2) * ∑ y, |μ y - ν y|` for arbitrary real functions `μ, ν`. -/
def tvDist (μ ν : V → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ y, |μ y - ν y|

variable {P : Matrix V V ℝ} {π : V → ℝ}

/-- Detailed balance implies `π` is left-invariant at every coordinate (a stationary distribution when `IsProbDist π`). -/
theorem stationary_coordinate (hP : IsStochastic P) (hr : IsReversible P π) (y : V) :
    ∑ x, π x * P x y = π y := by
  calc
    _ = ∑ x, π y * P y x := sum_congr rfl fun x _ => hr x y
    _ = π y := by rw [← mul_sum, hP.2, mul_one]

/-- Detailed balance implies `π ᵥ* P = π` (invariant measure; stationary distribution when `IsProbDist π`). -/
theorem stationary (hP : IsStochastic P) (hr : IsReversible P π) : π ᵥ* P = π :=
  funext (stationary_coordinate hP hr)

/-- Applying `P` preserves the `π`-mean of any observable. -/
theorem mean_preserved (hP : IsStochastic P) (hr : IsReversible P π) (f : V → ℝ) :
    πMean π (P *ᵥ f) = πMean π f := by
  change π ⬝ᵥ (P *ᵥ f) = π ⬝ᵥ f
  rw [dotProduct_mulVec, stationary hP hr]

/-- Reversibility makes `f ↦ P *ᵥ f` self-adjoint with respect to `πInner`. -/
theorem self_adjoint (hr : IsReversible P π) (f g : V → ℝ) :
    πInner π (P *ᵥ f) g = πInner π f (P *ᵥ g) := by
  unfold πInner Matrix.mulVec dotProduct
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  calc
    _ = (π x * P x y) * (f y * g x) := by ring
    _ = (π y * P y x) * (f y * g x) := by rw [hr x y]
    _ = _ := by ring

theorem mulVec_const (hP : IsStochastic P) (c : ℝ) :
    P *ᵥ (fun _ => c) = fun _ => c := by
  funext x
  change ∑ y, P x y * c = c
  rw [← sum_mul, hP.2, one_mul]

private theorem abs_le_one_of_eigenpair (hP : IsStochastic P) {r : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (he : P *ᵥ v = r • v) : |r| ≤ 1 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hv
  obtain ⟨x, _, hx⟩ := univ.exists_max_image (fun y => |v y|) ⟨z, mem_univ z⟩
  have hxpos : 0 < |v x| := (abs_pos.mpr hz).trans_le (hx z (mem_univ z))
  apply le_of_mul_le_mul_right (a := |v x|) _ hxpos
  calc
    |r| * |v x| = |∑ y, P x y * v y| := by
      rw [← abs_mul]
      exact congrArg abs (congrFun he x).symm
    _ ≤ ∑ y, |P x y * v y| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ y, P x y * |v x| := by
      refine sum_le_sum fun y _ => ?_
      rw [abs_mul, abs_of_nonneg (hP.1 x y)]
      exact mul_le_mul_of_nonneg_left (hx y (mem_univ y)) (hP.1 x y)
    _ = 1 * |v x| := by rw [← sum_mul, hP.2]

variable [DecidableEq V]

theorem stochastic_pow (hP : IsStochastic P) (t : ℕ) : IsStochastic (P ^ t) :=
  Matrix.mem_rowStochastic_iff_sum.mp
    ((Matrix.rowStochastic ℝ V).pow_mem (Matrix.mem_rowStochastic_iff_sum.mpr hP) t)

theorem stationary_pow (hP : IsStochastic P) (hr : IsReversible P π) (t : ℕ) :
    π ᵥ* (P ^ t) = π := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← vecMul_vecMul, ih, stationary hP hr]

theorem reversible_pow (hr : IsReversible P π) (t : ℕ) : IsReversible (P ^ t) π := by
  induction t with
  | zero =>
    intro x y
    by_cases h : x = y
    · subst y
      rfl
    · rw [pow_zero, Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), mul_zero, mul_zero]
  | succ t ih =>
    intro x y
    calc
      π x * (P ^ (t + 1)) x y = ∑ z, π x * ((P ^ t) x z * P z y) := by
        rw [pow_succ, Matrix.mul_apply, mul_sum]
      _ = ∑ z, π y * (P y z * (P ^ t) z x) := by
        refine sum_congr rfl fun z _ => ?_
        calc
          _ = (π x * (P ^ t) x z) * P z y := by ring
          _ = (π z * P z y) * (P ^ t) z x := by rw [ih x z]; ring
          _ = _ := by rw [hr z y]; ring
      _ = π y * (P ^ (t + 1)) y x := by rw [pow_succ' P, Matrix.mul_apply, mul_sum]

theorem eigenvalue_mem_Icc (hP : IsStochastic P) {r : ℝ}
    (hr : Module.End.HasEigenvalue P.toLin' r) : r ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  exact abs_le.mp (abs_le_one_of_eigenpair hP hv.2 hv.apply_eq_smul)

theorem constant_eigenvector [Nonempty V] (hP : IsStochastic P) :
    Module.End.HasEigenvector P.toLin' 1 (fun _ => (1 : ℝ)) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [Matrix.toLin'_apply, one_smul, mulVec_const hP]
  · intro h
    exact one_ne_zero (congrFun h (Classical.arbitrary V))

def symmMatrix (P : Matrix V V ℝ) (π : V → ℝ) : Matrix V V ℝ :=
  diagonal (fun x => Real.sqrt (π x)) * P * diagonal (fun x => (Real.sqrt (π x))⁻¹)

theorem symmMatrix_apply (x y : V) :
    symmMatrix P π x y = Real.sqrt (π x) * P x y / Real.sqrt (π y) := by
  simp only [symmMatrix, mul_diagonal, diagonal_mul, div_eq_mul_inv]

theorem symmMatrix_isHermitian (hp : IsStrictlyPos π) (hr : IsReversible P π) :
    (symmMatrix P π).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [star_trivial, symmMatrix_apply]
  apply (div_eq_div_iff (Real.sqrt_pos.mpr (hp x)).ne' (Real.sqrt_pos.mpr (hp y)).ne').mpr
  calc
    _ = (Real.sqrt (π y)) ^ 2 * P y x := by ring
    _ = (Real.sqrt (π x)) ^ 2 * P x y := by
      rw [Real.sq_sqrt (hp y).le, Real.sq_sqrt (hp x).le, hr y x]
    _ = _ := by ring

theorem symmMatrix_pow (hp : IsStrictlyPos π) (t : ℕ) :
    (symmMatrix P π) ^ t = symmMatrix (P ^ t) π := by
  let D := diagonal (fun x => Real.sqrt (π x))
  let E := diagonal (fun x => (Real.sqrt (π x))⁻¹)
  have hn (x : V) := (Real.sqrt_pos.mpr (hp x)).ne'
  have hDE : D * E = 1 := by simp [D, E, hn]
  have hED : E * D = 1 := by simp [D, E, hn]
  change (D * P * E) ^ t = D * P ^ t * E
  induction t with
  | zero => simp [hDE]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ P]
    calc
      _ = D * P ^ t * (E * D) * P * E := by simp only [mul_assoc]
      _ = _ := by simp [hED, mul_assoc]

private def weighted (π f : V → ℝ) : V → ℝ := fun x => Real.sqrt (π x) * f x

private theorem symm_weighted (hp : IsStrictlyPos π) (f : V → ℝ) :
    symmMatrix P π *ᵥ weighted π f = weighted π (P *ᵥ f) := by
  funext x
  change (∑ y, symmMatrix P π x y * (Real.sqrt (π y) * f y)) =
    Real.sqrt (π x) * ∑ y, P x y * f y
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [symmMatrix_apply, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hp y)).ne',
    mul_assoc]

theorem sqrt_fixed (hp : IsStrictlyPos π) (hP : IsStochastic P) :
    symmMatrix P π *ᵥ (fun x => Real.sqrt (π x)) = fun x => Real.sqrt (π x) := by
  have hw : weighted π (fun _ => 1) = fun x => Real.sqrt (π x) := by
    funext x
    exact mul_one _
  simpa only [mulVec_const hP, hw] using symm_weighted (P := P) hp (fun _ => 1)

theorem sqrt_eigenvector [Nonempty V] (hp : IsStrictlyPos π) (hP : IsStochastic P) :
    Module.End.HasEigenvector (symmMatrix P π).toLin' 1 (fun x => Real.sqrt (π x)) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
  · rw [Matrix.toLin'_apply, one_smul, sqrt_fixed hp hP]
  · intro h
    exact (Real.sqrt_pos.mpr (hp (Classical.arbitrary V))).ne' (congrFun h _)

private theorem pull_eigenpair (hp : IsStrictlyPos π) {r : ℝ} {v : V → ℝ}
    (hv : v ≠ 0) (he : symmMatrix P π *ᵥ v = r • v) :
    ∃ u : V → ℝ, u ≠ 0 ∧ P *ᵥ u = r • u := by
  let u := fun x => v x / Real.sqrt (π x)
  have hn (x : V) := (Real.sqrt_pos.mpr (hp x)).ne'
  have hu : weighted π u = v := by
    funext x
    change Real.sqrt (π x) * (v x / Real.sqrt (π x)) = v x
    rw [mul_comm, div_mul_cancel₀ _ (hn x)]
  refine ⟨u, ?_, ?_⟩
  · intro h
    apply hv
    rw [← hu, h]
    funext x
    exact mul_zero _
  · have h := symm_weighted (P := P) hp u
    rw [hu, he, ← hu] at h
    funext x
    apply mul_left_cancel₀ (hn x)
    have hx := congrFun h x
    change r * (Real.sqrt (π x) * u x) = Real.sqrt (π x) * (P *ᵥ u) x at hx
    change Real.sqrt (π x) * (P *ᵥ u) x = Real.sqrt (π x) * (r * u x)
    linarith only [hx]

theorem symm_eigenvalue_mem_Icc (hP : IsStochastic P) (hp : IsStrictlyPos π) {r : ℝ}
    (hr : Module.End.HasEigenvalue (symmMatrix P π).toLin' r) : r ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨v, hv⟩ := hr.exists_hasEigenvector
  obtain ⟨u, hu, he⟩ := pull_eigenpair (P := P) hp hv.2 hv.apply_eq_smul
  exact abs_le.mp (abs_le_one_of_eigenpair hP hu he)

private abbrev eigVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) : V → ℝ :=
  ⇑(hA.eigenvectorBasis i)

private theorem eigVec_ne_zero {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    eigVec hA i ≠ 0 :=
  (WithLp.ofLp_eq_zero 2).ne.2 (hA.eigenvectorBasis.orthonormal.ne_zero i)

private def orderIndex (V : Type*) [Fintype V] : V ≃ Fin (Fintype.card V) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm

-- Relies on Mathlib's internal `eigenvalues`/`eigenvalues₀` indexing equivalence.
private theorem eigenvalue_at {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) :
    hA.eigenvalues i = hA.eigenvalues₀ (orderIndex V i) := rfl

/-- Every ordered eigenvalue of `symmMatrix P π` lies in `[-1, 1]`. -/
theorem ordered_eigenvalue_mem_Icc (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hS : (symmMatrix P π).IsHermitian) (j : Fin (Fintype.card V)) :
    hS.eigenvalues₀ j ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨i, rfl⟩ := (orderIndex V).surjective j
  rw [← eigenvalue_at hS i]
  obtain ⟨u, hu, he⟩ := pull_eigenpair hp (eigVec_ne_zero hS i) (hS.mulVec_eigenvectorBasis i)
  exact abs_le.mp (abs_le_one_of_eigenpair hP hu he)

/-- The top descending eigenvalue of `symmMatrix P π` is `1` (without asserting simplicity). -/
theorem largest_eigenvalue [Nonempty V] (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hS : (symmMatrix P π).IsHermitian) :
    hS.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = 1 := by
  have he := Module.End.hasEigenvalue_of_hasEigenvector (sqrt_eigenvector hp hP)
  have hs := he.mem_spectrum
  rw [Matrix.spectrum_toLin', hS.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i, hi⟩ := hs
  apply le_antisymm (ordered_eigenvalue_mem_Icc hP hp hS _).2
  rw [← hi, eigenvalue_at hS i]
  exact hS.eigenvalues₀_antitone (show (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≤ orderIndex V i
    from Nat.zero_le _)

/-- The absolute values of the descending eigenvalues after index `0`, together with `0`. -/
private def tailMagnitudes {A : Matrix V V ℝ} (hA : A.IsHermitian) : Finset ℝ :=
  insert 0 ((univ.filter fun j : Fin (Fintype.card V) => 0 < j.val).image
    (fun j => |hA.eigenvalues₀ j|))

/-- Second largest eigenvalue modulus (SLEM) of a Hermitian matrix: `max(0, max_{j ≥ 1} |λ_j|)`
for descending `eigenvalues₀`. Intended for `symmMatrix P π`; equals `0` when `card V ≤ 1` and
may equal `1` for reducible or periodic chains. -/
def slem {A : Matrix V V ℝ} (hA : A.IsHermitian) : ℝ :=
  (tailMagnitudes hA).max' (insert_nonempty _ _)

theorem slem_nonneg {A : Matrix V V ℝ} (hA : A.IsHermitian) : 0 ≤ slem hA :=
  le_max' (tailMagnitudes hA) 0 (mem_insert_self _ _)

private theorem tail_le_slem {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {j : Fin (Fintype.card V)} (hj : 0 < j.val) : |hA.eigenvalues₀ j| ≤ slem hA := by
  unfold slem tailMagnitudes
  apply le_max'
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hj⟩))

theorem slem_eq_zero_of_card_le_one {A : Matrix V V ℝ} (hA : A.IsHermitian)
    (hn : Fintype.card V ≤ 1) : slem hA = 0 := by
  apply le_antisymm _ (slem_nonneg hA)
  unfold slem tailMagnitudes
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact le_rfl
  · obtain ⟨j, hj, _⟩ := mem_image.mp ha
    have hpos := (mem_filter.mp hj).2
    have hlt := j.isLt
    omega

theorem slem_le_one (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hS : (symmMatrix P π).IsHermitian) : slem hS ≤ 1 := by
  unfold slem tailMagnitudes
  apply max'_le
  intro a ha
  rcases mem_insert.mp ha with rfl | ha
  · exact zero_le_one
  · obtain ⟨j, _, rfl⟩ := mem_image.mp ha
    exact abs_le.mpr (ordered_eigenvalue_mem_Icc hP hp hS j)

/-! ## Orthogonal expansion and contraction -/

private def coeff {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) (v : V → ℝ) : ℝ :=
  eigVec hA i ⬝ᵥ v

private theorem parseval {A : Matrix V V ℝ} (hA : A.IsHermitian) (v w : V → ℝ) :
    v ⬝ᵥ w = ∑ i, coeff hA i v * coeff hA i w := by
  have h := hA.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm v w]
  refine h.symm.trans (sum_congr rfl fun i _ => ?_)
  change (eigVec hA i ⬝ᵥ v) * (w ⬝ᵥ eigVec hA i) =
    (eigVec hA i ⬝ᵥ v) * (eigVec hA i ⬝ᵥ w)
  rw [dotProduct_comm w]

private theorem coeff_mulVec {A : Matrix V V ℝ} (hA : A.IsHermitian) (i : V) (v : V → ℝ) :
    coeff hA i (A *ᵥ v) = hA.eigenvalues i * coeff hA i v := by
  unfold coeff
  calc
    _ = v ⬝ᵥ (A *ᵥ eigVec hA i) := hA.isSymm.dotProduct_mulVec_comm
    _ = _ := by
      rw [show A *ᵥ eigVec hA i = hA.eigenvalues i • eigVec hA i from
        hA.mulVec_eigenvectorBasis i, dotProduct_smul, dotProduct_comm v, smul_eq_mul]

private theorem coeff_zero_of_other_eigenvalue {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {w : V → ℝ} (hw : A *ᵥ w = w) (j : V) (hj : hA.eigenvalues j ≠ 1) :
    coeff hA j w = 0 := by
  have h := coeff_mulVec hA j w
  rw [hw] at h
  exact (mul_eq_zero.mp (show (hA.eigenvalues j - 1) * coeff hA j w = 0 by
    linarith only [h])).resolve_left (sub_ne_zero.mpr hj)

/-- A fixed vector supported on a single eigenbasis coordinate detects that coordinate
by taking its dot product. -/
private theorem coeff_zero_of_orthogonal {A : Matrix V V ℝ} (hA : A.IsHermitian)
    {v w : V → ℝ} {i : V} (hw : w ≠ 0) (ho : w ⬝ᵥ v = 0)
    (htail : ∀ j, j ≠ i → coeff hA j w = 0) : coeff hA i v = 0 := by
  have hs (u : V → ℝ) : w ⬝ᵥ u = coeff hA i w * coeff hA i u := by
    rw [parseval hA]
    exact sum_eq_single_of_mem i (mem_univ i) fun j _ hji => by rw [htail j hji, zero_mul]
  have hi : coeff hA i w ≠ 0 := by
    intro hz
    apply hw
    apply dotProduct_self_eq_zero.mp
    rw [hs w, hz, zero_mul]
  exact (mul_eq_zero.mp ((hs v).symm.trans ho)).resolve_left hi

omit [DecidableEq V] in
private theorem weighted_sq (hp : IsStrictlyPos π) (f : V → ℝ) :
    weighted π f ⬝ᵥ weighted π f = πNormSq π f := by
  refine sum_congr rfl fun x _ => ?_
  change (Real.sqrt (π x) * f x) * (Real.sqrt (π x) * f x) = π x * (f x) ^ 2
  calc
    _ = Real.sqrt (π x) ^ 2 * f x ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hp x).le]

omit [DecidableEq V] in
private theorem weighted_mean (hp : IsStrictlyPos π) (f : V → ℝ) :
    (fun x => Real.sqrt (π x)) ⬝ᵥ weighted π f = πMean π f := by
  refine sum_congr rfl fun x _ => ?_
  change Real.sqrt (π x) * (Real.sqrt (π x) * f x) = π x * f x
  rw [← mul_assoc, Real.mul_self_sqrt (hp x).le]

theorem spectral_contraction (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hS : (symmMatrix P π).IsHermitian) {f : V → ℝ} (hf : πMean π f = 0) :
    πNormSq π (P *ᵥ f) ≤ slem hS ^ 2 * πNormSq π f := by
  let w := fun x => Real.sqrt (π x)
  let v := weighted π f
  have ho : w ⬝ᵥ v = 0 := (weighted_mean hp f).trans hf
  have hw : symmMatrix P π *ᵥ w = w := sqrt_fixed hp hP
  rw [← weighted_sq hp, ← symm_weighted hp, ← weighted_sq hp]
  change (symmMatrix P π *ᵥ v) ⬝ᵥ (symmMatrix P π *ᵥ v) ≤ slem hS ^ 2 * (v ⬝ᵥ v)
  rw [parseval hS (symmMatrix P π *ᵥ v), parseval hS v v, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [coeff_mulVec]
  by_cases hi : |hS.eigenvalues i| ≤ slem hS
  · have hsq : hS.eigenvalues i ^ 2 ≤ slem hS ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    calc
      _ = hS.eigenvalues i ^ 2 * (coeff hS i v * coeff hS i v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq (mul_self_nonneg _)
  · have htop : (orderIndex V i).val = 0 := by
      by_contra hn
      exact hi (tail_le_slem hS (j := orderIndex V i) (Nat.pos_of_ne_zero hn))
    have hsmall : slem hS < 1 := (lt_of_not_ge hi).trans_le
      (abs_le.mpr (ordered_eigenvalue_mem_Icc hP hp hS (orderIndex V i)))
    have htail (j : V) (hji : j ≠ i) : coeff hS j w = 0 := by
      apply coeff_zero_of_other_eigenvalue hS hw
      have hj : 0 < (orderIndex V j).val := by
        by_contra! hz
        apply hji
        apply (orderIndex V).injective
        apply Fin.ext
        omega
      intro he
      have hle : |hS.eigenvalues j| ≤ slem hS := tail_le_slem hS hj
      rw [he, abs_one] at hle
      exact (not_le.mpr hsmall) hle
    have hn : w ≠ 0 := fun hz => (Real.sqrt_pos.mpr (hp i)).ne' (congrFun hz i)
    rw [coeff_zero_of_orthogonal hS hn ho htail]
    simp

theorem spectral_contraction_pow (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hr : IsReversible P π) {f : V → ℝ} (hf : πMean π f = 0) (t : ℕ) :
    πNormSq π (P ^ t *ᵥ f) ≤ slem (symmMatrix_isHermitian hp hr) ^ (2 * t) * πNormSq π f := by
  let hS := symmMatrix_isHermitian hp hr
  induction t with
  | zero => simp
  | succ t ih =>
    have hm := (mean_preserved (stochastic_pow hP t) (reversible_pow hr t) f).trans hf
    rw [pow_succ' P, ← mulVec_mulVec]
    calc
      _ ≤ slem hS ^ 2 * πNormSq π (P ^ t *ᵥ f) := spectral_contraction hP hp hS hm
      _ ≤ slem hS ^ 2 * (slem hS ^ (2 * t) * πNormSq π f) :=
        mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = _ := by rw [← mul_assoc, ← pow_add, show 2 + 2 * t = 2 * (t + 1) by omega]

section Centering

omit [DecidableEq V]

private theorem centered_mean (hπ : IsProbDist π) (f : V → ℝ) :
    πMean π (fun x => f x - πMean π f) = 0 := by
  change ∑ x, π x * (f x - πMean π f) = 0
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hπ.2, one_mul]
  exact sub_self (πMean π f)

private theorem center_commutes (hP : IsStochastic P) (hr : IsReversible P π) (f : V → ℝ) :
    P *ᵥ (fun x => f x - πMean π f) = fun x => (P *ᵥ f) x - πMean π (P *ᵥ f) := by
  change P *ᵥ (f - fun _ => πMean π f) = (P *ᵥ f) - fun _ => πMean π (P *ᵥ f)
  rw [mulVec_sub, mulVec_const hP, mean_preserved hP hr]

theorem variance_eq_second_moment_sub (hπ : IsProbDist π) (f : V → ℝ) :
    πVar π f = πNormSq π f - (πMean π f) ^ 2 := by
  calc
    πVar π f = ∑ x, (π x * f x ^ 2 - (π x * f x) * (2 * πMean π f) +
        π x * (πMean π f) ^ 2) := sum_congr rfl fun x _ => by ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hπ.2]
      change πNormSq π f - πMean π f * (2 * πMean π f) + 1 * (πMean π f) ^ 2 = _
      ring

end Centering

theorem variance_contraction_pow (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hπ : IsProbDist π) (hr : IsReversible P π) (f : V → ℝ) (t : ℕ) :
    πVar π (P ^ t *ᵥ f) ≤ slem (symmMatrix_isHermitian hp hr) ^ (2 * t) * πVar π f := by
  have h := spectral_contraction_pow hP hp hr (centered_mean hπ f) t
  rw [center_commutes (stochastic_pow hP t) (reversible_pow hr t)] at h
  exact h

/-! ## Total variation -/

omit [DecidableEq V] in
/-- Cauchy–Schwarz bound `2 * TV(μ, π) ≤ ‖μ / π - 1‖_{L²(π)}` (the χ² distance) for arbitrary `μ : V → ℝ`. -/
theorem tv_le_weighted_L2 (hπ : IsProbDist π) (hp : IsStrictlyPos π) (μ : V → ℝ) :
    2 * tvDist μ π ≤ Real.sqrt (πNormSq π (fun y => μ y / π y - 1)) := by
  let d := fun y => μ y / π y - 1
  have hrewrite (y : V) : μ y - π y = π y * d y := by
    change μ y - π y = π y * (μ y / π y - 1)
    rw [mul_sub, mul_comm (π y) (μ y / π y), div_mul_cancel₀ _ (hp y).ne', mul_one]
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun y => Real.sqrt (π y))
    (fun y => Real.sqrt (π y) * |d y|)
  have h₁ : ∑ y, Real.sqrt (π y) ^ 2 = 1 := by
    exact (sum_congr rfl fun y _ => Real.sq_sqrt (hπ.1 y)).trans hπ.2
  have h₂ : (∑ y, (Real.sqrt (π y) * |d y|) ^ 2) = πNormSq π d := by
    refine sum_congr rfl fun y _ => ?_
    rw [mul_pow, Real.sq_sqrt (hπ.1 y), sq_abs]
  rw [h₁, Real.sqrt_one, one_mul, h₂] at h
  calc
    2 * tvDist μ π = ∑ y, |μ y - π y| := by unfold tvDist; ring
    _ = ∑ y, Real.sqrt (π y) * (Real.sqrt (π y) * |d y|) := by
      refine sum_congr rfl fun y _ => ?_
      rw [hrewrite y, abs_mul, abs_of_pos (hp y), ← mul_assoc, Real.mul_self_sqrt (hπ.1 y)]
    _ ≤ _ := h

/-- The density of the point mass at a starting state. -/
private def pointDensity (π : V → ℝ) (x : V) : V → ℝ := Pi.single x (π x)⁻¹

private theorem point_mean (hp : IsStrictlyPos π) (x : V) :
    πMean π (pointDensity π x) = 1 := by
  change π ⬝ᵥ Pi.single x (π x)⁻¹ = 1
  rw [dotProduct_single, mul_inv_cancel₀ (hp x).ne']

private theorem point_variance (hπ : IsProbDist π) (hp : IsStrictlyPos π) (x : V) :
    πVar π (pointDensity π x) = (1 - π x) / π x := by
  have hsq : πNormSq π (pointDensity π x) = π x * ((π x)⁻¹) ^ 2 := by
    unfold πNormSq pointDensity
    calc
      _ = π x * ((Pi.single x ((π x)⁻¹) : V → ℝ) x) ^ 2 := by
        apply sum_eq_single_of_mem x (mem_univ x)
        intro y _ hy
        rw [Pi.single_eq_of_ne hy, zero_pow (by decide : 2 ≠ 0), mul_zero]
      _ = _ := by rw [Pi.single_eq_same]
  rw [variance_eq_second_moment_sub hπ, point_mean hp, hsq, one_pow, sq, ← mul_assoc,
    mul_inv_cancel₀ (hp x).ne', one_mul, sub_div, one_div, div_self (hp x).ne']

private theorem evolved_point_density (hp : IsStrictlyPos π) (hr : IsReversible P π) (x y : V) :
    (P *ᵥ pointDensity π x) y = P x y / π y := by
  change P y ⬝ᵥ Pi.single x (π x)⁻¹ = _
  rw [dotProduct_single, ← div_eq_mul_inv]
  apply (div_eq_div_iff (hp x).ne' (hp y).ne').mpr
  simpa only [mul_comm] using hr y x

/-- Exponential total variation mixing bound in terms of SLEM; requires neither irreducibility
nor aperiodicity (the bound is trivial when `slem = 1`). -/
theorem spectral_mixing_bound (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hπ : IsProbDist π) (hr : IsReversible P π) (x : V) (t : ℕ) :
    tvDist (fun y => (P ^ t) x y) π ≤ (1 / 2 : ℝ) * Real.sqrt ((1 - π x) / π x) *
      slem (symmMatrix_isHermitian hp hr) ^ t := by
  let r := slem (symmMatrix_isHermitian hp hr)
  have hpos : 0 ≤ r ^ t := pow_nonneg (slem_nonneg _) _
  have hmean : πMean π (P ^ t *ᵥ pointDensity π x) = 1 :=
    (mean_preserved (stochastic_pow hP t) (reversible_pow hr t) _).trans (point_mean hp x)
  have hv := variance_contraction_pow hP hp hπ hr (pointDensity π x) t
  rw [point_variance hπ hp] at hv
  change πNormSq π (fun y => (P ^ t *ᵥ pointDensity π x) y -
    πMean π (P ^ t *ᵥ pointDensity π x)) ≤ r ^ (2 * t) * ((1 - π x) / π x) at hv
  simp only [hmean, evolved_point_density hp (reversible_pow hr t)] at hv
  have h := (tv_le_weighted_L2 hπ hp (fun y => (P ^ t) x y)).trans (Real.sqrt_le_sqrt hv)
  rw [Nat.mul_comm 2 t, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos] at h
  change tvDist (fun y => (P ^ t) x y) π ≤ 1 / 2 * Real.sqrt ((1 - π x) / π x) * r ^ t
  linarith only [h]

/-! ## Laziness -/

/-- Lazy transition matrix `(1 / 2) * I + (1 / 2) * P`. -/
def lazyMatrix (P : Matrix V V ℝ) : Matrix V V ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix V V ℝ) + (1 / 2 : ℝ) • P

/-- The lazy walk of a stochastic matrix is stochastic. -/
theorem lazy_stochastic (hP : IsStochastic P) : IsStochastic (lazyMatrix P) := by
  unfold IsStochastic lazyMatrix
  apply Matrix.mem_rowStochastic_iff_sum.mp
  exact Matrix.convex_rowStochastic ((Matrix.rowStochastic ℝ V).one_mem)
    (Matrix.mem_rowStochastic_iff_sum.mpr hP) (by norm_num) (by norm_num) (by norm_num)

omit [Fintype V] in
/-- The lazy walk preserves detailed balance. -/
theorem lazy_reversible (hr : IsReversible P π) : IsReversible (lazyMatrix P) π := by
  intro x y
  by_cases h : x = y
  · subst y
    rfl
  · simp only [lazyMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne h, Matrix.one_apply_ne (Ne.symm h), mul_zero, zero_add]
    linarith only [hr x y]

/-- Every ordered eigenvalue of the symmetrized lazy walk lies in `[0, 1]`, so its SLEM is
determined by the second largest eigenvalue rather than any negative eigenvalue. -/
theorem lazy_ordered_eigenvalue_mem_Icc (hP : IsStochastic P) (hp : IsStrictlyPos π)
    (hr : IsReversible P π) (j : Fin (Fintype.card V)) :
    (symmMatrix_isHermitian hp (lazy_reversible hr)).eigenvalues₀ j ∈ Set.Icc (0 : ℝ) 1 := by
  let hL := symmMatrix_isHermitian hp (lazy_reversible hr)
  change hL.eigenvalues₀ j ∈ Set.Icc (0 : ℝ) 1
  obtain ⟨i, rfl⟩ := (orderIndex V).surjective j
  rw [← eigenvalue_at hL i]
  let r := hL.eigenvalues i
  obtain ⟨u, hu, he⟩ := pull_eigenpair hp (eigVec_ne_zero hL i) (hL.mulVec_eigenvectorBasis i)
  change lazyMatrix P *ᵥ u = r • u at he
  have he' : P *ᵥ u = (2 * r - 1) • u := by
    rw [lazyMatrix, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec] at he
    funext x
    have hx := congrFun he x
    change (1 / 2 : ℝ) * u x + 1 / 2 * (P *ᵥ u) x = r * u x at hx
    change (P *ᵥ u) x = (2 * r - 1) * u x
    linarith only [hx]
  have h := abs_le.mp (abs_le_one_of_eigenpair hP hu he')
  change 0 ≤ r ∧ r ≤ 1
  constructor <;> linarith only [h.1, h.2]

end MarkovMixing
