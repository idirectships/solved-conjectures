import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Von Neumann's mean ergodic theorem

For a contraction on a real or complex Hilbert space, the Cesàro averages converge
in norm to the orthogonal projection onto the fixed-point subspace. We establish
`Fix(T) = Fix(T†)` for contractions, the orthogonal splitting
`H = Fix(T) ⊕ closure(range(1 - T))` with uniqueness, an explicit `2 ‖z‖ / N`
telescoping bound on coboundaries `z - T z`, and norm convergence via uniform
contractivity of the averages, followed by corollaries for isometries and linear
isometry equivalences.

Mathlib proves the convergence statement as
`ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection`
(`Mathlib.Analysis.InnerProductSpace.MeanErgodic`). This file provides a
self-contained development importing only `Mathlib.Analysis.InnerProductSpace.Adjoint`.
-/

noncomputable section

namespace MeanErgodicHilbert

open Filter
open scoped Topology InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The subspace of vectors fixed by `T`. -/
def fixedSubspace (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  LinearMap.ker ((1 : H →L[𝕜] H) - T).toLinearMap

theorem mem_fixedSubspace_iff (T : H →L[𝕜] H) {x : H} :
    x ∈ fixedSubspace T ↔ T x = x := by
  change x - T x = 0 ↔ T x = x
  rw [sub_eq_zero, eq_comm]

theorem isClosed_fixedSubspace (T : H →L[𝕜] H) : IsClosed (fixedSubspace T : Set H) :=
  (1 - T).isClosed_ker

/-- The range of the coboundary operator `1 - T`. -/
def coboundaryRange (T : H →L[𝕜] H) : Submodule 𝕜 H :=
  LinearMap.range ((1 : H →L[𝕜] H) - T).toLinearMap

theorem mem_coboundaryRange_iff (T : H →L[𝕜] H) {y : H} :
    y ∈ coboundaryRange T ↔ ∃ z : H, z - T z = y := Iff.rfl

section Decomposition

variable [CompleteSpace H] (T : H →L[𝕜] H)

/-- Closedness gives completeness and hence the orthogonal projection instance. -/
instance completeSpace_fixedSubspace : CompleteSpace (fixedSubspace T) :=
  (isClosed_fixedSubspace T).completeSpace_coe

theorem norm_adjoint_le_one (hT : ‖T‖ ≤ 1) : ‖T.adjoint‖ ≤ 1 := by
  rwa [LinearIsometryEquiv.norm_map]

theorem adjoint_fixed_of_fixed (hT : ‖T‖ ≤ 1) {x : H} (hx : T x = x) :
    T.adjoint x = x := by
  have hnorm : ‖T.adjoint x‖ ≤ ‖x‖ := by
    simpa using T.adjoint.le_of_opNorm_le (norm_adjoint_le_one T hT) x
  have hsq : ‖T.adjoint x - x‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq (𝕜 := 𝕜), T.adjoint_inner_left, hx, inner_self_eq_norm_sq]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hnorm 2]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (T.adjoint x - x)]))

theorem fixed_iff_adjoint_fixed (hT : ‖T‖ ≤ 1) {x : H} :
    T x = x ↔ T.adjoint x = x := by
  refine ⟨adjoint_fixed_of_fixed T hT, fun hx => ?_⟩
  simpa using adjoint_fixed_of_fixed T.adjoint (norm_adjoint_le_one T hT) hx

theorem fixedSubspace_eq_fixedSubspace_adjoint (hT : ‖T‖ ≤ 1) :
    fixedSubspace T = fixedSubspace T.adjoint := by
  ext x
  simpa only [mem_fixedSubspace_iff] using (fixed_iff_adjoint_fixed T hT (x := x))

theorem orthogonal_coboundaryRange_eq_fixedSubspace (hT : ‖T‖ ≤ 1) :
    (coboundaryRange T)ᗮ = fixedSubspace T := by
  rw [fixedSubspace_eq_fixedSubspace_adjoint T hT]
  simpa only [coboundaryRange, fixedSubspace, map_sub, ContinuousLinearMap.adjoint_one]
    using (1 - T).orthogonal_range

theorem mem_orthogonal_coboundaryRange_iff (hT : ‖T‖ ≤ 1) {x : H} :
    x ∈ (coboundaryRange T)ᗮ ↔ T x = x := by
  rw [orthogonal_coboundaryRange_eq_fixedSubspace T hT, mem_fixedSubspace_iff]

theorem orthogonal_fixedSubspace_eq_closure_coboundaryRange (hT : ‖T‖ ≤ 1) :
    (fixedSubspace T)ᗮ = (coboundaryRange T).topologicalClosure := by
  rw [← orthogonal_coboundaryRange_eq_fixedSubspace T hT,
    Submodule.orthogonal_orthogonal_eq_closure]

theorem sup_fixedSubspace_closure_coboundaryRange (hT : ‖T‖ ≤ 1) :
    fixedSubspace T ⊔ (coboundaryRange T).topologicalClosure = ⊤ := by
  rw [← orthogonal_fixedSubspace_eq_closure_coboundaryRange T hT]
  exact Submodule.sup_orthogonal_of_hasOrthogonalProjection

theorem isCompl_fixedSubspace_closure_coboundaryRange (hT : ‖T‖ ≤ 1) :
    IsCompl (fixedSubspace T) (coboundaryRange T).topologicalClosure := by
  rw [← orthogonal_fixedSubspace_eq_closure_coboundaryRange T hT]
  exact (fixedSubspace T).isCompl_orthogonal

/-- Identify both components of any ergodic splitting. -/
theorem ergodic_splitting_eq (hT : ‖T‖ ≤ 1) {x u v : H} (hu : u ∈ fixedSubspace T)
    (hv : v ∈ (coboundaryRange T).topologicalClosure) (hx : x = u + v) :
    (u, v) = ((fixedSubspace T).starProjection x, x - (fixedSubspace T).starProjection x) := by
  rw [← orthogonal_fixedSubspace_eq_closure_coboundaryRange T hT] at hv
  rw [Submodule.eq_starProjection_of_mem_orthogonal' hu hv hx, hx, add_sub_cancel_left]

theorem unique_ergodic_splitting (hT : ‖T‖ ≤ 1) (x : H) :
    ∃! p : H × H, p.1 ∈ fixedSubspace T ∧ p.2 ∈ (coboundaryRange T).topologicalClosure ∧
      x = p.1 + p.2 := by
  refine ⟨((fixedSubspace T).starProjection x, x - (fixedSubspace T).starProjection x),
    ⟨(fixedSubspace T).starProjection_apply_mem x, ?_, (add_sub_cancel _ _).symm⟩, ?_⟩
  · rw [← orthogonal_fixedSubspace_eq_closure_coboundaryRange T hT]
    exact Submodule.sub_starProjection_mem_orthogonal x
  · rintro ⟨u, v⟩ ⟨hu, hv, hx⟩
    exact ergodic_splitting_eq T hT hu hv hx

end Decomposition

section Averages

variable (T : H →L[𝕜] H)

/-- The Cesàro average `(N : 𝕜)⁻¹ • ∑ k ∈ Finset.range N, (T^[k]) x` of the first `N`
iterates, starting with the identity. By convention it is `0` when `N = 0`. -/
def ergodicAvg (N : ℕ) (x : H) : H :=
  ((N : 𝕜)⁻¹) • ∑ k ∈ Finset.range N, (T^[k]) x

private theorem iterate_apply (k : ℕ) (x : H) :
    (T^[k]) x = (T.toLinearMap ^ k) x :=
  (Module.End.pow_apply T.toLinearMap k x).symm

theorem ergodicAvg_add (N : ℕ) (x y : H) :
    ergodicAvg T N (x + y) = ergodicAvg T N x + ergodicAvg T N y := by
  simp only [ergodicAvg, iterate_apply, map_add, Finset.sum_add_distrib, smul_add]

theorem ergodicAvg_sub (N : ℕ) (x y : H) :
    ergodicAvg T N (x - y) = ergodicAvg T N x - ergodicAvg T N y := by
  simp only [ergodicAvg, iterate_apply, map_sub, Finset.sum_sub_distrib, smul_sub]

theorem ergodicAvg_smul (N : ℕ) (c : 𝕜) (x : H) :
    ergodicAvg T N (c • x) = c • ergodicAvg T N x := by
  simp only [ergodicAvg, iterate_apply, map_smul, ← Finset.smul_sum]
  exact smul_comm _ _ _

theorem norm_iterate_le (hT : ‖T‖ ≤ 1) (k : ℕ) (x : H) : ‖(T^[k]) x‖ ≤ ‖x‖ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    calc
      _ ≤ 1 * ‖(T^[k]) x‖ := T.le_of_opNorm_le hT _
      _ ≤ ‖x‖ := by simpa using ih

theorem norm_ergodicAvg_le (hT : ‖T‖ ≤ 1) (N : ℕ) (x : H) :
    ‖ergodicAvg T N x‖ ≤ ‖x‖ := by
  obtain rfl | hN := eq_or_ne N 0
  · simp [ergodicAvg]
  have hsum : ‖∑ k ∈ Finset.range N, (T^[k]) x‖ ≤ (N : ℝ) * ‖x‖ := calc
    _ ≤ ∑ k ∈ Finset.range N, ‖(T^[k]) x‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, ‖x‖ := Finset.sum_le_sum fun k _ => norm_iterate_le T hT k x
    _ = _ := by simp
  rw [ergodicAvg, norm_smul, norm_inv, RCLike.norm_natCast]
  calc
    _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖x‖) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp [hN]

theorem ergodicAvg_eq_self_of_fixed {x : H} (hx : T x = x) {N : ℕ} (hN : 0 < N) :
    ergodicAvg T N x = x := by
  have hk (k : ℕ) : (T^[k]) x = x := Function.IsFixedPt.iterate hx k
  simp [ergodicAvg, hk, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, hN.ne']

theorem ergodicAvg_coboundary_eq (N : ℕ) (z : H) :
    ergodicAvg T N (z - T z) = ((N : 𝕜)⁻¹) • (z - (T^[N]) z) := by
  have step (k : ℕ) : (T^[k]) (z - T z) = (T^[k]) z - (T^[k + 1]) z := by
    rw [Function.iterate_succ_apply]
    simp only [iterate_apply, map_sub]
  simp only [ergodicAvg, step, Finset.sum_range_sub', Function.iterate_zero_apply]

theorem norm_ergodicAvg_coboundary_le (hT : ‖T‖ ≤ 1) (N : ℕ) (z : H) :
    ‖ergodicAvg T N (z - T z)‖ ≤ (2 * ‖z‖) / (N : ℝ) := by
  rw [ergodicAvg_coboundary_eq, norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖z‖ + ‖(T^[N]) z‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + ‖z‖ := add_le_add_right (norm_iterate_le T hT N z) _
    _ = _ := (two_mul _).symm

theorem tendsto_ergodicAvg_coboundary (hT : ‖T‖ ≤ 1) (z : H) :
    Tendsto (fun N => ergodicAvg T N (z - T z)) atTop (𝓝 0) :=
  squeeze_zero_norm (fun N => norm_ergodicAvg_coboundary_le T hT N z)
    (tendsto_const_div_atTop_nhds_zero_nat _)

theorem tendsto_ergodicAvg_closure_coboundary (hT : ‖T‖ ≤ 1) {y : H}
    (hy : y ∈ (coboundaryRange T).topologicalClosure) :
    Tendsto (fun N => ergodicAvg T N y) atTop (𝓝 0) := by
  apply NormedAddCommGroup.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hy (ε / 2) (half_pos hε)
  obtain ⟨z, rfl⟩ := (mem_coboundaryRange_iff T).mp hw
  obtain ⟨N, hN⟩ := NormedAddCommGroup.tendsto_atTop.mp
    (tendsto_ergodicAvg_coboundary T hT z) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [sub_zero]
  have hclose : ‖ergodicAvg T n y - ergodicAvg T n (z - T z)‖ < ε / 2 := by
    rw [← ergodicAvg_sub]
    exact (norm_ergodicAvg_le T hT n _).trans_lt (by simpa only [dist_eq_norm] using hdist)
  have hsmall := hN n hn
  rw [sub_zero] at hsmall
  calc
    _ ≤ ‖ergodicAvg T n (z - T z)‖ + ‖ergodicAvg T n y - ergodicAvg T n (z - T z)‖ :=
      norm_le_norm_add_norm_sub' _ _
    _ < ε := by linarith

end Averages

variable [CompleteSpace H]

/-- Von Neumann's mean ergodic theorem for a contraction on a Hilbert space. -/
theorem mean_ergodic_theorem (T : H →L[𝕜] H) (hT : ‖T‖ ≤ 1) (x : H) :
    Tendsto (fun N => ergodicAvg T N x) atTop (𝓝 ((fixedSubspace T).starProjection x)) := by
  let u := (fixedSubspace T).starProjection x
  have hu : T u = u := (mem_fixedSubspace_iff T).mp ((fixedSubspace T).starProjection_apply_mem x)
  have hv : x - u ∈ (coboundaryRange T).topologicalClosure := by
    rw [← orthogonal_fixedSubspace_eq_closure_coboundaryRange T hT]
    exact Submodule.sub_starProjection_mem_orthogonal x
  have h := (tendsto_ergodicAvg_closure_coboundary T hT hv).const_add u
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [ergodicAvg_sub, ergodicAvg_eq_self_of_fixed T hu hN, add_sub_cancel]

theorem mean_ergodic_theorem_isometry (U : H →L[𝕜] H) (hU : ∀ x, ‖U x‖ = ‖x‖) (x : H) :
    Tendsto (fun N => ergodicAvg U N x) atTop (𝓝 ((fixedSubspace U).starProjection x)) :=
  mean_ergodic_theorem U (U.opNorm_le_bound zero_le_one (fun y => by simp [hU])) x

theorem mean_ergodic_theorem_linearIsometryEquiv (U : H ≃ₗᵢ[𝕜] H) (x : H) :
    Tendsto (fun N => ergodicAvg U.toContinuousLinearEquiv.toContinuousLinearMap N x) atTop
      (𝓝 ((fixedSubspace U.toContinuousLinearEquiv.toContinuousLinearMap).starProjection x)) :=
  mean_ergodic_theorem_isometry _ U.norm_map x

end MeanErgodicHilbert
