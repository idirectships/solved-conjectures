import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Tactic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- The four pillars of linear functional analysis, with quantitative consequences
   and explicit witnesses in the sup and Euclidean norms on the real plane. -/

namespace FunctionalAnalysisFourPillarsCore

open Set Filter
open scoped Topology

section Baire

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

theorem baire_dense_iInter_of_isOpen (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hd : ∀ n, Dense (U n)) : Dense (⋂ n, U n) :=
  dense_iInter_of_isOpen ho hd

variable [Nonempty X]

theorem baire_nonempty_iInter_of_isOpen (U : ℕ → Set X) (ho : ∀ n, IsOpen (U n))
    (hd : ∀ n, Dense (U n)) : (⋂ n, U n).Nonempty :=
  (baire_dense_iInter_of_isOpen U ho hd).nonempty

theorem baire_exists_nonempty_interior_of_iUnion_eq_univ (F : ℕ → Set X)
    (hc : ∀ n, IsClosed (F n)) (hcover : ⋃ n, F n = univ) :
    ∃ n, (interior (F n)).Nonempty :=
  nonempty_interior_of_iUnion_of_closed hc hcover

theorem baire_not_iUnion_closed_empty_interior (F : ℕ → Set X)
    (h : ∀ n, IsClosed (F n) ∧ interior (F n) = ∅) : (⋃ n, F n) ≠ univ := by
  intro hcover
  obtain ⟨n, hn⟩ := baire_exists_nonempty_interior_of_iUnion_eq_univ F (fun n => (h n).1) hcover
  exact hn.ne_empty (h n).2

theorem baire_not_iUnion_nowhere_dense (S : ℕ → Set X)
    (h : ∀ n, interior (closure (S n)) = ∅) : (⋃ n, S n) ≠ univ := by
  intro hcover
  apply baire_not_iUnion_closed_empty_interior (fun n => closure (S n))
    (fun n => ⟨isClosed_closure, h n⟩)
  exact univ_subset_iff.mp (hcover ▸ iUnion_mono (fun n => @subset_closure X _ (S n)))

end Baire

section Operators

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

section UniformBoundedness

theorem banach_steinhaus_uniform_boundedness [CompleteSpace E] (T : ι → E →L[𝕜] F)
    (h : ∀ x : E, ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, ‖T i‖ ≤ M := by
  obtain ⟨C, hC⟩ := banach_steinhaus h
  exact ⟨max 0 C, le_max_left _ _, fun i => (hC i).trans (le_max_right _ _)⟩

/-- A ball missing one level set bounds all operators on a translated ball
about zero. Scaling a shell in that ball then bounds every operator norm. -/
theorem banach_steinhaus_resonance_dense [CompleteSpace E] (T : ι → E →L[𝕜] F)
    (hu : ¬ ∃ M : ℝ, ∀ i, ‖T i‖ ≤ M) :
    Dense {x : E | ¬ ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C} := by
  let U (m : ℕ) : Set E := {x | ∃ i, (m : ℝ) < ‖T i x‖}
  have hopen (m : ℕ) : IsOpen (U m) := by
    change IsOpen {x : E | ∃ i, (m : ℝ) < ‖T i x‖}
    simp only [ofPred_exists]
    exact isOpen_iUnion fun i => isOpen_lt continuous_const (T i).continuous.norm
  have hdense (m : ℕ) : Dense (U m) := by
    refine Metric.dense_iff.mpr fun a r hr => ?_
    by_contra hmiss
    have hball (y : E) (hy : y ∈ Metric.ball a r) (i : ι) : ‖T i y‖ ≤ m :=
      le_of_not_gt fun hi => hmiss ⟨y, hy, i, hi⟩
    obtain ⟨k, hk⟩ := NormedField.exists_one_lt_norm 𝕜
    have hk₀ : 0 < ‖k‖ := zero_lt_one.trans hk
    let d := r / ‖k‖
    have hd : 0 < d := div_pos hr hk₀
    have hM : 0 ≤ 2 * (m : ℝ) / d := by positivity
    apply hu
    refine ⟨2 * (m : ℝ) / d, fun i => ContinuousLinearMap.opNorm_le_of_shell hr hM hk ?_⟩
    intro z hz hzr
    have hza : z + a ∈ Metric.ball a r := by simpa [dist_eq_norm] using hzr
    calc
      ‖T i z‖ = ‖T i (z + a) - T i a‖ := by rw [map_add, add_sub_cancel_right]
      _ ≤ ‖T i (z + a)‖ + ‖T i a‖ := norm_sub_le _ _
      _ ≤ 2 * (m : ℝ) := by linarith [hball _ hza i, hball a (Metric.mem_ball_self hr) i]
      _ = (2 * (m : ℝ) / d) * d := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hM
  apply (baire_dense_iInter_of_isOpen U hopen hdense).mono
  intro x hx
  rintro ⟨C, hC⟩
  obtain ⟨m, hm⟩ := exists_nat_gt C
  obtain ⟨i, hi⟩ := mem_iInter.mp hx m
  exact (hC i).not_gt (hm.trans hi)

theorem banach_steinhaus_resonance_nonempty [CompleteSpace E] (T : ι → E →L[𝕜] F)
    (hu : ¬ ∃ M : ℝ, ∀ i, ‖T i‖ ≤ M) :
    {x : E | ¬ ∃ C : ℝ, ∀ i, ‖T i x‖ ≤ C}.Nonempty :=
  (banach_steinhaus_resonance_dense T hu).nonempty

theorem clm_norm_le_of_tendsto_pointwise (T : ℕ → E →L[𝕜] F) (L : E →L[𝕜] F)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x))) {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ n, ‖T n‖ ≤ C) : ‖L‖ ≤ C := by
  apply L.opNorm_le_bound hC
  intro x
  exact le_of_tendsto (h x).norm (Eventually.of_forall fun n => (T n).le_of_opNorm_le (hT n) x)

theorem exists_clm_of_tendsto_pointwise [CompleteSpace E] (T : ℕ → E →L[𝕜] F) (g : E → F)
    (h : ∀ x, Tendsto (fun n => T n x) atTop (𝓝 (g x))) :
    ∃ L : E →L[𝕜] F, (∀ x, L x = g x) ∧
      (∀ x, Tendsto (fun n => T n x) atTop (𝓝 (L x))) ∧
      ∃ M : ℝ, 0 ≤ M ∧ (∀ n, ‖T n‖ ≤ M) ∧ ‖L‖ ≤ M := by
  have hpoint (x : E) : ∃ C : ℝ, ∀ n, ‖T n x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (h x).norm.bddAbove_range
    exact ⟨C, fun n => hC (mem_range_self n)⟩
  obtain ⟨M, hM, hT⟩ := banach_steinhaus_uniform_boundedness T hpoint
  have hb : Bornology.IsBounded (range T) :=
    isBounded_iff_forall_norm_le.mpr ⟨M, forall_mem_range.mpr hT⟩
  let L := ContinuousLinearMap.ofTendstoOfBoundedRange g T (tendsto_pi_nhds.mpr h) hb
  exact ⟨L, fun _ => rfl, h, M, hM, hT, clm_norm_le_of_tendsto_pointwise T L h hM hT⟩

end UniformBoundedness

section OpenMapping

variable [CompleteSpace E] [CompleteSpace F]

theorem open_mapping_isOpenMap (f : E →L[𝕜] F) (hf : Function.Surjective f) : IsOpenMap f :=
  f.isOpenMap hf

theorem open_mapping_ball_of_pos (f : E →L[𝕜] F) (hf : Function.Surjective f)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : F) δ ⊆ f '' Metric.ball 0 ε := by
  apply Metric.isOpen_iff.mp (open_mapping_isOpenMap f hf _ Metric.isOpen_ball)
  exact ⟨0, Metric.mem_ball_self hε, map_zero f⟩

theorem open_mapping_unit_ball_nhds_zero (f : E →L[𝕜] F) (hf : Function.Surjective f) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (0 : F) r ⊆ f '' Metric.ball 0 1 :=
  open_mapping_ball_of_pos f hf zero_lt_one

theorem bounded_inverse_continuousLinearEquiv (f : E →L[𝕜] F) (hf : Function.Bijective f) :
    ∃ e : E ≃L[𝕜] F, e.toContinuousLinearMap = f := by
  let e := ContinuousLinearEquiv.ofBijective f (LinearMap.ker_eq_bot.mpr hf.1)
    (LinearMap.range_eq_top.mpr hf.2)
  exact ⟨e, ContinuousLinearEquiv.coe_ofBijective ..⟩

theorem bounded_inverse_equiv_with_lower_bound (f : E →L[𝕜] F) (hf : Function.Bijective f) :
    ∃ (e : E ≃L[𝕜] F) (c : ℝ), 0 < c ∧ (∀ x, e x = f x) ∧
      (∀ x, c * ‖x‖ ≤ ‖f x‖) ∧ (∀ y, ‖e.symm y‖ ≤ c⁻¹ * ‖y‖) := by
  obtain ⟨e, rfl⟩ := bounded_inverse_continuousLinearEquiv f hf
  let K := max 1 ‖e.symm.toContinuousLinearMap‖
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hinv (y : F) : ‖e.symm y‖ ≤ K * ‖y‖ :=
    e.symm.toContinuousLinearMap.le_of_opNorm_le (le_max_right _ _) y
  refine ⟨e, K⁻¹, inv_pos.mpr hK, fun _ => rfl, ?_, ?_⟩
  · intro x
    rw [inv_mul_le_iff₀ hK]
    simpa using hinv (e x)
  · simpa only [inv_inv] using hinv

theorem bounded_inverse_lower_bound (f : E →L[𝕜] F) (hf : Function.Bijective f) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖f x‖ := by
  obtain ⟨_, c, hc, _, hlow, _⟩ := bounded_inverse_equiv_with_lower_bound f hf
  exact ⟨c, hc, hlow⟩

end OpenMapping

section ClosedGraph

def linearGraph (f : E →ₗ[𝕜] F) : Set (E × F) := {p | p.2 = f p.1}

theorem isClosed_linearGraph_of_continuous (f : E →ₗ[𝕜] F) (hf : Continuous f) :
    IsClosed (linearGraph f) :=
  isClosed_eq continuous_snd (hf.comp continuous_fst)

variable [CompleteSpace E] [CompleteSpace F]

theorem continuous_of_isClosed_linearGraph (f : E →ₗ[𝕜] F) (hf : IsClosed (linearGraph f)) :
    Continuous f :=
  f.continuous_of_isClosed_graph hf

theorem exists_clm_of_isClosed_linearGraph (f : E →ₗ[𝕜] F) (hf : IsClosed (linearGraph f)) :
    ∃ g : E →L[𝕜] F, ∀ x, g x = f x :=
  ⟨⟨f, continuous_of_isClosed_linearGraph f hf⟩, fun _ => rfl⟩

theorem continuous_iff_isClosed_linearGraph (f : E →ₗ[𝕜] F) :
    Continuous f ↔ IsClosed (linearGraph f) :=
  ⟨isClosed_linearGraph_of_continuous f, continuous_of_isClosed_linearGraph f⟩

end ClosedGraph
end Operators

section HahnBanach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hahn_banach_extension_norm_preserving (p : Submodule ℝ E) (g : p →L[ℝ] ℝ) :
    ∃ f : E →L[ℝ] ℝ, (∀ x : p, f x = g x) ∧ ‖f‖ = ‖g‖ :=
  exists_extension_norm_eq p g

theorem exists_dual_norm_one_eq_norm (x : E) (hx : x ≠ 0) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ f x = ‖x‖ :=
  exists_dual_vector ℝ x (norm_ne_zero_iff.mpr hx)

theorem exists_dual_norm_le_one_eq_norm (x : E) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ ≤ 1 ∧ f x = ‖x‖ :=
  exists_dual_vector'' ℝ x

theorem hahn_banach_separates_points (x y : E) (hxy : x ≠ y) :
    ∃ f : E →L[ℝ] ℝ, ‖f‖ = 1 ∧ f x - f y = ‖x - y‖ ∧ f x ≠ f y := by
  obtain ⟨f, hf, hval⟩ := exists_dual_norm_one_eq_norm (x - y) (sub_ne_zero.mpr hxy)
  rw [map_sub] at hval
  exact ⟨f, hf, hval, sub_ne_zero.mp (hval ▸ norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy))⟩

theorem eq_zero_of_forall_dual_eq_zero (x : E) (h : ∀ f : E →L[ℝ] ℝ, f x = 0) : x = 0 := by
  obtain ⟨f, _, hf⟩ := exists_dual_norm_le_one_eq_norm x
  exact norm_eq_zero.mp (hf.symm.trans (h f))

/-- Separate in the normed quotient, then pull the normalized functional back to the space. -/
theorem hahn_banach_separate_closed_submodule (p : Submodule ℝ E) (hp : IsClosed (p : Set E))
    (x : E) (hx : x ∉ p) : ∃ f : E →L[ℝ] ℝ, (∀ y ∈ p, f y = 0) ∧ f x = 1 := by
  have hxq : p.mkQL x ≠ 0 := fun h => hx ((Submodule.Quotient.mk_eq_zero p).mp h)
  obtain ⟨φ, _, hφ⟩ := exists_dual_norm_one_eq_norm (p.mkQL x) hxq
  refine ⟨‖p.mkQL x‖⁻¹ • φ.comp p.mkQL, ?_, ?_⟩
  · intro y hy
    change ‖p.mkQL x‖⁻¹ * φ (Submodule.Quotient.mk y : E ⧸ p) = 0
    rw [(Submodule.Quotient.mk_eq_zero p).mpr hy, map_zero, mul_zero]
  · change ‖p.mkQL x‖⁻¹ * φ (p.mkQL x) = 1
    rw [hφ, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hxq)]

end HahnBanach

noncomputable section RealPlane

/-- The real product carries the sup norm in this example. -/
def shearMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun p := (2 * p.1 + p.2, p.1 + 3 * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring
  cont := by fun_prop

def shearMapInv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) where
  toFun q := ((3 * q.1 - q.2) / 5, (-q.1 + 2 * q.2) / 5)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' a p := by ext <;> simp <;> ring
  cont := by fun_prop

theorem shearMap_left_inv : Function.LeftInverse shearMapInv shearMap := by
  intro p
  apply Prod.ext <;> dsimp [shearMap, shearMapInv] <;> ring

theorem shearMap_right_inv : Function.RightInverse shearMapInv shearMap := by
  intro p
  apply Prod.ext <;> dsimp [shearMap, shearMapInv] <;> ring

theorem shearMap_bijective : Function.Bijective shearMap :=
  ⟨shearMap_left_inv.injective, shearMap_right_inv.surjective⟩

/-- The row sums of the absolute inverse matrix are four fifths and three fifths. -/
theorem shearMapInv_norm_le (q : ℝ × ℝ) : ‖shearMapInv q‖ ≤ (4 / 5 : ℝ) * ‖q‖ := by
  have hu := abs_le.mp (show |q.1| ≤ ‖q‖ from norm_fst_le q)
  have hv := abs_le.mp (show |q.2| ≤ ‖q‖ from norm_snd_le q)
  change max |(3 * q.1 - q.2) / 5| |(-q.1 + 2 * q.2) / 5| ≤ _
  apply max_le <;> apply abs_le.mpr <;> constructor <;> linarith [norm_nonneg q]

theorem shearMap_sharp_lower_bound (p : ℝ × ℝ) : (5 / 4 : ℝ) * ‖p‖ ≤ ‖shearMap p‖ := by
  have h := shearMapInv_norm_le (shearMap p)
  rw [shearMap_left_inv p] at h
  linarith

theorem shearMap_bounded_inverse_witness :
    (∃ c : ℝ, 0 < c ∧ ∀ p, c * ‖p‖ ≤ ‖shearMap p‖) ∧
    (∀ p : ℝ × ℝ, (1 / 5 : ℝ) * ‖p‖ ≤ ‖shearMap p‖) := by
  refine ⟨bounded_inverse_lower_bound shearMap shearMap_bijective, fun p => ?_⟩
  linarith [shearMap_sharp_lower_bound p, norm_nonneg p]

theorem shearMap_closed_graph_witness : IsClosed (linearGraph shearMap.toLinearMap) ∧
    Continuous shearMap := by
  have h := continuous_iff_isClosed_linearGraph shearMap.toLinearMap
  have hc := h.mp shearMap.continuous
  exact ⟨hc, h.mpr hc⟩

/-- Coordinates in the Euclidean norm for the dual attainment example. -/
def v34 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i => if i = 0 then 3 else 4)

theorem v34_norm : ‖v34‖ = 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  norm_num [v34, Real.norm_eq_abs]

theorem v34_ne_zero : v34 ≠ 0 := norm_ne_zero_iff.mp (by rw [v34_norm]; norm_num)

theorem v34_dual_attainment : ∃ f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
    ‖f‖ = 1 ∧ f v34 = ‖v34‖ :=
  exists_dual_norm_one_eq_norm v34 v34_ne_zero

def dualV34 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ ((1 / 5 : ℝ) • v34)

theorem dualV34_apply (w : EuclideanSpace ℝ (Fin 2)) :
    dualV34 w = (3 / 5 : ℝ) * w 0 + (4 / 5 : ℝ) * w 1 := by
  rw [dualV34, innerSL_apply_apply, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two]
  norm_num [v34, Real.inner_apply]
  ring

theorem dualV34_norm : ‖dualV34‖ = 1 := by
  rw [dualV34, innerSL_apply_norm, norm_smul, v34_norm, Real.norm_eq_abs]
  norm_num

theorem dualV34_apply_v34 : dualV34 v34 = ‖v34‖ := by
  rw [dualV34, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, v34_norm]
  norm_num

end RealPlane
end FunctionalAnalysisFourPillarsCore
