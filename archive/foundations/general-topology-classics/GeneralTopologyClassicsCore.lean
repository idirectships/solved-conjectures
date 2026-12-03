import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GeneralTopologyClassicsCore

open Set Filter
open scoped Topology

section Compactness

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous image of a compact set is compact. -/
theorem compact_image {s : Set X} (hs : IsCompact s) {f : X → Y} (hf : Continuous f) :
    IsCompact (f '' s) :=
  hs.image hf

/-- Compact subsets of a Hausdorff space are closed. -/
theorem compact_isClosed [T2Space X] {s : Set X} (hs : IsCompact s) : IsClosed s :=
  hs.isClosed

/-- A closed set contained in a compact set is compact. -/
theorem compact_of_closed_subset {s t : Set X} (hs : IsCompact s) (ht : IsClosed t)
    (h : t ⊆ s) : IsCompact t :=
  hs.of_isClosed_subset ht h

/-- A continuous bijection from a compact space to a Hausdorff space gives a homeomorphism. -/
theorem exists_homeomorph_of_bijective [CompactSpace X] [T2Space Y] {f : X → Y}
    (hf : Continuous f) (hb : Function.Bijective f) : ∃ h : X ≃ₜ Y, ⇑h = f :=
  ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hb), rfl⟩

/-- The inverse of a continuous equivalence from a compact space to a Hausdorff space is continuous. -/
theorem continuous_inverse [CompactSpace X] [T2Space Y] (e : X ≃ Y) (he : Continuous e) :
    Continuous e.symm :=
  he.homeoOfEquivCompactToT2.symm.continuous

/-- A continuous real function attains its minimum on a nonempty compact set. -/
theorem extreme_value_min {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → ℝ} (hf : ContinuousOn f s) : ∃ x ∈ s, ∀ z ∈ s, f x ≤ f z := by
  obtain ⟨x, hx, hmin⟩ := hs.exists_isMinOn hne hf
  exact ⟨x, hx, isMinOn_iff.mp hmin⟩

/-- A continuous real function attains its maximum on a nonempty compact set. -/
theorem extreme_value_max {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → ℝ} (hf : ContinuousOn f s) : ∃ y ∈ s, ∀ z ∈ s, f z ≤ f y := by
  obtain ⟨y, hy, hmax⟩ := hs.exists_isMaxOn hne hf
  exact ⟨y, hy, isMaxOn_iff.mp hmax⟩

/-- Two points in a nonempty compact set realize the endpoints of the range of values. -/
theorem extreme_value_min_max {s : Set X} (hs : IsCompact s) (hne : s.Nonempty)
    {f : X → ℝ} (hf : ContinuousOn f s) :
    ∃ x ∈ s, ∃ y ∈ s, ∀ z ∈ s, f z ∈ Icc (f x) (f y) := by
  obtain ⟨x, hx, hmin⟩ := extreme_value_min hs hne hf
  obtain ⟨y, hy, hmax⟩ := extreme_value_max hs hne hf
  exact ⟨x, hx, y, hy, fun z hz ↦ ⟨hmin z hz, hmax z hz⟩⟩

end Compactness

/-- Heine–Borel on the real line. -/
theorem heine_borel_real (s : Set ℝ) : IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- Heine–Borel in finite-dimensional Euclidean space. -/
theorem heine_borel_euclidean {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsCompact s ↔ IsClosed s ∧ Bornology.IsBounded s :=
  Metric.isCompact_iff_isClosed_bounded

/-- A bounded real sequence has a convergent subsequence. -/
theorem bolzano_weierstrass_real (u : ℕ → ℝ) (hu : Bornology.IsBounded (range u)) :
    ∃ a ∈ closure (range u), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) :=
  tendsto_subseq_of_bounded hu (mem_range_self (f := u))

/-- A bounded sequence in finite-dimensional Euclidean space has a convergent subsequence. -/
theorem bolzano_weierstrass_euclidean {d : ℕ} (u : ℕ → EuclideanSpace ℝ (Fin d))
    (hu : Bornology.IsBounded (range u)) :
    ∃ a ∈ closure (range u), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 a) :=
  tendsto_subseq_of_bounded hu (mem_range_self (f := u))

/-- Balls of one positive radius around points of a compact set refine any open cover. -/
theorem lebesgue_number_compact_set {X : Type*} [MetricSpace X] {s : Set X} (hs : IsCompact s)
    {ι : Sort*} {U : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (hcover : s ⊆ ⋃ i, U i) :
    ∃ δ > 0, ∀ x ∈ s, ∃ i, Metric.ball x δ ⊆ U i :=
  lebesgue_number_lemma_of_metric hs hopen hcover

/-- Every open cover of a compact metric space has a positive Lebesgue number. -/
theorem lebesgue_number_compact_space {X : Type*} [MetricSpace X] [CompactSpace X]
    {ι : Sort*} {U : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (hcover : (⋃ i, U i) = univ) :
    ∃ δ > 0, ∀ x : X, ∃ i, Metric.ball x δ ⊆ U i := by
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_compact_set isCompact_univ hopen hcover.ge
  exact ⟨δ, hδ, fun x ↦ hball x (mem_univ x)⟩

section Products

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- An arbitrary product of compact spaces is compact in the product topology. -/
theorem tychonoff_space [∀ i, CompactSpace (X i)] : CompactSpace (∀ i, X i) :=
  inferInstance

/-- An arbitrary product of compact sets is compact in the product topology. -/
theorem tychonoff_set {s : ∀ i, Set (X i)} (hs : ∀ i, IsCompact (s i)) :
    IsCompact (univ.pi s) :=
  isCompact_univ_pi hs

end Products

section OnePoint

variable (X : Type*) [TopologicalSpace X]

/-- Adjoining a point at infinity gives a compact space. -/
theorem onePoint_compact : CompactSpace (OnePoint X) := inferInstance

/-- The canonical inclusion into the one-point compactification is an open embedding. -/
theorem onePoint_openEmbedding : Topology.IsOpenEmbedding (OnePoint.some : X → OnePoint X) :=
  OnePoint.isOpenEmbedding_coe

/-- The original space is dense in its one-point compactification when it is noncompact. -/
theorem onePoint_dense (h : ¬ CompactSpace X) : Dense (range (OnePoint.some : X → OnePoint X)) := by
  have : NoncompactSpace X := not_compactSpace_iff.mp h
  exact OnePoint.denseRange_coe

/-- The one-point compactification of a locally compact Hausdorff space is Hausdorff. -/
theorem onePoint_hausdorff [LocallyCompactSpace X] [T2Space X] : T2Space (OnePoint X) :=
  inferInstance

end OnePoint

/-- Cantor space is compact. -/
theorem cantor_compact : CompactSpace (ℕ → Bool) := inferInstance

/-- Cantor space is Hausdorff. -/
theorem cantor_hausdorff : T2Space (ℕ → Bool) := inferInstance

/-- Cantor space is totally disconnected. -/
theorem cantor_totallyDisconnected : TotallyDisconnectedSpace (ℕ → Bool) := inferInstance

/-- Cantor space is compact, Hausdorff, and totally disconnected. -/
theorem cantor_properties :
    CompactSpace (ℕ → Bool) ∧ T2Space (ℕ → Bool) ∧ TotallyDisconnectedSpace (ℕ → Bool) :=
  ⟨cantor_compact, cantor_hausdorff, cantor_totallyDisconnected⟩

section Normality

variable {X : Type*} [TopologicalSpace X] [NormalSpace X]

/-- Disjoint closed sets can be separated by a continuous function with values in the unit interval. -/
theorem urysohn {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : C(X, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) := by
  obtain ⟨f, hzero, hone, hrange⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  exact ⟨f, hrange, fun _ hx ↦ hzero hx, fun _ hx ↦ hone hx⟩

/-- A continuous real function on a closed set extends to the whole space. -/
theorem tietze_extension {s : Set X} (hs : IsClosed s) (f : s → ℝ) (hf : Continuous f) :
    ∃ g : C(X, ℝ), ∀ x : s, g x = f x := by
  obtain ⟨g, hg⟩ := (ContinuousMap.mk f hf).exists_restrict_eq hs
  exact ⟨g, fun x ↦ ContinuousMap.congr_fun hg x⟩

/-- A Tietze extension can preserve any given nonnegative bound on the absolute value. -/
theorem tietze_extension_bounded {s : Set X} (hs : IsClosed s) {M : ℝ} (hM : 0 ≤ M)
    (f : s → ℝ) (hf : Continuous f) (hbound : ∀ x, |f x| ≤ M) :
    ∃ g : C(X, ℝ), (∀ x : s, g x = f x) ∧ (∀ x : X, |g x| ≤ M) := by
  have hmem (x : s) : f x ∈ Icc (-M) M := abs_le.mp (hbound x)
  obtain ⟨g, hgb, hg⟩ := (ContinuousMap.mk f hf).exists_restrict_eq_forall_mem_of_closed
    hmem ⟨0, neg_nonpos.mpr hM, hM⟩ hs
  exact ⟨g, fun x ↦ ContinuousMap.congr_fun hg x, fun x ↦ abs_le.mpr (hgb x)⟩

end Normality

/-- A function continuous on a connected set has connected image. -/
theorem connected_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} (hs : IsConnected s) {f : X → Y} (hf : ContinuousOn f s) :
    IsConnected (f '' s) :=
  hs.image f hf

/-- A continuous real function takes every value between its ordered endpoint values. -/
theorem intermediate_value {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    {y : ℝ} (hy : y ∈ Icc (f a) (f b)) : ∃ c ∈ Icc a b, f c = y :=
  intermediate_value_Icc hab hf hy

/-- A continuous function with nonpositive left and nonnegative right values has a zero. -/
theorem zero_crossing {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (ha : f a ≤ 0) (hb : 0 ≤ f b) : ∃ c ∈ Icc a b, f c = 0 :=
  intermediate_value hab hf ⟨ha, hb⟩

/-- A continuous self-map of the unit interval has a fixed point. -/
theorem brouwer_interval {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hmaps : ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc 0 1) : ∃ x ∈ Icc (0 : ℝ) 1, f x = x := by
  have h₀ := (hmaps 0 (left_mem_Icc.mpr zero_le_one)).1
  have h₁ := (hmaps 1 (right_mem_Icc.mpr zero_le_one)).2
  obtain ⟨x, hx, heq⟩ := zero_crossing zero_le_one (continuousOn_id.sub hf)
    (sub_nonpos.mpr h₀) (sub_nonneg.mpr h₁)
  exact ⟨x, hx, (sub_eq_zero.mp heq).symm⟩

/-- Every continuous endomorphism of the unit interval subtype fixes a point. -/
theorem brouwer_interval_subtype (f : C(Icc (0 : ℝ) 1, Icc (0 : ℝ) 1)) :
    ∃ x : Icc (0 : ℝ) 1, f x = x := by
  let p := projIcc (0 : ℝ) 1 zero_le_one
  have hc : Continuous (fun x ↦ (f (p x) : ℝ)) :=
    continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)
  obtain ⟨x, hx, hfix⟩ := brouwer_interval hc.continuousOn (fun x _ ↦ (f (p x)).property)
  exact ⟨⟨x, hx⟩, Subtype.ext (by simpa [p, projIcc_of_mem _ hx] using hfix)⟩

/-- Cosine fixes a point of the unit interval. -/
theorem cos_fixed_point : ∃ x ∈ Icc (0 : ℝ) 1, Real.cos x = x := by
  apply brouwer_interval Real.continuous_cos.continuousOn
  intro x hx
  exact ⟨Real.cos_nonneg_of_mem_Icc
    ⟨(neg_nonpos.mpr (Real.pi_div_two_pos.le)).trans hx.1, hx.2.trans Real.one_le_pi_div_two⟩,
    Real.cos_le_one x⟩

/-- The map sending x to half of one minus its square fixes a point of the unit interval. -/
theorem quadratic_fixed_point : ∃ x ∈ Icc (0 : ℝ) 1, (1 - x ^ 2) / 2 = x := by
  apply brouwer_interval (by fun_prop)
  intro x hx
  obtain ⟨hx₀, hx₁⟩ := hx
  constructor <;> nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁), sq_nonneg x]

/-- Urysohn's lemma separates the closed intervals from zero to one and from two to three. -/
theorem urysohn_intervals :
    ∃ f : C(ℝ, ℝ), (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f x = 0) ∧ (∀ x ∈ Icc (2 : ℝ) 3, f x = 1) := by
  apply urysohn isClosed_Icc isClosed_Icc
  exact Set.disjoint_left.mpr fun _ hx hy ↦ (by norm_num : ¬ (2 : ℝ) ≤ 1) (hy.1.trans hx.2)

/-- Clipping the translate by one gives an explicit continuous separator of the two intervals. -/
theorem urysohn_intervals_explicit :
    ∃ f : C(ℝ, ℝ), (∀ x, f x = max 0 (min 1 (x - 1))) ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f x = 0) ∧ (∀ x ∈ Icc (2 : ℝ) 3, f x = 1) := by
  refine ⟨⟨fun x ↦ max 0 (min 1 (x - 1)), by fun_prop⟩, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · exact fun x ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · exact fun x hx ↦ max_eq_left ((min_le_right 1 (x - 1)).trans (sub_nonpos.mpr hx.2))
  · intro x hx
    have hx' : 1 ≤ x - 1 := by linarith [hx.1]
    exact (congrArg (max 0) (min_eq_left hx')).trans (max_eq_right zero_le_one)

/-- The Euclidean unit sphere in three dimensions is closed. -/
theorem unit_sphere_closed : IsClosed (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Metric.isClosed_sphere

/-- The Euclidean unit sphere in three dimensions is bounded. -/
theorem unit_sphere_bounded : Bornology.IsBounded (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Metric.isBounded_sphere

/-- Heine–Borel gives compactness of the Euclidean unit sphere in three dimensions. -/
theorem unit_sphere_compact : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  (heine_borel_euclidean _).mpr ⟨unit_sphere_closed, unit_sphere_bounded⟩

end GeneralTopologyClassicsCore
