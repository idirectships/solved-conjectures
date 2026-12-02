import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Spectral bounds for regular graphs

We use the counting inner product `dotProduct` on real vertex functions.
In particular, `sqNorm` is the squared Euclidean norm. Edge counts are ordered,
so a cut counts each crossing edge once and an internal edge contributes twice.

The common step in mixing, the ratio bound, and the cut inequality is to
remove the constant component of an indicator before applying a spectral bound.
-/

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

namespace ExpanderMixing

variable {V : Type*} [Fintype V]

/-- Squared Euclidean norm for the counting measure on vertices. -/
def sqNorm (f : V → ℝ) : ℝ := f ⬝ᵥ f

theorem sqNorm_nonneg (f : V → ℝ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (f i)

theorem sqNorm_eq_norm_sq (f : V → ℝ) :
    sqNorm f = ‖WithLp.toLp 2 f‖ ^ 2 := by
  simpa only [EuclideanSpace.inner_toLp_toLp, star_trivial, sqNorm] using
    real_inner_self_eq_norm_sq (WithLp.toLp 2 f)

/-- Average value with respect to the uniform measure. -/
def mean (f : V → ℝ) : ℝ := (∑ i, f i) / Fintype.card V

/-- Component orthogonal to the constant functions. -/
def centered (f : V → ℝ) : V → ℝ := f - mean f • 1

theorem mean_add_centered (f : V → ℝ) : mean f • 1 + centered f = f := by
  unfold centered
  abel

theorem sum_centered (hn : 0 < Fintype.card V) (f : V → ℝ) : ∑ i, centered f i = 0 := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [centered, mean, Finset.sum_sub_distrib]
  field_simp
  ring

theorem sqNorm_centered (hn : 0 < Fintype.card V) (f : V → ℝ) :
    sqNorm (centered f) = sqNorm f - (∑ i, f i) ^ 2 / Fintype.card V := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [sqNorm, centered, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, dotProduct_one, one_dotProduct]
  change _ - _ - mean f * (∑ i, centered f i) = _
  rw [sum_centered hn, mul_zero, sub_zero]
  unfold mean
  field_simp

variable [DecidableEq V]

/-- Real indicator of a vertex set. -/
def indicator (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

@[simp] theorem sum_indicator (S : Finset V) : ∑ i, indicator S i = S.card := by
  simp [indicator]

@[simp] theorem sqNorm_indicator (S : Finset V) : sqNorm (indicator S) = S.card := by
  simp [sqNorm, dotProduct, indicator, apply_ite]

theorem sqNorm_centered_indicator (hn : 0 < Fintype.card V) (S : Finset V) :
    sqNorm (centered (indicator S)) = (S.card : ℝ) * (1 - (S.card : ℝ) / Fintype.card V) := by
  rw [sqNorm_centered hn, sqNorm_indicator, sum_indicator]
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of adjacent ordered pairs in the Cartesian product. -/
def edgeCount (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

/-- The unnormalized real adjacency operator. -/
def adjOp (f : V → ℝ) : V → ℝ := (G.adjMatrix ℝ).mulVec f

section
omit [DecidableEq V]

theorem adjOp_eq_mulVec (f : V → ℝ) : adjOp G f = (G.adjMatrix ℝ).mulVec f := rfl

theorem adjOp_apply (f : V → ℝ) (u : V) :
    adjOp G f u = ∑ v with G.Adj u v, f v := by
  rw [adjOp, G.adjMatrix_mulVec_apply, G.neighborFinset_eq_filter]

omit [Fintype V] in
theorem adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, G.adj_comm]

theorem adjOp_symmetric (f g : V → ℝ) :
    f ⬝ᵥ adjOp G g = adjOp G f ⬝ᵥ g := by
  rw [dotProduct_comm (adjOp G f), adjOp, adjOp]
  simpa only [(G.isSymm_adjMatrix (α := ℝ)).eq] using
    dotProduct_transpose_mulVec (G.adjMatrix ℝ) f g

variable {d : ℕ}

theorem adjOp_one (hd : G.IsRegularOfDegree d) : adjOp G 1 = (d : ℝ) • 1 := by
  funext i
  simpa [adjOp, Function.const_def] using
    (SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hd (v := i))

theorem sum_adjOp (hd : G.IsRegularOfDegree d) (v : V → ℝ) :
    ∑ x, adjOp G v x = d * ∑ x, v x := by
  rw [← one_dotProduct, adjOp_symmetric, adjOp_one G hd, smul_dotProduct, one_dotProduct,
    smul_eq_mul]

theorem sum_adjOp_eq_zero (hd : G.IsRegularOfDegree d) {v : V → ℝ} (hv : ∑ x, v x = 0) :
    ∑ x, adjOp G v x = 0 := by rw [sum_adjOp G hd, hv, mul_zero]

end

variable {d : ℕ}

/-- Counting ordered edges as a bilinear form of indicators. -/
theorem edgeCount_eq_dotProduct (S T : Finset V) :
    (edgeCount G S T : ℝ) = indicator S ⬝ᵥ adjOp G (indicator T) := by
  simp only [edgeCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_product, adjOp, G.dotProduct_mulVec_adjMatrix]
  simp [indicator, ← Finset.sum_filter, mul_ite, Finset.sum_ite_irrel,
    -Finset.sum_boole]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 2
  ext v
  simp [and_comm]

omit [DecidableEq V] in
/-- Removing the constant mode subtracts the uniform-density prediction. -/
theorem centered_adjacency (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    (f g : V → ℝ) :
    centered f ⬝ᵥ adjOp G (centered g) =
      f ⬝ᵥ adjOp G g - (d : ℝ) / Fintype.card V * (∑ i, f i) * ∑ i, g i := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 := adjOp_one G hd
  unfold adjOp at h1
  simp only [centered, adjOp, mulVec_sub, mulVec_smul, h1, sub_dotProduct, dotProduct_sub,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_one, one_dotProduct]
  change _ - _ * (∑ i, adjOp G g i) - _ * (_ * ∑ i, centered f i) = _
  rw [sum_adjOp G hd, sum_centered hn, mul_zero, mul_zero, sub_zero]
  unfold mean
  field_simp

theorem centered_indicator_adjacency (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    (S T : Finset V) :
    centered (indicator S) ⬝ᵥ adjOp G (centered (indicator T)) =
      (edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card := by
  rw [centered_adjacency G hd hn, ← edgeCount_eq_dotProduct, sum_indicator, sum_indicator]

/-! ## Polarization and the expander mixing lemma -/

/-- Two-sided Rayleigh bound on the space perpendicular to the constants. -/
def TwoSidedBound (L : ℝ) : Prop :=
  ∀ v : V → ℝ, (∑ i, v i) = 0 → |v ⬝ᵥ adjOp G v| ≤ L * sqNorm v

/-- Upper Rayleigh bound on the space perpendicular to the constants. -/
def UpperBound (b : ℝ) : Prop :=
  ∀ v : V → ℝ, (∑ i, v i) = 0 → v ⬝ᵥ adjOp G v ≤ b * sqNorm v

/-- Lower Rayleigh bound on the space perpendicular to the constants. -/
def LowerBound (a : ℝ) : Prop :=
  ∀ v : V → ℝ, (∑ i, v i) = 0 → a * sqNorm v ≤ v ⬝ᵥ adjOp G v

omit [DecidableEq V] in
private theorem polarization_bound {L : ℝ} (hL : TwoSidedBound G L)
    {u w : V → ℝ} (hu : ∑ i, u i = 0) (hw : ∑ i, w i = 0) :
    2 * |u ⬝ᵥ adjOp G w| ≤ L * (sqNorm u + sqNorm w) := by
  have hp := abs_le.mp (hL (u + w) (by simp [Pi.add_apply, sum_add_distrib, hu, hw]))
  have hm := abs_le.mp (hL (u - w) (by simp [Pi.sub_apply, sum_sub_distrib, hu, hw]))
  have hs : w ⬝ᵥ adjOp G u = u ⬝ᵥ adjOp G w := by
    rw [adjOp_symmetric, dotProduct_comm]
  unfold adjOp at hs
  simp only [sqNorm, adjOp, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add,
    sub_dotProduct, dotProduct_sub, hs] at hp hm ⊢
  rcases le_total 0 (u ⬝ᵥ (G.adjMatrix ℝ).mulVec w) with h | h
  · rw [abs_of_nonneg h]
    linarith
  · rw [abs_of_nonpos h]
    linarith

omit [DecidableEq V] in
/-- Polarization followed by independent rescaling of the two arguments. -/
theorem bilinear_spectral_bound {L : ℝ} (_hL₀ : 0 ≤ L) (hL : TwoSidedBound G L)
    {u w : V → ℝ} (hu : ∑ i, u i = 0) (hw : ∑ i, w i = 0) :
    |u ⬝ᵥ adjOp G w| ≤ L * √(sqNorm u) * √(sqNorm w) := by
  by_cases uz : sqNorm u = 0
  · have h : u = 0 := dotProduct_self_eq_zero.mp uz
    simp [h, sqNorm]
  by_cases wz : sqNorm w = 0
  · have h : w = 0 := dotProduct_self_eq_zero.mp wz
    simp [h, adjOp, sqNorm]
  let a := √(sqNorm u)
  let b := √(sqNorm w)
  have ha : 0 < a := Real.sqrt_pos.2 (lt_of_le_of_ne (sqNorm_nonneg u) (Ne.symm uz))
  have hb : 0 < b := Real.sqrt_pos.2 (lt_of_le_of_ne (sqNorm_nonneg w) (Ne.symm wz))
  have ha₂ : a ^ 2 = sqNorm u := Real.sq_sqrt (sqNorm_nonneg u)
  have hb₂ : b ^ 2 = sqNorm w := Real.sq_sqrt (sqNorm_nonneg w)
  have h := polarization_bound G hL (u := b • u) (w := a • w)
    (by simp [Pi.smul_apply, ← mul_sum, hu]) (by simp [Pi.smul_apply, ← mul_sum, hw])
  simp only [adjOp, sqNorm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    abs_mul, abs_of_pos ha, abs_of_pos hb] at h
  change 2 * (a * (b * |u ⬝ᵥ adjOp G w|)) ≤ L * (b * (b * sqNorm u) + a * (a * sqNorm w)) at h
  rw [← ha₂, ← hb₂] at h
  change |u ⬝ᵥ adjOp G w| ≤ L * a * b
  apply le_of_mul_le_mul_left (a := 2 * b * a) _ (by positivity)
  linarith only [h]

/-- Sharp expander mixing inequality, including the finite-population factors. -/
theorem expander_mixing_sharp (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : TwoSidedBound G L) (S T : Finset V) :
    |(edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card| ≤
      L * √((S.card : ℝ) * T.card * (1 - (S.card : ℝ) / Fintype.card V) *
        (1 - (T.card : ℝ) / Fintype.card V)) := by
  have h := bilinear_spectral_bound G hL₀ hL (sum_centered hn (indicator S))
    (sum_centered hn (indicator T))
  rw [centered_indicator_adjacency G hd hn] at h
  rw [mul_assoc L, ← Real.sqrt_mul (sqNorm_nonneg _), sqNorm_centered_indicator hn,
    sqNorm_centered_indicator hn] at h
  convert h using 2
  ring_nf

/-- Standard mixing inequality obtained by dropping the two correction factors. -/
theorem expander_mixing (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {L : ℝ} (hL₀ : 0 ≤ L) (hL : TwoSidedBound G L) (S T : Finset V) :
    |(edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card| ≤
      L * √((S.card : ℝ) * T.card) := by
  have h := bilinear_spectral_bound G hL₀ hL (sum_centered hn (indicator S))
    (sum_centered hn (indicator T))
  rw [centered_indicator_adjacency G hd hn] at h
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ S.card), ← mul_assoc]
  have hnorm (U : Finset V) : √(sqNorm (centered (indicator U))) ≤ √(U.card : ℝ) := by
    apply Real.sqrt_le_sqrt
    rw [sqNorm_centered hn, sqNorm_indicator]
    exact sub_le_self _ (by positivity)
  exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm S) hL₀) (hnorm T)
    (Real.sqrt_nonneg _) (by positivity))

/-! ## Independent sets and vertex colorings -/

omit [Fintype V] [DecidableEq V] in
/-- An independent set spans no ordered edges, including when the set is empty. -/
theorem edgeCount_eq_zero_of_independent (I : Finset V)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) : edgeCount G I I = 0 := by
  simp only [edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_product]
  exact fun ⟨u, v⟩ h ↦ hI u h.1 v h.2

/-- The Delsarte–Hoffman ratio bound for independent sets. -/
theorem hoffman_ratio_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {a : ℝ} (ha : a < 0) (hA : LowerBound G a) (I : Finset V)
    (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (I.card : ℝ) ≤ (-(Fintype.card V : ℝ) * a) / (d - a) := by
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) - a := sub_pos.mpr (lt_of_lt_of_le ha (Nat.cast_nonneg d))
  apply (le_div_iff₀ hd').2
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) I.card) with hz | hp
  · rw [← hz, zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hn'.le) ha.le
  have h := hA _ (sum_centered hn (indicator I))
  rw [centered_indicator_adjacency G hd hn, sqNorm_centered_indicator hn,
    edgeCount_eq_zero_of_independent G I hI, Nat.cast_zero, zero_sub] at h
  field_simp at h
  linarith only [h]

/-- A lower Rayleigh bound on the entire space also gives Hoffman's bound. -/
theorem hoffman_ratio_bound_of_global (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {a : ℝ} (ha : a < 0) (hA : ∀ v : V → ℝ, a * sqNorm v ≤ v ⬝ᵥ adjOp G v)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (I.card : ℝ) ≤ (-(Fintype.card V : ℝ) * a) / (d - a) :=
  hoffman_ratio_bound G hd hn ha (fun v _ ↦ hA v) I hI

/-- Hoffman's coloring bound, obtained by summing the ratio bound over color classes. -/
theorem hoffman_coloring_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {a : ℝ} (ha : a < 0) (hA : LowerBound G a)
    {K : Type*} [Fintype K] (C : G.Coloring K) :
    1 - (d : ℝ) / a ≤ Fintype.card K := by
  classical
  let fiber (k : K) := univ.filter fun v ↦ C v = k
  have hsum : ∑ k, (fiber k).card = Fintype.card V := by
    simpa [fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset V) univ C
  have h := Finset.sum_le_sum (s := (univ : Finset K)) fun k _ ↦
    hoffman_ratio_bound G hd hn ha hA (fiber k) fun _ hu _ hv ↦
      C.not_adj_of_mem_colorClass (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
  rw [← Nat.cast_sum, hsum, Finset.sum_const, card_univ, nsmul_eq_mul] at h
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hd' : 0 < (d : ℝ) - a := sub_pos.mpr (lt_of_lt_of_le ha (Nat.cast_nonneg d))
  field_simp at h
  have hk : 1 - (Fintype.card K : ℝ) ≤ d / a :=
    (le_div_iff_of_neg ha).2 (by linarith only [h])
  linarith only [hk]

/-! ## Edge expansion and the discrete Cheeger lower bound -/

/-- Number of edges leaving a set, oriented from the set to its complement. -/
def edgeBoundary (S : Finset V) : ℕ := edgeCount G S Sᶜ

/-- Edge expansion per vertex in the set. -/
def expansionRatio (S : Finset V) : ℝ := edgeBoundary G S / (S.card : ℝ)

theorem edgeBoundary_eq_sub (hd : G.IsRegularOfDegree d) (S : Finset V) :
    (edgeBoundary G S : ℝ) = (d : ℝ) * S.card - edgeCount G S S := by
  have hc : indicator Sᶜ = 1 - indicator S := by
    funext i
    by_cases h : i ∈ S <;> simp [indicator, h]
  have h1 := adjOp_one G hd
  unfold adjOp at h1
  rw [edgeBoundary, edgeCount_eq_dotProduct, edgeCount_eq_dotProduct, hc]
  simp only [adjOp, mulVec_sub, h1, dotProduct_sub, dotProduct_smul, dotProduct_one,
    smul_eq_mul, sum_indicator]

/-- Sharp cut inequality from an upper bound on the nonconstant spectrum. -/
theorem sharp_cut_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {b : ℝ} (hB : UpperBound G b) (S : Finset V) :
    ((d : ℝ) - b) * S.card * (1 - (S.card : ℝ) / Fintype.card V) ≤ edgeBoundary G S := by
  have h := hB _ (sum_centered hn (indicator S))
  rw [sqNorm_centered_indicator hn, centered_indicator_adjacency G hd hn] at h
  rw [edgeBoundary_eq_sub G hd]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Easy direction of the discrete Cheeger inequality for an individual cut. -/
theorem expansionRatio_lower_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {b : ℝ} (hB : UpperBound G b) (S : Finset V) (hS : S.Nonempty)
    (hhalf : 2 * S.card ≤ Fintype.card V) :
    ((d : ℝ) - b) / 2 ≤ expansionRatio G S := by
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hS.card_pos
  have hn' : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hn
  rcases le_total b (d : ℝ) with hb | hb
  · have hh : 2 * (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hhalf
    have hr : (S.card : ℝ) / Fintype.card V ≤ 1 / 2 := (div_le_iff₀ hn').2 (by linarith)
    apply (le_div_iff₀ hs).2
    calc
      _ ≤ ((d : ℝ) - b) * S.card * (1 - (S.card : ℝ) / Fintype.card V) := by
        nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) hs.le)
          (show 0 ≤ 1 / 2 - (S.card : ℝ) / Fintype.card V by linarith)]
      _ ≤ _ := sharp_cut_bound G hd hn hB S
  · exact (by linarith : ((d : ℝ) - b) / 2 ≤ 0).trans (by unfold expansionRatio; positivity)

/-- The nonempty sets of size at most half the graph order. -/
def admissibleCuts : Finset (Finset V) :=
  univ.filter fun S ↦ S.Nonempty ∧ 2 * S.card ≤ Fintype.card V

omit [DecidableEq V] in
private theorem admissibleCuts_nonempty (hn : 2 ≤ Fintype.card V) :
    (admissibleCuts (V := V)).Nonempty := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact ⟨{v}, by simpa [admissibleCuts] using hn⟩

/-- Minimum edge expansion over admissible cuts. The empty family has value zero. -/
def cheegerConstant : ℝ :=
  let ratios := (admissibleCuts (V := V)).image (expansionRatio G)
  if h : ratios.Nonempty then ratios.min' h else 0

/-- The minimum is attained whenever the graph has at least two vertices. -/
theorem cheegerConstant_attained (hn : 2 ≤ Fintype.card V) :
    ∃ S : Finset V, S.Nonempty ∧ 2 * S.card ≤ Fintype.card V ∧
      expansionRatio G S = cheegerConstant G := by
  have h := (admissibleCuts_nonempty hn).image (expansionRatio G)
  have hm := Finset.min'_mem _ h
  obtain ⟨S, hS, heq⟩ := Finset.mem_image.mp hm
  have hcut := (Finset.mem_filter.mp hS).2
  exact ⟨S, hcut.1, hcut.2, by simpa [cheegerConstant, h] using heq⟩

/-- Each admissible cut gives an upper bound for the minimum. -/
theorem cheegerConstant_le_expansionRatio (S : Finset V) (hS : S.Nonempty)
    (hh : 2 * S.card ≤ Fintype.card V) : cheegerConstant G ≤ expansionRatio G S := by
  have hm : expansionRatio G S ∈ admissibleCuts.image (expansionRatio G) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨mem_univ _, hS, hh⟩, rfl⟩
  unfold cheegerConstant
  rw [dite_eq_left ⟨_, hm⟩]
  exact Finset.min'_le _ _ hm

/-- The discrete Cheeger lower bound for unnormalized adjacency eigenvalues. -/
theorem cheeger_lower_bound (hd : G.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V)
    {b : ℝ} (hB : UpperBound G b) : ((d : ℝ) - b) / 2 ≤ cheegerConstant G := by
  obtain ⟨S, hS, hh, heq⟩ := cheegerConstant_attained G hn
  rw [← heq]
  exact expansionRatio_lower_bound G hd (by omega) hB S hS hh

/-! ## Spectral certificates from the real adjacency matrix

Parseval's identity expresses the Rayleigh form as a weighted sum of the
Hermitian eigenvalues. On a mean-zero input, a constant eigenvector has
coefficient zero. Centering each basis eigenvector also gives a certificate
that works when the degree eigenvalue has multiplicity greater than one.
-/

/-- A real orthonormal adjacency eigenvector, in function coordinates. -/
abbrev eigenvector (i : V) : V → ℝ := (adjMatrix_isHermitian G).eigenvectorBasis i

theorem adjOp_eigenvector (i : V) :
    adjOp G (eigenvector G i) = (adjMatrix_isHermitian G).eigenvalues i • eigenvector G i :=
  (adjMatrix_isHermitian G).mulVec_eigenvectorBasis i

private theorem spectral_parseval (v w : V → ℝ) :
    v ⬝ᵥ w = ∑ i, (eigenvector G i ⬝ᵥ v) * (eigenvector G i ⬝ᵥ w) := by
  have h := (adjMatrix_isHermitian G).eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm v w]
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dotProduct_comm w]

/-- Spectral expansion of the squared Euclidean norm. -/
theorem sqNorm_eq_sum_eigenvector (v : V → ℝ) :
    sqNorm v = ∑ i, (eigenvector G i ⬝ᵥ v) ^ 2 := by
  simpa only [sqNorm, sq] using spectral_parseval G v v

/-- Spectral expansion of the unnormalized adjacency quadratic form. -/
theorem adjacency_spectral_expansion (v : V → ℝ) :
    v ⬝ᵥ adjOp G v =
      ∑ i, (adjMatrix_isHermitian G).eigenvalues i * (eigenvector G i ⬝ᵥ v) ^ 2 := by
  rw [spectral_parseval G v (adjOp G v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjOp_symmetric, adjOp_eigenvector, smul_dotProduct, smul_eq_mul]
  ring

private theorem coefficient_eq_zero {v : V → ℝ} (hv : ∑ i, v i = 0) (i : V)
    (hi : centered (eigenvector G i) = 0) : eigenvector G i ⬝ᵥ v = 0 := by
  have h := mean_add_centered (eigenvector G i)
  rw [hi, add_zero] at h
  calc
    _ = (mean (eigenvector G i) • 1) ⬝ᵥ v := congrArg (· ⬝ᵥ v) h.symm
    _ = 0 := by rw [smul_dotProduct, one_dotProduct, hv, smul_zero]

/-- An eigenvalue upper bound is needed only for nonconstant basis vectors. -/
theorem upperBound_of_eigenvalues {b : ℝ}
    (h : ∀ i, centered (eigenvector G i) ≠ 0 → (adjMatrix_isHermitian G).eigenvalues i ≤ b) :
    UpperBound G b := by
  intro v hv
  rw [adjacency_spectral_expansion, sqNorm_eq_sum_eigenvector G, mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : centered (eigenvector G i) = 0
  · simp [coefficient_eq_zero G hv i hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

/-- An eigenvalue lower bound is needed only for nonconstant basis vectors. -/
theorem lowerBound_of_eigenvalues {a : ℝ}
    (h : ∀ i, centered (eigenvector G i) ≠ 0 → a ≤ (adjMatrix_isHermitian G).eigenvalues i) :
    LowerBound G a := by
  intro v hv
  rw [adjacency_spectral_expansion, sqNorm_eq_sum_eigenvector G, mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hi : centered (eigenvector G i) = 0
  · simp [coefficient_eq_zero G hv i hi]
  · exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)

theorem twoSidedBound_of_eigenvalues {L : ℝ}
    (h : ∀ i, centered (eigenvector G i) ≠ 0 → |(adjMatrix_isHermitian G).eigenvalues i| ≤ L) :
    TwoSidedBound G L := by
  intro v hv
  apply abs_le.mpr
  constructor
  · simpa only [neg_mul] using lowerBound_of_eigenvalues G
      (fun i hi ↦ (abs_le.mp (h i hi)).1) v hv
  · exact upperBound_of_eigenvalues G (fun i hi ↦ (abs_le.mp (h i hi)).2) v hv

omit [DecidableEq V] in
/-- Centering preserves the eigenvector equation, even for the degree eigenvalue. -/
theorem adjOp_centered_eigenvector (hd : G.IsRegularOfDegree d) {v : V → ℝ} {t : ℝ}
    (hv : adjOp G v = t • v) : adjOp G (centered v) = t • centered v := by
  have hsum := sum_adjOp G hd v
  rw [hv] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hsum
  have hm : (d : ℝ) * mean v = t * mean v := by
    unfold mean
    rw [← mul_div_assoc, ← mul_div_assoc, hsum]
  have h1 := adjOp_one G hd
  unfold adjOp at h1 hv ⊢
  simp only [centered, mulVec_sub, mulVec_smul, h1, hv, smul_sub, smul_smul]
  rw [mul_comm (mean v), hm]

/-- A bound stated intrinsically on the eigenvalues of the mean-zero subspace
implies the corresponding bound on every nonconstant Hermitian basis vector. -/
theorem eigenvalue_property_of_mean_zero (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {P : ℝ → Prop}
    (h : ∀ (t : ℝ) (v : V → ℝ), v ≠ 0 → (∑ i, v i) = 0 → adjOp G v = t • v → P t)
    (i : V) (hi : centered (eigenvector G i) ≠ 0) : P ((adjMatrix_isHermitian G).eigenvalues i) :=
  h _ _ hi (sum_centered hn _) (adjOp_centered_eigenvector G hd (adjOp_eigenvector G i))

/-- Sharp mixing certified directly by the adjacency matrix eigenvalues. -/
theorem expander_mixing_of_eigenvalues (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, centered (eigenvector G i) ≠ 0 → |(adjMatrix_isHermitian G).eigenvalues i| ≤ L)
    (S T : Finset V) :
    |(edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card| ≤
      L * √((S.card : ℝ) * T.card * (1 - (S.card : ℝ) / Fintype.card V) *
        (1 - (T.card : ℝ) / Fintype.card V)) :=
  expander_mixing_sharp G hd hn hL (twoSidedBound_of_eigenvalues G h) S T

/-- Hoffman's bound certified by a lower bound for all Hermitian eigenvalues. -/
theorem hoffman_ratio_bound_of_eigenvalues (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {a : ℝ} (ha : a < 0) (h : ∀ i, a ≤ (adjMatrix_isHermitian G).eigenvalues i)
    (I : Finset V) (hI : ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) :
    (I.card : ℝ) ≤ (-(Fintype.card V : ℝ) * a) / (d - a) :=
  hoffman_ratio_bound G hd hn ha (lowerBound_of_eigenvalues G fun i _ ↦ h i) I hI

/-- A nontrivial spectral upper bound gives the discrete Cheeger lower bound. -/
theorem cheeger_lower_bound_of_eigenvalues (hd : G.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V)
    {b : ℝ}
    (h : ∀ i, centered (eigenvector G i) ≠ 0 → (adjMatrix_isHermitian G).eigenvalues i ≤ b) :
    ((d : ℝ) - b) / 2 ≤ cheegerConstant G :=
  cheeger_lower_bound G hd hn (upperBound_of_eigenvalues G h)

end ExpanderMixing
