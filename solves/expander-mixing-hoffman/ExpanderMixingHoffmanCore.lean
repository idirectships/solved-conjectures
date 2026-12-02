import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace ExpanderMixingHoffman

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*}

def ones : V → ℝ := fun _ ↦ 1

variable [Fintype V]

def sqNorm (x : V → ℝ) : ℝ := x ⬝ᵥ x

theorem sqNorm_nonneg (x : V → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

def mean (x : V → ℝ) : ℝ := (∑ v, x v) / Fintype.card V

def projConst (x : V → ℝ) : V → ℝ := mean x • ones

def projOrth (x : V → ℝ) : V → ℝ := x - projConst x

theorem projConst_add_projOrth (x : V → ℝ) : projConst x + projOrth x = x :=
  add_sub_cancel _ _

theorem sum_projOrth (hn : 0 < Fintype.card V) (x : V → ℝ) : ∑ v, projOrth x v = 0 := by
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [projOrth, projConst, ones, mean, sum_sub_distrib, hn',
    mul_comm (Fintype.card V : ℝ)]

theorem dotProduct_projConst_projOrth (hn : 0 < Fintype.card V) (x y : V → ℝ) :
    projConst x ⬝ᵥ projOrth y = 0 := by
  change (mean x • (1 : V → ℝ)) ⬝ᵥ projOrth y = 0
  rw [smul_dotProduct, one_dotProduct, sum_projOrth hn, smul_zero]

theorem dotProduct_projConst_projOrth_self (hn : 0 < Fintype.card V) (x : V → ℝ) :
    projConst x ⬝ᵥ projOrth x = 0 :=
  dotProduct_projConst_projOrth hn x x

theorem sqNorm_eq_add_sqNorm (hn : 0 < Fintype.card V) (x : V → ℝ) :
    sqNorm x = sqNorm (projConst x) + sqNorm (projOrth x) := by
  conv_lhs => rw [← projConst_add_projOrth x]
  simp only [sqNorm, add_dotProduct, dotProduct_add, dotProduct_projConst_projOrth_self hn,
    dotProduct_comm (projOrth x) (projConst x), add_zero, zero_add]

variable (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}

theorem adjMatrix_mulVec_ones (hd : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
  funext i
  simpa [ones, Function.const_def] using
    (SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hd (v := i))

theorem sum_adjMatrix_mulVec_orth (hd : G.IsRegularOfDegree d) {u : V → ℝ}
    (hu : ∑ v, u v = 0) : ∑ v, (G.adjMatrix ℝ *ᵥ u) v = 0 := by
  have hs := dotProduct_transpose_mulVec (G.adjMatrix ℝ) (ones : V → ℝ) u
  rw [(G.isSymm_adjMatrix (α := ℝ)).eq, adjMatrix_mulVec_ones G hd,
    dotProduct_smul, smul_eq_mul] at hs
  change (1 : V → ℝ) ⬝ᵥ _ = _ * (u ⬝ᵥ 1) at hs
  simpa only [one_dotProduct, dotProduct_one, hu, mul_zero] using hs

theorem bilinear_decomp (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    (x y : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = (d : ℝ) * (projConst x ⬝ᵥ projConst y) +
      projOrth x ⬝ᵥ (G.adjMatrix ℝ *ᵥ projOrth y) := by
  have hc : G.adjMatrix ℝ *ᵥ projConst y = (d : ℝ) • projConst y := by
    simp only [projConst, mulVec_smul, adjMatrix_mulVec_ones G hd, smul_comm (mean y)]
  have h₁ : projConst x ⬝ᵥ (G.adjMatrix ℝ *ᵥ projOrth y) = 0 := by
    change (mean x • (1 : V → ℝ)) ⬝ᵥ _ = 0
    rw [smul_dotProduct, one_dotProduct, sum_adjMatrix_mulVec_orth G hd (sum_projOrth hn y),
      smul_zero]
  have h₂ : projOrth x ⬝ᵥ projConst y = 0 := by
    rw [dotProduct_comm, dotProduct_projConst_projOrth hn]
  conv_lhs => rw [← projConst_add_projOrth x, ← projConst_add_projOrth y]
  simp only [mulVec_add, hc, add_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul,
    h₁, h₂, add_zero, zero_add]

theorem quad_decomp (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V) (x : V → ℝ) :
    x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (d : ℝ) * sqNorm (projConst x) +
      projOrth x ⬝ᵥ (G.adjMatrix ℝ *ᵥ projOrth x) :=
  bilinear_decomp G hd hn x x

variable [DecidableEq V]

def indicator (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

/-- Each adjacent ordered pair contributes one, also when the sets overlap. -/
def edgeCount (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

theorem edgeCount_eq_bilinear (S T : Finset V) :
    (edgeCount G S T : ℝ) = indicator S ⬝ᵥ (G.adjMatrix ℝ *ᵥ indicator T) := by
  simp only [edgeCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero, Finset.sum_product, G.dotProduct_mulVec_adjMatrix]
  simp [indicator, ← Finset.sum_filter, mul_ite, Finset.sum_ite_irrel, -Finset.sum_boole]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  congr 2
  ext v
  simp [and_comm]

private theorem sum_indicator (S : Finset V) : ∑ i, indicator S i = S.card := by
  simp [indicator]

private theorem const_indicator_dot (hn : 0 < Fintype.card V) (S T : Finset V) :
    projConst (indicator S) ⬝ᵥ projConst (indicator T) =
      (S.card : ℝ) * T.card / Fintype.card V := by
  have hn' : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [projConst, dotProduct, ones, mean, sum_indicator]
  field_simp

theorem sqNorm_projOrth_indicator (hn : 0 < Fintype.card V) (S : Finset V) :
    sqNorm (projOrth (indicator S)) =
      (S.card : ℝ) * (1 - (S.card : ℝ) / Fintype.card V) := by
  have h := sqNorm_eq_add_sqNorm hn (indicator S)
  have hs : sqNorm (indicator S) = S.card := by
    simp [sqNorm, dotProduct, indicator, apply_ite]
  rw [hs, sqNorm, const_indicator_dot hn] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem centered_edgeCount (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    (S T : Finset V) :
    (edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card =
      projOrth (indicator S) ⬝ᵥ (G.adjMatrix ℝ *ᵥ projOrth (indicator T)) := by
  rw [edgeCount_eq_bilinear, bilinear_decomp G hd hn, const_indicator_dot hn]
  ring

/-- Bilinear spectral control on the subspace of functions with sum zero. -/
abbrev BilinearBound (lam : ℝ) : Prop :=
  ∀ u v : V → ℝ, (∑ i, u i = 0) → (∑ i, v i = 0) →
    |u ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)| ≤ lam * √(sqNorm u) * √(sqNorm v)

theorem expander_mixing_tight (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : BilinearBound G lam) (S T : Finset V) :
    |(edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card| ≤
      lam * √((S.card : ℝ) * (1 - (S.card : ℝ) / Fintype.card V) *
        ((T.card : ℝ) * (1 - (T.card : ℝ) / Fintype.card V))) := by
  rw [centered_edgeCount G hd hn, ← sqNorm_projOrth_indicator hn, ← sqNorm_projOrth_indicator hn]
  refine (hspec _ _ (sum_projOrth hn _) (sum_projOrth hn _)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hlam
  rw [Real.sqrt_mul (sqNorm_nonneg _)]

theorem expander_mixing (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : BilinearBound G lam) (S T : Finset V) :
    |(edgeCount G S T : ℝ) - (d : ℝ) / Fintype.card V * S.card * T.card| ≤
      lam * √((S.card : ℝ) * T.card) := by
  refine (expander_mixing_tight G hd hn hlam hspec S T).trans ?_
  apply mul_le_mul_of_nonneg_left _ hlam
  apply Real.sqrt_le_sqrt
  have h (U : Finset V) : (U.card : ℝ) * (1 - (U.card : ℝ) / Fintype.card V) ≤ U.card := by
    rw [mul_sub, mul_one]
    exact sub_le_self _ (by positivity)
  exact mul_le_mul (h S) (h T) (sqNorm_projOrth_indicator hn T ▸ sqNorm_nonneg _) (by positivity)

def IsIndepFinset (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v

abbrev IsIndepSet (G : SimpleGraph V) (S : Finset V) : Prop := IsIndepFinset G S

omit [Fintype V] [DecidableEq V] in
theorem edgeCount_eq_zero_of_indep (S : Finset V) (hS : IsIndepFinset G S) :
    edgeCount G S S = 0 := by
  simp only [edgeCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_product]
  exact fun ⟨u, v⟩ h ↦ hS u h.1 v h.2

/-- Lower Rayleigh bound restricted to functions with sum zero. -/
abbrev RayleighLowerBound (lamMin : ℝ) : Prop :=
  ∀ u : V → ℝ, (∑ i, u i = 0) → lamMin * sqNorm u ≤ u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u)

/-- For any vertex set `S` with no internal edges in a `d`-regular graph satisfying
`RayleighLowerBound G a` on `1^⊥` with `a ≤ 0` and `d - a > 0`, projecting `1_S` onto `1^⊥`
gives `|S| ≤ -a * |V| / (d - a)`. -/
private theorem ratio_of_zero_edges (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {a : ℝ} (ha : a ≤ 0) (hden : 0 < (d : ℝ) - a) (hray : RayleighLowerBound G a)
    (S : Finset V) (he : edgeCount G S S = 0) :
    (S.card : ℝ) ≤ -a * Fintype.card V / ((d : ℝ) - a) := by
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  apply (le_div_iff₀ hden).2
  rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) S.card) with hz | hs
  · rw [← hz, zero_mul]
    exact mul_nonneg (neg_nonneg.mpr ha) hn'.le
  have h := hray _ (sum_projOrth hn (indicator S))
  rw [← centered_edgeCount G hd hn, sqNorm_projOrth_indicator hn, he, Nat.cast_zero, zero_sub] at h
  field_simp at h
  linarith only [h]

theorem expander_independent_set_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {lam : ℝ} (hlam : 0 ≤ lam) (hspec : BilinearBound G lam) (hden : 0 < (d : ℝ) + lam)
    (S : Finset V) (he : edgeCount G S S = 0) :
    (S.card : ℝ) ≤ lam * Fintype.card V / ((d : ℝ) + lam) := by
  have hray : RayleighLowerBound G (-lam) := by
    intro u hu
    have h := (abs_le.mp (hspec u u hu hu)).1
    rwa [mul_assoc, Real.mul_self_sqrt (sqNorm_nonneg u), ← neg_mul] at h
  simpa only [neg_neg, sub_neg_eq_add] using
    ratio_of_zero_edges G hd hn (neg_nonpos.mpr hlam) (by simpa using hden) hray S he

theorem expander_independent_set_bound_of_indep (hd : G.IsRegularOfDegree d)
    (hn : 0 < Fintype.card V) {lam : ℝ} (hlam : 0 ≤ lam) (hspec : BilinearBound G lam)
    (hden : 0 < (d : ℝ) + lam) (S : Finset V) (hS : IsIndepSet G S) :
    (S.card : ℝ) ≤ lam * Fintype.card V / ((d : ℝ) + lam) :=
  expander_independent_set_bound G hd hn hlam hspec hden S (edgeCount_eq_zero_of_indep G S hS)

theorem hoffman_ratio_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {lamMin : ℝ} (hlam : lamMin < 0) (hray : RayleighLowerBound G lamMin)
    (S : Finset V) (hS : IsIndepFinset G S) :
    (S.card : ℝ) ≤ -lamMin * Fintype.card V / ((d : ℝ) - lamMin) :=
  ratio_of_zero_edges G hd hn hlam.le (sub_pos.mpr (hlam.trans_le (Nat.cast_nonneg d)))
    hray S (edgeCount_eq_zero_of_indep G S hS)

def IsProperColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ u v, G.Adj u v → c u ≠ c v

theorem hoffman_chromatic_lower_bound (hd : G.IsRegularOfDegree d) (hn : 0 < Fintype.card V)
    {lamMin : ℝ} (hlam : lamMin < 0) (hray : RayleighLowerBound G lamMin)
    (k : ℕ) (c : V → Fin k) (hc : IsProperColoring G k c) :
    1 - (d : ℝ) / lamMin ≤ (k : ℝ) := by
  let fiber (i : Fin k) := univ.filter fun v ↦ c v = i
  have hsum : ∑ i, (fiber i).card = Fintype.card V := by
    simpa [fiber] using sum_card_fiberwise_eq_card_filter (univ : Finset V) univ c
  have h := Finset.sum_le_sum (s := (univ : Finset (Fin k))) fun i _ ↦
    hoffman_ratio_bound G hd hn hlam hray (fiber i) fun u hu v hv hadj ↦
      hc u v hadj ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  rw [← Nat.cast_sum, hsum, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn' : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hden : 0 < (d : ℝ) - lamMin := sub_pos.mpr (hlam.trans_le (Nat.cast_nonneg d))
  field_simp at h
  have hk : 1 - (k : ℝ) ≤ d / lamMin :=
    (le_div_iff_of_neg hlam).2 (by linarith only [h])
  linarith only [hk]

/- Complete graphs. The adjacency sum at a vertex omits only that vertex. -/

theorem complete_regular (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  intro i
  simp [SimpleGraph.degree, Finset.card_compl]

theorem complete_mulVec_orth {n : ℕ} (u : Fin n → ℝ) (hu : ∑ i, u i = 0) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ *ᵥ u = -u := by
  funext i
  rw [SimpleGraph.adjMatrix_mulVec_apply, SimpleGraph.neighborFinset_top]
  have h := Finset.sum_add_sum_compl ({i} : Finset (Fin n)) u
  rw [hu, Finset.sum_singleton] at h
  exact eq_neg_of_add_eq_zero_right h

theorem complete_rayleigh (n : ℕ) :
    RayleighLowerBound (⊤ : SimpleGraph (Fin n)) (-1) := by
  intro u hu
  rw [complete_mulVec_orth u hu, dotProduct_neg, neg_one_mul, sqNorm]

theorem hoffman_complete_indep {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n))
    (hS : IsIndepFinset (⊤ : SimpleGraph (Fin n)) S) : (S.card : ℝ) ≤ 1 := by
  have hn' : 0 < n := by omega
  have h := hoffman_ratio_bound _ (complete_regular n) (by simpa using hn') (by norm_num)
    (complete_rayleigh n) S hS
  simpa [Nat.cast_sub (by omega : 1 ≤ n), hn'.ne'] using h

theorem hoffman_complete_indep_nat {n : ℕ} (hn : 2 ≤ n) (S : Finset (Fin n))
    (hS : IsIndepFinset (⊤ : SimpleGraph (Fin n)) S) : S.card ≤ 1 := by
  exact_mod_cast hoffman_complete_indep hn S hS

theorem complete_indep_tight {n : ℕ} (hn : 2 ≤ n) :
    ∃ S : Finset (Fin n), IsIndepFinset (⊤ : SimpleGraph (Fin n)) S ∧ S.card = 1 := by
  let i : Fin n := ⟨0, by omega⟩
  exact ⟨{i}, by simp [IsIndepFinset], Finset.card_singleton i⟩

theorem hoffman_complete_chromatic {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (c : Fin n → Fin k)
    (hc : IsProperColoring (⊤ : SimpleGraph (Fin n)) k c) : (n : ℝ) ≤ k := by
  have h := hoffman_chromatic_lower_bound _ (complete_regular n)
    (by simpa using (by omega : 0 < n)) (by norm_num) (complete_rayleigh n) k c hc
  norm_num [Nat.cast_sub (by omega : 1 ≤ n)] at h
  linarith only [h]

theorem hoffman_complete_chromatic_nat {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (c : Fin n → Fin k)
    (hc : IsProperColoring (⊤ : SimpleGraph (Fin n)) k c) : n ≤ k := by
  exact_mod_cast hoffman_complete_chromatic hn k c hc

theorem complete_chromatic_tight (n : ℕ) :
    ∃ c : Fin n → Fin n, IsProperColoring (⊤ : SimpleGraph (Fin n)) n c :=
  ⟨id, fun _ _ h ↦ h.ne⟩

/- Balanced complete bipartite graphs. Every row sums over the opposite part. -/

def completeBipartite (m : ℕ) : SimpleGraph (Fin m ⊕ Fin m) :=
  completeBipartiteGraph (Fin m) (Fin m)

instance instDecidableRelCompleteBipartite (m : ℕ) : DecidableRel (completeBipartite m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)))

private theorem bipartite_mulVec {m : ℕ} (u : Fin m ⊕ Fin m → ℝ) (v : Fin m ⊕ Fin m) :
    ((completeBipartite m).adjMatrix ℝ *ᵥ u) v =
      Sum.elim (fun _ ↦ ∑ j, u (.inr j)) (fun _ ↦ ∑ i, u (.inl i)) v := by
  cases v <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, SimpleGraph.adjMatrix,
    completeBipartite, completeBipartiteGraph_adj]

theorem completeBipartite_regular (m : ℕ) : (completeBipartite m).IsRegularOfDegree m := by
  intro v
  have h := bipartite_mulVec (Function.const _ (1 : ℝ)) v
  rw [SimpleGraph.adjMatrix_mulVec_const_apply] at h
  cases v <;> simpa [Function.const_def] using h

theorem completeBipartite_rayleigh (m : ℕ) : RayleighLowerBound (completeBipartite m) (-(m : ℝ)) := by
  intro u hu
  let l (i : Fin m) := u (.inl i)
  let r (i : Fin m) := u (.inr i)
  have hsum : (∑ i, l i) + (∑ j, r j) = 0 := by simpa [l, r, Fintype.sum_sum_type] using hu
  have hright : ∑ j, r j = -(∑ i, l i) := by linarith only [hsum]
  have hcs (f : Fin m → ℝ) : (∑ i, f i) ^ 2 ≤ (m : ℝ) * ∑ i, (f i) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := f))
  have hleft := hcs l
  have hrightSq := hcs r
  rw [hright, neg_sq] at hrightSq
  simp only [sqNorm, dotProduct, Fintype.sum_sum_type, bipartite_mulVec, Sum.elim_inl,
    Sum.elim_inr, ← Finset.sum_mul]
  change -(m : ℝ) * ((∑ i, l i * l i) + ∑ i, r i * r i) ≤
    (∑ i, l i) * (∑ j, r j) + (∑ j, r j) * (∑ i, l i)
  rw [hright]
  simp only [← sq]
  linarith only [hleft, hrightSq]

theorem hoffman_completeBipartite_indep {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin m ⊕ Fin m))
    (hS : IsIndepFinset (completeBipartite m) S) : (S.card : ℝ) ≤ m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 < Fintype.card (Fin m ⊕ Fin m) := by simp; omega
  have h := hoffman_ratio_bound _ (completeBipartite_regular m) hn (neg_lt_zero.mpr hm')
    (completeBipartite_rayleigh m) S hS
  simp only [neg_neg, Fintype.card_sum, Fintype.card_fin, Nat.cast_add, sub_neg_eq_add] at h
  rwa [mul_div_cancel_right₀ _ (by positivity)] at h

theorem hoffman_completeBipartite_indep_nat {m : ℕ} (hm : 1 ≤ m) (S : Finset (Fin m ⊕ Fin m))
    (hS : IsIndepFinset (completeBipartite m) S) : S.card ≤ m := by
  exact_mod_cast hoffman_completeBipartite_indep hm S hS

theorem completeBipartite_indep_tight (m : ℕ) :
    ∃ S : Finset (Fin m ⊕ Fin m), IsIndepFinset (completeBipartite m) S ∧ S.card = m := by
  refine ⟨univ.map Function.Embedding.inl, ?_, by simp⟩
  intro u hu v hv
  obtain ⟨i, _, rfl⟩ := mem_map.mp hu
  obtain ⟨j, _, rfl⟩ := mem_map.mp hv
  simp [completeBipartite, completeBipartiteGraph_adj]

theorem hoffman_completeBipartite_chromatic {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (c : Fin m ⊕ Fin m → Fin k) (hc : IsProperColoring (completeBipartite m) k c) :
    (2 : ℝ) ≤ k := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn : 0 < Fintype.card (Fin m ⊕ Fin m) := by simp; omega
  have h := hoffman_chromatic_lower_bound _ (completeBipartite_regular m) hn (neg_lt_zero.mpr hm')
    (completeBipartite_rayleigh m) k c hc
  norm_num [div_neg, hm'.ne'] at h
  exact_mod_cast h

theorem hoffman_completeBipartite_chromatic_nat {m : ℕ} (hm : 1 ≤ m) (k : ℕ)
    (c : Fin m ⊕ Fin m → Fin k) (hc : IsProperColoring (completeBipartite m) k c) :
    2 ≤ k := by
  exact_mod_cast hoffman_completeBipartite_chromatic hm k c hc

theorem completeBipartite_chromatic_tight (m : ℕ) :
    ∃ c : Fin m ⊕ Fin m → Fin 2, IsProperColoring (completeBipartite m) 2 c := by
  refine ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), ?_⟩
  intro u v
  cases u <;> cases v <;> simp [completeBipartite, completeBipartiteGraph_adj]

end

end ExpanderMixingHoffman
