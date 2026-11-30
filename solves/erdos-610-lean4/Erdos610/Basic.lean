import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Clique transversals of finite graphs -/

namespace Erdos610

open Finset
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The cliques to be hit are inclusion-maximal and have at least two vertices. -/
def IsCliqueTransversal (T : Finset V) : Prop :=
  ∀ K : Finset V, Maximal G.IsClique (K : Set V) → 2 ≤ K.card → ∃ v ∈ K, v ∈ T

private theorem exists_transversal_card :
    ∃ m : ℕ, ∃ T : Finset V, IsCliqueTransversal G T ∧ T.card = m := by
  refine ⟨_, univ, fun K _ hk ↦ ?_, rfl⟩
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < K.card by omega)
  exact ⟨v, hv, mem_univ _⟩

/-- The clique transversal number τ(G), the minimum cardinality of a transversal. -/
noncomputable def cliqueTransversalNumber : ℕ := by
  classical
  exact Nat.find (exists_transversal_card G)

theorem cliqueTransversalNumber_le_iff (b : ℝ) :
    (cliqueTransversalNumber G : ℝ) ≤ b ↔
      ∃ T : Finset V, IsCliqueTransversal G T ∧ (T.card : ℝ) ≤ b := by
  classical
  constructor
  · intro h
    obtain ⟨T, ht, hc⟩ := Nat.find_spec (exists_transversal_card G)
    exact ⟨T, ht, hc ▸ h⟩
  · rintro ⟨T, ht, hb⟩
    have hm : cliqueTransversalNumber G ≤ T.card := Nat.find_min' _ ⟨T, ht, rfl⟩
    exact (Nat.cast_le.mpr hm).trans hb

omit [Fintype V] in
/-- With no isolated vertices, every maximal clique of a nonempty graph must be hit. -/
theorem transversal_iff_of_no_isolated [Nonempty V] (hn : ∀ v, ¬G.IsIsolated v) (T : Finset V) :
    IsCliqueTransversal G T ↔
      ∀ K : Finset V, Maximal G.IsClique (K : Set V) → ∃ v ∈ K, v ∈ T := by
  classical
  refine ⟨fun ht K hm ↦ ht K hm ?_, fun h K hm _ ↦ h K hm⟩
  by_contra! h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show K.card ≤ 1 by omega) with h0 | h1
  · obtain rfl := card_eq_zero.mp h0
    let v : V := Classical.arbitrary V
    have hsub := hm.le_of_ge (SimpleGraph.isClique_singleton (G := G) v) (by simp)
    exact Finset.notMem_empty v (hsub (Set.mem_singleton v))
  · obtain ⟨v, rfl⟩ := card_eq_one.mp h1
    obtain ⟨u, hu⟩ := G.exists_adj_iff_not_isIsolated.mpr (hn v)
    have hcl : G.IsClique {u, v} := SimpleGraph.isClique_pair.mpr (fun _ ↦ hu.symm)
    have hsub := hm.le_of_ge hcl (by simp)
    have he : u ∈ ({v} : Finset V) := hsub (Set.mem_insert _ _)
    exact hu.ne (mem_singleton.mp he).symm

/-- A set that can be omitted from a transversal. -/
def AvoidsMaximalCliques (I : Finset V) : Prop :=
  ∀ K : Finset V, Maximal G.IsClique (K : Set V) → 2 ≤ K.card → ¬ K ⊆ I

theorem compl_transversal_iff [DecidableEq V] (I : Finset V) :
    IsCliqueTransversal G Iᶜ ↔ AvoidsMaximalCliques G I := by
  classical
  simp only [IsCliqueTransversal, AvoidsMaximalCliques, mem_compl, Finset.subset_iff]
  push Not
  rfl

/-- Every clique in an open neighborhood extends by the central vertex. -/
theorem neighborhood_avoids [DecidableRel G.Adj] (v : V) :
    AvoidsMaximalCliques G (G.neighborFinset v) := by
  intro K hK _ hsub
  have adj (w : V) (hw : w ∈ K) : G.Adj v w := (G.mem_neighborFinset _ _).mp (hsub hw)
  have hins := hK.prop.insert (a := v) (fun w hw _ ↦ adj w hw)
  have hv : v ∈ K := hK.le_of_ge hins (Set.subset_insert _ _) (Set.mem_insert _ _)
  exact G.loopless.irrefl v (adj v hv)

omit [Fintype V] in
theorem independent_avoids {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    AvoidsMaximalCliques G I := by
  intro K hK hsize hsub
  obtain ⟨v, hv, w, hw, hne⟩ := Finset.one_lt_card.mp hsize
  exact hI (hsub hv) (hsub hw) hne (hK.prop hv hw hne)

/-- Closed neighborhoods of a maximal independent set cover the graph. -/
theorem independent_cover_bound [DecidableRel G.Adj] :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      Fintype.card V ≤ I.card * (G.maxDegree + 1) := by
  classical
  obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
  refine ⟨I, hI.isIndepSet, ?_⟩
  let B (v : V) := insert v (G.neighborFinset v)
  have cover : univ ⊆ I.biUnion B := by
    intro w _
    by_contra hw
    have h : ∀ v ∈ I, w ∉ B v := fun v hv hmem ↦ hw (mem_biUnion.mpr ⟨v, hv, hmem⟩)
    have hwI : w ∉ I := fun hin ↦ h w hin (mem_insert_self ..)
    have hext : G.IsIndepSet (↑(insert w I) : Set V) := by
      rw [coe_insert, ← SimpleGraph.isClique_compl]
      apply ((G.isClique_compl).mpr hI.isIndepSet).insert
      intro v hv hne
      exact ⟨hne, fun ha ↦ h v hv (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ha.symm))⟩
    have := hI.maximum _ hext
    simp [hwI] at this
  calc
    Fintype.card V = (univ : Finset V).card := card_univ.symm
    _ ≤ (I.biUnion B).card := card_le_card cover
    _ ≤ ∑ v ∈ I, (B v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ I, (G.maxDegree + 1) := by
      apply sum_le_sum
      intro v _
      exact (card_insert_le ..).trans (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
    _ = _ := by simp

/-- A bound in terms of the two competing sizes, degree and independence. -/
theorem exists_avoiding_product_bound [Nonempty V] :
    ∃ I : Finset V, AvoidsMaximalCliques G I ∧ Fintype.card V ≤ I.card * (I.card + 1) := by
  classical
  obtain ⟨S, hs, hcover⟩ := independent_cover_bound G
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  by_cases h : G.maxDegree ≤ S.card
  · exact ⟨S, independent_avoids G hs, hcover.trans (Nat.mul_le_mul_left _ (by omega))⟩
  · refine ⟨_, neighborhood_avoids G v, hcover.trans ?_⟩
    rw [G.card_neighborFinset_eq_degree, ← hv]
    exact Nat.mul_le_mul_right _ (by omega)

/-- A uniform square-root saving, including the linear term in the quadratic formula. -/
theorem exists_transversal_sqrt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧
      (T.card : ℝ) ≤ n - (Real.sqrt (4 * n + 1) - 1) / 2 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨I, hI, h⟩ := exists_avoiding_product_bound G
  rw [Fintype.card_fin] at h
  have h' : (n : ℝ) ≤ I.card * ((I.card : ℝ) + 1) := by exact_mod_cast h
  have hs : Real.sqrt (4 * n + 1) ≤ 2 * I.card + 1 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  refine ⟨Iᶜ, (compl_transversal_iff G I).mpr hI, ?_⟩
  have hc : (Iᶜ.card : ℝ) + I.card = n := by
    exact_mod_cast (show Iᶜ.card + I.card = n by simp)
  linarith

/-- No nontrivial maximal clique is monochromatic. -/
def IsCliqueColoring {k : ℕ} (f : V → Fin k) : Prop :=
  ∀ K : Finset V, Maximal G.IsClique (K : Set V) → 2 ≤ K.card →
    ∃ v ∈ K, ∃ w ∈ K, f v ≠ f w

theorem exists_large_color_class {n k : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n))
    (f : Fin n → Fin k) (hf : IsCliqueColoring G f) :
    ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧ (n : ℝ) / k ≤ I.card := by
  have : Nonempty (Fin k) := ⟨f ⟨0, hn⟩⟩
  have hk : 0 < k := Nat.zero_lt_of_lt (f ⟨0, hn⟩).isLt
  obtain ⟨i, hi⟩ := Fintype.exists_le_sum_fiber_of_nsmul_le_sum
    (w := fun _ : Fin n ↦ (1 : ℝ)) (f := f) (b := (n : ℝ) / k) (by
      simp [nsmul_eq_mul, mul_div_assoc', show (k : ℝ) ≠ 0 by positivity])
  refine ⟨univ.filter (fun v ↦ f v = i), ?_, by simpa using hi⟩
  intro K hK hcard hsub
  obtain ⟨v, hv, w, hw, hne⟩ := hf K hK hcard
  exact hne ((mem_filter.mp (hsub hv)).2.trans (mem_filter.mp (hsub hw)).2.symm)

/-- The quantitative claim of Erdős problem 610. -/
def TransversalBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧
      (T.card : ℝ) ≤ n - c * Real.sqrt (n * Real.log n)

/-- The finite-order clique coloring estimate, stated with a uniform constant. -/
def CliqueColoringBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ G : SimpleGraph (Fin n),
    ∃ k : ℕ, (k : ℝ) ≤ C * Real.sqrt (n / Real.log n) ∧
      ∃ f : Fin n → Fin k, IsCliqueColoring G f

theorem transversalBound_of_cliqueColoringBound (h : CliqueColoringBound) : TransversalBound := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C⁻¹, inv_pos.mpr hC, fun n hn G ↦ ?_⟩
  obtain ⟨k, hk, f, hf⟩ := h n hn G
  obtain ⟨I, hI, hsize⟩ := exists_large_color_class (by omega) G f hf
  have hkpos : 0 < k := Nat.zero_lt_of_lt (f ⟨0, by omega⟩).isLt
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  have hid : Real.sqrt (n * Real.log n) * Real.sqrt (n / Real.log n) = n := by
    rw [← Real.sqrt_mul (by positivity)]
    convert Real.sqrt_sq (by positivity : (0 : ℝ) ≤ n) using 2
    field_simp
  have hs : C⁻¹ * Real.sqrt (n * Real.log n) ≤ (n : ℝ) / k := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (C⁻¹ * Real.sqrt (n * Real.log n)) * (C * Real.sqrt (n / Real.log n)) := by gcongr
      _ = n := by rw [mul_mul_mul_comm, inv_mul_cancel₀ hC.ne', one_mul, hid]
  refine ⟨Iᶜ, (compl_transversal_iff G I).mpr hI, ?_⟩
  have hc : (Iᶜ.card : ℝ) + I.card = n := by
    exact_mod_cast (show Iᶜ.card + I.card = n by simp)
  linarith

/-- The published asymptotic form suffices. For the finite prefix, give each vertex
its own color and enlarge the absolute constant. -/
theorem transversalBound_of_eventual_coloring {C : ℝ} (hC : 0 < C) {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → 2 ≤ n → ∀ G : SimpleGraph (Fin n),
      ∃ k : ℕ, (k : ℝ) ≤ C * Real.sqrt (n / Real.log n) ∧
        ∃ f : Fin n → Fin k, IsCliqueColoring G f) : TransversalBound := by
  apply transversalBound_of_cliqueColoringBound
  refine ⟨max C N, lt_of_lt_of_le hC (le_max_left ..), fun n hn G ↦ ?_⟩
  by_cases hN : N ≤ n
  · obtain ⟨k, hk, hf⟩ := h n hN hn G
    exact ⟨k, hk.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.sqrt_nonneg _)), hf⟩
  · have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hl := Real.log_pos hn'
    have hr : 1 ≤ Real.sqrt (n / Real.log n) := by
      apply Real.one_le_sqrt.mpr
      apply (le_div_iff₀ hl).mpr
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)]
    refine ⟨n, ?_, id, fun K _ hsize ↦ Finset.one_lt_card.mp hsize⟩
    calc
      (n : ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
      _ ≤ max C N := le_max_right ..
      _ ≤ _ := le_mul_of_one_le_right (le_trans hC.le (le_max_left ..)) hr

end Erdos610
