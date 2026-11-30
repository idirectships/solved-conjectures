import Erdos610.TriangleFree
import Erdos610.BoundedDegreeSet

/-! # Separating the two-vertex maximal cliques from the larger ones -/

namespace Erdos610
open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- Two vertices form a maximal edge exactly when they are adjacent and have no
common neighbor in the ambient graph. -/
def maximalEdgeGraph : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ∃ w, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun ⟨w, hw, hw'⟩ ↦ h.2 ⟨w, hw', hw⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

/-- Within a candidate set we only have to forbid the ambient maximal edges.
Their graph is triangle-free even when the candidate set induces many triangles. -/
theorem restricted_maximalEdges_triangleFree (S : Finset V) :
    ((maximalEdgeGraph G).induce (S : Set V)).CliqueFree 3 := by
  classical
  intro K hK
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hK
  exact hab.2 ⟨c.val, hac.1, hbc.1⟩

private theorem lift_independent_maximalEdges (S : Finset V)
    (hs : ∀ K : Finset V, Maximal G.IsClique (K : Set V) → 3 ≤ K.card → ¬ K ⊆ S)
    (J : Finset {v // v ∈ (S : Set V)})
    (hj : ((maximalEdgeGraph G).induce (S : Set V)).IsIndepSet (J : Set _)) :
    ∃ I : Finset V, I ⊆ S ∧ AvoidsMaximalCliques G I ∧ I.card = J.card := by
  classical
  let e := Function.Embedding.subtype (fun v ↦ v ∈ (S : Set V))
  let I := J.map e
  have hsub : I ⊆ S := fun _ hx ↦ J.property_of_mem_map_subtype hx
  refine ⟨I, hsub, ?_, by simp [I]⟩
  intro K hK hk hKI
  have hKS := hKI.trans hsub
  have hk2 : K.card = 2 := by
    have : ¬ 3 ≤ K.card := fun h ↦ hs K hK h hKS
    omega
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hk2
  have hu : u ∈ I := hKI (by simp)
  have hv : v ∈ I := hKI (by simp)
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
  apply hj ha hb (fun h ↦ huv (congrArg e h))
  change (maximalEdgeGraph G).Adj (e a) (e b)
  refine ⟨hK.prop (by simp) (by simp) huv, ?_⟩
  rintro ⟨w, haw, hbw⟩
  have hext := hK.prop.insert (a := w) (by
    intro x hx _
    rcases (show x = e a ∨ x = e b by simpa using hx) with rfl | rfl
    · exact haw.symm
    · exact hbw.symm)
  have hw := hK.le_of_ge hext (Set.subset_insert _ _) (Set.mem_insert _ _)
  rcases (show w = e a ∨ w = e b by simpa using hw) with h | h
  · exact haw.ne h.symm
  · exact hbw.ne h.symm

/-- From any set containing no maximal clique of size at least three, extract a
set avoiding every nontrivial maximal clique, using the triangle-free bound. -/
theorem exists_avoiding_of_no_large_maximal_clique (S : Finset V) (hm : 2 ≤ S.card)
    (hs : ∀ K : Finset V, Maximal G.IsClique (K : Set V) → 3 ≤ K.card → ¬ K ⊆ S) :
    ∃ I : Finset V, I ⊆ S ∧ AvoidsMaximalCliques G I ∧
      Real.sqrt (S.card * Real.log S.card) ≤ 8 * I.card := by
  classical
  let H := (maximalEdgeGraph G).induce (S : Set V)
  have hcard : Fintype.card {v // v ∈ (S : Set V)} = S.card := Fintype.card_coe _
  obtain ⟨J, hj, hjcard⟩ := exists_independent_triangleFree H
    (restricted_maximalEdges_triangleFree G S) (hcard ▸ hm)
  obtain ⟨I, hIS, hi, he⟩ := lift_independent_maximalEdges G S hs J hj
  exact ⟨I, hIS, hi, by simpa only [he, hcard] using hjcard⟩

/-- A set of at least half the vertices containing no maximal clique of size
three or larger suffices for a uniform logarithmic saving. -/
theorem exists_avoiding_of_half {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hm : n ≤ 2 * S.card)
    (hs : ∀ K : Finset (Fin n), Maximal G.IsClique (K : Set (Fin n)) →
      3 ≤ K.card → ¬ K ⊆ S) :
    ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧
      (1 / 16) * Real.sqrt (n * Real.log n) ≤ I.card := by
  by_cases hn4 : n < 4
  · let v : Fin n := ⟨0, by omega⟩
    refine ⟨{v}, independent_avoids G (by simp), ?_⟩
    have hn' : (n : ℝ) ≤ 3 := by exact_mod_cast (show n ≤ 3 by omega)
    have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsq : Real.sqrt (n * Real.log n) ≤ n := Real.sqrt_le_iff.mpr
      ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]⟩
    simp only [card_singleton, Nat.cast_one]
    linarith
  obtain ⟨I, _, hi, hsize⟩ := exists_avoiding_of_no_large_maximal_clique G S (by omega) hs
  have hm' : (n : ℝ) ≤ 2 * S.card := by exact_mod_cast hm
  have htwo : (2 : ℝ) ≤ S.card := by exact_mod_cast (show 2 ≤ S.card by omega)
  have hsq : (n : ℝ) ≤ (S.card : ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (Nat.cast_nonneg S.card)]
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hsq
  rw [Real.log_pow] at hlog
  have hnlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hprod := mul_le_mul hm' hlog hnlog (by positivity)
  have hroot := Real.sqrt_le_sqrt hprod
  rw [show 2 * (S.card : ℝ) * (↑(2 : ℕ) * Real.log S.card) =
      2^2 * (S.card * Real.log S.card) by push_cast; ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2^2), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hroot
  exact ⟨I, hi, by linarith⟩

/-- Thin the candidate set to degree at most `2^(2*k)` and then apply
triangle-free occupancy to its ambient maximal edges. -/
theorem exists_avoiding_of_clique_size_gap [Fintype V] [DecidableRel G.Adj]
    (W : Finset V) (k : ℕ)
    (hgap : ∀ K : Finset V, Maximal G.IsClique (K : Set V) → K ⊆ W → 3 ≤ K.card →
      2^(2*k) + 1 < K.card) :
    ∃ I : Finset V, I ⊆ W ∧ AvoidsMaximalCliques G I ∧
      W.card * k ≤ 6 * I.card * (G.maxDegree + 2^(2*k)) := by
  classical
  let t := 2^(2*k)
  obtain ⟨S, hSW, hdeg, hcnt⟩ := exists_set_of_bounded_induced_degree G W t
  have hs (K : Finset V) (hk : Maximal G.IsClique (K : Set V)) (h3 : 3 ≤ K.card)
      (hKS : K ⊆ S) : False := by
    exact (hgap K hk (hKS.trans hSW) h3).not_ge
      (card_clique_le_of_induced_degree G hdeg hk.prop hKS (card_pos.mp (by omega)))
  let H := (maximalEdgeGraph G).induce (S : Set V)
  have hD : H.maxDegree ≤ t := by
    apply H.maxDegree_le_of_forall_degree_le
    intro v
    let e := Function.Embedding.subtype (fun x ↦ x ∈ (S : Set V))
    have sub : (H.neighborFinset v).map e ⊆ S.filter (G.Adj v.val) := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      exact mem_filter.mpr ⟨u.property, ((H.mem_neighborFinset ..).mp hu).1⟩
    simpa only [card_map, H.card_neighborFinset_eq_degree] using
      (card_le_card sub).trans (hdeg _ v.property)
  have hocc := triangleFree_occupancy H (restricted_maximalEdges_triangleFree G S) k
  have hcard : Fintype.card {v // v ∈ (S : Set V)} = S.card := Fintype.card_coe _
  rw [hcard] at hocc
  have hk : k ≤ 2^k := Nat.lt_two_pow_self.le
  have hp : 1 ≤ 2^k := Nat.one_le_two_pow
  have ht : 2^k * 2^k = t := by dsimp [t]; rw [two_mul, pow_add]
  have hcoeff : k * (1 + 2^k) + 4 * H.maxDegree ≤ 6*t := by
    nlinarith [Nat.mul_le_mul_right (1 + 2^k) hk]
  obtain ⟨J, hJ⟩ := H.exists_isNIndepSet_indepNum
  obtain ⟨I, hIS, hi, he⟩ := lift_independent_maximalEdges G S hs J hJ.isIndepSet
  refine ⟨I, hIS.trans hSW, hi, ?_⟩
  have hsize : S.card * k ≤ 6 * I.card * t := by
    rw [he, hJ.card_eq]
    exact (hocc.trans (Nat.mul_le_mul_left _ hcoeff)).trans_eq (by ring)
  apply Nat.le_of_mul_le_mul_right (c := t) _ (by dsimp [t]; positivity)
  calc
    _ = (W.card * t) * k := by ring
    _ ≤ (S.card * (G.maxDegree + t)) * k := Nat.mul_le_mul_right k hcnt
    _ = S.card * k * (G.maxDegree + t) := by ring
    _ ≤ (6 * I.card * t) * (G.maxDegree + t) := Nat.mul_le_mul_right _ hsize
    _ = _ := by ring

/-- In the middle degree range, a half-set may contain both maximal edges
and very large maximal cliques. Only the interval between them matters. -/
theorem exists_avoiding_of_half_gap {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hd : (G.maxDegree : ℝ) ≤ Real.sqrt (n * Real.log n))
    (W : Finset (Fin n)) (hw : n ≤ 2 * W.card)
    (hgap : ∀ K : Finset (Fin n), Maximal G.IsClique (K : Set (Fin n)) → K ⊆ W → 3 ≤ K.card →
      2^(2*(Nat.log 2 n / 8 + 1)) + 1 < K.card) :
    ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧
      (1 / 864) * Real.sqrt (n * Real.log n) ≤ I.card := by
  let j := Nat.log 2 n / 8
  let k := j + 1
  let t := 2^(2*k)
  let r := Real.sqrt (n * Real.log n)
  obtain ⟨I, _, hi, hcnt⟩ := exists_avoiding_of_clique_size_gap G W k hgap
  have hcount : n * k ≤ 12 * I.card * (G.maxDegree + t) := calc
    _ ≤ 2 * (W.card * k) := (Nat.mul_le_mul_right k hw).trans_eq (by ring)
    _ ≤ 2 * (6 * I.card * (G.maxDegree + t)) := Nat.mul_le_mul_left 2 hcnt
    _ = _ := by ring
  have ht2 : t^2 ≤ 16*n := calc
    t^2 = 2^(4*k) := by dsimp [t]; rw [← pow_mul]; congr 1; omega
    _ = 16 * 2^(4*j) := by rw [show 4*k = 4 + 4*j by dsimp [k]; omega, pow_add]; norm_num
    _ ≤ _ := Nat.mul_le_mul_left 16 ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 4*j ≤ Nat.log 2 n by dsimp [j]; omega)).trans (Nat.pow_log_le_self 2 (by omega)))
  have hpow : n ≤ 2^(8*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by dsimp [k,j]; omega))
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : (1/2 : ℝ) ≤ Real.log n := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2]
  have hlog : Real.log n ≤ 8*k := by
    have hh : (n : ℝ) ≤ 2^(8*k) := by exact_mod_cast hpow
    have hp := Real.log_le_log (by positivity) hh
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hp
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ 8*(k : ℝ))]
  have hr2 : r^2 = n * Real.log n := Real.sq_sqrt (by positivity)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by positivity) (by linarith))
  have ht : (t : ℝ) ≤ 8*r := by
    apply le_of_sq_le_sq _ (by positivity)
    have ht' : (t : ℝ)^2 ≤ 16*n := by exact_mod_cast ht2
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg n)]
  have hcnt' : (n : ℝ)*k ≤ 12*I.card*((G.maxDegree : ℝ)+t) := by exact_mod_cast hcount
  have hD : (G.maxDegree : ℝ) + t ≤ 9*r := by change (G.maxDegree : ℝ) ≤ r at hd; linarith
  refine ⟨I, hi, ?_⟩
  change 1/864 * r ≤ I.card
  apply (mul_le_mul_iff_left₀ hr).mp
  nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hD (by positivity : 0 ≤ 12*(I.card : ℝ))]

end Erdos610
