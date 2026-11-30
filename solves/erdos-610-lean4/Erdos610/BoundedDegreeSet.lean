import Erdos610.Basic

/-! # Extracting a large set with bounded induced degree -/

namespace Erdos610
open Finset

/-- Optimize twice the number of vertices times `t` minus twice the number of
induced edges, over subsets of `W`. In `W` each omitted vertex has at least
`t` neighbors in the maximizer and each included vertex has at most `t`. -/
theorem exists_set_of_bounded_induced_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) (t : ℕ) :
    ∃ S : Finset V, S ⊆ W ∧ (∀ v ∈ S, (S.filter (G.Adj v)).card ≤ t) ∧
      W.card * t ≤ S.card * (G.maxDegree + t) := by
  classical
  let w (S : Finset V) (v : V) : ℤ := ∑ u ∈ S, if G.Adj v u then 1 else 0
  let score (S : Finset V) : ℤ := 2 * t * S.card - ∑ v ∈ S, w S v
  have hw (S : Finset V) (v : V) : w S v = (S.filter (G.Adj v)).card := by
    simp [w]
  have step (S : Finset V) (x : V) (hx : x ∉ S) :
      score (insert x S) = score S + 2 * (t - w S x) := by
    have add (v : V) : w (insert x S) v = (if G.Adj x v then 1 else 0) + w S v := by
      simp only [w, sum_insert hx, SimpleGraph.adj_comm (G := G) v x]
    simp only [score, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, sum_insert hx,
      add, G.irrefl, if_false, zero_add, sum_add_distrib]
    change _ - (w S x + (w S x + _)) = _
    ring
  obtain ⟨S, hSW, hmax⟩ := W.powerset.exists_max_image score ⟨∅, empty_mem_powerset _⟩
  have subW := mem_powerset.mp hSW
  have upper (v : V) (hv : v ∈ S) : (S.filter (G.Adj v)).card ≤ t := by
    have h := step (S.erase v) v (by simp)
    rw [insert_erase hv] at h
    have he : w (S.erase v) v = w S v := by
      simpa [w] using (sum_erase_add (s := S) (fun u ↦ if G.Adj v u then (1 : ℤ) else 0) hv)
    rw [he, hw] at h
    have := hmax (S.erase v) (mem_powerset.mpr ((erase_subset _ _).trans subW))
    omega
  have lower (v : V) (hv : v ∈ W \ S) : t ≤ (S.filter (G.Adj v)).card := by
    have h := step S v (mem_sdiff.mp hv).2
    rw [hw] at h
    have := hmax (insert v S) (mem_powerset.mpr (insert_subset (mem_sdiff.mp hv).1 subW))
    omega
  refine ⟨S, subW, upper, ?_⟩
  have count : (W \ S).card * t ≤ S.card * G.maxDegree := calc
    _ = ∑ _v ∈ W \ S, t := by simp
    _ ≤ ∑ v ∈ W \ S, (S.filter (G.Adj v)).card := sum_le_sum lower
    _ = ∑ u ∈ S, ((W \ S).filter (G.Adj u)).card := by
      have card (U : Finset V) (v : V) :
          (U.filter (G.Adj v)).card = ∑ u ∈ U, if G.Adj v u then 1 else 0 := by simp
      simp_rw [card]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      simp only [SimpleGraph.adj_comm (G := G) v u]
    _ ≤ ∑ _u ∈ S, G.maxDegree := by
      apply sum_le_sum
      intro u _
      have sub : (W \ S).filter (G.Adj u) ⊆ G.neighborFinset u := by
        intro v hv
        exact (G.mem_neighborFinset ..).mpr (mem_filter.mp hv).2
      exact (card_le_card sub).trans ((G.card_neighborFinset_eq_degree u) ▸ G.degree_le_maxDegree u)
    _ = _ := by simp
  calc
    W.card * t = ((W \ S).card + S.card) * t := by rw [card_sdiff_add_card_eq_card subW]
    _ ≤ S.card * (G.maxDegree + t) := by
      rw [add_mul, mul_add]
      omega

/-- A nonempty clique in a set of induced maximum degree at most `t` has
at most `t + 1` vertices. -/
theorem card_clique_le_of_induced_degree {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] {S K : Finset V} {t : ℕ}
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ t)
    (hk : G.IsClique (K : Set V)) (hKS : K ⊆ S) (hne : K.Nonempty) :
    K.card ≤ t + 1 := by
  classical
  obtain ⟨v, hv⟩ := hne
  have sub : K.erase v ⊆ S.filter (G.Adj v) := by
    intro u hu
    obtain ⟨hne, hum⟩ := mem_erase.mp hu
    exact mem_filter.mpr ⟨hKS hum, hk hv hum hne.symm⟩
  have h := (card_le_card sub).trans (hdeg v (hKS hv))
  rw [card_erase_of_mem hv] at h
  omega

/-- In the low-degree range, maximal cliques larger than the logarithmic
threshold alone cannot obstruct the desired saving. -/
theorem exists_avoiding_of_half_no_small_cliques {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hd : (G.maxDegree : ℝ) ≤ Real.sqrt (n * Real.log n))
    (W : Finset (Fin n)) (hW : n ≤ 2 * W.card)
    (hlarge : ∀ K : Finset (Fin n), Maximal G.IsClique (K : Set (Fin n)) → 2 ≤ K.card → K ⊆ W →
      ⌈Real.log n⌉₊ + 1 < K.card) :
    ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧
      (1 / 4) * Real.sqrt (n * Real.log n) ≤ I.card := by
  classical
  let t := ⌈Real.log n⌉₊
  obtain ⟨S, hSW, hS, hcount⟩ := exists_set_of_bounded_induced_degree G W t
  refine ⟨S, ?_, ?_⟩
  · intro K hK hk hKS
    exact (hlarge K hK hk (hKS.trans hSW)).not_ge
      (card_clique_le_of_induced_degree G hS hK.prop hKS (card_pos.mp (by omega)))
  · have half : n * t ≤ 2 * (S.card * (G.maxDegree + t)) := calc
      _ ≤ (2 * W.card) * t := Nat.mul_le_mul_right _ hW
      _ = 2 * (W.card * t) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ hcount
    have hcnt : (n : ℝ) * t ≤ 2 * (S.card * ((G.maxDegree : ℝ) + t)) := by exact_mod_cast half
    let r := Real.sqrt (n * Real.log n)
    have hn' : (1 : ℝ) < n := by exact_mod_cast hn
    have hlog := Real.log_pos hn'
    have ht : Real.log n ≤ t := Nat.le_ceil _
    have htp : (0 : ℝ) < t := hlog.trans_le ht
    have hsq : r ^ 2 = n * Real.log n := Real.sq_sqrt (by positivity)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hrn : r ≤ n := by
      apply Real.sqrt_le_iff.mpr
      have := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hn')
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n)]⟩
    have hsum : r * ((G.maxDegree : ℝ) + t) ≤ 2 * n * t := by
      nlinarith [mul_le_mul_of_nonneg_left hd hr, mul_le_mul_of_nonneg_right hrn htp.le,
        mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)]
    change 1 / 4 * r ≤ S.card
    apply (mul_le_mul_iff_left₀ (show (0 : ℝ) < G.maxDegree + t by positivity)).mp
    nlinarith

end Erdos610
