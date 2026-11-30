import Erdos610.MaximalEdges
import Erdos610.Recoloring

/-! # Erdős 610: reductions for the clique transversal bound -/

namespace Erdos610
open Finset

private theorem transversal_of_avoiding {n : ℕ} (G : SimpleGraph (Fin n))
    {I : Finset (Fin n)} (hi : AvoidsMaximalCliques G I) {b : ℝ} (hb : b ≤ I.card) :
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧ (T.card : ℝ) ≤ n - b := by
  refine ⟨Iᶜ, (compl_transversal_iff G I).mpr hi, ?_⟩
  have hc : (Iᶜ.card : ℝ) + I.card = n := by
    exact_mod_cast (show Iᶜ.card + I.card = n by simp)
  linarith

/-- The requested saving holds at either end of the maximum-degree range. -/
theorem exists_transversal_of_degree {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {s : ℝ}
    (h : s ≤ G.maxDegree ∨ ((G.maxDegree : ℝ) + 1) * s ≤ n) :
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧ (T.card : ℝ) ≤ n - s := by
  have : NeZero n := ⟨by omega⟩
  rcases h with h | h
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    apply transversal_of_avoiding G (neighborhood_avoids G v)
    simpa only [G.card_neighborFinset_eq_degree, ← hv] using h
  · obtain ⟨I, hI, hi⟩ := independent_cover_bound G
    rw [Fintype.card_fin] at hi
    have hi' : (n : ℝ) ≤ (I.card : ℝ) * ((G.maxDegree : ℝ) + 1) := by exact_mod_cast hi
    apply transversal_of_avoiding G (independent_avoids G hI)
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < G.maxDegree + 1 by positivity)).mp
    exact (h.trans hi').trans_eq (mul_comm ..)

/-- It suffices to supply a large avoiding set for this restricted family.
The two inequalities express the failure of the neighborhood and covering bounds. -/
theorem transversalBound_of_middle_range {c : ℝ} (hc : 0 < c)
    (middle : ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let s := Real.sqrt (n * Real.log n) / 8
      ¬ G.CliqueFree 3 → (G.maxDegree : ℝ) < s → (n : ℝ) < (G.maxDegree + 1 : ℝ) * s →
        ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧
          c * Real.sqrt (n * Real.log n) ≤ I.card) : TransversalBound := by
  classical
  refine ⟨min c (1/8), lt_min hc (by norm_num), fun n hn G ↦ ?_⟩
  let r := Real.sqrt (n * Real.log n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have small : min c (1/8) * r ≤ r/8 := by
    simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right (min_le_right c (1/8)) hr
  have weaken {T : Finset (Fin n)} (h : (T.card : ℝ) ≤ n - r/8) :
      (T.card : ℝ) ≤ n - min c (1/8) * r := by linarith
  by_cases ht : G.CliqueFree 3
  · obtain ⟨T, hT, hb⟩ := exists_transversal_triangleFree hn G ht
    exact ⟨T, hT, weaken (by dsimp [r]; linarith)⟩
  by_cases hd : r/8 ≤ G.maxDegree ∨ ((G.maxDegree : ℝ) + 1) * (r/8) ≤ n
  · obtain ⟨T, hT, hb⟩ := exists_transversal_of_degree hn G hd
    exact ⟨T, hT, weaken hb⟩
  push Not at hd
  obtain ⟨I, hi, hb⟩ := middle n hn G ht hd.1 hd.2
  apply transversal_of_avoiding G hi
  exact (mul_le_mul_of_nonneg_right (min_le_left c (1/8)) hr).trans hb

/-- The middle-range hypothesis can be restricted further. In every set of
at least half the vertices there must be a maximal clique in each indicated
size interval. The two witnesses may coincide. -/
theorem transversalBound_of_middle_range_cliques {c : ℝ} (hc : 0 < c)
    (middle : ∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let s := Real.sqrt (n * Real.log n) / 8
      ¬ G.CliqueFree 3 → (G.maxDegree : ℝ) < s → (n : ℝ) < (G.maxDegree + 1 : ℝ) * s →
      (∀ W : Finset (Fin n), n ≤ 2 * W.card →
        (∃ K ⊆ W, Maximal G.IsClique (K : Set (Fin n)) ∧ 3 ≤ K.card ∧
          K.card ≤ 2^(2*(Nat.log 2 n / 8 + 1)) + 1) ∧
        (∃ K ⊆ W, Maximal G.IsClique (K : Set (Fin n)) ∧ 2 ≤ K.card ∧
          K.card ≤ ⌈Real.log n⌉₊ + 1)) →
      ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧
        c * Real.sqrt (n * Real.log n) ≤ I.card) : TransversalBound := by
  classical
  apply transversalBound_of_middle_range (lt_min hc (by norm_num : (0 : ℝ) < 1 / 864))
  intro n hn G _ s htri hd hns
  let r := Real.sqrt (n * Real.log n)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have useSet {b : ℝ} (hb : min c (1 / 864) ≤ b)
      (h : ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧ b * r ≤ I.card) :
      ∃ I : Finset (Fin n), AvoidsMaximalCliques G I ∧ min c (1 / 864) * r ≤ I.card := by
    obtain ⟨I, hi, hsz⟩ := h
    exact ⟨I, hi, (mul_le_mul_of_nonneg_right hb hr).trans hsz⟩
  have hd' : (G.maxDegree : ℝ) ≤ r := hd.le.trans (by change r / 8 ≤ r; linarith)
  by_cases h : ∀ W : Finset (Fin n), n ≤ 2 * W.card →
      ∃ K ⊆ W, Maximal G.IsClique (K : Set (Fin n)) ∧ 3 ≤ K.card ∧
        K.card ≤ 2^(2*(Nat.log 2 n / 8 + 1)) + 1
  · by_cases h' : ∀ W : Finset (Fin n), n ≤ 2 * W.card →
        ∃ K ⊆ W, Maximal G.IsClique (K : Set (Fin n)) ∧ 2 ≤ K.card ∧
          K.card ≤ ⌈Real.log n⌉₊ + 1
    · exact useSet (min_le_left ..) (middle n hn G htri hd hns fun W hw ↦ ⟨h W hw, h' W hw⟩)
    · push Not at h'
      obtain ⟨W, hw, hW⟩ := h'
      apply useSet ((min_le_right ..).trans (by norm_num : (1 / 864 : ℝ) ≤ 1 / 4))
      apply exists_avoiding_of_half_no_small_cliques hn G hd' W hw
      exact fun K hk hsize hsub ↦ hW K hsub hk hsize
  · push Not at h
    obtain ⟨W, hw, hW⟩ := h
    apply useSet (min_le_right ..)
    exact exists_avoiding_of_half_gap hn G hd' W hw fun K hk hsub hsize ↦ hW K hsub hk hsize

/-- In the intermediate range the logarithm of the degree controls the
logarithm of the order. This only needs the failure of the independent-set
cover estimate, with the factor eight used in the reduction above. -/
private theorem log_order_le_eight_log_degree {x d : ℝ} (hx : 1 < x) (hd : 2 ≤ d)
    (h : x < (d + 1) * (Real.sqrt (x * Real.log x) / 8)) :
    Real.log x ≤ 8 * Real.log d := by
  have hpos : 0 < x := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  have hs := Real.sq_sqrt hpos.le
  have hr := Real.sq_sqrt (mul_nonneg hpos.le hl.le)
  have hspos := Real.sqrt_pos.mpr hpos
  have hlog : Real.log x ≤ 2 * Real.sqrt x := by
    have ha := Real.log_le_sub_one_of_pos hspos
    rw [Real.log_sqrt hpos.le] at ha
    linarith
  have hsquare : (8*x)^2 ≤ ((d+1) * Real.sqrt (x * Real.log x))^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  rw [mul_pow, mul_pow, hr] at hsquare
  have hcoef : 64 * x ≤ (d+1)^2 * Real.log x := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hsquare]
  have hsmall : Real.sqrt x ≤ (d+1)^2 := by
    apply (mul_le_mul_iff_right₀ hspos).mp
    nlinarith [mul_le_mul_of_nonneg_left hlog (sq_nonneg (d+1))]
  have hd2 : d + 1 ≤ d^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ d-2) (by linarith : 0 ≤ d)]
  have hupper : Real.sqrt x ≤ d^4 := hsmall.trans (by
    calc
      (d+1)^2 ≤ (d^2)^2 := pow_le_pow_left₀ (by linarith) hd2 _
      _ = d^4 := by ring)
  have hpow : x ≤ d^8 := by
    calc
      x = (Real.sqrt x)^2 := hs.symm
      _ ≤ (d^4)^2 := pow_le_pow_left₀ hspos.le hupper _
      _ = d^8 := by ring
  simpa using Real.log_le_log hpos hpow

/-- The eventual maximum-degree estimate of JMRS Theorem 1, at any fixed
positive constant, already suffices for the transversal theorem. -/
theorem transversalBound_of_degree_coloring {C : ℝ} (hC : 0 < C) {D : ℕ}
    (color : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], D ≤ G.maxDegree →
      ∃ k : ℕ, (k : ℝ) ≤ C * G.maxDegree / Real.log G.maxDegree ∧
        ∃ f : Fin n → Fin k, IsCliqueColoring G f) : TransversalBound := by
  classical
  let M : ℝ := max (8*C) (D+3)
  have h8 : 8*C ≤ M := le_max_left ..
  have hD : (D : ℝ)+3 ≤ M := le_max_right ..
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 8*C) h8
  apply transversalBound_of_middle_range (inv_pos.mpr hM)
  intro n hn G _ s _ hd hns
  let r := Real.sqrt (n * Real.log n)
  let d : ℝ := G.maxDegree
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hn'
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos (by positivity) hlog)
  have hr2 : r^2 = n * Real.log n := Real.sq_sqrt (by positivity)
  change d < r/8 at hd
  change (n : ℝ) < (d+1)*(r/8) at hns
  by_cases hlarge : max D 2 ≤ G.maxDegree
  · have htwo : 2 ≤ d := by dsimp [d]; exact_mod_cast (le_max_right D 2).trans hlarge
    have hl := log_order_le_eight_log_degree hn' htwo hns
    have hld : 0 < Real.log d := Real.log_pos (by linarith)
    obtain ⟨k, hk, f, hf⟩ := color n G ((le_max_left D 2).trans hlarge)
    obtain ⟨I, hi, hsize⟩ := exists_large_color_class (by omega) G f hf
    have hk' := (le_div_iff₀ hld).mp hk
    have hprod : (k : ℝ) * r ≤ (8*C) * n := by
      apply (mul_le_mul_iff_right₀ hld).mp
      calc
        _ = ((k : ℝ) * Real.log d) * r := by ring
        _ ≤ (C*d)*r := mul_le_mul_of_nonneg_right hk' hr.le
        _ ≤ C*(r^2) := by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC.le) hr.le
        _ ≤ _ := by
          rw [hr2]
          nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ C*(n : ℝ) by positivity)]
    have hkp : 0 < k := Nat.zero_lt_of_lt (f ⟨0, by omega⟩).isLt
    refine ⟨I, hi, le_trans ?_ hsize⟩
    change M⁻¹*r ≤ (n : ℝ)/k
    apply (le_div_iff₀ (by exact_mod_cast hkp)).mpr
    rw [mul_assoc, ← div_eq_inv_mul]
    apply (div_le_iff₀ hM).mpr
    nlinarith [mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg n)]
  · obtain ⟨I, hI, hcount⟩ := independent_cover_bound G
    rw [Fintype.card_fin] at hcount
    have hcount' : (n : ℝ) ≤ I.card * (d+1) := by dsimp [d]; exact_mod_cast hcount
    have hdeg : G.maxDegree + 1 ≤ D+3 := by omega
    have hdeg' : d + 1 ≤ M := le_trans (by dsimp [d]; exact_mod_cast hdeg) hD
    have hrn : r ≤ n := by
      apply Real.sqrt_le_iff.mpr
      have hln := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n)
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg n)]⟩
    refine ⟨I, independent_avoids G hI, ?_⟩
    change M⁻¹*r ≤ I.card
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hM).mpr ((hrn.trans hcount').trans
      (mul_le_mul_of_nonneg_left hdeg' (Nat.cast_nonneg _)))

#print axioms RecolorsAt.preserves
#print axioms RecolorExample.old_assignment_outside_lists
#print axioms RecolorExample.missing_log_index
#print axioms transversalBound_of_degree_coloring
#print axioms cliqueTransversalNumber_le_iff
#print axioms transversal_iff_of_no_isolated
#print axioms exists_transversal_sqrt
#print axioms triangleFree_occupancy
#print axioms exists_transversal_triangleFree
#print axioms exists_transversal_of_degree
#print axioms transversalBound_of_middle_range
#print axioms exists_avoiding_of_half
#print axioms exists_avoiding_of_clique_size_gap
#print axioms exists_avoiding_of_half_gap
#print axioms exists_set_of_bounded_induced_degree
#print axioms exists_avoiding_of_half_no_small_cliques
#print axioms transversalBound_of_middle_range_cliques
#print axioms transversalBound_of_cliqueColoringBound
#print axioms transversalBound_of_eventual_coloring

end Erdos610
