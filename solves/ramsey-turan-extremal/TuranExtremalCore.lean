import Mathlib

/-!
# Extremal edge counts and triangle supersaturation

The Turán bound follows by induction on the forbidden clique size inside a
maximum-degree neighborhood. Balanced complete multipartite graphs attain the
bound when the part sizes agree. For triangles, counting common neighbors at
the ends of oriented edges gives Goodman's supersaturation inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace TuranExtremalCore

open Finset SimpleGraph

/-! ## Turán's inequality -/

section Turan

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Each edge outside the induced subgraph has an endpoint in the complement. -/
private lemma edges_le_induced_add (s : Finset V) :
    G.edgeFinset.card ≤ (G.induce (s : Set V)).edgeFinset.card + sᶜ.card * G.maxDegree := by
  classical
  have cover : {e ∈ G.edgeFinset | ¬ e.toFinset ⊆ s} ⊆
      sᶜ.biUnion (fun v ↦ G.incidenceFinset v) := by
    intro e he
    obtain ⟨he, h⟩ := mem_filter.mp he
    obtain ⟨v, hve, hvs⟩ := not_subset.mp h
    exact mem_biUnion.mpr ⟨v, mem_compl.mpr hvs, (G.mem_incidenceFinset).mpr
      ⟨mem_edgeFinset.mp he, Sym2.mem_toFinset.mp hve⟩⟩
  have bound := calc
    #{e ∈ G.edgeFinset | ¬ e.toFinset ⊆ s} ≤ #(sᶜ.biUnion (fun v ↦ G.incidenceFinset v)) :=
      card_le_card cover
    _ ≤ ∑ v ∈ sᶜ, (G.incidenceFinset v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ sᶜ, G.maxDegree := sum_le_sum fun v _ ↦ by
      rw [G.card_incidenceFinset_eq_degree]
      exact G.degree_le_maxDegree v
    _ = sᶜ.card * G.maxDegree := by simp
  rw [← G.card_filter_edgeFinset_toFinset_subset s,
    ← card_filter_add_card_filter_not (s := G.edgeFinset) (fun e ↦ e.toFinset ⊆ s)]
  exact Nat.add_le_add_left bound _

/-- Completing the square in the maximum degree gives the induction step. -/
private lemma turan_step {r n d e f : ℕ} (hr : 0 < r) (hd : d ≤ n)
    (he : e ≤ f + (n - d) * d) (hf : 2 * r * f ≤ (r - 1) * d ^ 2) :
    2 * (r + 1) * e ≤ r * n ^ 2 := by
  zify [hd, hr] at he hf ⊢
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  apply (mul_le_mul_iff_right₀ hr').mp
  nlinarith only [mul_le_mul_of_nonneg_left he
      (show (0 : ℤ) ≤ 2 * r * (r + 1) by positivity),
    mul_le_mul_of_nonneg_left hf (show (0 : ℤ) ≤ r + 1 by positivity),
    sq_nonneg (((r : ℤ) + 1) * d - r * n)]

private theorem turan_bound_finite (r : ℕ) (hr : 0 < r) (h : G.CliqueFree (r + 1)) :
    2 * r * G.edgeFinset.card ≤ (r - 1) * (Fintype.card V) ^ 2 := by
  classical
  induction r generalizing V with
  | zero => omega
  | succ r ih =>
    rcases r.eq_zero_or_pos with rfl | hr
    · obtain rfl := cliqueFree_two.mp h
      simp
    · cases isEmpty_or_nonempty V with
      | inl _ => simp [Subsingleton.elim G ⊥]
      | inr _ =>
        obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
        let s := G.neighborFinset v
        have hs : s.card = G.degree v := G.card_neighborFinset_eq_degree v
        have hfree : (G.induce (s : Set V)).CliqueFree (r + 1) := by
          apply (G.cliqueFree_induce_iff _ _).mpr
          simpa [s] using CliqueFreeOn.of_succ G ((G.cliqueFreeOn_univ).mpr h) (Set.mem_univ v)
        have inside := ih (G.induce (s : Set V)) hr hfree
        have hcard : Fintype.card (s : Set V) = G.degree v := by
          rw [← Set.toFinset_card, Finset.toFinset_coe, hs]
        rw [hcard] at inside
        have outside := edges_le_induced_add G s
        rw [card_compl, hs, hv] at outside
        exact turan_step hr (G.degree_lt_card_verts v).le outside inside

end Turan

/-- Turán's edge bound for graphs with no clique of order `r + 1`. -/
theorem turan_bound {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (h : G.CliqueFree (r + 1)) :
    2 * r * G.edgeFinset.card ≤ (r - 1) * n ^ 2 := by
  simpa using turan_bound_finite G r hr h

/-- Floor-division form of Turán's edge bound for `(r + 1)`-clique-free graphs. -/
theorem turan_bound_div {n r : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hr : 0 < r) (h : G.CliqueFree (r + 1)) :
    G.edgeFinset.card ≤ (r - 1) * n ^ 2 / (2 * r) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  simpa only [mul_comm G.edgeFinset.card] using turan_bound G hr h

/-- Mantel's edge bound for triangle-free graphs. -/
theorem mantel_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.CliqueFree 3) : 4 * G.edgeFinset.card ≤ n ^ 2 := by
  simpa using turan_bound (r := 2) G (by norm_num) h

/-- Floor-division form of Mantel's edge bound for triangle-free graphs. -/
theorem mantel_bound_div {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.CliqueFree 3) : G.edgeFinset.card ≤ n ^ 2 / 4 := by
  simpa using turan_bound_div (r := 2) G (by norm_num) h

/-! ## Balanced complete multipartite graphs -/

/-- Re-export of Mathlib's complete multipartite graph whose parts are residue classes modulo `r`. -/
abbrev turanGraph (n r : ℕ) : SimpleGraph (Fin n) := SimpleGraph.turanGraph n r

/-- Re-export from Mathlib: the Turán graph on `r` parts is `(r + 1)`-clique-free. -/
theorem turanGraph_cliqueFree {n r : ℕ} (hr : 0 < r) :
    (turanGraph n r).CliqueFree (r + 1) :=
  SimpleGraph.turanGraph_cliqueFree hr

/-- Equal part sizes give equality in Turán's bound. -/
theorem turanGraph_exact_div {n r : ℕ} (hr : 0 < r) (hdvd : r ∣ n) :
    2 * r * (turanGraph n r).edgeFinset.card = (r - 1) * n ^ 2 := by
  obtain ⟨k, rfl⟩ := hdvd
  change 2 * r * turanNumber (r * k) r = _
  rw [turanNumber_eq, Nat.mul_mod_right, Nat.choose_eq_zero_of_lt (by norm_num : 0 < 2)]
  simp only [zero_pow (by norm_num : 2 ≠ 0), Nat.sub_zero, add_zero]
  obtain ⟨m, hm⟩ := (Nat.even_mul_pred_self r).two_dvd
  have factor : (r * k) ^ 2 * (r - 1) = (2 * r) * (m * k ^ 2) := by
    linear_combination (norm := ring) r * k ^ 2 * hm
  rw [Nat.div_eq_of_eq_mul_right (Nat.mul_pos (by norm_num) hr) factor, ← factor, mul_comm]

/-- The balanced complete bipartite graph with even and odd vertex classes. -/
abbrev mantelGraph (n : ℕ) : SimpleGraph (Fin n) := turanGraph n 2

/-- The Mantel graph is triangle-free. -/
theorem mantelGraph_cliqueFree (n : ℕ) : (mantelGraph n).CliqueFree 3 :=
  turanGraph_cliqueFree (by norm_num : 0 < 2)

/-- Re-export from Mathlib: the Mantel graph has `⌊n^2 / 4⌋` edges. -/
theorem mantelGraph_edge_card (n : ℕ) : (mantelGraph n).edgeFinset.card = n ^ 2 / 4 :=
  turanNumber_two

/-- For even `n`, the Mantel graph attains `4 * e = n^2` exactly. -/
theorem mantelGraph_even_exact {n : ℕ} (hn : Even n) :
    4 * (mantelGraph n).edgeFinset.card = n ^ 2 := by
  simpa using turanGraph_exact_div (by norm_num : 0 < 2) hn.two_dvd

/-! ## Goodman's triangle bound -/

section Goodman

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- Summing the degrees at the tails of all darts counts each degree squared. -/
private lemma sum_dart_degree :
    (∑ d : G.Dart, G.degree d.fst) = ∑ v, G.degree v ^ 2 := by
  rw [← sum_fiberwise' univ (fun d : G.Dart ↦ d.fst) (fun v ↦ G.degree v)]
  simp [G.dart_fst_fiber_card_eq_degree, sq]

/-- An oriented edge and a common neighbor determine a triangle. Each triangle
contains exactly six oriented edges. -/
private lemma sum_common_le :
    (∑ d : G.Dart, (G.neighborFinset d.fst ∩ G.neighborFinset d.snd).card) ≤
      6 * (G.cliqueFinset 3).card := by
  classical
  let incident (d : G.Dart) (t : Finset (Fin n)) := d.fst ∈ t ∧ d.snd ∈ t
  calc
    _ ≤ ∑ d : G.Dart, ((G.cliqueFinset 3).bipartiteAbove incident d).card := by
      apply sum_le_sum
      intro d _
      apply card_le_card_of_injOn (fun w ↦ {d.fst, d.snd, w})
      · intro w hw
        obtain ⟨ha, hb⟩ := mem_inter.mp hw
        exact (mem_bipartiteAbove _).mpr ⟨mem_cliqueFinset_iff.mpr
          (is3Clique_triple_iff.mpr ⟨d.adj, (G.mem_neighborFinset _ _).mp ha,
            (G.mem_neighborFinset _ _).mp hb⟩), by simp [incident]⟩
      · intro w hw z _ heq
        have hw' : w ∈ ({d.fst, d.snd, z} : Finset _) := by
          change ({d.fst, d.snd, w} : Finset _) = {d.fst, d.snd, z} at heq
          rw [← heq]
          simp
        obtain ⟨ha, hb⟩ := mem_inter.mp hw
        simpa [(G.mem_neighborFinset _ _).mp ha |>.ne.symm,
          (G.mem_neighborFinset _ _).mp hb |>.ne.symm] using hw'
    _ = ∑ t ∈ G.cliqueFinset 3, (univ.bipartiteBelow incident t).card :=
      sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow incident
    _ ≤ ∑ _t ∈ G.cliqueFinset 3, 6 := by
      apply sum_le_sum
      intro t ht
      have hcard := (mem_cliqueFinset_iff.mp ht).card_eq
      calc
        _ ≤ t.offDiag.card := card_le_card_of_injOn Dart.toProd (fun d hd ↦
          mem_offDiag.mpr ⟨((mem_bipartiteBelow _).mp hd).2.1,
            ((mem_bipartiteBelow _).mp hd).2.2, d.fst_ne_snd⟩) Dart.toProd_injective.injOn
        _ = 6 := by rw [offDiag_card, hcard]
    _ = _ := by simp [mul_comm]

/-- Inclusion–exclusion on the two neighborhoods of each dart bounds the
second moment of the degree sequence. -/
private lemma sum_degree_sq_le :
    (∑ v, G.degree v ^ 2) ≤ n * G.edgeFinset.card + 3 * (G.cliqueFinset 3).card := by
  have localBound (d : G.Dart) : G.degree d.fst + G.degree d.snd ≤
      n + (G.neighborFinset d.fst ∩ G.neighborFinset d.snd).card := by
    rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree,
      ← card_union_add_card_inter]
    apply Nat.add_le_add_right
    simpa using card_le_univ (G.neighborFinset d.fst ∪ G.neighborFinset d.snd)
  have total := sum_le_sum (s := univ) fun d _ ↦ localBound d
  have reverse : (∑ d : G.Dart, G.degree d.snd) = ∑ d : G.Dart, G.degree d.fst :=
    Equiv.sum_comp (Function.Involutive.toPerm Dart.symm Dart.symm_involutive)
      (fun d ↦ G.degree d.fst)
  simp only [sum_add_distrib, reverse, sum_dart_degree, sum_const, card_univ, nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges] at total
  linarith only [total, sum_common_le G]

/-- Goodman's triangle supersaturation bound in denominator-free form. -/
theorem goodman_nat :
    4 * G.edgeFinset.card ^ 2 ≤
      3 * n * (G.cliqueFinset 3).card + G.edgeFinset.card * n ^ 2 := by
  have cs : (∑ v, G.degree v) ^ 2 ≤ n * ∑ v, G.degree v ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun _ ↦ 1) (fun v ↦ G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at cs
  linarith only [cs.trans (Nat.mul_le_mul_left n (sum_degree_sq_le G))]

/-- The rational form of Goodman's inequality for a nonempty vertex set. -/
theorem goodman_rat (hn : 0 < n) :
    ((4 * G.edgeFinset.card : ℚ) / (3 * n)) * ((G.edgeFinset.card : ℚ) - (n : ℚ) ^ 2 / 4)
      ≤ (G.cliqueFinset 3).card := by
  have hq : 4 * (G.edgeFinset.card : ℚ) ^ 2 ≤
      3 * n * ((G.cliqueFinset 3).card : ℚ) + G.edgeFinset.card * (n : ℚ) ^ 2 := by
    exact_mod_cast goodman_nat G
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith only [hq]

/-- The excess above the Mantel threshold forces a quantitative triangle count
(using truncated natural-number subtraction; trivial when `4 * e ≤ n^2`). -/
theorem mantel_supersaturation :
    G.edgeFinset.card * (4 * G.edgeFinset.card - n ^ 2) ≤ 3 * n * (G.cliqueFinset 3).card := by
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  linarith only [goodman_nat G]

/-- Any graph with strictly more than `n^2 / 4` edges contains at least one triangle. -/
theorem mantel_supersaturation_pos (h : n ^ 2 < 4 * G.edgeFinset.card) :
    0 < (G.cliqueFinset 3).card := by
  have he : 0 < G.edgeFinset.card := by omega
  have hp := (Nat.mul_pos he (Nat.sub_pos_of_lt h)).trans_le (mantel_supersaturation G)
  exact Nat.pos_of_mul_pos_left hp

end Goodman

end TuranExtremalCore
