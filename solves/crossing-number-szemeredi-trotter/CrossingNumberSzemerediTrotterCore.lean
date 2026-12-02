import Mathlib

/-!
# Crossing Number Lemma and Székely's Incidence Core

This module formalizes the combinatorial core of the Crossing Number Lemma
(`e³ ≤ 64 n² cr` for `e ≥ 4n`) via probabilistic vertex subsampling, together with
Székely's crossing-number derivations of the Szemerédi–Trotter incidence bound,
the `k`-rich lines bound, and Erdős's `O(P^{4/3})` unit-distance bound.

Geometric realizations in `ℝ²` are abstracted through the `DrawingCrossing` and
`SzekelyIncidenceDrawing` hypothesis bundles; all incidence and unit-distance
theorems below are conditional on an abstract drawing satisfying those axioms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace CrossingNumberSzemerediTrotterCore

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combinatorial data of a graph drawing in the plane: `crossings` records every
crossing pair of vertex-disjoint edges, and `planar_euler_induce` encodes Euler's
edge bound (`e ≤ 3|S|`, a weakening of `3|S| - 6` that holds for all `|S|`,
including `|S| < 3`; see `euler_bound_of_sub_six`) for every crossing-free subgraph
supported on a vertex subset `S`. -/
structure DrawingCrossing {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] where
  crossings : Finset (Sym2 (Sym2 V))
  crossings_mem_edges : ∀ c ∈ crossings, ∀ e ∈ c, e ∈ G.edgeFinset
  crossings_disjoint : ∀ c ∈ crossings, ∃ e₁ e₂ : Sym2 V,
    c = s(e₁, e₂) ∧ e₁ ≠ e₂ ∧ ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)
  planar_euler_induce : ∀ (S : Finset V) (H : SimpleGraph V) [DecidableRel H.Adj],
    H ≤ G → (∀ e ∈ H.edgeFinset, ∀ v ∈ e, v ∈ S) →
    (∀ c ∈ crossings, ∃ e ∈ c, e ∉ H.edgeFinset) → H.edgeFinset.card ≤ 3 * S.card

variable {G : SimpleGraph V} [DecidableRel G.Adj] (D : DrawingCrossing G)

/-- The number of recorded edge crossings in the drawing `D`. -/
def DrawingCrossing.cr : ℕ := D.crossings.card

theorem planar_euler (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H ≤ G)
    (hfree : ∀ c ∈ D.crossings, ∃ e ∈ c, e ∉ H.edgeFinset) :
    H.edgeFinset.card ≤ 3 * Fintype.card V := by
  simpa using D.planar_euler_induce univ H hH (fun _ _ v _ ↦ mem_univ v) hfree

/-- Bridge from the classical planar bound `e ≤ 3n - 6` (`n ≥ 3`) to `e ≤ 3n`. -/
theorem euler_bound_of_sub_six {e n : ℕ} (hn : 3 ≤ n) (h : e ≤ 3 * n - 6) :
    e ≤ 3 * n := by omega

/-- Edges of `G` with both endpoints in `S`. -/
def inducedEdges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S

/-- Crossings surviving restriction to an arbitrary edge set. -/
def DrawingCrossing.crossingsOn (E : Finset (Sym2 V)) : Finset (Sym2 (Sym2 V)) :=
  D.crossings.filter fun c ↦ c.toFinset ⊆ E

/-- Crossings of `D` whose four endpoints all lie in `S`. -/
def DrawingCrossing.inducedCrossings (S : Finset V) : Finset (Sym2 (Sym2 V)) :=
  D.crossingsOn (inducedEdges G S)

theorem edge_deletion_drops_crossings {E : Finset (Sym2 V)} {c : Sym2 (Sym2 V)}
    (hc : c ∈ D.crossingsOn E) {e : Sym2 V} (he : e ∈ c) :
    (E.erase e).card + 1 = E.card ∧
      (D.crossingsOn (E.erase e)).card < (D.crossingsOn E).card := by
  have hec := Sym2.mem_toFinset.mpr he
  have heE := (mem_filter.mp hc).2 hec
  refine ⟨card_erase_add_one heE, card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)⟩
  · intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.trans (erase_subset _ _)⟩
  · intro h
    rw [← h] at hc
    exact (notMem_erase e E) ((mem_filter.mp hc).2 hec)

private theorem euler_on_edges (S : Finset V) (E : Finset (Sym2 V))
    (hE : E ⊆ inducedEdges G S) : E.card ≤ 3 * S.card + (D.crossingsOn E).card := by
  classical
  by_cases h : (D.crossingsOn E).Nonempty
  · obtain ⟨c, hc⟩ := h
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr (Sym2.toFinset_ne_empty c)
    obtain ⟨hcard, hlt⟩ := edge_deletion_drops_crossings D hc (Sym2.mem_toFinset.mp he)
    have ih := euler_on_edges S (E.erase e) ((erase_subset _ _).trans hE)
    omega
  · let H := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
    let : DecidableRel H.Adj := Classical.decRel _
    let : Fintype H.edgeSet := SimpleGraph.fintypeEdgeSet H
    have hsub : E ⊆ G.edgeFinset := hE.trans (filter_subset ..)
    have hfin : H.edgeFinset = E := by
      ext e
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet]
      exact and_iff_left_of_imp fun he ↦ G.not_isDiag_of_mem_edgeFinset (hsub he)
    have hHG : H ≤ G := SimpleGraph.edgeFinset_subset_edgeFinset.mp (by rwa [hfin])
    have bound := D.planar_euler_induce S H hHG (by
      rw [hfin]
      exact fun e he v hv ↦ (mem_filter.mp (hE he)).2 (Sym2.mem_toFinset.mpr hv)) (by
      rw [hfin]
      intro c hc
      by_contra! hall
      exact h ⟨c, mem_filter.mpr ⟨hc, fun e he ↦ hall e (Sym2.mem_toFinset.mp he)⟩⟩)
    rw [hfin] at bound
    omega
termination_by (D.crossingsOn E).card

theorem induced_linear_euler_bound (S : Finset V) :
    (inducedEdges G S).card ≤ 3 * S.card + (D.inducedCrossings S).card :=
  euler_on_edges D S _ Subset.rfl

@[simp] theorem inducedEdges_univ : inducedEdges G univ = G.edgeFinset := by
  simp [inducedEdges]

@[simp] theorem inducedCrossings_univ : D.inducedCrossings univ = D.crossings := by
  simp only [DrawingCrossing.inducedCrossings, inducedEdges_univ, DrawingCrossing.crossingsOn]
  exact filter_true_of_mem fun c hc e he ↦ D.crossings_mem_edges c hc e (Sym2.mem_toFinset.mp he)

theorem linear_euler_bound : G.edgeFinset.card ≤ 3 * Fintype.card V + D.cr := by
  simpa [DrawingCrossing.cr] using induced_linear_euler_bound D univ

theorem linear_euler_bound_real :
    (G.edgeFinset.card : ℝ) - 3 * (Fintype.card V : ℝ) ≤ (D.cr : ℝ) := by
  have h : (G.edgeFinset.card : ℝ) ≤ 3 * (Fintype.card V : ℝ) + D.cr := by
    exact_mod_cast linear_euler_bound D
  linarith


/-- The product weight of a vertex subset with common inclusion parameter `p`. -/
def subsetWeight (p : ℝ) (S : Finset V) : ℝ :=
  p ^ S.card * (1 - p) ^ (Fintype.card V - S.card)

omit [DecidableEq V] in
theorem sum_subsetWeight (p : ℝ) : ∑ S : Finset V, subsetWeight p S = 1 := by
  simpa [subsetWeight] using Fintype.sum_pow_mul_eq_add_pow V p (1 - p)

theorem sum_subsetWeight_of_subset (T : Finset V) (p : ℝ) :
    ∑ S : Finset V with T ⊆ S, subsetWeight p S = p ^ T.card := by
  calc
    _ = ∑ R ∈ Tᶜ.powerset, p ^ T.card * (p ^ R.card * (1 - p) ^ (Tᶜ.card - R.card)) := by
      refine sum_nbij' (· \ T) (T ∪ ·) ?_ ?_ ?_ ?_ ?_
      · intro S _
        exact mem_powerset.mpr fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
      · intro R _
        exact mem_filter.mpr ⟨mem_univ _, subset_union_left⟩
      · intro S hS
        exact union_sdiff_of_subset (mem_filter.mp hS).2
      · intro R hR
        have h := mem_powerset.mp hR
        ext x
        simp only [mem_sdiff, mem_union]
        exact ⟨fun hx ↦ hx.1.resolve_left hx.2, fun hx ↦ ⟨Or.inr hx, mem_compl.mp (h hx)⟩⟩
      · intro S hS
        have hTS := card_le_card (mem_filter.mp hS).2
        rw [subsetWeight, card_sdiff_of_subset (mem_filter.mp hS).2, card_compl, ← mul_assoc,
          ← pow_add, Nat.add_sub_of_le hTS]
        congr 2
        omega
    _ = p ^ T.card := by rw [← mul_sum, sum_pow_mul_eq_add_pow]; simp

/-- Sum first over sampled subsets, then over the objects whose supports survive. -/
private theorem expected_filter {A : Type*} (F : Finset A) (support : A → Finset V)
    (d : ℕ) (hd : ∀ a ∈ F, (support a).card = d) (p : ℝ) :
    ∑ S : Finset V, subsetWeight p S * ((F.filter fun a ↦ support a ⊆ S).card : ℝ) =
      p ^ d * (F.card : ℝ) := by
  classical
  calc
    _ = ∑ S : Finset V, ∑ a ∈ F, if support a ⊆ S then subsetWeight p S else 0 := by
      apply sum_congr rfl
      intro S _
      rw [← sum_filter]
      simp [mul_comm]
    _ = ∑ a ∈ F, p ^ d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [← sum_filter, sum_subsetWeight_of_subset, hd a ha]
    _ = _ := by simp [mul_comm]

theorem expected_vertices (p : ℝ) :
    ∑ S : Finset V, subsetWeight p S * (S.card : ℝ) = p * (Fintype.card V : ℝ) := by
  simpa using expected_filter (univ : Finset V) (fun v ↦ {v}) 1 (by simp) p

theorem expected_edges (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    ∑ S : Finset V, subsetWeight p S * ((inducedEdges G S).card : ℝ) =
      p ^ 2 * (G.edgeFinset.card : ℝ) :=
  expected_filter G.edgeFinset Sym2.toFinset 2
    (fun e he ↦ Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset he)) p

private def crossingVertices (c : Sym2 (Sym2 V)) : Finset V :=
  c.toFinset.biUnion Sym2.toFinset

private theorem crossingVertices_card {c : Sym2 (Sym2 V)} (hc : c ∈ D.crossings) :
    (crossingVertices c).card = 4 := by
  obtain ⟨a, b, rfl, _, hab⟩ := D.crossings_disjoint c hc
  have ha := D.crossings_mem_edges _ hc a (Sym2.mem_mk_left ..)
  have hb := D.crossings_mem_edges _ hc b (Sym2.mem_mk_right ..)
  have hd : Disjoint a.toFinset b.toFinset := disjoint_left.mpr fun v h₁ h₂ ↦
    hab v ⟨Sym2.mem_toFinset.mp h₁, Sym2.mem_toFinset.mp h₂⟩
  simp [crossingVertices, Sym2.toFinset_mk_eq, card_union_of_disjoint hd,
    Sym2.card_toFinset_of_not_isDiag a (G.not_isDiag_of_mem_edgeFinset ha),
    Sym2.card_toFinset_of_not_isDiag b (G.not_isDiag_of_mem_edgeFinset hb)]

private theorem inducedCrossings_eq_filter (S : Finset V) :
    D.inducedCrossings S = D.crossings.filter fun c ↦ crossingVertices c ⊆ S := by
  ext c
  simp only [DrawingCrossing.inducedCrossings, DrawingCrossing.crossingsOn, mem_filter,
    crossingVertices, biUnion_subset_iff_forall_subset]
  apply and_congr_right
  intro hc
  constructor
  · exact fun h e he ↦ (mem_filter.mp (h he)).2
  · exact fun h e he ↦ mem_filter.mpr ⟨D.crossings_mem_edges c hc e (Sym2.mem_toFinset.mp he),
      h e he⟩

theorem expected_crossings (p : ℝ) :
    ∑ S : Finset V, subsetWeight p S * ((D.inducedCrossings S).card : ℝ) =
      p ^ 4 * (D.cr : ℝ) := by
  simp only [inducedCrossings_eq_filter]
  exact expected_filter D.crossings crossingVertices 4 (fun _ hc ↦ crossingVertices_card D hc) p


theorem probabilistic_crossing_inequality (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ p ^ 4 * (D.cr : ℝ) - p ^ 2 * (G.edgeFinset.card : ℝ) +
      3 * p * (Fintype.card V : ℝ) := by
  have hS (S : Finset V) :
      subsetWeight p S * ((inducedEdges G S).card : ℝ) ≤
        3 * (subsetWeight p S * (S.card : ℝ)) +
          subsetWeight p S * ((D.inducedCrossings S).card : ℝ) := by
    have he : ((inducedEdges G S).card : ℝ) ≤
        3 * (S.card : ℝ) + ((D.inducedCrossings S).card : ℝ) := by
      exact_mod_cast induced_linear_euler_bound D S
    have hw : 0 ≤ subsetWeight p S :=
      mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)
    linarith only [mul_le_mul_of_nonneg_left he hw]
  have h := sum_le_sum (s := univ) (fun S _ ↦ hS S)
  rw [sum_add_distrib, ← mul_sum, expected_vertices, expected_edges, expected_crossings] at h
  linarith

/-- Substitute `p = 4n/e` and clear the positive factors. -/
private theorem optimize_crossing {n e c : ℝ} (hn : 0 < n) (h : 4 * n ≤ e)
    (hprob : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ p ^ 4 * c - p ^ 2 * e + 3 * p * n) :
    e ^ 3 ≤ 64 * n ^ 2 * c := by
  have he : 0 < e := by linarith
  have hsample := hprob (4 * n / e) (by positivity) ((div_le_one he).mpr h)
  apply (mul_le_mul_iff_right₀ (show 0 < 4 * n ^ 2 by positivity)).mp
  have hid : ((4 * n / e) ^ 4 * c - (4 * n / e) ^ 2 * e + 3 * (4 * n / e) * n) * e ^ 4 =
      4 * n ^ 2 * (64 * n ^ 2 * c - e ^ 3) := by
    field_simp
    ring
  have hm := mul_nonneg hsample (pow_nonneg he.le 4)
  rw [hid] at hm
  linarith only [hm]

theorem crossing_number_lemma_nat (h : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    G.edgeFinset.card ^ 3 ≤ 64 * (Fintype.card V) ^ 2 * D.cr := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hn | hn
  · have he := G.card_edgeFinset_le_card_choose_two
    rw [hn, Nat.choose_zero_succ] at he
    rw [Nat.eq_zero_of_le_zero he]
    simp
  · have h' : (4 : ℝ) * (Fintype.card V : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast h
    exact_mod_cast optimize_crossing (by exact_mod_cast hn) h' (probabilistic_crossing_inequality D)

theorem crossing_number_lemma_real (hn : 0 < Fintype.card V)
    (h : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (64 * (Fintype.card V : ℝ) ^ 2) ≤ (D.cr : ℝ) := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast crossing_number_lemma_nat D h

/-- The two geometric inputs to Székely's argument for `P` points, `L` lines, and `I`
incidences: consecutive incidences along each line supply edges (`I ≤ e + L`), and
every crossing determines a distinct unordered pair of lines (`2 cr ≤ L(L - 1)`). -/
structure SzekelyIncidenceDrawing (D : DrawingCrossing G) (P L I : ℕ) where
  card_points : Fintype.card V = P
  incidence_le : I ≤ G.edgeFinset.card + L
  crossingToLinePair : D.crossings ↪ {q : Sym2 (Fin L) // ¬q.IsDiag}

variable {P L I : ℕ} {D : DrawingCrossing G} (A : SzekelyIncidenceDrawing D P L I)

include A in
theorem crossings_le_choose_two : 2 * D.cr ≤ L * (L - 1) := by
  have h := Fintype.card_le_of_embedding A.crossingToLinePair
  rw [Fintype.card_coe, Sym2.card_subtype_not_diag, Fintype.card_fin, Nat.choose_two_right] at h
  change 2 * D.crossings.card ≤ _
  omega

include A in
theorem two_mul_cr_le_sq : 2 * D.cr ≤ L ^ 2 :=
  (crossings_le_choose_two A).trans (by simpa [sq] using Nat.mul_le_mul_left L (Nat.sub_le L 1))

include A in
theorem szemeredi_trotter_dichotomy :
    I ≤ 4 * P + L ∨ (I - L) ^ 3 ≤ 32 * P ^ 2 * L ^ 2 := by
  by_cases h : I ≤ 4 * P + L
  · exact Or.inl h
  · right
    have hi := A.incidence_le
    have hd : 4 * Fintype.card V ≤ G.edgeFinset.card := by rw [A.card_points]; omega
    have hcr := crossing_number_lemma_nat D hd
    rw [A.card_points] at hcr
    calc
      (I - L) ^ 3 ≤ G.edgeFinset.card ^ 3 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 64 * P ^ 2 * D.cr := hcr
      _ = 32 * P ^ 2 * (2 * D.cr) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (two_mul_cr_le_sq A)


private theorem rpow_third_cube (x : ℝ) (hx : 0 ≤ x) (m : ℝ) :
    (x ^ (m / 3)) ^ 3 = x ^ m := by
  rw [← Real.rpow_mul_natCast hx, show m / 3 * (3 : ℕ) = m by push_cast; ring]

include A in
theorem szemeredi_trotter_rpow :
    (I : ℝ) ≤ (32 : ℝ) ^ ((1 : ℝ) / 3) * ((P : ℝ) * (L : ℝ)) ^ ((2 : ℝ) / 3) +
      4 * (P : ℝ) + (L : ℝ) := by
  rcases szemeredi_trotter_dichotomy A with h | h
  · have hl : (I : ℝ) ≤ 4 * (P : ℝ) + L := by exact_mod_cast h
    linarith only [hl, mul_nonneg (Real.rpow_nonneg (by norm_num : 0 ≤ (32 : ℝ)) (1 / 3))
      (Real.rpow_nonneg (by positivity : 0 ≤ (P : ℝ) * L) (2 / 3))]
  · have hc : ((I - L : ℕ) : ℝ) ^ 3 ≤ 32 * (P : ℝ) ^ 2 * (L : ℝ) ^ 2 := by
      exact_mod_cast h
    have hr : ((I - L : ℕ) : ℝ) ≤
        (32 : ℝ) ^ ((1 : ℝ) / 3) * ((P : ℝ) * L) ^ ((2 : ℝ) / 3) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
      rw [mul_pow, rpow_third_cube 32 (by norm_num) 1, rpow_third_cube ((P : ℝ) * L) (by positivity) 2,
        Real.rpow_one, Real.rpow_two]
      linarith only [hc]
    have hi : (I : ℝ) ≤ ((I - L : ℕ) : ℝ) + L := by
      exact_mod_cast (show I ≤ I - L + L by omega)
    linarith

include A in
/-- Szemerédi–Trotter incidence bound (conditional on an abstract `SzekelyIncidenceDrawing`):
`I ≤ 4 (P L)^{2/3} + 4 P + L`. -/
theorem szemeredi_trotter :
    (I : ℝ) ≤ 4 * ((P : ℝ) * (L : ℝ)) ^ ((2 : ℝ) / 3) + 4 * (P : ℝ) + (L : ℝ) := by
  have hc : (32 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by decide : 3 ≠ 0)).mp
    rw [rpow_third_cube 32 (by norm_num) 1, Real.rpow_one]
    norm_num
  exact (szemeredi_trotter_rpow A).trans (by gcongr)

include A in
/-- `k`-rich lines dichotomy (conditional on an abstract `SzekelyIncidenceDrawing`):
holds whenever average incidences per line are at least `k ≥ 2` (`k * L ≤ I`). -/
theorem k_rich_lines_dichotomy {k : ℕ} (hrich : k * L ≤ I) (hk : 2 ≤ k) :
    (k - 1) * L ≤ 4 * P ∨ (k - 1) ^ 3 * L ≤ 32 * P ^ 2 := by
  have hsplit : (k - 1) * L + L = k * L := by
    rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
  rcases szemeredi_trotter_dichotomy A with h | h
  · exact Or.inl (by omega)
  · by_cases hL : L = 0
    · simp [hL]
    · right
      apply (mul_le_mul_iff_left₀ (show 0 < L ^ 2 by positivity)).mp
      calc
        (k - 1) ^ 3 * L * L ^ 2 = ((k - 1) * L) ^ 3 := by ring
        _ ≤ (I - L) ^ 3 := Nat.pow_le_pow_left (by omega) _
        _ ≤ _ := h

include A in
theorem k_rich_lines_bound {k : ℕ} (hrich : k * L ≤ I) (hk : 2 ≤ k) :
    (L : ℝ) ≤ 256 * (P : ℝ) ^ 2 / (k : ℝ) ^ 3 + 8 * (P : ℝ) / (k : ℝ) := by
  have hpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hhalf : k ≤ 2 * (k - 1) := by omega
  rcases k_rich_lines_dichotomy A hrich hk with h | h
  · have hn : L * k ≤ 8 * P := calc
      L * k ≤ L * (2 * (k - 1)) := Nat.mul_le_mul_left _ hhalf
      _ = 2 * ((k - 1) * L) := by ring
      _ ≤ 2 * (4 * P) := Nat.mul_le_mul_left _ h
      _ = 8 * P := by ring
    have hl : (L : ℝ) ≤ 8 * (P : ℝ) / k := (le_div_iff₀ hpos).mpr (by exact_mod_cast hn)
    exact hl.trans (le_add_of_nonneg_left (by positivity))
  · have hn : L * k ^ 3 ≤ 256 * P ^ 2 := calc
      L * k ^ 3 ≤ L * (2 * (k - 1)) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhalf _)
      _ = 8 * ((k - 1) ^ 3 * L) := by ring
      _ ≤ 8 * (32 * P ^ 2) := Nat.mul_le_mul_left _ h
      _ = 256 * P ^ 2 := by ring
    have hl : (L : ℝ) ≤ 256 * (P : ℝ) ^ 2 / (k : ℝ) ^ 3 :=
      (le_div_iff₀ (pow_pos hpos 3)).mpr (by exact_mod_cast hn)
    exact hl.trans (le_add_of_nonneg_right (by positivity))

/-- Erdős unit-distance dichotomy (conditional on an abstract `DrawingCrossing`):
the unit-circle drawing supplies `u` edges and `hc : D.cr ≤ P ^ 2` from pairwise
circle intersections. -/
theorem erdos_unit_distance_dichotomy (D : DrawingCrossing G) {u : ℕ}
    (hP : Fintype.card V = P) (hu : G.edgeFinset.card = u) (hc : D.cr ≤ P ^ 2) :
    u ≤ 4 * P ∨ u ^ 3 ≤ 64 * P ^ 4 := by
  by_cases h : u ≤ 4 * P
  · exact Or.inl h
  · right
    have hd : 4 * Fintype.card V ≤ G.edgeFinset.card := by rw [hP, hu]; omega
    have he := crossing_number_lemma_nat D hd
    rw [hu, hP] at he
    calc
      u ^ 3 ≤ 64 * P ^ 2 * D.cr := he
      _ ≤ 64 * P ^ 2 * P ^ 2 := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

/-- Erdős `O(P^{4/3})` unit-distance bound (conditional on an abstract `DrawingCrossing`
with `D.cr ≤ P ^ 2`). -/
theorem erdos_unit_distance_bound (D : DrawingCrossing G) {u : ℕ}
    (hP : Fintype.card V = P) (hu : G.edgeFinset.card = u) (hc : D.cr ≤ P ^ 2) :
    (u : ℝ) ≤ 4 * (P : ℝ) ^ ((4 : ℝ) / 3) + 4 * (P : ℝ) := by
  rcases erdos_unit_distance_dichotomy D hP hu hc with h | h
  · exact (show (u : ℝ) ≤ 4 * (P : ℝ) by exact_mod_cast h).trans
      (le_add_of_nonneg_left (by positivity))
  · have hr : (u : ℝ) ≤ 4 * (P : ℝ) ^ ((4 : ℝ) / 3) := by
      apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
      rw [mul_pow, rpow_third_cube (P : ℝ) (by positivity) 4, Real.rpow_ofNat]
      norm_num
      exact_mod_cast h
    exact hr.trans (le_add_of_nonneg_right (by positivity))

end CrossingNumberSzemerediTrotterCore
