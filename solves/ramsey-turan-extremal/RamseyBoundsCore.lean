import Mathlib

/-!
# Ramsey bounds and Schur's theorem

This module proves four foundational results in Ramsey theory:
- The Erdős–Szekeres binomial upper bound `R(s, t) ≤ C(s + t - 2, s - 1)` and its
  diagonal specialization `R(k, k) ≤ 4^(k - 1)`.
- Erdős's 1947 counting lower bound `2 · C(N, k) < 2^C(k, 2)` and its exponential
  consequence `R(k, k) > 2^(k / 2)` for `k ≥ 3`.
- The multicolor triangle Ramsey bound `R_r(3) ≤ ⌊e · r!⌋ + 1` via the recurrence
  `a₀ = 2`, `a_{r+1} = (r + 1)(a_r - 1) + 2`.
- Schur's theorem: every `r`-coloring of `{1, ..., N}` with `N ≥ a_r - 1` contains a
  monochromatic solution to `x + y = z` (with `x = y` permitted).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace RamseyBoundsCore

open Finset

section Upper

variable {V : Type*} [DecidableEq V]

private def containsClique (G : SimpleGraph V) (n : ℕ) (A : Finset V) : Prop :=
  ∃ S ⊆ A, G.IsNClique n S

omit [DecidableEq V] in
private lemma containsClique_mono {G : SimpleGraph V} {n : ℕ} {A B : Finset V}
    (h : containsClique G n A) (hAB : A ⊆ B) : containsClique G n B := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨S, hS.trans hAB, hc⟩

private lemma extend_clique {G : SimpleGraph V} {n : ℕ} {A B : Finset V} {v : V}
    (h : containsClique G n B) (hv : v ∈ A) (hBA : B ⊆ A)
    (hadj : ∀ u ∈ B, G.Adj v u) : containsClique G (n + 1) A := by
  obtain ⟨S, hS, hc⟩ := h
  exact ⟨insert v S, insert_subset hv (hS.trans hBA), hc.insert fun u hu => hadj u (hS hu)⟩

omit [DecidableEq V] in
private lemma clique_one {G : SimpleGraph V} {A : Finset V} (h : 0 < A.card) :
    containsClique G 1 A := by
  obtain ⟨v, hv⟩ := card_pos.mp h
  exact ⟨{v}, singleton_subset_iff.mpr hv, G.isNClique_singleton.mpr rfl⟩

private theorem upper_on (G : SimpleGraph V) (a b : ℕ) (A : Finset V)
    (h : (a + b).choose a ≤ A.card) :
    containsClique G (a + 1) A ∨ containsClique Gᶜ (b + 1) A := by
  classical
  induction a generalizing b A with
  | zero => exact Or.inl (clique_one (by simpa using h))
  | succ a ih =>
    induction b generalizing A with
    | zero => exact Or.inr (clique_one (by simpa using h))
    | succ b jh =>
      have hp := Nat.choose_pos (show a + 1 ≤ a + 1 + (b + 1) by omega)
      obtain ⟨v, hv⟩ := card_pos.mp (hp.trans_le h)
      let D := A.erase v
      let B := D.filter (G.Adj v)
      let C := D.filter (fun u => ¬ G.Adj v u)
      have hB : B ⊆ A := (filter_subset ..).trans (erase_subset ..)
      have hC : C ⊆ A := (filter_subset ..).trans (erase_subset ..)
      have split : B.card + C.card = D.card := card_filter_add_card_filter_not ..
      have hd : D.card = A.card - 1 := card_erase_of_mem hv
      rw [show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ'] at h
      by_cases hb : (a + (b + 1)).choose a ≤ B.card
      · rcases ih (b + 1) B hb with hc | hc
        · exact Or.inl (extend_clique hc hv hB fun _ hu => (mem_filter.mp hu).2)
        · exact Or.inr (containsClique_mono hc hB)
      · have hc : (a + 1 + b).choose (a + 1) ≤ C.card := by
          rw [show a + 1 + b = a + (b + 1) by omega]
          omega
        rcases jh C hc with ht | ht
        · exact Or.inl (containsClique_mono ht hC)
        · refine Or.inr (extend_clique ht hv hC ?_)
          intro u hu
          obtain ⟨huD, hn⟩ := mem_filter.mp hu
          exact (G.compl_adj v u).mpr ⟨(ne_of_mem_erase huD).symm, hn⟩

/-- The Erdős–Szekeres binomial upper bound on a finite vertex type. -/
theorem erdos_szekeres_upper [Fintype V] (G : SimpleGraph V) (s t : ℕ)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (h : (s + t - 2).choose (s - 1) ≤ Fintype.card V) :
    (∃ S, G.IsNClique s S) ∨ (∃ T, Gᶜ.IsNClique t T) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have hc : (a + b).choose a ≤ (univ : Finset V).card := by
    simpa [show a.succ + b.succ - 2 = a + b by omega] using h
  rcases upper_on G a b univ hc with ⟨S, _, hS⟩ | ⟨T, _, hT⟩
  · exact Or.inl ⟨S, hS⟩
  · exact Or.inr ⟨T, hT⟩

/-- The binomial upper bound on a labeled vertex set. -/
theorem erdos_szekeres_fin {N : ℕ} (G : SimpleGraph (Fin N)) (s t : ℕ)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (h : (s + t - 2).choose (s - 1) ≤ N) :
    (∃ S, G.IsNClique s S) ∨ (∃ T, Gᶜ.IsNClique t T) :=
  erdos_szekeres_upper G s t hs ht (by simpa using h)

/-- The diagonal binomial upper bound. -/
theorem ramsey_diagonal_upper {k N : ℕ} (hk : 1 ≤ k)
    (h : (2 * k - 2).choose (k - 1) ≤ N) (G : SimpleGraph (Fin N)) :
    (∃ S, G.IsNClique k S) ∨ (∃ T, Gᶜ.IsNClique k T) :=
  erdos_szekeres_fin G k k hk hk (by simpa [two_mul] using h)

/-- The diagonal upper bound by a power of four. -/
theorem ramsey_diagonal_four_pow {k N : ℕ} (hk : 1 ≤ k)
    (h : 4 ^ (k - 1) ≤ N) (G : SimpleGraph (Fin N)) :
    (∃ S, G.IsNClique k S) ∨ (∃ T, Gᶜ.IsNClique k T) := by
  apply ramsey_diagonal_upper hk _ G
  calc
    _ ≤ 2 ^ (2 * k - 2) := Nat.choose_le_two_pow ..
    _ = 4 ^ (k - 1) := by rw [show 2 * k - 2 = 2 * (k - 1) by omega, pow_mul]; rfl
    _ ≤ N := h

end Upper

section Lower

open Classical SimpleGraph

/-- Prescribing all the edges of H leaves an arbitrary subset of the other edges. -/
private lemma card_graphs_above {N : ℕ} (H : SimpleGraph (Fin N)) :
    (univ.filter fun G : SimpleGraph (Fin N) => H ≤ G).card =
      2 ^ (N.choose 2 - H.edgeFinset.card) := by
  let K := (⊤ : SimpleGraph (Fin N)).edgeFinset
  have hK : K.card = N.choose 2 := by
    simpa [K, -edgeFinset_top] using
      (card_edgeFinset_top_eq_card_choose_two (V := Fin N))
  have htop (G : SimpleGraph (Fin N)) : G.edgeFinset ⊆ K := edgeFinset_mono le_top
  rw [← hK, ← card_Icc_finset (htop H)]
  apply card_bij (fun G _ => G.edgeFinset)
  · intro G hG
    exact mem_Icc.mpr ⟨edgeFinset_mono (mem_filter.mp hG).2, htop G⟩
  · intro _ _ _ _ h
    exact edgeFinset_inj.mp h
  · intro E hE
    obtain ⟨hHE, hEK⟩ := mem_Icc.mp hE
    let G := fromEdgeSet (E : Set (Sym2 (Fin N)))
    have hG (i : Fintype G.edgeSet) : @edgeFinset _ G i = E := by
      ext e
      rw [@mem_edgeFinset _ G e i, edgeSet_fromEdgeSet]
      exact ⟨And.left, fun he => ⟨he, (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeFinset (hEK he)⟩⟩
    exact ⟨G, mem_filter.mpr ⟨mem_univ _, (le_fromEdgeSet_iff H _).mpr (fun _ he => hHE (mem_edgeFinset.mpr he))⟩, hG _⟩

/-- There are `2 ^ C(N, 2)` labeled simple graphs on `Fin N`. -/
theorem card_simpleGraph_fin (N : ℕ) :
    Fintype.card (SimpleGraph (Fin N)) = 2 ^ (N.choose 2) := by
  have hempty (i : Fintype (⊥ : SimpleGraph (Fin N)).edgeSet) :
      @edgeFinset _ ⊥ i = ∅ := by ext e; simp
  simpa [hempty] using card_graphs_above (⊥ : SimpleGraph (Fin N))

/-- The number of labeled graphs on `Fin N` in which a given `k`-set is a clique. -/
theorem card_graphs_clique {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    (univ.filter fun G : SimpleGraph (Fin N) => G.IsClique S).card =
      2 ^ (N.choose 2 - k.choose 2) := by
  let f : S ↪ Fin N := Function.Embedding.subtype _
  let H := (⊤ : SimpleGraph S).map f
  have h (G : SimpleGraph (Fin N)) : G.IsClique S ↔ H ≤ G := by
    rw [show H = (⊤ : SimpleGraph S).map f from rfl, map_le_iff_le_comap]
    constructor
    · intro hc a b hab
      exact hc a.property b.property (Subtype.val_injective.ne hab.ne)
    · intro hle a ha b hb hab
      exact @hle ⟨a, ha⟩ ⟨b, hb⟩ (top_adj _ _ |>.mpr (fun e => hab (congrArg Subtype.val e)))
  simp_rw [h]
  have mapped := (card_edgeFinset_map f (⊤ : SimpleGraph S)).trans
    (card_edgeFinset_top_eq_card_choose_two (V := S))
  rw [Fintype.card_coe, hS] at mapped
  have edges (i : Fintype H.edgeSet) : (@edgeFinset _ H i).card = k.choose 2 :=
    (congrArg (fun t => (@edgeFinset _ H t).card) (Subsingleton.elim i _)).trans mapped
  rw [card_graphs_above, edges]

/-- The number of labeled graphs on `Fin N` in which a given `k`-set is an independent set. -/
theorem card_graphs_compl_clique {N k : ℕ} (S : Finset (Fin N)) (hS : S.card = k) :
    (univ.filter fun G : SimpleGraph (Fin N) => Gᶜ.IsClique S).card =
      2 ^ (N.choose 2 - k.choose 2) := by
  rw [← card_graphs_clique S hS]
  apply card_bij (fun G _ => Gᶜ)
  · intro G hG
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hG).2⟩
  · intro G _ H _ h
    simpa using congrArg (fun J : SimpleGraph (Fin N) => Jᶜ) h
  · intro G hG
    exact ⟨Gᶜ, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hG).2⟩, compl_compl G⟩

/-- Erdős's 1947 counting lower bound: if `2 * C(N, k) < 2 ^ C(k, 2)`, the union of
the bad events over all `k`-sets misses at least one labeled graph on `Fin N`.
(The hypothesis is satisfiable for `k ≥ 3`; see `erdos_exponential_lower_bound`.) -/
theorem erdos_lower_bound {N k : ℕ} (h : 2 * N.choose k < 2 ^ (k.choose 2)) :
    ∃ G : SimpleGraph (Fin N), (∀ S, ¬ G.IsNClique k S) ∧ (∀ T, ¬ Gᶜ.IsNClique k T) := by
  by_cases hk : k ≤ N
  · let sets := (univ : Finset (Fin N)).powersetCard k
    let bad (S : Finset (Fin N)) :=
      (univ.filter fun G : SimpleGraph (Fin N) => G.IsClique S) ∪
      (univ.filter fun G : SimpleGraph (Fin N) => Gᶜ.IsClique S)
    let q := 2 ^ (N.choose 2 - k.choose 2)
    have hb (S) (hS : S ∈ sets) : (bad S).card ≤ 2 * q := by
      have hs := (mem_powersetCard.mp hS).2
      exact (card_union_le ..).trans_eq (by rw [card_graphs_clique S hs,
        card_graphs_compl_clique S hs, two_mul])
    have hlt : (sets.biUnion bad).card < (univ : Finset (SimpleGraph (Fin N))).card := calc
      _ ≤ sets.card * (2 * q) := card_biUnion_le_card_mul _ _ _ hb
      _ = (2 * N.choose k) * q := by simp [sets, mul_left_comm, mul_assoc]
      _ < 2 ^ (k.choose 2) * q := Nat.mul_lt_mul_of_pos_right h (by dsimp [q]; positivity)
      _ = _ := by
        rw [card_univ, card_simpleGraph_fin, ← pow_add, Nat.add_sub_of_le (Nat.choose_le_choose 2 hk)]
    obtain ⟨G, _, hG⟩ := exists_mem_notMem_of_card_lt_card hlt
    have avoid (S : Finset (Fin N)) (hs : S.card = k) : G ∉ bad S :=
      fun hg => hG (mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨subset_univ _, hs⟩, hg⟩)
    exact ⟨G, fun S hc => avoid S hc.card_eq (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hc.1⟩)),
      fun S hc => avoid S hc.card_eq (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hc.1⟩))⟩
  · have small (S : Finset (Fin N)) : S.card ≠ k := by
      have := S.card_le_univ
      simp only [Fintype.card_fin] at this
      omega
    exact ⟨⊥, fun S hc => small S hc.card_eq, fun S hc => small S hc.card_eq⟩

private lemma pow_half_lt_factorial {k : ℕ} (hk : 3 ≤ k) :
    2 ^ (k / 2 + 1) < k.factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    calc
      _ ≤ 2 ^ (k / 2 + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = 2 * 2 ^ (k / 2 + 1) := by rw [pow_succ, mul_comm]
      _ < 2 * k.factorial := by omega
      _ ≤ (k + 1).factorial := by rw [Nat.factorial_succ]; gcongr; omega

/-- Erdős's 1947 exponential lower bound: for `k ≥ 3`, there is a graph on `2 ^ (k / 2)`
vertices with no `k`-clique and no `k`-independent set (so `R(k, k) > 2 ^ ⌊k / 2⌋`). -/
theorem erdos_exponential_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (2 ^ (k / 2))),
      (∀ S, ¬ G.IsNClique k S) ∧ (∀ T, ¬ Gᶜ.IsNClique k T) := by
  apply erdos_lower_bound
  let m := k / 2
  let N := 2 ^ m
  have hm : 2 * m ≤ k := by dsimp [m]; omega
  have he : m * k ≤ k.choose 2 + m := by
    have hmul := Nat.mul_le_mul_right (k - 1) hm
    rw [Nat.choose_two_right]
    have hid : m * k = m * (k - 1) + m := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact Nat.mul_succ _ _
    rw [hid]
    rw [Nat.mul_assoc] at hmul
    omega
  have hcount : k.factorial * N.choose k ≤ N ^ k := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have hpow : N ^ k ≤ 2 ^ (k.choose 2) * 2 ^ m := by
    rw [← pow_add, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) he
  apply Nat.lt_of_mul_lt_mul_left (a := k.factorial)
  calc
    k.factorial * (2 * N.choose k) = 2 * (k.factorial * N.choose k) := by ring
    _ ≤ 2 * (2 ^ (k.choose 2) * 2 ^ m) := Nat.mul_le_mul_left 2 (hcount.trans hpow)
    _ = 2 ^ (m + 1) * 2 ^ (k.choose 2) := by rw [pow_succ]; ring
    _ < k.factorial * 2 ^ (k.choose 2) :=
      Nat.mul_lt_mul_of_pos_right (pow_half_lt_factorial hk) (by positivity)

end Lower

section MulticolorSchur

/-- The vertex bound obtained by applying pigeonhole at a single vertex:
`a₀ = 2`, `a_{r+1} = (r + 1)(a_r - 1) + 2`, so `a_r - 1 = ∑_{j=0}^r r! / j!`. -/
def multicolorTriangleBound : ℕ → ℕ
  | 0 => 2
  | r + 1 => (r + 1) * (multicolorTriangleBound r - 1) + 2

/-- One-color triangle Ramsey bound: `a₁ = 3`. -/
theorem multicolorTriangleBound_one : multicolorTriangleBound 1 = 3 := rfl
/-- Two-color triangle Ramsey bound: `a₂ = 6 = R(3, 3)`. -/
theorem multicolorTriangleBound_two : multicolorTriangleBound 2 = 6 := rfl
/-- Three-color triangle Ramsey bound: `a₃ = 17 = R(3, 3, 3)`. -/
theorem multicolorTriangleBound_three : multicolorTriangleBound 3 = 17 := rfl

/-- Closed-form factorial sum: `multicolorTriangleBound r - 1 = ∑_{j=0}^r r! / j!`. -/
theorem multicolorTriangleBound_factorial_sum (r : ℕ) :
    multicolorTriangleBound r - 1 = ∑ j ∈ range (r + 1), r.factorial / j.factorial := by
  induction r with
  | zero => simp [multicolorTriangleBound]
  | succ r ih =>
    rw [multicolorTriangleBound, Nat.add_sub_assoc (by decide : 1 ≤ 2), ih, mul_sum,
      sum_range_succ _ (r + 1), Nat.div_self (Nat.factorial_pos _)]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by simpa using hj))]

/-- The classical upper bound `multicolorTriangleBound r ≤ ⌊e · r!⌋ + 1` for `r ≥ 1`. -/
theorem multicolorTriangleBound_le_floor_exp {r : ℕ} (hr : 1 ≤ r) :
    multicolorTriangleBound r ≤ ⌊Real.exp 1 * (Nat.factorial r : ℝ)⌋₊ + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  suffices h : multicolorTriangleBound n.succ - 1 ≤ ⌊Real.exp 1 * (n.succ.factorial : ℝ)⌋₊ by omega
  apply Nat.le_floor
  rw [multicolorTriangleBound_factorial_sum, Nat.cast_sum]
  calc
    _ = (∑ j ∈ range (n.succ + 1), (1 : ℝ) ^ j / j.factorial) * n.succ.factorial := by
      rw [sum_mul]
      apply sum_congr rfl
      intro j hj
      rw [Nat.cast_div (Nat.factorial_dvd_factorial (by simpa using hj)) (by positivity)]
      simp [div_eq_mul_inv, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg zero_le_one _) (by positivity)

/-- Every symmetric edge coloring of a sufficiently large finite type has a
monochromatic triangle. The colors assigned to diagonal pairs are arbitrary. -/
theorem multicolor_ramsey_triangle_on {r : ℕ} {V : Type*} [Fintype V] (hr : 1 ≤ r)
    (hV : multicolorTriangleBound r ≤ Fintype.card V) (c : V → V → Fin r)
    (hsym : ∀ u v, c u v = c v u) :
    ∃ (k : Fin r) (u v w : V), u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      c u v = k ∧ c v w = k ∧ c u w = k := by
  classical
  induction r, hr using Nat.le_induction generalizing V with
  | base =>
    obtain ⟨f⟩ : Nonempty (Fin 3 ↪ V) :=
      Function.Embedding.nonempty_of_card_le (by simpa [multicolorTriangleBound_one] using hV)
    exact ⟨0, f 0, f 1, f 2, f.injective.ne (by decide), f.injective.ne (by decide),
      f.injective.ne (by decide), Subsingleton.elim .., Subsingleton.elim .., Subsingleton.elim ..⟩
  | succ r hr ih =>
    rw [multicolorTriangleBound] at hV
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
    let others := (univ : Finset V).erase v
    have hc : (univ : Finset (Fin (r + 1))).card * (multicolorTriangleBound r - 1) <
        others.card := by
      simp only [others, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, _, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := c v) (fun _ _ => mem_univ _) hc
    let A := others.filter (fun a => c v a = i)
    have spoke (a : A) : v ≠ a.val ∧ c v a.val = i := by
      obtain ⟨ha, he⟩ := mem_filter.mp a.property
      exact ⟨(ne_of_mem_erase ha).symm, he⟩
    by_cases hex : ∃ a b : A, a ≠ b ∧ c a b = i
    · obtain ⟨a, b, hab, he⟩ := hex
      exact ⟨i, v, a, b, (spoke a).1, Subtype.val_injective.ne hab, (spoke b).1,
        (spoke a).2, he, (spoke b).2⟩
    · let e := finSuccAboveEquiv i
      let drop (j : Fin (r + 1)) : Fin r :=
        if h : j ≠ i then e.symm ⟨j, h⟩ else ⟨0, hr⟩
      have recover {a b : A} (hab : a ≠ b) : (e (drop (c a b))).val = c a b := by
        have hn : c a b ≠ i := fun he => hex ⟨a, b, hab, he⟩
        simp [drop, hn]
      have hA : multicolorTriangleBound r ≤ Fintype.card A := by
        rw [Fintype.card_coe]
        change multicolorTriangleBound r - 1 < A.card at hi
        omega
      obtain ⟨j, a, b, d, hab, hbd, had, h₁, h₂, h₃⟩ :=
        ih hA (fun a b : A => drop (c a b)) (fun a b => congrArg drop (hsym a b))
      refine ⟨(e j).val, a, b, d, Subtype.val_injective.ne hab,
        Subtype.val_injective.ne hbd, Subtype.val_injective.ne had, ?_, ?_, ?_⟩
      · rw [← recover hab, h₁]
      · rw [← recover hbd, h₂]
      · rw [← recover had, h₃]

/-- Specialization of `multicolor_ramsey_triangle_on` to `Fin N`. -/
theorem multicolor_ramsey_triangle {r N : ℕ} (hr : 1 ≤ r) (hN : multicolorTriangleBound r ≤ N)
    (c : Fin N → Fin N → Fin r) (hsym : ∀ u v, c u v = c v u) :
    ∃ (k : Fin r) (u v w : Fin N), u ≠ v ∧ v ≠ w ∧ u ≠ w ∧
      c u v = k ∧ c v w = k ∧ c u w = k :=
  multicolor_ramsey_triangle_on hr (by simpa using hN) c hsym

/-- Schur's theorem (weak form, allowing `x = y`): every `r`-coloring of `{1, ..., N}`
with `N ≥ multicolorTriangleBound r - 1` admits a monochromatic triple `x + y = z`. -/
theorem schur_theorem {r N : ℕ} (hr : 1 ≤ r) (hN : multicolorTriangleBound r - 1 ≤ N)
    (χ : ℕ → Fin r) : ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ z ≤ N ∧
      x + y = z ∧ χ x = χ y ∧ χ y = χ z := by
  let c (a b : Fin (N + 1)) := χ (Nat.dist a.val b.val)
  have symm (a b) : c a b = c b a := congrArg χ (Nat.dist_comm ..)
  obtain ⟨i, u, v, w, huv, hvw, huw, e₁, e₂, e₃⟩ :=
    multicolor_ramsey_triangle hr (show multicolorTriangleBound r ≤ N + 1 by omega) c symm
  have ordered (a b d : Fin (N + 1)) (hab : a < b) (hbd : b < d)
      (eab : c a b = i) (ebd : c b d = i) (ead : c a d = i) :
      ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ z ≤ N ∧ x + y = z ∧ χ x = χ y ∧ χ y = χ z := by
    change a.val < b.val at hab
    change b.val < d.val at hbd
    simp only [c, Nat.dist_eq_sub_of_le hab.le, Nat.dist_eq_sub_of_le hbd.le,
      Nat.dist_eq_sub_of_le (hab.trans hbd).le] at eab ebd ead
    exact ⟨b.val - a.val, d.val - b.val, d.val - a.val, by omega, by omega, by omega,
      by omega, by omega, eab.trans ebd.symm, ebd.trans ead.symm⟩
  rcases lt_or_gt_of_ne huv with huv | hvu
  · rcases lt_or_gt_of_ne hvw with hvw | hwv
    · exact ordered u v w huv hvw e₁ e₂ e₃
    · rcases lt_or_gt_of_ne huw with huw | hwu
      · exact ordered u w v huw hwv e₃ ((symm ..).trans e₂) e₁
      · exact ordered w u v hwu huv ((symm ..).trans e₃) e₁ ((symm ..).trans e₂)
  · rcases lt_or_gt_of_ne huw with huw | hwu
    · exact ordered v u w hvu huw ((symm ..).trans e₁) e₃ e₂
    · rcases lt_or_gt_of_ne hvw with hvw | hwv
      · exact ordered v w u hvw hwu e₂ ((symm ..).trans e₃) ((symm ..).trans e₁)
      · exact ordered w v u hwv hvu ((symm ..).trans e₂) ((symm ..).trans e₁) ((symm ..).trans e₃)

end MulticolorSchur

end RamseyBoundsCore
