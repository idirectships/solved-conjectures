import Mathlib

/-!
# Matchings, Vertex Covers, and Permutation Decompositions

This file develops classical bipartite matching duality and two standard consequences
on top of Mathlib's Hall marriage criterion (`Finset.all_card_le_biUnion_card_iff_exists_injective`):

## Main results
- `hall_marriage`: Hall's marriage theorem (Hall 1935) for a finite bipartite relation.
- `hall_ore_deficiency`: The Hall–Ore deficiency formula `ν = |ι| - δ` (Ore 1955).
- `matching_card_le_vertexCover_card`, `exists_matching_eq_vertexCover`, `konig_egervary`:
  Weak duality and the Kőnig–Egerváry theorem `ν = τ` (Kőnig 1931; Egerváry 1931).
- `regular_bipartite_card_eq`, `regular_bipartite_perfect_matching`,
  `regular_bipartite_edge_coloring`: Perfect matchings and `k`-edge-colorings of
  `k`-regular finite bipartite graphs.
- `doublyStochastic_exists_perm_support`, `birkhoff_von_neumann_scaled`,
  `birkhoff_von_neumann`, `birkhoff_von_neumann_convexHull`:
  The Birkhoff–von Neumann theorem (Birkhoff 1946; von Neumann 1953) via Hall's criterion
  and support-cardinality induction (independent of Mathlib's
  `doublyStochastic_eq_convexHull_permMatrix`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace HallKonigBipartiteCore

open Finset

section Bipartite

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable (E : ι → κ → Prop) [DecidableRel E]

/-- The right vertices adjacent to a given left vertex. -/
def neighborhood (i : ι) : Finset κ := univ.filter (fun j => E i j)

/-- The right vertices adjacent to at least one vertex of a left set. -/
def neighborhoodSet (S : Finset ι) : Finset κ := S.biUnion (neighborhood E)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
@[simp] theorem mem_neighborhood {i : ι} {j : κ} : j ∈ neighborhood E i ↔ E i j := by
  simp [neighborhood]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mem_neighborhoodSet {S : Finset ι} {j : κ} :
    j ∈ neighborhoodSet E S ↔ ∃ i ∈ S, E i j := by
  simp [neighborhoodSet]

/-- A matching is a set of `E`-edges on which both endpoint projections are injective. -/
def IsMatching (M : Finset (ι × κ)) : Prop :=
  (∀ p ∈ M, E p.1 p.2) ∧ Set.InjOn Prod.fst (M : Set (ι × κ)) ∧
    Set.InjOn Prod.snd (M : Set (ι × κ))

omit [Fintype ι] [DecidableEq ι] in
/-- Hall's marriage theorem for a bipartite relation. -/
theorem hall_marriage :
    (∃ f : ι ↪ κ, ∀ i, E i (f i)) ↔
      ∀ S : Finset ι, S.card ≤ (neighborhoodSet E S).card := by
  unfold neighborhoodSet
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨f, f.injective, fun i => (mem_neighborhood E).2 (hf i)⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨⟨f, hf⟩, fun i => (mem_neighborhood E).1 (he i)⟩

/-- The number of left vertices in excess of their neighbors, truncated at zero. -/
def deficiency (S : Finset ι) : ℕ := S.card - (neighborhoodSet E S).card

/-- The largest deficiency among all left sets. -/
def maxDeficiency : ℕ := univ.sup (deficiency E)

/-- The greatest cardinality of a matching. -/
noncomputable def maxMatchingCard : ℕ := by
  classical
  exact (univ.filter (IsMatching E)).sup Finset.card

/-- A vertex cover meets every edge in at least one endpoint. -/
def IsVertexCover (A : Finset ι) (B : Finset κ) : Prop :=
  ∀ i j, E i j → i ∈ A ∨ j ∈ B

omit [Fintype ι] [Fintype κ] [DecidableEq κ] [DecidableRel E] in
/-- Weak duality: every matching is at most as large as every vertex cover. -/
theorem matching_card_le_vertexCover_card {M : Finset (ι × κ)} {A : Finset ι} {B : Finset κ}
    (hm : IsMatching E M) (hc : IsVertexCover E A B) : M.card ≤ A.card + B.card := by
  classical
  let g (p : ι × κ) : ι ⊕ κ := if p.1 ∈ A then .inl p.1 else .inr p.2
  rw [← card_disjSum]
  apply card_le_card_of_injOn g
  · intro p hp
    by_cases h : p.1 ∈ A
    · simp [g, h]
    · simpa [g, h] using (hc _ _ (hm.1 _ hp)).resolve_left h
  · intro p hp q hq he
    by_cases hpA : p.1 ∈ A <;> by_cases hqA : q.1 ∈ A <;> simp [g, hpA, hqA] at he
    · exact hm.2.1 hp hq he
    · exact hm.2.2 hp hq he

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] [DecidableRel E] in
private theorem exists_cover_size : ∃ t : ℕ, ∃ A B, IsVertexCover E A B ∧ A.card + B.card = t :=
  ⟨_, univ, ∅, fun _ _ _ => Or.inl (mem_univ _), rfl⟩

/-- The least total cardinality of the two parts of a vertex cover. -/
noncomputable def minVertexCoverCard : ℕ := by
  classical
  exact Nat.find (exists_cover_size E)

omit [DecidableEq ι] in
/-- A maximizer can be chosen with at least as many vertices as neighbors.
When the maximum is zero, the empty set has this property. -/
private theorem exists_deficiency_set :
    ∃ S : Finset ι, S.card = (neighborhoodSet E S).card + maxDeficiency E := by
  by_cases h : maxDeficiency E = 0
  · exact ⟨∅, by simp [neighborhoodSet, h]⟩
  obtain ⟨S, _, hS⟩ := exists_mem_eq_sup univ univ_nonempty (deficiency E)
  change maxDeficiency E = S.card - (neighborhoodSet E S).card at hS
  exact ⟨S, by omega⟩

private theorem exists_deficiency_cover :
    ∃ A B, IsVertexCover E A B ∧ A.card + B.card + maxDeficiency E = Fintype.card ι := by
  obtain ⟨S, hS⟩ := exists_deficiency_set E
  refine ⟨univ \ S, neighborhoodSet E S, ?_, ?_⟩
  · intro i j hij
    by_cases hi : i ∈ S
    · exact Or.inr ((mem_neighborhoodSet E).2 ⟨i, hi, hij⟩)
    · exact Or.inl (by simp [hi])
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := S.card_le_univ
    omega

omit [DecidableEq ι] in
/-- Adjoin one universal right vertex for each unit of maximum deficiency.
Discarding the edges to these vertices leaves at least the required number of edges. -/
private theorem exists_large_matching :
    ∃ M, IsMatching E M ∧ Fintype.card ι ≤ M.card + maxDeficiency E := by
  classical
  let d := maxDeficiency E
  let R (i : ι) : κ ⊕ Fin d → Prop := Sum.elim (E i) (fun _ => True)
  obtain ⟨f, hf⟩ := (hall_marriage R).2 (by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp
    have hN : neighborhoodSet R S = (neighborhoodSet E S).disjSum univ := by
      ext (j | c)
      · simp [R]
      · simp [R, (show ∃ i, i ∈ S from ⟨i₀, hi₀⟩)]
    have hd : deficiency E S ≤ d := Finset.le_sup (mem_univ S)
    unfold deficiency at hd
    rw [hN, card_disjSum, card_univ, Fintype.card_fin]
    omega)
  let M := univ.filter (fun p : ι × κ => f p.1 = Sum.inl p.2)
  have memM (p : ι × κ) : p ∈ M ↔ f p.1 = Sum.inl p.2 := by simp [M]
  refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    have h := hf p.1
    rw [(memM p).1 hp] at h
    exact h
  · intro p hp q hq h
    apply Prod.ext h
    exact Sum.inl.inj (((memM p).1 hp).symm.trans ((congrArg f h).trans ((memM q).1 hq)))
  · intro p hp q hq h
    refine Prod.ext (f.injective ?_) h
    rw [(memM p).1 hp, (memM q).1 hq, h]
  · let T := univ.map f
    have hT : T.card = Fintype.card ι := by simp [T]
    have hr : T.toRight.card ≤ d := by simpa using T.toRight.card_le_univ
    have hsub : T.toLeft ⊆ M.image Prod.snd := by
      intro j hj
      obtain ⟨i, _, hi⟩ := mem_map.1 (mem_toLeft.1 hj)
      exact mem_image.2 ⟨(i, j), (memM _).2 hi, rfl⟩
    have hl := (card_le_card hsub).trans card_image_le
    have ht := card_toLeft_add_card_toRight (u := T)
    change Fintype.card ι ≤ M.card + d
    omega

/-- The Hall–Ore deficiency formula, its additive form, and an attaining matching. -/
theorem hall_ore_deficiency :
    maxMatchingCard E = Fintype.card ι - maxDeficiency E ∧
    maxMatchingCard E + maxDeficiency E = Fintype.card ι ∧
    ∃ M, IsMatching E M ∧ M.card = Fintype.card ι - maxDeficiency E := by
  classical
  obtain ⟨A, B, hc, hab⟩ := exists_deficiency_cover E
  obtain ⟨M, hm, hlo⟩ := exists_large_matching E
  have hmax : M.card ≤ maxMatchingCard E :=
    Finset.le_sup (mem_filter.2 ⟨mem_univ _, hm⟩)
  have hub : maxMatchingCard E ≤ A.card + B.card :=
    Finset.sup_le fun _ h => matching_card_le_vertexCover_card E (mem_filter.1 h).2 hc
  exact ⟨by omega, by omega, M, hm, by omega⟩

/-- There exist a matching and a vertex cover of the same size; by weak duality both are optimal. -/
theorem exists_matching_eq_vertexCover :
    ∃ M A B, IsMatching E M ∧ IsVertexCover E A B ∧ M.card = A.card + B.card := by
  obtain ⟨A, B, hc, hab⟩ := exists_deficiency_cover E
  obtain ⟨M, hm, hM⟩ := (hall_ore_deficiency E).2.2
  exact ⟨M, A, B, hm, hc, by omega⟩

/-- The Kőnig–Egerváry theorem for finite bipartite graphs. -/
theorem konig_egervary : maxMatchingCard E = minVertexCoverCard E := by
  classical
  obtain ⟨A, B, hc, hsize⟩ := Nat.find_spec (exists_cover_size E)
  change A.card + B.card = minVertexCoverCard E at hsize
  obtain ⟨C, D, ht, hCD⟩ := exists_deficiency_cover E
  have hlo : minVertexCoverCard E ≤ C.card + D.card :=
    Nat.find_min' (exists_cover_size E) ⟨C, D, ht, rfl⟩
  obtain ⟨_, heq, M, hm, hM⟩ := hall_ore_deficiency E
  have := matching_card_le_vertexCover_card E hm hc
  omega

/-- Every vertex on either side has degree `k`. -/
def IsRegularBipartite (k : ℕ) : Prop :=
  (∀ i : ι, (neighborhood E i).card = k) ∧
  (∀ j : κ, (univ.filter (fun i => E i j)).card = k)

omit [DecidableEq ι] [DecidableEq κ] in
/-- A `k`-regular bipartite graph with `k ≥ 1` has equal part sizes. -/
theorem regular_bipartite_card_eq {k : ℕ} (hk : 1 ≤ k) (h : IsRegularBipartite E k) :
    Fintype.card ι = Fintype.card κ := by
  have he := card_mul_eq_card_mul (s := univ) (t := univ) E
    (fun i _ => h.1 i) (fun j _ => h.2 j)
  simpa using Nat.eq_of_mul_eq_mul_right hk he

omit [DecidableEq ι] in
/-- A `k`-regular bipartite graph with `k ≥ 1` has a perfect matching. -/
theorem regular_bipartite_perfect_matching {k : ℕ} (hk : 1 ≤ k) (h : IsRegularBipartite E k) :
    ∃ f : ι ≃ κ, ∀ i, E i (f i) := by
  obtain ⟨f, hf⟩ := (hall_marriage E).2 (by
    intro S
    let N := neighborhoodSet E S
    refine Nat.le_of_mul_le_mul_right ?_ hk
    apply card_mul_le_card_mul E
    · intro i hi
      have he : N.bipartiteAbove E i = neighborhood E i := by
        ext j
        simp only [mem_bipartiteAbove, mem_neighborhood, and_iff_right_iff_imp]
        exact fun hij => (mem_neighborhoodSet E).2 ⟨i, hi, hij⟩
      rw [he, h.1]
    · intro j _
      rw [← h.2 j]
      exact card_le_card (filter_subset_filter _ (subset_univ S)))
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).2
    ⟨f.injective, regular_bipartite_card_eq E hk h⟩), hf⟩

/-- Removing a perfect matching lowers every degree by one. -/
private theorem regular_delete {k : ℕ} (h : IsRegularBipartite E (k + 1))
    (f : ι ≃ κ) (hf : ∀ i, E i (f i)) :
    IsRegularBipartite (fun i j => E i j ∧ f i ≠ j) k := by
  constructor
  · intro i
    have he : neighborhood (fun i j => E i j ∧ f i ≠ j) i =
        (neighborhood E i).erase (f i) := by
      ext j
      simp [and_comm, eq_comm]
    rw [he, card_erase_of_mem ((mem_neighborhood E).2 (hf i)), h.1]
    omega
  · intro j
    have he : univ.filter (fun i => E i j ∧ f i ≠ j) =
        (univ.filter (fun i => E i j)).erase (f.symm j) := by
      ext i
      simp [← f.eq_symm_apply, and_comm]
    have hm : f.symm j ∈ univ.filter (fun i => E i j) := by simpa using hf (f.symm j)
    rw [he, card_erase_of_mem hm, h.2]
    omega

/-- A regular bipartite graph is the edge-disjoint union of one perfect matching per color. -/
theorem regular_bipartite_edge_coloring (k : ℕ) (h : IsRegularBipartite E k) :
    ∃ f : Fin k → (ι ≃ κ), (∀ c₁ c₂ i, f c₁ i = f c₂ i → c₁ = c₂) ∧
      (∀ i j, E i j ↔ ∃ c : Fin k, f c i = j) := by
  induction k generalizing E with
  | zero =>
    refine ⟨Fin.elim0, fun c => c.elim0, ?_⟩
    intro i j
    have he := card_eq_zero.mp (h.1 i)
    have hj : j ∉ neighborhood E i := by simp [he]
    simpa using hj
  | succ k ih =>
    obtain ⟨f, hf⟩ := regular_bipartite_perfect_matching E (Nat.succ_pos k) h
    obtain ⟨g, hg, hdecomp⟩ := ih _ (regular_delete E h f hf)
    have hne (c : Fin k) (i : ι) : f i ≠ g c i := ((hdecomp i _).2 ⟨c, rfl⟩).2
    refine ⟨Fin.cases f g, ?_, ?_⟩
    · intro a b i
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp
      · exact fun he => (hne b' i he).elim
      · exact fun he => (hne a' i he.symm).elim
      · exact fun he => congrArg Fin.succ (hg a' b' i he)
    · intro i j
      constructor
      · intro hij
        by_cases he : f i = j
        · exact ⟨0, he⟩
        · obtain ⟨c, hc⟩ := (hdecomp i j).1 ⟨hij, he⟩
          exact ⟨c.succ, hc⟩
      · rintro ⟨c, hc⟩
        revert hc
        refine Fin.cases ?_ (fun c' => ?_) c
        · exact fun he => he ▸ hf i
        · exact fun he => ((hdecomp i j).2 ⟨c', he⟩).1

end Bipartite

section Matrices

variable {n : ℕ}

/-- A doubly stochastic matrix has nonnegative entries and unit row and column sums. -/
def IsDoublyStochastic (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

/-- The permutation matrix with its unit entry in row `i` at column `σ i`. -/
def permMatrix (σ : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j => if σ i = j then 1 else 0)

/-- Helper: the number of strictly positive entries of `P`. -/
noncomputable def supportCard (P : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  (univ.filter (fun p : Fin n × Fin n => 0 < P p.1 p.2)).card

/-- The mass in a collection of rows is bounded by the mass in its neighboring columns. -/
private theorem scaled_exists_perm_support {P : Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hs : 0 < s) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = s) (hc : ∀ j, ∑ i, P i j = s) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < P i (σ i) := by
  classical
  let E (i j : Fin n) := 0 < P i j
  obtain ⟨f, hf⟩ := (hall_marriage E).2 (by
    intro S
    let N := neighborhoodSet E S
    have hrow (i : Fin n) (hi : i ∈ S) : ∑ j ∈ N, P i j = s := by
      rw [← hr i]
      apply sum_subset (subset_univ _)
      intro j _ hj
      exact le_antisymm (le_of_not_gt (fun hp => hj ((mem_neighborhoodSet E).2 ⟨i, hi, hp⟩)))
        (hP i j)
    have mass : (S.card : ℝ) * s ≤ (N.card : ℝ) * s := calc
      (S.card : ℝ) * s = ∑ i ∈ S, ∑ j ∈ N, P i j := by
        rw [sum_congr rfl hrow]
        simp
      _ ≤ ∑ i, ∑ j ∈ N, P i j :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => sum_nonneg fun j _ => hP i j
      _ = (N.card : ℝ) * s := by
        rw [Finset.sum_comm (f := fun i j => P i j)]
        simp [hc]
    exact_mod_cast le_of_mul_le_mul_right mass hs)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp f.injective), hf⟩

/-- The positive support of a doubly stochastic matrix contains a permutation. -/
theorem doublyStochastic_exists_perm_support {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDoublyStochastic P) : ∃ σ : Equiv.Perm (Fin n), ∀ i, 0 < P i (σ i) :=
  scaled_exists_perm_support zero_lt_one h.1 h.2.1 h.2.2

/-- Every nonnegative matrix with common row and column sum `s ≥ 0` is a nonnegative linear
combination of permutation matrices with total weight `s`. -/
theorem birkhoff_von_neumann_scaled (P : Matrix (Fin n) (Fin n) ℝ) (s : ℝ)
    (hs : 0 ≤ s) (hP : ∀ i j, 0 ≤ P i j)
    (hr : ∀ i, ∑ j, P i j = s) (hc : ∀ j, ∑ i, P i j = s) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin n)),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t = s) ∧ P = ∑ t, w t • permMatrix (σ t) := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hempty | hnonempty
  · exact ⟨1, fun _ => s, fun _ => Equiv.refl _, fun _ => hs, by simp, Subsingleton.elim _ _⟩
  generalize hd : supportCard P = d
  induction d using Nat.strong_induction_on generalizing P s with
  | h d ih =>
    rcases eq_or_lt_of_le hs with rfl | hspos
    · have hz : P = 0 := by
        ext i j
        have hij := single_le_sum (fun j _ => hP i j) (mem_univ j)
        rw [hr] at hij
        exact le_antisymm hij (hP i j)
      exact ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, by simp, by simpa using hz⟩
    obtain ⟨π, hπ⟩ := scaled_exists_perm_support hspos hP hr hc
    let m := univ.inf' univ_nonempty (fun i => P i (π i))
    have hm : 0 < m := (lt_inf'_iff _).2 fun i _ => hπ i
    have hmin (i : Fin n) : m ≤ P i (π i) := inf'_le _ (mem_univ i)
    obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' univ_nonempty (fun i => P i (π i))
    change m = P a (π a) at ha
    have hms : m ≤ s := calc
      m ≤ P a (π a) := hmin a
      _ ≤ ∑ j, P a j := single_le_sum (fun j _ => hP a j) (mem_univ _)
      _ = s := hr a
    let Q := P - m • permMatrix π
    have entry (i j : Fin n) : Q i j = P i j - (if π i = j then m else 0) := by
      simp [Q, permMatrix, mul_ite]
    have hQ (i j : Fin n) : 0 ≤ Q i j := by
      rw [entry]
      split
      · next he => exact sub_nonneg.mpr (he ▸ hmin i)
      · simpa using hP i j
    have hQr (i : Fin n) : ∑ j, Q i j = s - m := by simp [entry, sum_sub_distrib, hr]
    have hQc (j : Fin n) : ∑ i, Q i j = s - m := by
      simp [entry, ← π.eq_symm_apply, sum_sub_distrib, hc]
    have hlt : supportCard Q < d := by
      rw [← hd]
      apply card_lt_card
      refine (ssubset_iff_of_subset ?_).2 ?_
      · intro p hp
        have hp' := (mem_filter.1 hp).2
        change 0 < Q p.1 p.2 at hp'
        rw [entry] at hp'
        apply mem_filter.2 ⟨mem_univ _, ?_⟩
        split at hp' <;> linarith
      · exact ⟨(a, π a), mem_filter.2 ⟨mem_univ _, hπ a⟩, by simp [entry, ← ha]⟩
    obtain ⟨k, w, σ, hw, hsum, hrepr⟩ := ih _ hlt Q (s - m) (sub_nonneg.2 hms) hQ hQr hQc rfl
    refine ⟨k + 1, Fin.cases m w, Fin.cases π σ, ?_, ?_, ?_⟩
    · exact Fin.cases hm.le hw
    · simp [Fin.sum_univ_succ, hsum]
    · rw [Fin.sum_univ_succ]
      change P = m • permMatrix π + ∑ t, w t • permMatrix (σ t)
      rw [← hrepr, add_comm]
      exact (sub_add_cancel P _).symm

/-- The Birkhoff–von Neumann decomposition of a doubly stochastic matrix. -/
theorem birkhoff_von_neumann {P : Matrix (Fin n) (Fin n) ℝ} (h : IsDoublyStochastic P) :
    ∃ (k : ℕ) (w : Fin k → ℝ) (σ : Fin k → Equiv.Perm (Fin n)),
      (∀ t, 0 ≤ w t) ∧ (∑ t, w t = 1) ∧ P = ∑ t, w t • permMatrix (σ t) :=
  birkhoff_von_neumann_scaled P 1 zero_le_one h.1 h.2.1 h.2.2

/-- Every doubly stochastic matrix belongs to the convex hull of the permutation matrices. -/
theorem birkhoff_von_neumann_convexHull {P : Matrix (Fin n) (Fin n) ℝ}
    (h : IsDoublyStochastic P) : P ∈ convexHull ℝ (Set.range (permMatrix (n := n))) := by
  obtain ⟨k, w, σ, hw, hsum, hrepr⟩ := birkhoff_von_neumann h
  exact mem_convexHull_of_exists_fintype w (fun t => permMatrix (σ t)) hw hsum
    (fun t => ⟨σ t, rfl⟩) hrepr.symm

end Matrices

end HallKonigBipartiteCore
