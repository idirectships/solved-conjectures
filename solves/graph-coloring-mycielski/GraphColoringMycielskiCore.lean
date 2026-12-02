import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace GraphColoringMycielskiCore

/-!
# Clique, independence, degeneracy, and Mycielski bounds for graph coloring

Cliques and independent sets give lower bounds on the number of colors (packaged in
`FundamentalBounds` via Mathlib's clique and independence lemmas). A degeneracy ordering
gives an upper bound `d + 1`, sharpened to `Δ` for connected non-regular graphs. Iterating
Mycielski's construction yields finite triangle-free graphs that admit no `Fin k`-coloring
for any prescribed `k`.
-/

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

section FundamentalBounds

variable {k m : ℕ} {K : Finset V}

/-- A clique in a graph with a `Fin k`-coloring has at most `k` vertices. -/
theorem clique_card_le_of_coloring (c : G.Coloring (Fin k)) (hK : G.IsClique (K : Set V)) :
    K.card ≤ k :=
  hK.card_le_of_colorable ⟨c⟩

/-- An `m`-clique in a `k`-colorable graph satisfies `m ≤ k`. -/
theorem isNClique_le_of_colorable (hc : G.Colorable k) (hK : G.IsNClique m K) : m ≤ k :=
  hK.card_eq ▸ hK.isClique.card_le_of_colorable hc

/-- Clique size is a lower bound on the chromatic number. -/
theorem clique_card_le_chromaticNumber (hK : G.IsClique (K : Set V)) :
    (K.card : ℕ∞) ≤ G.chromaticNumber :=
  hK.card_le_chromaticNumber

/-- The clique number of a `k`-colorable graph is at most `k`. -/
theorem cliqueNum_le_of_colorable (hc : G.Colorable k) : G.cliqueNum ≤ k := by
  obtain ⟨_, hK⟩ := G.exists_isNClique_cliqueNum
  exact isNClique_le_of_colorable hc hK

/-- Each color class of a proper coloring is an independent set. -/
theorem colorClass_isIndepSet (c : G.Coloring (Fin k)) (i : Fin k) :
    G.IsIndepSet {v : V | c v = i} :=
  c.isIndepSet_colorClass i

/-- If every independent set has at most `α` vertices, a `k`-colorable finite graph has at
most `k * α` vertices. -/
theorem card_le_mul_indep_of_coloring [Fintype V] (c : G.Coloring (Fin k)) {α : ℕ}
    (bound : ∀ s : Finset V, G.IsIndepSet (s : Set V) → s.card ≤ α) :
    Fintype.card V ≤ k * α := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (by simpa using h)
  exact hi.not_ge (bound _ (by simpa using colorClass_isIndepSet c i))

/-- A finite `k`-colorable graph satisfies `|V| ≤ k * G.indepNum`. -/
theorem card_le_mul_indepNum_of_colorable [Fintype V] (hc : G.Colorable k) :
    Fintype.card V ≤ k * G.indepNum := by
  obtain ⟨c⟩ := hc
  exact card_le_mul_indep_of_coloring c fun _ hs ↦ hs.card_le_indepNum

end FundamentalBounds

section Degeneracy

open Classical in
/-- The indices `j < i` whose vertex `e j` is adjacent to `e i` in `G`. -/
noncomputable abbrev earlierNeighbors {n : ℕ} (G : SimpleGraph V)
    (e : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j < i ∧ G.Adj (e j) (e i)

/-- `G` is `d`-degenerate if its vertices can be ordered so that each has at most `d`
earlier neighbors. This ordering characterization is the definition used here (equivalence
with the minimum-degree subgraph characterization is not proved). Requires `Fintype V`. -/
def IsDegenerate [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ e : Fin (Fintype.card V) ≃ V, ∀ i, (earlierNeighbors G e i).card ≤ d

private theorem mem_earlierNeighbors {n : ℕ} {e : Fin n ≃ V} {i j : Fin n} :
    j ∈ earlierNeighbors G e i ↔ j < i ∧ G.Adj (e j) (e i) := by
  classical
  simp [earlierNeighbors]

variable {d : ℕ}

/-- Extend a coloring one index at a time. Values past the prefix are arbitrary. -/
private theorem color_prefix {n : ℕ} (e : Fin n ≃ V)
    (bound : ∀ i, (earlierNeighbors G e i).card ≤ d) (m : ℕ) (hm : m ≤ n) :
    ∃ f : Fin n → Fin (d + 1), ∀ i j, i < j → j.val < m → G.Adj (e i) (e j) → f i ≠ f j := by
  classical
  induction m with
  | zero => exact ⟨fun _ ↦ 0, fun _ _ _ hj ↦ (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨f, hf⟩ := ih (by omega)
    let v : Fin n := ⟨m, hm⟩
    let earlier := earlierNeighbors G e v
    have hcard : (earlier.image f).card < (Finset.univ : Finset (Fin (d + 1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans (bound v))
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨fun j ↦ if j = v then a else f j, ?_⟩
    intro i j hij hj hadj
    have hiv : i ≠ v := by
      intro he
      subst i
      exact (Nat.not_lt_of_ge (Nat.le_of_lt_succ hj)) (show m < j.val from hij)
    by_cases hjv : j = v
    · subst j
      simp only [ite_eq_right hiv]
      intro he
      apply ha
      exact Finset.mem_image.mpr ⟨i, mem_earlierNeighbors.mpr ⟨hij, hadj⟩, he⟩
    · have hjm : j.val < m := by
        have hne : j.val ≠ m := fun h ↦ hjv (Fin.ext h)
        omega
      simpa only [ite_eq_right hiv, ite_eq_right hjv] using hf i j hij hjm hadj

variable [Fintype V]

/-- A `d`-degenerate finite graph is `(d + 1)`-colorable (by greedy coloring along the
degeneracy ordering). -/
theorem colorable_of_isDegenerate (h : IsDegenerate G d) : G.Colorable (d + 1) := by
  obtain ⟨e, bound⟩ := h
  obtain ⟨f, hf⟩ := color_prefix e bound _ le_rfl
  refine ⟨Coloring.mk (fun v ↦ f (e.symm v)) ?_⟩
  intro v w hadj
  have hd : G.Adj (e (e.symm v)) (e (e.symm w)) := by simpa
  rcases lt_trichotomy (e.symm v) (e.symm w) with hlt | heq | hgt
  · exact hf _ _ hlt (e.symm w).isLt hd
  · exact (hadj.ne (e.symm.injective heq)).elim
  · exact (hf _ _ hgt (e.symm v).isLt hd.symm).symm

variable [DecidableRel G.Adj]

private theorem earlier_map_subset {n : ℕ} (e : Fin n ≃ V) (i : Fin n) :
    (earlierNeighbors G e i).map e.toEmbedding ⊆ G.neighborFinset (e i) := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hv
  exact (G.mem_neighborFinset _ _).mpr (mem_earlierNeighbors.mp hj).2.symm

/-- Every finite graph is `G.maxDegree`-degenerate. -/
theorem isDegenerate_maxDegree : IsDegenerate G G.maxDegree := by
  let e := (Fintype.equivFin V).symm
  refine ⟨e, fun i ↦ ?_⟩
  have h := Finset.card_le_card (earlier_map_subset (G := G) e i)
  rw [Finset.card_map, G.card_neighborFinset_eq_degree] at h
  exact h.trans (G.degree_le_maxDegree _)

/-- Every finite graph is `(G.maxDegree + 1)`-colorable (`χ(G) ≤ Δ(G) + 1`). -/
theorem colorable_maxDegree_add_one : G.Colorable (G.maxDegree + 1) :=
  colorable_of_isDegenerate isDegenerate_maxDegree

/-- If `G` is connected and some vertex has degree strictly below `G.maxDegree`, then `G`
is `G.maxDegree`-colorable. This is the non-regular case (strictly weaker than Brooks'
theorem, which also handles regular graphs other than cliques and odd cycles).
Proof: in decreasing distance order from that root vertex, every non-root vertex has a
later neighbor along a shortest walk to the root, while the root itself has degree below
the maximum. -/
theorem colorable_maxDegree_of_connected_exists_lt (conn : G.Connected)
    (h : ∃ v₀ : V, G.degree v₀ < G.maxDegree) : G.Colorable G.maxDegree := by
  classical
  obtain ⟨root, hroot⟩ := h
  let e₀ := (Fintype.equivFin V).symm
  let key := fun i ↦ OrderDual.toDual (G.dist root (e₀ i))
  let e := (Tuple.sort key).trans e₀
  have sorted : Antitone (fun i ↦ G.dist root (e i)) := Tuple.monotone_sort key
  have degenerate : IsDegenerate G (G.maxDegree - 1) := by
    refine ⟨e, fun i ↦ ?_⟩
    have hsub := earlier_map_subset (G := G) e i
    by_cases hi : e i = root
    · have hle := Finset.card_le_card hsub
      rw [Finset.card_map, G.card_neighborFinset_eq_degree, hi] at hle
      omega
    · obtain ⟨p, hp⟩ := conn.exists_walk_length_eq_dist root (e i)
      have hn : ¬p.Nil := Walk.not_nil_of_ne (Ne.symm hi)
      have closer : G.dist root p.penultimate < G.dist root (e i) := by
        have := G.dist_le p.dropLast
        have := Walk.length_dropLast_add_one hn
        omega
      have hstrict := (Finset.ssubset_iff_of_subset hsub).2 (by
        refine ⟨p.penultimate, (G.mem_neighborFinset _ _).mpr (p.adj_penultimate hn).symm, ?_⟩
        intro hw
        obtain ⟨j, hj, hej⟩ := Finset.mem_map.mp hw
        have hdist := sorted (mem_earlierNeighbors.mp hj).1.le
        change e j = p.penultimate at hej
        exact closer.not_ge (hej ▸ hdist))
      have hlt := Finset.card_lt_card hstrict
      rw [Finset.card_map, G.card_neighborFinset_eq_degree] at hlt
      have := G.degree_le_maxDegree (e i)
      omega
  simpa [Nat.sub_add_cancel (show 1 ≤ G.maxDegree by omega)] using
    colorable_of_isDegenerate degenerate

end Degeneracy

section Mycielski

/-- The Mycielskian of `G`. Vertices are `inl v` (originals), `inr (inl v)` (the shadow
of `v`), and one apex `inr (inr ())`. Originals keep their `G`-edges, the shadow of `u` is
adjacent to the original `G`-neighbors of `u` (not to `u` itself), and the apex is adjacent
to every shadow; shadows are pairwise non-adjacent and no original is adjacent to the apex. -/
def mycielski (G : SimpleGraph V) : SimpleGraph (V ⊕ V ⊕ Unit) where
  Adj
    | .inl u, .inl v | .inl u, .inr (.inl v) | .inr (.inl u), .inl v => G.Adj u v
    | .inr (.inl _), .inr (.inr _) | .inr (.inr _), .inr (.inl _) => True
    | _, _ => False
  symm := by
    constructor
    rintro (u | u | u) (v | v | v) huv <;> first | exact huv.symm | exact huv
  loopless := by
    constructor
    rintro (u | u | u) <;> first | exact G.loopless.irrefl u | exact id

/-- The Mycielskian of a triangle-free graph is triangle-free. -/
theorem mycielski_cliqueFree_three (hG : G.CliqueFree 3) : (mycielski G).CliqueFree 3 := by
  classical
  have noTriangle (a b c : V) (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) :
      False := hG _ (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  rcases x with x | x | x <;> rcases y with y | y | y <;> rcases z with z | z | z <;>
    first | exact hxy | exact hxz | exact hyz | exact noTriangle _ _ _ hxy hxz hyz

/-- If the Mycielskian of `G` is `(k + 1)`-colorable, then `G` is `k`-colorable.
Proof: replace each original vertex of the apex color by its shadow's color, then delete
the apex color from the palette. -/
theorem colorable_of_mycielski_colorable {k : ℕ} (hc : (mycielski G).Colorable (k + 1)) :
    G.Colorable k := by
  obtain ⟨c⟩ := hc
  let apex := c (.inr (.inr ()))
  let orig := fun v : V ↦ c (.inl v)
  let shadow := fun v : V ↦ c (.inr (.inl v))
  have hshadow (v : V) : shadow v ≠ apex := c.valid (show (mycielski G).Adj _ _ from trivial)
  let f (v : V) : {i : Fin (k + 1) // i ≠ apex} :=
    if h : orig v = apex then ⟨shadow v, hshadow v⟩ else ⟨orig v, h⟩
  refine ⟨Coloring.mk (fun v ↦ (finSuccAboveEquiv apex).symm (f v)) ?_⟩
  intro u v huv heq
  have he := congrArg Subtype.val ((finSuccAboveEquiv apex).symm.injective heq)
  have hoo : orig u ≠ orig v := c.valid (show (mycielski G).Adj _ _ from huv)
  have hso : shadow u ≠ orig v := c.valid (show (mycielski G).Adj _ _ from huv)
  have hos : orig u ≠ shadow v := c.valid (show (mycielski G).Adj _ _ from huv)
  by_cases hu : orig u = apex <;> by_cases hv : orig v = apex
  · exact hoo (hu.trans hv.symm)
  · exact hso (by simpa [f, hu, hv] using he)
  · exact hos (by simpa [f, hu, hv] using he)
  · exact hoo (by simpa [f, hu, hv] using he)

/-- If `G` admits no `Fin k`-coloring, its Mycielskian admits no `Fin (k + 1)`-coloring. -/
theorem not_colorable_mycielski {k : ℕ} (h : IsEmpty (G.Coloring (Fin k))) :
    IsEmpty ((mycielski G).Coloring (Fin (k + 1))) :=
  ⟨fun c ↦ (colorable_of_mycielski_colorable ⟨c⟩).elim h.false⟩

/-- For every `k : ℕ`, there exists a finite triangle-free graph that admits no
`Fin k`-coloring (hence has chromatic number strictly greater than `k`). -/
theorem exists_triangleFree_not_colorable (k : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 3 ∧ IsEmpty (G.Coloring (Fin k)) := by
  induction k with
  | zero =>
    exact ⟨1, ⊥, cliqueFree_bot (by decide), ⟨fun c ↦ Fin.elim0 (c 0)⟩⟩
  | succ k ih =>
    obtain ⟨n, G, htri, hcolor⟩ := ih
    let e : Fin (2 * n + 1) ≃ Fin n ⊕ Fin n ⊕ Unit :=
      (Fintype.equivFinOfCardEq (by simp [two_mul, Nat.add_assoc])).symm
    let iso := SimpleGraph.Iso.comap e (mycielski G)
    refine ⟨2 * n + 1, (mycielski G).comap e,
      (mycielski_cliqueFree_three htri).comap iso.isContained, ?_⟩
    exact ⟨fun c ↦ (not_colorable_mycielski hcolor).false (c.comp iso.symm.toHom)⟩

end Mycielski

end GraphColoringMycielskiCore
