import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
namespace OreDiracHamiltonianCore

/-!
# Ore's Theorem, Dirac's Theorem, and Bondy–Chvátal Edge-Addition Invariance

Main results:
- `addEdge_cycle_iff`: Bondy–Chvátal edge-addition invariance (`deg u + deg v ≥ |V|` preserves
  Hamiltonicity when adding a non-edge `{u, v}`).
- `ore_theorem`: Ore's theorem (`deg u + deg v ≥ |V|` for all non-adjacent `u ≠ v` implies a
  Hamiltonian cycle for `|V| ≥ 3`).
- `dirac_theorem`: Dirac's theorem (`2 * deg v ≥ |V|` for all `v` implies a Hamiltonian cycle
  for `|V| ≥ 3`).
- `completeBipartiteGraph_card`, `completeBipartiteGraph_degree_ge`,
  `completeBipartiteGraph_no_cycle`: sharpness of Dirac's bound via `K_{m, m+1}`
  (`|V| = 2m + 1`, minimum degree `m`, no Hamiltonian cycle).

Hamiltonian paths and cycles are represented as bijections `p : Fin n → V` with consecutive
adjacency (wrapping via `nextIdx` for cycles). For `n < 3`, this index-based predicate has the
usual small-order conventions (`n = 0` vacuous, `n = 1` impossible by irreflexivity, `n = 2`
traverses one edge twice); all main theorems require `3 ≤ Fintype.card V`, where it coincides
with the standard graph-theoretic definition of a Hamiltonian cycle.
-/

variable {V : Type*} {n : ℕ}

/-- Cyclic successor on `Fin n`, wrapping `n - 1` back to `0`. -/
def nextIdx {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

/-- A bijection `p : Fin n → V` whose consecutive vertices are adjacent in `G`. -/
def IsHamiltonianPath (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) : Prop :=
  Function.Bijective p ∧ ∀ i : Fin n, (hi : i.1 + 1 < n) → G.Adj (p i) (p ⟨i.1 + 1, hi⟩)

/-- A bijection `p : Fin n → V` whose cyclically consecutive vertices are adjacent in `G`.
Agrees with the standard graph-theoretic Hamiltonian cycle for `3 ≤ n`. -/
def IsHamiltonianCycle (G : SimpleGraph V) {n : ℕ} (p : Fin n → V) : Prop :=
  Function.Bijective p ∧ ∀ i : Fin n, G.Adj (p i) (p (nextIdx i))

/-- `G` admits a Hamiltonian path on all vertices. -/
def HasHamiltonianPath [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ p : Fin (Fintype.card V) → V, IsHamiltonianPath G p

/-- `G` admits a Hamiltonian cycle on all vertices. -/
def HasHamiltonianCycle [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ p : Fin (Fintype.card V) → V, IsHamiltonianCycle G p

private theorem next_of_lt (i : Fin n) (hi : i.val + 1 < n) :
    nextIdx i = ⟨i.val + 1, hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

private theorem next_of_last (i : Fin n) (hi : i.val + 1 = n) :
    nextIdx i = ⟨0, by omega⟩ := by
  apply Fin.ext
  simp [nextIdx, hi]

private theorem next_eq_add [NeZero n] (i : Fin n) : nextIdx i = i + 1 := by
  apply Fin.ext
  simp [nextIdx, Fin.add_def, Nat.add_mod_mod]

private theorem next_eq_rotate (i : Fin n) : nextIdx i = finRotate n i := by
  let := i.neZero
  rw [finRotate_apply, next_eq_add]

/-- Every complete graph on at least 3 vertices has a Hamiltonian cycle. -/
theorem complete_hasHamiltonianCycle [Fintype V] (hn : 3 ≤ Fintype.card V) :
    HasHamiltonianCycle (⊤ : SimpleGraph V) := by
  let e := (Fintype.equivFin V).symm
  refine ⟨e, e.bijective, fun i ↦ ?_⟩
  apply e.injective.ne
  by_cases hi : i.val + 1 < Fintype.card V
  · rw [next_of_lt i hi]
    exact fun h ↦ by have := congrArg Fin.val h; simp at this
  · rw [next_of_last i (by omega)]
    exact fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega

theorem IsHamiltonianCycle.mono {G H : SimpleGraph V} {p : Fin n → V}
    (hp : IsHamiltonianCycle G p) (h : G ≤ H) : IsHamiltonianCycle H p :=
  ⟨hp.1, fun i ↦ h (hp.2 i)⟩

theorem HasHamiltonianCycle.mono [Fintype V] {G H : SimpleGraph V}
    (hc : HasHamiltonianCycle G) (h : G ≤ H) : HasHamiltonianCycle H := by
  obtain ⟨p, hp⟩ := hc
  exact ⟨p, hp.mono h⟩

private theorem rotate_next (k i : Fin n) :
    finCycle k (nextIdx i) = nextIdx (finCycle k i) := by
  let := i.neZero
  simp only [finCycle_apply, next_eq_add]
  ac_rfl

theorem IsHamiltonianCycle.rotate {G : SimpleGraph V} {p : Fin n → V}
    (hp : IsHamiltonianCycle G p) (k : Fin n) :
    IsHamiltonianCycle G (p ∘ finCycle k) := by
  refine ⟨hp.1.comp (finCycle k).bijective, fun i ↦ ?_⟩
  simpa only [Function.comp_apply, rotate_next] using hp.2 (finCycle k i)

theorem IsHamiltonianCycle.startAt {G : SimpleGraph V} {p : Fin n → V}
    (hp : IsHamiltonianCycle G p) (v : V) (hn : 0 < n) :
    ∃ q : Fin n → V, IsHamiltonianCycle G q ∧ q ⟨0, hn⟩ = v := by
  obtain ⟨k, rfl⟩ := hp.1.2 v
  let := k.neZero
  refine ⟨_, hp.rotate k, ?_⟩
  change p ((0 : Fin n) + k) = p k
  rw [zero_add]

/-- Cut at the specified edge and start the path at the following vertex. -/
theorem IsHamiltonianCycle.cutEdge {G : SimpleGraph V} {p : Fin n → V}
    (hp : IsHamiltonianCycle G p) (hn : 3 ≤ n) (k : Fin n) :
    ∃ q : Fin n → V, q ⟨0, by omega⟩ = p (nextIdx k) ∧
      q ⟨n - 1, by omega⟩ = p k ∧
      IsHamiltonianPath (G.deleteEdges {s(p (nextIdx k), p k)}) q := by
  let := k.neZero
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let r := finCycle (nextIdx k)
  have ha : r a = nextIdx k := by
    change (0 : Fin n) + nextIdx k = nextIdx k
    rw [zero_add]
  have hb : r b = k := by
    apply (finRotate n).injective
    rw [← next_eq_rotate, ← next_eq_rotate, ← rotate_next]
    exact (congrArg r (next_of_last b (by dsimp [b]; omega))).trans ha
  let q := p ∘ r
  have hc : IsHamiltonianCycle G q := hp.rotate _
  refine ⟨q, congrArg p ha, congrArg p hb, hc.1, fun i hi ↦ ?_⟩
  apply SimpleGraph.deleteEdges_adj.mpr
  refine ⟨next_of_lt i hi ▸ hc.2 i, ?_⟩
  rw [← ha, ← hb]
  change s(q i, q ⟨i.val + 1, hi⟩) ∉ ({s(q a, q b)} : Set (Sym2 V))
  rw [Set.mem_singleton_iff, Sym2.eq_iff]
  rintro (⟨h, h'⟩ | ⟨h, _⟩)
  · have h₁ := congrArg Fin.val (hc.1.1 h)
    have h₂ := congrArg Fin.val (hc.1.1 h')
    dsimp [a, b] at h₁ h₂
    omega
  · have h₁ := congrArg Fin.val (hc.1.1 h)
    dsimp [b] at h₁
    omega

/-- Count both endpoint neighborhoods on the index set. The last index belongs to
neither set, so the degree bound forces an index common to both. -/
theorem pigeonhole_crossover [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ n) (hcard : n = Fintype.card V) {p : Fin n → V}
    (hp : IsHamiltonianPath G p)
    (hd : Fintype.card V ≤ G.degree (p ⟨0, by omega⟩) + G.degree (p ⟨n - 1, by omega⟩)) :
    G.Adj (p ⟨0, by omega⟩) (p ⟨n - 1, by omega⟩) ∨
      ∃ i : Fin n, ∃ hi : i.val + 1 < n,
        G.Adj (p ⟨0, by omega⟩) (p ⟨i.val + 1, hi⟩) ∧ G.Adj (p i) (p ⟨n - 1, by omega⟩) := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  let e := Equiv.ofBijective p hp.1
  let f := (finRotate n).trans e
  let A := (G.neighborFinset (p a)).map f.symm.toEmbedding
  let B := (G.neighborFinset (p b)).map e.symm.toEmbedding
  have memA (i : Fin n) : i ∈ A ↔ G.Adj (p a) (p (nextIdx i)) := by
    rw [Finset.mem_map_equiv, Equiv.symm_symm, SimpleGraph.mem_neighborFinset, next_eq_rotate]
    rfl
  have memB (i : Fin n) : i ∈ B ↔ G.Adj (p b) (p i) := by
    simp [B, e, Finset.mem_map_equiv]
  have hb : nextIdx b = a := next_of_last b (by dsimp [b]; omega)
  have hsmall : (A ∪ B).card < n := by
    have hs : A ∪ B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun h ↦ by
      have hm : b ∈ A ∪ B := h ▸ Finset.mem_univ _
      simp [memA, memB, hb] at hm
    simpa using Finset.card_lt_card hs
  have hover : ¬ Disjoint A B := by
    intro h
    rw [Finset.card_union_of_disjoint h] at hsmall
    simp only [A, B, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree] at hsmall
    exact (Nat.not_lt_of_ge (hcard.trans_le hd)) hsmall
  obtain ⟨i, hiA, hiB⟩ := Finset.not_disjoint_iff.mp hover
  have hA := (memA i).mp hiA
  have hi : i.val + 1 < n := by
    by_contra! h
    have hib : i = b := Fin.ext (by dsimp [b]; omega)
    exact G.irrefl (by simpa only [hib, hb] using hA)
  exact Or.inr ⟨i, hi, next_of_lt i hi ▸ hA, ((memB i).mp hiB).symm⟩

/-- Reverse the indices strictly after the cut. -/
def reverseSuffix (k j : Fin n) : Fin n :=
  if _h : j.val ≤ k.val then j else ⟨n + k.val - j.val, by omega⟩

private theorem reverseSuffix_val (k j : Fin n) :
    (reverseSuffix k j).val = if j.val ≤ k.val then j.val else n + k.val - j.val := by
  unfold reverseSuffix
  split <;> rfl

private theorem reverseSuffix_involutive (k : Fin n) : Function.Involutive (reverseSuffix k) := by
  intro j
  apply Fin.ext
  simp only [reverseSuffix_val]
  split_ifs <;> omega

private theorem adj_of_step {G : SimpleGraph V} {p : Fin n → V}
    (hp : IsHamiltonianPath G p) {i j : Fin n} (h : i.val + 1 = j.val) : G.Adj (p i) (p j) := by
  have hi : i.val + 1 < n := h ▸ j.isLt
  have he : (⟨i.val + 1, hi⟩ : Fin n) = j := Fin.ext h
  exact he ▸ hp.2 i hi

theorem cycle_of_crossover {G : SimpleGraph V} {p : Fin n → V} (hp : IsHamiltonianPath G p)
    (k : Fin n) (hk : k.val + 1 < n)
    (hhead : G.Adj (p ⟨0, by omega⟩) (p ⟨k.val + 1, hk⟩))
    (htail : G.Adj (p k) (p ⟨n - 1, by omega⟩)) :
    IsHamiltonianCycle G (p ∘ reverseSuffix k) := by
  refine ⟨hp.1.comp (reverseSuffix_involutive k).bijective, fun j ↦ ?_⟩
  change G.Adj (p (reverseSuffix k j)) (p (reverseSuffix k (nextIdx j)))
  by_cases hj : j.val + 1 < n
  · rw [next_of_lt j hj]
    rcases lt_trichotomy j.val k.val with h | h | h
    · apply adj_of_step hp
      simp only [reverseSuffix_val]
      split_ifs <;> omega
    · convert htail using 2 <;> apply Fin.ext <;> simp only [reverseSuffix_val] <;>
        split_ifs <;> omega
    · apply SimpleGraph.Adj.symm
      apply adj_of_step hp
      simp only [reverseSuffix_val]
      split_ifs <;> omega
  · rw [next_of_last j (by omega)]
    convert hhead.symm using 2 <;> apply Fin.ext <;> simp only [reverseSuffix_val] <;>
      split_ifs <;> omega

theorem cycle_of_endpoint_degree_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ n) (hcard : n = Fintype.card V) {p : Fin n → V} (hp : IsHamiltonianPath G p)
    (hd : Fintype.card V ≤ G.degree (p ⟨0, by omega⟩) + G.degree (p ⟨n - 1, by omega⟩)) :
    HasHamiltonianCycle G := by
  subst n
  rcases pigeonhole_crossover G hn rfl hp hd with hadj | ⟨k, hk, hhead, htail⟩
  · refine ⟨p, hp.1, fun i ↦ ?_⟩
    by_cases hi : i.val + 1 < Fintype.card V
    · rw [next_of_lt i hi]
      exact hp.2 i hi
    · rw [next_of_last i (by omega)]
      have hil : i = ⟨Fintype.card V - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [← hil] using hadj.symm
  · exact ⟨_, cycle_of_crossover hp k hk hhead htail⟩

/-- Adjoin the edge `{u, v}` to `G` (the Bondy–Chvátal closure step). -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}

/-- Bondy–Chvátal edge-addition invariance: adding a non-edge `{u, v}` whose endpoints satisfy
`deg u + deg v ≥ |V|` does not change whether `G` has a Hamiltonian cycle. -/
theorem addEdge_cycle_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (hn : 3 ≤ Fintype.card V) (hne : u ≠ v) (hna : ¬ G.Adj u v)
    (hd : Fintype.card V ≤ G.degree u + G.degree v) :
    HasHamiltonianCycle (addEdge G u v) ↔ HasHamiltonianCycle G := by
  classical
  refine ⟨?_, fun hc ↦ hc.mono (G.lt_sup_edge u v hne hna).le⟩
  rintro ⟨p, hp⟩
  by_cases hall : ∀ i, G.Adj (p i) (p (nextIdx i))
  · exact ⟨p, hp.1, hall⟩
  push Not at hall
  obtain ⟨k, hk⟩ := hall
  have he := (hp.2 k).resolve_left hk
  have huv := (SimpleGraph.edge_adj u v _ _).mp he
  obtain ⟨q, hfirst, hlast, hpath⟩ := hp.cutEdge hn k
  have hedge : s(p (nextIdx k), p k) = s(u, v) :=
    Sym2.eq_iff.mpr (huv.1.elim (fun h ↦ Or.inr h.symm) (fun h ↦ Or.inl h.symm))
  have hq : IsHamiltonianPath G q := by
    refine ⟨hpath.1, fun i hi ↦ ?_⟩
    have hadj := SimpleGraph.deleteEdges_adj.mp (hpath.2 i hi)
    rw [hedge, Set.mem_singleton_iff] at hadj
    exact hadj.1.resolve_right fun h ↦ hadj.2 ((SimpleGraph.adj_edge ..).mp h).1.symm
  apply cycle_of_endpoint_degree_sum G hn rfl hq
  rw [hfirst, hlast]
  rcases huv.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rwa [Nat.add_comm]
  · exact hd

/-- Ore's theorem: a simple graph on `n ≥ 3` vertices in which every pair of non-adjacent
distinct vertices has degree sum at least `n` has a Hamiltonian cycle. -/
theorem ore_theorem [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (hd : ∀ u v : V, u ≠ v → ¬ G.Adj u v → Fintype.card V ≤ G.degree u + G.degree v) :
    HasHamiltonianCycle G := by
  classical
  induction hm : Gᶜ.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases htop : G = ⊤
    · exact htop ▸ complete_hasHamiltonianCycle hn
    have hMissing : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra! h
      exact htop (top_unique fun _ _ huv ↦ h _ _ huv)
    obtain ⟨u, v, huv, hna⟩ := hMissing
    let H := addEdge G u v
    have hlt : G < H := G.lt_sup_edge u v huv hna
    have hdec : Hᶜ.edgeFinset.card < m := by
      rw [← hm]
      exact Finset.card_lt_card (SimpleGraph.edgeFinset_strict_mono (compl_lt_compl_iff_lt.mpr hlt))
    apply (addEdge_cycle_iff G u v hn huv hna (hd u v huv hna)).mp
    apply ih _ hdec H
    · intro x y hxy hnxy
      exact (hd x y hxy (fun h ↦ hnxy (hlt.le h))).trans
        (Nat.add_le_add (SimpleGraph.degree_le_of_le hlt.le) (SimpleGraph.degree_le_of_le hlt.le))
    · rfl

/-- Dirac's theorem: a simple graph on `n ≥ 3` vertices with minimum degree at least `n / 2`
(`2 * deg v ≥ n` for all `v`) has a Hamiltonian cycle. -/
theorem dirac_theorem [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hd : ∀ v : V, Fintype.card V ≤ 2 * G.degree v) :
    HasHamiltonianCycle G := by
  apply ore_theorem G hn
  intro u v _ _
  have hu := hd u
  have hv := hd v
  omega

/-- The unbalanced complete bipartite graph `K_{m, m+1}` (specializing Mathlib's
`_root_.completeBipartiteGraph`), witnessing the sharpness of Dirac's degree bound. -/
def completeBipartiteGraph (m : ℕ) : SimpleGraph (Fin m ⊕ Fin (m + 1)) :=
  _root_.completeBipartiteGraph (Fin m) (Fin (m + 1))

instance (m : ℕ) : DecidableRel (completeBipartiteGraph m).Adj := fun x y ↦
  inferInstanceAs (Decidable (x.isLeft ∧ y.isRight ∨ x.isRight ∧ y.isLeft))

theorem completeBipartiteGraph_card (m : ℕ) :
    Fintype.card (Fin m ⊕ Fin (m + 1)) = 2 * m + 1 := by
  simp [two_mul, Nat.add_assoc]

theorem completeBipartiteGraph_degree_left (m : ℕ) (i : Fin m) :
    (completeBipartiteGraph m).degree (.inl i) = m + 1 := by
  have h : (completeBipartiteGraph m).neighborFinset (.inl i) =
      Finset.univ.map Function.Embedding.inr := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [completeBipartiteGraph, _root_.completeBipartiteGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  simp

theorem completeBipartiteGraph_degree_right (m : ℕ) (i : Fin (m + 1)) :
    (completeBipartiteGraph m).degree (.inr i) = m := by
  have h : (completeBipartiteGraph m).neighborFinset (.inr i) =
      Finset.univ.map Function.Embedding.inl := by
    ext x
    rw [SimpleGraph.mem_neighborFinset]
    cases x <;> simp [completeBipartiteGraph, _root_.completeBipartiteGraph_adj]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h]
  simp

theorem completeBipartiteGraph_degree_ge (m : ℕ) (v : Fin m ⊕ Fin (m + 1)) :
    m ≤ (completeBipartiteGraph m).degree v := by
  cases v <;> simp [completeBipartiteGraph_degree_left, completeBipartiteGraph_degree_right]

/-- The cyclic successor permutes all vertices and carries the right part onto
the left part. Their cardinalities differ by one. -/
theorem completeBipartiteGraph_no_cycle (m : ℕ) :
    ¬ HasHamiltonianCycle (completeBipartiteGraph m) := by
  classical
  rintro ⟨p, hp⟩
  let e := Equiv.ofBijective p hp.1
  let f := (e.symm.trans (finRotate _)).trans e
  have step (x) : (completeBipartiteGraph m).Adj x (f x) := by
    have h := hp.2 (e.symm x)
    rw [next_eq_rotate] at h
    change (completeBipartiteGraph m).Adj (e (e.symm x)) (f x) at h
    simpa only [Equiv.apply_symm_apply] using h
  let L : Finset (Fin m ⊕ Fin (m + 1)) := Finset.univ.map Function.Embedding.inl
  let R : Finset (Fin m ⊕ Fin (m + 1)) := Finset.univ.map Function.Embedding.inr
  have swap {x y} (h : (completeBipartiteGraph m).Adj x y) : x ∈ R ↔ y ∈ L := by
    cases x <;> cases y <;> simp_all [R, L, completeBipartiteGraph,
      _root_.completeBipartiteGraph_adj]
  have hmap : R.map f.toEmbedding = L := by
    ext y
    rw [Finset.mem_map_equiv]
    simpa only [Equiv.apply_symm_apply] using swap (step (f.symm y))
  have hcard := congrArg Finset.card hmap
  simp [R, L] at hcard

end OreDiracHamiltonianCore
