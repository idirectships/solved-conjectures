import Mathlib

/-!
# Combinatorial Core of the Five-Color Theorem

This file formalizes the combinatorial and Kempe-chain core of the 6-color,
triangle-free 4-color, and 5-color theorems for finite simple graphs.

## Honest Scope and Assumptions

Planarity is **not** modeled topologically here: no embedding into `ℝ²` and no
Jordan curve theorem are formalized in this file. Instead, planarity is captured
by three purely combinatorial hypotheses that are necessary conditions satisfied
by finite planar graphs:

- `EulerPlanar G`: every induced subgraph on `n ≥ 3` vertices has at most
  `3n - 6` edges. This is strictly weaker than topological planarity (e.g.,
  `K_{3,3}` satisfies `EulerPlanar`).
- `EulerPlanarTriangleFree G`: every induced subgraph on `n ≥ 3` vertices has
  at most `2n - 4` edges. This implies triangle-freeness (since `n = 3` allows
  at most `2` edges) and is a necessary condition for triangle-free planar
  graphs.
- `NonCrossingKempe G`: at every degree-5 vertex `v` in an induced subgraph `S`,
  there exists a fixed ordering of its five neighbors (independent of the
  coloring) for which the two alternating `(0, 2)` and `(1, 3)` Kempe chains
  cannot simultaneously connect their endpoints under any 5-coloring injective
  on the five neighbors. For planar graphs this follows from a cyclic neighbor
  order via the Jordan curve theorem, which is assumed rather than proved here.

All coloring theorems in this file are therefore conditional on these
combinatorial predicates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace PlanarFiveColorCore

open SimpleGraph
open scoped Classical

variable {V W α : Type*} {G : SimpleGraph V}

/-! ## Euler's formula and hereditary edge bounds -/

/-- Pure natural-number arithmetic consequence of Euler's formula `v + f = e + 2`
and face-degree double counting `3f ≤ 2e`, with no graph attached. -/
theorem euler_edge_bound_of_formula {v e f : ℕ} (h : v + f = e + 2)
    (hf : 3 * f ≤ 2 * e) : e + 6 ≤ 3 * v ∧ e ≤ 3 * v - 6 := by omega

/-- Pure natural-number arithmetic consequence of Euler's formula `v + f = e + 2`
and triangle-free face-degree double counting `4f ≤ 2e`, with no graph attached. -/
theorem euler_triangle_free_edge_bound_of_formula {v e f : ℕ} (h : v + f = e + 2)
    (hf : 4 * f ≤ 2 * e) : e + 4 ≤ 2 * v ∧ e ≤ 2 * v - 4 := by omega

/-- Hereditary Euler edge-bound predicate: every induced subgraph on `n ≥ 3` vertices
has at most `3n - 6` edges. Strictly weaker than topological planarity (for instance,
`K_{3,3}` and the Petersen graph satisfy `EulerPlanar`). -/
def EulerPlanar (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 3 ≤ S.card → (G.induce (S : Set V)).edgeFinset.card ≤ 3 * S.card - 6

/-- Hereditary triangle-free Euler edge-bound predicate: every induced subgraph on
`n ≥ 3` vertices has at most `2n - 4` edges. Implies triangle-freeness (since `n = 3`
forbids 3 edges) and is a necessary condition for triangle-free planar graphs, though
strictly weaker than topological planarity plus triangle-freeness. -/
def EulerPlanarTriangleFree (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, 3 ≤ S.card → (G.induce (S : Set V)).edgeFinset.card ≤ 2 * S.card - 4

private noncomputable def inducedMapIso (G : SimpleGraph V) (f : W ↪ V) (S : Finset W) :
    (G.comap f).induce (S : Set W) ≃g G.induce (S.map f : Set V) where
  toEquiv := Finset.equivMap f S
  map_rel_iff' := Iff.rfl

theorem EulerPlanar.comap_of_injective (hG : EulerPlanar G) (f : W → V)
    (hf : Function.Injective f) : EulerPlanar (G.comap f) := by
  let e : W ↪ V := ⟨f, hf⟩
  intro S hS
  refine (inducedMapIso G e S).card_edgeFinset_eq.trans_le ?_
  simpa using hG (S.map e) (by simpa using hS)

theorem EulerPlanar.induce (hG : EulerPlanar G) (s : Set V) : EulerPlanar (G.induce s) :=
  hG.comap_of_injective Subtype.val Subtype.val_injective

theorem EulerPlanarTriangleFree.induce (hG : EulerPlanarTriangleFree G) (s : Set V) :
    EulerPlanarTriangleFree (G.induce s) := by
  let e := Function.Embedding.subtype (· ∈ s)
  intro S hS
  refine (inducedMapIso G e S).card_edgeFinset_eq.trans_le ?_
  simpa using hG (S.map e) (by simpa using hS)

private def fullIso [Fintype V] (G : SimpleGraph V) :
    G.induce ((Finset.univ : Finset V) : Set V) ≃g G where
  toFun := Subtype.val
  invFun v := ⟨v, Finset.mem_univ v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem full_edge_bound [Fintype V] {b : ℕ → ℕ}
    (h : ∀ S : Finset V, 3 ≤ S.card → (G.induce (S : Set V)).edgeFinset.card ≤ b S.card)
    [d : DecidableRel G.Adj] (hn : 3 ≤ Fintype.card V) : G.edgeFinset.card ≤ b (Fintype.card V) := by
  have hd : d = fun x y ↦ Classical.propDecidable (G.Adj x y) := Subsingleton.elim _ _
  subst d
  have hb := h Finset.univ (by simpa using hn)
  rwa [(fullIso G).card_edgeFinset_eq, Finset.card_univ] at hb

theorem K5_card_edgeFinset : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by
  rw [card_edgeFinset_top_eq_card_choose_two]
  decide

/-- `K_5` violates the combinatorial `EulerPlanar` edge bound (`10 > 3·5 - 6`).
This refutes `EulerPlanar` rather than proving topological non-planarity directly. -/
theorem not_eulerPlanar_K5 : ¬ EulerPlanar (⊤ : SimpleGraph (Fin 5)) := by
  intro h
  have hb := full_edge_bound (G := (⊤ : SimpleGraph (Fin 5))) (b := fun n ↦ 3 * n - 6) h (by decide)
  rw [K5_card_edgeFinset] at hb
  norm_num at hb

abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- `K_{3,3}` is triangle-free, justifying the use of the triangle-free Euler bound
`EulerPlanarTriangleFree` to rule it out (since `K_{3,3}` satisfies `EulerPlanar`). -/
theorem K33_cliqueFree_three : K33.CliqueFree 3 := by
  apply cliqueFree_of_chromaticNumber_lt
  rw [CompleteBipartiteGraph.chromaticNumber]
  decide

theorem K33_card_edgeFinset : K33.edgeFinset.card = 9 := by
  have h : ENat.card K33.edgeSet = 9 := by
    change K33.edgeSet.encard = 9
    rw [encard_edgeSet_completeBipartiteGraph]
    norm_num [ENat.card_eq_coe_fintype_card]
  rw [edgeFinset_card]
  rw [ENat.card_eq_coe_fintype_card] at h
  exact_mod_cast h

/-- `K_{3,3}` violates the combinatorial `EulerPlanarTriangleFree` edge bound
(`9 > 2·6 - 4`). This refutes `EulerPlanarTriangleFree` rather than proving
topological non-planarity directly. -/
theorem not_eulerPlanarTriangleFree_K33 : ¬ EulerPlanarTriangleFree K33 := by
  intro h
  have hb := full_edge_bound (b := fun n ↦ 2 * n - 4) h (by decide)
  simp [K33_card_edgeFinset] at hb

/-! ## Low-degree vertices via the degree sum -/

private theorem exists_degree_lt_of_edge_bound [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k)
    (hb : 3 ≤ Fintype.card V → 2 * G.edgeFinset.card < Fintype.card V * k) :
    ∃ v, G.degree v < k := by
  by_cases hn : 3 ≤ Fintype.card V
  · by_contra! hall
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ ↦ hall v)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      G.sum_degrees_eq_twice_card_edges] at hsum
    exact (hb hn).not_ge hsum
  · let v : V := Classical.arbitrary V
    have := G.degree_lt_card_verts v
    exact ⟨v, by omega⟩

theorem exists_degree_le_five [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hG : EulerPlanar G) : ∃ v : V, G.degree v ≤ 5 := by
  suffices h : ∃ v, G.degree v < 6 by simpa only [Nat.lt_succ_iff] using h
  apply exists_degree_lt_of_edge_bound (G := G) (by decide)
  intro hn
  have := full_edge_bound (b := fun n ↦ 3 * n - 6) hG hn
  omega

theorem exists_degree_le_three [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hG : EulerPlanarTriangleFree G) : ∃ v : V, G.degree v ≤ 3 := by
  suffices h : ∃ v, G.degree v < 4 by simpa only [Nat.lt_succ_iff] using h
  apply exists_degree_lt_of_edge_bound (G := G) (by decide)
  intro hn
  have := full_edge_bound (b := fun n ↦ 2 * n - 4) hG hn
  omega

/-! ## Kempe components and interchange of two colors -/

/-- The subgraph of `G` retaining only edges whose endpoints are both colored `a` or `b`. -/
def kempeGraph (G : SimpleGraph V) (c : G.Coloring α) (a b : α) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (c x = a ∨ c x = b) ∧ (c y = a ∨ c y = b)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun x h ↦ G.loopless.irrefl x h.1⟩

/-- Swap colors `a` and `b` on the `(a, b)`-Kempe component of `s`, leaving all other
vertices unchanged. Acts as the identity if `a = b` or if `c s ∉ {a, b}`. -/
noncomputable def kempeSwapColor [DecidableEq α] (G : SimpleGraph V) (c : G.Coloring α)
    (a b : α) (s v : V) : α :=
  if (kempeGraph G c a b).Reachable s v then Equiv.swap a b (c v) else c v

theorem kempeSwap_valid [DecidableEq α] (G : SimpleGraph V) (c : G.Coloring α)
    (a b : α) (s : V) {x y : V} (h : G.Adj x y) :
    kempeSwapColor G c a b s x ≠ kempeSwapColor G c a b s y := by
  have hne := c.valid h
  have link (hx : c x = a ∨ c x = b) (hy : c y = a ∨ c y = b) :
      (kempeGraph G c a b).Reachable s x ↔ (kempeGraph G c a b).Reachable s y := by
    have edge : (kempeGraph G c a b).Adj x y := ⟨h, hx, hy⟩
    exact ⟨(·.trans edge.reachable), (·.trans edge.symm.reachable)⟩
  unfold kempeSwapColor
  simp only [Equiv.swap_apply_def]
  grind

/-- The proper coloring obtained by swapping colors `a` and `b` on the `(a, b)`-Kempe
component of `s` (acting as the identity if `a = b` or `c s ∉ {a, b}`). -/
noncomputable def kempeSwap (G : SimpleGraph V) (c : G.Coloring α) (a b : α) (s : V) :
    G.Coloring α :=
  Coloring.mk (kempeSwapColor G c a b s) (kempeSwap_valid G c a b s)

theorem kempeSwap_self (c : G.Coloring α) (a b : α) (s : V) :
    kempeSwap G c a b s s = Equiv.swap a b (c s) := by
  simp [kempeSwap, Coloring.mk, kempeSwapColor]

theorem kempeSwap_of_not_reachable (c : G.Coloring α) (a b : α) {s v : V}
    (h : ¬ (kempeGraph G c a b).Reachable s v) : kempeSwap G c a b s v = c v := by
  simp [kempeSwap, Coloring.mk, kempeSwapColor, h]

theorem kempeSwap_of_ne_colors (c : G.Coloring α) (a b : α) (s v : V)
    (ha : c v ≠ a) (hb : c v ≠ b) : kempeSwap G c a b s v = c v := by
  simp [kempeSwap, Coloring.mk, kempeSwapColor, Equiv.swap_apply_def, ha, hb]

/-! ## The noncrossing Kempe hypothesis

All topological content of the five-color theorem is encapsulated here as a
combinatorial assumption. For a planar graph, a cyclic ordering of the five
neighbors around `v` yields this property via the Jordan curve theorem, which
is not formalized here. Crucially, the choice of ordering `u : Fin 5 ↪ T`
precedes the quantifier over colorings, so a single fixed order per `(S, v)`
must work for every 5-coloring injective on the five neighbors.
-/

/-- Neighbors of a vertex among the vertices of a specified finite set. -/
abbrev NeighborsIn (G : SimpleGraph V) (T : Finset V) (v : V) :=
  {w : T // G.Adj v w.val}

/-- Existence of a single fixed ordering of five neighbors of `v` in `T` (chosen
before the coloring) for which the alternating `(u 0, u 2)` and `(u 1, u 3)`
Kempe chains cannot simultaneously connect their endpoints under any 5-coloring
injective on the five neighbors. Encapsulates the Jordan-curve separation step
for planar graphs as an assumed combinatorial property. -/
def HasKempeOrder (G : SimpleGraph V) (T : Finset V) (v : V) : Prop :=
  ∃ u : Fin 5 ↪ T, (∀ i, G.Adj v (u i).val) ∧
    ∀ c : (G.induce (T : Set V)).Coloring (Fin 5), Function.Injective (c ∘ u) →
      ¬ ((kempeGraph _ c (c (u 0)) (c (u 2))).Reachable (u 0) (u 2) ∧
         (kempeGraph _ c (c (u 1)) (c (u 3))).Reachable (u 1) (u 3))

/-- Combinatorial noncrossing hypothesis: every vertex `v` of degree 5 in an
induced subgraph `G[S]` admits a `HasKempeOrder` in `S.erase v`. All topological
input for `five_color_theorem` is assumed via this predicate (true for finite
planar graphs by the Jordan curve theorem, not proved here). -/
def NonCrossingKempe (G : SimpleGraph V) : Prop :=
  ∀ (S : Finset V) (v : V), v ∈ S → Fintype.card (NeighborsIn G (S.erase v) v) = 5 →
    HasKempeOrder G (S.erase v) v

private theorem pull_kempe_order (G : SimpleGraph V) (f : W ↪ V) (T : Finset W) (v : W)
    (h : HasKempeOrder G (T.map f) (f v)) : HasKempeOrder (G.comap f) T v := by
  let e := inducedMapIso G f T
  obtain ⟨u, hu, hcross⟩ := h
  let w := u.trans e.symm.toEquiv.toEmbedding
  have ew (i : Fin 5) : e (w i) = u i := e.apply_symm_apply _
  refine ⟨w, fun i ↦ ?_, ?_⟩
  · have hx := hu i
    rw [← ew i] at hx
    exact hx
  intro c hc
  let d := c.comp e.symm.toHom
  have hd (i : Fin 5) : d (u i) = c (w i) := rfl
  intro paths
  apply hcross d (show Function.Injective (d ∘ u) from hc)
  have liftPath (i j : Fin 5)
      (p : (kempeGraph _ c (c (w i)) (c (w j))).Reachable (w i) (w j)) :
      (kempeGraph _ d (d (u i)) (d (u j))).Reachable (u i) (u j) := by
    let m : kempeGraph _ c (c (w i)) (c (w j)) →g kempeGraph _ d (d (u i)) (d (u j)) :=
      { toFun := e
        map_rel' := by
          intro x y hxy
          have de (z : T) : d (e z) = c z := congrArg c (e.symm_apply_apply z)
          exact ⟨e.toHom.map_rel hxy.1, by simpa only [de, hd] using hxy.2.1,
            by simpa only [de, hd] using hxy.2.2⟩ }
    have hp := p.map m
    change (kempeGraph _ d _ _).Reachable (e (w i)) (e (w j)) at hp
    simpa only [ew] using hp
  exact ⟨liftPath 0 2 paths.1, liftPath 1 3 paths.2⟩

theorem NonCrossingKempe.comap (hG : NonCrossingKempe G) (f : W ↪ V) :
    NonCrossingKempe (G.comap f) := by
  intro S v hv hn
  apply pull_kempe_order G f
  have eqCard :
      Fintype.card (NeighborsIn G ((S.erase v).map f) (f v)) =
      Fintype.card (NeighborsIn (G.comap f) (S.erase v) v) :=
    (Fintype.card_congr ((Finset.equivMap f (S.erase v)).subtypeEquiv
      (fun _ ↦ Iff.rfl))).symm
  rw [Finset.map_erase] at eqCard ⊢
  exact hG (S.map f) (f v) (S.mem_map_of_mem f hv) (eqCard.trans hn)

theorem NonCrossingKempe.induce (hG : NonCrossingKempe G) (s : Set V) :
    NonCrossingKempe (G.induce s) :=
  hG.comap (Function.Embedding.subtype (· ∈ s))

/-- When `c ∘ u` is injective on the indexed vertex list and two distinguished
vertices `u i`, `u j` lie in different `(c (u i), c (u j))`-Kempe components,
swapping at `u i` makes its old color `c (u i)` absent from the entire list. -/
theorem kempe_free_color (c : G.Coloring α) {ι : Type*} (u : ι → V)
    (hc : Function.Injective (c ∘ u)) {i j : ι} (hij : i ≠ j)
    (hp : ¬ (kempeGraph G c (c (u i)) (c (u j))).Reachable (u i) (u j)) :
    ∀ t, kempeSwap G c (c (u i)) (c (u j)) (u i) (u t) ≠ c (u i) := by
  have different {p q : ι} (h : p ≠ q) : c (u p) ≠ c (u q) := fun eq ↦ h (hc eq)
  intro t
  by_cases hi : t = i
  · subst t
    rw [kempeSwap_self, Equiv.swap_apply_left]
    exact different hij.symm
  by_cases hj : t = j
  · subst t
    rw [kempeSwap_of_not_reachable _ _ _ hp]
    exact different hi
  rw [kempeSwap_of_ne_colors _ _ _ _ _ (different hi) (different hj)]
  exact different hi

/-! ## Extending a coloring over one deleted vertex -/

private def FreeColor (G : SimpleGraph V) (T : Finset V) (v : V) (k : ℕ) : Prop :=
  ∃ (c : (G.induce (T : Set V)).Coloring (Fin k)) (a : Fin k),
    ∀ w : NeighborsIn G T v, c w.val ≠ a

private theorem free_of_missing {T : Finset V} {v : V} {k : ℕ}
    (c : (G.induce (T : Set V)).Coloring (Fin k))
    (h : ¬ Function.Surjective (fun w : NeighborsIn G T v ↦ c w.val)) :
    FreeColor G T v k := by
  unfold Function.Surjective at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  exact ⟨c, a, ha⟩

private theorem free_of_lt {T : Finset V} {v : V} {k : ℕ}
    (c : (G.induce (T : Set V)).Coloring (Fin k))
    (h : Fintype.card (NeighborsIn G T v) < k) : FreeColor G T v k := by
  apply free_of_missing c
  intro hs
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  omega

private theorem free_of_kempe_order {T : Finset V} {v : V}
    (c : (G.induce (T : Set V)).Coloring (Fin 5))
    (hn : Fintype.card (NeighborsIn G T v) = 5) (ho : HasKempeOrder G T v) :
    FreeColor G T v 5 := by
  let color := fun w : NeighborsIn G T v ↦ c w.val
  by_cases hs : Function.Surjective color
  · obtain ⟨u, hu, hcross⟩ := ho
    let list : Fin 5 → NeighborsIn G T v := fun i ↦ ⟨u i, hu i⟩
    have hlist : Function.Injective list := fun _ _ h ↦ u.injective (congrArg Subtype.val h)
    have heq : Fintype.card (NeighborsIn G T v) = Fintype.card (Fin 5) := by simpa using hn
    have hall := ((Fintype.bijective_iff_injective_and_card list).2 ⟨hlist, heq.symm⟩).2
    have hc : Function.Injective (c ∘ u) :=
      ((Fintype.bijective_iff_surjective_and_card color).2 ⟨hs, heq⟩).1.comp hlist
    have free (i j : Fin 5) (hij : i ≠ j)
        (hp : ¬ (kempeGraph _ c (c (u i)) (c (u j))).Reachable (u i) (u j)) :
        FreeColor G T v 5 := by
      refine ⟨kempeSwap _ c (c (u i)) (c (u j)) (u i), c (u i), ?_⟩
      intro w
      obtain ⟨t, rfl⟩ := hall w
      exact kempe_free_color c u hc hij hp t
    by_cases h02 : (kempeGraph _ c (c (u 0)) (c (u 2))).Reachable (u 0) (u 2)
    · exact free 1 3 (by decide) (fun h13 ↦ hcross c hc ⟨h02, h13⟩)
    · exact free 0 2 (by decide) h02
  · exact free_of_missing c hs

private theorem deleted_neighbor_card (G : SimpleGraph V) (S : Finset V) (v : S) :
    Fintype.card (NeighborsIn G (S.erase v.val) v.val) = (G.induce (S : Set V)).degree v := by
  rw [← card_neighborSet_eq_degree]
  apply Fintype.card_congr
  exact {
    toFun := fun w ↦ ⟨⟨w.val.val, Finset.mem_of_mem_erase w.val.property⟩, w.property⟩
    invFun := fun w ↦ ⟨⟨w.val.val, Finset.mem_erase.mpr
      ⟨(show G.Adj v.val w.val.val from w.property).ne.symm, w.val.property⟩⟩, w.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

private theorem extend_free_color {S : Finset V} {v : V} {k : ℕ}
    (hf : FreeColor G (S.erase v) v k) : (G.induce (S : Set V)).Colorable k := by
  obtain ⟨c, a, ha⟩ := hf
  let rest (x : S) (hx : x.val ≠ v) : S.erase v := ⟨x.val, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
  refine ⟨Coloring.mk (fun x ↦ if hx : x.val = v then a else c (rest x hx)) ?_⟩
  intro x y hxy
  change G.Adj x.val y.val at hxy
  split_ifs with hx hy hy
  · exact (hxy.ne (hx.trans hy.symm)).elim
  · exact (ha ⟨rest y hy, hx ▸ hxy⟩).symm
  · exact ha ⟨rest x hx, hy ▸ hxy.symm⟩
  · exact c.valid (show (G.induce (S.erase v : Set V)).Adj (rest x hx) (rest y hy) from hxy)

private theorem color_by_deletion [Fintype V] {k : ℕ}
    (step : ∀ (S : Finset V) [Nonempty S], ∃ v : S,
      ∀ _ : (G.induce (S.erase v.val : Set V)).Coloring (Fin k),
        FreeColor G (S.erase v.val) v.val k) : G.Colorable k := by
  have color (S : Finset V) : (G.induce (S : Set V)).Colorable k := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      cases isEmpty_or_nonempty S with
      | inl empty => exact ⟨Coloring.mk isEmptyElim (fun {x} ↦ isEmptyElim x)⟩
      | inr nonempty =>
        obtain ⟨v, hv⟩ := step S
        obtain ⟨c⟩ := ih (S.erase v.val) (Finset.erase_ssubset v.property)
        exact extend_free_color (hv c)
  obtain ⟨c⟩ := color Finset.univ
  exact ⟨c.comp (fullIso G).symm.toHom⟩

/-- Six-color theorem conditional on the combinatorial `EulerPlanar` edge bound
(via 5-degeneracy). -/
theorem six_color_theorem [Fintype V] (hG : EulerPlanar G) : G.Colorable 6 := by
  apply color_by_deletion
  intro S _
  obtain ⟨v, hv⟩ := exists_degree_le_five (hG.induce (S : Set V))
  refine ⟨v, fun c ↦ free_of_lt c ?_⟩
  rw [deleted_neighbor_card G S v]
  omega

/-- Chromatic number bound `χ(G) ≤ 6` conditional on `EulerPlanar`. -/
theorem chromaticNumber_le_six [Fintype V] (hG : EulerPlanar G) : G.chromaticNumber ≤ 6 :=
  (six_color_theorem hG).chromaticNumber_le

/-- Degeneracy-based 4-color bound conditional on the combinatorial
`EulerPlanarTriangleFree` edge bound (via 3-degeneracy). This is the elementary
degeneracy corollary—not the Four Color Theorem and not Grötzsch's 3-color theorem. -/
theorem triangle_free_four_color_theorem [Fintype V] (hG : EulerPlanarTriangleFree G) :
    G.Colorable 4 := by
  apply color_by_deletion
  intro S _
  obtain ⟨v, hv⟩ := exists_degree_le_three (hG.induce (S : Set V))
  refine ⟨v, fun c ↦ free_of_lt c ?_⟩
  rw [deleted_neighbor_card G S v]
  omega

/-- Chromatic number bound `χ(G) ≤ 4` conditional on `EulerPlanarTriangleFree`
(weak degeneracy bound, not Grötzsch's theorem). -/
theorem chromaticNumber_le_four_of_triangleFree [Fintype V] (hG : EulerPlanarTriangleFree G) :
    G.chromaticNumber ≤ 4 := (triangle_free_four_color_theorem hG).chromaticNumber_le

/-- Heawood's five-color theorem conditional on the combinatorial hypotheses
`EulerPlanar` (for 5-degeneracy) and `NonCrossingKempe` (encapsulating the
Jordan-curve Kempe-chain separation step at degree 5). -/
theorem five_color_theorem [Fintype V] (hE : EulerPlanar G) (hK : NonCrossingKempe G) :
    G.Colorable 5 := by
  apply color_by_deletion
  intro S _
  obtain ⟨v, hv⟩ := exists_degree_le_five (hE.induce (S : Set V))
  rw [← deleted_neighbor_card G S v] at hv
  refine ⟨v, fun c ↦ ?_⟩
  rcases lt_or_eq_of_le hv with hlt | heq
  · exact free_of_lt c hlt
  · exact free_of_kempe_order c heq (hK S v.val v.property heq)

/-- Chromatic number bound `χ(G) ≤ 5` conditional on `EulerPlanar` and
`NonCrossingKempe`. -/
theorem chromaticNumber_le_five [Fintype V] (hE : EulerPlanar G) (hK : NonCrossingKempe G) :
    G.chromaticNumber ≤ 5 := (five_color_theorem hE hK).chromaticNumber_le

end PlanarFiveColorCore
