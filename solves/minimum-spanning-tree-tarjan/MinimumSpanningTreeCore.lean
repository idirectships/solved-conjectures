import Mathlib

/-!
# Minimum spanning trees

An edge has one real weight for both orientations. Deleting a tree edge partitions the
vertices by reachability from its endpoints. Reconnecting these two components gives the
exchange used in the cut and cycle rules. The converse of the path-weight criterion
compares an arbitrary spanning tree to the proposed minimum by successively replacing
edges outside the latter.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MinimumSpanningTreeCore

open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- A tree on the full vertex type whose edges belong to the ambient graph. -/
def IsSpanningTree (G T : SimpleGraph V) : Prop := T ≤ G ∧ T.IsTree

/-- Total weight, counting each undirected edge once. -/
noncomputable def treeWeight [Fintype V] [DecidableEq V]
    (w : Sym2 V → ℝ) (T : SimpleGraph V) : ℝ := ∑ e ∈ T.edgeFinset, w e

/-- A spanning tree of minimum total weight. -/
def IsMST [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (T : SimpleGraph V) : Prop :=
  IsSpanningTree G T ∧ ∀ T', IsSpanningTree G T' → treeWeight w T ≤ treeWeight w T'

theorem exists_isMST [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (w : Sym2 V → ℝ) : ∃ T, IsMST G w T := by
  obtain ⟨T, hle, ht⟩ := hG.exists_isTree_le
  exact Set.exists_min_image {U | IsSpanningTree G U} (treeWeight w)
    (Set.toFinite _) ⟨T, hle, ht⟩

/-- One endpoint belongs to the cut and the other to its complement. -/
def CrossesCut (S : Set V) (e : Sym2 V) : Prop :=
  ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S

/-- Both sides of the cut contain a vertex. -/
def IsNontrivialCut (S : Set V) : Prop := S.Nonempty ∧ Sᶜ.Nonempty

/-- Delete one undirected edge and insert another. -/
def swapEdge (T : SimpleGraph V) (e f : Sym2 V) : SimpleGraph V :=
  T.deleteEdges {e} ⊔ SimpleGraph.fromEdgeSet {f}

/-- The side of the fundamental cut containing the chosen first endpoint. -/
def cutSide (T : SimpleGraph V) (e : Sym2 V) (u : V) : Set V :=
  {x | (T.deleteEdges {e}).Reachable u x}

variable {G T U : SimpleGraph V} {u v : V} {e f : Sym2 V}

private theorem walk_crosses {S : Set V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ e ∈ p.edges, CrossesCut S e := by
  induction p with
  | nil => exact (hv hu).elim
  | @cons a b _ _ _ ih =>
    by_cases hb : b ∈ S
    · obtain ⟨e, he, hx⟩ := ih hb hv
      exact ⟨e, List.Mem.tail _ he, hx⟩
    · exact ⟨s(a, b), by simp, a, b, rfl, hu, hb⟩

private theorem no_crossing_after_delete :
    ∀ {f}, f ∈ (T.deleteEdges {e}).edgeSet → ¬ CrossesCut (cutSide T e u) f := by
  rintro _ hf ⟨a, b, rfl, ha, hb⟩
  exact hb (ha.trans (Adj.reachable (G := T.deleteEdges {e}) hf))

private theorem crossing_tree_edge_eq (hf : f ∈ T.edgeSet)
    (hx : CrossesCut (cutSide T e u) f) : f = e := by
  by_contra h
  exact no_crossing_after_delete (by rw [edgeSet_deleteEdges]; exact ⟨hf, h⟩) hx

/-- Deletion leaves exactly the reachability classes of the two endpoints. -/
theorem tree_cut_components (hT : T.IsTree) (he : s(u, v) ∈ T.edgeSet) :
    u ∈ cutSide T s(u, v) u ∧ v ∉ cutSide T s(u, v) u ∧
    IsNontrivialCut (cutSide T s(u, v) u) ∧
    (cutSide T s(u, v) u)ᶜ = cutSide T s(u, v) v := by
  let D := T.deleteEdges {s(u, v)}
  have huv : ¬ D.Reachable u v :=
    isBridge_iff.mp (isAcyclic_iff_forall_isBridge.mp hT.isAcyclic he)
  refine ⟨.rfl, huv, ⟨⟨u, .rfl⟩, ⟨v, huv⟩⟩, ?_⟩
  ext x
  change ¬ D.Reachable u x ↔ D.Reachable v x
  constructor
  · intro hu
    by_contra hv
    let S := {y | D.Reachable u y ∨ D.Reachable v y}
    obtain ⟨p⟩ := hT.connected u x
    obtain ⟨g, hg, a, b, rfl, ha, hb⟩ :=
      walk_crosses (S := S) p (Or.inl .rfl) (not_or_intro hu hv)
    by_cases h : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hb (Or.inr .rfl)
      · exact hb (Or.inl .rfl)
    · have hab : D.Adj a b := deleteEdges_adj.mpr ⟨p.adj_of_mem_edges hg, h⟩
      exact hb (ha.imp (·.trans hab.reachable) (·.trans hab.reachable))
  · exact fun hv hu => huv (hu.trans hv.symm)

/-- Any ambient edge crossing the fundamental cut reconnects the tree. -/
theorem tree_cut_swap (hT : IsSpanningTree G T) (he : s(u, v) ∈ T.edgeSet)
    (hf : f ∈ G.edgeSet) (hx : CrossesCut (cutSide T s(u, v) u) f) :
    IsSpanningTree G (swapEdge T s(u, v) f) := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  let D := T.deleteEdges {s(u, v)}
  let H := swapEdge T s(u, v) s(a, b)
  have hle : D ≤ H := le_sup_left
  have hcomp := (tree_cut_components hT.2 he).2.2.2
  have hvb : D.Reachable v b := by
    change b ∈ cutSide T s(u, v) v
    rwa [← hcomp]
  have hn : ¬ D.Reachable a b := fun h => hb (ha.trans h)
  have hab : H.Adj a b := Or.inr ((edge_adj ..).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, ((G.mem_edgeSet).mp hf).ne⟩)
  refine ⟨sup_le ((T.deleteEdges_le _).trans hT.1) ((edge_le_iff G).mpr (Or.inr hf)), ?_,
    (hT.2.isAcyclic.anti (T.deleteEdges_le _)).sup_edge_of_not_reachable hn⟩
  apply (connected_iff_exists_forall_reachable H).mpr
  refine ⟨u, fun x => ?_⟩
  by_cases hx : x ∈ cutSide T s(u, v) u
  · exact Reachable.mono hle hx
  · have hvx : D.Reachable v x := by
      change x ∈ cutSide T s(u, v) v
      rwa [← hcomp]
    exact (Reachable.mono hle ha).trans
      (hab.reachable.trans ((hvb.symm.trans hvx).mono hle))

private theorem mem_swap_iff (hf : ¬ f.IsDiag) {g : Sym2 V} :
    g ∈ (swapEdge T e f).edgeSet ↔ g = f ∨ g ∈ T.edgeSet ∧ g ≠ e := by
  simp only [swapEdge, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet,
    Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Sym2.mem_diagSet]
  grind

private theorem exists_edge_outside (hT : T.IsTree) (hU : U.IsTree) (hne : U ≠ T) :
    ∃ f ∈ U.edgeSet, f ∉ T.edgeSet := by
  by_contra! h
  exact hne ((isTree_iff_minimal_connected.mp hT).eq_of_le hU.connected
    (edgeSet_subset_edgeSet.mp h))

variable [Fintype V] [DecidableEq V] {w : Sym2 V → ℝ}

/-- The edge finset after an exchange, including the case of reinserting the removed edge. -/
theorem edgeFinset_swapEdge (hf : ¬ f.IsDiag) :
    (swapEdge T e f).edgeFinset = insert f (T.edgeFinset.erase e) := by
  ext g
  simp only [mem_insert, mem_erase, mem_edgeFinset, mem_swap_iff hf, and_comm]

theorem treeWeight_swapEdge (he : e ∈ T.edgeSet) (hf : f ∈ G.edgeSet)
    (hout : f ∉ T.edgeSet) :
    treeWeight w (swapEdge T e f) = treeWeight w T - w e + w f := by
  have h := Finset.sum_erase_add T.edgeFinset w (mem_edgeFinset.mpr he)
  have hnew : f ∉ T.edgeFinset.erase e := fun h => hout (mem_edgeFinset.mp (mem_of_mem_erase h))
  rw [treeWeight, edgeFinset_swapEdge (G.not_isDiag_of_mem_edgeSet hf), sum_insert hnew, treeWeight]
  linarith

/-- Swapping across the fundamental cut preserves the spanning-tree property. When the
incoming edge is new, the total weight changes by the difference of the two weights. -/
theorem tree_cut_exchange (w : Sym2 V → ℝ) (hT : IsSpanningTree G T)
    (he : s(u, v) ∈ T.edgeSet) (hf : f ∈ G.edgeSet) (hx : CrossesCut (cutSide T s(u, v) u) f) :
    IsSpanningTree G (swapEdge T s(u, v) f) ∧
    (f ∉ T.edgeSet → treeWeight w (swapEdge T s(u, v) f) = treeWeight w T - w s(u, v) + w f) :=
  ⟨tree_cut_swap hT he hf hx, treeWeight_swapEdge he hf⟩

/-- A walk in a second subgraph between the endpoints of a missing edge supplies a replacement.
Keeping track of membership in this particular walk also supports the optimality proof. -/
private theorem exchange_along_walk (hT : IsSpanningTree G T) (hU : U ≤ G)
    (he : s(u, v) ∈ T.edgeSet) (hout : s(u, v) ∉ U.edgeSet) (p : U.Walk u v) :
    ∃ f ∈ p.edges, f ∈ U.edgeSet \ T.edgeSet ∧ CrossesCut (cutSide T s(u, v) u) f ∧
      IsSpanningTree G (swapEdge T s(u, v) f) ∧
      treeWeight w (swapEdge T s(u, v) f) = treeWeight w T - w s(u, v) + w f := by
  obtain ⟨hu, hv, _⟩ := tree_cut_components hT.2 he
  obtain ⟨f, hfp, hx⟩ := walk_crosses p hu hv
  have hf := p.edges_subset_edgeSet hfp
  have hGf := edgeSet_mono hU hf
  have hnot : f ∉ T.edgeSet := fun h => hout (crossing_tree_edge_eq h hx ▸ hf)
  obtain ⟨hs, hw⟩ := tree_cut_exchange w hT he hGf hx
  exact ⟨f, hfp, ⟨hf, hnot⟩, hx, hs, hw hnot⟩

/-- A second spanning tree supplies an edge crossing the fundamental cut of the first. -/
theorem spanningTree_exchange (w : Sym2 V → ℝ) (hT : IsSpanningTree G T)
    (hU : IsSpanningTree G U) (he : s(u, v) ∈ T.edgeSet \ U.edgeSet) :
    u ∈ cutSide T s(u, v) u ∧ v ∉ cutSide T s(u, v) u ∧
    IsNontrivialCut (cutSide T s(u, v) u) ∧
    (cutSide T s(u, v) u)ᶜ = cutSide T s(u, v) v ∧
    ∃ f ∈ U.edgeSet \ T.edgeSet, CrossesCut (cutSide T s(u, v) u) f ∧
      IsSpanningTree G (swapEdge T s(u, v) f) ∧
      treeWeight w (swapEdge T s(u, v) f) = treeWeight w T - w s(u, v) + w f := by
  obtain ⟨p⟩ := hU.2.connected u v
  obtain ⟨f, _, hf⟩ := exchange_along_walk (w := w) hT hU.1 he.1 he.2 p
  obtain ⟨hu, hv, hcut, hcomp⟩ := tree_cut_components hT.2 he.1
  exact ⟨hu, hv, hcut, hcomp, f, hf⟩

/-- Every edge of the unique tree path can be exchanged for the edge joining its endpoints. -/
theorem path_exchange (w : Sym2 V → ℝ) (hT : IsSpanningTree G T)
    (hf : s(u, v) ∈ G.edgeSet \ T.edgeSet) (p : T.Walk u v) (hp : p.IsPath) (he : e ∈ p.edges) :
    IsSpanningTree G (swapEdge T e s(u, v)) ∧
    treeWeight w (swapEdge T e s(u, v)) = treeWeight w T - w e + w s(u, v) := by
  obtain ⟨a, b⟩ := e
  let D := T.deleteEdges {s(a, b)}
  have ht := p.edges_subset_edgeSet he
  have hle : D ≤ T := T.deleteEdges_le _
  have hn : ¬ D.Reachable u v := by
    intro h
    obtain ⟨q, hq⟩ := h.exists_isPath
    have heq := (hT.2.existsUnique_path u v).unique hp (hq.mapLe hle)
    rw [heq, Walk.edges_mapLe_eq_edges] at he
    exact (deleteEdges_adj.mp (q.adj_of_mem_edges he)).2 rfl
  have hc := (tree_cut_components hT.2 ht).2.2.2
  let S := cutSide T s(a, b) a
  have other {x : V} (hx : x ∉ S) : D.Reachable b x := by
    change x ∈ cutSide T s(a, b) b
    rwa [← hc]
  have crosses : CrossesCut S s(u, v) := by
    by_cases hu : u ∈ S
    · exact ⟨u, v, rfl, hu, fun hv => hn (hu.symm.trans hv)⟩
    · refine ⟨v, u, Sym2.eq_swap, ?_, hu⟩
      by_contra hv
      exact hn ((other hu).symm.trans (other hv))
  obtain ⟨hs, hw⟩ := tree_cut_exchange w hT ht hf.1 crosses
  exact ⟨hs, hw hf.2⟩

/-- A uniquely lightest crossing edge belongs to every minimum spanning tree. -/
theorem cut_property_strict {S : Set V} (_hS : IsNontrivialCut S) (he : e ∈ G.edgeSet)
    (hx : CrossesCut S e) (hlight : ∀ f ∈ G.edgeSet, CrossesCut S f → f ≠ e → w e < w f)
    (hT : IsMST G w T) : e ∈ T.edgeSet := by
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  by_contra hout
  obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath a b
  obtain ⟨f, hfp, hcross⟩ := walk_crosses p ha hb
  have hf := p.edges_subset_edgeSet hfp
  have hlt := hlight f (edgeSet_mono hT.1.1 hf) hcross (fun h => hout (h ▸ hf))
  obtain ⟨hs, hw⟩ := path_exchange w hT.1 ⟨he, hout⟩ p hp hfp
  have hmin := hT.2 _ hs
  linarith

/-- A lightest crossing edge belongs to some minimum spanning tree, allowing ties. -/
theorem cut_property_weak (hG : G.Connected) {S : Set V} (_hS : IsNontrivialCut S)
    (he : e ∈ G.edgeSet) (hx : CrossesCut S e)
    (hlight : ∀ f ∈ G.edgeSet, CrossesCut S f → w e ≤ w f) :
    ∃ T, IsMST G w T ∧ e ∈ T.edgeSet := by
  obtain ⟨T, hT⟩ := exists_isMST hG w
  by_cases hin : e ∈ T.edgeSet
  · exact ⟨T, hT, hin⟩
  obtain ⟨a, b, rfl, ha, hb⟩ := hx
  obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath a b
  obtain ⟨f, hfp, hcross⟩ := walk_crosses p ha hb
  have hle := hlight f (edgeSet_mono hT.1.1 (p.edges_subset_edgeSet hfp)) hcross
  obtain ⟨hs, hw⟩ := path_exchange w hT.1 ⟨he, hin⟩ p hp hfp
  refine ⟨_, ⟨hs, fun U hU => le_trans ?_ (hT.2 U hU)⟩,
    (mem_swap_iff (G.not_isDiag_of_mem_edgeSet he)).mpr (Or.inl rfl)⟩
  linarith

/-- A uniquely heaviest edge on a cycle is absent from every minimum spanning tree. -/
theorem cycle_property_strict (c : G.Walk v v) (hc : c.IsCycle) (he : e ∈ c.edges)
    (hheavy : ∀ f ∈ c.edges, f ≠ e → w f < w e) (hT : IsMST G w T) : e ∉ T.edgeSet := by
  obtain ⟨a, b⟩ := e
  intro ht
  obtain ⟨ha, hb, _⟩ := tree_cut_components hT.1.2 ht
  -- Work inside the cycle's edge set so the detour consists entirely of cycle edges.
  let C : SimpleGraph V := fromEdgeSet {g | g ∈ c.edges}
  have memC {g : Sym2 V} : g ∈ C.edgeSet ↔ g ∈ c.edges := by
    change g ∈ (fromEdgeSet {g | g ∈ c.edges}).edgeSet ↔ _
    rw [edgeSet_fromEdgeSet]
    exact ⟨And.left, fun h => ⟨h, G.not_isDiag_of_mem_edgeSet (c.edges_subset_edgeSet h)⟩⟩
  let liftCycle := c.transfer C (fun _ h => memC.mpr h)
  have hl : liftCycle.IsCycle := hc.transfer _
  have hel : s(a, b) ∈ liftCycle.edges := by simpa [liftCycle] using he
  obtain ⟨q⟩ := (adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨v, liftCycle, hl, hel⟩).2
  obtain ⟨f, hfq, hx⟩ := walk_crosses q ha hb
  have hrem := q.edges_subset_edgeSet hfq
  rw [edgeSet_deleteEdges] at hrem
  have hfc := memC.mp hrem.1
  have hne : f ≠ s(a, b) := hrem.2
  have hout : f ∉ T.edgeSet := fun h => hne (crossing_tree_edge_eq h hx)
  have hGf := c.edges_subset_edgeSet hfc
  have hmin := hT.2 _ (tree_cut_swap hT.1 ht hGf hx)
  rw [treeWeight_swapEdge ht hGf hout] at hmin
  have := hheavy f hfc hne
  linarith

private theorem exchange_decreases_difference (hf : f ∈ U.edgeSet \ T.edgeSet)
    (he : e ∈ T.edgeSet) :
    #((swapEdge U f e).edgeFinset \ T.edgeFinset) < #(U.edgeFinset \ T.edgeFinset) := by
  rw [edgeFinset_swapEdge (T.not_isDiag_of_mem_edgeSet he)]
  have he' := mem_edgeFinset.mpr he
  have hf' : f ∈ U.edgeFinset \ T.edgeFinset :=
    mem_sdiff.mpr ⟨mem_edgeFinset.mpr hf.1, fun h => hf.2 (mem_edgeFinset.mp h)⟩
  apply card_lt_card
  refine (erase_ssubset hf').trans_le' ?_
  intro g hg
  obtain ⟨hgu, hgt⟩ := mem_sdiff.mp hg
  rcases mem_insert.mp hgu with rfl | hgu
  · exact (hgt he').elim
  · exact mem_erase.mpr ⟨(mem_erase.mp hgu).1, mem_sdiff.mpr ⟨mem_of_mem_erase hgu, hgt⟩⟩

/-- A spanning tree is minimum exactly when every non-tree edge is at least as heavy as
each edge of the unique path between its endpoints. -/
theorem isMST_iff_cycle_optimal (hT : IsSpanningTree G T) :
    IsMST G w T ↔ ∀ (a b : V), s(a, b) ∈ G.edgeSet \ T.edgeSet →
      ∀ p : T.Walk a b, p.IsPath → ∀ e ∈ p.edges, w e ≤ w s(a, b) := by
  constructor
  · intro hmin a b hf p hp e he
    obtain ⟨hs, hw⟩ := path_exchange w hT hf p hp he
    have h := hmin.2 _ hs
    linarith
  · intro hopt
    refine ⟨hT, ?_⟩
    intro U hU
    induction hcard : #(U.edgeFinset \ T.edgeFinset) using
        Nat.strong_induction_on generalizing U with
    | h n ih =>
      by_cases heq : U = T
      · simp [heq]
      obtain ⟨⟨a, b⟩, hf, hout⟩ := exists_edge_outside hT.2 hU.2 heq
      obtain ⟨p, hp⟩ := hT.2.connected.exists_isPath a b
      obtain ⟨e, hep, he, _, hs, hw⟩ := exchange_along_walk (w := w) hU hT.1 hf hout p
      have hle := hopt a b ⟨edgeSet_mono hU.1 hf, hout⟩ p hp e hep
      have hlt := exchange_decreases_difference ⟨hf, hout⟩ he.1
      have hrec := ih _ (hcard ▸ hlt) _ hs rfl
      linarith

/-- Under injective weights, any two minimum spanning trees are equal. -/
theorem eq_of_isMST_of_injOn (hinj : Set.InjOn w G.edgeSet)
    (hT : IsMST G w T) (hU : IsMST G w U) : T = U := by
  by_contra hne
  obtain ⟨⟨a, b⟩, hf, hout⟩ := exists_edge_outside hT.1.2 hU.1.2 (Ne.symm hne)
  obtain ⟨p, hp⟩ := hT.1.2.connected.exists_isPath a b
  obtain ⟨e, hep, he, _, hs, hw⟩ := exchange_along_walk (w := w) hU.1 hT.1.1 hf hout p
  have hGf := edgeSet_mono hU.1.1 hf
  have hle := (isMST_iff_cycle_optimal hT.1).mp hT a b ⟨hGf, hout⟩ p hp e hep
  have hmin := hU.2 _ hs
  have hwEq : w e = w s(a, b) := by linarith
  exact hout (hinj (edgeSet_mono hT.1.1 he.1) hGf hwEq ▸ he.1)

theorem unique_isMST_of_injOn (hG : G.Connected) (hinj : Set.InjOn w G.edgeSet) :
    ∃! T, IsMST G w T := by
  obtain ⟨T, hT⟩ := exists_isMST hG w
  exact ⟨T, hT, fun _ hU => eq_of_isMST_of_injOn hinj hU hT⟩

theorem unique_isMST_of_injOn_edgeFinset (hG : G.Connected)
    (hinj : Set.InjOn w (G.edgeFinset : Set (Sym2 V))) : ∃! T, IsMST G w T :=
  unique_isMST_of_injOn hG (by simpa using hinj)

end MinimumSpanningTreeCore
