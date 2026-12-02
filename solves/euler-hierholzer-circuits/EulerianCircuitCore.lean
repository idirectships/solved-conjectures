import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace EulerianCircuitCore

open SimpleGraph
open scoped Sym2

variable {V : Type*}

section Necessary

variable (G : SimpleGraph V)

theorem even_card_odd_degree [Fintype V] [DecidableRel G.Adj] :
    Even (Finset.filter (fun v ↦ Odd (G.degree v)) Finset.univ).card :=
  G.even_card_odd_degree_vertices

variable [DecidableEq V]

def HasEulerianCircuit : Prop := ∃ (u : V) (p : G.Walk u u), p.IsEulerian

def HasEulerianTrailBetween (u v : V) : Prop := ∃ p : G.Walk u v, p.IsEulerian

def HasEulerianTrail : Prop := ∃ (u v : V) (p : G.Walk u v), p.IsEulerian

variable {G} {u v : V}

theorem reachable_of_eulerian_trail {p : G.Walk u v} (hp : p.IsEulerian) :
    ∀ w, ¬ G.IsIsolated w → G.Reachable u w :=
  fun w hw ↦ (p.takeUntil w (hp.mem_support_of_not_isIsolated hw)).reachable

theorem reachable_of_eulerian_circuit {p : G.Walk u u} (hp : p.IsEulerian) :
    ∀ w, ¬ G.IsIsolated w → G.Reachable u w :=
  reachable_of_eulerian_trail hp

variable [Fintype V] [DecidableRel G.Adj]

theorem reachable_of_eulerian_circuit_of_degree_ne_zero {p : G.Walk u u} (hp : p.IsEulerian) :
    ∀ w, G.degree w ≠ 0 → G.Reachable u w :=
  fun w hw ↦ reachable_of_eulerian_circuit hp w <|
    exists_adj_iff_not_isIsolated.mp ((G.degree_pos_iff_exists_adj w).mp (Nat.pos_of_ne_zero hw))

theorem even_degree_of_eulerian_circuit {p : G.Walk u u} (hp : p.IsEulerian) :
    ∀ w, Even (G.degree w) :=
  fun _ ↦ hp.even_degree_iff.mpr (by simp)

theorem odd_degree_endpoints_of_open_eulerian_trail {p : G.Walk u v} (huv : u ≠ v)
    (hp : p.IsEulerian) : Odd (G.degree u) ∧ Odd (G.degree v) := by
  simp [← Nat.not_even_iff_odd, hp.even_degree_iff, huv]

theorem even_degree_internal_of_open_eulerian_trail {p : G.Walk u v} (hp : p.IsEulerian) :
    ∀ w, w ≠ u → w ≠ v → Even (G.degree w) :=
  fun _ h₁ h₂ ↦ hp.even_degree_iff.mpr fun _ ↦ ⟨h₁, h₂⟩

end Necessary

section Deletion

variable {G : SimpleGraph V} [DecidableEq V] {u v : V}

private instance decidableMemWalkEdgeSet (p : G.Walk u v) : DecidablePred (· ∈ p.edgeSet) :=
  fun e ↦ inferInstanceAs (Decidable (e ∈ p.edges))

variable [Fintype V] [DecidableRel G.Adj]

/-- Partition the edges incident to a vertex into surviving and traversed edges. -/
private theorem degree_partition {p : G.Walk u v} (hp : p.IsTrail) (x : V) :
    (G.deleteEdges p.edgeSet).degree x + p.edges.countP (fun e ↦ x ∈ e) = G.degree x := by
  let used := hp.edgesFinset.filter (fun e ↦ x ∈ e)
  have mem_used (e : Sym2 V) : e ∈ used ↔ e ∈ p.edges ∧ x ∈ e := by
    simp [used, Walk.IsTrail.edgesFinset]
  have sub : used ⊆ G.incidenceFinset x := by
    intro e he
    obtain ⟨he, hx⟩ := (mem_used e).mp he
    exact mem_incidenceFinset.mpr ⟨p.edges_subset_edgeSet he, hx⟩
  have partition : (G.deleteEdges p.edgeSet).incidenceFinset x = G.incidenceFinset x \ used := by
    ext e
    simp only [mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq, edgeSet_deleteEdges,
      Set.mem_sdiff, Walk.mem_edgeSet, Finset.mem_sdiff, mem_used]
    tauto
  have count : used.card = p.edges.countP (fun e ↦ x ∈ e) := by
    rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
    rfl
  rw [← card_incidenceFinset_eq_degree, ← card_incidenceFinset_eq_degree, partition, ← count]
  exact Finset.card_sdiff_add_card_eq_card sub

theorem even_degree_deleteEdges_of_closed_trail {p : G.Walk u u} (hp : p.IsTrail)
    (heven : ∀ x, Even (G.degree x)) (x : V) : Even ((G.deleteEdges p.edgeSet).degree x) := by
  have h := heven x
  rw [← degree_partition hp x, Nat.even_add] at h
  exact h.mpr ((hp.even_countP_edges_iff x).mpr (by simp))

/-- Deleting the edges of any positive-length walk strictly decreases the edge count. -/
theorem card_edgeFinset_deleteEdges_lt {p : G.Walk u v} (hne : 0 < p.length) :
    (G.deleteEdges p.edgeSet).edgeFinset.card < G.edgeFinset.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_of_subset (fun e he ↦ mem_edgeFinset.mpr <|
    (edgeSet_deleteEdges (G := G) p.edgeSet ▸ mem_edgeFinset.mp he).1) |>.mpr
  obtain ⟨e, he⟩ := List.exists_mem_of_length_pos (p.length_edges.symm ▸ hne)
  exact ⟨e, mem_edgeFinset.mpr (p.edges_subset_edgeSet he), by simpa using
    (show ¬ (e ∈ G.edgeSet ∧ e ∉ p.edges) from fun h ↦ h.2 he)⟩

end Deletion

section MaximalTrails

variable {G : SimpleGraph V} {u v : V}

/-- Maximum length with a prescribed initial vertex and a free terminal vertex. -/
def IsMaximumFrom (p : G.Walk u v) : Prop :=
  ∀ (w : V) (q : G.Walk u w), q.IsTrail → q.length ≤ p.length

private theorem exists_maximum_from (G : SimpleGraph V) [Fintype G.edgeSet] (u : V) :
    ∃ (v : V) (p : G.Walk u v), p.IsTrail ∧ IsMaximumFrom p := by
  let lengths := {n | ∃ (v : V) (p : G.Walk u v), p.IsTrail ∧ p.length = n}
  have finite : lengths.Finite := (Set.finite_le_nat G.edgeFinset.card).subset
    fun n ⟨_, _, hp, hn⟩ ↦ hn ▸ hp.length_le_card_edgeFinset
  obtain ⟨n, ⟨⟨v, p, hp, hn⟩, hmax⟩⟩ := finite.exists_maximal ⟨0, u, Walk.nil, by simp⟩
  refine ⟨v, p, hp, fun w q hq ↦ ?_⟩
  have h := hmax (show q.length ∈ lengths from ⟨w, q, hq, rfl⟩)
  omega

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

private theorem residual_degree_end_eq_zero {p : G.Walk u v} (hp : p.IsTrail)
    (hm : IsMaximumFrom p) : (G.deleteEdges p.edgeSet).degree v = 0 := by
  by_contra! h
  obtain ⟨w, hw⟩ := ((G.deleteEdges p.edgeSet).degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero h)
  obtain ⟨hadj, hfresh⟩ := deleteEdges_adj.mp hw
  have bound := hm w (p.concat hadj) (hp.concat hadj hfresh)
  simp at bound

/-- At the saturated endpoint, the parity of the degree detects closure. -/
private theorem even_degree_end_iff_closed {p : G.Walk u v} (hp : p.IsTrail)
    (hm : IsMaximumFrom p) : Even (G.degree v) ↔ u = v := by
  rw [← degree_partition hp v, residual_degree_end_eq_zero hp hm, zero_add,
    hp.even_countP_edges_iff]
  simp

theorem maximum_trail_closed_of_even_degree {p : G.Walk u v} (hp : p.IsTrail)
    (hm : IsMaximumFrom p) (heven : ∀ x, Even (G.degree x)) : u = v :=
  (even_degree_end_iff_closed hp hm).mp (heven v)

omit [DecidableEq V] in
theorem maximum_trail_length_pos {p : G.Walk u v} (hm : IsMaximumFrom p)
    (hu : G.degree u ≠ 0) : 0 < p.length := by
  obtain ⟨w, h⟩ := (G.degree_pos_iff_exists_adj u).mp (Nat.pos_of_ne_zero hu)
  exact hm w h.toWalk (by simp)

end MaximalTrails

section Splicing

variable {G : SimpleGraph V} [DecidableEq V] {u v x : V}

/-- Insert a closed trail from the unused graph at a visit to its base vertex. -/
theorem splice_closed_trail {p : G.Walk u v} (hp : p.IsTrail) (hx : x ∈ p.support)
    {q : (G.deleteEdges p.edgeSet).Walk x x} (hq : q.IsTrail) :
    ∃ p' : G.Walk u v, p'.IsTrail ∧ p'.edges.length = p.edges.length + q.edges.length := by
  let a := p.takeUntil x hx
  let b := p.dropUntil x hx
  let c := q.mapLe (G.deleteEdges_le p.edgeSet)
  have hab : a.append b = p := p.take_spec hx
  have ht : (a.append b).IsTrail := hab ▸ hp
  obtain ⟨ha, hb, hdis⟩ := (Walk.isTrail_append a b).mp ht
  have fresh : (a.edges ++ b.edges).Disjoint c.edges := by
    rw [← Walk.edges_append, hab]
    intro e he hce
    have hqe : e ∈ q.edges := by simpa [c, Walk.edges_mapLe_eq_edges] using hce
    exact (edgeSet_deleteEdges (G := G) p.edgeSet ▸ q.edges_subset_edgeSet hqe).2 he
  obtain ⟨hac, hbc⟩ := List.disjoint_append_left.mp fresh
  refine ⟨a.append (c.append b), (Walk.isTrail_append ..).mpr ⟨ha, ?_, ?_⟩, ?_⟩
  · exact (Walk.isTrail_append ..).mpr ⟨hq.mapLe _, hb, hbc.symm⟩
  · rw [Walk.edges_append, List.disjoint_append_right]
    exact ⟨hac, hdis⟩
  · have hlen := congrArg Walk.length hab
    simp only [Walk.length_append] at hlen
    simp only [Walk.length_edges, Walk.length_append, c, Walk.length_mapLe]
    omega

end Splicing

section Hierholzer

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {u v : V}

/-- A maximum trail whose residual graph has even degrees exhausts the reachable edges.
An unused edge at a visited vertex would supply a positive-length circuit to splice. -/
private theorem eulerian_of_maximum_of_even_residual {p : G.Walk u v} (hp : p.IsTrail)
    (hm : IsMaximumFrom p) (heven : ∀ x, Even ((G.deleteEdges p.edgeSet).degree x))
    (hreach : ∀ x, G.degree x ≠ 0 → G.Reachable u x) : p.IsEulerian := by
  let R := G.deleteEdges p.edgeSet
  have exhausted (x : V) (hx : x ∈ p.support) : R.degree x = 0 := by
    by_contra hn
    obtain ⟨y, q, hq, hm'⟩ := exists_maximum_from R x
    obtain rfl := maximum_trail_closed_of_even_degree hq hm' heven
    have hpos := maximum_trail_length_pos hm' hn
    obtain ⟨r, hr, hlen⟩ := splice_closed_trail hp hx hq
    simp only [Walk.length_edges] at hlen
    have := hm _ r hr
    omega
  have used {x y : V} (hx : x ∈ p.support) (hxy : G.Adj x y) : s(x, y) ∈ p.edges := by
    by_contra h
    have hadj : R.Adj x y := deleteEdges_adj.mpr ⟨hxy, h⟩
    have hpos := hadj.degree_pos_left
    rw [exhausted x hx] at hpos
    omega
  have visited {x : V} (hr : G.Reachable u x) : x ∈ p.support := by
    rw [reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact p.start_mem_support
    | tail _ hxy ih => exact p.snd_mem_support_of_mem_edges (used ih hxy)
  apply hp.isEulerian_of_forall_mem
  rintro ⟨x, y⟩ hxy
  change G.Adj x y at hxy
  exact used (visited (hreach x hxy.degree_pos_left.ne')) hxy

/-- The parity profile prescribes the endpoint of a longest trail. Removing that trail
leaves even residual degrees, so the same splicing argument handles open and closed walks. -/
private theorem exists_eulerian_of_parity_of_reachable
    (hpar : ∀ x, Even (G.degree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v))
    (hr : ∀ x, G.degree x ≠ 0 → G.Reachable u x) : ∃ p : G.Walk u v, p.IsEulerian := by
  obtain ⟨t, p, hp, hm⟩ := exists_maximum_from G u
  have hend := (even_degree_end_iff_closed hp hm).symm.trans (hpar t)
  have htv : t = v := by
    by_cases huv : u = v
    · exact (hend.mpr (by simp [huv])).symm.trans huv
    · by_contra h
      by_cases htu : t = u
      · exact (hend.mp htu.symm huv).1 htu
      · exact htu (hend.mpr (fun _ ↦ ⟨htu, h⟩)).symm
  subst t
  refine ⟨p, eulerian_of_maximum_of_even_residual hp hm (fun x ↦ ?_) hr⟩
  have h := (hpar x).trans (hp.even_countP_edges_iff x).symm
  rw [← degree_partition hp x, Nat.even_add] at h
  tauto

theorem exists_eulerian_circuit_of_even_degree_of_reachable
    (heven : ∀ w, Even (G.degree w)) (hr : ∀ w, G.degree w ≠ 0 → G.Reachable u w) :
    ∃ p : G.Walk u u, p.IsEulerian :=
  exists_eulerian_of_parity_of_reachable (fun x ↦ by simp [heven x]) hr

theorem hasEulerianCircuit_of_connected_of_even_degree (hc : G.Connected)
    (heven : ∀ w, Even (G.degree w)) : HasEulerianCircuit G := by
  obtain ⟨u⟩ := hc.nonempty
  exact ⟨u, exists_eulerian_circuit_of_even_degree_of_reachable heven (fun w _ ↦ hc u w)⟩

end Hierholzer

section Characterizations

variable {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem hasEulerianCircuit_iff_even_degree (hc : G.Connected) :
    HasEulerianCircuit G ↔ ∀ w, Even (G.degree w) :=
  ⟨fun ⟨_, _, hp⟩ ↦ even_degree_of_eulerian_circuit hp,
    hasEulerianCircuit_of_connected_of_even_degree hc⟩

theorem hasEulerianTrailBetween_iff_odd_endpoints (hc : G.Connected) {u v : V} (huv : u ≠ v) :
    HasEulerianTrailBetween G u v ↔ Odd (G.degree u) ∧ Odd (G.degree v) ∧
      ∀ w, w ≠ u → w ≠ v → Even (G.degree w) := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hu, hv⟩ := odd_degree_endpoints_of_open_eulerian_trail huv hp
    exact ⟨hu, hv, even_degree_internal_of_open_eulerian_trail hp⟩
  · rintro ⟨hu, hv, hi⟩
    apply exists_eulerian_of_parity_of_reachable _ (fun w _ ↦ hc u w)
    intro x
    by_cases hxu : x = u
    · subst x
      simpa [huv] using hu
    by_cases hxv : x = v
    · subst x
      simpa [huv] using hv
    simp [hxu, hxv, hi x hxu hxv]

theorem hasEulerianTrail_iff_card_odd_degree (hc : G.Connected) :
    HasEulerianTrail G ↔ (Finset.univ.filter (fun w ↦ Odd (G.degree w))).card = 0 ∨
      (Finset.univ.filter (fun w ↦ Odd (G.degree w))).card = 2 := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    exact hp.card_filter_odd_degree rfl
  · rintro (hzero | htwo)
    · have hempty := Finset.card_eq_zero.mp hzero
      have heven (x : V) : Even (G.degree x) := by
        by_contra h
        have hx : x ∈ Finset.univ.filter (fun w ↦ Odd (G.degree w)) := by
          simp [Nat.not_even_iff_odd.mp h]
        simp [hempty] at hx
      obtain ⟨u, p, hp⟩ := hasEulerianCircuit_of_connected_of_even_degree hc heven
      exact ⟨u, u, p, hp⟩
    · obtain ⟨u, v, huv, hset⟩ := Finset.card_eq_two.mp htwo
      have odds (x : V) : Odd (G.degree x) ↔ x = u ∨ x = v := by
        simpa using Finset.ext_iff.mp hset x
      refine ⟨u, v, (hasEulerianTrailBetween_iff_odd_endpoints hc huv).mpr
        ⟨(odds u).mpr (.inl rfl), (odds v).mpr (.inr rfl), ?_⟩⟩
      intro x hxu hxv
      rw [← Nat.not_odd_iff_even, odds]
      simp [hxu, hxv]

theorem hasEulerianTrail_iff_card_odd_degree_le_two (hc : G.Connected) :
    HasEulerianTrail G ↔ (Finset.univ.filter (fun w ↦ Odd (G.degree w))).card ≤ 2 := by
  rw [hasEulerianTrail_iff_card_odd_degree hc]
  obtain ⟨k, hk⟩ := even_card_odd_degree G
  omega

end Characterizations

section Konigsberg

/-- The complete graph on four vertices provides a simple-graph analogue of the Königsberg
parity obstruction (the historical bridge graph is a multigraph with degrees 5, 3, 3, 3):
all four vertices have odd degree 3. -/
theorem k4_degree_eq_three (v : Fin 4) : (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
  decide +revert

theorem k4_not_hasEulerianCircuit : ¬ HasEulerianCircuit (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨u, p, hp⟩
  have h := even_degree_of_eulerian_circuit hp 0
  rw [k4_degree_eq_three] at h
  exact (by decide : ¬ Even 3) h

theorem k4_not_hasEulerianTrail : ¬ HasEulerianTrail (⊤ : SimpleGraph (Fin 4)) := by
  rintro ⟨u, v, p, hp⟩
  have h := hp.card_filter_odd_degree rfl
  simp [show Odd 3 by decide] at h

end Konigsberg

end EulerianCircuitCore
