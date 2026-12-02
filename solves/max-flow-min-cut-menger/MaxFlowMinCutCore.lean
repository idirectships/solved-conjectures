import Mathlib

/-!
# Max-Flow Min-Cut Core and Edge-Disjoint Menger's Theorem

Existence-style formalization of finite-network max-flow min-cut and directed
edge-disjoint Menger's theorem over finite vertex types (`[Fintype V]`):

- Capacities and flows are `ℕ`-valued functions `V → V → ℕ` (so integrality is
  built into the flow type).
- `flowVal s f : ℤ` is the net outflow at `s` (inflow to `s` and outflow from
  `t` are unconstrained).
- The Menger section models simple directed graphs via `unitCap E` (0/1
  capacities, no parallel edges).
- All main results are classical existence theorems rather than executable
  algorithms.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace MaxFlowMinCutCore

open Finset

variable {V : Type*}

/-- A flow `f` is valid for capacities `cap` and terminals `s, t` if it respects
edge capacities everywhere and satisfies flow conservation at every `v ∉ {s, t}`. -/
def IsValidFlow [Fintype V] (cap : V → V → ℕ) (s t : V) (f : V → V → ℕ) : Prop :=
  (∀ u v, f u v ≤ cap u v) ∧
    ∀ v, v ≠ s → v ≠ t → ∑ u, f u v = ∑ w, f v w

def zeroFlow : V → V → ℕ := fun _ _ ↦ 0

theorem isValidFlow_zero [Fintype V] (cap : V → V → ℕ) (s t : V) :
    IsValidFlow cap s t zeroFlow := by
  simp [IsValidFlow, zeroFlow]

def IsSTCut [DecidableEq V] (s t : V) (S : Finset V) : Prop := s ∈ S ∧ t ∉ S

def cutCap [Fintype V] [DecidableEq V] (cap : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, cap u v

/-- Net outflow of `f` at vertex `s`, valued in `ℤ`. -/
def flowVal [Fintype V] (s : V) (f : V → V → ℕ) : ℤ :=
  (∑ v, (f s v : ℤ)) - ∑ u, (f u s : ℤ)

def cutForwardFlow [Fintype V] [DecidableEq V] (f : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Sᶜ, f u v

def cutBackwardFlow [Fintype V] [DecidableEq V] (f : V → V → ℕ) (S : Finset V) : ℕ :=
  ∑ u ∈ Sᶜ, ∑ v ∈ S, f u v

section Cuts

variable [Fintype V] [DecidableEq V] {cap f : V → V → ℕ} {s t : V} {S : Finset V}

omit [DecidableEq V] in
private theorem balance_zero_iff (v : V) (g : V → V → ℕ) :
    flowVal v g = 0 ↔ ∑ u, g u v = ∑ w, g v w := by
  simp only [flowVal, sub_eq_zero, ← Nat.cast_sum, Nat.cast_inj]
  exact eq_comm

theorem flowVal_eq_cut_net_flow (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) :
    flowVal s f = (cutForwardFlow f S : ℤ) - (cutBackwardFlow f S : ℤ) := by
  have hsum : ∑ v ∈ S, flowVal v f = flowVal s f :=
    sum_eq_single_of_mem s hS.1 fun v hv hvs ↦
      (balance_zero_iff v f).2 (hf.2 v hvs (fun h ↦ hS.2 (h ▸ hv)))
  rw [← hsum]
  simp only [flowVal, sum_sub_distrib, cutForwardFlow, cutBackwardFlow, Nat.cast_sum]
  conv_lhs =>
    lhs
    enter [2, u]
    rw [← sum_add_sum_compl S (fun v ↦ (f u v : ℤ))]
  conv_lhs =>
    rhs
    enter [2, v]
    rw [← sum_add_sum_compl S (fun u ↦ (f u v : ℤ))]
  simp only [sum_add_distrib]
  rw [sum_comm (s := S) (t := S) (f := fun v u ↦ (f u v : ℤ)),
    sum_comm (s := S) (t := Sᶜ) (f := fun v u ↦ (f u v : ℤ))]
  abel

private theorem forward_le (hf : IsValidFlow cap s t f) (S : Finset V) :
    cutForwardFlow f S ≤ cutCap cap S :=
  sum_le_sum fun u _ ↦ sum_le_sum fun v _ ↦ hf.1 u v

theorem flowVal_le_cutCap (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) :
    flowVal s f ≤ (cutCap cap S : ℤ) := by
  rw [flowVal_eq_cut_net_flow hf hS]
  have := forward_le hf S
  omega

theorem flowVal_eq_cutCap_iff (hf : IsValidFlow cap s t f) (hS : IsSTCut s t S) :
    flowVal s f = (cutCap cap S : ℤ) ↔
      (∀ u ∈ S, ∀ v ∉ S, f u v = cap u v) ∧ (∀ u ∉ S, ∀ v ∈ S, f u v = 0) := by
  rw [flowVal_eq_cut_net_flow hf hS]
  have hle := forward_le hf S
  have hgap : cutCap cap S = cutForwardFlow f S + ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v - f u v) := by
    simp only [cutCap, cutForwardFlow, ← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦
      (Nat.add_sub_of_le (hf.1 u v)).symm
  constructor
  · intro h
    have hz : ∑ u ∈ S, ∑ v ∈ Sᶜ, (cap u v - f u v) = 0 := by omega
    have hb : cutBackwardFlow f S = 0 := by omega
    simp only [sum_eq_zero_iff, mem_compl, Nat.sub_eq_zero_iff_le] at hz
    simp only [cutBackwardFlow, sum_eq_zero_iff, mem_compl] at hb
    exact ⟨fun u hu v hv ↦ le_antisymm (hf.1 u v) (hz u hu v hv), hb⟩
  · rintro ⟨hsat, hzero⟩
    have he : cutForwardFlow f S = cutCap cap S :=
      sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ hsat u hu v (mem_compl.mp hv)
    have hb : cutBackwardFlow f S = 0 :=
      sum_eq_zero fun u hu ↦ sum_eq_zero fun v hv ↦ hzero u (mem_compl.mp hu) v hv
    omega

end Cuts

/-- Residual adjacency: either forward slack `f u v < cap u v` or positive reverse flow `0 < f v u`. -/
def resAdj (cap f : V → V → ℕ) (u v : V) : Prop := f u v < cap u v ∨ 0 < f v u

def ResReachable (cap f : V → V → ℕ) : V → V → Prop :=
  Relation.ReflTransGen (resAdj cap f)

/-- A simple directed `s`–`t` path: a duplicate-free vertex list starting at `s`,
ending at `t`, with every consecutive pair an edge in `E`. -/
def IsDirectedSTPath (E : V → V → Prop) (s t : V) (p : List V) : Prop :=
  p.Nodup ∧ p.head? = some s ∧ p.getLast? = some t ∧ ∀ e ∈ p.zip p.tail, E e.1 e.2

def pathEdges [DecidableEq V] (p : List V) : Finset (V × V) := (p.zip p.tail).toFinset

def AreEdgeDisjoint [DecidableEq V] (P : List (List V)) : Prop :=
  P.Pairwise (fun p q ↦ Disjoint (pathEdges p) (pathEdges q))

section Paths

variable {E : V → V → Prop} {a b s t : V} {l : List V}

private theorem path_cons_iff :
    IsDirectedSTPath E a t (a :: b :: l) ↔
      a ∉ b :: l ∧ E a b ∧ IsDirectedSTPath E b t (b :: l) := by
  simp [IsDirectedSTPath, List.getLast?_cons_cons, and_assoc, and_left_comm, and_comm]

private theorem path_from_member {p : List V} (hp : IsDirectedSTPath E s t p)
    (ha : a ∈ p) : ∃ q, IsDirectedSTPath E a t q := by
  induction p generalizing s with
  | nil => simp at ha
  | cons x xs ih =>
    obtain rfl : x = s := Option.some.inj hp.2.1
    rcases List.mem_cons.mp ha with rfl | h
    · exact ⟨_, hp⟩
    · cases xs with
      | nil => simp at h
      | cons y ys => exact ih (path_cons_iff.mp hp).2.2 h

private theorem path_of_reachable (h : Relation.ReflTransGen E s t) :
    ∃ p, IsDirectedSTPath E s t p := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[t], by simp [IsDirectedSTPath]⟩
  | @head x y hxy _ ih =>
    obtain ⟨p, hp⟩ := ih
    by_cases hx : x ∈ p
    · exact path_from_member hp hx
    · cases p with
      | nil => simp [IsDirectedSTPath] at hp
      | cons z zs =>
        obtain rfl : z = y := Option.some.inj hp.2.1
        exact ⟨_, path_cons_iff.mpr ⟨hx, hxy, hp⟩⟩

theorem exists_simple_path_of_resReachable {cap f : V → V → ℕ} (h : ResReachable cap f s t) :
    ∃ p, IsDirectedSTPath (resAdj cap f) s t p := path_of_reachable h

end Paths

/-- A simple path uses each unordered pair in at most one direction. -/
theorem pathEdges_asymm_of_nodup [DecidableEq V] {p : List V} (hp : p.Nodup) {u v : V}
    (he : (u, v) ∈ pathEdges p) : (v, u) ∉ pathEdges p := by
  intro hr
  induction p with
  | nil => simp [pathEdges] at he
  | cons a l ih =>
    cases l with
    | nil => simp [pathEdges] at he
    | cons b l =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hp
      simp only [pathEdges, List.tail_cons, List.zip_cons_cons, List.mem_toFinset,
        List.mem_cons, Prod.mk.injEq] at he hr
      rcases he with ⟨rfl, rfl⟩ | he
      · rcases hr with ⟨hab, _⟩ | hr
        · exact ha (List.mem_cons.mpr (Or.inl hab.symm))
        · exact ha (List.mem_cons_of_mem _ (List.of_mem_zip hr).2)
      · rcases hr with ⟨rfl, rfl⟩ | hr
        · exact ha (List.mem_cons_of_mem _ (List.of_mem_zip he).2)
        · exact ih ht (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hr)

private theorem flowVal_add [Fintype V] (v : V) (f g : V → V → ℕ) :
    flowVal v (fun u w ↦ f u w + g u w) = flowVal v f + flowVal v g := by
  simp only [flowVal, Nat.cast_add, sum_add_distrib]
  abel

private theorem flowVal_transpose [Fintype V] (v : V) (f : V → V → ℕ) :
    flowVal v (fun u w ↦ f w u) = -flowVal v f := by
  simp [flowVal]

private def pathFlow [DecidableEq V] (p : List V) (u v : V) : ℕ :=
  if (u, v) ∈ pathEdges p then 1 else 0

private def singleEdge [DecidableEq V] (a b x y : V) : ℕ :=
  if x = a then if y = b then 1 else 0 else 0

private theorem flowVal_singleEdge [Fintype V] [DecidableEq V] (a b v : V) :
    flowVal v (singleEdge a b) = (if v = a then 1 else 0) - (if v = b then 1 else 0) := by
  simp [singleEdge, flowVal, sum_ite_irrel]

private theorem pathFlow_cons [DecidableEq V] (a b : V) (l : List V) (ha : a ∉ b :: l) :
    pathFlow (a :: b :: l) = fun x y ↦ singleEdge a b x y + pathFlow (b :: l) x y := by
  funext x y
  have hh : (a, b) ∉ (b :: l).zip l := fun h ↦ ha (List.of_mem_zip h).1
  by_cases hx : x = a <;> by_cases hy : y = b <;>
    simp_all [pathFlow, pathEdges, singleEdge]

/-- The divergence of the indicator of a simple path telescopes to its endpoints. -/
private theorem pathFlow_balance [Fintype V] [DecidableEq V] {E : V → V → Prop} {s t : V}
    {p : List V} (hp : IsDirectedSTPath E s t p) (v : V) :
    flowVal v (pathFlow p) = (if v = s then 1 else 0) - (if v = t then 1 else 0) := by
  induction p generalizing s with
  | nil => simp [IsDirectedSTPath] at hp
  | cons a l ih =>
    obtain rfl : a = s := Option.some.inj hp.2.1
    cases l with
    | nil =>
      obtain rfl : a = t := Option.some.inj hp.2.2.1
      simp [flowVal, pathFlow, pathEdges]
    | cons b l =>
      obtain ⟨ha, _, htail⟩ := path_cons_iff.mp hp
      rw [pathFlow_cons _ _ _ ha, flowVal_add, flowVal_singleEdge, ih htail]
      abel

private theorem path_edge_rel [DecidableEq V] {E : V → V → Prop} {s t u v : V}
    {p : List V} (hp : IsDirectedSTPath E s t p) (h : (u, v) ∈ pathEdges p) : E u v :=
  hp.2.2.2 (u, v) (List.mem_toFinset.mp h)

section Augmentation

variable [Fintype V] [DecidableEq V] {cap f : V → V → ℕ} {s t : V}

theorem exists_augment_of_resReachable (hst : s ≠ t) (hf : IsValidFlow cap s t f)
    (h : ResReachable cap f s t) :
    ∃ g, IsValidFlow cap s t g ∧ flowVal s g = flowVal s f + 1 := by
  obtain ⟨p, hp⟩ := exists_simple_path_of_resReachable h
  -- Split the path into forward increments and reverse cancellations.
  let inc u v := if f u v < cap u v then pathFlow p u v else 0
  let rev u v := if f u v < cap u v then 0 else pathFlow p u v
  let g u v := f u v + inc u v - rev v u
  have hsplit : (fun u v ↦ inc u v + rev u v) = pathFlow p := by
    funext u v
    simp [inc, rev, apply_ite₂]
  have hinc (u v : V) : f u v + inc u v ≤ cap u v := by
    have := hf.1 u v
    dsimp [inc, pathFlow]
    split_ifs <;> omega
  have hrev (u v : V) : rev v u ≤ f u v := by
    dsimp [rev, pathFlow]
    split_ifs with hslack hedge
    · exact Nat.zero_le _
    · exact (path_edge_rel hp hedge).resolve_left hslack
    · exact Nat.zero_le _
  have hupdate : (fun u v ↦ g u v + rev v u) = fun u v ↦ f u v + inc u v := by
    funext u v
    dsimp [g]
    have := hrev u v
    omega
  have hbal (v : V) : flowVal v g = flowVal v f +
      ((if v = s then 1 else 0) - (if v = t then 1 else 0)) := by
    have h₁ := congrArg (flowVal v) hupdate
    have h₂ := congrArg (flowVal v) hsplit
    rw [flowVal_add v g (fun a b ↦ rev b a), flowVal_transpose v rev, flowVal_add v f inc] at h₁
    rw [flowVal_add v inc rev, pathFlow_balance hp] at h₂
    omega
  refine ⟨g, ⟨fun u v ↦ (Nat.sub_le ..).trans (hinc u v), ?_⟩, ?_⟩
  · intro v hvs hvt
    apply (balance_zero_iff v g).1
    simpa [hvs, hvt, (balance_zero_iff v f).2 (hf.2 v hvs hvt)] using hbal v
  · simpa [hst] using hbal s

open Classical in
theorem cut_saturated_of_not_resReachable (hf : IsValidFlow cap s t f)
    (h : ¬ ResReachable cap f s t) :
    let S := univ.filter (fun v ↦ ResReachable cap f s v)
    IsSTCut s t S ∧ flowVal s f = (cutCap cap S : ℤ) := by
  classical
  let S := univ.filter (fun v ↦ ResReachable cap f s v)
  have hmem (v : V) : v ∈ S ↔ ResReachable cap f s v := by simp [S]
  have hS : IsSTCut s t S := ⟨(hmem s).2 .refl, fun ht ↦ h ((hmem t).1 ht)⟩
  refine ⟨hS, (flowVal_eq_cutCap_iff hf hS).2 ⟨?_, ?_⟩⟩
  · intro u hu v hv
    have hn : ¬ f u v < cap u v := fun hlt ↦
      hv ((hmem v).2 (((hmem u).1 hu).tail (Or.inl hlt)))
    exact le_antisymm (hf.1 u v) (Nat.le_of_not_gt hn)
  · intro u hu v hv
    have hn : ¬ 0 < f u v := fun hpos ↦
      hu ((hmem u).2 (((hmem v).1 hv).tail (Or.inr hpos)))
    omega

private theorem exists_terminal_flow (hst : s ≠ t) {f : V → V → ℕ} (hf : IsValidFlow cap s t f) :
    ∃ g, IsValidFlow cap s t g ∧ ¬ ResReachable cap g s t := by
  classical
  by_cases hr : ResReachable cap f s t
  · obtain ⟨g, hg, hval⟩ := exists_augment_of_resReachable hst hf hr
    exact exists_terminal_flow hst hg
  · exact ⟨f, hf, hr⟩
termination_by ((cutCap cap {s} : ℤ) - flowVal s f).toNat
decreasing_by
  have hS : IsSTCut s t {s} := ⟨mem_singleton_self _, by simpa using hst.symm⟩
  have := flowVal_le_cutCap hg hS
  omega

/-- Ford–Fulkerson max-flow min-cut theorem for `ℕ`-valued capacities on a finite
vertex type: there exist a valid `ℕ`-valued flow `f` and an `s`–`t` cut `S`
simultaneously achieving maximum flow value and minimum cut capacity. -/
theorem ford_fulkerson_max_flow_min_cut (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ f S, IsValidFlow cap s t f ∧ IsSTCut s t S ∧ flowVal s f = (cutCap cap S : ℤ) ∧
      (∀ g, IsValidFlow cap s t g → flowVal s g ≤ flowVal s f) ∧
      (∀ T, IsSTCut s t T → cutCap cap S ≤ cutCap cap T) := by
  classical
  obtain ⟨f, hf, hn⟩ := exists_terminal_flow hst (isValidFlow_zero cap s t)
  obtain ⟨hS, he⟩ := cut_saturated_of_not_resReachable hf hn
  refine ⟨f, _, hf, hS, he, fun g hg ↦ he ▸ flowVal_le_cutCap hg hS, ?_⟩
  intro T hT
  have := flowVal_le_cutCap hf hT
  omega

/-- Corollary of `ford_fulkerson_max_flow_min_cut` packaging nonnegativity of the
maximum flow value and its `ℕ`-valued equality `(flowVal s f).toNat = cutCap cap S`
(integrality of `f` itself is built into the `V → V → ℕ` flow type). -/
theorem ford_fulkerson_integrality (cap : V → V → ℕ) (s t : V) (hst : s ≠ t) :
    ∃ f S, IsValidFlow cap s t f ∧ IsSTCut s t S ∧ flowVal s f = (cutCap cap S : ℤ) ∧
      0 ≤ flowVal s f ∧ (flowVal s f).toNat = cutCap cap S ∧
      (∀ g, IsValidFlow cap s t g → flowVal s g ≤ flowVal s f) ∧
      (∀ T, IsSTCut s t T → cutCap cap S ≤ cutCap cap T) := by
  obtain ⟨f, S, hf, hS, he, hmax, hmin⟩ := ford_fulkerson_max_flow_min_cut cap s t hst
  exact ⟨f, S, hf, hS, he, by omega, by omega, hmax, hmin⟩

end Augmentation

/-- Unit (0/1) capacity function of a simple directed graph with edge relation `E`. -/
def unitCap (E : V → V → Prop) [DecidableRel E] (u v : V) : ℕ := if E u v then 1 else 0

section Menger

variable [Fintype V] [DecidableEq V] {E : V → V → Prop} [DecidableRel E] {s t : V}

private theorem packing_to_flow (hst : s ≠ t) {P : List (List V)}
    (hp : ∀ p ∈ P, IsDirectedSTPath E s t p) (hd : AreEdgeDisjoint P) :
    ∃ g, IsValidFlow (unitCap E) s t g ∧ flowVal s g = (P.length : ℤ) ∧
      ∀ u v, 0 < g u v → ∃ p ∈ P, (u, v) ∈ pathEdges p := by
  induction P with
  | nil =>
    exact ⟨zeroFlow, isValidFlow_zero _ _ _, by simp [flowVal, zeroFlow],
      by simp [zeroFlow]⟩
  | cons p P ih =>
    obtain ⟨hdis, htail⟩ := List.pairwise_cons.mp hd
    have hpath := hp p List.mem_cons_self
    obtain ⟨g, hg, hval, hsupp⟩ := ih (fun q hq ↦ hp q (List.mem_cons_of_mem _ hq)) htail
    let g' u v := pathFlow p u v + g u v
    have hbal (v : V) : flowVal v g' = flowVal v (pathFlow p) + flowVal v g :=
      flowVal_add ..
    refine ⟨g', ⟨?_, ?_⟩, ?_, ?_⟩
    · intro u v
      by_cases he : (u, v) ∈ pathEdges p
      · have hz : g u v = 0 := by
          by_contra! h
          obtain ⟨q, hq, hedge⟩ := hsupp u v (by omega)
          exact disjoint_left.mp (hdis q hq) he hedge
        simp [g', pathFlow, he, hz, unitCap, path_edge_rel hpath he]
      · simpa [g', pathFlow, he] using hg.1 u v
    · intro v hvs hvt
      apply (balance_zero_iff v g').1
      rw [hbal, pathFlow_balance hpath, (balance_zero_iff v g).2 (hg.2 v hvs hvt)]
      simp [hvs, hvt]
    · rw [hbal, pathFlow_balance hpath, hval]
      simp [hst, add_comm]
    · intro u v hpos
      by_cases he : (u, v) ∈ pathEdges p
      · exact ⟨p, List.mem_cons_self, he⟩
      · obtain ⟨q, hq, hqe⟩ := hsupp u v (by simpa [g', pathFlow, he] using hpos)
        exact ⟨q, List.mem_cons_of_mem _ hq, hqe⟩

theorem edge_disjoint_paths_le_cut {P : List (List V)} {S : Finset V}
    (hp : ∀ p ∈ P, IsDirectedSTPath E s t p) (hd : AreEdgeDisjoint P) (hS : IsSTCut s t S) :
    P.length ≤ cutCap (unitCap E) S := by
  have hst : s ≠ t := fun h ↦ hS.2 (h ▸ hS.1)
  obtain ⟨g, hg, hval, _⟩ := packing_to_flow hst hp hd
  have := flowVal_le_cutCap hg hS
  omega

private theorem reachable_of_positive_value {cap f : V → V → ℕ}
    (hf : IsValidFlow cap s t f) (hpos : 0 < flowVal s f) :
    Relation.ReflTransGen (fun u v ↦ 0 < f u v) s t := by
  classical
  let R := Relation.ReflTransGen (fun u v ↦ 0 < f u v)
  let S := univ.filter (R s)
  have hmem (v : V) : v ∈ S ↔ R s v := by simp [S]
  by_contra hn
  have hS : IsSTCut s t S := ⟨(hmem s).2 .refl, fun ht ↦ hn ((hmem t).1 ht)⟩
  have hz : cutForwardFlow f S = 0 := by
    apply sum_eq_zero
    intro u hu
    apply sum_eq_zero
    intro v hv
    have hnot : ¬ 0 < f u v := fun h ↦
      (mem_compl.mp hv) ((hmem v).2 (((hmem u).1 hu).tail h))
    omega
  have := flowVal_eq_cut_net_flow hf hS
  omega

/-- Keeping the support information lets each removed path be reinserted disjointly. -/
private theorem decompose_supported (hst : s ≠ t) {f : V → V → ℕ}
    (hf : IsValidFlow (unitCap E) s t f) (hn : 0 ≤ flowVal s f) :
    ∃ P, (∀ p ∈ P, IsDirectedSTPath E s t p) ∧ AreEdgeDisjoint P ∧
      P.length = (flowVal s f).toNat ∧
      ∀ p ∈ P, ∀ e ∈ pathEdges p, 0 < f e.1 e.2 := by
  by_cases hz : flowVal s f = 0
  · exact ⟨[], by simp, List.Pairwise.nil, by simp [hz], by simp⟩
  have hreach := reachable_of_positive_value hf (by omega)
  obtain ⟨p, hp⟩ := path_of_reachable hreach
  have hone (u v : V) (he : (u, v) ∈ pathEdges p) : f u v = 1 := by
    have hl := path_edge_rel hp he
    have hu := hf.1 u v
    simp only [unitCap] at hu
    split at hu <;> omega
  have hpath : IsDirectedSTPath E s t p := by
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_⟩
    intro e he
    have hu := hf.1 e.1 e.2
    have hl := hp.2.2.2 e he
    by_contra h
    simp [unitCap, h] at hu
    omega
  let g u v := f u v - pathFlow p u v
  have hle (u v : V) : g u v ≤ f u v := Nat.sub_le ..
  have hrestore : (fun u v ↦ g u v + pathFlow p u v) = f := by
    funext u v
    by_cases he : (u, v) ∈ pathEdges p <;> simp_all [g, pathFlow]
  have hbal (v : V) : flowVal v g +
      ((if v = s then 1 else 0) - (if v = t then 1 else 0)) = flowVal v f := by
    have hh := congrArg (flowVal v) hrestore
    rwa [flowVal_add v g (pathFlow p), pathFlow_balance hp] at hh
  have hg : IsValidFlow (unitCap E) s t g := by
    refine ⟨fun u v ↦ (hle u v).trans (hf.1 u v), ?_⟩
    intro v hvs hvt
    apply (balance_zero_iff v g).1
    simpa [hvs, hvt, (balance_zero_iff v f).2 (hf.2 v hvs hvt)] using hbal v
  have hval : flowVal s g + 1 = flowVal s f := by simpa [hst] using hbal s
  obtain ⟨P, hP, hd, hlen, hsupp⟩ := decompose_supported hst hg (by omega)
  refine ⟨p :: P, ?_, List.pairwise_cons.mpr ⟨?_, hd⟩, ?_, ?_⟩
  · simpa only [List.forall_mem_cons] using And.intro hpath hP
  · intro q hq
    apply disjoint_left.mpr
    rintro ⟨u, v⟩ he hqe
    have hh := hsupp q hq (u, v) hqe
    simp [g, pathFlow, he, hone u v he] at hh
  · simp only [List.length_cons]
    omega
  · intro q hq e he
    rcases List.mem_cons.mp hq with rfl | hq
    · exact path_edge_rel (E := fun u v ↦ 0 < f u v) hp he
    · exact (hsupp q hq e he).trans_le (hle ..)
termination_by (flowVal s f).toNat
decreasing_by
  change (flowVal s g).toNat < (flowVal s f).toNat
  omega

/-- Extracts a family of edge-disjoint simple directed `s`–`t` paths whose count
equals `(flowVal s f).toNat` from a unit-capacity flow with nonnegative value
(does not decompose any remaining cyclic circulation). -/
theorem unit_flow_path_decomposition (hst : s ≠ t) {f : V → V → ℕ}
    (hf : IsValidFlow (unitCap E) s t f) (hn : 0 ≤ flowVal s f) :
    ∃ P, (∀ p ∈ P, IsDirectedSTPath E s t p) ∧ AreEdgeDisjoint P ∧
      P.length = (flowVal s f).toNat := by
  obtain ⟨P, hp, hd, hlen, _⟩ := decompose_supported hst hf hn
  exact ⟨P, hp, hd, hlen⟩

/-- Edge-disjoint directed Menger's theorem on a finite simple digraph: the
maximum number of edge-disjoint directed `s`–`t` paths equals the minimum
number of directed edges crossing an `s`–`t` cut. -/
theorem menger_edge_disjoint (E : V → V → Prop) [DecidableRel E] (s t : V) (hst : s ≠ t) :
    ∃ P S, (∀ p ∈ P, IsDirectedSTPath E s t p) ∧ AreEdgeDisjoint P ∧ IsSTCut s t S ∧
      P.length = cutCap (unitCap E) S ∧
      (∀ Q, (∀ q ∈ Q, IsDirectedSTPath E s t q) → AreEdgeDisjoint Q → Q.length ≤ P.length) ∧
      (∀ T, IsSTCut s t T → cutCap (unitCap E) S ≤ cutCap (unitCap E) T) := by
  obtain ⟨f, S, hf, hS, _, hn, he, _, hmin⟩ := ford_fulkerson_integrality (unitCap E) s t hst
  obtain ⟨P, hp, hd, hlen⟩ := unit_flow_path_decomposition hst hf hn
  refine ⟨P, S, hp, hd, hS, hlen.trans he, ?_, hmin⟩
  intro Q hQ hdQ
  rw [hlen, he]
  exact edge_disjoint_paths_le_cut hQ hdQ hS

end Menger

end MaxFlowMinCutCore
