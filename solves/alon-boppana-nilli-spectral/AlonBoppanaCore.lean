import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# Tree walks and the second adjacency eigenvalue

Tree addresses record the child chosen at each outward step. An inward step
deletes the last choice. A ballot count gives a Catalan lower bound for
the number of returns.

For the eigenvalue estimate, successive edge-centered shells have nonincreasing
mass after weighting by the square of the radial function. The last shell
therefore carries at most a fraction `1 / (k + 1)` of the total mass. Applying
this estimate at two separated edges gives the stated Rayleigh bound.
-/

open Finset Matrix
open scoped BigOperators Matrix
noncomputable section

namespace AlonBoppana

/-- Walk instructions ending at the root from an address at height `h`. At
height zero only a push is available. At positive height one can pop or push. -/
def TreeReturn (d : ℕ) : (n h : ℕ) → Type
  | 0, 0 => Unit
  | 0, _ + 1 => Empty
  | n + 1, 0 => Fin d × TreeReturn d n 1
  | n + 1, h + 1 => TreeReturn d n h ⊕ (Fin (d - 1) × TreeReturn d n (h + 2))

instance treeReturnFintype (d : ℕ) : (n h : ℕ) → Fintype (TreeReturn d n h)
  | 0, 0 => inferInstanceAs (Fintype Unit)
  | 0, _ + 1 => inferInstanceAs (Fintype Empty)
  | n + 1, 0 => by
    letI := treeReturnFintype d n 1
    exact inferInstanceAs (Fintype (_ × _))
  | n + 1, h + 1 => by
    letI := treeReturnFintype d n h
    letI := treeReturnFintype d n (h + 2)
    exact inferInstanceAs (Fintype (_ ⊕ (_ × _)))

/-- Number of length-`2 * k` returns to the root. -/
def treeClosedWalkCount (d k : ℕ) := Fintype.card (TreeReturn d (2 * k) 0)

/-- An address records child ports in reverse order, so deleting the head
moves to the parent. -/
def ValidAddress (d : ℕ) : List ℕ → Prop
  | [] => True
  | i :: p => i < (if p = [] then d else d - 1) ∧ ValidAddress d p

abbrev TreeVertex (d : ℕ) := {p : List ℕ // ValidAddress d p}
def treeRoot (d : ℕ) : TreeVertex d := ⟨[], trivial⟩

/-- A parent and each of its children form the edges of the regular tree. -/
def regularTree (d : ℕ) : SimpleGraph (TreeVertex d) where
  Adj x y := (∃ i, y.val = i :: x.val) ∨ (∃ i, x.val = i :: y.val)
  symm := ⟨fun _ _ ↦ Or.symm⟩
  loopless := ⟨fun x he ↦ by
    rcases he with ⟨i, hi⟩ | ⟨i, hi⟩ <;> have hh := congrArg List.length hi <;> simp at hh⟩

private def child {d : ℕ} (x : TreeVertex d) (i : Fin (if x.val = [] then d else d - 1)) :
    TreeVertex d := ⟨i.val :: x.val, i.isLt, x.property⟩

private theorem child_injective {d : ℕ} (x : TreeVertex d) : Function.Injective (child x) := by
  intro i j h
  exact Fin.ext (List.cons.inj (congrArg Subtype.val h)).1

private theorem child_surj {d : ℕ} {x y : TreeVertex d} (h : ∃ i, y.val = i :: x.val) :
    ∃ i, child x i = y := by
  obtain ⟨i, hi⟩ := h
  have hv := y.property
  rw [hi] at hv
  exact ⟨⟨i, hv.1⟩, Subtype.ext hi.symm⟩

private def ports {d : ℕ} (x : TreeVertex d) (j : Fin (if x.val = [] then d else d - 1)) :
    Option (Fin (d - 1)) → TreeVertex d
  | none => x
  | some i => child (child x j) i

private theorem ports_injective {d : ℕ} (x : TreeVertex d) (j) : Function.Injective (ports x j) := by
  intro i l he
  cases i <;> cases l
  · rfl
  · have hh := congrArg (fun z ↦ z.val.length) he
    simp [ports, child] at hh
    omega
  · have hh := congrArg (fun z ↦ z.val.length) he
    simp [ports, child] at hh
    omega
  · exact congrArg some (child_injective (child x j) he)

private theorem ports_adj {d : ℕ} (x : TreeVertex d) (j) (i) :
    (regularTree d).Adj (child x j) (ports x j i) := by
  cases i with
  | none => exact Or.inr ⟨_, rfl⟩
  | some i => exact Or.inl ⟨_, rfl⟩

private theorem ports_onto {d : ℕ} (x : TreeVertex d) (j) (y : TreeVertex d)
    (h : (regularTree d).Adj (child x j) y) : ∃ i, ports x j i = y := by
  rcases h with h | ⟨i, hi⟩
  · obtain ⟨i, rfl⟩ := child_surj h
    exact ⟨some i, rfl⟩
  · exact ⟨none, Subtype.ext (List.cons.inj hi).2⟩

private theorem root_onto {d : ℕ} (y : TreeVertex d) (h : (regularTree d).Adj (treeRoot d) y) :
    ∃ i : Fin d, child (treeRoot d) i = y := by
  rcases h with h | ⟨_, hi⟩
  · exact child_surj h
  · contradiction

private def stepEquiv {W I : Type*} (H : SimpleGraph W) {x z : W} (n : ℕ)
    (next : I → W) (hinj : Function.Injective next) (ha : ∀ i, H.Adj x (next i))
    (hall : ∀ y, H.Adj x y → ∃ i, next i = y) :
    (Σ i, {w : H.Walk (next i) z // w.length = n}) ≃ {w : H.Walk x z // w.length = n + 1} := by
  let pre (p : Σ i, {w : H.Walk (next i) z // w.length = n}) :
      {w : H.Walk x z // w.length = n + 1} := ⟨.cons (ha p.1) p.2.val, by simp [p.2.property]⟩
  refine Equiv.ofBijective pre ⟨?_, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    have hh : SimpleGraph.Walk.cons (ha i) a.val = .cons (ha j) b.val := congrArg Subtype.val h
    have hn : next i = next j := by simpa using congrArg SimpleGraph.Walk.snd hh
    obtain rfl := hinj hn
    congr 1
    exact Subtype.ext (by simpa using hh)
  · rintro ⟨w, hw⟩
    cases w with
    | nil => simp at hw
    | cons h w =>
      obtain ⟨i, rfl⟩ := hall _ h
      exact ⟨⟨i, w, Nat.succ.inj hw⟩, rfl⟩

private def sigmaOption {I : Type*} (B : Option I → Type*) :
    B none ⊕ (Σ i, B (some i)) ≃ Σ i, B i where
  toFun
    | .inl b => ⟨none, b⟩
    | .inr ⟨i, b⟩ => ⟨some i, b⟩
  invFun
    | ⟨none, b⟩ => .inl b
    | ⟨some i, b⟩ => .inr ⟨i, b⟩
  left_inv := by rintro (b|⟨i, b⟩) <;> rfl
  right_inv := by rintro ⟨_|i, b⟩ <;> rfl

/-- The instructions are in bijection with ordinary graph walks of the stated
length from the address to the root. -/
def treeReturnEquiv (d n : ℕ) (x : TreeVertex d) :
    TreeReturn d n x.val.length ≃ {w : (regularTree d).Walk x (treeRoot d) // w.length = n} := by
  induction n generalizing x with
  | zero =>
    rcases x with ⟨_ | ⟨i, p⟩, h⟩
    · exact ⟨fun _ ↦ ⟨.nil, rfl⟩, fun _ ↦ (), fun _ ↦ rfl, fun ⟨w, hw⟩ ↦ by
        cases w with
        | nil => rfl
        | cons _ p => exact (Nat.succ_ne_zero _ hw).elim⟩
    · refine @Equiv.equivOfIsEmpty Empty _ _ ?_
      constructor
      rintro ⟨w, hw⟩
      have hh := congrArg Subtype.val (w.eq_of_length_eq_zero hw)
      contradiction
  | succ n ih =>
    rcases x with ⟨_ | ⟨j, p⟩, h⟩
    · let root := treeRoot d
      exact ((Equiv.sigmaEquivProd (Fin d) (TreeReturn d n 1)).symm.trans
        (Equiv.sigmaCongrRight (fun i ↦ ih (child root i)))).trans
        (stepEquiv _ n (child root) (child_injective _) (fun i ↦ Or.inl ⟨_, rfl⟩) root_onto)
    · let t : TreeVertex d := ⟨p, h.2⟩
      let j' : Fin (if p = [] then d else d - 1) := ⟨j, h.1⟩
      let B (i : Option (Fin (d - 1))) := TreeReturn d n (ports t j' i).val.length
      let e := Equiv.sumCongr (Equiv.refl (B none))
        (Equiv.sigmaEquivProd (Fin (d - 1)) (TreeReturn d n (p.length + 2))).symm
      exact (((e.trans (sigmaOption B)).trans (Equiv.sigmaCongrRight
        (fun i ↦ ih (ports t j' i)))).trans (stepEquiv _ n (ports t j')
        (ports_injective t j') (ports_adj t j') (ports_onto t j')))

/-- The numerical count agrees with the cardinality of rooted closed walks in the tree. -/
theorem treeClosedWalkCount_eq_card (d k : ℕ) :
    treeClosedWalkCount d k =
      Nat.card {w : (regularTree d).Walk (treeRoot d) (treeRoot d) // w.length = 2 * k} := by
  rw [← Nat.card_congr (treeReturnEquiv d (2 * k) (treeRoot d))]
  exact (Nat.card_eq_fintype_card).symm

private def neighborEquiv {W I : Type*} {H : SimpleGraph W} {x : W} (next : I → W)
    (hinj : Function.Injective next) (ha : ∀ i, H.Adj x (next i))
    (hall : ∀ y, H.Adj x y → ∃ i, next i = y) : I ≃ H.neighborSet x := by
  refine Equiv.ofBijective (fun i ↦ ⟨next i, ha i⟩) ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), ?_⟩
  intro ⟨y, hy⟩
  obtain ⟨i, hi⟩ := hall y hy
  exact ⟨i, Subtype.ext hi⟩

private def rootNeighbors (d : ℕ) : Fin d ≃ (regularTree d).neighborSet (treeRoot d) :=
  neighborEquiv (child (treeRoot d)) (child_injective _) (fun _ ↦ Or.inl ⟨_, rfl⟩) root_onto

private def childNeighbors {d : ℕ} (p : TreeVertex d) (i) :
    Option (Fin (d - 1)) ≃ (regularTree d).neighborSet (child p i) :=
  neighborEquiv (ports p i) (ports_injective p i) (ports_adj p i) (ports_onto p i)

instance treeLocallyFinite (d : ℕ) : (regularTree d).LocallyFinite := by
  rintro ⟨_ | ⟨i, p⟩, h⟩
  · exact Fintype.ofEquiv (Fin d) (rootNeighbors d)
  · exact Fintype.ofEquiv (Option (Fin (d - 1))) (childNeighbors ⟨p, h.2⟩ ⟨i, h.1⟩)

theorem regularTree_regular {d : ℕ} (hd : 2 ≤ d) : (regularTree d).IsRegularOfDegree d := by
  intro x
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  rcases x with ⟨_ | ⟨i, p⟩, h⟩
  · exact (Fintype.card_congr (rootNeighbors d)).symm.trans (Fintype.card_fin d)
  · have hh := (Fintype.card_congr (childNeighbors (d := d) ⟨p, h.2⟩ ⟨i, h.1⟩)).symm
    simp only [Fintype.card_option, Fintype.card_fin] at hh
    exact hh.trans (by omega)

theorem regularTree_infinite {d : ℕ} (hd : 2 ≤ d) : Infinite (TreeVertex d) := by
  have valid (n : ℕ) : ValidAddress d (List.replicate n 0) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [List.replicate_succ]
      exact ⟨by split <;> omega, ih⟩
  apply Infinite.of_injective (fun n : ℕ ↦ (⟨_, valid n⟩ : TreeVertex d))
  intro m n h
  simpa using congrArg (fun z ↦ z.val.length) h

private theorem child_bridge {d : ℕ} (x : TreeVertex d) (j) :
    (regularTree d).IsBridge s(x, child x j) := by
  let c := child x j
  let inside (v : TreeVertex d) := c.val <:+ v.val
  have step {v w : TreeVertex d} (i : ℕ) (hi : w.val = i :: v.val) (hne : s(v, w) ≠ s(x, c)) :
      inside v ↔ inside w := by
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨i :: a, by rw [hi, ← ha]; rfl⟩
    · rintro ⟨a, ha⟩
      cases a with
      | nil =>
        have hw : c = w := Subtype.ext (by simpa using ha)
        have hv : x = v := Subtype.ext (List.cons.inj (hw ▸ hi : c.val = i :: v.val)).2
        exact (hne (by rw [← hv, ← hw])).elim
      | cons t l =>
        exact ⟨l,(List.cons.inj (ha.trans hi)).2⟩
  have walk {v w : TreeVertex d} (p : (regularTree d).Walk v w) (hn : s(x, c) ∉ p.edges) :
      inside v ↔ inside w := by
    induction p with
    | nil => rfl
    | @cons v t w h p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hn
      apply Iff.trans _ (ih hn.2)
      rcases h with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact step i hi (Ne.symm hn.1)
      · exact (step i hi (by rw [show s(t, v) = s(v, t) from Sym2.eq_swap]; exact Ne.symm hn.1)).symm
  apply SimpleGraph.isBridge_iff_forall_walk_mem_edges.mpr
  intro p
  by_contra hn
  have hx : inside x := (walk p hn).mpr (List.suffix_refl _)
  have hh := hx.length_le
  change x.val.length + 1 ≤ x.val.length at hh
  omega

theorem regularTree_isTree (d : ℕ) : (regularTree d).IsTree := by
  constructor
  · apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨treeRoot d, ?_⟩
    rintro ⟨p, h⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons i p ih =>
      exact (ih h.2).trans (SimpleGraph.Adj.reachable (G := regularTree d)
        (u := ⟨p, h.2⟩) (v := ⟨i :: p, h⟩) (Or.inl ⟨i, rfl⟩))
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro v w h
    rcases h with h | h
    · obtain ⟨i, rfl⟩ := child_surj h
      exact child_bridge v i
    · obtain ⟨i, rfl⟩ := child_surj h
      rw [Sym2.eq_swap]
      exact child_bridge w i

/-- The reflection-principle difference for paths descending from height `h`
with `k` outward steps. -/
private def ballot (h k : ℕ) : ℤ :=
  ((h + 2 * k).choose k : ℤ) - ((h + 2 * k).choose (h + k + 1) : ℤ)

private lemma ballot_zero (h : ℕ) : ballot h 0 = 1 := by simp [ballot]

private lemma ballot_root (k : ℕ) : ballot 0 (k + 1) = ballot 1 k := by
  simp only [ballot, zero_add]
  rw [show 2 * (k + 1) = (1 + 2 * k) + 1 by omega, Nat.choose_succ_succ, Nat.choose_succ_succ]
  rw [show 1 + k + 1 = k + 1 + 1 by omega]
  push_cast
  ring

private lemma ballot_step (h k : ℕ) :
    ballot (h + 1) (k + 1) = ballot h (k + 1) + ballot (h + 2) k := by
  unfold ballot
  have hn : h + 1 + 2 * (k + 1) = (h + 2 + 2 * k) + 1 := by omega
  rw [hn, Nat.choose_succ_succ, Nat.choose_succ_succ]
  rw [show h + 2 * (k + 1) = h + 2 + 2 * k by omega, show h + 1 + (k + 1) = h + (k + 1) + 1 by omega,
    show h + 2 + k + 1 = h + (k + 1) + 1 + 1 by omega]
  push_cast
  ring

private lemma ballot_catalan (k : ℕ) : ballot 0 k = catalan k := by
  have h := Nat.choose_succ_right_eq (2 * k) k
  rw [show 2 * k - k = k by omega] at h
  have hc := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  unfold ballot
  simp only [zero_add]
  have h' : ((2 * k).choose (k + 1) : ℤ) * (k + 1) = ((2 * k).choose k : ℤ) * k := by exact_mod_cast h
  have hc' : ((k : ℤ) + 1) * catalan k = (2 * k).choose k := by exact_mod_cast hc
  apply mul_right_cancel₀ (show (k : ℤ) + 1 ≠ 0 by omega)
  linarith only [h', hc']

private abbrev returnCount (d n h : ℕ) : ℤ := Fintype.card (TreeReturn d n h)

private lemma count_root (d n : ℕ) : returnCount d (n + 1) 0 = d * returnCount d n 1 := by
  change (Fintype.card (Fin d × TreeReturn d n 1) : ℤ) = _
  simp [returnCount]

private lemma count_step (d n h : ℕ) : returnCount d (n + 1) (h + 1) =
    returnCount d n h + ((d - 1 : ℕ) : ℤ) * returnCount d n (h + 2) := by
  change (Fintype.card (TreeReturn d n h ⊕ (Fin (d - 1) × TreeReturn d n (h + 2))) : ℤ) = _
  simp [returnCount]

/-- Charging only `d - 1` choices for each outward step also at the root
leaves the ballot count times a uniform power of the branching number. -/
private lemma ballot_le_returns (d n : ℕ) (h k : ℕ) (hn : n = h + 2 * k) :
    ballot h k * ((d - 1 : ℕ) : ℤ) ^ k ≤ returnCount d n h := by
  induction n generalizing h k with
  | zero =>
    obtain rfl : h = 0 := by omega
    obtain rfl : k = 0 := by omega
    change _ ≤ (Fintype.card Unit : ℤ)
    simp [ballot_zero]
  | succ n ih =>
    cases h with
    | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [ballot_root, count_root, pow_succ, ← mul_assoc]
      calc
        _ ≤ returnCount d n 1 * ((d - 1 : ℕ) : ℤ) := by
          exact mul_le_mul_of_nonneg_right (ih 1 k (by omega)) (by positivity)
        _ ≤ _ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
    | succ h =>
      rw [count_step]
      cases k with
      | zero =>
        simp only [ballot_zero, pow_zero, mul_one]
        have hh := ih h 0 (by omega)
        simp only [ballot_zero, pow_zero, mul_one] at hh
        exact hh.trans (le_add_of_nonneg_right (by positivity))
      | succ k =>
        rw [ballot_step, add_mul]
        apply add_le_add (ih h (k + 1) (by omega))
        rw [pow_succ, ← mul_assoc, mul_comm _ ((↑(d - 1) : ℤ))]
        exact mul_le_mul_of_nonneg_left (ih (h + 2) k (by omega)) (by positivity)

/-- Every Dyck shape of semilength `k` has at least `(d - 1) ^ k` choices of children. -/
theorem catalan_tree_lower_bound (d k : ℕ) :
    catalan k * (d - 1) ^ k ≤ treeClosedWalkCount d k := by
  have h := ballot_le_returns d (2 * k) 0 k (by omega)
  rw [ballot_catalan] at h
  exact_mod_cast h

section Walks
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev WalkN (n : ℕ) (x u : V) := {p : G.Walk x u // p.length = n}

theorem adjMatrix_pow_nat (n : ℕ) (u v : V) :
    (G.adjMatrix ℕ ^ n) u v = Fintype.card (WalkN G n u v) :=
  G.adjMatrix_pow_apply_eq_card_walk n u v

theorem adjMatrix_pow_real (n : ℕ) (u v : V) :
    (G.adjMatrix ℝ ^ n) u v = (Fintype.card (WalkN G n u v) : ℝ) :=
  G.adjMatrix_pow_apply_eq_card_walk n u v

theorem trace_closed_walks (k : ℕ) :
    trace (G.adjMatrix ℝ ^ (2 * k)) = ∑ u, (Fintype.card (WalkN G (2 * k) u u) : ℝ) :=
  Finset.sum_congr rfl fun u _ ↦ adjMatrix_pow_real G _ u u

private def prepend {ι : Type*} {n : ℕ} {x u : V} {S : ι → Type*}
    (f : ι ↪ V) (ha : ∀ i, G.Adj x (f i)) (e : ∀ i, S i ↪ WalkN G n (f i) u) :
    (Σ i, S i) ↪ WalkN G (n + 1) x u where
  toFun p := ⟨.cons (ha p.1) (e p.1 p.2).1, by simp [(e p.1 p.2).2]⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have h' := congrArg Subtype.val h
    have hij : f i = f j := by simpa using congrArg SimpleGraph.Walk.snd h'
    obtain rfl := f.injective hij
    congr 1
    apply (e i).injective
    apply Subtype.ext
    simpa using h'

/-- Projection of a tree return into the graph. The stack `p` points back to
the basepoint. Its first edge marks the unique inward choice. -/
def projectTreeReturn {d : ℕ} (hd : G.IsRegularOfDegree d) (n : ℕ) {x u : V}
    (p : G.Walk x u) : TreeReturn d n p.length ↪ WalkN G n x u := by
  classical
  induction n generalizing x with
  | zero =>
    cases p with
    | nil => exact ⟨fun _ ↦ ⟨.nil, rfl⟩, fun _ _ _ ↦ Subsingleton.elim (α := Unit) ..⟩
    | cons => exact (Function.Embedding.ofIsEmpty : Empty ↪ _)
  | succ n ih =>
    cases p with
    | nil =>
      let e := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hd u :
        Fintype.card (G.neighborFinset u) = d)).symm
      let f := e.toEmbedding.trans (Function.Embedding.subtype _)
      let t := prepend G (u := u) (S := fun _ : Fin d ↦ TreeReturn d n 1) f
        (fun i ↦ (G.mem_neighborFinset _ _).mp (e i).2)
        (fun i ↦ ih (((G.mem_neighborFinset _ _).mp (e i).2).symm.toWalk))
      exact ⟨fun z ↦ t ⟨z.1, z.2⟩, fun a b h ↦ by
        have hh := t.injective h
        exact congrArg (fun z ↦ (z.1, z.2)) hh⟩
    | @cons x y _ hxy p =>
      let s := (G.neighborFinset x).erase y
      let e := (Fintype.equivFinOfCardEq (by
        rw [Fintype.card_coe, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hxy)]
        exact congrArg (· - 1) (hd x) :
        Fintype.card s = d - 1)).symm
      let f := e.toEmbedding.trans (Function.Embedding.subtype _)
      have ha (i) : G.Adj x (f i) :=
        (G.mem_neighborFinset _ _).mp (mem_of_mem_erase (e i).2)
      let t := prepend G (S := fun _ : Fin (d - 1) ↦ TreeReturn d n (p.length + 2)) f ha
        (fun i ↦ ih (.cons (ha i).symm (.cons hxy p)))
      let back (z : TreeReturn d n p.length) : WalkN G (n + 1) x u :=
        ⟨.cons hxy (ih p z).1, by simp [(ih p z).2]⟩
      refine ⟨Sum.elim back (fun z ↦ t ⟨z.1, z.2⟩), ?_⟩
      intro a b h
      cases a with
      | inl a =>
        cases b with
        | inl b =>
          have hh := congrArg Subtype.val h
          apply congrArg Sum.inl
          apply (ih p).injective
          apply Subtype.ext
          simpa [back] using hh
        | inr b =>
          have hh : y = f b.1 := by
            have hh' : (.cons hxy (ih p a).val : G.Walk x u) =
                (.cons (ha b.1) (ih (.cons (ha b.1).symm (.cons hxy p)) b.2).val : G.Walk x u) := congrArg Subtype.val h
            simpa using congrArg SimpleGraph.Walk.snd hh'
          exact ((ne_of_mem_erase (e b.1).2) hh.symm).elim
      | inr a =>
        cases b with
        | inl b =>
          have hh : f a.1 = y := by
            have hh' : (.cons (ha a.1) (ih (.cons (ha a.1).symm (.cons hxy p)) a.2).val : G.Walk x u) =
                (.cons hxy (ih p b).val : G.Walk x u) := congrArg Subtype.val h
            simpa using congrArg SimpleGraph.Walk.snd hh'
          exact ((ne_of_mem_erase (e a.1).2) hh).elim
        | inr b =>
          have hh := t.injective h
          exact congrArg Sum.inr (congrArg (fun z ↦ (z.1, z.2)) hh)

/-- Project an ordinary rooted tree walk by numbering the neighbors of its
current image, reserving the edge back to its parent. -/
def treeClosedWalkEmbedding {d : ℕ} (hd : G.IsRegularOfDegree d) (k : ℕ) (u : V) :
    {w : (regularTree d).Walk (treeRoot d) (treeRoot d) // w.length = 2 * k} ↪
      WalkN G (2 * k) u u :=
  (treeReturnEquiv d (2 * k) (treeRoot d)).symm.toEmbedding.trans
    (projectTreeReturn G hd (2 * k) (.nil : G.Walk u u))

/-- Tree returns inject into the diagonal walk count at each vertex of a regular graph. -/
theorem tree_walk_lower_bound {d : ℕ} (hd : G.IsRegularOfDegree d) (k : ℕ) (u : V) :
    (treeClosedWalkCount d k : ℝ) ≤ (G.adjMatrix ℝ ^ (2 * k)) u u := by
  rw [adjMatrix_pow_real]
  exact_mod_cast Fintype.card_le_of_embedding (projectTreeReturn G hd (2 * k) (.nil : G.Walk u u))

theorem tree_walk_trace {d : ℕ} (hd : G.IsRegularOfDegree d) (k : ℕ) :
    (Fintype.card V : ℝ) * treeClosedWalkCount d k ≤ trace (G.adjMatrix ℝ ^ (2 * k)) := by
  simpa [trace, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := (univ : Finset V)) fun u _ ↦ tree_walk_lower_bound G hd k u)

theorem catalan_trace_lower_bound {d : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d) (k : ℕ) :
    (Fintype.card V : ℝ) * (catalan k : ℝ) * ((d : ℝ) - 1) ^ k ≤ trace (G.adjMatrix ℝ ^ (2 * k)) := by
  have h : (catalan k : ℝ) * ((d : ℝ) - 1) ^ k ≤ treeClosedWalkCount d k := by
    have h' : (catalan k : ℝ) * ((d - 1 : ℕ) : ℝ) ^ k ≤ treeClosedWalkCount d k := by
      exact_mod_cast catalan_tree_lower_bound d k
    rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at h'
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (tree_walk_trace G hd k)

end Walks

section Spectrum

variable {V : Type*} [Fintype V]

/-- Squared Euclidean norm for the counting measure on vertices. -/
def sqNorm (f : V → ℝ) : ℝ := f ⬝ᵥ f

theorem sqNorm_nonneg (f : V → ℝ) : 0 ≤ sqNorm f :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (f i)

/-- Average value with respect to the uniform measure. -/
def mean (f : V → ℝ) : ℝ := (∑ i, f i) / Fintype.card V

/-- Component orthogonal to the constant functions. -/
def centered (f : V → ℝ) : V → ℝ := f - mean f • 1

theorem mean_add_centered (f : V → ℝ) : mean f • 1 + centered f = f := by
  unfold centered
  abel

theorem sum_centered (hn : 0 < Fintype.card V) (f : V → ℝ) : ∑ i, centered f i = 0 := by
  have h : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [centered, mean, Finset.sum_sub_distrib]
  field_simp
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]
/-- The unnormalized real adjacency operator. -/
def adjOp (f : V → ℝ) : V → ℝ := (G.adjMatrix ℝ).mulVec f

theorem adjOp_apply (f : V → ℝ) (u : V) :
    adjOp G f u = ∑ v with G.Adj u v, f v := by
  rw [adjOp, G.adjMatrix_mulVec_apply, G.neighborFinset_eq_filter]

omit [Fintype V] in
theorem adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, G.adj_comm]

theorem adjOp_symmetric (f g : V → ℝ) :
    f ⬝ᵥ adjOp G g = adjOp G f ⬝ᵥ g := by
  rw [dotProduct_comm (adjOp G f), adjOp, adjOp]
  simpa only [(G.isSymm_adjMatrix (α := ℝ)).eq] using
    dotProduct_transpose_mulVec (G.adjMatrix ℝ) f g

variable {d : ℕ}

theorem adjOp_one (hd : G.IsRegularOfDegree d) : adjOp G 1 = (d : ℝ) • 1 := by
  funext i
  simpa [adjOp, Function.const_def] using
    (SimpleGraph.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hd (v := i))

theorem sum_adjOp (hd : G.IsRegularOfDegree d) (v : V → ℝ) :
    ∑ x, adjOp G v x = d * ∑ x, v x := by
  rw [← one_dotProduct, adjOp_symmetric, adjOp_one G hd, smul_dotProduct, one_dotProduct,
    smul_eq_mul]

variable [DecidableEq V]

/-- A real orthonormal adjacency eigenvector, in function coordinates. -/
abbrev eigenvector (i : V) : V → ℝ := (adjMatrix_isHermitian G).eigenvectorBasis i

theorem adjOp_eigenvector (i : V) :
    adjOp G (eigenvector G i) = (adjMatrix_isHermitian G).eigenvalues i • eigenvector G i :=
  (adjMatrix_isHermitian G).mulVec_eigenvectorBasis i

private theorem spectral_parseval (v w : V → ℝ) :
    v ⬝ᵥ w = ∑ i, (eigenvector G i ⬝ᵥ v) * (eigenvector G i ⬝ᵥ w) := by
  have h := (adjMatrix_isHermitian G).eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm v w]
  refine h.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dotProduct_comm w]

/-- Spectral expansion of the squared Euclidean norm. -/
theorem sqNorm_eq_sum_eigenvector (v : V → ℝ) :
    sqNorm v = ∑ i, (eigenvector G i ⬝ᵥ v) ^ 2 := by
  simpa only [sqNorm, sq] using spectral_parseval G v v

/-- Spectral expansion of the unnormalized adjacency quadratic form. -/
theorem adjacency_spectral_expansion (v : V → ℝ) :
    v ⬝ᵥ adjOp G v =
      ∑ i, (adjMatrix_isHermitian G).eigenvalues i * (eigenvector G i ⬝ᵥ v) ^ 2 := by
  rw [spectral_parseval G v (adjOp G v)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [adjOp_symmetric, adjOp_eigenvector, smul_dotProduct, smul_eq_mul]
  ring

private theorem coefficient_eq_zero {v : V → ℝ} (hv : ∑ i, v i = 0) (i : V)
    (hi : centered (eigenvector G i) = 0) : eigenvector G i ⬝ᵥ v = 0 := by
  have h := mean_add_centered (eigenvector G i)
  rw [hi, add_zero] at h
  calc
    _ = (mean (eigenvector G i) • 1) ⬝ᵥ v := congrArg (· ⬝ᵥ v) h.symm
    _ = 0 := by rw [smul_dotProduct, one_dotProduct, hv, smul_zero]

omit [DecidableEq V] in
/-- Centering preserves the eigenvector equation, even for the degree eigenvalue. -/
theorem adjOp_centered_eigenvector (hd : G.IsRegularOfDegree d) {v : V → ℝ} {t : ℝ}
    (hv : adjOp G v = t • v) : adjOp G (centered v) = t • centered v := by
  have hsum := sum_adjOp G hd v
  rw [hv] at hsum
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at hsum
  have hm : (d : ℝ) * mean v = t * mean v := by
    unfold mean
    rw [← mul_div_assoc, ← mul_div_assoc, hsum]
  have h1 := adjOp_one G hd
  unfold adjOp at h1 hv ⊢
  simp only [centered, mulVec_sub, mulVec_smul, h1, hv, smul_sub, smul_smul]
  rw [mul_comm (mean v), hm]

/-- Eigenvalues whose eigenspace contributes a nonconstant direction. -/
def nonconstantSpectrum : Finset ℝ := by
  classical
  exact (univ.filter fun i ↦ centered (eigenvector G i) ≠ 0).image
    (adjMatrix_isHermitian G).eigenvalues

/-- The largest eigenvalue carried by a nonconstant eigenvector (zero when `Fintype.card V ≤ 1`).
For a `d`-regular graph this is the usual second eigenvalue `λ₂`; see `lambda2_isGreatest`.
For a graph that is not regular it equals the largest eigenvalue. -/
def lambda2 : ℝ := if h : (nonconstantSpectrum G).Nonempty then
  (nonconstantSpectrum G).max' h else 0

private theorem eigenvalue_mem {i : V} (hi : centered (eigenvector G i) ≠ 0) :
    (adjMatrix_isHermitian G).eigenvalues i ∈ nonconstantSpectrum G := by
  classical
  exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, rfl⟩

theorem lambda2_rayleigh {v : V → ℝ} (hv : ∑ i, v i = 0) :
    v ⬝ᵥ (G.adjMatrix ℝ).mulVec v ≤ lambda2 G * (v ⬝ᵥ v) := by
  change v ⬝ᵥ adjOp G v ≤ _ * sqNorm v
  rw [adjacency_spectral_expansion, sqNorm_eq_sum_eigenvector G, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hi : centered (eigenvector G i) = 0
  · simp [coefficient_eq_zero G hv i hi]
  · have hm := eigenvalue_mem G hi
    unfold lambda2
    rw [dite_eq_left ⟨_, hm⟩]
    exact mul_le_mul_of_nonneg_right (le_max' _ _ hm) (sq_nonneg _)

theorem lambda2_attained (hd : G.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V) :
    ∃ (i : V) (v : V → ℝ), (adjMatrix_isHermitian G).eigenvalues i = lambda2 G ∧
      v ≠ 0 ∧ (∑ x, v x) = 0 ∧ (G.adjMatrix ℝ).mulVec v = lambda2 G • v := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  let v : V → ℝ := Pi.single a 1 - Pi.single b 1
  have hv : ∑ i, v i = 0 := by simp [v, sum_sub_distrib]
  have hva : v a = 1 := by simp [v, hab.symm]
  have hne : (nonconstantSpectrum G).Nonempty := by
    by_contra! he
    have hz (i : V) : centered (eigenvector G i) = 0 := by
      by_contra hi
      have hm := eigenvalue_mem G hi
      simp [he] at hm
    have hq := sqNorm_eq_sum_eigenvector G v
    simp only [coefficient_eq_zero G hv _ (hz _), zero_pow (by decide : 2 ≠ 0),
      sum_const_zero] at hq
    have hv0 := dotProduct_self_eq_zero.mp hq
    rw [hv0] at hva
    norm_num at hva
  have hm : lambda2 G ∈ nonconstantSpectrum G := by
    rw [lambda2, dite_eq_left hne]
    exact max'_mem _ _
  obtain ⟨i, hi, he⟩ := mem_image.mp hm
  refine ⟨i, centered (eigenvector G i), he, (mem_filter.mp hi).2,
    sum_centered (by omega) _, ?_⟩
  rw [← he]
  exact adjOp_centered_eigenvector G hd (adjOp_eigenvector G i)

/-- The maximum Rayleigh quotient on the orthogonal complement of the constants. -/
theorem lambda2_isGreatest (hd : G.IsRegularOfDegree d) (hn : 2 ≤ Fintype.card V) :
    IsGreatest {r : ℝ | ∃ v : V → ℝ, v ≠ 0 ∧ (∑ x, v x) = 0 ∧
      r = (v ⬝ᵥ (G.adjMatrix ℝ).mulVec v) / (v ⬝ᵥ v)} (lambda2 G) := by
  obtain ⟨_, v, _, hv, hs, he⟩ := lambda2_attained G hd hn
  have pos {w : V → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (sqNorm_nonneg w) (Ne.symm (mt dotProduct_self_eq_zero.mp hw))
  constructor
  · refine ⟨v, hv, hs, ?_⟩
    rw [he, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ (pos hv).ne']
  · rintro r ⟨w, hw, hz, rfl⟩
    exact (div_le_iff₀ (pos hw)).mpr (lambda2_rayleigh G hz)

end Spectrum

section Geometry

variable {V : Type*} (G : SimpleGraph V)

/-- The distance to the nearer endpoint of an edge. -/
def edgeRadius (a b x : V) := min (G.edist x a) (G.edist x b)

private theorem radius_step {a b x y : V} (h : G.Adj x y) :
    edgeRadius G a b x ≤ edgeRadius G a b y + 1 := by
  have aux (z : V) : G.edist x z ≤ G.edist y z + 1 := by
    simpa [SimpleGraph.edist_eq_one_iff_adj.mpr h, add_comm] using
      (G.edist_triangle (u := x) (v := y) (w := z))
  by_cases hh : G.edist y a ≤ G.edist y b
  · rw [edgeRadius, edgeRadius, min_eq_left hh]
    exact (min_le_left ..).trans (aux a)
  · rw [edgeRadius, edgeRadius, min_eq_right (le_of_not_ge hh)]
    exact (min_le_right ..).trans (aux b)

/-- Shell indices, with all points outside the ball assigned the index `k + 1`. -/
def edgeLevel (a b : V) (k : ℕ) (x : V) : ℕ :=
  (min (edgeRadius G a b x) ((k + 1 : ℕ) : ℕ∞)).toNat

private theorem cast_level (a b x : V) (k : ℕ) :
    (edgeLevel G a b k x : ℕ∞) = min (edgeRadius G a b x) ((k + 1 : ℕ) : ℕ∞) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_right ..))

private theorem level_step {a b x y : V} (k : ℕ) (h : G.Adj x y) :
    edgeLevel G a b k x ≤ edgeLevel G a b k y + 1 := by
  suffices (edgeLevel G a b k x : ℕ∞) ≤ (edgeLevel G a b k y : ℕ∞) + 1 by exact_mod_cast this
  rw [cast_level, cast_level]
  by_cases hh : edgeRadius G a b y ≤ ((k + 1 : ℕ) : ℕ∞)
  · rw [min_eq_left hh]
    exact (min_le_left ..).trans (radius_step G h)
  · rw [min_eq_right (le_of_not_ge hh)]
    exact (min_le_right ..).trans (le_self_add ..)

private theorem radius_of_level {a b x : V} {k i : ℕ}
    (hi : i ≤ k) (hx : edgeLevel G a b k x = i) : edgeRadius G a b x = (i : ℕ∞) := by
  have hh := cast_level G a b x k
  rw [hx] at hh
  have hlt : (i : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : i < k + 1)
  rcases le_total (edgeRadius G a b x) ((k + 1 : ℕ) : ℕ∞) with h | h
  · rw [min_eq_left h] at hh
    exact hh.symm
  · rw [min_eq_right h] at hh
    exact (hlt.ne hh).elim

private theorem radius_predecessor {a b x : V} {i : ℕ}
    (h : edgeRadius G a b x = ((i + 1 : ℕ) : ℕ∞)) :
    ∃ y, G.Adj x y ∧ edgeRadius G a b y ≤ (i : ℕ∞) := by
  have aux (z : V) (hz : G.edist x z = ((i + 1 : ℕ) : ℕ∞))
      (hl : ∀ y, edgeRadius G a b y ≤ G.edist y z) :
      ∃ y, G.Adj x y ∧ edgeRadius G a b y ≤ (i : ℕ∞) := by
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hz
    cases p with
    | nil => simp at hp
    | cons hxy p =>
      have he : p.length = i := Nat.succ.inj hp
      exact ⟨_, hxy, (hl _).trans (he ▸ p.edist_le)⟩
  rcases le_total (G.edist x a) (G.edist x b) with hh | hh
  · exact aux a (by simpa [edgeRadius, min_eq_left hh] using h) (fun _ ↦ min_le_left ..)
  · exact aux b (by simpa [edgeRadius, min_eq_right hh] using h) (fun _ ↦ min_le_right ..)

private theorem level_back {a b : V} (hab : G.Adj a b) (k : ℕ) (x : V)
    (hx : edgeLevel G a b k x ≤ k) :
    ∃ y, G.Adj x y ∧ edgeLevel G a b k y = edgeLevel G a b k x - 1 := by
  generalize hi : edgeLevel G a b k x = i at *
  have hr := radius_of_level G hx hi
  cases i with
  | zero =>
    have end_zero (z) (hz : z = a ∨ z = b) : edgeLevel G a b k z = 0 := by
      rcases hz with rfl | rfl <;> simp [edgeLevel, edgeRadius]
    have he : x = a ∨ x = b := by
      simp [edgeRadius, min_eq_iff] at hr
      tauto
    rcases he with rfl | rfl
    · exact ⟨b, hab, end_zero _ (Or.inr rfl)⟩
    · exact ⟨a, hab.symm, end_zero _ (Or.inl rfl)⟩
  | succ i =>
    obtain ⟨y, hxy, hy⟩ := radius_predecessor G hr
    have hlow := level_step G (a := a) (b := b) k hxy
    rw [hi] at hlow
    have hup : (edgeLevel G a b k y : ℕ∞) ≤ (i : ℕ∞) := by
      rw [cast_level]
      exact (min_le_left ..).trans hy
    have : edgeLevel G a b k y ≤ i := by exact_mod_cast hup
    exact ⟨y, hxy, by omega⟩

/-- Closed vertex balls separated by at least one intervening vertex. -/
theorem closed_balls_separated {a b : V} {k : ℕ}
    (h : ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist a b) {x y : V}
    (hx : G.edist x a ≤ k) (hy : G.edist y b ≤ k) : x ≠ y ∧ ¬ G.Adj x y := by
  have aux (hxy : G.edist x y ≤ 1) : False := by
    have h' := calc
      ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist a b := h
      _ ≤ G.edist a x + G.edist x b := G.edist_triangle
      _ ≤ G.edist x a + (G.edist x y + G.edist y b) := by
        rw [SimpleGraph.edist_comm (u := a) (v := x)]
        exact add_le_add le_rfl G.edist_triangle
      _ ≤ (k : ℕ∞) + (1 + k) := add_le_add hx (add_le_add hxy hy)
    exact (show ¬ 2 * k + 2 ≤ k + (1 + k) by omega) (by exact_mod_cast h')
  exact ⟨fun he ↦ aux (by simp [he]), fun he ↦ aux (SimpleGraph.edist_eq_one_iff_adj.mpr he).le⟩

end Geometry

section Energy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def shell (L : V → ℕ) (i : ℕ) := univ.filter fun x ↦ L x = i
private def outward (L : V → ℕ) (x : V) := (G.neighborFinset x).filter fun y ↦ L x < L y

/-- The truncated radial weight as a function of the shell index. -/
def radial (L : V → ℕ) (k : ℕ) (r : ℝ) (x : V) : ℝ := if L x ≤ k then r ^ (L x) else 0

private lemma outward_card {d k : ℕ} (hd : G.IsRegularOfDegree d) (L : V → ℕ)
    (hb : ∀ x, L x ≤ k → ∃ y, G.Adj x y ∧ L y = L x - 1) {x : V} (hx : L x ≤ k) :
    (outward G L x).card ≤ d - 1 := by
  obtain ⟨y, hy, he⟩ := hb x hx
  calc
    _ ≤ ((G.neighborFinset x).erase y).card := card_le_card fun z hz ↦ by
      obtain ⟨hz, hl⟩ := mem_filter.mp hz
      exact mem_erase.mpr ⟨fun e ↦ by subst z; omega, hz⟩
    _ = d - 1 := by rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hy), G.card_neighborFinset_eq_degree,
      hd x]

private lemma shell_growth {d k : ℕ} (hd : G.IsRegularOfDegree d) (L : V → ℕ)
    (hb : ∀ x, L x ≤ k → ∃ y, G.Adj x y ∧ L y = L x - 1) {i : ℕ} (hi : i + 1 ≤ k) :
    (shell L (i + 1)).card ≤ (shell L i).card * (d - 1) := by
  calc
    _ ≤ ((shell L i).biUnion (outward G L)).card := card_le_card fun x hx ↦ by
      have he := (mem_filter.mp hx).2
      obtain ⟨y, hy, hl⟩ := hb x (he ▸ hi)
      exact mem_biUnion.mpr ⟨y, mem_filter.mpr ⟨mem_univ _, by omega⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hy.symm, by omega⟩⟩
    _ ≤ ∑ x ∈ shell L i, (outward G L x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ shell L i, (d - 1) := sum_le_sum fun x hx ↦
      outward_card G hd L hb (by have := (mem_filter.mp hx).2; omega)
    _ = _ := by simp

private def mass (L : V → ℕ) (r : ℝ) (i : ℕ) := ((shell L i).card : ℝ) * (r ^ i) ^ 2

omit [DecidableEq V] in
private lemma mass_eq (L : V → ℕ) (r : ℝ) (i : ℕ) :
    mass L r i = ∑ x, if L x = i then (r ^ i) ^ 2 else 0 := by
  simp [mass, shell, ← sum_filter, nsmul_eq_mul]

omit [DecidableEq V] in
private lemma radial_norm (L : V → ℕ) (k : ℕ) (r : ℝ) :
    ∑ x, (radial L k r x) ^ 2 = ∑ i ∈ range (k + 1), mass L r i := by
  simp_rw [mass_eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : L x ≤ k <;> simp [radial, hx, sum_ite_eq]

private lemma boundary_mass {d k : ℕ} (hd : G.IsRegularOfDegree d) (L : V → ℕ)
    (hb : ∀ x, L x ≤ k → ∃ y, G.Adj x y ∧ L y = L x - 1)
    {r : ℝ} (hr : ((d - 1 : ℕ) : ℝ) * r ^ 2 = 1) :
    ((k : ℝ) + 1) * mass L r k ≤ ∑ x, (radial L k r x) ^ 2 := by
  have step (i : ℕ) (hi : i + 1 ≤ k) : mass L r (i + 1) ≤ mass L r i := by
    have hc : ((shell L (i + 1)).card : ℝ) ≤ ((shell L i).card : ℝ) * (d - 1 : ℕ) := by
      exact_mod_cast shell_growth G hd L hb hi
    unfold mass
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by rw [pow_succ]; linear_combination ((shell L i).card : ℝ) * (r ^ i) ^ 2 * hr
  have mono (j : ℕ) (hj : j ≤ k) (i : ℕ) (hi : i ≤ j) : mass L r j ≤ mass L r i := by
    induction j with
    | zero =>
      obtain rfl : i = 0 := by omega
      rfl
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le hi with rfl | h
      · rfl
      · exact (step _ hj).trans (ih (by omega) (by omega))
  rw [radial_norm]
  simpa [nsmul_eq_mul] using sum_le_sum (s := range (k + 1)) fun i hi ↦
    mono k le_rfl i (Nat.le_of_lt_succ (mem_range.mp hi))

private def dropEnergy (L : V → ℕ) (k : ℕ) (r : ℝ) (x : V) :=
  if L x ≤ k then if L x = k then (r ^ (L x)) ^ 2 else (r ^ (L x)) ^ 2 * (1 - r) ^ 2 else 0

omit [Fintype V] [DecidableEq V] in
private lemma radial_drop (L : V → ℕ) (k : ℕ) (r : ℝ) {x y : V}
    (h : L y = L x + 1) :
    (radial L k r x - radial L k r y) ^ 2 = dropEnergy L k r x := by
  rcases lt_trichotomy (L x) k with hl | hl | hl
  · simp [radial, dropEnergy, hl.le, hl.ne, h, Nat.succ_le_of_lt hl, pow_succ]
    ring
  · simp [radial, dropEnergy, h, hl]
  · simp [radial, dropEnergy, h, Nat.not_le.mpr hl, show ¬L x + 1 ≤ k by omega]

/-- Charge the squared difference on an edge to its endpoint in the lower shell. -/
private def flux (L : V → ℕ) (k : ℕ) (r : ℝ) (x y : V) :=
  if G.Adj x y ∧ L x < L y then dropEnergy L k r x else 0

omit [Fintype V] [DecidableEq V] in
private lemma flux_identity (L : V → ℕ) (k : ℕ) (r : ℝ)
    (hs : ∀ {x y}, G.Adj x y → L x ≤ L y + 1) (x y : V) :
    flux G L k r x y + flux G L k r y x =
      G.adjMatrix ℝ x y * (radial L k r x - radial L k r y) ^ 2 := by
  by_cases ha : G.Adj x y
  · rcases lt_trichotomy (L x) (L y) with h | h | h
    · have he : L y = L x + 1 := by have := hs ha.symm; omega
      simp [flux, ha, ha.symm, h, h.asymm, SimpleGraph.adjMatrix_apply, radial_drop L k r he]
    · simp [flux, ha, ha.symm, h, radial, SimpleGraph.adjMatrix_apply]
    · have he : L x = L y + 1 := by have := hs ha; omega
      rw [← neg_sub (radial L k r y), even_two.neg_pow]
      simp [flux, ha, ha.symm, h, h.asymm, SimpleGraph.adjMatrix_apply, radial_drop L k r he]
  · have ha' : ¬G.Adj y x := fun h ↦ ha h.symm
    simp [flux, ha, ha', SimpleGraph.adjMatrix_apply]

omit [DecidableEq V] in
private lemma energy_identity {d : ℕ} (hd : G.IsRegularOfDegree d) (L : V → ℕ) (k : ℕ) (r : ℝ)
    (hs : ∀ {x y}, G.Adj x y → L x ≤ L y + 1) :
    (∑ x, ∑ y, flux G L k r x y) =
      d * (∑ x, (radial L k r x) ^ 2) -
        radial L k r ⬝ᵥ (G.adjMatrix ℝ).mulVec (radial L k r) := by
  let f := radial L k r
  let A := G.adjMatrix ℝ
  have row (x : V) : ∑ y, A x y = d := by
    simp [A, SimpleGraph.adjMatrix_apply, ← G.neighborFinset_eq_filter, hd x]
  have sy (x y : V) : A x y = A y x := (G.isSymm_adjMatrix (α := ℝ)).apply _ _
  have diag : (∑ x, ∑ y, f x ^ 2 * A x y) = d * (∑ x, f x ^ 2) := by
    simp_rw [← mul_sum, row, mul_comm _ (d : ℝ)]
    rw [mul_sum]
  have diag' : (∑ x, ∑ y, f y ^ 2 * A y x) = d * (∑ x, f x ^ 2) := by
    rw [sum_comm]; exact diag
  have h (x y : V) : flux G L k r x y + flux G L k r y x =
      f x ^ 2 * A x y + f y ^ 2 * A y x - 2 * (f x * (A x y * f y)) := by
    rw [flux_identity G L k r hs, ← sy x y]
    change A x y * (f x - f y) ^ 2 = _
    ring
  have hh := Finset.sum_congr (s₁ := (univ : Finset V)) rfl fun x _ ↦
    Finset.sum_congr (s₁ := (univ : Finset V)) rfl fun y _ ↦ h x y
  simp only [sum_add_distrib, sum_sub_distrib] at hh
  rw [diag, diag'] at hh
  simp_rw [← mul_sum] at hh
  have hswap : (∑ x, ∑ y, flux G L k r y x) = ∑ x, ∑ y, flux G L k r x y := sum_comm
  rw [hswap] at hh
  change _ = d * (∑ x, f x ^ 2) - f ⬝ᵥ A.mulVec f
  simp only [dotProduct, mulVec]
  linarith only [hh]

omit [DecidableEq V] in
private lemma flux_row (L : V → ℕ) (k : ℕ) (r : ℝ) (x : V) :
    ∑ y, flux G L k r x y = ((outward G L x).card : ℝ) * dropEnergy L k r x := by
  simp [flux, outward, G.neighborFinset_eq_filter, filter_filter, ← sum_filter, nsmul_eq_mul]

/-- The adjacency Rayleigh bound for a single system of edge-centered shells. -/
theorem radial_rayleigh {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    (L : V → ℕ) (hs : ∀ {x y}, G.Adj x y → L x ≤ L y + 1)
    (hb : ∀ x, L x ≤ k → ∃ y, G.Adj x y ∧ L y = L x - 1) :
    let q := Real.sqrt ((d : ℝ) - 1)
    let f := radial L k q⁻¹
    (2 * q - (2 * q - 1) / ((k : ℝ) + 1)) * (f ⬝ᵥ f) ≤ f ⬝ᵥ (G.adjMatrix ℝ).mulVec f := by
  intro q f
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd₂
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr (by linarith)
  have hq0 : q ≠ 0 := by linarith
  have hsq : q ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hcast : ((d - 1 : ℕ) : ℝ) = q ^ 2 := by rw [Nat.cast_sub (by omega : 1 ≤ d), hsq]; norm_num
  have hr : ((d - 1 : ℕ) : ℝ) * (q⁻¹) ^ 2 = 1 := by rw [hcast]; field_simp
  have hi := energy_identity G hd L k q⁻¹ hs
  have hm := boundary_mass G hd L hb hr
  have row (x : V) : ∑ y, flux G L k q⁻¹ x y ≤
      (q - 1) ^ 2 * (f x) ^ 2 + (2 * q - 1) * (if L x = k then (q⁻¹ ^ k) ^ 2 else 0) := by
    rw [flux_row]
    by_cases hx : L x ≤ k
    · have hc : ((outward G L x).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := by
        exact_mod_cast outward_card G hd L hb hx
      rw [hcast] at hc
      by_cases he : L x = k
      · simp only [dropEnergy, he, f, radial, le_refl, ite_true]
        nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg ((q⁻¹) ^ k))]
      · simp only [dropEnergy, hx, ite_true, he, ite_false, mul_zero, add_zero, f, radial]
        calc
          _ ≤ q ^ 2 * ((q⁻¹ ^ L x) ^ 2 * (1 - q⁻¹) ^ 2) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by field_simp
    · have he : L x ≠ k := fun e ↦ hx e.le
      simp [dropEnergy, f, radial, hx, he]
  have hh := sum_le_sum (s := (univ : Finset V)) fun x _ ↦ row x
  rw [hi, sum_add_distrib, ← mul_sum, ← mul_sum, ← mass_eq] at hh
  let N := ∑ x, (f x) ^ 2
  change (d : ℝ) * N - f ⬝ᵥ (G.adjMatrix ℝ).mulVec f ≤
    (q - 1) ^ 2 * N + (2 * q - 1) * mass L q⁻¹ k at hh
  change ((k : ℝ) + 1) * mass L q⁻¹ k ≤ N at hm
  have hnorm : f ⬝ᵥ f = N := by simp [N, dotProduct, sq]
  rw [hnorm]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  have hm' : mass L q⁻¹ k ≤ N / ((k : ℝ) + 1) :=
    (le_div_iff₀ hk).mpr (by linarith only [hm])
  have hfinal := hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm' (by linarith)))
  linear_combination hfinal + N * hsq

end Energy

section Nilli

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A radial function on the neighborhood of an edge. -/
def edgeTest (d k : ℕ) (a b : V) : V → ℝ :=
  radial (edgeLevel G a b k) k (Real.sqrt ((d : ℝ) - 1))⁻¹

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem test_support {d k : ℕ} {a b x : V} (hx : edgeTest G d k a b x ≠ 0) :
    ∃ z, (z = a ∨ z = b) ∧ G.edist x z ≤ k := by
  have h : edgeLevel G a b k x ≤ k := by
    by_contra hn
    exact hx (by simp [edgeTest, radial, hn])
  have hr := radius_of_level G h rfl
  have hh : min (G.edist x a) (G.edist x b) ≤ (k : ℕ∞) :=
    hr.le.trans (by exact_mod_cast h)
  rcases min_le_iff.mp hh with ha | hb
  · exact ⟨a, Or.inl rfl, ha⟩
  · exact ⟨b, Or.inr rfl, hb⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem test_at_endpoint (d k : ℕ) (a b : V) : edgeTest G d k a b a = 1 := by
  simp [edgeTest, radial, edgeLevel, edgeRadius]

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem test_sum_pos (d k : ℕ) (a b : V) : 0 < ∑ x, edgeTest G d k a b x := by
  have hn (x : V) : 0 ≤ edgeTest G d k a b x := by
    unfold edgeTest radial
    split <;> positivity
  exact sum_pos' (fun x _ ↦ hn x) ⟨a, mem_univ _, by rw [test_at_endpoint]; norm_num⟩

/-- Subtracting a multiple of the second radial test gives a nonzero
mean-zero vector with the desired Rayleigh quotient. -/
theorem nilli_edge_test {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    {a b u v : V} (hab : G.Adj a b) (huv : G.Adj u v)
    (hsep : ∀ x, x = a ∨ x = b → ∀ y, y = u ∨ y = v →
      ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist x y) :
    ∃ c : ℝ, 0 < c ∧
      let g := edgeTest G d k a b - c • edgeTest G d k u v
      g ≠ 0 ∧ (∑ x, g x) = 0 ∧
      (2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) * (g ⬝ᵥ g) ≤
        g ⬝ᵥ (G.adjMatrix ℝ).mulVec g := by
  let f := edgeTest G d k a b
  let w := edgeTest G d k u v
  let c := (∑ x, f x) / ∑ x, w x
  have hpos := test_sum_pos G d k u v
  have hc : 0 < c := div_pos (test_sum_pos G d k a b) hpos
  have sep {x y : V} (hx : f x ≠ 0) (hy : w y ≠ 0) : x ≠ y ∧ ¬ G.Adj x y := by
    obtain ⟨z, hz, hxz⟩ := test_support G hx
    obtain ⟨t, ht, hyt⟩ := test_support G hy
    exact closed_balls_separated G (hsep z hz t ht) hxz hyt
  have orth : f ⬝ᵥ w = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : f x = 0
    · simp [hx]
    · have hw : w x = 0 := by_contra fun hy ↦ (sep hx hy).1 rfl
      simp [hw]
  have cross : f ⬝ᵥ adjOp G w = 0 := by
    apply sum_eq_zero
    intro x _
    by_cases hx : f x = 0
    · simp [hx]
    · rw [adjOp_apply]
      suffices (∑ y with G.Adj x y, w y) = 0 by rw [this, mul_zero]
      exact sum_eq_zero fun y hy ↦ by_contra fun hw ↦ (sep hx hw).2 (mem_filter.mp hy).2
  have cross' : w ⬝ᵥ adjOp G f = 0 := by rw [adjOp_symmetric, dotProduct_comm, cross]
  refine ⟨c, hc, ?_, ?_, ?_⟩
  · have hf : f a = 1 := test_at_endpoint G _ _ _ _
    have hw : w a = 0 := by_contra fun hy ↦ (sep (by rw [hf]; norm_num) hy).1 rfl
    intro h
    have hh : f a - c * w a = 0 := congrFun h a
    rw [hf, hw] at hh
    norm_num at hh
  · change ∑ x, (f x - c * w x) = 0
    rw [sum_sub_distrib, ← mul_sum, sub_eq_zero]
    exact (div_mul_cancel₀ _ hpos.ne').symm
  · let R := 2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)
    have single (s t : V) (hst : G.Adj s t) := radial_rayleigh G hd hd₂
      (edgeLevel G s t k) (fun h ↦ level_step G k h) (level_back G hst k)
    have hf : R * (f ⬝ᵥ f) ≤ f ⬝ᵥ adjOp G f := single a b hab
    have hw : R * (w ⬝ᵥ w) ≤ w ⬝ᵥ adjOp G w := single u v huv
    change R * ((f - c • w) ⬝ᵥ (f - c • w)) ≤ (f - c • w) ⬝ᵥ (G.adjMatrix ℝ).mulVec (f - c • w)
    unfold adjOp at cross cross' hf hw
    have orth' : w ⬝ᵥ f = 0 := by rw [dotProduct_comm, orth]
    simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, orth, orth', cross, cross', mul_zero, sub_zero, zero_sub]
    nlinarith only [hf, mul_le_mul_of_nonneg_left hw (sq_nonneg c)]

private theorem le_lambda2_of_test {R : ℝ} {g : V → ℝ} (hg : g ≠ 0)
    (hs : ∑ x, g x = 0) (hr : R * (g ⬝ᵥ g) ≤ g ⬝ᵥ (G.adjMatrix ℝ).mulVec g) :
    R ≤ lambda2 G :=
  le_of_mul_le_mul_right (hr.trans (lambda2_rayleigh G hs))
    (lt_of_le_of_ne (sqNorm_nonneg g) (Ne.symm (mt dotProduct_self_eq_zero.mp hg)))

/-- Nilli's edge-distance bound. Distance is minimized over both endpoints. -/
theorem nilli_edges {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    {a b u v : V} (hab : G.Adj a b) (huv : G.Adj u v)
    (hsep : ∀ x, x = a ∨ x = b → ∀ y, y = u ∨ y = v →
      ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist x y) :
    2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤ lambda2 G := by
  obtain ⟨_, _, hn, hs, hr⟩ := nilli_edge_test G hd hd₂ hab huv hsep
  exact le_lambda2_of_test G hn hs hr

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem incident_edges_separated {k : ℕ} {a b u v : V}
    (hab : G.Adj a b) (huv : G.Adj u v) (hsep : ((2 * k + 4 : ℕ) : ℕ∞) ≤ G.edist a u) :
    ∀ x, x = a ∨ x = b → ∀ y, y = u ∨ y = v → ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist x y := by
  intro x hx y hy
  have hx' : G.edist a x ≤ 1 := by
    rcases hx with rfl | rfl
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hab).le
  have hy' : G.edist y u ≤ 1 := by
    rcases hy with rfl | rfl
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr huv.symm).le
  have hh := calc
    ((2 * k + 4 : ℕ) : ℕ∞) ≤ G.edist a u := hsep
    _ ≤ G.edist a x + G.edist x u := G.edist_triangle
    _ ≤ 1 + (G.edist x y + 1) := add_le_add hx' (G.edist_triangle.trans (add_le_add le_rfl hy'))
  generalize he : G.edist x y = n at *
  induction n using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have : 2 * k + 4 ≤ 1 + (n + 1) := by exact_mod_cast hh
    exact_mod_cast (by omega : 2 * k + 2 ≤ n)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- The radius-`k` edge test lies in the closed vertex ball of radius `k + 1`
around the endpoint `a`. -/
theorem edgeTest_support_vertex_ball {d k : ℕ} {a b x : V} (hab : G.Adj a b)
    (hx : edgeTest G d k a b x ≠ 0) : G.edist x a ≤ ((k + 1 : ℕ) : ℕ∞) := by
  obtain ⟨z, hz, hl⟩ := test_support G hx
  rcases hz with rfl | rfl
  · exact hl.trans (by exact_mod_cast Nat.le_succ k)
  · rw [Nat.cast_add, Nat.cast_one]
    exact G.edist_triangle.trans (add_le_add hl (SimpleGraph.edist_eq_one_iff_adj.mpr hab.symm).le)

/-- For radius `k + 1`, choose one incident edge at each center. The two
edge-radial functions are supported in the corresponding closed vertex balls. -/
theorem nilli_vertex_test {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    {a u : V} (hsep : ((2 * k + 4 : ℕ) : ℕ∞) ≤ G.edist a u) :
    ∃ (b v : V) (c : ℝ), G.Adj a b ∧ G.Adj u v ∧ 0 < c ∧
      let f := edgeTest G d k a b
      let w := edgeTest G d k u v
      let g := f - c • w
      (∀ x, f x ≠ 0 → G.edist x a ≤ ((k + 1 : ℕ) : ℕ∞)) ∧
      (∀ x, w x ≠ 0 → G.edist x u ≤ ((k + 1 : ℕ) : ℕ∞)) ∧
      g ≠ 0 ∧ (∑ x, g x) = 0 ∧
      (2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / ((k : ℝ) + 1)) * (g ⬝ᵥ g) ≤
        g ⬝ᵥ (G.adjMatrix ℝ).mulVec g := by
  obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp (by rw [hd a]; omega)
  obtain ⟨v, huv⟩ := (G.degree_pos_iff_exists_adj u).mp (by rw [hd u]; omega)
  obtain ⟨c, hc, hn, hs, hr⟩ := nilli_edge_test G hd hd₂ hab huv (incident_edges_separated G hab huv hsep)
  exact ⟨b, v, c, hab, huv, hc, fun _ ↦ edgeTest_support_vertex_ball G hab,
    fun _ ↦ edgeTest_support_vertex_ball G huv, hn, hs, hr⟩

/-- Nilli's vertex-distance bound: if `dist(a, u) ≥ 2k + 4` then
`2√(d - 1) - (2√(d - 1) - 1) / (k + 1) ≤ lambda2 G`. -/
theorem nilli_vertices_add_four {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    {a u : V} (hsep : ((2 * k + 4 : ℕ) : ℕ∞) ≤ G.edist a u) :
    2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / ((k : ℝ) + 1) ≤ lambda2 G := by
  obtain ⟨_, _, _, _, _, _, _, _, hn, hs, hr⟩ := nilli_vertex_test G hd hd₂ hsep
  exact le_lambda2_of_test G hn hs hr

/-- The vertex-distance form for positive radius. -/
theorem nilli_vertices {d k : ℕ} (hd : G.IsRegularOfDegree d) (hd₂ : 2 ≤ d)
    (hk : 1 ≤ k) {a u : V} (hsep : ((2 * k + 2 : ℕ) : ℕ∞) ≤ G.edist a u) :
    2 * √((d : ℝ) - 1) - (2 * √((d : ℝ) - 1) - 1) / (k : ℝ) ≤ lambda2 G := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [Nat.cast_succ] using nilli_vertices_add_four G hd hd₂ (k := j)
    (by rwa [show 2 * j + 4 = 2 * (j + 1) + 2 by omega])

/-- Two distinct nonadjacent vertices give `0 ≤ lambda2 G` (test vector `e_a - e_b`).
This requires no regularity assumption. -/
theorem nilli_vertices_zero {a b : V} (hsep : 2 ≤ G.edist a b) : 0 ≤ lambda2 G := by
  have hs := closed_balls_separated G (k := 0) hsep
    (x := a) (y := b) (by simp) (by simp)
  let f : V → ℝ := Pi.single a 1 - Pi.single b 1
  have hf : f a = 1 := by simp [f, hs.1.symm]
  apply le_lambda2_of_test G (g := f)
  · intro hz
    rw [hz] at hf
    norm_num at hf
  · simp [f, sum_sub_distrib]
  · simp [f, mulVec_sub, sub_dotProduct, dotProduct_sub, mulVec_single,
      SimpleGraph.adjMatrix_apply, hs.2, show ¬G.Adj b a from fun h ↦ hs.2 h.symm]

end Nilli

end AlonBoppana
