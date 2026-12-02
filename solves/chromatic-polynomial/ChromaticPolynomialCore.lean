import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- The Whitney expansion of the chromatic polynomial of a finite simple graph.
   Inclusion-exclusion gives its evaluations. Splitting colorings of an edge-deleted
   graph by the colors of the endpoints gives its deletion-contraction recurrence. -/

open Finset Polynomial
open SimpleGraph hiding pathGraph cycleGraph
open scoped BigOperators Classical

noncomputable section

variable {V W : Type*}

/-- The number of proper colorings with a labeled palette of size `k`. -/
def properColoringCount [Fintype V] (G : SimpleGraph V) (k : ℕ) : ℕ :=
  Fintype.card (G.Coloring (Fin k))

def spanningSubgraph (F : Finset (Sym2 V)) : SimpleGraph V :=
  fromEdgeSet (↑F : Set (Sym2 V))

/-- The finite cardinality of the quotient of vertices by reachability. -/
def numComponents (G : SimpleGraph V) : ℕ := Nat.card G.ConnectedComponent

/-- Each spanning edge subset contributes one signed monomial. -/
def chromPoly [Fintype V] (G : SimpleGraph V) : ℤ[X] := by
  classical
  exact ∑ F ∈ G.edgeFinset.powerset, C ((-1 : ℤ) ^ F.card) * X ^ numComponents (spanningSubgraph F)

private def monochromatic {α : Type*} (f : V → α) : Sym2 V → Prop :=
  Sym2.lift ⟨fun x y => f x = f y, fun _ _ => propext eq_comm⟩

private def bad [Fintype V] (k : ℕ) (e : Sym2 V) : Finset (V → Fin k) := by
  classical
  exact univ.filter (fun f => monochromatic f e)

private lemma mem_bad [Fintype V] {k : ℕ} {f : V → Fin k} {e : Sym2 V} :
    f ∈ bad k e ↔ monochromatic f e := by classical simp [bad]

private lemma constant_on_walk {α : Type*} (G : SimpleGraph V) (f : V → α)
    (h : ∀ ⦃x y⦄, G.Adj x y → f x = f y) {x y : V} (p : G.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons a _ ih => exact (h a).trans ih

/-- A coloring constant on the selected edges factors uniquely through their components. -/
private def monoEquiv [Fintype V] (F : Finset (Sym2 V)) (k : ℕ) :
    ↥(F.inf (bad k)) ≃ ((spanningSubgraph F).ConnectedComponent → Fin k) where
  toFun f := Quot.lift f.val fun x y ⟨p⟩ => constant_on_walk (spanningSubgraph F) f.val (fun {a b} h =>
    (mem_bad (e := s(a,b))).mp ((Finset.mem_inf.mp f.prop) _ h.1)) p
  invFun g := ⟨fun x => g ((spanningSubgraph F).connectedComponentMk x), by
    apply Finset.mem_inf.mpr
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      apply mem_bad.mpr
      change g _ = g _
      by_cases h : x = y
      · subst y
        rfl
      · exact congrArg g (ConnectedComponent.connectedComponentMk_eq_of_adj
          (show (spanningSubgraph F).Adj x y from ⟨he, h⟩))⟩
  left_inv _ := rfl
  right_inv g := funext (fun c => Quot.inductionOn c (fun _ => rfl))

private def goodEquiv [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    G.Coloring (Fin k) ≃ ↥(G.edgeFinset.inf (fun e => (bad k e)ᶜ)) := by
  classical
  exact {
    toFun := fun f => ⟨f, Finset.mem_inf.mpr (fun e he => by
      induction e using Sym2.ind with
      | _ x y => exact Finset.mem_compl.mpr (fun h => f.valid (mem_edgeFinset.mp he) (mem_bad.mp h)))⟩
    invFun := fun f => Coloring.mk f.val (fun {x y} h he =>
      Finset.mem_compl.mp ((Finset.mem_inf.mp f.prop) s(x,y) (mem_edgeFinset.mpr h)) ((mem_bad (e := s(x,y))).mpr he))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem chromPoly_eval_nat [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    (chromPoly G).eval (k : ℤ) = (properColoringCount G k : ℤ) := by
  classical
  rw [properColoringCount, Fintype.card_congr (goodEquiv G k), Fintype.card_coe,
    Finset.inclusion_exclusion_card_inf_compl]
  simp only [chromPoly, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  apply sum_congr rfl
  intro F _
  let := Fintype.ofFinite (spanningSubgraph F).ConnectedComponent
  have := Fintype.card_congr (monoEquiv F k)
  simpa [Fintype.card_fun, numComponents, Nat.card_eq_fintype_card] using
    congrArg (fun n : ℕ => (-1 : ℤ) ^ F.card * n) this.symm

private lemma poly_ext_nat {p q : ℤ[X]} (h : ∀ k : ℕ, p.eval (k : ℤ) = q.eval (k : ℤ)) : p = q :=
  p.eq_of_infinite_eval_eq q ((Set.infinite_range_of_injective
    (Nat.cast_injective (R := ℤ))).mono (by rintro _ ⟨k, rfl⟩; exact h k))

theorem chromPoly_congr [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : chromPoly G = chromPoly H := by
  apply poly_ext_nat
  intro k
  simp only [chromPoly_eval_nat, properColoringCount, Nat.cast_inj]
  apply Fintype.card_congr
  exact {
    toFun := fun c => Coloring.mk (fun x => c (e.symm x)) (fun h => c.valid (e.symm.map_rel_iff.mpr h))
    invFun := fun c => Coloring.mk (fun x => c (e x)) (fun h => c.valid (e.map_rel_iff.mpr h))
    left_inv := fun c => RelHom.ext (fun x => congrArg c (e.left_inv x))
    right_inv := fun c => RelHom.ext (fun x => congrArg c (e.right_inv x)) }

def disjointUnion (G : SimpleGraph V) (H : SimpleGraph W) := G ⊕g H

theorem chromPoly_disjointUnion [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    chromPoly (disjointUnion G H) = chromPoly G * chromPoly H := by
  apply poly_ext_nat
  intro k
  simp only [eval_mul, chromPoly_eval_nat, properColoringCount, disjointUnion]
  rw [Fintype.card_congr Coloring.sumEquiv, Fintype.card_prod, Nat.cast_mul]

theorem chromPoly_eval_zero [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (chromPoly G).eval 0 = 0 := by
  have : IsEmpty (G.Coloring (Fin 0)) := ⟨fun c => Fin.elim0 (c (Classical.arbitrary V))⟩
  simpa [properColoringCount] using chromPoly_eval_nat G 0

theorem chromPoly_coeff_zero [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    (chromPoly G).coeff 0 = 0 := by rw [coeff_zero_eq_eval_zero, chromPoly_eval_zero]

theorem chromPoly_bot [Fintype V] : chromPoly (⊥ : SimpleGraph V) = X ^ Fintype.card V := by
  apply poly_ext_nat
  intro k
  let e : (⊥ : SimpleGraph V).Coloring (Fin k) ≃ (V → Fin k) :=
    ⟨fun c => c, fun f => Coloring.mk f (fun h => h.elim), fun _ => rfl, fun _ => rfl⟩
  simp [chromPoly_eval_nat, properColoringCount, Fintype.card_congr e]

theorem chromPoly_top [Fintype V] : chromPoly (⊤ : SimpleGraph V) =
    ∏ i ∈ range (Fintype.card V), (X - C (i : ℤ)) := by
  apply poly_ext_nat
  intro k
  let e : (⊤ : SimpleGraph V).Coloring (Fin k) ≃ (V ↪ Fin k) :=
    ⟨fun c => ⟨c, fun x y he => by_contra (fun hn => c.valid (show (⊤ : SimpleGraph V).Adj x y from hn) he)⟩,
     fun f => Coloring.mk f (fun h => f.injective.ne h), fun _ => rfl, fun _ => rfl⟩
  simp only [chromPoly_eval_nat, properColoringCount, Fintype.card_congr e, Fintype.card_embedding_eq,
    Fintype.card_fin, eval_prod, eval_sub, eval_X, eval_C]
  rw [← descPochhammer_eval_eq_descFactorial ℤ, descPochhammer_eval_eq_prod_range]

def deleteEdge (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V := G.deleteEdges {e}

/-- Remove `v`, giving its former neighbors to `u` and discarding the resulting loop. -/
def contractEdge (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a.val = u ∧ G.Adj v b) ∨ (b.val = u ∧ G.Adj a v))
  symm.symm a b h := by
    obtain ⟨hn, hab | ⟨ha, hv⟩ | ⟨hb, hv⟩⟩ := h
    · exact ⟨hn.symm, Or.inl hab.symm⟩
    · exact ⟨hn.symm, Or.inr (Or.inr ⟨ha, hv.symm⟩)⟩
    · exact ⟨hn.symm, Or.inr (Or.inl ⟨hb, hv.symm⟩)⟩
  loopless.irrefl _ h := h.1 rfl

private lemma delete_adj {G : SimpleGraph V} {u v x y : V} :
    (deleteEdge G s(u,v)).Adj x y ↔
    G.Adj x y ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  simp [deleteEdge]

private def differentEquiv (G : SimpleGraph V) {u v : V} (h : G.Adj u v) (k : ℕ) :
    {c : (deleteEdge G s(u,v)).Coloring (Fin k) // c u ≠ c v} ≃ G.Coloring (Fin k) where
  toFun c := Coloring.mk c.val fun {x y} hxy => by
    by_cases he : (x = u ∧ y = v) ∨ (x = v ∧ y = u)
    · rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact c.prop
      · exact c.prop.symm
    · exact c.val.valid (delete_adj.mpr ⟨hxy, he⟩)
  invFun c := ⟨Coloring.mk c (fun hxy => c.valid (delete_adj.mp hxy).1), c.valid h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def collapse {u v : V} (h : u ≠ v) (x : V) : {w : V // w ≠ v} :=
  if hx : x = v then ⟨u, h⟩ else ⟨x, hx⟩

private def equalEquiv (G : SimpleGraph V) {u v : V} (hn : u ≠ v) (k : ℕ) :
    {c : (deleteEdge G s(u,v)).Coloring (Fin k) // c u = c v} ≃
    (contractEdge G u v).Coloring (Fin k) where
  toFun c := Coloring.mk (fun x => c.val x.val) fun {a b} hab => by
    obtain ⟨ha, hb⟩ := a
    obtain ⟨ja, jb⟩ := b
    obtain ⟨hne, hh | ⟨rfl, hh⟩ | ⟨rfl, hh⟩⟩ := hab
    · exact c.val.valid (delete_adj.mpr ⟨hh, by tauto⟩)
    · change c.val _ ≠ c.val ja
      rw [c.prop]
      apply c.val.valid (delete_adj.mpr ⟨hh, ?_⟩)
      grind
    · change c.val ha ≠ c.val _
      rw [c.prop]
      apply c.val.valid (delete_adj.mpr ⟨hh, ?_⟩)
      grind
  invFun c := ⟨Coloring.mk (fun x => c (collapse hn x)) (fun {x y} hh => by
    obtain ⟨ha, he⟩ := delete_adj.mp hh
    apply c.valid
    change _ ≠ _ ∧ _
    by_cases hx : x = v <;> by_cases hy : y = v <;>
      simp_all [collapse, Subtype.ext_iff] <;> grind), by
        change c (collapse hn u) = c (collapse hn v)
        simp [collapse, hn]⟩
  left_inv c := Subtype.ext (RelHom.ext (fun x => by
    change c.val (collapse hn x).val = c.val x
    by_cases hx : x = v <;> simp [collapse, hx, c.prop]))
  right_inv c := RelHom.ext (fun x => by
    change c (collapse hn x.val) = c x
    simp [collapse, x.prop])

theorem chromPoly_delete_contract [Fintype V] [DecidableEq V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    chromPoly G = chromPoly (deleteEdge G s(u,v)) - chromPoly (contractEdge G u v) := by
  apply poly_ext_nat
  intro k
  simp only [eval_sub, chromPoly_eval_nat, properColoringCount]
  have hc := Fintype.card_congr (Equiv.sumCompl
    (fun c : (deleteEdge G s(u,v)).Coloring (Fin k) => c u = c v))
  rw [Fintype.card_sum, Fintype.card_congr (equalEquiv G h.ne k),
    Fintype.card_congr (differentEquiv G h k)] at hc
  omega

private lemma card_without [Fintype V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq]

private lemma delete_card [Fintype V] (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    (deleteEdge G s(u,v)).edgeFinset.card + 1 = G.edgeFinset.card := by
  have he : s(u,v) ∈ G.edgeFinset := mem_edgeFinset.mpr h
  have hd : (deleteEdge G s(u,v)).edgeFinset = G.edgeFinset.erase s(u,v) := by
    ext e
    rw [mem_edgeFinset, mem_erase, mem_edgeFinset]
    simp [deleteEdge, and_comm]
  rw [hd, card_erase_add_one he]

/-- Track the top two coefficients together under deletion and contraction. -/
private theorem structure_aux {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (chromPoly G).natDegree = Fintype.card V ∧ (chromPoly G).Monic ∧
    (1 ≤ Fintype.card V → (chromPoly G).coeff (Fintype.card V - 1) = -(G.edgeFinset.card : ℤ)) := by
  by_cases hb : G = ⊥
  · subst G
    rw [chromPoly_bot]
    refine ⟨natDegree_X_pow _, monic_X_pow _, fun hn => ?_⟩
    simp [coeff_X_pow, show Fintype.card V - 1 ≠ Fintype.card V by omega]
  obtain ⟨u, v, huv⟩ := ne_bot_iff_exists_adj.mp hb
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have he := delete_card G huv
  have hc := card_without v
  obtain ⟨dd, md, sd⟩ := structure_aux (deleteEdge G s(u,v))
  obtain ⟨dc, mc, _⟩ := structure_aux (contractEdge G u v)
  have hd : (chromPoly (contractEdge G u v)).natDegree < (chromPoly (deleteEdge G s(u,v))).natDegree :=
    by omega
  rw [chromPoly_delete_contract G huv]
  refine ⟨(natDegree_sub_eq_left_of_natDegree_lt hd).trans dd, ?_, fun _ => ?_⟩
  · exact (leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)).trans md
  · have hlead := mc.coeff_natDegree
    rw [dc, hc] at hlead
    rw [coeff_sub, hlead, sd hv]
    omega
termination_by (Fintype.card V, G.edgeFinset.card)
decreasing_by all_goals first | apply Prod.Lex.left; omega | apply Prod.Lex.right; omega

theorem chromPoly_natDegree [Fintype V] (G : SimpleGraph V) :
    (chromPoly G).natDegree = Fintype.card V := (structure_aux G).1

theorem chromPoly_monic [Fintype V] (G : SimpleGraph V) : (chromPoly G).Monic :=
  (structure_aux G).2.1

theorem chromPoly_leadingCoeff [Fintype V] (G : SimpleGraph V) : (chromPoly G).leadingCoeff = 1 :=
  chromPoly_monic G

theorem chromPoly_coeff_pred [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 1 ≤ Fintype.card V) :
    (chromPoly G).coeff (Fintype.card V - 1) = -(G.edgeFinset.card : ℤ) := by
  simpa only [edgeFinset_card, ← Nat.card_eq_fintype_card] using (structure_aux G).2.2 h

private abbrev prune (G : SimpleGraph V) (v : V) := G.induce ({v}ᶜ : Set V)

private def extendLeaf {G : SimpleGraph V} {v u : V} (hu : G.Adj v u)
    (uniq : ∀ w, G.Adj v w → w = u) {k : ℕ} (c : (prune G v).Coloring (Fin k))
    (a : {i : Fin k // i ≠ c ⟨u, hu.ne.symm⟩}) : G.Coloring (Fin k) :=
  Coloring.mk (fun x => if h : x = v then a.val else c ⟨x, h⟩) (fun {x y} hxy => by
    by_cases hx : x = v
    · subst x
      have hy := uniq y hxy
      subst y
      simpa [hu.ne.symm] using a.prop
    by_cases hy : y = v
    · subst y
      have hh := uniq x hxy.symm
      subst x
      simpa [hx] using a.prop.symm
    · simpa [hx, hy] using c.valid (show (prune G v).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy))

/-- A coloring of the pruned graph extends once for each color different from the neighbor's. -/
private def leafEquiv {G : SimpleGraph V} {v u : V} (hu : G.Adj v u)
    (uniq : ∀ w, G.Adj v w → w = u) (k : ℕ) :
    G.Coloring (Fin k) ≃
    (Σ c : (prune G v).Coloring (Fin k), {i : Fin k // i ≠ c ⟨u, hu.ne.symm⟩}) where
  toFun c := ⟨Coloring.mk (fun x => c x.val) (fun h => c.valid h), ⟨c v, c.valid hu⟩⟩
  invFun p := extendLeaf hu uniq p.1 p.2
  left_inv c := RelHom.ext (fun x => by
    change (if _ : x = v then c v else c x) = c x
    split <;> rename_i h <;> simp [h])
  right_inv := by
    rintro ⟨c, a⟩
    apply Sigma.ext
    · apply RelHom.ext
      intro x
      change (if h : x.val = v then a.val else c ⟨x.val, h⟩) = c x
      simp [show x.val ≠ v from x.prop]
    · apply (Subtype.heq_iff_coe_eq (fun i => ?_)).mpr
      swap
      · change (i ≠ (if h : u = v then a.val else c ⟨u, h⟩)) ↔ _
        simp [hu.ne.symm]
      change (if _ : v = v then a.val else _) = a.val
      simp

private lemma leaf_factor [Fintype V] {G : SimpleGraph V} {v u : V} (hu : G.Adj v u)
    (uniq : ∀ w, G.Adj v w → w = u) :
    chromPoly G = chromPoly (prune G v) * (X - 1) := by
  apply poly_ext_nat
  intro k
  cases k with
  | zero =>
    have : Nonempty V := ⟨v⟩
    have : Nonempty ({v}ᶜ : Set V) := ⟨⟨u, hu.ne.symm⟩⟩
    simp [chromPoly_eval_zero]
  | succ k =>
    simp only [eval_mul, eval_sub, eval_X, eval_one, chromPoly_eval_nat, properColoringCount]
    rw [Fintype.card_congr (leafEquiv hu uniq (k + 1)), Fintype.card_sigma]
    simp

theorem chromPoly_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    chromPoly T = X * (X - 1) ^ (Fintype.card V - 1) := by
  have hv := hT.connected.nonempty
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    have hcard := Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary V, fun _ => Subsingleton.elim _ _⟩
    rw [Subsingleton.elim T ⊥, chromPoly_bot, hcard]
    simp
  | inr ht =>
    obtain ⟨v, hd⟩ := hT.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hu, uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hd
    have hp : (prune T v).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hd, hT.isAcyclic.induce _⟩
    have hc : Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := card_without v
    have hn := Fintype.one_lt_card (α := V)
    rw [leaf_factor hu uniq, chromPoly_of_isTree _ hp]
    rw [hc, mul_assoc, ← pow_succ]
    congr 2
    omega
termination_by Fintype.card V
decreasing_by omega

abbrev pathGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.pathGraph n

theorem pathGraph_isTree {n : ℕ} (h : 1 ≤ n) : (pathGraph n).IsTree :=
  isTree_pathGraph.mpr (by omega)

theorem chromPoly_pathGraph {n : ℕ} (h : 1 ≤ n) :
    chromPoly (pathGraph n) = X * (X - 1) ^ (n - 1) := by
  simpa using chromPoly_of_isTree (pathGraph n) (pathGraph_isTree h)

abbrev cycleGraph (n : ℕ) : SimpleGraph (Fin n) := SimpleGraph.cycleGraph n

/-- Unwrap modular adjacency into two ordinary steps and two end-to-end steps. -/
private lemma cycle_adj_val {n : ℕ} (a b : Fin n) :
    (cycleGraph n).Adj a b ↔
      a.val + 1 = b.val ∨ b.val + 1 = a.val ∨
      (a.val = 0 ∧ b.val + 1 = n ∧ a ≠ b) ∨
      (b.val = 0 ∧ a.val + 1 = n ∧ a ≠ b) := by
  rw [cycleGraph_adj']
  by_cases h : a < b
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.sub_val_of_le h.le]
    have := a.isLt
    have := b.isLt
    have := Fin.lt_def.mp h
    have := h.ne
    omega
  by_cases he : a = b
  · subst b
    rw [Fin.sub_val_of_le (le_refl a)]
    simp
  · have h' : b < a := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
    rw [Fin.coe_sub_iff_lt.mpr h', Fin.sub_val_of_le h'.le]
    have := a.isLt
    have := b.isLt
    have := Fin.lt_def.mp h'
    omega

private lemma cycle_delete (n : ℕ) :
    deleteEdge (cycleGraph (n + 3)) s(0, Fin.last (n + 2)) = pathGraph (n + 3) := by
  ext a b
  rw [delete_adj, cycle_adj_val, pathGraph_adj]
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_last]
  omega

/-- Contract the closing edge into vertex zero and keep the numbering of the remaining vertices. -/
private def cycleContractIso (n : ℕ) :
    cycleGraph (n + 3) ≃g contractEdge (cycleGraph (n + 4)) 0 (Fin.last (n + 3)) where
  toFun a := ⟨a.castSucc, Fin.castSucc_ne_last a⟩
  invFun a := a.val.castPred a.prop
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    change ((⟨a.castSucc, _⟩ : {w // w ≠ Fin.last (n + 3)}) ≠ ⟨b.castSucc, _⟩ ∧
      ((cycleGraph (n + 4)).Adj a.castSucc b.castSucc ∨
       (a.castSucc = 0 ∧ (cycleGraph (n + 4)).Adj (Fin.last _) b.castSucc) ∨
       (b.castSucc = 0 ∧ (cycleGraph (n + 4)).Adj a.castSucc (Fin.last _)))) ↔ _
    simp only [cycle_adj_val, ne_eq, Subtype.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_zero, Fin.val_last]
    have := a.isLt
    have := b.isLt
    omega

theorem chromPoly_K3 : chromPoly (⊤ : SimpleGraph (Fin 3)) = X * (X - 1) * (X - 2) := by
  rw [chromPoly_top]
  norm_num [prod_range_succ]

theorem chromPoly_cycleGraph {n : ℕ} (h : 3 ≤ n) :
    chromPoly (cycleGraph n) = (X - 1) ^ n + C ((-1 : ℤ) ^ n) * (X - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  induction m with
  | zero =>
    rw [show cycleGraph (0 + 3) = ⊤ from cycleGraph_three_eq_top, chromPoly_K3]
    norm_num
    ring
  | succ m ih =>
    have ha : (cycleGraph (m + 4)).Adj 0 (Fin.last (m + 3)) := by
      rw [cycle_adj_val]
      simp [Fin.ext_iff]
    rw [chromPoly_delete_contract _ ha, cycle_delete (m + 1), chromPoly_pathGraph (by omega)]
    rw [← chromPoly_congr (cycleContractIso m), ih (by omega)]
    change X * (X - 1) ^ (m + 3) - _ = (X - 1) ^ ((m + 3) + 1) + C ((-1 : ℤ) ^ ((m + 3) + 1)) * _
    rw [pow_succ (X - 1 : ℤ[X]) (m + 3), pow_succ (-1 : ℤ) (m + 3)]
    simp only [map_mul, map_neg, map_one]
    ring

theorem chromPoly_cycleGraph_smul {n : ℕ} (h : 3 ≤ n) :
    chromPoly (cycleGraph n) = (X - 1) ^ n + (-1 : ℤ) ^ n • (X - 1) := by
  rw [chromPoly_cycleGraph h, smul_eq_C_mul]

theorem properColoringCount_K3_two : properColoringCount (⊤ : SimpleGraph (Fin 3)) 2 = 0 := by
  have h := chromPoly_eval_nat (⊤ : SimpleGraph (Fin 3)) 2
  rw [chromPoly_K3] at h
  norm_num at h
  omega

theorem properColoringCount_K3_three : properColoringCount (⊤ : SimpleGraph (Fin 3)) 3 = 6 := by
  have h := chromPoly_eval_nat (⊤ : SimpleGraph (Fin 3)) 3
  rw [chromPoly_K3] at h
  norm_num at h
  omega

theorem chromPoly_C4 : chromPoly (cycleGraph 4) = X * (X - 1) * (X ^ 2 - 3 * X + 3) := by
  rw [chromPoly_cycleGraph (by decide : 3 ≤ 4)]
  norm_num
  ring

theorem properColoringCount_C4_two : properColoringCount (cycleGraph 4) 2 = 2 := by
  have h := chromPoly_eval_nat (cycleGraph 4) 2
  rw [chromPoly_C4] at h
  norm_num at h
  omega

theorem chromPoly_P4 : chromPoly (pathGraph 4) = X * (X - 1) ^ 3 :=
  chromPoly_pathGraph (by decide : 1 ≤ 4)
