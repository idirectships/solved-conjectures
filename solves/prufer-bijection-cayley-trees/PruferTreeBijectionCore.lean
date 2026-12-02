import Mathlib

/-!
# Prüfer Tree Bijection Core

Canonical Prüfer bijection between labeled trees on `Fin (n + 2)` and length-`n`
words `Fin n → Fin (n + 2)`, together with degree-multiplicity identities,
Cayley's formula `(n + 2) ^ n`, and fixed degree-sequence multinomial counts.

- Scope: labeled trees on `n + 2 ≥ 2` vertices (`n = 0` corresponds to the unique
  tree on 2 vertices); graphs on fewer than 2 vertices are out of scope.
- Instances: definitions and theorems in the `noncomputable section` use `open Classical`
  for `SimpleGraph.degree` and `Finset` decidability.
- Tested with Lean v4.35.0 and matching Mathlib.
-/
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
namespace PruferTreeBijectionCore

open SimpleGraph Finset
open scoped BigOperators
open Classical in
theorem tree_card_edgeFinset {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : T.IsTree) : T.edgeFinset.card + 1 = Fintype.card V :=
  h.card_edgeFinset

theorem tree_exists_two_leaves {V : Type*} [Fintype V] [Nontrivial V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : T.IsTree) :
    ∃ u v : V, u ≠ v ∧ T.degree u = 1 ∧ T.degree v = 1 :=
  h.exists_ne_and_degree_eq_one

private theorem card_off {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl (· = v), Fintype.card_subtype_eq]

open Classical in
theorem tree_erase_leaf_isTree {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (h : T.IsTree) {v : V} (hv : T.degree v = 1) :
    (T.induce {v}ᶜ).IsTree ∧ Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 :=
  ⟨⟨h.connected.induce_compl_singleton_of_degree_eq_one hv, h.isAcyclic.induce _⟩, card_off v⟩

noncomputable section
open Classical

private abbrev Tree (V : Type*) := {G : SimpleGraph V // G.IsTree}
private abbrev Off {V : Type*} (v : V) := {x : V // x ≠ v}

/-- A removed vertex, its surviving neighbor, and the remaining tree. -/
private structure Peel (V : Type*) where
  leaf : V
  parent : Off leaf
  rest : Tree (Off leaf)

namespace Peel

variable {V : Type*}

private def graph (p : Peel V) : SimpleGraph V :=
  p.rest.val.map (Function.Embedding.subtype (· ≠ p.leaf)) ⊔ edge p.leaf p.parent.val

private theorem adj_leaf (p : Peel V) (x : V) :
    p.graph.Adj p.leaf x ↔ x = p.parent.val := by
  rw [graph, sup_adj, map_adj, edge_adj]
  have h := p.parent.property
  simp only [Function.Embedding.subtype_apply]
  grind

private theorem adj_off (p : Peel V) (x y : Off p.leaf) :
    p.graph.Adj x.val y.val ↔ p.rest.val.Adj x y := by
  have hm := @SimpleGraph.map_adj_apply _ _ p.rest.val (Function.Embedding.subtype (· ≠ p.leaf)) x y
  simpa only [graph, sup_adj, edge_adj, x.property, y.property, false_and, and_false,
    or_self, or_false, Function.Embedding.subtype_apply] using hm

variable [Fintype V] [DecidableEq V]

private theorem graph_tree (p : Peel V) : p.graph.IsTree := by
  let f := Function.Embedding.subtype (· ≠ p.leaf)
  let H := p.rest.val.map f
  have hn : ¬ H.Adj p.leaf p.parent.val := by
    change ¬ (p.rest.val.map f).Adj _ _
    rw [map_adj]
    rintro ⟨x, y, -, hx, -⟩
    exact x.property hx
  have reach (x : V) : p.graph.Reachable p.parent.val x := by
    by_cases hx : x = p.leaf
    · subst x
      exact ((p.adj_leaf _).mpr rfl).symm.reachable
    · exact ((p.rest.property.connected.preconnected p.parent ⟨x, hx⟩).map
        (SimpleGraph.Embedding.map f p.rest.val).toHom).mono le_sup_left
  apply isTree_iff_connected_and_card.mpr
  constructor
  · let : Nonempty V := ⟨p.leaf⟩
    exact ⟨fun x y ↦ (reach x).symm.trans (reach y)⟩
  · have hc := H.card_edgeFinset_sup_edge hn p.parent.property.symm
    have hm := p.rest.val.card_edgeFinset_map f
    have ht := p.rest.property.card_edgeFinset
    have ho := card_off p.leaf
    have hp : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨p.leaf⟩
    simp only [← card_edgeSet, ← Nat.card_eq_fintype_card] at hc hm ht
    change Nat.card (H ⊔ edge p.leaf p.parent.val).edgeSet + 1 = _
    rw [hc]
    change Nat.card H.edgeSet = _ at hm
    rw [hm, ht, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ho]
    omega

private def tree (p : Peel V) : Tree V := ⟨p.graph, p.graph_tree⟩

omit [DecidableEq V] in
private theorem degree_leaf (p : Peel V) : p.graph.degree p.leaf = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr
    ⟨p.parent.val, (p.adj_leaf _).mpr rfl, fun x ↦ (p.adj_leaf x).mp⟩

private theorem degree_off (p : Peel V) (x : Off p.leaf) :
    p.graph.degree x.val = p.rest.val.degree x + (if x = p.parent then 1 else 0) := by
  let f := Function.Embedding.subtype (· ≠ p.leaf)
  let s := (p.rest.val.neighborFinset x).map f
  have notmem : p.leaf ∉ s := by
    rintro h
    obtain ⟨y, -, hy⟩ := Finset.mem_map.mp h
    exact y.property hy
  have mem (y : Off p.leaf) : y.val ∈ s ↔ p.graph.Adj x.val y.val := by
    change f y ∈ (p.rest.val.neighborFinset x).map f ↔ _
    rw [Finset.mem_map', mem_neighborFinset, p.adj_off]
  have leafmem : p.graph.Adj x.val p.leaf ↔ x = p.parent :=
    (p.graph.adj_comm _ _).trans ((p.adj_leaf _).trans Subtype.val_inj)
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hx : x = p.parent
  · have he : p.graph.neighborFinset x.val = insert p.leaf s := by
      ext y
      by_cases hy : y = p.leaf
      · simpa [hy] using leafmem.mpr hx
      · simpa [hy] using (mem ⟨y, hy⟩).symm
    simp [he, hx, notmem, s]
  · have he : p.graph.neighborFinset x.val = s := by
      ext y
      by_cases hy : y = p.leaf
      · simp [hy, notmem, leafmem, hx]
      · simpa using (mem ⟨y, hy⟩).symm
    simp [he, hx, s]

end Peel

private theorem exists_least {V : Type*} [Fintype V] [LinearOrder V] (P : V → Prop)
    (h : ∃ x, P x) : ∃ v, P v ∧ ∀ x, P x → v ≤ x := by
  let s := univ.filter P
  obtain ⟨a, ha⟩ := h
  have hs : s.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact ⟨s.min' hs, (mem_filter.mp (s.min'_mem hs)).2,
    fun x hx ↦ s.min'_le x (mem_filter.mpr ⟨mem_univ _, hx⟩)⟩

private def Canonical {V : Type*} [Fintype V] [LinearOrder V] (p : Peel V) : Prop :=
  ∀ x, p.graph.degree x = 1 → p.leaf ≤ x

private abbrev Cuts (V : Type*) [Fintype V] [LinearOrder V] :=
  {p : Peel V // Canonical p}

private def joinCut {V : Type*} [Fintype V] [LinearOrder V] (p : Cuts V) : Tree V :=
  p.val.tree

/-- A tree has a unique decomposition at its least leaf. -/
private theorem joinCut_bijective {V : Type*} [Fintype V] [LinearOrder V] [Nontrivial V] :
    Function.Bijective (joinCut (V := V)) := by
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    have hg : p.graph = q.graph := congrArg Subtype.val he
    have hl : p.leaf = q.leaf := le_antisymm
      (hp _ (hg ▸ q.degree_leaf)) (hq _ (hg ▸ p.degree_leaf))
    apply Subtype.ext
    obtain ⟨v, a, R⟩ := p
    obtain ⟨w, b, S⟩ := q
    change v = w at hl
    subst w
    let p := Peel.mk v a R
    let q := Peel.mk v b S
    change p.graph = q.graph at hg
    have hab : a = b := Subtype.ext <| (q.adj_leaf a.val).mp <|
      hg ▸ (p.adj_leaf a.val).mpr rfl
    have hrs : R = S := by
      apply Subtype.ext
      ext x y
      exact (p.adj_off x y).symm.trans (hg ▸ q.adj_off x y)
    cases hab
    cases hrs
    rfl
  · intro T
    obtain ⟨v, hv, hmin⟩ := exists_least (fun x ↦ T.val.degree x = 1)
      T.property.exists_vert_degree_one_of_nontrivial
    obtain ⟨u, hu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let p : Peel V := ⟨v, ⟨u, hu.ne.symm⟩,
      ⟨T.val.induce {v}ᶜ, (tree_erase_leaf_isTree T.property hv).1⟩⟩
    have atLeaf (y : V) : p.graph.Adj v y ↔ T.val.Adj v y := by
      exact (p.adj_leaf y).trans ⟨fun e ↦ e.symm ▸ hu, fun h ↦ huniq y h⟩
    have hg : p.graph = T.val := by
      ext x y
      by_cases hx : x = v
      · exact hx ▸ atLeaf y
      by_cases hy : y = v
      · subst y
        exact (p.graph.adj_comm _ _).trans ((atLeaf x).trans (T.val.adj_comm _ _))
      exact p.adj_off ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨⟨p, fun x hx ↦ hmin x (hg ▸ hx)⟩, Subtype.ext hg⟩

/-- The induction invariant counts each occurrence, including repetitions. -/
private def freq {V : Type*} [DecidableEq V] {n : ℕ} (s : Fin n → V) (x : V) : ℕ :=
  (univ.filter fun i ↦ s i = x).card

private theorem freq_zero {V : Type*} [DecidableEq V] {n : ℕ} (s : Fin n → V) (v : V) :
    freq s v = 0 ↔ ∀ i, s i ≠ v := by simp [freq, Finset.filter_eq_empty_iff]

private theorem freq_cons {V : Type*} [DecidableEq V] {n : ℕ} (u : V) (s : Fin n → V) (x : V) :
    freq (Fin.cons u s) x = (if u = x then 1 else 0) + freq s x := by
  have expand {k : ℕ} (t : Fin k → V) : freq t x = ∑ i, (if t i = x then 1 else 0 : ℕ) := by
    simp [freq]
  rw [expand, expand, Fin.sum_univ_succ]
  simp

private structure Code (V : Type*) [Fintype V] [LinearOrder V] (n : ℕ) where
  equiv : Tree V ≃ (Fin n → V)
  degree : ∀ T x, T.val.degree x = freq (equiv T) x + 1

namespace Peel

variable {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
variable (C : (v : V) → Code (Off v) n)

private def word (p : Peel V) : Fin (n + 1) → V :=
  Fin.cons p.parent.val (fun i ↦ ((C p.leaf).equiv p.rest i).val)

private theorem degree_word (p : Peel V) (x : V) :
    p.graph.degree x = freq (p.word C) x + 1 := by
  by_cases hx : x = p.leaf
  · subst x
    rw [p.degree_leaf, word, freq_cons]
    have hz := (freq_zero (fun i ↦ ((C p.leaf).equiv p.rest i).val) p.leaf).mpr
      (fun i ↦ ((C p.leaf).equiv p.rest i).property)
    simp [hz, p.parent.property]
  · let y : Off p.leaf := ⟨x, hx⟩
    change p.graph.degree y.val = _
    rw [p.degree_off, (C p.leaf).degree, word, freq_cons]
    change _ = (if p.parent.val = y.val then 1 else 0) +
        freq (fun i ↦ ((C p.leaf).equiv p.rest i).val) y.val + 1
    simp only [freq, Subtype.val_inj]
    by_cases h : y = p.parent <;> simp [Ne.symm, *]
    · omega
    · congr 1
      ext i
      simp

end Peel

private def cutWord {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (C : (v : V) → Code (Off v) n) (p : Cuts V) := p.val.word C

/-- A word recovers the removed leaf as its least missing letter. Its head gives
the parent, and its tail is a word on the remaining vertices. -/
private theorem cutWord_bijective {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (hc : Fintype.card V = n + 3) (C : (v : V) → Code (Off v) n) :
    Function.Bijective (cutWord C) := by
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ he
    change p.word C = q.word C at he
    have hd (x : V) : p.graph.degree x = q.graph.degree x := by
      rw [p.degree_word C, q.degree_word C, he]
    have hl : p.leaf = q.leaf := le_antisymm
      (hp _ ((hd _).trans q.degree_leaf)) (hq _ ((hd _).symm.trans p.degree_leaf))
    apply Subtype.ext
    obtain ⟨v, a, R⟩ := p
    obtain ⟨w, b, S⟩ := q
    change v = w at hl
    subst w
    have hab : a = b := Subtype.ext (by simpa [Peel.word] using congrFun he 0)
    have hrs : R = S := (C v).equiv.injective <| funext fun i ↦
      Subtype.ext (by simpa [Peel.word] using congrFun he i.succ)
    cases hab
    cases hrs
    rfl
  · intro s
    have missing : ∃ v, ∀ i, s i ≠ v := by
      by_contra! h
      have := Fintype.card_le_of_surjective s h
      simp [hc] at this
    obtain ⟨v, hv, hmin⟩ := exists_least (fun x ↦ ∀ i, s i ≠ x) missing
    let tail : Fin n → Off v := fun i ↦ ⟨s i.succ, hv _⟩
    let p : Peel V := ⟨v, ⟨s 0, hv 0⟩, (C v).equiv.symm tail⟩
    have hw : p.word C = s := by
      funext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · rfl
      · simp [p, Peel.word, tail]
    refine ⟨⟨p, fun x hx ↦ hmin x ((freq_zero s x).mp ?_)⟩, hw⟩
    rw [p.degree_word C, hw] at hx
    omega

private def baseCode {V : Type*} [Fintype V] [LinearOrder V] (hc : Fintype.card V = 2) :
    Code V 0 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have ht : (⊤ : SimpleGraph V).IsTree :=
    ⟨connected_top, IsAcyclic.of_card_le_two (by simp [ENat.card_eq_coe_fintype_card, hc])⟩
  have hd (T : Tree V) (x : V) : T.val.degree x = 1 := by
    have := T.val.degree_lt_card_verts x
    have := T.property.connected.preconnected.degree_pos_of_nontrivial x
    omega
  let e : Tree V ≃ (Fin 0 → V) :=
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨⊤, ht⟩
      left_inv := fun T ↦ Subtype.ext <| Eq.symm <| eq_top_iff_forall_isUniversal.mpr
        fun x ↦ (T.val.degree_eq_card_sub_one x).mp (by simp [hd, hc])
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  exact ⟨e, fun T x ↦ by simp [freq, hd]⟩

/-- Pass from a tree to its canonical cut, then read the word of that cut. -/
private def stepCode {V : Type*} [Fintype V] [LinearOrder V] {n : ℕ}
    (hc : Fintype.card V = n + 3) (C : (v : V) → Code (Off v) n) : Code V (n + 1) := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let g := Equiv.ofBijective (joinCut (V := V)) joinCut_bijective
  let w := Equiv.ofBijective (cutWord C) (cutWord_bijective hc C)
  refine ⟨g.symm.trans w, ?_⟩
  intro T x
  obtain ⟨p, rfl⟩ := g.surjective T
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  convert! p.val.degree_word C x using 1

universe u

private def code : (n : ℕ) → (V : Type u) → [Fintype V] → [LinearOrder V] →
    Fintype.card V = n + 2 → Code V n
  | 0, _, _, _, hc => baseCode hc
  | n + 1, V, _, _, hc => stepCode hc fun v : V ↦
      code n (Off v) (by rw [card_off, hc]; omega)

/-- The canonical Prüfer bijection between labeled trees on `Fin (n + 2)` and
length-`n` words `Fin n → Fin (n + 2)`: repeatedly delete the smallest leaf,
record its unique neighbor, and recurse until two vertices remain.
Canonicity (least-leaf extraction at each step) holds by construction; public
theorems expose the equivalence, round-trips, degree-multiplicity identities,
and counting consequences. -/
noncomputable def pruferEquiv (n : ℕ) :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} ≃ (Fin n → Fin (n + 2)) :=
  (code n _ (Fintype.card_fin _)).equiv

/-- Encode a labeled tree on `Fin (n + 2)` as its Prüfer sequence of length `n`. -/
noncomputable def pruferEncode {n : ℕ} :
    {T : SimpleGraph (Fin (n + 2)) // T.IsTree} → (Fin n → Fin (n + 2)) :=
  pruferEquiv n

/-- Decode a length-`n` Prüfer sequence into a labeled tree on `Fin (n + 2)`. -/
noncomputable def pruferDecode {n : ℕ} :
    (Fin n → Fin (n + 2)) → {T : SimpleGraph (Fin (n + 2)) // T.IsTree} :=
  (pruferEquiv n).symm

private theorem degree_encode {n : ℕ} (T : Tree (Fin (n + 2))) (v : Fin (n + 2)) :
    T.val.degree v = freq (pruferEncode T) v + 1 :=
  (code n _ (Fintype.card_fin _)).degree T v

theorem pruferEncode_count_eq_degree_sub_one {n : ℕ}
    (T : {G : SimpleGraph (Fin (n + 2)) // G.IsTree}) (v : Fin (n + 2)) :
    (univ.filter (fun i : Fin n ↦ pruferEncode T i = v)).card = T.val.degree v - 1 := by
  rw [degree_encode]
  rfl

theorem pruferEncode_not_mem_iff_degree_eq_one {n : ℕ}
    (T : {G : SimpleGraph (Fin (n + 2)) // G.IsTree}) (v : Fin (n + 2)) :
    (∀ i, pruferEncode T i ≠ v) ↔ T.val.degree v = 1 := by
  rw [← freq_zero, degree_encode]
  omega

theorem pruferDecode_pruferEncode {n : ℕ} (T : {G : SimpleGraph (Fin (n + 2)) // G.IsTree}) :
    pruferDecode (pruferEncode T) = T := (pruferEquiv n).symm_apply_apply T

theorem pruferEncode_pruferDecode {n : ℕ} (s : Fin n → Fin (n + 2)) :
    pruferEncode (pruferDecode s) = s := (pruferEquiv n).apply_symm_apply s

/-- Cayley's formula: there are `(n + 2) ^ n` labeled trees on `Fin (n + 2)`.
Here `n = 0` corresponds to 2 vertices; graphs on fewer than 2 vertices are out of scope. -/
theorem cayley_formula (n : ℕ) :
    Fintype.card {T : SimpleGraph (Fin (n + 2)) // T.IsTree} = (n + 2) ^ n := by
  rw [Fintype.card_congr (pruferEquiv n)]
  simp

/-- The number of length-`n` words over `α` in which each letter `a` occurs
exactly `m a` times equals `Nat.multinomial univ m` (proved by multivariate
polynomial coefficient extraction). -/
theorem function_count_fixed_fiber_sizes {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (m : α → ℕ) (hm : ∑ a, m a = n) :
    Fintype.card {f : Fin n → α // ∀ a, (univ.filter fun i ↦ f i = a).card = m a} =
      Nat.multinomial univ m := by
  let d := Finsupp.indicator univ (fun a _ ↦ m a)
  have ha (a : α) : d a = m a := Finsupp.indicator_of_mem (mem_univ a) _
  have hs : d.sum (fun _ k ↦ k) = n := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simpa only [ha] using hm
  let X : α → MvPolynomial α ℕ := MvPolynomial.X
  have expansion : (∑ a, X a) ^ n = ∑ f : Fin n → α, ∏ i, X (f i) := by
    simpa using Fintype.prod_sum (fun (_ : Fin n) (a : α) ↦ X a)
  have monomial (f : Fin n → α) : (∏ i, X (f i)).coeff d =
      if ∀ a, freq f a = m a then 1 else 0 := by
    have hp : ∏ i, X (f i) = ∏ a, X a ^ freq f a := by
      simpa [freq] using (Finset.prod_fiberwise' univ f X).symm
    rw [hp, MvPolynomial.coeff_prod_X_pow]
    have he : d = Finsupp.indicator univ (fun a _ ↦ freq f a) ↔ ∀ a, freq f a = m a := by
      rw [DFunLike.ext_iff]
      simp only [ha, Finsupp.indicator_of_mem (mem_univ _), eq_comm]
    simp only [he]
  have total := MvPolynomial.coeff_sum_X_pow_of_fintype (R := ℕ) d n
  change ((∑ a, X a) ^ n).coeff d = _ at total
  rw [expansion, MvPolynomial.coeff_sum, ite_eq_left hs] at total
  simp only [monomial, Finset.sum_boole, Nat.cast_id] at total
  rw [Fintype.card_subtype]
  calc
    _ = d.multinomial := total
    _ = Nat.multinomial univ d := d.multinomial_eq_of_support_subset (subset_univ _)
    _ = _ := Nat.multinomial_congr fun a _ ↦ ha a

/-- Factorial-quotient form of `function_count_fixed_fiber_sizes`.
Natural-number division is exact here because the quotient equals `Nat.multinomial univ m`. -/
theorem function_count_fixed_fiber_sizes_div {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (m : α → ℕ) (hm : ∑ a, m a = n) :
    Fintype.card {f : Fin n → α // ∀ a, (univ.filter fun i ↦ f i = a).card = m a} =
      n.factorial / ∏ a, (m a).factorial := by
  rw [function_count_fixed_fiber_sizes m hm, Nat.multinomial, hm]

private theorem sum_degree_sub_one (n : ℕ) (d : Fin (n + 2) → ℕ)
    (hd_pos : ∀ i, 1 ≤ d i) (hd_sum : ∑ i, d i = 2 * n + 2) :
    ∑ i, (d i - 1) = n := by
  have h (i) : d i - 1 + 1 = d i := Nat.sub_add_cancel (hd_pos i)
  have hs := Finset.sum_congr (s₁ := univ) rfl (fun i _ ↦ h i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    hd_sum] at hs
  omega

/-- The number of labeled trees on `Fin (n + 2)` with prescribed degree sequence `d`
(satisfying `1 ≤ d i` and `∑ i, d i = 2 * n + 2`) equals `Nat.multinomial univ (fun i ↦ d i - 1)`. -/
theorem tree_count_fixed_degree_sequence (n : ℕ) (d : Fin (n + 2) → ℕ)
    (hd_pos : ∀ i, 1 ≤ d i) (hd_sum : ∑ i, d i = 2 * n + 2) :
    Fintype.card {T : {G : SimpleGraph (Fin (n + 2)) // G.IsTree} // ∀ i, T.val.degree i = d i} =
      Nat.multinomial univ (fun i ↦ d i - 1) := by
  rw [← function_count_fixed_fiber_sizes _ (sum_degree_sub_one n d hd_pos hd_sum)]
  simp only [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine (pruferEquiv n).subtypeEquiv ?_
  intro T
  apply forall_congr'
  intro i
  change T.val.degree i = d i ↔ freq (pruferEncode T) i = d i - 1
  rw [degree_encode]
  have := hd_pos i
  omega

/-- Factorial-quotient form of `tree_count_fixed_degree_sequence`.
Natural-number division is exact here because the quotient equals `Nat.multinomial univ (fun i ↦ d i - 1)`. -/
theorem tree_count_fixed_degree_sequence_div (n : ℕ) (d : Fin (n + 2) → ℕ)
    (hd_pos : ∀ i, 1 ≤ d i) (hd_sum : ∑ i, d i = 2 * n + 2) :
    Fintype.card {T : {G : SimpleGraph (Fin (n + 2)) // G.IsTree} // ∀ i, T.val.degree i = d i} =
      n.factorial / ∏ i, (d i - 1).factorial := by
  rw [tree_count_fixed_degree_sequence n d hd_pos hd_sum, Nat.multinomial,
    sum_degree_sub_one n d hd_pos hd_sum]

end
end PruferTreeBijectionCore
