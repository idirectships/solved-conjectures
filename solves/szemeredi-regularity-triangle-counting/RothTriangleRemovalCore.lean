import Mathlib

/-!
# Ruzsa–Szemerédi Construction, 3-AP Bijection, and Conditional Roth & Corners

This file formalizes the combinatorial reductions from the triangle removal lemma to
Roth's theorem on 3-term arithmetic progressions and the Ajtai–Szemerédi corners theorem:

- The Ruzsa–Szemerédi tripartite graph `rsGraph N A` on `6 * N` vertices (`RSVertex N`),
  with an exact bijection `rsNontrivialTriangleEquiv` between translated nonconstant
  ordered 3-term arithmetic progressions in `A` and nontrivial triangles of `rsGraph N A`.
- An edge-disjoint triangle deletion lower bound (`edgeDisjoint_triangles_deleteEdges_lower_bound`),
  instantiated for both 3-AP-free sets (`rsGraph_deleteEdges_lower_bound`) and two-sided
  corner-free sets (`cornerGraph_deleteEdges_lower_bound`).
- Conditional derivations `triangleRemoval_implies_roth` and `triangleRemoval_implies_corners`
  assuming `TriangleRemovalProperty` as a hypothesis (triangle removal itself is not proved
  in this file).
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace RothTriangleRemovalCore

open Finset SimpleGraph Sum3
open SimpleGraph.TripartiteFromTriangles (toTriangle toTriangle_apply)

section Tripartite

variable {X Y Z : Type*} (xy : X → Y → Prop) (xz : X → Z → Prop) (yz : Y → Z → Prop)

/-- A tripartite graph specified by its three bipartite edge relations. -/
private def threeAdj : X ⊕ Y ⊕ Z → X ⊕ Y ⊕ Z → Prop
  | in₀ x, in₁ y | in₁ y, in₀ x => xy x y
  | in₀ x, in₂ z | in₂ z, in₀ x => xz x z
  | in₁ y, in₂ z | in₂ z, in₁ y => yz y z
  | _, _ => False

private def threeGraph : SimpleGraph (X ⊕ Y ⊕ Z) where
  Adj := threeAdj xy xz yz
  symm := by
    constructor
    rintro (x | y | z) (x' | y' | z') h <;> exact h
  loopless := by
    constructor
    rintro (x | y | z) <;> exact id

private instance [DecidableRel xy] [DecidableRel xz] [DecidableRel yz] :
    DecidableRel (threeGraph xy xz yz).Adj := by
  rintro (x | y | z) (x' | y' | z') <;> unfold threeGraph <;> dsimp [threeAdj] <;> infer_instance

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

private theorem ordered_clique {t : Finset (X ⊕ Y ⊕ Z)} (ht : (threeGraph xy xz yz).IsNClique 3 t) :
    ∃ p : X × Y × Z, xy p.1 p.2.1 ∧ xz p.1 p.2.2 ∧ yz p.2.1 p.2.2 ∧ toTriangle p = t := by
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := is3Clique_iff.mp ht
  rcases u with x | (y | z) <;> rcases v with x' | (y' | z') <;>
    rcases w with x'' | (y'' | z'') <;> simp only [threeGraph, threeAdj] at huv huw hvw
  all_goals
    refine ⟨(‹X›, ‹Y›, ‹Z›), ?_, ?_, ?_, ?_⟩
    · assumption
    · assumption
    · assumption
    · ext i
      simp only [toTriangle_apply, in₀, in₁, in₂, mem_insert, mem_singleton, or_assoc, or_left_comm, or_comm]

/-- Two distinct points in an intersection determine a shared pair of coordinates. -/
private theorem inter_le_one_of_no_shared_pair (p q : X × Y × Z)
    (hxy : ¬(p.1 = q.1 ∧ p.2.1 = q.2.1))
    (hxz : ¬(p.1 = q.1 ∧ p.2.2 = q.2.2))
    (hyz : ¬(p.2.1 = q.2.1 ∧ p.2.2 = q.2.2)) :
    (toTriangle p ∩ toTriangle q).card ≤ 1 := by
  apply card_le_one.mpr
  rintro (x | y | z) hu (x' | y' | z') hv <;>
    simp [toTriangle_apply, in₀, in₁, in₂] at hu hv ⊢ <;> grind

end Tripartite

section Deletions

variable {V : Type*} [DecidableEq V]

/-- All unordered pairs of distinct vertices of a finite set. -/
def triangleEdges (t : Finset V) : Finset (Sym2 V) := t.sym2.filter (¬ ·.IsDiag)

theorem triangleEdges_card_of_card_three {t : Finset V} (ht : t.card = 3) :
    (triangleEdges t).card = 3 := by
  have hd : t.sym2.filter Sym2.IsDiag = t.image Sym2.diag := by
    ext ⟨x, y⟩
    simp only [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image]
    constructor
    · rintro ⟨⟨hx, _⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨v, hv, he⟩
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp he <;> exact ⟨⟨hv, hv⟩, rfl⟩
  have h := card_filter_add_card_filter_not (s := t.sym2) Sym2.IsDiag
  rw [hd, card_image_of_injective _ Sym2.diag_injective, card_sym2, ht] at h
  change 3 + (triangleEdges t).card = 6 at h
  omega

private theorem disjoint_triangleEdges {t u : Finset V} (h : (t ∩ u).card ≤ 1) :
    Disjoint (triangleEdges t) (triangleEdges u) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨x, y⟩ ht hu
  simp only [triangleEdges, mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at ht hu
  exact ht.2 (card_le_one_iff.mp h (mem_inter.mpr ⟨ht.1.1, hu.1.1⟩)
    (mem_inter.mpr ⟨ht.1.2, hu.1.2⟩))

/-- Destroying a family of edge-disjoint triangles costs at least one edge per triangle. -/
theorem edgeDisjoint_triangles_deleteEdges_lower_bound (G : SimpleGraph V)
    (T : Finset (Finset V)) (hT : ∀ t ∈ T, G.IsNClique 3 t)
    (hdis : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1)
    (D : Finset (Sym2 V)) (hfree : (G.deleteEdges (D : Set (Sym2 V))).CliqueFree 3) :
    T.card ≤ D.card := by
  classical
  have hit (t : T) : ∃ e ∈ D, e ∈ triangleEdges t.val := by
    obtain ⟨x, y, z, hxy, hxz, hyz, ht⟩ := is3Clique_iff.mp (hT t t.property)
    by_contra! h
    apply hfree t
    rw [ht, is3Clique_triple_iff]
    have keep (a b : V) (hab : G.Adj a b) (ha : a ∈ t.val) (hb : b ∈ t.val) :
        (G.deleteEdges (D : Set (Sym2 V))).Adj a b := by
      refine deleteEdges_adj.mpr ⟨hab, fun he ↦ h s(a, b) he ?_⟩
      exact mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨ha, hb⟩, Sym2.mk_isDiag_iff.not.mpr hab.ne⟩
    exact ⟨keep _ _ hxy (by simp [ht]) (by simp [ht]),
      keep _ _ hxz (by simp [ht]) (by simp [ht]), keep _ _ hyz (by simp [ht]) (by simp [ht])⟩
  choose edge hD hedge using hit
  apply card_le_card_of_injective (f := fun t ↦ (⟨edge t, hD t⟩ : D))
  intro t u he
  by_contra h
  have hd := disjoint_triangleEdges (hdis t t.property u u.property (Subtype.val_injective.ne h))
  exact Finset.disjoint_left.mp hd (hedge t) ((Subtype.mk.inj he) ▸ hedge u)

end Deletions

section Progressions

/-- Vertex type of the Ruzsa–Szemerédi tripartite graph, of cardinality `6 * N`. -/
abbrev RSVertex (N : ℕ) := Fin N ⊕ Fin (2 * N) ⊕ Fin (3 * N)

theorem rsVertex_card (N : ℕ) : Fintype.card (RSVertex N) = 6 * N := by
  simp only [RSVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- `A ⊆ Fin N` has no non-trivial 3-term arithmetic progression (`a + b = 2 * c → a = b`),
evaluated in `ℕ` (non-cyclic). -/
def IsThreeAPFree {N : ℕ} (A : Finset (Fin N)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a.val + b.val = 2 * c.val → a = b

/-- The Ruzsa–Szemerédi tripartite graph associated to `A ⊆ Fin N`. -/
def rsGraph (N : ℕ) (A : Finset (Fin N)) : SimpleGraph (RSVertex N) :=
  threeGraph (fun x y ↦ ∃ a ∈ A, y.val = x.val + a.val)
    (fun x z ↦ ∃ c ∈ A, z.val = x.val + 2 * c.val)
    (fun y z ↦ ∃ b ∈ A, z.val = y.val + b.val)

instance (N : ℕ) (A : Finset (Fin N)) : DecidableRel (rsGraph N A).Adj := by
  unfold rsGraph
  infer_instance

variable {N : ℕ} {A : Finset (Fin N)}

theorem rsGraph_adj_xy (x : Fin N) (y : Fin (2 * N)) :
    (rsGraph N A).Adj (in₀ x) (in₁ y) ↔ ∃ a ∈ A, y.val = x.val + a.val := Iff.rfl

theorem rsGraph_adj_xz (x : Fin N) (z : Fin (3 * N)) :
    (rsGraph N A).Adj (in₀ x) (in₂ z) ↔ ∃ c ∈ A, z.val = x.val + 2 * c.val := Iff.rfl

theorem rsGraph_adj_yz (y : Fin (2 * N)) (z : Fin (3 * N)) :
    (rsGraph N A).Adj (in₁ y) (in₂ z) ↔ ∃ b ∈ A, z.val = y.val + b.val := Iff.rfl

theorem rsGraph_tripartite :
    (∀ x x', ¬ (rsGraph N A).Adj (in₀ x) (in₀ x')) ∧
    (∀ y y', ¬ (rsGraph N A).Adj (in₁ y) (in₁ y')) ∧
    (∀ z z', ¬ (rsGraph N A).Adj (in₂ z) (in₂ z')) :=
  ⟨fun _ _ ↦ id, fun _ _ ↦ id, fun _ _ ↦ id⟩

/-- The three parts order a clique uniquely. Reading its edges gives the progression equation. -/
theorem rsGraph_triangle_iff (t : Finset (RSVertex N)) :
    t ∈ (rsGraph N A).cliqueFinset 3 ↔
      ∃! p : Fin N × Fin (2 * N) × Fin (3 * N), toTriangle p = t ∧
        ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, p.2.1.val = p.1.val + a.val ∧
          p.2.2.val = p.2.1.val + b.val ∧ p.2.2.val = p.1.val + 2 * c.val ∧
          a.val + b.val = 2 * c.val := by
  constructor
  · intro ht
    obtain ⟨p, ⟨a, ha, hxy⟩, ⟨c, hc, hxz⟩, ⟨b, hb, hyz⟩, hp⟩ :=
      ordered_clique _ _ _ (mem_cliqueFinset_iff.mp ht)
    exact ⟨p, ⟨hp, a, ha, b, hb, c, hc, hxy, hyz, hxz, by omega⟩,
      fun q hq ↦ toTriangle.injective (hq.1.trans hp.symm)⟩
  · rintro ⟨⟨x, y, z⟩, ⟨rfl, a, ha, b, hb, c, hc, hxy, hyz, hxz, -⟩, -⟩
    exact mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr
      ⟨⟨a, ha, hxy⟩, ⟨c, hc, hxz⟩, ⟨b, hb, hyz⟩⟩)

private def rsCoords (x a c : Fin N) : Fin N × Fin (2 * N) × Fin (3 * N) :=
  (x, ⟨x.val + a.val, by omega⟩, ⟨x.val + 2 * c.val, by omega⟩)

/-- Translate an ordered progression with endpoints `a,b` and midpoint `c` by `x`.
The second edge recovers `b` from the other coordinates. -/
def rsAPTriangle (N : ℕ) (x a c : Fin N) : Finset (RSVertex N) := toTriangle (rsCoords x a c)

/-- Trivial triangle `(x, x + a, x + 2 * a)` corresponding to the constant progression `(a, a, a)`. -/
def rsTrivialTriangle (N : ℕ) (x a : Fin N) : Finset (RSVertex N) := rsAPTriangle N x a a

private theorem rsCoords_injective {x a c x' a' c' : Fin N}
    (h : rsCoords x a c = rsCoords x' a' c') : x = x' ∧ a = a' ∧ c = c' := by
  obtain ⟨rfl, hy, hz⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
  exact ⟨rfl, Fin.ext (by have := congrArg Fin.val hy; dsimp [rsCoords] at this; omega),
    Fin.ext (by have := congrArg Fin.val hz; dsimp [rsCoords] at this; omega)⟩

theorem rsAPTriangle_mem {x a b c : Fin N} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hap : a.val + b.val = 2 * c.val) : rsAPTriangle N x a c ∈ (rsGraph N A).cliqueFinset 3 := by
  apply mem_cliqueFinset_iff.mpr
  apply is3Clique_triple_iff.mpr
  exact ⟨⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩, ⟨b, hb, by
    change x.val + 2 * c.val = x.val + a.val + b.val
    omega⟩⟩

theorem rsTrivialTriangle_mem (x : Fin N) {a : Fin N} (ha : a ∈ A) :
    rsTrivialTriangle N x a ∈ (rsGraph N A).cliqueFinset 3 :=
  rsAPTriangle_mem ha ha ha (by omega)

/-- A base point and an ordered progression in `A`, with endpoints `a,b` and midpoint `c`. -/
structure RSProgression {N : ℕ} (A : Finset (Fin N)) where
  x : Fin N
  a : Fin N
  b : Fin N
  c : Fin N
  ha : a ∈ A
  hb : b ∈ A
  hc : c ∈ A
  equation : a.val + b.val = 2 * c.val

/-- All cliques, including nontrivial ones, are uniquely indexed by a translation
and an ordered progression (first endpoint, second endpoint, midpoint). -/
theorem rsGraph_triangle_progression (t : Finset (RSVertex N)) :
    t ∈ (rsGraph N A).cliqueFinset 3 ↔
      ∃! w : RSProgression A, rsAPTriangle N w.x w.a w.c = t := by
  constructor
  · intro ht
    obtain ⟨⟨x, y, z⟩, ⟨hp, a, ha, b, hb, c, hc, hy, _, hz, hap⟩, -⟩ :=
      (rsGraph_triangle_iff t).mp ht
    have he : rsCoords x a c = (x, y, z) :=
      Prod.ext rfl (Prod.ext (Fin.ext hy.symm) (Fin.ext hz.symm))
    have ht' : rsAPTriangle N x a c = t := (congrArg toTriangle he).trans hp
    refine ⟨⟨x, a, b, c, ha, hb, hc, hap⟩, ht', ?_⟩
    rintro ⟨x', a', b', c', _, _, _, hap'⟩ ht''
    change rsAPTriangle N x' a' c' = t at ht''
    change a.val + b.val = 2 * c.val at hap
    obtain ⟨rfl, rfl, rfl⟩ := rsCoords_injective (toTriangle.injective (ht''.trans ht'.symm))
    have : b' = b := Fin.ext (by omega)
    subst b'
    rfl
  · rintro ⟨w, rfl, -⟩
    exact rsAPTriangle_mem w.ha w.hb w.hc w.equation

/-- An ordered progression yields a trivial triangle exactly when its endpoints coincide. -/
theorem rsAPTriangle_trivial_iff {x a b c : Fin N} (hap : a.val + b.val = 2 * c.val) :
    (∃ u d, rsAPTriangle N x a c = rsTrivialTriangle N u d) ↔ a = b := by
  constructor
  · rintro ⟨u, d, h⟩
    obtain ⟨_, ha, hc⟩ := rsCoords_injective (toTriangle.injective h)
    rw [ha, hc] at hap
    exact Fin.ext (by rw [ha]; omega)
  · rintro rfl
    have : c = a := Fin.ext (by omega)
    exact ⟨x, a, by rw [this]; rfl⟩

/-- Bijection between translated nonconstant ordered 3-term progressions in `A`
and nontrivial triangles of `rsGraph N A`. -/
noncomputable def rsNontrivialTriangleEquiv (N : ℕ) (A : Finset (Fin N)) :
    {w : RSProgression A // w.a ≠ w.b} ≃
      {t : Finset (RSVertex N) // t ∈ (rsGraph N A).cliqueFinset 3 ∧
        ¬ ∃ x a, t = rsTrivialTriangle N x a} := by
  let f (w : {w : RSProgression A // w.a ≠ w.b}) :
      {t : Finset (RSVertex N) // t ∈ (rsGraph N A).cliqueFinset 3 ∧
        ¬ ∃ x a, t = rsTrivialTriangle N x a} :=
    ⟨rsAPTriangle N w.val.x w.val.a w.val.c,
     rsAPTriangle_mem w.val.ha w.val.hb w.val.hc w.val.equation,
     fun h ↦ w.property ((rsAPTriangle_trivial_iff w.val.equation).mp h)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    exact ((rsGraph_triangle_progression _).mp (f v).property.1).unique
      (congrArg Subtype.val huv) rfl
  · intro t
    obtain ⟨w, hw, -⟩ := (rsGraph_triangle_progression _).mp t.property.1
    have hne : w.a ≠ w.b := by
      intro hab
      apply t.property.2
      rw [← hw]
      exact (rsAPTriangle_trivial_iff w.equation).mpr hab
    exact ⟨⟨w, hne⟩, Subtype.ext hw⟩

private def rsTrivialEmbedding (N : ℕ) : Fin N × Fin N ↪ Finset (RSVertex N) where
  toFun p := rsTrivialTriangle N p.1 p.2
  inj' := by
    intro p q h
    obtain ⟨hx, ha, -⟩ := rsCoords_injective (toTriangle.injective h)
    exact Prod.ext hx ha

theorem rsGraph_triangle_trivial {t : Finset (RSVertex N)} (hA : IsThreeAPFree A)
    (ht : t ∈ (rsGraph N A).cliqueFinset 3) :
    ∃! p : Fin N × Fin N, p ∈ univ ×ˢ A ∧ rsTrivialTriangle N p.1 p.2 = t := by
  obtain ⟨⟨x, a, b, c, ha, hb, hc, hap⟩, ht', -⟩ := (rsGraph_triangle_progression t).mp ht
  have hab : a = b := hA a ha b hb c hc hap
  subst b
  change a.val + a.val = 2 * c.val at hap
  have hca : c = a := Fin.ext (by omega)
  subst c
  exact ⟨(x, a), ⟨mem_product.mpr ⟨mem_univ _, ha⟩, ht'⟩,
    fun q hq ↦ (rsTrivialEmbedding N).injective (hq.2.trans ht'.symm)⟩

theorem rsGraph_triangle_card (hA : IsThreeAPFree A) :
    ((rsGraph N A).cliqueFinset 3).card = N * A.card := by
  have h : (rsGraph N A).cliqueFinset 3 = (univ ×ˢ A).map (rsTrivialEmbedding N) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, -⟩ := rsGraph_triangle_trivial hA ht
      exact mem_map.mpr ⟨p, hp⟩
    · intro ht
      obtain ⟨p, hp, rfl⟩ := mem_map.mp ht
      exact rsTrivialTriangle_mem p.1 (mem_product.mp hp).2
  simp [h]

theorem rsTrivialTriangle_edgeDisjoint {x₁ a₁ x₂ a₂ : Fin N} (hne : (x₁, a₁) ≠ (x₂, a₂)) :
    (rsTrivialTriangle N x₁ a₁ ∩ rsTrivialTriangle N x₂ a₂).card ≤ 1 := by
  apply inter_le_one_of_no_shared_pair
  all_goals
    rintro ⟨h₁, h₂⟩
    apply hne
    have e₁ := congrArg Fin.val h₁
    have e₂ := congrArg Fin.val h₂
    dsimp [rsCoords] at e₁ e₂
    apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega

theorem rsTrivialTriangle_disjoint_edges {x₁ a₁ x₂ a₂ : Fin N} (hne : (x₁, a₁) ≠ (x₂, a₂)) :
    Disjoint (triangleEdges (rsTrivialTriangle N x₁ a₁))
      (triangleEdges (rsTrivialTriangle N x₂ a₂)) :=
  disjoint_triangleEdges (rsTrivialTriangle_edgeDisjoint hne)

theorem rsGraph_deleteEdges_lower_bound (hA : IsThreeAPFree A) (D : Finset (Sym2 (RSVertex N)))
    (hfree : ((rsGraph N A).deleteEdges (D : Set (Sym2 (RSVertex N)))).CliqueFree 3) :
    N * A.card ≤ D.card := by
  rw [← rsGraph_triangle_card hA]
  apply edgeDisjoint_triangles_deleteEdges_lower_bound _ _ (fun _ ht ↦ mem_cliqueFinset_iff.mp ht) _ D hfree
  intro t ht u hu hne
  obtain ⟨⟨x, a⟩, ⟨_, rfl⟩, -⟩ := rsGraph_triangle_trivial hA ht
  obtain ⟨⟨y, b⟩, ⟨_, rfl⟩, -⟩ := rsGraph_triangle_trivial hA hu
  exact rsTrivialTriangle_edgeDisjoint (fun h ↦ hne (congrArg (rsTrivialEmbedding N) h))

end Progressions

section Corners

/-- Vertex type of the tripartite corner graph, of cardinality `4 * N`. -/
abbrev CornerVertex (N : ℕ) := Fin N ⊕ Fin N ⊕ Fin (2 * N)

theorem cornerVertex_card (N : ℕ) : Fintype.card (CornerVertex N) = 4 * N := by
  simp only [CornerVertex, Fintype.card_sum, Fintype.card_fin]
  omega

/-- `S ⊆ Fin N × Fin N` contains no two-sided corner `{(x, y), (x + d, y), (x, y + d)}`
with `d ≠ 0`, where the common displacement `d` may have either sign.
This hypothesis is stronger than forbidding only `d > 0` (one-sided corners). -/
def IsCornerFree {N : ℕ} (S : Finset (Fin N × Fin N)) : Prop :=
  ∀ p q r : Fin N × Fin N, p ∈ S → q ∈ S → r ∈ S → q.2 = p.2 → r.1 = p.1 →
    q.1.val + p.2.val = p.1.val + r.2.val → q.1 = p.1

/-- Tripartite graph on `CornerVertex N` whose triangles correspond to two-sided corners in `S`. -/
def cornerGraph (N : ℕ) (S : Finset (Fin N × Fin N)) : SimpleGraph (CornerVertex N) :=
  threeGraph (fun x y ↦ (x, y) ∈ S)
    (fun x z ↦ ∃ y : Fin N, (x, y) ∈ S ∧ x.val + y.val = z.val)
    (fun y z ↦ ∃ x : Fin N, (x, y) ∈ S ∧ x.val + y.val = z.val)

instance (N : ℕ) (S : Finset (Fin N × Fin N)) : DecidableRel (cornerGraph N S).Adj := by
  unfold cornerGraph
  infer_instance

variable {N : ℕ} {S : Finset (Fin N × Fin N)}

theorem cornerGraph_adj_xy (x y : Fin N) :
    (cornerGraph N S).Adj (in₀ x) (in₁ y) ↔ (x, y) ∈ S := Iff.rfl

theorem cornerGraph_adj_xz (x : Fin N) (z : Fin (2 * N)) :
    (cornerGraph N S).Adj (in₀ x) (in₂ z) ↔ ∃ y, (x, y) ∈ S ∧ x.val + y.val = z.val := Iff.rfl

theorem cornerGraph_adj_yz (y : Fin N) (z : Fin (2 * N)) :
    (cornerGraph N S).Adj (in₁ y) (in₂ z) ↔ ∃ x, (x, y) ∈ S ∧ x.val + y.val = z.val := Iff.rfl

private def cornerCoords (p : Fin N × Fin N) : Fin N × Fin N × Fin (2 * N) :=
  (p.1, p.2, ⟨p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩)

/-- Trivial triangle `(p.1, p.2, p.1 + p.2)` in `cornerGraph N S` associated to `p ∈ S`. -/
def cornerTrivialTriangle (N : ℕ) (p : Fin N × Fin N) : Finset (CornerVertex N) :=
  toTriangle (cornerCoords p)

private def cornerEmbedding (N : ℕ) : Fin N × Fin N ↪ Finset (CornerVertex N) where
  toFun := cornerTrivialTriangle N
  inj' := by
    intro p q h
    have he := toTriangle.injective h
    have hxy := Prod.mk.inj he
    exact Prod.ext hxy.1 (Prod.mk.inj hxy.2).1

theorem cornerTrivialTriangle_mem {p : Fin N × Fin N} (hp : p ∈ S) :
    cornerTrivialTriangle N p ∈ (cornerGraph N S).cliqueFinset 3 :=
  mem_cliqueFinset_iff.mpr (is3Clique_triple_iff.mpr ⟨hp, ⟨p.2, hp, rfl⟩, ⟨p.1, hp, rfl⟩⟩)

theorem cornerGraph_triangle_trivial (hS : IsCornerFree S) {t : Finset (CornerVertex N)}
    (ht : t ∈ (cornerGraph N S).cliqueFinset 3) :
    ∃! p : Fin N × Fin N, p ∈ S ∧ cornerTrivialTriangle N p = t := by
  obtain ⟨⟨x, y, z⟩, hp, ⟨y', hr, hz'⟩, ⟨x', hq, hz⟩, he⟩ :=
    ordered_clique _ _ _ (mem_cliqueFinset_iff.mp ht)
  have hx : x' = x := hS (x, y) (x', y) (x, y') hp hq hr rfl rfl (hz.trans hz'.symm)
  subst x'
  have hc : cornerCoords (x, y) = (x, y, z) := Prod.ext rfl (Prod.ext rfl (Fin.ext hz))
  have he' : cornerTrivialTriangle N (x, y) = t := (congrArg toTriangle hc).trans he
  exact ⟨(x, y), ⟨hp, he'⟩, fun q hq' ↦ (cornerEmbedding N).injective (hq'.2.trans he'.symm)⟩

theorem cornerGraph_triangle_card (hS : IsCornerFree S) :
    ((cornerGraph N S).cliqueFinset 3).card = S.card := by
  have h : (cornerGraph N S).cliqueFinset 3 = S.map (cornerEmbedding N) := by
    ext t
    constructor
    · intro ht
      obtain ⟨p, hp, -⟩ := cornerGraph_triangle_trivial hS ht
      exact mem_map.mpr ⟨p, hp⟩
    · intro ht
      obtain ⟨p, hp, rfl⟩ := mem_map.mp ht
      exact cornerTrivialTriangle_mem hp
  rw [h, card_map]

theorem cornerTrivialTriangle_edgeDisjoint {p q : Fin N × Fin N} (hne : p ≠ q) :
    (cornerTrivialTriangle N p ∩ cornerTrivialTriangle N q).card ≤ 1 := by
  apply inter_le_one_of_no_shared_pair
  all_goals
    rintro ⟨h₁, h₂⟩
    apply hne
    have e₁ := congrArg Fin.val h₁
    have e₂ := congrArg Fin.val h₂
    dsimp [cornerCoords] at e₁ e₂
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cornerTrivialTriangle_disjoint_edges {p q : Fin N × Fin N} (hne : p ≠ q) :
    Disjoint (triangleEdges (cornerTrivialTriangle N p)) (triangleEdges (cornerTrivialTriangle N q)) :=
  disjoint_triangleEdges (cornerTrivialTriangle_edgeDisjoint hne)

theorem cornerGraph_deleteEdges_lower_bound (hS : IsCornerFree S)
    (D : Finset (Sym2 (CornerVertex N)))
    (hfree : ((cornerGraph N S).deleteEdges (D : Set (Sym2 (CornerVertex N)))).CliqueFree 3) :
    S.card ≤ D.card := by
  rw [← cornerGraph_triangle_card hS]
  apply edgeDisjoint_triangles_deleteEdges_lower_bound _ _ (fun _ ht ↦ mem_cliqueFinset_iff.mp ht) _ D hfree
  intro t ht u hu hne
  obtain ⟨p, ⟨_, rfl⟩, -⟩ := cornerGraph_triangle_trivial hS ht
  obtain ⟨q, ⟨_, rfl⟩, -⟩ := cornerGraph_triangle_trivial hS hu
  exact cornerTrivialTriangle_edgeDisjoint (fun h ↦ hne (congrArg (cornerTrivialTriangle N) h))

end Corners

/-- The triangle removal lemma stated as a hypothesis, using unordered (unlabelled)
triangle counts. Quantifying over `V : Type` suffices for the finite-type instantiations below. -/
def TriangleRemovalProperty : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ((G.cliqueFinset 3).card : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 →
      ∃ D : Finset (Sym2 V), (G.deleteEdges (D : Set (Sym2 V))).CliqueFree 3 ∧
        (D.card : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2

/-- Both constructions have at most `N²` triangles. Beyond `1/δ` that is at most `δ N³`. -/
private theorem quadratic_threshold {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 0 < (N : ℝ) ∧ (N : ℝ) ^ 2 ≤ δ * (N : ℝ) ^ 3 := by
  obtain ⟨N₀, h₀⟩ := exists_nat_ge (1 / δ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hn : 1 / δ ≤ (N : ℝ) := h₀.trans (by exact_mod_cast hN)
  refine ⟨lt_of_lt_of_le (by positivity) hn, ?_⟩
  have h := (div_le_iff₀ hδ).mp hn
  calc
    (N : ℝ) ^ 2 = 1 * (N : ℝ) ^ 2 := (one_mul _).symm
    _ ≤ ((N : ℝ) * δ) * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = δ * (N : ℝ) ^ 3 := by ring

/-- Roth's theorem for non-cyclic `Fin N`, conditional on `TriangleRemovalProperty`. -/
theorem triangleRemoval_implies_roth :
    TriangleRemovalProperty →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset (Fin N),
      IsThreeAPFree A → (A.card : ℝ) ≤ ε * N := by
  intro removal ε hε
  obtain ⟨δ, hδ, remove⟩ := removal (ε / 36) (by positivity)
  obtain ⟨N₀, h₀⟩ := quadratic_threshold hδ
  refine ⟨N₀, ?_⟩
  intro N hN A hA
  obtain ⟨hn, hsmall⟩ := h₀ N hN
  have hcard : A.card ≤ N := by simpa using A.card_le_univ
  have hfew : (((rsGraph N A).cliqueFinset 3).card : ℝ) ≤ δ * (Fintype.card (RSVertex N) : ℝ) ^ 3 := by
    rw [rsGraph_triangle_card hA, rsVertex_card]
    push_cast
    calc
      (N : ℝ) * A.card ≤ (N : ℝ) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hn.le
      _ ≤ δ * (N : ℝ) ^ 3 := hsmall
      _ ≤ δ * (6 * (N : ℝ)) ^ 3 := by gcongr; linarith
  obtain ⟨D, hfree, hD⟩ := remove _ (rsGraph N A) hfew
  have hl : (N : ℝ) * A.card ≤ D.card := by exact_mod_cast rsGraph_deleteEdges_lower_bound hA D hfree
  rw [rsVertex_card] at hD
  push_cast at hD
  apply le_of_mul_le_mul_left (a := (N : ℝ)) _ hn
  calc
    (N : ℝ) * A.card ≤ D.card := hl
    _ ≤ ε / 36 * (6 * (N : ℝ)) ^ 2 := hD
    _ = (N : ℝ) * (ε * N) := by ring

/-- Ajtai–Szemerédi corners theorem (two-sided `IsCornerFree`) for `Fin N × Fin N`,
conditional on `TriangleRemovalProperty`. -/
theorem triangleRemoval_implies_corners :
    TriangleRemovalProperty →
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S : Finset (Fin N × Fin N),
      IsCornerFree S → (S.card : ℝ) ≤ ε * (N : ℝ) ^ 2 := by
  intro removal ε hε
  obtain ⟨δ, hδ, remove⟩ := removal (ε / 16) (by positivity)
  obtain ⟨N₀, h₀⟩ := quadratic_threshold hδ
  refine ⟨N₀, ?_⟩
  intro N hN S hS
  obtain ⟨hn, hsmall⟩ := h₀ N hN
  have hcard : S.card ≤ N ^ 2 := by simpa [sq] using S.card_le_univ
  have hfew : (((cornerGraph N S).cliqueFinset 3).card : ℝ) ≤ δ * (Fintype.card (CornerVertex N) : ℝ) ^ 3 := by
    rw [cornerGraph_triangle_card hS, cornerVertex_card]
    push_cast
    calc
      (S.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hcard
      _ ≤ δ * (N : ℝ) ^ 3 := hsmall
      _ ≤ δ * (4 * (N : ℝ)) ^ 3 := by gcongr; linarith
  obtain ⟨D, hfree, hD⟩ := remove _ (cornerGraph N S) hfew
  have hl : (S.card : ℝ) ≤ D.card := by exact_mod_cast cornerGraph_deleteEdges_lower_bound hS D hfree
  rw [cornerVertex_card] at hD
  push_cast at hD
  calc
    (S.card : ℝ) ≤ D.card := hl
    _ ≤ ε / 16 * (4 * (N : ℝ)) ^ 2 := hD
    _ = ε * (N : ℝ) ^ 2 := by ring

end RothTriangleRemovalCore
