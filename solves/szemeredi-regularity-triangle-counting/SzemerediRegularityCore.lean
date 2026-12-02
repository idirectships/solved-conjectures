import Mathlib

/-!
# Szemerédi Regularity Core

Core quantitative machinery for Szemerédi's regularity method and the triangle counting lemma:

- **Edge density & variance identities**: ordered-pair `edgeCount`, `mass`, `edgeDensity`
  (`0 ≤ edgeDensity G A B ≤ 1`), the parallel-axis identity (`moment_shift`), and the
  pair-level variance identity (`pair_variance_identity`).
- **Partition energy**: `VertexPartition`, `partitionEnergy` (`0 ≤ q(P) ≤ 1`), exact refinement
  variance decomposition (`partition_variance_identity`), and monotonicity (`partitionEnergy_mono`).
- **Energy increment & step bound**: `IsRegularPair`, pair-level `ε⁴` defect increment
  (`witness_defect_increment`), global `ε⁵` energy increment (`global_energy_increment`), and
  the `1 / ε⁵` iteration bound (`refinement_step_bound`).
- **Regularity consequences**: monotonicity (`regular_mono`), slicing (`slicing`), typical
  degree (`typical_degree`), and the triangle counting lower bound (`triangle_counting`).

## Scope

This file formalizes the quantitative regularity toolkit, **not** the full Szemerédi Regularity
Lemma. In particular, it does not prove existence of an `ε`-regular partition, construct an
equitable partition or exceptional class, build a common refinement `Q` from irregular-pair
witnesses (which are taken as hypotheses in `global_energy_increment`), or derive tower-type
bounds on the number of parts.

## Conventions

- `edgeCount G A B` and `mass A B` count ordered pairs in `A ×ˢ B`; `A` and `B` need not be
  disjoint (and similarly `A`, `B`, `C` need not be disjoint in `triangleCount`).
- Division by zero follows Lean's `x / 0 = 0` convention on `ℝ` (so empty pairs have density `0`).
- `IsRegularPair` uses non-strict inequalities `ε * |A| ≤ |a|`, `ε * |B| ≤ |b|`, and
  `|d(a, b) - d(A, B)| ≤ ε`.
- `partitionEnergy` sums over all ordered part pairs `(A, B) ∈ P.parts ×ˢ P.parts`, including
  diagonal pairs `A = B`. Parts of a `VertexPartition` are required to be nonempty.
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
namespace SzemerediRegularityCore
open Finset SimpleGraph

variable {V : Type*}

/-- Ordered edges from the first set to the second. -/
def edgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℕ :=
  ((A ×ˢ B).filter (fun p ↦ G.Adj p.1 p.2)).card

/-- The number of ordered vertex pairs, as a real weight. -/
def mass (A B : Finset V) : ℝ := (A.card : ℝ) * B.card

/-- Ordered-pair edge density `e(A, B) / (|A| |B|)`, defaulting to `0` when `mass A B = 0`. -/
noncomputable def edgeDensity (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : ℝ :=
  (edgeCount G A B : ℝ) / mass A B

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_le (A B : Finset V) : edgeCount G A B ≤ A.card * B.card := by
  simpa [edgeCount] using card_le_card (filter_subset (fun p : V × V ↦ G.Adj p.1 p.2) (A ×ˢ B))

theorem mass_nonneg (A B : Finset V) : 0 ≤ mass A B := by unfold mass; positivity

theorem edgeDensity_nonneg (A B : Finset V) : 0 ≤ edgeDensity G A B :=
  div_nonneg (Nat.cast_nonneg _) (mass_nonneg A B)

theorem edgeDensity_le_one (A B : Finset V) : edgeDensity G A B ≤ 1 := by
  apply div_le_one_of_le₀ _ (mass_nonneg A B)
  unfold mass
  exact_mod_cast count_le G A B

private theorem mass_density (A B : Finset V) :
    mass A B * edgeDensity G A B = edgeCount G A B := by
  have h : (edgeCount G A B : ℝ) ≤ mass A B := by
    unfold mass
    exact_mod_cast count_le G A B
  by_cases hz : mass A B = 0
  · simpa [hz] using (le_antisymm (hz ▸ h) (Nat.cast_nonneg _)).symm
  · unfold edgeDensity
    field_simp

/-- A disjoint family with union exactly the indicated set. Empty cells are allowed. -/
structure DisjointCover {T : Type*} [DecidableEq T] (s : Finset (Finset T))
    (A : Finset T) : Prop where
  disjoint : (s : Set (Finset T)).PairwiseDisjoint id
  covers : s.biUnion id = A

private theorem regroup [DecidableEq V] {T U R : Type*} [DecidableEq T] [DecidableEq U] [AddCommMonoid R]
    {s t : Finset V} {X : Finset T} {Y : Finset U} {f : T → Finset V} {g : U → Finset V}
    (hf : (X : Set T).PairwiseDisjoint f) (hg : (Y : Set U).PairwiseDisjoint g)
    (hs : X.biUnion f = s) (ht : Y.biUnion g = t) (F : V → V → R) :
    (∑ i ∈ X, ∑ j ∈ Y, ∑ a ∈ f i, ∑ b ∈ g j, F a b) = ∑ a ∈ s, ∑ b ∈ t, F a b := by
  rw [← hs, ← ht, sum_biUnion hf]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp only [sum_biUnion hg]

private theorem sum_mass [DecidableEq V] {X Y : Finset (Finset V)} {A B : Finset V}
    (hX : DisjointCover X A) (hY : DisjointCover Y B) :
    (∑ a ∈ X, ∑ b ∈ Y, mass a b) = mass A B := by
  simpa [mass, mul_comm] using
    regroup hX.disjoint hY.disjoint hX.covers hY.covers (fun _ _ ↦ (1 : ℝ))

private theorem count_sum (A B : Finset V) :
    edgeCount G A B = ∑ a ∈ A, ∑ b ∈ B, if G.Adj a b then 1 else 0 := by
  unfold edgeCount
  rw [card_filter, sum_product]

private theorem sum_count [DecidableEq V] {X Y : Finset (Finset V)} {A B : Finset V}
    (hX : DisjointCover X A) (hY : DisjointCover Y B) :
    (∑ a ∈ X, ∑ b ∈ Y, edgeCount G a b) = edgeCount G A B := by
  simpa only [count_sum, id_eq] using
    regroup hX.disjoint hY.disjoint hX.covers hY.covers
      (fun a b ↦ if G.Adj a b then (1 : ℕ) else 0)

/-- Unnormalized second moment about an arbitrary center. -/
noncomputable def moment (X Y : Finset (Finset V)) (c : ℝ) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Y, mass a b * (edgeDensity G a b - c)^2

private theorem moment_nonneg (X Y : Finset (Finset V)) (c : ℝ) : 0 ≤ moment G X Y c :=
  sum_nonneg fun a _ ↦ sum_nonneg fun b _ ↦ mul_nonneg (mass_nonneg a b) (sq_nonneg _)

/-- Changing the center of the second moment costs the squared displacement of the mean. -/
theorem moment_shift [DecidableEq V] {X Y : Finset (Finset V)} {A B : Finset V}
    (hX : DisjointCover X A) (hY : DisjointCover Y B) (c : ℝ) :
    moment G X Y c = moment G X Y (edgeDensity G A B) +
      mass A B * (edgeDensity G A B - c)^2 := by
  let d := edgeDensity G A B
  have first : (∑ a ∈ X, ∑ b ∈ Y, mass a b * edgeDensity G a b) = mass A B * d := by
    simp only [d, mass_density]
    exact_mod_cast sum_count G hX hY
  have expand (a b : Finset V) :
      mass a b * (edgeDensity G a b - c)^2 =
        mass a b * (edgeDensity G a b - d)^2 +
        (mass a b * edgeDensity G a b) * (2 * (d - c)) +
        mass a b * (c^2 - d^2) := by ring
  unfold moment
  conv_lhs => simp only [expand, sum_add_distrib, ← sum_mul, first, sum_mass hX hY]
  change _ = _ + mass A B * (d - c)^2
  ring

/-- Mean squared edge density across a pair of covers `X`, `Y` weighted by `mass a b / mass A B`. -/
noncomputable def pairRefinementEnergy (A B : Finset V) (X Y : Finset (Finset V)) : ℝ :=
  ∑ a ∈ X, ∑ b ∈ Y, (mass a b / mass A B) * edgeDensity G a b ^ 2

private theorem normalize_moment (X Y : Finset (Finset V)) (c D : ℝ) :
    moment G X Y c / D =
      ∑ a ∈ X, ∑ b ∈ Y, (mass a b / D) * (edgeDensity G a b - c)^2 := by
  simp only [moment, sum_div, div_mul_eq_mul_div]

/-- Refining a pair `(A, B)` increases squared density by the weighted variance of subpair densities. -/
theorem pair_variance_identity [DecidableEq V] {X Y : Finset (Finset V)} {A B : Finset V}
    (hX : DisjointCover X A) (hY : DisjointCover Y B) :
    pairRefinementEnergy G A B X Y - edgeDensity G A B ^ 2 =
      ∑ a ∈ X, ∑ b ∈ Y, (mass a b / mass A B) *
        (edgeDensity G a b - edgeDensity G A B)^2 := by
  have h := congrArg (· / mass A B) (moment_shift G hX hY 0)
  rw [add_div] at h
  simp only [normalize_moment, sub_zero] at h
  by_cases hz : mass A B = 0
  · simp [pairRefinementEnergy, edgeDensity, hz]
  · rw [mul_div_cancel_left₀ _ hz] at h
    unfold pairRefinementEnergy
    linarith

/-- A partition of the finite vertex type `V` into pairwise disjoint nonempty parts. -/
structure VertexPartition (V : Type*) [Fintype V] [DecidableEq V] where
  parts : Finset (Finset V)
  cover : DisjointCover parts univ
  nonempty_parts : ∀ A ∈ parts, A.Nonempty

section Partitions
variable [Fintype V] [DecidableEq V]

/-- Mean-square edge density (index) of a vertex partition, summed over all ordered part pairs
(including diagonal pairs `A = B`). -/
noncomputable def partitionEnergy (P : VertexPartition V) : ℝ :=
  ∑ A ∈ P.parts, ∑ B ∈ P.parts,
    (mass A B / (Fintype.card V : ℝ)^2) * edgeDensity G A B ^ 2

theorem partitionEnergy_nonneg (P : VertexPartition V) : 0 ≤ partitionEnergy G P :=
  sum_nonneg fun A _ ↦ sum_nonneg fun B _ ↦
    mul_nonneg (div_nonneg (mass_nonneg A B) (sq_nonneg _)) (sq_nonneg _)

theorem partitionEnergy_le_one (P : VertexPartition V) : partitionEnergy G P ≤ 1 := by
  let D := (Fintype.card V : ℝ)^2
  calc
    partitionEnergy G P ≤ ∑ A ∈ P.parts, ∑ B ∈ P.parts, mass A B / D := by
      apply sum_le_sum fun A _ ↦ sum_le_sum fun B _ ↦ ?_
      apply mul_le_of_le_one_right (div_nonneg (mass_nonneg A B) (sq_nonneg _))
      exact pow_le_one₀ (edgeDensity_nonneg G A B) (edgeDensity_le_one G A B)
    _ = D / D := by
      simp only [← sum_div]
      rw [sum_mass P.cover P.cover]
      simp [mass, D, sq]
    _ ≤ 1 := div_self_le_one _

/-- Partition `Q` refines `P` if every part of `Q` is contained in some part of `P`. -/
def Refines (Q P : VertexPartition V) : Prop := ∀ a ∈ Q.parts, ∃ A ∈ P.parts, a ⊆ A

/-- The parts of `Q` contained in `A`. -/
def children (Q : VertexPartition V) (A : Finset V) : Finset (Finset V) :=
  Q.parts.filter (· ⊆ A)

private theorem parent_unique (P : VertexPartition V) {A B : Finset V}
    (hA : A ∈ P.parts) (hB : B ∈ P.parts) {x : V} (ha : x ∈ A) (hb : x ∈ B) : A = B := by
  by_contra hn
  exact Finset.disjoint_left.mp (P.cover.disjoint hA hB hn) ha hb

private theorem part_at (P : VertexPartition V) (x : V) : ∃ a ∈ P.parts, x ∈ a := by
  have hx : x ∈ P.parts.biUnion id := P.cover.covers ▸ mem_univ x
  exact mem_biUnion.mp hx

theorem children_cover {P Q : VertexPartition V} (h : Refines Q P) {A : Finset V}
    (hA : A ∈ P.parts) : DisjointCover (children Q A) A := by
  constructor
  · intro a ha b hb hn
    exact Q.cover.disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 hn
  · ext x
    constructor
    · intro hx
      obtain ⟨a, ha, hxa⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp ha).2 hxa
    · intro hx
      obtain ⟨a, ha, hxa⟩ := part_at Q x
      obtain ⟨B, hB, hab⟩ := h a ha
      have eq := parent_unique P hB hA (hab hxa) hx
      exact mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨ha, eq ▸ hab⟩, hxa⟩

private theorem grouped_children {P Q : VertexPartition V} (h : Refines Q P) :
    (P.parts : Set (Finset V)).PairwiseDisjoint (children Q) ∧
      P.parts.biUnion (children Q) = Q.parts := by
  constructor
  · intro A hA B hB hn
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨haQ, haA⟩ := mem_filter.mp ha
    obtain ⟨x, hx⟩ := Q.nonempty_parts a haQ
    exact hn (parent_unique P hA hB (haA hx) ((mem_filter.mp hb).2 hx))
  · ext a
    constructor
    · intro ha
      obtain ⟨A, _, hmem⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hmem).1
    · intro ha
      obtain ⟨A, hA, hsub⟩ := h a ha
      exact mem_biUnion.mpr ⟨A, hA, mem_filter.mpr ⟨ha, hsub⟩⟩

/-- Contribution to global variance from the children of a single ordered parent pair. -/
noncomputable def refinementVariance (Q : VertexPartition V) (A B : Finset V) : ℝ :=
  moment G (children Q A) (children Q B) (edgeDensity G A B) / (Fintype.card V : ℝ)^2

/-- Exact energy gain of a refinement `Q` of `P` as the sum of parent-pair refinement variances. -/
theorem partition_variance_identity {P Q : VertexPartition V} (h : Refines Q P) :
    partitionEnergy G Q - partitionEnergy G P =
      ∑ A ∈ P.parts, ∑ B ∈ P.parts, refinementVariance G Q A B := by
  obtain ⟨hd, hu⟩ := grouped_children h
  unfold partitionEnergy
  rw [← regroup hd hd hu hu]
  simp only [← sum_sub_distrib]
  apply sum_congr rfl
  intro A hA
  apply sum_congr rfl
  intro B hB
  have shift := moment_shift G (children_cover h hA) (children_cover h hB) 0
  have eq := congrArg (· / (Fintype.card V : ℝ)^2) shift
  rw [add_div] at eq
  rw [normalize_moment] at eq
  simp only [sub_zero, ← div_mul_eq_mul_div] at eq
  exact sub_eq_of_eq_add eq

theorem refinementVariance_nonneg (Q : VertexPartition V) (A B : Finset V) :
    0 ≤ refinementVariance G Q A B := div_nonneg (moment_nonneg G ..) (sq_nonneg _)

/-- Partition energy is monotone under refinement. -/
theorem partitionEnergy_mono {P Q : VertexPartition V} (h : Refines Q P) :
    partitionEnergy G P ≤ partitionEnergy G Q := by
  apply sub_nonneg.mp
  rw [partition_variance_identity G h]
  exact sum_nonneg fun A _ ↦ sum_nonneg fun B _ ↦ refinementVariance_nonneg G Q A B

end Partitions

/-- Regularity tested on all subpairs above the two relative size thresholds. -/
def IsRegularPair (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ a ⊆ A, ∀ b ⊆ B, ε * A.card ≤ a.card → ε * B.card ≤ b.card →
    |edgeDensity G a b - edgeDensity G A B| ≤ ε

/-- Splitting at a subset retains both sides, including a possible empty side. -/
def witnessSplit [DecidableEq V] (A a : Finset V) : Finset (Finset V) := {a, A \ a}

theorem witnessSplit_cover [DecidableEq V] {A a : Finset V} (ha : a ⊆ A) :
    DisjointCover (witnessSplit A a) A := by
  classical
  constructor
  · intro x hx y hy hne
    simp only [witnessSplit, coe_insert, coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact disjoint_sdiff
    · exact disjoint_sdiff.symm
    · exact (hne rfl).elim
  · simp [witnessSplit, union_sdiff_of_subset ha]

private theorem defect_mass {A B a b : Finset V} {ε : ℝ} (he : 0 ≤ ε)
    (ha : ε * A.card ≤ a.card) (hb : ε * B.card ≤ b.card)
    (hd : ε ≤ |edgeDensity G a b - edgeDensity G A B|) :
    mass A B * ε^4 ≤ mass a b * (edgeDensity G a b - edgeDensity G A B)^2 := by
  have hm := mul_le_mul ha hb (by positivity) (by positivity)
  have hs := pow_le_pow_left₀ he hd 2
  rw [sq_abs] at hs
  calc
    mass A B * ε^4 = ((ε * A.card) * (ε * B.card)) * ε^2 := by unfold mass; ring
    _ ≤ _ := mul_le_mul hm hs (sq_nonneg _) (mass_nonneg a b)

/-- A witness `(a, b)` of `ε`-irregularity yields at least an `ε⁴` pair-energy increment upon
splitting `(A, B)` along `(a, b)`. Nonemptiness of `A` and `B` ensures `mass A B > 0`. -/
theorem witness_defect_increment [DecidableEq V] {A B a b : Finset V} {ε : ℝ}
    (he : 0 ≤ ε) (hA : A.Nonempty) (hB : B.Nonempty) (ha : a ⊆ A) (hb : b ⊆ B)
    (hsa : ε * A.card ≤ a.card) (hsb : ε * B.card ≤ b.card)
    (hd : ε ≤ |edgeDensity G a b - edgeDensity G A B|) :
    ε^4 ≤ pairRefinementEnergy G A B (witnessSplit A a) (witnessSplit B b) -
      edgeDensity G A B ^ 2 := by
  rw [pair_variance_identity G (witnessSplit_cover ha) (witnessSplit_cover hb),
    ← normalize_moment]
  have hp : 0 < mass A B := mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  apply (le_div_iff₀ hp).mpr
  rw [mul_comm]
  refine (defect_mass G he hsa hsb hd).trans ?_
  let term := fun x y ↦ mass x y * (edgeDensity G x y - edgeDensity G A B)^2
  have hn (x y) : 0 ≤ term x y := mul_nonneg (mass_nonneg x y) (sq_nonneg _)
  have hm {s t : Finset V} : t ∈ witnessSplit s t := mem_insert_self ..
  calc
    term a b ≤ ∑ y ∈ witnessSplit B b, term a y := single_le_sum (fun y _ ↦ hn a y) hm
    _ ≤ _ := single_le_sum (fun x _ ↦ sum_nonneg fun y _ ↦ hn x y) hm

section Increment
variable [Fintype V] [DecidableEq V]

/-- A union of whole cells of the finer partition. -/
def IsUnionOfParts (Q : VertexPartition V) (a : Finset V) : Prop :=
  ∃ S ⊆ Q.parts, S.biUnion id = a

private theorem witness_family {Q : VertexPartition V} {a A : Finset V}
    (hu : IsUnionOfParts Q a) (ha : a ⊆ A) :
    ∃ S ⊆ children Q A, DisjointCover S a := by
  obtain ⟨S, hS, hU⟩ := hu
  refine ⟨S, ?_, ⟨fun _ hx _ hy hn ↦ Q.cover.disjoint (hS hx) (hS hy) hn, hU⟩⟩
  intro x hx
  apply mem_filter.mpr
  refine ⟨hS hx, fun v hv ↦ ha ?_⟩
  rw [← hU]
  exact mem_biUnion.mpr ⟨x, hx, hv⟩

private theorem witness_variance {Q : VertexPartition V} {A B a b : Finset V} {ε : ℝ}
    (he : 0 ≤ ε) (ha : a ⊆ A) (hb : b ⊆ B)
    (hua : IsUnionOfParts Q a) (hub : IsUnionOfParts Q b)
    (hsa : ε * A.card ≤ a.card) (hsb : ε * B.card ≤ b.card)
    (hd : ε ≤ |edgeDensity G a b - edgeDensity G A B|) :
    mass A B / (Fintype.card V : ℝ)^2 * ε^4 ≤ refinementVariance G Q A B := by
  obtain ⟨S, hs, hS⟩ := witness_family hua ha
  obtain ⟨T, ht, hT⟩ := witness_family hub hb
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  refine (defect_mass G he hsa hsb hd).trans ?_
  let c := edgeDensity G A B
  calc
    mass a b * (edgeDensity G a b - c)^2 ≤ moment G S T c := by
      rw [moment_shift G hS hT c]
      exact le_add_of_nonneg_left (moment_nonneg G ..)
    _ ≤ moment G (children Q A) (children Q B) c := by
      unfold moment
      rw [← sum_product' S T, ← sum_product' (children Q A) (children Q B)]
      apply sum_le_sum_of_subset_of_nonneg (product_subset_product hs ht)
      exact fun p _ _ ↦ mul_nonneg (mass_nonneg p.1 p.2) (sq_nonneg _)

/-- Summing the witness contributions over ordered pairs gives the fifth power increment. -/
theorem global_energy_increment {P Q : VertexPartition V} (h : Refines Q P)
    {I : Finset (Finset V × Finset V)} (hI : I ⊆ P.parts ×ˢ P.parts) {ε : ℝ} (he : 0 ≤ ε)
    (weight : ε ≤ ∑ p ∈ I, mass p.1 p.2 / (Fintype.card V : ℝ)^2)
    (witnesses : ∀ p ∈ I, ∃ a ⊆ p.1, ∃ b ⊆ p.2,
      IsUnionOfParts Q a ∧ IsUnionOfParts Q b ∧
      ε * p.1.card ≤ a.card ∧ ε * p.2.card ≤ b.card ∧
      ε ≤ |edgeDensity G a b - edgeDensity G p.1 p.2|) :
    partitionEnergy G P + ε^5 ≤ partitionEnergy G Q := by
  suffices hh : ε^5 ≤ partitionEnergy G Q - partitionEnergy G P by linarith
  rw [partition_variance_identity G h, ← sum_product' P.parts P.parts]
  calc
    ε^5 = ε * ε^4 := by ring
    _ ≤ (∑ p ∈ I, mass p.1 p.2 / (Fintype.card V : ℝ)^2) * ε^4 :=
      mul_le_mul_of_nonneg_right weight (by positivity)
    _ ≤ ∑ p ∈ I, refinementVariance G Q p.1 p.2 := by
      rw [sum_mul]
      apply sum_le_sum
      intro p hp
      obtain ⟨a, ha, b, hb, hua, hub, hsa, hsb, hd⟩ := witnesses p hp
      exact witness_variance G he ha hb hua hub hsa hsb hd
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hI fun p _ _ ↦ refinementVariance_nonneg G Q p.1 p.2

/-- Any chain of `k` steps increasing `partitionEnergy` by at least `ε⁵` satisfies
`k * ε⁵ ≤ 1` (and hence `k ≤ ⌈1 / ε⁵⌉₊`). No `Refines` hypothesis is required. -/
theorem refinement_step_bound {k : ℕ} (P : Fin (k + 1) → VertexPartition V) {ε : ℝ}
    (he : 0 < ε) (step : ∀ i : Fin k,
      partitionEnergy G (P i.castSucc) + ε^5 ≤ partitionEnergy G (P i.succ)) :
    (k : ℝ) * ε^5 ≤ 1 ∧ k ≤ ⌈1 / ε^5⌉₊ := by
  have bound (i : Fin (k + 1)) : (i.val : ℝ) * ε^5 ≤ partitionEnergy G (P i) := by
    induction i using Fin.induction with
    | zero => simpa using partitionEnergy_nonneg G (P 0)
    | succ i ih =>
      simpa [Nat.cast_add, add_mul] using (add_le_add ih (le_refl (ε^5))).trans (step i)
  have hk := (bound (Fin.last k)).trans (partitionEnergy_le_one G _)
  change (k : ℝ) * ε^5 ≤ 1 at hk
  refine ⟨hk, ?_⟩
  exact_mod_cast ((le_div_iff₀ (pow_pos he 5)).mpr hk).trans (Nat.le_ceil _)

end Increment

theorem regular_mono {A B : Finset V} {ε δ : ℝ} (h : IsRegularPair G ε A B) (hle : ε ≤ δ) :
    IsRegularPair G δ A B := by
  intro a ha b hb hsa hsb
  exact (h a ha b hb ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hsa)
    ((mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)).trans hsb)).trans hle

/-- Slicing lemma: large subsets of an `ε`-regular pair have density within `ε` and remain
`max (ε / α) (2 * ε)`-regular (and hence `(2 * ε / α)`-regular for `α ≤ 1`). -/
theorem slicing {A B a b : Finset V} {ε α : ℝ} (h : IsRegularPair G ε A B)
    (hα : 0 < α) (heα : ε ≤ α) (hα1 : α ≤ 1) (ha : a ⊆ A) (hb : b ⊆ B)
    (hsa : α * A.card ≤ a.card) (hsb : α * B.card ≤ b.card) :
    |edgeDensity G a b - edgeDensity G A B| ≤ ε ∧
      IsRegularPair G (max (ε / α) (2 * ε)) a b ∧ IsRegularPair G (2 * ε / α) a b := by
  have close := h a ha b hb ((mul_le_mul_of_nonneg_right heα (Nat.cast_nonneg _)).trans hsa)
    ((mul_le_mul_of_nonneg_right heα (Nat.cast_nonneg _)).trans hsb)
  have he := (abs_nonneg _).trans close
  let δ := max (ε / α) (2 * ε)
  have size (s t : Finset V) (hst : α * s.card ≤ t.card) : ε * s.card ≤ δ * t.card := by
    calc
      ε * s.card = (ε / α) * (α * s.card) := by field_simp
      _ ≤ δ * t.card := mul_le_mul (le_max_left ..) hst (by positivity)
        ((div_nonneg he hα.le).trans (le_max_left ..))
  have reg : IsRegularPair G δ a b := by
    intro x hx y hy hsx hsy
    have hxy := h x (hx.trans ha) y (hy.trans hb) ((size A a hsa).trans hsx)
      ((size B b hsb).trans hsy)
    have ht := abs_sub_le (edgeDensity G x y) (edgeDensity G A B) (edgeDensity G a b)
    rw [abs_sub_comm (edgeDensity G A B)] at ht
    exact ht.trans ((add_le_add hxy close).trans (by dsimp [δ]; linarith [le_max_right (ε / α) (2 * ε)]))
  refine ⟨close, reg, regular_mono G reg (max_le ?_ ?_)⟩
  · exact div_le_div_of_nonneg_right (by linarith) hα.le
  · apply (le_div_iff₀ hα).mpr
    exact mul_le_of_le_one_right (by positivity) hα1

/-- Neighbors of a vertex restricted to one side of a pair. -/
def neighborsIn (x : V) (B : Finset V) : Finset V := B.filter (G.Adj x)

/-- Vertices in `A` whose degree into `B` falls strictly below `(d(A, B) - ε) |B|`. -/
noncomputable def lowDegree (ε : ℝ) (A B : Finset V) : Finset V :=
  A.filter fun x ↦ ((neighborsIn G x B).card : ℝ) < (edgeDensity G A B - ε) * B.card

private theorem sum_degrees (A B : Finset V) :
    (∑ x ∈ A, ((neighborsIn G x B).card : ℝ)) = edgeCount G A B := by
  exact_mod_cast (show (∑ x ∈ A, (neighborsIn G x B).card) = edgeCount G A B by
    simp only [neighborsIn, card_filter, count_sum])

/-- In an `ε`-regular pair `(A, B)` with `0 < ε ≤ 1` and `A` nonempty, fewer than `ε |A|`
vertices in `A` have low degree into `B`. -/
theorem typical_degree {ε : ℝ} {A B : Finset V} (h : IsRegularPair G ε A B)
    (he : 0 < ε) (he1 : ε ≤ 1) (hA : A.Nonempty) :
    ((lowDegree G ε A B).card : ℝ) < ε * A.card := by
  let S := lowDegree G ε A B
  by_contra! hlarge
  change ε * A.card ≤ (S.card : ℝ) at hlarge
  have hp : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA.card_pos
  have hspos := (mul_pos he hp).trans_le hlarge
  have hs : S.Nonempty := card_pos.mp (Nat.cast_pos.mp hspos)
  have close := h S (filter_subset _ _) B Subset.rfl hlarge
    (mul_le_of_le_one_left (Nat.cast_nonneg _) he1)
  have lower : edgeDensity G A B - ε ≤ edgeDensity G S B := by
    linarith [(abs_le.mp close).1]
  have hl := mul_le_mul_of_nonneg_left lower (mass_nonneg S B)
  rw [mass_density] at hl
  have strict := sum_lt_sum_of_nonempty hs (g := fun _ ↦ (edgeDensity G A B - ε) * B.card)
    (f := fun x ↦ ((neighborsIn G x B).card : ℝ)) fun _ hx ↦ (mem_filter.mp hx).2
  rw [sum_degrees] at strict
  simp only [sum_const, nsmul_eq_mul] at strict
  unfold mass at hl
  linarith only [strict, hl]

/-- Ordered triangles, with one coordinate in each of the three sets. -/
def triangleCount (A B C : Finset V) : ℕ :=
  ((A ×ˢ (B ×ˢ C)).filter (fun t ↦
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2)).card

private theorem triangle_fibers (A B C : Finset V) :
    (triangleCount G A B C : ℝ) =
      ∑ x ∈ A, (edgeCount G (neighborsIn G x B) (neighborsIn G x C) : ℝ) := by
  suffices hn : triangleCount G A B C =
      ∑ x ∈ A, edgeCount G (neighborsIn G x B) (neighborsIn G x C) by exact_mod_cast hn
  simp only [triangleCount, card_filter, sum_product, count_sum, neighborsIn, sum_filter]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases hxy : G.Adj x y
  · simp only [hxy, true_and, ite_true]
    apply sum_congr rfl
    intro z _
    by_cases hxz : G.Adj x z <;> simp [hxz]
  · simp [hxy]

/-- Triangle counting lemma: three pairwise `ε`-regular sets with densities at least `2 ε`
span at least `(1 - 2 ε)(d(A, B) - ε)(d(B, C) - ε)(d(A, C) - ε) |A| |B| |C|` ordered triangles. -/
theorem triangle_counting [DecidableEq V] {A B C : Finset V} {ε : ℝ}
    (hAB : IsRegularPair G ε A B) (hBC : IsRegularPair G ε B C)
    (hAC : IsRegularPair G ε A C) (he : 0 < ε)
    (dAB : 2 * ε ≤ edgeDensity G A B) (dBC : 2 * ε ≤ edgeDensity G B C)
    (dAC : 2 * ε ≤ edgeDensity G A C) :
    (1 - 2 * ε) * (edgeDensity G A B - ε) * (edgeDensity G B C - ε) *
      (edgeDensity G A C - ε) * A.card * B.card * C.card ≤ (triangleCount G A B C : ℝ) := by
  classical
  obtain hA | hA := A.eq_empty_or_nonempty
  · subst A
    simp
  let badB := lowDegree G ε A B
  let badC := lowDegree G ε A C
  let good := A \ (badB ∪ badC)
  have he1 : ε ≤ 1 := by linarith [edgeDensity_le_one G A B]
  have hgood : (1 - 2 * ε) * A.card ≤ good.card := by
    have hb := typical_degree G hAB he he1 hA
    have hc := typical_degree G hAC he he1 hA
    change (badB.card : ℝ) < _ at hb
    change (badC.card : ℝ) < _ at hc
    have hsub : badB ∪ badC ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
    have hcard : good.card + (badB ∪ badC).card = A.card := by
      rw [show good = A \ (badB ∪ badC) from rfl, card_sdiff_of_subset hsub]
      exact Nat.sub_add_cancel (card_le_card hsub)
    have eq : (good.card : ℝ) + (badB ∪ badC).card = A.card := by exact_mod_cast hcard
    have le : ((badB ∪ badC).card : ℝ) ≤ badB.card + badC.card := by
      exact_mod_cast card_union_le badB badC
    linarith
  let L := (edgeDensity G B C - ε) *
    (((edgeDensity G A B - ε) * B.card) * ((edgeDensity G A C - ε) * C.card))
  have ab : 0 ≤ edgeDensity G A B - ε := by linarith
  have ac : 0 ≤ edgeDensity G A C - ε := by linarith
  have bc : 0 ≤ edgeDensity G B C - ε := by linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have local_bound (x : V) (hx : x ∈ good) :
      L ≤ edgeCount G (neighborsIn G x B) (neighborsIn G x C) := by
    obtain ⟨hxA, hxU⟩ := mem_sdiff.mp hx
    have lower (D : Finset V) (hn : x ∉ lowDegree G ε A D) :
        (edgeDensity G A D - ε) * D.card ≤ (neighborsIn G x D).card := by
      exact le_of_not_gt fun hl ↦ hn (mem_filter.mpr ⟨hxA, hl⟩)
    have hb := lower B (fun hm ↦ hxU (mem_union_left _ hm))
    have hc := lower C (fun hm ↦ hxU (mem_union_right _ hm))
    have close := hBC (neighborsIn G x B) (filter_subset _ _)
      (neighborsIn G x C) (filter_subset _ _)
      ((mul_le_mul_of_nonneg_right (by linarith : ε ≤ edgeDensity G A B - ε)
        (Nat.cast_nonneg _)).trans hb)
      ((mul_le_mul_of_nonneg_right (by linarith : ε ≤ edgeDensity G A C - ε)
        (Nat.cast_nonneg _)).trans hc)
    have hd : edgeDensity G B C - ε ≤ edgeDensity G (neighborsIn G x B) (neighborsIn G x C) := by
      linarith [(abs_le.mp close).1]
    rw [← mass_density, mul_comm]
    exact mul_le_mul hd (mul_le_mul hb hc (by positivity) (Nat.cast_nonneg _))
      (by positivity) (edgeDensity_nonneg G ..)
  calc
    _ = ((1 - 2 * ε) * A.card) * L := by dsimp [L]; ring
    _ ≤ (good.card : ℝ) * L := mul_le_mul_of_nonneg_right hgood hL
    _ = ∑ _x ∈ good, L := by simp
    _ ≤ ∑ x ∈ good, (edgeCount G (neighborsIn G x B) (neighborsIn G x C) : ℝ) :=
      sum_le_sum local_bound
    _ ≤ ∑ x ∈ A, (edgeCount G (neighborsIn G x B) (neighborsIn G x C) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ ↦ Nat.cast_nonneg _)
    _ = _ := (triangle_fibers G A B C).symm

end SzemerediRegularityCore
