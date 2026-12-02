import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Farkas' Lemma, Linear Programming Duality, and von Neumann's Minimax Theorem

This module provides a self-contained formalization over real matrices `A : Matrix (Fin m) (Fin n) ℝ`
(with general finite-index cone helpers) along the classical proof route:
conic Carathéodory → closedness of finitely generated cones → geometric Hahn–Banach →
Farkas' lemma (equality and inequality forms) → Gordan's and Ville's theorems of the alternative
and LP strong duality → von Neumann's 1928 minimax theorem and zero-sum Nash equilibrium.

## Main results
- `conic_caratheodory` and `isClosed_finitelyGeneratedCone`: every element of a finitely generated
  cone has a linearly independent support representation, and the cone is closed.
- `farkas_lemma` and `farkas_lemma_le`: Farkas' lemma in equality (`A x = b, x ≥ 0`) and
  inequality (`A x ≤ b, x ≥ 0`) forms.
- `gordan_alternative`, `gordan_alternative_nonzero`, `ville_alternative`, and
  `ville_transpose_alternative`: Gordan's and Ville's theorems of the alternative.
- `lp_weak_duality` and `lp_strong_duality`: weak and strong linear programming duality for
  `max c · x` subject to `A x ≤ b, x ≥ 0` and dual `min b · y` subject to `Aᵀ y ≥ c, y ≥ 0`.
- `von_neumann_minimax`, `game_value_unique`, and `zero_sum_nash_equilibrium`: existence and
  uniqueness of the value and mixed-strategy saddle point of a finite two-player zero-sum game.

## Relation to Mathlib
Mathlib already contains abstract geometric cone separation (`ProperCone.hyperplane_separation`
and `ProperCone.hyperplane_separation_point` in `Mathlib.Analysis.Convex.Cone.Dual`, plus
inner-product variants in `InnerDual`) and Sion's minimax theorem (`Sion.exists_isSaddlePointOn`
in `Mathlib.Topology.Sion`, of which von Neumann's theorem is a special case). This module
contributes a self-contained matrix-form packaging together with the Gordan, Ville, and
finite-dimensional LP-duality corollaries.

The `[NeZero ...]` hypotheses on `gordan_alternative`, `gordan_alternative_nonzero`,
`ville_alternative`, and `ville_transpose_alternative` are retained for uniform nonempty-simplex
statements (some edge cases hold with fewer `NeZero` assumptions).

## References
- J. von Neumann, *Zur Theorie der Gesellschaftsspiele*, Math. Ann. 100 (1928), 295–320.
- J. Ville, *Sur la théorie générale des jeux où intervient l'habileté des joueurs*, 1938.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986.
-/

namespace FarkasMinimaxCore
noncomputable section

open Finset Matrix

variable {I J : Type} [Fintype I] [Fintype J] {m n : ℕ}

/-- The finitely generated convex cone `{A *ᵥ x | x ≥ 0}` spanned by the columns of `A`. -/
def finitelyGeneratedCone (A : Matrix I J ℝ) : Set (I → ℝ) :=
  {b | ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b}

omit [Fintype I] in
/-- A finitely generated cone is convex. -/
theorem convex_finitelyGeneratedCone (A : Matrix I J ℝ) :
    Convex ℝ (finitelyGeneratedCone A) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb _
  refine ⟨a • x + b • y, fun j => add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j)), ?_⟩
  rw [mulVec_add, mulVec_smul, mulVec_smul]

/-- Finite support of `x : J → ℝ` as a `Finset J` (unlike `Function.support`, which returns a `Set`). -/
def support (x : J → ℝ) : Finset J := univ.filter fun j => x j ≠ 0

private def extend (s : Finset J) (x : s → ℝ) (j : J) : ℝ := by
  classical
  exact if h : j ∈ s then x ⟨j, h⟩ else 0

omit [Fintype I] in
private lemma mul_extend (A : Matrix I J ℝ) (s : Finset J) (x : s → ℝ) :
    A *ᵥ extend s x = ∑ j : s, x j • A.col j := by
  classical
  ext i
  change (∑ j, A i j * extend s x j) = _
  rw [← sum_subset (subset_univ s) (fun j _ hj => by simp [extend, hj]),
    sum_subtype s (p := fun j => j ∈ s) (F := inferInstanceAs (Fintype ↥s)) (fun _ => Iff.rfl), Finset.sum_apply]
  simp [extend, Matrix.col, mul_comm]

omit [Fintype I] in
private lemma positive_relation {K : Type} [Fintype K] (v : K → I → ℝ)
    (h : ¬ LinearIndependent ℝ v) :
    ∃ c : K → ℝ, (∑ j, c j • v j) = 0 ∧ ∃ j, 0 < c j := by
  classical
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c, hc, j, hj⟩ := h
  rcases lt_or_gt_of_ne hj with hl | hg
  · exact ⟨-c, by simpa [neg_smul, sum_neg_distrib] using congrArg Neg.neg hc, j, neg_pos.mpr hl⟩
  · exact ⟨c, hc, j, hg⟩

omit [Fintype I] in
/-- Conic Carathéodory theorem: every point in `finitelyGeneratedCone A` is a nonnegative
combination of linearly independent columns of `A`. -/
theorem conic_caratheodory (A : Matrix I J ℝ) {b : I → ℝ}
    (hb : b ∈ finitelyGeneratedCone A) :
    ∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b ∧
      LinearIndependent ℝ (fun j : support x => A.col j) := by
  classical
  obtain ⟨x, hx, hAx⟩ := hb
  suffices red : ∀ k (w : J → ℝ), (support w).card = k → (∀ j, 0 ≤ w j) →
      A *ᵥ w = b → ∃ z : J → ℝ, (∀ j, 0 ≤ z j) ∧ A *ᵥ z = b ∧
        LinearIndependent ℝ (fun j : support z => A.col j) from red _ x rfl hx hAx
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro w hk hw hAw
    by_cases hi : LinearIndependent ℝ (fun j : support w => A.col j)
    · exact ⟨w, hw, hAw, hi⟩
    obtain ⟨c, hc, p, hp⟩ := positive_relation _ hi
    let P := univ.filter fun j : support w => 0 < c j
    obtain ⟨q, hq, hmin⟩ := P.exists_min_image (fun j => w j / c j)
      ⟨p, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
    have hpos : 0 < c q := (mem_filter.mp hq).2
    let t := w q / c q
    have ht : 0 ≤ t := div_nonneg (hw _) hpos.le
    let z := w - t • extend (support w) c
    have hz (j : J) : 0 ≤ z j := by
      by_cases hj : j ∈ support w
      · let a : support w := ⟨j, hj⟩
        change 0 ≤ w j - t * extend _ c j
        simp only [extend, dite_eq_left hj]
        apply sub_nonneg.mpr
        by_cases ha : 0 < c a
        · exact (le_div_iff₀ ha).mp (hmin a (mem_filter.mpr ⟨mem_univ _, ha⟩))
        · exact (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt ha)).trans (hw j)
      · simpa [z, extend, hj] using hw j
    have hAz : A *ᵥ z = b := by
      change A *ᵥ (w - t • extend (support w) c) = b
      rw [mulVec_sub, mulVec_smul, mul_extend, hc, smul_zero, sub_zero, hAw]
    have hsub : support z ⊆ support w := by
      intro j hj
      by_contra hn
      have hwj : w j = 0 := by simpa [support] using hn
      have hzj : z j = 0 := by simp [z, extend, hn, hwj]
      exact (mem_filter.mp hj).2 hzj
    have hqz : z q = 0 := by simp [z, extend, q.property, t, div_mul_cancel₀ _ hpos.ne']
    have hlt : (support z).card < k := by
      rw [← hk]
      refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => ?_⟩)
      have hmem : q.val ∈ support z := he.symm ▸ q.property
      exact (mem_filter.mp hmem).2 hqz
    exact ih _ hlt z rfl hz hAz

private def piece (A : Matrix I J ℝ) (s : Finset J) : Set (I → ℝ) :=
  Fintype.linearCombination ℝ (fun j : s => A.col j) '' {w | ∀ j, 0 ≤ w j}

omit [Fintype I] in
/-- A finitely generated cone in finite-dimensional real space is topologically closed. -/
theorem isClosed_finitelyGeneratedCone (A : Matrix I J ℝ) :
    IsClosed (finitelyGeneratedCone A) := by
  classical
  let K := {s : Finset J // LinearIndependent ℝ (fun j : s => A.col j)}
  have hu : finitelyGeneratedCone A = ⋃ s : K, piece A s.val := by
    ext b
    constructor
    · intro hb
      obtain ⟨x, hx, rfl, hi⟩ := conic_caratheodory A hb
      apply Set.mem_iUnion.mpr
      refine ⟨⟨support x, hi⟩, fun j => x j, fun j => hx _, ?_⟩
      change ∑ j : support x, x j • A.col j = A *ᵥ x
      rw [← mul_extend]
      congr 1
      funext j
      by_cases h : j ∈ support x
      · simp [extend, h]
      · have e : x j = 0 := by simpa [support] using h
        simp [extend, h, e]
    · intro hb
      obtain ⟨s, w, hw, rfl⟩ := Set.mem_iUnion.mp hb
      refine ⟨extend s.val w, fun j => ?_, mul_extend _ _ _⟩
      by_cases hj : j ∈ s.val
      · simpa [extend, hj] using hw ⟨j, hj⟩
      · simp [extend, hj]
  rw [hu]
  apply isClosed_iUnion_of_finite
  intro s
  apply (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
    (linearIndependent_iff_injective_fintypeLinearCombination.mp s.property))).isClosedMap
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)

private theorem eqAlternative (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ¬ ∃ y : I → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct y b < 0 := by
  classical
  constructor
  · rintro ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    rw [← dotProduct_transpose_mulVec] at h
    exact h.not_ge (dotProduct_nonneg_of_nonneg hx hy)
  · contrapose!
    intro hb
    obtain ⟨f, u, hfb, hf⟩ := geometric_hahn_banach_point_closed
      (convex_finitelyGeneratedCone A) (isClosed_finitelyGeneratedCone A)
      (show b ∉ finitelyGeneratedCone A from fun ⟨x, hx, he⟩ => (hb x hx) he)
    have hu : u < 0 := by
      simpa using hf 0 ⟨0, fun _ => le_rfl, mulVec_zero A⟩
    let y := fun i => f (Pi.basisFun ℝ I i)
    have repr (v : I → ℝ) : dotProduct y v = f v := by
      simpa [dotProduct, y, mul_comm] using congrArg f ((Pi.basisFun ℝ I).sum_repr v)
    refine ⟨y, fun j => ?_, (repr b).symm ▸ hfb.trans hu⟩
    change 0 ≤ dotProduct (A.col j) y
    rw [dotProduct_comm, repr]
    by_contra! h
    let t := u / f (A.col j)
    have ht : 0 ≤ t := (div_pos_of_neg_of_neg hu h).le
    have hmem : t • A.col j ∈ finitelyGeneratedCone A := by
      refine ⟨Pi.single j t, fun k => ?_, ?_⟩
      · by_cases hk : j = k <;> simp [hk, eq_comm, ht]
      · simp [mulVec_single, op_smul_eq_smul]
    have hbad := hf _ hmem
    simp [t, div_mul_cancel₀ _ h.ne] at hbad

/-- Farkas' lemma (equality form): `A x = b` has a nonnegative solution iff no `y` satisfies
`Aᵀ y ≥ 0` and `y · b < 0`. -/
theorem farkas_lemma (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ¬ ∃ y : Fin m → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct y b < 0 :=
  eqAlternative A b

private theorem leAlternative (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i) ↔
      ¬ ∃ y : I → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct y b < 0 := by
  classical
  let B : Matrix I (J ⊕ I) ℝ := fun i => Sum.elim (A i) (Pi.single i 1)
  have primal (z : J ⊕ I → ℝ) (i : I) :
      (B *ᵥ z) i = (A *ᵥ (z ∘ Sum.inl)) i + z (.inr i) := by
    simp [B, mulVec, dotProduct, Fintype.sum_sum_type, Pi.single_apply]
  have dual (y : I → ℝ) (i : I) : (Bᵀ *ᵥ y) (.inr i) = y i := by
    change (∑ k, (Pi.single k 1 : I → ℝ) i * y k) = y i
    simp [Pi.single_apply]
  have cert : (∃ y, (∀ k, 0 ≤ (Bᵀ *ᵥ y) k) ∧ dotProduct y b < 0) ↔
      ∃ y, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct y b < 0 := by
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨y, fun i => dual y i ▸ hy (.inr i), fun j => hy (.inl j), h⟩
    · rintro ⟨y, hy, hA, h⟩
      exact ⟨y, fun k => by cases k with | inl j => exact hA j | inr i => simpa [dual] using hy i, h⟩
  let e : (J ⊕ I) ≃ Fin (Fintype.card J + Fintype.card I) :=
    (Fintype.equivFin _).trans (finCongr Fintype.card_sum)
  let C := B.submatrix id e.symm
  have indexed : (∃ z, (∀ j, 0 ≤ z j) ∧ B *ᵥ z = b) ↔
      ¬ ∃ y, (∀ k, 0 ≤ (Bᵀ *ᵥ y) k) ∧ dotProduct y b < 0 := by
    have dualEquiv (y : I → ℝ) :
        (∀ k, 0 ≤ (Cᵀ *ᵥ y) k) ↔ ∀ j, 0 ≤ (Bᵀ *ᵥ y) j := by
      change (∀ k, 0 ≤ (Bᵀ *ᵥ y) (e.symm k)) ↔ _
      exact ⟨fun h j => by simpa using h (e j), fun h k => h _⟩
    simp_rw [← dualEquiv, ← eqAlternative C b]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z ∘ e.symm, fun k => hz _, by simpa [C, submatrix_mulVec_equiv, Function.comp_def] using he⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z ∘ e, fun j => hz _, by simpa [C, submatrix_mulVec_equiv] using he⟩
  rw [← cert, ← indexed]
  constructor
  · rintro ⟨x, hx, hAx⟩
    refine ⟨Sum.elim x (b - A *ᵥ x), fun j => ?_, ?_⟩
    · cases j with
      | inl j => exact hx j
      | inr i => exact sub_nonneg.mpr (hAx i)
    · ext i
      rw [primal]
      change (A *ᵥ x) i + (b i - (A *ᵥ x) i) = b i
      ring
  · rintro ⟨z, hz, he⟩
    refine ⟨z ∘ Sum.inl, fun j => hz _, fun i => ?_⟩
    have h := congrFun he i
    rw [primal] at h
    linarith [hz (Sum.inr i)]

/-- Farkas' lemma (inequality form): `A x ≤ b` has a nonnegative solution iff no nonnegative `y`
satisfies `Aᵀ y ≥ 0` and `y · b < 0`. -/
theorem farkas_lemma_le (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i) ↔
      ¬ ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct y b < 0 :=
  leAlternative A b

/-- Predicate asserting that `p` lies in the standard probability simplex `Δ_{k-1}`. -/
def IsSimplex {k : ℕ} (p : Fin k → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- The standard probability simplex `{p : Fin k → ℝ | IsSimplex p}`. -/
def simplexSet (k : ℕ) : Set (Fin k → ℝ) := {p | IsSimplex p}

/-- The standard probability simplex `simplexSet k` is compact. -/
theorem isCompact_simplexSet (k : ℕ) : IsCompact (simplexSet k) := by
  apply (isCompact_Icc (α := Fin k → ℝ) (a := 0) (b := 1)).of_isClosed_subset
  · change IsClosed ({x : Fin k → ℝ | ∀ j, 0 ≤ x j} ∩ {x | ∑ j, x j = 1})
    rw [Set.ofPred_forall]
    exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · intro x hx
    refine ⟨hx.1, fun j => ?_⟩
    change x j ≤ 1
    rw [← hx.2]
    exact single_le_sum (fun i _ => hx.1 i) (mem_univ j)

/-- The standard probability simplex `simplexSet k` is convex. -/
theorem convex_simplexSet (k : ℕ) : Convex ℝ (simplexSet k) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun j => add_nonneg (mul_nonneg ha (hx.1 j)) (mul_nonneg hb (hy.1 j)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
    hx.2, hy.2, mul_one, hab]

private lemma mass_pos {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hn : x ≠ 0) :
    0 < ∑ j, x j := by
  apply (sum_pos_iff_of_nonneg (fun j _ => hx j)).mpr
  by_contra! h
  exact hn (funext fun j => le_antisymm (h j (mem_univ _)) (hx j))

private lemma normalize {x : Fin n → ℝ} (hx : ∀ j, 0 ≤ x j) (hs : 0 < ∑ j, x j) :
    IsSimplex ((∑ j, x j)⁻¹ • x) :=
  ⟨fun j => mul_nonneg (inv_nonneg.mpr hs.le) (hx j), by
    simpa only [Pi.smul_apply, smul_eq_mul, ← mul_sum] using inv_mul_cancel₀ hs.ne'⟩

private lemma simplex_ne {x : Fin n → ℝ} (hx : IsSimplex x) : x ≠ 0 := by
  rintro rfl
  simpa using hx.2

private lemma weighted_pos {x a : Fin n → ℝ} (hx : IsSimplex x) (ha : ∀ j, 0 < a j) :
    0 < dotProduct x a := by
  obtain ⟨j, _, hj⟩ := (sum_pos_iff_of_nonneg (fun i _ => hx.1 i)).mp (mass_pos hx.1 (simplex_ne hx))
  exact (sum_pos_iff_of_nonneg (fun i _ => mul_nonneg (hx.1 i) (ha i).le)).mpr
    ⟨j, mem_univ _, mul_pos hj (ha j)⟩

/-- Gordan's theorem of the alternative (simplex form): `A x = 0` has a simplex solution iff no `y`
makes every entry of `Aᵀ y` strictly positive. -/
theorem gordan_alternative [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ x : Fin n → ℝ, IsSimplex x ∧ A *ᵥ x = 0) ↔
      ¬ ∃ y : Fin m → ℝ, ∀ j, 0 < (Aᵀ *ᵥ y) j := by
  constructor
  · rintro ⟨x, hx, he⟩ ⟨y, hy⟩
    have h := weighted_pos hx hy
    rw [dotProduct_transpose_mulVec, he, dotProduct_zero] at h
    exact lt_irrefl _ h
  · contrapose!
    intro h
    let B : Matrix (Fin m ⊕ Unit) (Fin n) ℝ := Sum.elim A (fun _ _ => 1)
    let b : Fin m ⊕ Unit → ℝ := Sum.elim 0 (fun _ => 1)
    have hn : ¬ ∃ x, (∀ j, 0 ≤ x j) ∧ B *ᵥ x = b := by
      rintro ⟨x, hx, he⟩
      have hs := congrFun he (Sum.inr ())
      exact h x ⟨hx, by simpa [B, b, Sum.elim, mulVec, dotProduct] using hs⟩
        (funext fun i => congrFun he (.inl i))
    obtain ⟨y, hy, hneg⟩ := not_not.mp (fun hn' => hn ((eqAlternative B b).2 hn'))
    have ht : y (.inr ()) < 0 := by simpa [b, dotProduct, Fintype.sum_sum_type] using hneg
    refine ⟨y ∘ Sum.inl, fun j => ?_⟩
    have hj : 0 ≤ (Aᵀ *ᵥ (y ∘ Sum.inl)) j + y (.inr ()) := by
      simpa [B, mulVec, Matrix.transpose, Sum.elim, dotProduct, Fintype.sum_sum_type] using hy j
    linarith

/-- Gordan's theorem of the alternative (nonzero nonnegative form): `A x = 0` has a nonzero
nonnegative solution iff no `y` makes every entry of `Aᵀ y` strictly positive. -/
theorem gordan_alternative_nonzero [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ x ≠ 0 ∧ A *ᵥ x = 0) ↔
      ¬ ∃ y : Fin m → ℝ, ∀ j, 0 < (Aᵀ *ᵥ y) j := by
  rw [← gordan_alternative]
  constructor
  · rintro ⟨x, hx, hn, he⟩
    exact ⟨_, normalize hx (mass_pos hx hn), by rw [mulVec_smul, he, smul_zero]⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx.1, simplex_ne hx, he⟩

/-- Ville's theorem of the alternative: there exists a simplex vector `x` with `A x ≥ 0` iff there
is no simplex vector `y` with `Aᵀ y < 0` componentwise. -/
theorem ville_alternative [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ x : Fin n → ℝ, IsSimplex x ∧ ∀ i, 0 ≤ (A *ᵥ x) i) ↔
      ¬ ∃ y : Fin m → ℝ, IsSimplex y ∧ ∀ j, (Aᵀ *ᵥ y) j < 0 := by
  classical
  constructor
  · rintro ⟨x, hx, ha⟩ ⟨y, hy, hb⟩
    have h := weighted_pos hx (a := -(Aᵀ *ᵥ y)) (fun j => neg_pos.mpr (hb j))
    rw [dotProduct_neg, dotProduct_transpose_mulVec] at h
    linarith [dotProduct_nonneg_of_nonneg (v := y) (w := A *ᵥ x) hy.1 ha]
  · contrapose!
    intro hn
    let B : Matrix (Fin m ⊕ Unit) (Fin n) ℝ := Sum.elim (-A) (fun _ _ => -1)
    let b : Fin m ⊕ Unit → ℝ := Sum.elim 0 (fun _ => -1)
    have hbad : ¬ ∃ x, (∀ j, 0 ≤ x j) ∧ ∀ i, (B *ᵥ x) i ≤ b i := by
      rintro ⟨x, hx, he⟩
      have hs : 1 ≤ ∑ j, x j := by
        simpa [B, b, Sum.elim, mulVec, dotProduct, sum_neg_distrib] using he (.inr ())
      have hp : 0 < ∑ j, x j := lt_of_lt_of_le zero_lt_one hs
      obtain ⟨i, hi⟩ := hn ((∑ j, x j)⁻¹ • x) (normalize hx hp)
      have ha : 0 ≤ (A *ᵥ x) i := by
        simpa [B, b, Sum.elim, mulVec, dotProduct, sum_neg_distrib] using he (.inl i)
      rw [mulVec_smul] at hi
      exact hi.not_ge (mul_nonneg (inv_nonneg.mpr hp.le) ha)
    obtain ⟨w, hw, hB, hd⟩ := not_not.mp (fun h => hbad ((leAlternative B b).2 h))
    let y := w ∘ Sum.inl
    have ht : 0 < w (.inr ()) := by simpa [b, dotProduct, Fintype.sum_sum_type] using hd
    have hneg (j) : (Aᵀ *ᵥ y) j < 0 := by
      have h : 0 ≤ -((Aᵀ *ᵥ y) j) - w (.inr ()) := by
        simpa [B, y, mulVec, Matrix.transpose, Sum.elim, dotProduct, Fintype.sum_sum_type, sum_neg_distrib,
          sub_eq_add_neg] using hB j
      linarith
    have hne : y ≠ 0 := by
      intro he
      simpa [he] using hneg 0
    have hs := mass_pos (x := y) (fun i => hw (.inl i)) hne
    refine ⟨_, normalize (fun i => hw (.inl i)) hs, fun j => ?_⟩
    rw [mulVec_smul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hs) (hneg j)

/-- Transposed disjunctive form of Ville's alternative: either some simplex vector `x` satisfies
`Aᵀ x ≥ 0`, or some simplex vector `y` satisfies `A y < 0` componentwise. -/
theorem ville_transpose_alternative [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    (∃ x : Fin m → ℝ, IsSimplex x ∧ ∀ j, 0 ≤ (Aᵀ *ᵥ x) j) ∨
    (∃ y : Fin n → ℝ, IsSimplex y ∧ ∀ i, (A *ᵥ y) i < 0) := by
  classical
  simpa only [ville_alternative, transpose_transpose] using
    (em (∃ y : Fin n → ℝ, IsSimplex y ∧ ∀ i, (A *ᵥ y) i < 0)).symm

/-- Linear programming weak duality: for primal feasible `x` (`A x ≤ b, x ≥ 0`) and dual feasible
`y` (`Aᵀ y ≥ c, y ≥ 0`), `c · x ≤ b · y`. -/
theorem lp_weak_duality (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx0 : ∀ j, 0 ≤ x j) (hx : ∀ i, (A *ᵥ x) i ≤ b i)
    (hy0 : ∀ i, 0 ≤ y i) (hy : ∀ j, c j ≤ (Aᵀ *ᵥ y) j) :
    dotProduct c x ≤ dotProduct b y := by
  calc
    _ ≤ (Aᵀ *ᵥ y) ⬝ᵥ x := dotProduct_le_dotProduct_of_nonneg_right hy hx0
    _ = y ⬝ᵥ (A *ᵥ x) := (dotProduct_comm _ _).trans (dotProduct_transpose_mulVec A x y)
    _ ≤ y ⬝ᵥ b := dotProduct_le_dotProduct_of_nonneg_left hx hy0
    _ = _ := dotProduct_comm _ _

/-- Linear programming strong duality: if both primal (`A x ≤ b, x ≥ 0`) and dual
(`Aᵀ y ≥ c, y ≥ 0`) are feasible, there exist feasible `x, y` with `c · x = b · y`; primal and
dual optimality of `(x, y)` follow immediately from `lp_weak_duality`. -/
theorem lp_strong_duality (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ)
    (hp : ∃ x : Fin n → ℝ, (∀ j, 0 ≤ x j) ∧ ∀ i, (A *ᵥ x) i ≤ b i)
    (hd : ∃ y : Fin m → ℝ, (∀ i, 0 ≤ y i) ∧ ∀ j, c j ≤ (Aᵀ *ᵥ y) j) :
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ j, 0 ≤ x j) ∧ (∀ i, (A *ᵥ x) i ≤ b i) ∧
      (∀ i, 0 ≤ y i) ∧ (∀ j, c j ≤ (Aᵀ *ᵥ y) j) ∧ dotProduct c x = dotProduct b y := by
  classical
  let M : Matrix ((Fin m ⊕ Fin n) ⊕ Unit) (Fin n ⊕ Fin m) ℝ :=
    Sum.elim (Sum.elim (fun i => Sum.elim (A i) 0)
      (fun j => Sum.elim 0 (-(Aᵀ j)))) (fun _ => Sum.elim (-c) b)
  let d : (Fin m ⊕ Fin n) ⊕ Unit → ℝ := Sum.elim (Sum.elim b (-c)) 0
  have feasible : ∃ z, (∀ j, 0 ≤ z j) ∧ ∀ i, (M *ᵥ z) i ≤ d i := by
    apply (leAlternative M d).2
    rintro ⟨w, hw, hM, hgap⟩
    let u := fun i => w (.inl (.inl i))
    let v := fun j => w (.inl (.inr j))
    let t := w (.inr ())
    have h₁ (i) : (A *ᵥ v) i ≤ (t • b) i := by
      have h := hM (.inr i)
      change 0 ≤ ∑ k, M k (.inr i) * w k at h
      simpa [M, v, t, Matrix.transpose, Sum.elim, Fintype.sum_sum_type, mulVec, dotProduct,
        sum_neg_distrib, mul_comm] using h
    have h₂ (j) : (t • c) j ≤ (Aᵀ *ᵥ u) j := by
      have h := hM (.inl j)
      change 0 ≤ ∑ k, M k (.inl j) * w k at h
      simpa [M, u, t, Matrix.transpose, Sum.elim, Fintype.sum_sum_type, mulVec, dotProduct,
        mul_comm, ← sub_eq_add_neg] using h
    have hlt : dotProduct b u < dotProduct c v := by
      simpa [d, u, v, dotProduct, Sum.elim, Fintype.sum_sum_type, sum_neg_distrib, mul_comm,
        ← sub_eq_add_neg] using hgap
    have hu (i) : 0 ≤ u i := hw _
    have hv (j) : 0 ≤ v j := hw _
    rcases (hw (.inr ())).eq_or_lt with he | ht
    · have he' : t = 0 := he.symm
      obtain ⟨x, hx, hAx⟩ := hp
      obtain ⟨y, hy, hAy⟩ := hd
      have hb := lp_weak_duality A b 0 hx hAx hu (by simpa [he'] using h₂)
      have hc := lp_weak_duality A 0 c hv (by simpa [he'] using h₁) hy hAy
      rw [zero_dotProduct] at hb hc
      linarith
    · have h := lp_weak_duality A (t • b) (t • c) hv h₁ hu h₂
      rw [smul_dotProduct, smul_dotProduct] at h
      exact hlt.not_ge ((mul_le_mul_iff_right₀ ht).mp h)
  obtain ⟨z, hz, hMz⟩ := feasible
  let x := z ∘ Sum.inl
  let y := z ∘ Sum.inr
  have hx (i) : (A *ᵥ x) i ≤ b i := by
    simpa [M, d, x, mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type] using hMz (.inl (.inl i))
  have hy (j) : c j ≤ (Aᵀ *ᵥ y) j := by
    simpa [M, d, y, mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type, sum_neg_distrib]
      using hMz (.inl (.inr j))
  have he : dotProduct b y ≤ dotProduct c x := by
    simpa [M, d, x, y, mulVec, dotProduct, Sum.elim, Fintype.sum_sum_type, sum_neg_distrib] using hMz (.inr ())
  exact ⟨x, y, fun _ => hz _, hx, fun _ => hz _, hy,
    le_antisymm (lp_weak_duality A b c (fun _ => hz _) hx (fun _ => hz _) hy) he⟩

/-- Expected bilinear payoff `xᵀ A y` to the row player, who maximizes (the column player minimizes). -/
def payoff (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * A i j * y j

/-- Expresses `payoff A x y` as `x · (A y)`. -/
theorem payoff_eq_dot_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    payoff A x y = dotProduct x (A *ᵥ y) := by
  simp [payoff, mulVec, dotProduct, mul_sum, mul_assoc]

/-- Expresses `payoff A x y` as `(Aᵀ x) · y`. -/
theorem payoff_eq_dot_transpose (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) :
    payoff A x y = dotProduct (Aᵀ *ᵥ x) y := by
  rw [payoff_eq_dot_mulVec, ← dotProduct_transpose_mulVec, dotProduct_comm]

/-- Worst-case payoff `min_j (Aᵀ x)_j` guaranteed to the maximizing row player by mixed strategy `x`. -/
def rowGuarantee [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin m → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun j => (Aᵀ *ᵥ x) j

/-- Worst-case loss `max_i (A y)_i` upper-bounding the minimizing column player's payoff under `y`. -/
def colGuarantee [NeZero m] (A : Matrix (Fin m) (Fin n) ℝ) (y : Fin n → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i => (A *ᵥ y) i

/-- Weak minimax inequality: `rowGuarantee A x ≤ payoff A x y ≤ colGuarantee A y` on the simplex. -/
theorem weak_minimax [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ)
    {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : IsSimplex x) (hy : IsSimplex y) :
    rowGuarantee A x ≤ payoff A x y ∧ payoff A x y ≤ colGuarantee A y := by
  constructor
  · rw [payoff_eq_dot_transpose]
    calc
      _ = (fun _ => rowGuarantee A x) ⬝ᵥ y := by simp [dotProduct, ← mul_sum, hy.2]
      _ ≤ _ := dotProduct_le_dotProduct_of_nonneg_right (fun j => inf'_le _ (mem_univ j)) hy.1
  · rw [payoff_eq_dot_mulVec]
    calc
      _ ≤ x ⬝ᵥ (fun _ => colGuarantee A y) :=
        dotProduct_le_dotProduct_of_nonneg_left (fun i => le_sup' _ (mem_univ i)) hx.1
      _ = _ := by simp [dotProduct, ← sum_mul, hx.2]

private lemma shifted_mulVec (A : Matrix (Fin m) (Fin n) ℝ) (v : ℝ)
    {p : Fin n → ℝ} (hp : IsSimplex p) (i : Fin m) :
    ((Matrix.of fun a j => A a j - v) *ᵥ p) i = (A *ᵥ p) i - v := by
  simp [mulVec, dotProduct, sub_mul, sum_sub_distrib, ← mul_sum, hp.2]

/-- Von Neumann's 1928 Minimax Theorem: every finite two-player zero-sum matrix game has a value `v`
and optimal mixed strategies `(x, y)` on the simplices guaranteeing `v` to both players. -/
theorem von_neumann_minimax [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (v : ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ),
      IsSimplex x ∧ IsSimplex y ∧
      (∀ y' : Fin n → ℝ, IsSimplex y' → v ≤ payoff A x y') ∧
      (∀ x' : Fin m → ℝ, IsSimplex x' → payoff A x' y ≤ v) := by
  classical
  have hn : (simplexSet n).Nonempty := by
    refine ⟨Pi.single 0 1, fun j => ?_, ?_⟩
    · simp [Pi.single_apply]; split <;> norm_num
    · simp
  have hc : Continuous (colGuarantee A) := by
    unfold colGuarantee
    apply Continuous.finset_sup'_apply
    intro i _
    unfold mulVec dotProduct
    fun_prop
  obtain ⟨y, hy, hmin⟩ := (isCompact_simplexSet n).exists_isMinOn hn hc.continuousOn
  let v := colGuarantee A y
  let B := Matrix.of fun i j => A i j - v
  rcases ville_transpose_alternative B with ⟨x, hx, hB⟩ | ⟨z, hz, hB⟩
  · have hrow : v ≤ rowGuarantee A x := by
      apply le_inf'
      intro j _
      have h := hB j
      change 0 ≤ ((Matrix.of fun k i => Aᵀ k i - v) *ᵥ x) j at h
      rwa [shifted_mulVec Aᵀ v hx, sub_nonneg] at h
    exact ⟨v, x, y, hx, hy, fun z hz => hrow.trans (weak_minimax A hx hz).1,
      fun w hw => (weak_minimax A hw hy).2⟩
  · have hlt : colGuarantee A z < v := by
      apply (Finset.sup'_lt_iff _).2
      intro i _
      have h := hB i
      rw [show (B *ᵥ z) i = (A *ᵥ z) i - v from shifted_mulVec A v hz i] at h
      linarith
    exact (hlt.not_ge (hmin hz)).elim

/-- Uniqueness of the minimax game value `v` across all pairs of optimal mixed strategies. -/
theorem game_value_unique (A : Matrix (Fin m) (Fin n) ℝ) {v₁ v₂ : ℝ}
    {x₁ x₂ : Fin m → ℝ} {y₁ y₂ : Fin n → ℝ}
    (hx₁ : IsSimplex x₁) (hy₁ : IsSimplex y₁) (hx₂ : IsSimplex x₂) (hy₂ : IsSimplex y₂)
    (hl₁ : ∀ y, IsSimplex y → v₁ ≤ payoff A x₁ y)
    (hu₁ : ∀ x, IsSimplex x → payoff A x y₁ ≤ v₁)
    (hl₂ : ∀ y, IsSimplex y → v₂ ≤ payoff A x₂ y)
    (hu₂ : ∀ x, IsSimplex x → payoff A x y₂ ≤ v₂) : v₁ = v₂ :=
  le_antisymm ((hl₁ _ hy₂).trans (hu₂ _ hx₁)) ((hl₂ _ hy₁).trans (hu₁ _ hx₂))

/-- Existence of a mixed-strategy Nash equilibrium (saddle point) for every finite two-player
zero-sum matrix game. -/
theorem zero_sum_nash_equilibrium [NeZero m] [NeZero n] (A : Matrix (Fin m) (Fin n) ℝ) :
    ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      IsSimplex x ∧ IsSimplex y ∧ ∀ (x' : Fin m → ℝ) (y' : Fin n → ℝ),
        IsSimplex x' → IsSimplex y' →
          payoff A x' y ≤ payoff A x y ∧ payoff A x y ≤ payoff A x y' := by
  obtain ⟨v, x, y, hx, hy, hl, hu⟩ := von_neumann_minimax A
  exact ⟨x, y, hx, hy, fun x' y' hx' hy' =>
    ⟨(hu _ hx').trans (hl _ hy), (hu _ hx).trans (hl _ hy')⟩⟩

end
end FarkasMinimaxCore
