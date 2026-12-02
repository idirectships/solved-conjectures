import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped Matrix

/-!
# Equiangular lines, the Gerzon bound, and the Welch–Rankin relative bound

This module proves:
- The real Gerzon bound `N ≤ d (d + 1) / 2` (`gerzon_real`) via linear independence of
  rank-one symmetric projectors in the `d (d + 1) / 2`-dimensional real symmetric subspace.
- The complex Gerzon bound `N ≤ d²` (`gerzon_complex`) via linear independence of
  rank-one Hermitian projectors in the `d²`-dimensional real subspace of Hermitian matrices.
- The Welch–Rankin relative bound `N (1 - d α²) ≤ d (1 - α²)` (`relative_bound`) and its
  equiangular tight frame (ETF) equality characterization (`relative_equality_iff_tight`).
- Exact tight witnesses attaining both Gerzon and the relative bound: the 3 Mercedes-Benz
  lines in `ℝ²` (`α = 1 / 2`) and the 6 icosahedral lines in `ℝ³` (`α = 1 / √5`).

The centered frame-operator identity holds for every family, including the
empty one. Cancelling the number of vectors in the relative bound and its
equality criterion requires a nonempty family. The empty cases are exhibited
below.
-/

namespace EquiangularLinesGerzonCore

noncomputable section

variable {d N : ℕ}

/-- Standard Euclidean inner product on `ℝ^d`. -/
def dot (x y : Fin d → ℝ) : ℝ := ∑ a, x a * y a

/-- A real vector of unit Euclidean norm. -/
def IsUnitVec (x : Fin d → ℝ) : Prop := dot x x = 1

/-- A family of `N` unit vectors in `ℝ^d` with common off-diagonal inner-product magnitude `α ≥ 0`. -/
def IsEquiangularReal (u : Fin N → Fin d → ℝ) (α : ℝ) : Prop :=
  (∀ i, IsUnitVec (u i)) ∧ 0 ≤ α ∧ ∀ i j, i ≠ j → |dot (u i) (u j)| = α

/-- Rank-one orthogonal projector `x xᵀ` associated to a real vector `x`. -/
def realProj (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => x a * x b

/-- Frobenius inner product `tr(Aᵀ B)` on real `d × d` matrices. -/
def frobInner (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * B a b

/-- Squared Frobenius norm `‖A‖_F²`. -/
def frobNormSq (A : Matrix (Fin d) (Fin d) ℝ) : ℝ := frobInner A A

theorem realProj_isSymm (x : Fin d → ℝ) : (realProj x).IsSymm :=
  Matrix.IsSymm.ext fun a b => mul_comm (x b) (x a)

theorem frobInner_realProj (x y : Fin d → ℝ) :
    frobInner (realProj x) (realProj y) = (dot x y) ^ 2 := by
  unfold frobInner realProj dot
  rw [sq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem realProj_gram {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (i j : Fin N) :
    frobInner (realProj (u i)) (realProj (u j)) = if i = j then 1 else α ^ 2 := by
  rw [frobInner_realProj]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, show dot (u i) (u i) = 1 from hu.1 i, one_pow]
  · rw [ite_eq_right h, ← hu.2.2 i j h, sq_abs]

/-! ## A quadratic form shared by the real and complex systems -/

private theorem gram_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : Fin N → V) (t : ℝ)
    (h : ∀ i j, B (v i) (v j) = if i = j then 1 else t) (c : Fin N → ℝ) :
    B (∑ i, c i • v i) (∑ i, c i • v i) =
      (1 - t) * (∑ i, (c i) ^ 2) + t * (∑ i, c i) ^ 2 := by
  have row (i : Fin N) :
      B (v i) (∑ j, c j • v j) = (1 - t) * c i + t * ∑ j, c j := by
    calc
      _ = ∑ j, c j * B (v i) (v j) := by simp only [map_sum, map_smul, smul_eq_mul]
      _ = ∑ j, ((if j = i then (1 - t) * c i else 0) + t * c j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [h]
        by_cases hij : j = i
        · subst j
          simp
          ring
        · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), zero_add, mul_comm]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
  have expand_left (w : V) : B (∑ i, c i • v i) w = ∑ i, c i * B (v i) w := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  calc
    _ = ∑ i, c i * B (v i) (∑ j, c j • v j) := expand_left _
    _ = ∑ i, ((1 - t) * (c i) ^ 2 + c i * (t * ∑ j, c j)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [row]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring

theorem gram_quadratic_pos {α : ℝ} (h₀ : 0 ≤ α) (h₁ : α < 1)
    {c : Fin N → ℝ} (hc : c ≠ 0) :
    0 < (1 - α ^ 2) * (∑ i, (c i) ^ 2) + α ^ 2 * (∑ i, c i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  have hs : 0 < ∑ j, (c j) ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (c j)) ⟨i, mem_univ i, sq_pos_of_ne_zero hi⟩
  have ht : 0 < 1 - α ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + α by linarith)]
  exact add_pos_of_pos_of_nonneg (mul_pos ht hs) (by positivity)

private theorem independent_of_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (v : Fin N → V) (Q : V → ℝ) (hzero : Q 0 = 0) {α : ℝ}
    (h₀ : 0 ≤ α) (h₁ : α < 1)
    (hq : ∀ c : Fin N → ℝ, Q (∑ i, c i • v i) =
      (1 - α ^ 2) * (∑ i, (c i) ^ 2) + α ^ 2 * (∑ i, c i) ^ 2) :
    LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hz : c = 0 := by
    by_contra hn
    have hp := gram_quadratic_pos h₀ h₁ hn
    rw [← hq, hc, hzero] at hp
    exact (lt_irrefl _ hp)
  intro i
  exact congrFun hz i

private def realFrobForm (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ frobInner
    (by intros; simp only [frobInner, Matrix.add_apply, add_mul, Finset.sum_add_distrib])
    (by intros; simp only [frobInner, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum])
    (by intros; simp only [frobInner, Matrix.add_apply, mul_add, Finset.sum_add_distrib])
    (by
      intro r A B
      simp only [frobInner, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring)

theorem real_quadratic {u : Fin N → Fin d → ℝ} {α : ℝ} (hu : IsEquiangularReal u α)
    (c : Fin N → ℝ) :
    frobNormSq (∑ i, c i • realProj (u i)) =
      (1 - α ^ 2) * (∑ i, (c i) ^ 2) + α ^ 2 * (∑ i, c i) ^ 2 :=
  gram_quadratic (realFrobForm d) (fun i => realProj (u i)) (α ^ 2) (realProj_gram hu) c

theorem realProj_linearIndependent {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hα : α < 1) :
    LinearIndependent ℝ (fun i => realProj (u i)) :=
  independent_of_quadratic _ frobNormSq (by simp [frobNormSq, frobInner])
    hu.2.1 hα (real_quadratic hu)

/-! ## Real symmetric coordinates -/

/-- The real subspace of symmetric `d × d` matrices. -/
def symMatSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  zero_mem' := Matrix.isSymm_zero
  add_mem' := fun hA hB => Matrix.IsSymm.add hA hB
  smul_mem' := by
    intro r A hA
    exact Matrix.IsSymm.smul hA r

abbrev UpperTriangle (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

private def reflectUpper (f : UpperTriangle d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => if h : a ≤ b then f ⟨(a, b), h⟩ else f ⟨(b, a), le_of_not_ge h⟩

def symMatEquiv (d : ℕ) : symMatSubmodule d ≃ₗ[ℝ] (UpperTriangle d → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  invFun f := ⟨reflectUpper f, Matrix.IsSymm.ext fun a b => by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [reflectUpper, h.le, h.not_ge]
    · rfl
    · simp [reflectUpper, h.le, h.not_ge]⟩
  left_inv A := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change reflectUpper (fun p : UpperTriangle d => A.val p.val.1 p.val.2) a b = A.val a b
    unfold reflectUpper
    split
    · rfl
    · exact Matrix.IsSymm.apply A.property a b
  right_inv f := by
    funext p
    exact dite_eq_left p.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def upperByColumn (d : ℕ) : UpperTriangle d ≃ (Σ j : Fin d, Fin (j.val + 1)) where
  toFun p := ⟨p.val.2, ⟨p.val.1.val, Nat.lt_add_one_of_le p.property⟩⟩
  invFun q := ⟨(⟨q.2.val, lt_of_le_of_lt (Nat.le_of_lt_add_one q.2.isLt) q.1.isLt⟩,
    q.1), Nat.le_of_lt_add_one q.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_upperTriangle (d : ℕ) : Fintype.card (UpperTriangle d) = d * (d + 1) / 2 := by
  have twice (n : ℕ) : 2 * (∑ j : Fin n, (j.val + 1)) = n * (n + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, Nat.mul_add]
      change 2 * (∑ j : Fin n, (j.val + 1)) + 2 * (n + 1) = _
      rw [ih]
      ring
  rw [Fintype.card_congr (upperByColumn d), Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← twice d]
  omega

/-- The real dimension of the space of `d × d` real symmetric matrices is `d (d + 1) / 2`. -/
theorem finrank_symMat (d : ℕ) : Module.finrank ℝ (symMatSubmodule d) = d * (d + 1) / 2 := by
  rw [(symMatEquiv d).finrank_eq, Module.finrank_pi, card_upperTriangle]

/-- Real Gerzon bound: `N` distinct equiangular lines in `ℝ^d` (`α < 1`) satisfy
`N ≤ d (d + 1) / 2`. -/
theorem gerzon_real {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hα : α < 1) : N ≤ d * (d + 1) / 2 := by
  let v (i : Fin N) : symMatSubmodule d := ⟨realProj (u i), realProj_isSymm _⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (symMatSubmodule d).subtype (realProj_linearIndependent hu hα)
  simpa only [Fintype.card_fin, finrank_symMat] using hv.fintype_card_le_finrank

/-! ## Complex projectors and their Gram matrix over the reals -/

/-- Standard Hermitian inner product on `ℂ^d`, conjugate-linear in the first argument. -/
def cdot (x y : Fin d → ℂ) : ℂ := ∑ a, star (x a) * y a

/-- A complex vector of unit Euclidean norm. -/
def IsUnitVecC (x : Fin d → ℂ) : Prop := ∑ a, ‖x a‖ ^ 2 = 1

/-- A family of `N` unit vectors in `ℂ^d` with common off-diagonal inner-product modulus `α ≥ 0`. -/
def IsEquiangularComplex (u : Fin N → Fin d → ℂ) (α : ℝ) : Prop :=
  (∀ i, IsUnitVecC (u i)) ∧ 0 ≤ α ∧ ∀ i j, i ≠ j → ‖cdot (u i) (u j)‖ = α

/-- Rank-one Hermitian projector `x x*` associated to a complex vector `x`. -/
def hermProj (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b => x a * star (x b)

theorem hermProj_isHermitian (x : Fin d → ℂ) : (hermProj x).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp only [hermProj, star_mul, star_star]

/-- Real Frobenius inner product `Re tr(A B*)` on complex `d × d` matrices. -/
def cfrobInner (A B : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ a, ∑ b, (A a b * star (B a b)).re

def cfrobNormSq (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := cfrobInner A A

private theorem star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  simpa only [Complex.star_def, Complex.ofReal_pow] using Complex.conj_mul' z

theorem cfrobInner_hermProj (x y : Fin d → ℂ) :
    cfrobInner (hermProj x) (hermProj y) = ‖cdot x y‖ ^ 2 := by
  have product : (∑ a, ∑ b, hermProj x a b * star (hermProj y a b)) =
      star (cdot x y) * cdot x y := by
    unfold cdot
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [hermProj, star_mul, star_star]
    ring
  rw [star_mul_self] at product
  simpa only [cfrobInner, Complex.re_sum, Complex.ofReal_re] using congrArg Complex.re product

private theorem cdot_self_unit {x : Fin d → ℂ} (hx : IsUnitVecC x) : cdot x x = 1 := by
  unfold cdot
  simp_rw [star_mul_self]
  rw [← Complex.ofReal_sum, show ∑ a, ‖x a‖ ^ 2 = 1 from hx, Complex.ofReal_one]

theorem hermProj_gram {u : Fin N → Fin d → ℂ} {α : ℝ}
    (hu : IsEquiangularComplex u α) (i j : Fin N) :
    cfrobInner (hermProj (u i)) (hermProj (u j)) = if i = j then 1 else α ^ 2 := by
  rw [cfrobInner_hermProj]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, cdot_self_unit (hu.1 i), norm_one, one_pow]
  · rw [ite_eq_right h, hu.2.2 i j h]

private def complexFrobForm (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ cfrobInner
    (by intros; simp only [cfrobInner, Matrix.add_apply, add_mul, Complex.add_re,
                           Finset.sum_add_distrib])
    (by intros; simp only [cfrobInner, Matrix.smul_apply, smul_mul_assoc, Complex.smul_re,
                           smul_eq_mul, Finset.mul_sum])
    (by intros; simp only [cfrobInner, Matrix.add_apply, star_add, mul_add, Complex.add_re,
                           Finset.sum_add_distrib])
    (by intros; simp only [cfrobInner, Matrix.smul_apply, star_smul, star_trivial,
                           mul_smul_comm, Complex.smul_re, smul_eq_mul, Finset.mul_sum])

theorem complex_quadratic {u : Fin N → Fin d → ℂ} {α : ℝ} (hu : IsEquiangularComplex u α)
    (c : Fin N → ℝ) :
    cfrobNormSq (∑ i, c i • hermProj (u i)) =
      (1 - α ^ 2) * (∑ i, (c i) ^ 2) + α ^ 2 * (∑ i, c i) ^ 2 :=
  gram_quadratic (complexFrobForm d) (fun i => hermProj (u i)) (α ^ 2) (hermProj_gram hu) c

theorem hermProj_linearIndependent {u : Fin N → Fin d → ℂ} {α : ℝ}
    (hu : IsEquiangularComplex u α) (hα : α < 1) :
    LinearIndependent ℝ (fun i => hermProj (u i)) :=
  independent_of_quadratic _ cfrobNormSq (by simp [cfrobNormSq, cfrobInner])
    hu.2.1 hα (complex_quadratic hu)

/-! ## Real coordinates on Hermitian matrices -/

/-- The real subspace of `d × d` Hermitian matrices. -/
def hermMatSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {A | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' := fun hA hB => Matrix.IsHermitian.add hA hB
  smul_mem' := by
    intro r A hA
    exact Matrix.IsHermitian.smul hA rfl

private def hermCoords (A : Matrix (Fin d) (Fin d) ℂ) (p : Fin d × Fin d) : ℝ :=
  if p.1 ≤ p.2 then (A p.1 p.2).re else (A p.2 p.1).im

private def fromHermCoords (f : Fin d × Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  fun a b =>
    if a < b then ⟨f (a, b), f (b, a)⟩
    else if b < a then star (⟨f (b, a), f (a, b)⟩ : ℂ)
    else (f (a, a) : ℂ)

private theorem fromHermCoords_hermitian (f : Fin d × Fin d → ℝ) :
    Matrix.IsHermitian (fromHermCoords f) := by
  apply Matrix.IsHermitian.ext
  intro a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [fromHermCoords, h, h.not_gt]
  · simp [fromHermCoords]
  · simp [fromHermCoords, h, h.not_gt]

def hermMatEquiv (d : ℕ) : hermMatSubmodule d ≃ₗ[ℝ] (Fin d × Fin d → ℝ) where
  toFun A := hermCoords A.val
  invFun f := ⟨fromHermCoords f, fromHermCoords_hermitian f⟩
  left_inv A := by
    apply Subtype.ext
    apply Matrix.ext
    intro a b
    change fromHermCoords (hermCoords A.val) a b = A.val a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [fromHermCoords, hermCoords, h, h.le, h.not_ge]
    · have hs := congrArg Complex.im (Matrix.IsHermitian.apply A.property a a)
      change -(A.val a a).im = (A.val a a).im at hs
      have hz : (A.val a a).im = 0 := by linarith
      apply Complex.ext
      · simp [fromHermCoords, hermCoords]
      · simp [fromHermCoords, hz]
    · calc
        _ = star (A.val b a) := by
          simp [fromHermCoords, hermCoords, h, h.not_gt, h.le, h.not_ge]
        _ = _ := Matrix.IsHermitian.apply A.property a b
  right_inv f := by
    funext p
    obtain ⟨a, b⟩ := p
    change hermCoords (fromHermCoords f) (a, b) = f (a, b)
    rcases lt_trichotomy a b with h | rfl | h
    · simp [hermCoords, fromHermCoords, h, h.le]
    · simp [hermCoords, fromHermCoords]
    · simp [hermCoords, fromHermCoords, h, h.not_ge]
  map_add' A B := by
    funext p
    change hermCoords (A.val + B.val) p = hermCoords A.val p + hermCoords B.val p
    unfold hermCoords
    split_ifs <;> rfl
  map_smul' r A := by
    funext p
    change hermCoords (r • A.val) p = r • hermCoords A.val p
    unfold hermCoords
    split_ifs
    · exact Complex.smul_re r _
    · exact Complex.smul_im r _

/-- The real dimension of the space of `d × d` Hermitian matrices is `d²`. -/
theorem finrank_hermMat (d : ℕ) : Module.finrank ℝ (hermMatSubmodule d) = d ^ 2 := by
  rw [(hermMatEquiv d).finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]

/-- Complex Gerzon bound: `N` distinct equiangular lines in `ℂ^d` (`α < 1`) satisfy `N ≤ d²`. -/
theorem gerzon_complex {u : Fin N → Fin d → ℂ} {α : ℝ}
    (hu : IsEquiangularComplex u α) (hα : α < 1) : N ≤ d ^ 2 := by
  let v (i : Fin N) : hermMatSubmodule d := ⟨hermProj (u i), hermProj_isHermitian _⟩
  have hv : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (hermMatSubmodule d).subtype (hermProj_linearIndependent hu hα)
  simpa only [Fintype.card_fin, finrank_hermMat] using hv.fintype_card_le_finrank

/-! ## Centering the frame operator -/

theorem frobNormSq_nonneg (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ frobNormSq A := by
  unfold frobNormSq frobInner
  apply Finset.sum_nonneg
  intro a _
  exact Finset.sum_nonneg fun b _ => mul_self_nonneg (A a b)

theorem frobNormSq_eq_zero_iff (A : Matrix (Fin d) (Fin d) ℝ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    unfold frobNormSq frobInner at h
    apply Matrix.ext
    intro a b
    have row_nonneg (i : Fin d) : 0 ≤ ∑ j, A i j * A i j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)
    have hrow : ∑ j, A a j * A a j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => row_nonneg i)).mp h a (mem_univ a)
    have hab := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_self_nonneg (A a j))).mp hrow b (mem_univ b)
    exact (mul_eq_zero.mp hab).elim id id
  · rintro rfl
    simp [frobNormSq, frobInner]

private theorem frobInner_one (A : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A 1 = ∑ a, A a a := by
  simp [frobInner, Matrix.one_apply, mul_ite]

private theorem frobInner_comm (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobInner A B = frobInner B A :=
  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm (A a b) (B a b)

/-- Centered frame-operator identity: `‖∑ u_i u_iᵀ - (N / d) I‖_F² = N + N (N - 1) α² - N² / d`. -/
theorem centered_norm_identity {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) :
    frobNormSq ((∑ i, realProj (u i)) - ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      (N : ℝ) + N * ((N : ℝ) - 1) * α ^ 2 - (N : ℝ) ^ 2 / d := by
  let S := ∑ i, realProj (u i)
  let B := realFrobForm d
  have hSS : B S S = (1 - α ^ 2) * N + α ^ 2 * (N : ℝ) ^ 2 := by
    change frobNormSq (∑ i, realProj (u i)) = _
    simpa using real_quadratic hu (fun _ => 1)
  have hP (i : Fin N) : B (realProj (u i)) 1 = 1 :=
    (frobInner_one _).trans (hu.1 i)
  have hS : B S 1 = N := by
    simp only [S, map_sum, LinearMap.sum_apply, hP]
    simp
  have hS' : B 1 S = N := (frobInner_comm 1 S).trans hS
  have hI : B 1 1 = (d : ℝ) := by
    change frobInner (1 : Matrix (Fin d) (Fin d) ℝ) 1 = _
    rw [frobInner_one]
    simp
  change B (S - ((N : ℝ) / d) • 1) (S - ((N : ℝ) / d) • 1) = _
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hSS, hS, hS', hI]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hd']
  ring

theorem centered_norm_balance {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) :
    (d : ℝ) * frobNormSq ((∑ i, realProj (u i)) - ((N : ℝ) / d) • 1) =
      N * ((d : ℝ) * (1 - α ^ 2) - N * (1 - (d : ℝ) * α ^ 2)) := by
  rw [centered_norm_identity hu hd]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  field_simp [hd']
  ring

/-- Welch–Rankin relative bound for a nonempty real equiangular family (`0 < N` is
required; see `empty_relative_counterexample`). -/
theorem relative_bound {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) (hN : 0 < N) :
    (N : ℝ) * (1 - (d : ℝ) * α ^ 2) ≤ (d : ℝ) * (1 - α ^ 2) := by
  have h := centered_norm_balance hu hd
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_contra! hlt
  have hneg := mul_neg_of_pos_of_neg hN' (sub_neg.mpr hlt)
  rw [← h] at hneg
  exact hneg.not_ge (mul_nonneg (Nat.cast_nonneg _) (frobNormSq_nonneg _))

/-- Fractional form of the Welch–Rankin relative bound when `d α² < 1`. -/
theorem relative_bound_fractional {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) (hα : (d : ℝ) * α ^ 2 < 1) :
    (N : ℝ) ≤ (d : ℝ) * (1 - α ^ 2) / (1 - (d : ℝ) * α ^ 2) := by
  apply (le_div_iff₀ (sub_pos.mpr hα)).2
  rcases Nat.eq_zero_or_pos N with h | h
  · subst N
    rw [Nat.cast_zero, zero_mul]
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
    apply mul_nonneg (Nat.cast_nonneg _)
    linarith [mul_le_mul_of_nonneg_right hd' (sq_nonneg α)]
  · exact relative_bound hu hd h

/-- Equality in the Welch–Rankin relative bound for a nonempty equiangular family holds
iff the family is a tight frame (`∑ u_i u_iᵀ = (N / d) I`), i.e., an equiangular tight frame
(ETF). (`0 < N` is required; see `empty_equality_counterexample`.) -/
theorem relative_equality_iff_tight {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) (hN : 0 < N) :
    (N : ℝ) * (1 - (d : ℝ) * α ^ 2) = (d : ℝ) * (1 - α ^ 2) ↔
      (∑ i, realProj (u i)) = ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have h := centered_norm_balance hu hd
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  constructor
  · intro he
    rw [he, sub_self, mul_zero] at h
    exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp ((mul_eq_zero.mp h).resolve_left hd'))
  · intro ht
    rw [ht, sub_self, show frobNormSq (0 : Matrix (Fin d) (Fin d) ℝ) = 0 by
      simp [frobNormSq, frobInner], mul_zero] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hN')).symm

/-- Equality in the centered norm identity, with the zero-cardinality case retained. -/
theorem tight_iff_empty_or_relative_equality {u : Fin N → Fin d → ℝ} {α : ℝ}
    (hu : IsEquiangularReal u α) (hd : 0 < d) :
    (∑ i, realProj (u i)) = ((N : ℝ) / d) • (1 : Matrix (Fin d) (Fin d) ℝ) ↔
      N = 0 ∨ (N : ℝ) * (1 - (d : ℝ) * α ^ 2) = (d : ℝ) * (1 - α ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [or_iff_right hN.ne']
    exact (relative_equality_iff_tight hu hd hN).symm

/-- With no vectors, every nonnegative angle parameter satisfies the definition. -/
theorem empty_equiangular (u : Fin 0 → Fin d → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    IsEquiangularReal u α :=
  ⟨fun i => Fin.elim0 i, hα, fun i => Fin.elim0 i⟩

theorem empty_relative_counterexample (u : Fin 0 → Fin 1 → ℝ) :
    IsEquiangularReal u 2 ∧ ¬ ((0 : ℝ) * (1 - 1 * 2 ^ 2) ≤ 1 * (1 - 2 ^ 2)) :=
  ⟨empty_equiangular u (by norm_num), by norm_num⟩

theorem empty_equality_counterexample (u : Fin 0 → Fin 1 → ℝ) :
    IsEquiangularReal u 0 ∧
      (∑ i, realProj (u i)) = ((0 : ℝ) / 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ ((0 : ℝ) * (1 - 1 * 0 ^ 2) = 1 * (1 - 0 ^ 2)) :=
  ⟨empty_equiangular u le_rfl, by simp, by norm_num⟩

/-! ## Exact tight witnesses -/

private theorem abs_of_signed {t a : ℝ} (ha : 0 ≤ a) (h : t = a ∨ t = -a) :
    |t| = a := by
  rcases h with rfl | rfl
  · exact abs_of_nonneg ha
  · rw [abs_neg, abs_of_nonneg ha]

/-- The 3 Mercedes-Benz unit vectors in `ℝ²` forming equiangular lines with `α = 1 / 2`. -/
def mercedesBenz : Fin 3 → Fin 2 → ℝ :=
  ![![1, 0], ![-1 / 2, Real.sqrt 3 / 2], ![-1 / 2, -Real.sqrt 3 / 2]]

/-- The Mercedes-Benz vectors form 3 real equiangular lines in `ℝ²` with `α = 1 / 2`. -/
theorem mercedesBenz_equiangular : IsEquiangularReal mercedesBenz (1 / 2) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨?_, by norm_num, ?_⟩
  · intro i
    fin_cases i <;> norm_num [IsUnitVec, dot, mercedesBenz, Fin.sum_univ_two] <;>
      nlinarith only [hs]
  · intro i j hij
    apply abs_of_signed (a := 1 / 2) (by norm_num)
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | right
    all_goals norm_num [dot, mercedesBenz, Fin.sum_univ_two]
    all_goals nlinarith only [hs]

/-- Parameter match: `N = 3` attains the real Gerzon bound `d (d + 1) / 2` for `d = 2`. -/
theorem mercedesBenz_gerzon : 3 = 2 * (2 + 1) / 2 := by decide

/-- Parameter match: `(d, N, α) = (2, 3, 1 / 2)` attains equality in the relative bound. -/
theorem mercedesBenz_relative :
    (3 : ℝ) * (1 - 2 * (1 / 2) ^ 2) = 2 * (1 - (1 / 2) ^ 2) := by norm_num

/-- Tight-frame identity for the Mercedes-Benz lines (combined with `mercedesBenz_equiangular`,
they form an ETF in `ℝ²`). -/
theorem mercedesBenz_etf :
    (∑ i, realProj (mercedesBenz i)) = ((3 : ℝ) / 2) • 1 :=
  (relative_equality_iff_tight mercedesBenz_equiangular (by decide) (by decide)).mp
    (by exact_mod_cast mercedesBenz_relative)

/-- The golden ratio `φ = (1 + √5) / 2`. -/
def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

/-- Normalization factor `1 / √(1 + φ²)` for the 6 icosahedral line generators. -/
def icosahedralScale : ℝ := 1 / Real.sqrt (1 + goldenRatio ^ 2)

private def sixLines (a b : ℝ) : Fin 6 → Fin 3 → ℝ :=
  ![![0, a, b], ![0, a, -b], ![a, b, 0], ![a, -b, 0], ![b, 0, a], ![-b, 0, a]]

/-- The 6 unit vectors along the diagonals of a regular icosahedron in `ℝ³`. -/
def icosahedralLines : Fin 6 → Fin 3 → ℝ :=
  sixLines icosahedralScale (icosahedralScale * goldenRatio)

-- Higher heartbeat budget for the 36-case `fin_cases` pairwise dot-product check.
set_option maxHeartbeats 800000 in
private theorem sixLines_equiangular {a b t : ℝ} (ht : 0 ≤ t)
    (hu : a ^ 2 + b ^ 2 = 1) (hdiff : b ^ 2 - a ^ 2 = t) (hprod : a * b = t) :
    IsEquiangularReal (sixLines a b) t := by
  refine ⟨?_, ht, ?_⟩
  · intro i
    fin_cases i <;> simp [IsUnitVec, dot, sixLines, Fin.sum_univ_three] <;>
      nlinarith only [hu]
  · intro i j hij
    apply abs_of_signed ht
    fin_cases i <;> fin_cases j <;> first
      | exact (hij rfl).elim
      | simp [dot, sixLines, Fin.sum_univ_three]
        first
        | left
          first | linear_combination hprod | linear_combination hdiff
        | right
          first
          | linear_combination -hprod
          | linear_combination -hdiff
          | linear_combination hprod

/-- The 6 icosahedral vectors form real equiangular lines in `ℝ³` with `α = 1 / √5`. -/
theorem icosahedralLines_equiangular :
    IsEquiangularReal icosahedralLines (1 / Real.sqrt 5) := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 5 := by positivity
  have hφ : goldenRatio ^ 2 = goldenRatio + 1 := by
    unfold goldenRatio
    nlinarith only [hs]
  have hscale : Real.sqrt 5 * goldenRatio = 1 + goldenRatio ^ 2 := by
    rw [hφ]
    unfold goldenRatio
    nlinarith only [hs]
  have hpos : 0 < 1 + goldenRatio ^ 2 := by positivity
  have hunit : icosahedralScale ^ 2 * (1 + goldenRatio ^ 2) = 1 := by
    rw [icosahedralScale, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  have hprod : icosahedralScale * (icosahedralScale * goldenRatio) = 1 / Real.sqrt 5 := by
    apply (eq_div_iff hspos.ne').2
    calc
      _ = icosahedralScale ^ 2 * (Real.sqrt 5 * goldenRatio) := by ring
      _ = 1 := by rw [hscale, hunit]
  refine sixLines_equiangular (by positivity) ?_ ?_ hprod
  · linear_combination hunit
  · rw [← hprod]
    calc
      _ = icosahedralScale ^ 2 * (goldenRatio ^ 2 - 1) := by ring
      _ = _ := by rw [hφ]; ring

/-- Parameter match: `N = 6` attains the real Gerzon bound `d (d + 1) / 2` for `d = 3`. -/
theorem icosahedralLines_gerzon : 6 = 3 * (3 + 1) / 2 := by decide

/-- Parameter match: `(d, N, α) = (3, 6, 1 / √5)` attains equality in the relative bound. -/
theorem icosahedralLines_relative :
    (6 : ℝ) * (1 - 3 * (1 / Real.sqrt 5) ^ 2) = 3 * (1 - (1 / Real.sqrt 5) ^ 2) := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

/-- Tight-frame identity for the 6 icosahedral lines (combined with `icosahedralLines_equiangular`,
they form an ETF in `ℝ³`). -/
theorem icosahedralLines_etf :
    (∑ i, realProj (icosahedralLines i)) = ((6 : ℝ) / 3) • 1 :=
  (relative_equality_iff_tight icosahedralLines_equiangular (by decide) (by decide)).mp
    (by exact_mod_cast icosahedralLines_relative)

end

end EquiangularLinesGerzonCore
