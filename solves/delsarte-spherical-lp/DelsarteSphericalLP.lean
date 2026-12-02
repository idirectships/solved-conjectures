import Mathlib

/-!
# Spherical codes, Gegenbauer polynomials, and the degree-≤ 3 spherical Delsarte LP bound

Normalized Gegenbauer (zonal spherical) polynomials on `S^{d-1}` (`d ≥ 2`, recovering
Chebyshev `T_k` at `d = 2`) satisfy explicit sum-of-squares identities via traceless
symmetric tensors for degrees `0, 1, 2, 3`, establishing positive-semidefiniteness of
the spherical kernel matrices `[P_k(⟨x_i, x_j⟩)]`. Nonnegative combinations yield the
degree-≤ 3 spherical Delsarte linear programming upper bound (`d ≥ 2`, plus the
degree-1 bound for all `d`) and its classical LP specializations: the negative
inner-product and simplex bounds, the Rankin orthoplex bound, the Delsarte–Goethals–Seidel
/ Welch relative bound (including the orthonormal bound and Welch coherence lower bound),
and the degree-3 antipodal Welch bound. Independently, linear independence of
upper-triangular rank-one projections yields Gerzon's absolute bound `|C| ≤ d(d+1)/2`
for equiangular lines.
-/

namespace DelsarteSphericalLP

open Finset
noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

def dot (x y : Vec d) : ℝ := ∑ a : Fin d, x a * y a

def IsUnitVec (x : Vec d) : Prop := dot x x = 1

def IsSphericalCode (C : Finset (Vec d)) (s : ℝ) : Prop :=
  (∀ x ∈ C, IsUnitVec x) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → dot x y ≤ s

/-- Bounded-coherence spherical code (`|⟨x, y⟩| ≤ μ` for distinct unit vectors).
This is the bounded-coherence relaxation used by LP bounds; strict equiangularity
(`|⟨x, y⟩| = μ`) is assumed separately in `gerzon_equiangular_bound_abs`. -/
def IsEquiangularCode (C : Finset (Vec d)) (μ : ℝ) : Prop :=
  (∀ x ∈ C, IsUnitVec x) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → |dot x y| ≤ μ

theorem dot_comm (x y : Vec d) : dot x y = dot y x := by
  unfold dot
  exact sum_congr rfl fun a _ => mul_comm (x a) (y a)

theorem dot_self_nonneg (x : Vec d) : 0 ≤ dot x x := by
  unfold dot
  exact sum_nonneg fun a _ => mul_self_nonneg (x a)

theorem dot_le_one_of_unit {x y : Vec d} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    dot x y ≤ 1 := by
  have h : 0 ≤ ∑ a : Fin d, (x a - y a) ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  have hexp : ∑ a : Fin d, (x a - y a) ^ 2 = dot x x - 2 * dot x y + dot y y := by
    unfold dot
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, mul_sum]
    have h1 : ∑ a : Fin d, x a ^ 2 = ∑ a : Fin d, x a * x a := by
      exact sum_congr rfl fun a _ => pow_two (x a)
    have h2 : ∑ a : Fin d, y a ^ 2 = ∑ a : Fin d, y a * y a := by
      exact sum_congr rfl fun a _ => pow_two (y a)
    have h3 : ∑ a : Fin d, 2 * x a * y a = ∑ a : Fin d, 2 * (x a * y a) := by
      exact sum_congr rfl fun a _ => mul_assoc 2 (x a) (y a)
    rw [h1, h2, h3]
  rw [hexp, hx, hy] at h
  linarith

theorem neg_one_le_dot_of_unit {x y : Vec d} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    -1 ≤ dot x y := by
  have h : 0 ≤ ∑ a : Fin d, (x a + y a) ^ 2 := sum_nonneg fun a _ => sq_nonneg _
  have hexp : ∑ a : Fin d, (x a + y a) ^ 2 = dot x x + 2 * dot x y + dot y y := by
    unfold dot
    simp only [add_sq, sum_add_distrib, mul_sum]
    have h1 : ∑ a : Fin d, x a ^ 2 = ∑ a : Fin d, x a * x a := by
      exact sum_congr rfl fun a _ => pow_two (x a)
    have h2 : ∑ a : Fin d, y a ^ 2 = ∑ a : Fin d, y a * y a := by
      exact sum_congr rfl fun a _ => pow_two (y a)
    have h3 : ∑ a : Fin d, 2 * x a * y a = ∑ a : Fin d, 2 * (x a * y a) := by
      exact sum_congr rfl fun a _ => mul_assoc 2 (x a) (y a)
    rw [h1, h2, h3]
  rw [hexp, hx, hy] at h
  linarith

theorem abs_dot_le_one_of_unit {x y : Vec d} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    |dot x y| ≤ 1 :=
  abs_le.mpr ⟨neg_one_le_dot_of_unit hx hy, dot_le_one_of_unit hx hy⟩

/-! ### Normalized Gegenbauer (zonal spherical) polynomials -/

/-- Normalized Gegenbauer (zonal spherical) polynomial `P_k^{(d)}(t)` defined directly
by the three-term recurrence with `P_k^{(d)}(1) = 1` for `d ≥ 2` (recovering Chebyshev
`T_k` at `d = 2`; `d ≥ 2` is assumed for `k ≥ 2`). -/
def gegenbauer (d : ℕ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => t
  | k + 2, t =>
    ((2 * (k + 1 : ℝ) + (d : ℝ) - 2) * t * gegenbauer d (k + 1) t -
      (k + 1 : ℝ) * gegenbauer d k t) / ((k + 1 : ℝ) + (d : ℝ) - 2)

theorem gegenbauer_zero (d : ℕ) (t : ℝ) : gegenbauer d 0 t = 1 := rfl

theorem gegenbauer_one (d : ℕ) (t : ℝ) : gegenbauer d 1 t = t := rfl

theorem gegenbauer_two {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    gegenbauer d 2 t = ((d : ℝ) * t ^ 2 - 1) / ((d : ℝ) - 1) := by
  have hne : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hstep : gegenbauer d 2 t =
      ((2 * ((0 : ℕ) + 1 : ℝ) + (d : ℝ) - 2) * t * gegenbauer d 1 t -
        ((0 : ℕ) + 1 : ℝ) * gegenbauer d 0 t) / (((0 : ℕ) + 1 : ℝ) + (d : ℝ) - 2) := rfl
  rw [hstep, gegenbauer_one, gegenbauer_zero]
  have hden : ((0 : ℕ) + 1 : ℝ) + (d : ℝ) - 2 = (d : ℝ) - 1 := by norm_num; ring
  rw [hden]
  field_simp [hne]
  ring

theorem gegenbauer_three {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    gegenbauer d 3 t = (((d : ℝ) + 2) * t ^ 3 - 3 * t) / ((d : ℝ) - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hstep : gegenbauer d 3 t =
      ((2 * ((1 : ℕ) + 1 : ℝ) + (d : ℝ) - 2) * t * gegenbauer d 2 t -
        ((1 : ℕ) + 1 : ℝ) * gegenbauer d 1 t) / (((1 : ℕ) + 1 : ℝ) + (d : ℝ) - 2) := rfl
  rw [hstep, gegenbauer_two hd, gegenbauer_one]
  have hden : ((1 : ℕ) + 1 : ℝ) + (d : ℝ) - 2 = (d : ℝ) := by norm_num
  rw [hden]
  field_simp [hd0, hd1]
  ring

theorem gegenbauer_eval_one {d : ℕ} (hd : 2 ≤ d) : ∀ k : ℕ, gegenbauer d k 1 = 1
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih1 := gegenbauer_eval_one hd (k + 1)
    have ih0 := gegenbauer_eval_one hd k
    have hden : (k + 1 : ℝ) + (d : ℝ) - 2 ≠ 0 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep : gegenbauer d (k + 2) 1 =
        ((2 * (k + 1 : ℝ) + (d : ℝ) - 2) * 1 * gegenbauer d (k + 1) 1 -
          (k + 1 : ℝ) * gegenbauer d k 1) / ((k + 1 : ℝ) + (d : ℝ) - 2) := rfl
    rw [hstep, ih1, ih0]
    field_simp [hden]
    ring

theorem gegenbauer_symm (d k : ℕ) (x y : Vec d) :
    gegenbauer d k (dot x y) = gegenbauer d k (dot y x) := by
  rw [dot_comm]

/-! ### Explicit positive-semidefiniteness via traceless symmetric tensors -/

theorem gegenbauer_zero_quad_eq (C : Finset (Vec d)) (w : Vec d → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 0 (dot x y) = (∑ x ∈ C, w x) ^ 2 := by
  simp only [gegenbauer_zero, mul_one, pow_two, mul_sum, sum_mul]
  exact sum_comm

theorem gegenbauer_zero_psd (C : Finset (Vec d)) (w : Vec d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 0 (dot x y) := by
  rw [gegenbauer_zero_quad_eq]
  exact sq_nonneg _

theorem gegenbauer_one_quad_eq (C : Finset (Vec d)) (w : Vec d → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 1 (dot x y) =
      ∑ a : Fin d, (∑ x ∈ C, w x * x a) ^ 2 := by
  simp only [gegenbauer_one, dot, mul_sum]
  calc
    ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, w x * w y * (x a * y a)
        = ∑ x ∈ C, ∑ a : Fin d, ∑ y ∈ C, w x * w y * (x a * y a) := by
          exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ y ∈ C, w x * w y * (x a * y a) := sum_comm
    _ = ∑ a : Fin d, (∑ x ∈ C, w x * x a) ^ 2 := by
          apply sum_congr rfl
          intro a _
          simp only [pow_two, sum_mul, mul_sum]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem gegenbauer_one_psd (C : Finset (Vec d)) (w : Vec d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 1 (dot x y) := by
  rw [gegenbauer_one_quad_eq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem tensor_square_frobenius_eq (C : Finset (Vec d)) (w : Vec d → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, w x * w y * (dot x y) ^ 2 =
      ∑ a : Fin d, ∑ b : Fin d, (∑ x ∈ C, w x * (x a * x b)) ^ 2 := by
  have hsq (x y : Vec d) :
      (dot x y) ^ 2 = ∑ a : Fin d, ∑ b : Fin d, (x a * x b) * (y a * y b) := by
    unfold dot
    simp only [pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [hsq, mul_sum]
  calc
    ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, ∑ b : Fin d, w x * w y * (x a * x b * (y a * y b))
        = ∑ x ∈ C, ∑ a : Fin d, ∑ y ∈ C, ∑ b : Fin d, w x * w y * (x a * x b * (y a * y b)) := by
          exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ y ∈ C, ∑ b : Fin d, w x * w y * (x a * x b * (y a * y b)) :=
          sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ b : Fin d, ∑ y ∈ C, w x * w y * (x a * x b * (y a * y b)) := by
          exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x ∈ C, ∑ y ∈ C, w x * w y * (x a * x b * (y a * y b)) := by
          exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, (∑ x ∈ C, w x * (x a * x b)) ^ 2 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          simp only [pow_two, sum_mul, mul_sum]
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

/-- Symmetric 2-tensor `T₂(x)_{a,b} = x_a x_b - δ_{a,b} / d` (traceless when `IsUnitVec x`). -/
def tracelessTensor2 (x : Vec d) (a b : Fin d) : ℝ :=
  x a * x b - if a = b then (1 : ℝ) / (d : ℝ) else 0

theorem tracelessTensor2_inner_eq {d : ℕ} (hd : 1 ≤ d) {x y : Vec d}
    (hx : IsUnitVec x) (hy : IsUnitVec y) :
    ∑ a : Fin d, ∑ b : Fin d, tracelessTensor2 x a b * tracelessTensor2 y a b =
      (dot x y) ^ 2 - 1 / (d : ℝ) := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 : ∑ a : Fin d, ∑ b : Fin d, (x a * x b) * (y a * y b) = (dot x y) ^ 2 := by
    unfold dot
    simp only [pow_two, sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have h2 : ∑ a : Fin d, ∑ b : Fin d,
      (x a * x b) * (if a = b then (1 : ℝ) / (d : ℝ) else 0) = 1 / (d : ℝ) := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, ← sum_mul]
    change dot x x * (1 / (d : ℝ)) = 1 / (d : ℝ)
    rw [hx, one_mul]
  have h3 : ∑ a : Fin d, ∑ b : Fin d,
      (if a = b then (1 : ℝ) / (d : ℝ) else 0) * (y a * y b) = 1 / (d : ℝ) := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, ← mul_sum]
    change (1 / (d : ℝ)) * dot y y = 1 / (d : ℝ)
    rw [hy, mul_one]
  have h4 : ∑ a : Fin d, ∑ b : Fin d,
      (if a = b then (1 : ℝ) / (d : ℝ) else 0) *
        (if a = b then (1 : ℝ) / (d : ℝ) else 0) = 1 / (d : ℝ) := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd0]
  unfold tracelessTensor2
  have hexp :
      ∑ a : Fin d, ∑ b : Fin d,
        (x a * x b - if a = b then (1 : ℝ) / (d : ℝ) else 0) *
          (y a * y b - if a = b then (1 : ℝ) / (d : ℝ) else 0) =
      (∑ a : Fin d, ∑ b : Fin d, (x a * x b) * (y a * y b)) -
      (∑ a : Fin d, ∑ b : Fin d, (x a * x b) * (if a = b then (1 : ℝ) / (d : ℝ) else 0)) -
      (∑ a : Fin d, ∑ b : Fin d, (if a = b then (1 : ℝ) / (d : ℝ) else 0) * (y a * y b)) +
      (∑ a : Fin d, ∑ b : Fin d,
        (if a = b then (1 : ℝ) / (d : ℝ) else 0) *
          (if a = b then (1 : ℝ) / (d : ℝ) else 0)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib]
    ring
  rw [hexp, h1, h2, h3, h4]
  ring

theorem gegenbauer_two_quad_eq {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hunit : ∀ x ∈ C, IsUnitVec x) (w : Vec d → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 2 (dot x y) =
      ((d : ℝ) / ((d : ℝ) - 1)) *
        ∑ a : Fin d, ∑ b : Fin d, (∑ x ∈ C, w x * tracelessTensor2 x a b) ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hterm (x : Vec d) (hx : x ∈ C) (y : Vec d) (hy : y ∈ C) :
      gegenbauer d 2 (dot x y) =
        ((d : ℝ) / ((d : ℝ) - 1)) *
          ∑ a : Fin d, ∑ b : Fin d, tracelessTensor2 x a b * tracelessTensor2 y a b := by
    rw [gegenbauer_two hd, tracelessTensor2_inner_eq (by omega) (hunit x hx) (hunit y hy)]
    field_simp [hd0, hd1]
  have h1 :
      ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 2 (dot x y) =
        ((d : ℝ) / ((d : ℝ) - 1)) *
          ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, ∑ b : Fin d,
            (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [hterm x hx y hy, mul_sum, mul_sum]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [h1]
  congr 1
  calc
    ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, ∑ b : Fin d,
        (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b)
        = ∑ x ∈ C, ∑ a : Fin d, ∑ y ∈ C, ∑ b : Fin d,
            (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b) := by
          exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ y ∈ C, ∑ b : Fin d,
          (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b) := sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ b : Fin d, ∑ y ∈ C,
          (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b) := by
          exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x ∈ C, ∑ y ∈ C,
          (w x * tracelessTensor2 x a b) * (w y * tracelessTensor2 y a b) := by
          exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, (∑ x ∈ C, w x * tracelessTensor2 x a b) ^ 2 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          simp only [pow_two, sum_mul, mul_sum]
          exact sum_comm

theorem gegenbauer_two_psd {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hunit : ∀ x ∈ C, IsUnitVec x) (w : Vec d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 2 (dot x y) := by
  rw [gegenbauer_two_quad_eq hd hunit w]
  have hd_pos : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  exact mul_nonneg hd_pos (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Symmetric trace correction `S₃(x)_{a,b,c} = δ_{a,b} x_c + δ_{a,c} x_b + δ_{b,c} x_a`. -/
def symTrace3 (x : Vec d) (a b c : Fin d) : ℝ :=
  (if a = b then x c else 0) + (if a = c then x b else 0) + (if b = c then x a else 0)

/-- Symmetric 3-tensor `T₃(x)_{a,b,c} = x_a x_b x_c - S₃(x)_{a,b,c} / (d + 2)`
(traceless when `IsUnitVec x`). -/
def tracelessTensor3 (x : Vec d) (a b c : Fin d) : ℝ :=
  x a * x b * x c - symTrace3 x a b c / ((d : ℝ) + 2)

theorem tracelessTensor3_inner_eq {x y : Vec d}
    (hx : IsUnitVec x) (hy : IsUnitVec y) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        tracelessTensor3 x a b c * tracelessTensor3 y a b c =
      (dot x y) ^ 3 - 3 * dot x y / ((d : ℝ) + 2) := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have h1 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a * x b * x c) * (y a * y b * y c) =
        (dot x y) ^ 3 := by
    have hpow : (dot x y) ^ 3 = dot x y * dot x y * dot x y := by ring
    rw [hpow]
    unfold dot
    simp only [sum_mul, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  have h2a :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (x a * x b * x c) * (if a = b then y c else 0) = dot x y := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (x a * x b * x c) * (if a = b then y c else 0)
          = ∑ a : Fin d, ∑ b : Fin d,
              if a = b then (x a * x b) * dot x y else 0 := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            split_ifs with hab
            · unfold dot
              rw [mul_sum]
              refine sum_congr rfl fun c _ => by ring
            · simp
      _ = ∑ a : Fin d, (x a * x a) * dot x y := by
            simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      _ = dot x x * dot x y := by rw [← sum_mul]; rfl
      _ = dot x y := by rw [hx, one_mul]
  have h2b :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (x a * x b * x c) * (if a = c then y b else 0) = dot x y := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (x a * x b * x c) * (if a = c then y b else 0)
          = ∑ a : Fin d, ∑ b : Fin d, (x a * x a) * (x b * y b) := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
            ring
      _ = ∑ a : Fin d, (x a * x a) * dot x y := by
            refine sum_congr rfl fun a _ => ?_
            rw [← mul_sum]; rfl
      _ = dot x x * dot x y := by rw [← sum_mul]; rfl
      _ = dot x y := by rw [hx, one_mul]
  have h2c :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (x a * x b * x c) * (if b = c then y a else 0) = dot x y := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (x a * x b * x c) * (if b = c then y a else 0)
          = ∑ a : Fin d, ∑ b : Fin d, (x a * y a) * (x b * x b) := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
            ring
      _ = ∑ a : Fin d, (x a * y a) * dot x x := by
            refine sum_congr rfl fun a _ => ?_
            rw [← mul_sum]; rfl
      _ = dot x y * dot x x := by rw [← sum_mul]; rfl
      _ = dot x y := by rw [hx, mul_one]
  have h2 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a * x b * x c) * symTrace3 y a b c =
        3 * dot x y := by
    unfold symTrace3
    simp only [mul_add, sum_add_distrib, h2a, h2b, h2c]
    ring
  have h3 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, symTrace3 x a b c * (y a * y b * y c) =
        3 * dot x y := by
    have hcomm :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, symTrace3 x a b c * (y a * y b * y c) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (y a * y b * y c) * symTrace3 x a b c :=
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => mul_comm _ _
    rw [hcomm]
    -- Apply the same calculation with x and y swapped
    have h2a' :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (y a * y b * y c) * (if a = b then x c else 0) = dot y x := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (y a * y b * y c) * (if a = b then x c else 0)
            = ∑ a : Fin d, ∑ b : Fin d,
                if a = b then (y a * y b) * dot y x else 0 := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              split_ifs with hab
              · unfold dot; rw [mul_sum]; refine sum_congr rfl fun c _ => by ring
              · simp
        _ = ∑ a : Fin d, (y a * y a) * dot y x := by
              simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        _ = dot y y * dot y x := by rw [← sum_mul]; rfl
        _ = dot y x := by rw [hy, one_mul]
    have h2b' :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (y a * y b * y c) * (if a = c then x b else 0) = dot y x := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (y a * y b * y c) * (if a = c then x b else 0)
            = ∑ a : Fin d, ∑ b : Fin d, (y a * y a) * (y b * x b) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]; ring
        _ = ∑ a : Fin d, (y a * y a) * dot y x := by
              refine sum_congr rfl fun a _ => by rw [← mul_sum]; rfl
        _ = dot y y * dot y x := by rw [← sum_mul]; rfl
        _ = dot y x := by rw [hy, one_mul]
    have h2c' :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (y a * y b * y c) * (if b = c then x a else 0) = dot y x := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (y a * y b * y c) * (if b = c then x a else 0)
            = ∑ a : Fin d, ∑ b : Fin d, (y a * x a) * (y b * y b) := by
              refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
              simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]; ring
        _ = ∑ a : Fin d, (y a * x a) * dot y y := by
              refine sum_congr rfl fun a _ => by rw [← mul_sum]; rfl
        _ = dot y x * dot y y := by rw [← sum_mul]; rfl
        _ = dot y x := by rw [hy, mul_one]
    unfold symTrace3
    simp only [mul_add, sum_add_distrib, h2a', h2b', h2c', dot_comm y x]
    ring
  have h4_11 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = b then x c else 0) * (if a = b then y c else 0) = (d : ℝ) * dot x y := by
    calc
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (if a = b then x c else 0) * (if a = b then y c else 0)
          = ∑ a : Fin d, ∑ b : Fin d, if a = b then dot x y else 0 := by
            refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
            split_ifs <;> simp [dot]
      _ = ∑ a : Fin d, dot x y := by simp only [sum_ite_eq, mem_univ, ↓reduceIte]
      _ = (d : ℝ) * dot x y := by simp [sum_const, nsmul_eq_mul]
  have h4_22 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = c then x b else 0) * (if a = c then y b else 0) = (d : ℝ) * dot x y := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    have : ∑ a : Fin d, ∑ b : Fin d, x b * y b = ∑ a : Fin d, dot x y := rfl
    rw [this]
    simp [sum_const, nsmul_eq_mul]
  have h4_33 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if b = c then x a else 0) * (if b = c then y a else 0) = (d : ℝ) * dot x y := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    simp [sum_const, nsmul_eq_mul, ← mul_sum, dot]
  have h4_12 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = b then x c else 0) * (if a = c then y b else 0) = dot x y := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4_13 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = b then x c else 0) * (if b = c then y a else 0) = dot x y := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4_21 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = c then x b else 0) * (if a = b then y c else 0) = dot x y := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4_23 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if a = c then x b else 0) * (if b = c then y a else 0) = dot x y := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4_31 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if b = c then x a else 0) * (if a = b then y c else 0) = dot x y := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4_32 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (if b = c then x a else 0) * (if a = c then y b else 0) = dot x y := by
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    rfl
  have h4 :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, symTrace3 x a b c * symTrace3 y a b c =
        3 * ((d : ℝ) + 2) * dot x y := by
    unfold symTrace3
    simp only [add_mul, mul_add, sum_add_distrib,
      h4_11, h4_22, h4_33, h4_12, h4_13, h4_21, h4_23, h4_31, h4_32]
    ring
  unfold tracelessTensor3
  have hexp :
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
        (x a * x b * x c - symTrace3 x a b c / ((d : ℝ) + 2)) *
          (y a * y b * y c - symTrace3 y a b c / ((d : ℝ) + 2)) =
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a * x b * x c) * (y a * y b * y c)) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a * x b * x c) * symTrace3 y a b c) /
        ((d : ℝ) + 2) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, symTrace3 x a b c * (y a * y b * y c)) /
        ((d : ℝ) + 2) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, symTrace3 x a b c * symTrace3 y a b c) /
        (((d : ℝ) + 2) ^ 2) := by
    have hsplit :
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (x a * x b * x c - symTrace3 x a b c / ((d : ℝ) + 2)) *
            (y a * y b * y c - symTrace3 y a b c / ((d : ℝ) + 2)) =
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a * x b * x c) * (y a * y b * y c)) -
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          ((x a * x b * x c) * symTrace3 y a b c) / ((d : ℝ) + 2)) -
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (symTrace3 x a b c * (y a * y b * y c)) / ((d : ℝ) + 2)) +
        (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (symTrace3 x a b c * symTrace3 y a b c) / (((d : ℝ) + 2) ^ 2)) := by
      simp only [sub_mul, mul_sub, sum_sub_distrib]
      have ha :
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            x a * x b * x c * (symTrace3 y a b c / ((d : ℝ) + 2)) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (x a * x b * x c * symTrace3 y a b c) / ((d : ℝ) + 2) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have hb :
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            symTrace3 x a b c / ((d : ℝ) + 2) * (y a * y b * y c) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (symTrace3 x a b c * (y a * y b * y c)) / ((d : ℝ) + 2) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      have hc :
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            symTrace3 x a b c / ((d : ℝ) + 2) * (symTrace3 y a b c / ((d : ℝ) + 2)) =
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (symTrace3 x a b c * symTrace3 y a b c) / (((d : ℝ) + 2) ^ 2) :=
        sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
          field_simp [hd2]
      rw [ha, hb, hc]
      ring
    rw [hsplit]
    simp only [← sum_div]
  rw [hexp, h1, h2, h3, h4]
  field_simp [hd2]
  ring

theorem gegenbauer_three_quad_eq {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hunit : ∀ x ∈ C, IsUnitVec x) (w : Vec d → ℝ) :
    ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 3 (dot x y) =
      (((d : ℝ) + 2) / ((d : ℝ) - 1)) *
        ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (∑ x ∈ C, w x * tracelessTensor3 x a b c) ^ 2 := by
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hterm (x : Vec d) (hx : x ∈ C) (y : Vec d) (hy : y ∈ C) :
      gegenbauer d 3 (dot x y) =
        (((d : ℝ) + 2) / ((d : ℝ) - 1)) *
          ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            tracelessTensor3 x a b c * tracelessTensor3 y a b c := by
    rw [gegenbauer_three hd, tracelessTensor3_inner_eq (hunit x hx) (hunit y hy)]
    field_simp [hd2, hd1]
  have h1 :
      ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 3 (dot x y) =
        (((d : ℝ) + 2) / ((d : ℝ) - 1)) *
          ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (w x * tracelessTensor3 x a b c) * (w y * tracelessTensor3 y a b c) := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [hterm x hx y hy]
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  rw [h1]
  congr 1
  -- Swap sums: (x, y, a, b, c) -> (a, b, c, x, y)
  let F (a b c : Fin d) (x y : Vec d) : ℝ :=
    (w x * tracelessTensor3 x a b c) * (w y * tracelessTensor3 y a b c)
  calc
    ∑ x ∈ C, ∑ y ∈ C, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, F a b c x y
        = ∑ x ∈ C, ∑ a : Fin d, ∑ y ∈ C, ∑ b : Fin d, ∑ c : Fin d, F a b c x y := by
          exact sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ y ∈ C, ∑ b : Fin d, ∑ c : Fin d, F a b c x y := sum_comm
    _ = ∑ a : Fin d, ∑ x ∈ C, ∑ b : Fin d, ∑ y ∈ C, ∑ c : Fin d, F a b c x y := by
          exact sum_congr rfl fun a _ => sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x ∈ C, ∑ y ∈ C, ∑ c : Fin d, F a b c x y := by
          exact sum_congr rfl fun a _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ x ∈ C, ∑ c : Fin d, ∑ y ∈ C, F a b c x y := by
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
            sum_congr rfl fun x _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ x ∈ C, ∑ y ∈ C, F a b c x y := by
          exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_comm
    _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
          (∑ x ∈ C, w x * tracelessTensor3 x a b c) ^ 2 := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
          simp only [F, pow_two, sum_mul, mul_sum]
          exact sum_comm

theorem gegenbauer_three_psd {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hunit : ∀ x ∈ C, IsUnitVec x) (w : Vec d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d 3 (dot x y) := by
  rw [gegenbauer_three_quad_eq hd hunit w]
  have hpos : 0 ≤ ((d : ℝ) + 2) / ((d : ℝ) - 1) := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    exact div_nonneg (by linarith) (by linarith)
  exact mul_nonneg hpos (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sq_nonneg _)

theorem gegenbauer_psd {d k : ℕ} (hd : 2 ≤ d) (hk : k < 4) {C : Finset (Vec d)}
    (hunit : ∀ x ∈ C, IsUnitVec x) (w : Vec d → ℝ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, w x * w y * gegenbauer d k (dot x y) := by
  match k with
  | 0 => exact gegenbauer_zero_psd C w
  | 1 => exact gegenbauer_one_psd C w
  | 2 => exact gegenbauer_two_psd hd hunit w
  | 3 => exact gegenbauer_three_psd hd hunit w
  | _ + 4 => omega

theorem gegenbauer_double_sum_nonneg {d k : ℕ} (hd : 2 ≤ d) (hk : k < 4)
    {C : Finset (Vec d)} (hunit : ∀ x ∈ C, IsUnitVec x) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, gegenbauer d k (dot x y) := by
  simpa using gegenbauer_psd hd hk hunit (fun _ => 1)

/-! ### Spherical Delsarte linear programming bounds -/

def gegenbauerEval (d m : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ range (m + 1), c k * gegenbauer d k t

theorem gegenbauerEval_one {d m : ℕ} (hd : 2 ≤ d) (c : ℕ → ℝ) :
    gegenbauerEval d m c 1 = ∑ k ∈ range (m + 1), c k := by
  unfold gegenbauerEval
  refine sum_congr rfl fun k _ => ?_
  rw [gegenbauer_eval_one hd k, mul_one]

/-- Degree-1 spherical Delsarte LP bound (valid for every dimension `d`). -/
theorem spherical_delsarte_lp_bound_deg1 {C : Finset (Vec d)} {c : ℕ → ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (hc0 : 0 < c 0) (hc1 : 0 ≤ c 1)
    (hneg : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → gegenbauerEval d 1 c (dot x y) ≤ 0) :
    (C.card : ℝ) ≤ gegenbauerEval d 1 c 1 / c 0 := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero]
    have hf1 : 0 ≤ gegenbauerEval d 1 c 1 := by
      simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
        gegenbauer_zero, gegenbauer_one, mul_one]
      linarith
    exact div_nonneg hf1 hc0.le
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have hpsd0 : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, gegenbauer d 0 (dot x y) := by
    simpa using gegenbauer_zero_psd C (fun _ => 1)
  have hpsd1 : 0 ≤ ∑ x ∈ C, ∑ y ∈ C, gegenbauer d 1 (dot x y) := by
    simpa using gegenbauer_one_psd C (fun _ => 1)
  have hlb :
      c 0 * (C.card : ℝ) ^ 2 ≤
        ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 1 c (dot x y) := by
    have hsum :
        ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 1 c (dot x y) =
          c 0 * (∑ x ∈ C, ∑ y ∈ C, gegenbauer d 0 (dot x y)) +
          c 1 * (∑ x ∈ C, ∑ y ∈ C, gegenbauer d 1 (dot x y)) := by
      simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
        sum_add_distrib, mul_sum]
    have h0 : ∑ x ∈ C, ∑ y ∈ C, gegenbauer d 0 (dot x y) = (C.card : ℝ) ^ 2 := by
      simp [gegenbauer_zero, pow_two]
    rw [hsum, h0]
    nlinarith
  have hub :
      ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 1 c (dot x y) ≤
        (C.card : ℝ) * gegenbauerEval d 1 c 1 := by
    calc
      ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 1 c (dot x y)
          ≤ ∑ x ∈ C, ∑ y ∈ C, if y = x then gegenbauerEval d 1 c 1 else 0 := by
            refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
            by_cases hxy : y = x
            · rw [hxy, hunit x hx]; simp
            · simp only [ite_eq_right hxy]
              exact hneg x hx y hy (Ne.symm hxy)
      _ = (C.card : ℝ) * gegenbauerEval d 1 c 1 := by
            simp [sum_ite_eq', nsmul_eq_mul]
  have hmul : (C.card : ℝ) * c 0 ≤ gegenbauerEval d 1 c 1 := by
    have hsq : c 0 * (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * gegenbauerEval d 1 c 1 := hlb.trans hub
    nlinarith
  exact (le_div_iff₀ hc0).mpr hmul

/-- Degree-3 spherical Delsarte LP bound in multiplicative form (`d ≥ 2`). -/
theorem spherical_delsarte_lp_bound_mul {d : ℕ} (hd : 2 ≤ d)
    {C : Finset (Vec d)} {c : ℕ → ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (hc : ∀ k ∈ range 4, 0 ≤ c k)
    (hneg : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → gegenbauerEval d 3 c (dot x y) ≤ 0) :
    c 0 * (C.card : ℝ) ≤ gegenbauerEval d 3 c 1 := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simp only [card_empty, Nat.cast_zero, mul_zero, gegenbauerEval_one hd]
    exact sum_nonneg fun k hk => hc k hk
  have hcard_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  have h0 : ∑ x ∈ C, ∑ y ∈ C, gegenbauer d 0 (dot x y) = (C.card : ℝ) ^ 2 := by
    simp [gegenbauer_zero, pow_two]
  have hlb :
      c 0 * (C.card : ℝ) ^ 2 ≤
        ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 3 c (dot x y) := by
    calc
      c 0 * (C.card : ℝ) ^ 2
          = c 0 * ∑ x ∈ C, ∑ y ∈ C, gegenbauer d 0 (dot x y) := by rw [h0]
      _ ≤ ∑ k ∈ range 4, c k * ∑ x ∈ C, ∑ y ∈ C, gegenbauer d k (dot x y) :=
            single_le_sum
              (fun k hk => mul_nonneg (hc k hk)
                (gegenbauer_double_sum_nonneg hd (mem_range.mp hk) hunit))
              (mem_range.mpr (by omega))
      _ = ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 3 c (dot x y) := by
            unfold gegenbauerEval
            simp only [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun x _ => ?_
            exact sum_comm
  have hub :
      ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 3 c (dot x y) ≤
        (C.card : ℝ) * gegenbauerEval d 3 c 1 := by
    calc
      ∑ x ∈ C, ∑ y ∈ C, gegenbauerEval d 3 c (dot x y)
          ≤ ∑ x ∈ C, ∑ y ∈ C, if y = x then gegenbauerEval d 3 c 1 else 0 := by
            refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
            by_cases hxy : y = x
            · rw [hxy, hunit x hx]; simp
            · simp only [ite_eq_right hxy]
              exact hneg x hx y hy (Ne.symm hxy)
      _ = (C.card : ℝ) * gegenbauerEval d 3 c 1 := by
            simp [sum_ite_eq', nsmul_eq_mul]
  have hsq : c 0 * (C.card : ℝ) ^ 2 ≤ (C.card : ℝ) * gegenbauerEval d 3 c 1 := hlb.trans hub
  nlinarith

/-- Degree-≤ 3 spherical Delsarte LP upper bound (`d ≥ 2`). -/
theorem spherical_delsarte_lp_bound {d : ℕ} (hd : 2 ≤ d)
    {C : Finset (Vec d)} {c : ℕ → ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (hc0 : 0 < c 0) (hc : ∀ k ∈ range 4, 0 ≤ c k)
    (hneg : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → gegenbauerEval d 3 c (dot x y) ≤ 0) :
    (C.card : ℝ) ≤ gegenbauerEval d 3 c 1 / c 0 := by
  apply (le_div_iff₀ hc0).mpr
  simpa [mul_comm] using spherical_delsarte_lp_bound_mul hd hunit hc hneg

/-- Spherical Delsarte LP bound for `s`-spherical codes (`⟨x, y⟩ ≤ s`). -/
theorem spherical_delsarte_lp_bound_of_le {d : ℕ} (hd : 2 ≤ d)
    {C : Finset (Vec d)} {s : ℝ} {c : ℕ → ℝ}
    (hC : IsSphericalCode C s)
    (hc0 : 0 < c 0) (hc : ∀ k ∈ range 4, 0 ≤ c k)
    (hneg : ∀ t : ℝ, -1 ≤ t → t ≤ s → gegenbauerEval d 3 c t ≤ 0) :
    (C.card : ℝ) ≤ gegenbauerEval d 3 c 1 / c 0 :=
  spherical_delsarte_lp_bound hd hC.1 hc0 hc fun x hx y hy hxy =>
    hneg (dot x y) (neg_one_le_dot_of_unit (hC.1 x hx) (hC.1 y hy)) (hC.2 x hx y hy hxy)

/-- Spherical Delsarte LP bound for `μ`-equiangular / bounded-coherence codes (`|⟨x, y⟩| ≤ μ`). -/
theorem spherical_delsarte_lp_bound_of_abs_le {d : ℕ} (hd : 2 ≤ d)
    {C : Finset (Vec d)} {μ : ℝ} {c : ℕ → ℝ}
    (hC : IsEquiangularCode C μ)
    (hc0 : 0 < c 0) (hc : ∀ k ∈ range 4, 0 ≤ c k)
    (hneg : ∀ t : ℝ, |t| ≤ μ → gegenbauerEval d 3 c t ≤ 0) :
    (C.card : ℝ) ≤ gegenbauerEval d 3 c 1 / c 0 :=
  spherical_delsarte_lp_bound hd hC.1 hc0 hc fun x hx y hy hxy =>
    hneg (dot x y) (hC.2 x hx y hy hxy)

/-! ### Classical LP specializations: Simplex, Rankin/Orthoplex, Welch, and Antipodal Welch bounds -/

/-- General negative-inner-product spherical code bound (`s < 0 ⟹ |C| ≤ 1 - 1/s`). -/
theorem spherical_code_neg_bound {C : Finset (Vec d)} {s : ℝ}
    (hC : IsSphericalCode C s) (hs : s < 0) :
    (C.card : ℝ) ≤ (1 - s) / (-s) := by
  let c : ℕ → ℝ := fun k => if k = 0 then -s else if k = 1 then 1 else 0
  have heval (t : ℝ) : gegenbauerEval d 1 c t = t - s := by
    simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
      gegenbauer_zero, gegenbauer_one, c]
    norm_num
    ring
  have hb := spherical_delsarte_lp_bound_deg1 (C := C) (c := c) hC.1
    (by simp [c]; linarith) (by simp [c])
    (fun x hx y hy hxy => by rw [heval]; linarith [hC.2 x hx y hy hxy])
  simpa [heval 1, c] using hb

/-- Simplex bound (real form): `⟨x, y⟩ ≤ -1/d ⟹ |C| ≤ d + 1`. -/
theorem simplex_bound_real {d : ℕ} (hd : 1 ≤ d) {C : Finset (Vec d)}
    (hC : IsSphericalCode C (-(1 / (d : ℝ)))) :
    (C.card : ℝ) ≤ (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : -(1 / (d : ℝ)) < 0 := by
    have : 0 < 1 / (d : ℝ) := div_pos one_pos hd_pos
    linarith
  have hb := spherical_code_neg_bound hC hs
  have hsimp : (1 - -(1 / (d : ℝ))) / -(-(1 / (d : ℝ))) = (d : ℝ) + 1 := by
    field_simp [hd_pos.ne']
    ring
  rw [hsimp] at hb
  exact hb

/-- Simplex bound (natural number form): `⟨x, y⟩ ≤ -1/d ⟹ |C| ≤ d + 1`. -/
theorem simplex_bound_nat {d : ℕ} (hd : 1 ≤ d) {C : Finset (Vec d)}
    (hC : IsSphericalCode C (-(1 / (d : ℝ)))) :
    C.card ≤ d + 1 := by
  exact_mod_cast simplex_bound_real hd hC

/-- Rankin / orthoplex bound (real form): `⟨x, y⟩ ≤ 0 ⟹ |C| ≤ 2d` (`d ≥ 2`). -/
theorem rankin_orthoplex_bound_real {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hC : IsSphericalCode C 0) :
    (C.card : ℝ) ≤ 2 * (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℕ → ℝ := fun k =>
    if k = 0 then 1 / (d : ℝ)
    else if k = 1 then 1
    else if k = 2 then ((d : ℝ) - 1) / (d : ℝ)
    else 0
  have heval (t : ℝ) : gegenbauerEval d 3 c t = t * (t + 1) := by
    simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
      gegenbauer_zero, gegenbauer_one, gegenbauer_two hd, c]
    norm_num
    field_simp [hd_pos.ne', hd1]
    ring
  have hc0 : 0 < c 0 := by simp only [c, ↓reduceIte]; exact div_pos one_pos hd_pos
  have hc : ∀ k ∈ range 4, 0 ≤ c k := by
    intro k _
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [c]
    split_ifs <;> try linarith
    · exact div_nonneg zero_le_one hd_pos.le
    · exact div_nonneg (by linarith) hd_pos.le
  have hb := spherical_delsarte_lp_bound_of_le hd hC hc0 hc (fun t ht1 ht0 => by
    rw [heval]
    exact mul_nonpos_of_nonpos_of_nonneg ht0 (by linarith))
  have hsimp : gegenbauerEval d 3 c 1 / c 0 = 2 * (d : ℝ) := by
    rw [heval 1]
    simp only [c, ↓reduceIte]
    field_simp [hd_pos.ne']
    ring
  rw [hsimp] at hb
  exact hb

/-- Rankin / orthoplex bound (natural number form): `⟨x, y⟩ ≤ 0 ⟹ |C| ≤ 2d` (`d ≥ 2`). -/
theorem rankin_orthoplex_bound_nat {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hC : IsSphericalCode C 0) :
    C.card ≤ 2 * d := by
  exact_mod_cast rankin_orthoplex_bound_real hd hC

/-- Delsarte–Goethals–Seidel / Rankin relative bound for bounded-coherence codes
(`|⟨x, y⟩| ≤ μ` with `d μ² < 1 ⟹ |C| ≤ d(1 - μ²) / (1 - d μ²)`).
See `welch_coherence_lower_bound` for the rearranged Welch coherence lower bound. -/
theorem welch_equiangular_bound {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)} {μ : ℝ}
    (hC : IsEquiangularCode C μ) (hμ : (d : ℝ) * μ ^ 2 < 1) :
    (C.card : ℝ) ≤ (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℕ → ℝ := fun k =>
    if k = 0 then (1 - (d : ℝ) * μ ^ 2) / (d : ℝ)
    else if k = 2 then ((d : ℝ) - 1) / (d : ℝ)
    else 0
  have heval (t : ℝ) : gegenbauerEval d 3 c t = t ^ 2 - μ ^ 2 := by
    simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
      gegenbauer_zero, gegenbauer_two hd, c]
    norm_num
    field_simp [hd_pos.ne', hd1]
    ring
  have hc0 : 0 < c 0 := by
    simp only [c, ↓reduceIte]
    exact div_pos (by linarith) hd_pos
  have hc : ∀ k ∈ range 4, 0 ≤ c k := by
    intro k _
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [c]
    split_ifs <;> try linarith
    · exact div_nonneg (by linarith) hd_pos.le
    · exact div_nonneg (by linarith) hd_pos.le
  have hb := spherical_delsarte_lp_bound_of_abs_le hd hC hc0 hc (fun t ht => by
    rw [heval]
    have habs := abs_le.mp ht
    nlinarith)
  have hsimp :
      gegenbauerEval d 3 c 1 / c 0 = (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
    rw [heval 1]
    simp only [c, ↓reduceIte]
    have hden : 1 - (d : ℝ) * μ ^ 2 ≠ 0 := by linarith
    field_simp [hd_pos.ne', hden]
  rw [hsimp] at hb
  exact hb

/-- Welch coherence lower bound: for `N > d ≥ 2` unit vectors with `|⟨x, y⟩| ≤ μ`,
`μ² ≥ (N - d) / (d (N - 1))`. -/
theorem welch_coherence_lower_bound {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)} {μ : ℝ}
    (hC : IsEquiangularCode C μ) (hN : d < C.card) :
    ((C.card : ℝ) - (d : ℝ)) / ((d : ℝ) * ((C.card : ℝ) - 1)) ≤ μ ^ 2 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hN_gt : (d : ℝ) < (C.card : ℝ) := by exact_mod_cast hN
  have hN1_pos : (0 : ℝ) < (C.card : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden_pos : (0 : ℝ) < (d : ℝ) * ((C.card : ℝ) - 1) := mul_pos hd_pos hN1_pos
  rw [div_le_iff₀ hden_pos]
  by_cases hμ : (d : ℝ) * μ ^ 2 < 1
  · have hb := welch_equiangular_bound hd hC hμ
    have h1 : (C.card : ℝ) * (1 - (d : ℝ) * μ ^ 2) ≤ (d : ℝ) * (1 - μ ^ 2) :=
      (le_div_iff₀ (by linarith)).mp hb
    nlinarith
  · have hμ' : 1 ≤ (d : ℝ) * μ ^ 2 := le_of_not_gt hμ
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith

/-- Orthonormal bound (`μ = 0 ⟹ |C| ≤ d`) as the `μ = 0` specialization of Welch. -/
theorem orthonormal_card_bound {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)}
    (hC : IsEquiangularCode C 0) :
    C.card ≤ d := by
  have hb := welch_equiangular_bound hd hC (by norm_num)
  have hb' : (C.card : ℝ) ≤ (d : ℝ) := by simpa using hb
  exact_mod_cast hb'

/-- Degree-3 antipodal Welch bound: if distinct vectors in `C` satisfy either `⟨x, y⟩ = -1`
or `|⟨x, y⟩| ≤ μ` with `d μ² < 1`, then `|C| ≤ 2d(1 - μ²) / (1 - d μ²)`. -/
theorem antipodal_welch_bound {d : ℕ} (hd : 2 ≤ d) {C : Finset (Vec d)} {μ : ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (hpair : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → dot x y = -1 ∨ |dot x y| ≤ μ)
    (hμ : (d : ℝ) * μ ^ 2 < 1) :
    (C.card : ℝ) ≤ 2 * (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd2_pos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℕ → ℝ := fun k =>
    if k = 0 then (1 - (d : ℝ) * μ ^ 2) / (d : ℝ)
    else if k = 1 then 3 / ((d : ℝ) + 2) - μ ^ 2
    else if k = 2 then ((d : ℝ) - 1) / (d : ℝ)
    else if k = 3 then ((d : ℝ) - 1) / ((d : ℝ) + 2)
    else 0
  have heval (t : ℝ) : gegenbauerEval d 3 c t = (t + 1) * (t ^ 2 - μ ^ 2) := by
    simp only [gegenbauerEval, sum_range_succ, sum_range_zero, zero_add,
      gegenbauer_zero, gegenbauer_one, gegenbauer_two hd, gegenbauer_three hd, c]
    norm_num
    field_simp [hd_pos.ne', hd2_pos.ne', hd1]
    ring
  have hc0 : 0 < c 0 := by
    simp only [c, ↓reduceIte]
    exact div_pos (by linarith) hd_pos
  have hc1 : 0 ≤ 3 / ((d : ℝ) + 2) - μ ^ 2 := by
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlt : μ ^ 2 < 1 / (d : ℝ) := (lt_div_iff₀' hd_pos).mpr hμ
    have hle : 1 / (d : ℝ) ≤ 3 / ((d : ℝ) + 2) := by
      rw [div_le_div_iff₀ hd_pos hd2_pos]
      linarith
    linarith
  have hc : ∀ k ∈ range 4, 0 ≤ c k := by
    intro k _
    have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [c]
    split_ifs <;> try linarith
    · exact div_nonneg (by linarith) hd_pos.le
    · exact div_nonneg (by linarith) hd_pos.le
    · exact div_nonneg (by linarith) hd2_pos.le
  have hb := spherical_delsarte_lp_bound hd hunit hc0 hc (fun x hx y hy hxy => by
    rw [heval]
    rcases hpair x hx y hy hxy with hant | hbd
    · rw [hant]; norm_num
    · have ht1 : -1 ≤ dot x y := neg_one_le_dot_of_unit (hunit x hx) (hunit y hy)
      have habs := abs_le.mp hbd
      have hsq : (dot x y) ^ 2 ≤ μ ^ 2 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  have hsimp :
      gegenbauerEval d 3 c 1 / c 0 =
        2 * (d : ℝ) * (1 - μ ^ 2) / (1 - (d : ℝ) * μ ^ 2) := by
    rw [heval 1]
    simp only [c, ↓reduceIte]
    have hden : 1 - (d : ℝ) * μ ^ 2 ≠ 0 := by linarith
    field_simp [hd_pos.ne', hden]
    ring
  rw [hsimp] at hb
  exact hb

/-! ### Gerzon's absolute bound for equiangular lines -/

/-- Upper-triangular coordinate index type of cardinality `d(d+1)/2`. -/
abbrev UpperTri (d : ℕ) := { p : Fin d × Fin d // p.1 ≤ p.2 }

theorem card_upperTri (d : ℕ) : Fintype.card (UpperTri d) = d * (d + 1) / 2 := by
  induction d with
  | zero => simp
  | succ n ih =>
    have hcard :
        Fintype.card (UpperTri (n + 1)) = Fintype.card (UpperTri n) + (n + 1) := by
      let f : UpperTri (n + 1) → UpperTri n ⊕ Fin (n + 1) := fun ⟨⟨i, j⟩, hij⟩ =>
        if hj : j.val < n then
          Sum.inl ⟨⟨⟨i.val, lt_of_le_of_lt hij hj⟩, ⟨j.val, hj⟩⟩, hij⟩
        else
          Sum.inr i
      let g : UpperTri n ⊕ Fin (n + 1) → UpperTri (n + 1) := fun s =>
        match s with
        | Sum.inl ⟨⟨i, j⟩, hij⟩ => ⟨⟨i.castSucc, j.castSucc⟩, hij⟩
        | Sum.inr i => ⟨⟨i, Fin.last n⟩, Fin.le_last i⟩
      have hfg : Function.LeftInverse g f := by
        rintro ⟨⟨i, j⟩, hij⟩
        dsimp only [f]
        split_ifs with hj
        · rfl
        · have hj_eq : j = Fin.last n := by
            ext
            simp only [Fin.val_last]
            omega
          subst hj_eq
          rfl
      have hgf : Function.RightInverse g f := by
        rintro (⟨⟨i, j⟩, hij⟩ | i)
        · dsimp only [f, g]
          simp
        · dsimp only [f, g]
          simp
      rw [Fintype.card_congr ⟨f, g, hfg, hgf⟩, Fintype.card_sum, Fintype.card_fin]
    rw [hcard, ih]
    have hmul : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega : 0 < 2)]

/-- Upper-triangular rank-one projection vector `(x_a x_b)_{a ≤ b}` in `ℝ^{d(d+1)/2}`. -/
def rankOneUpper (x : Vec d) : UpperTri d → ℝ :=
  fun p => x p.1.1 * x p.1.2

/-- Gerzon's absolute bound: a set of unit vectors in `ℝ^d` with constant squared
inner product `⟨x, y⟩² = α < 1` for all distinct `x, y` has cardinality at most `d(d+1)/2`. -/
theorem gerzon_equiangular_bound {C : Finset (Vec d)} {α : ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (heq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (dot x y) ^ 2 = α)
    (hα_lt : α < 1) :
    C.card ≤ d * (d + 1) / 2 := by
  by_cases hle1 : C.card ≤ 1
  · by_cases hd0 : d = 0
    · subst hd0
      have hne : ¬ C.Nonempty := by
        rintro ⟨x, hx⟩
        have h1 := hunit x hx
        simp [IsUnitVec, dot] at h1
      rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
    · have : 1 ≤ d * (d + 1) / 2 := by
        have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        have : 2 ≤ d * (d + 1) := by nlinarith
        omega
      omega
  have hα_nonneg : 0 ≤ α := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    rw [← heq x hx y hy hxy]
    exact sq_nonneg _
  -- Linear independence of `{rankOneUpper x | x ∈ C}` in `UpperTri d → ℝ`.
  have hli : LinearIndependent ℝ (fun x : C => rankOneUpper x.1) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    -- Extend `g` to `w : Vec d → ℝ` vanishing outside `C`.
    let w : Vec d → ℝ := fun x => if hx : x ∈ C then g ⟨x, hx⟩ else 0
    have hzero (a b : Fin d) : ∑ x ∈ C, w x * (x a * x b) = 0 := by
      have hsym (p : UpperTri d) : ∑ x ∈ C, w x * (x p.1.1 * x p.1.2) = 0 := by
        have hgp := congrFun hg p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          rankOneUpper] at hgp
        rw [← hgp]
        rw [← Finset.sum_attach C (fun x => w x * (x p.1.1 * x p.1.2))]
        refine sum_congr rfl fun x _ => ?_
        simp [w, x.2]
      by_cases hab : a ≤ b
      · exact hsym ⟨(a, b), hab⟩
      · have hba : b ≤ a := le_of_not_ge hab
        have := hsym ⟨(b, a), hba⟩
        simpa [mul_comm] using this
    have hfrob : ∑ x ∈ C, ∑ y ∈ C, w x * w y * (dot x y) ^ 2 = 0 := by
      rw [tensor_square_frobenius_eq]
      exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by rw [hzero a b, zero_pow two_ne_zero]
    have hsplit :
        ∑ x ∈ C, ∑ y ∈ C, w x * w y * (dot x y) ^ 2 =
          (1 - α) * (∑ x ∈ C, (w x) ^ 2) + α * (∑ x ∈ C, w x) ^ 2 := by
      have hpair (x : Vec d) (hx : x ∈ C) (y : Vec d) (hy : y ∈ C) :
          w x * w y * (dot x y) ^ 2 =
            (if y = x then (1 - α) * (w x) ^ 2 else 0) + α * (w x * w y) := by
        by_cases hxy : y = x
        · rw [hxy, hunit x hx]
          simp only [↓reduceIte, one_pow]
          ring
        · rw [ite_eq_right hxy, heq x hx y hy (Ne.symm hxy)]
          ring
      calc
        ∑ x ∈ C, ∑ y ∈ C, w x * w y * (dot x y) ^ 2
            = ∑ x ∈ C, ∑ y ∈ C,
                ((if y = x then (1 - α) * (w x) ^ 2 else 0) + α * (w x * w y)) :=
              sum_congr rfl fun x hx => sum_congr rfl fun y hy => hpair x hx y hy
        _ = (∑ x ∈ C, ∑ y ∈ C, if y = x then (1 - α) * (w x) ^ 2 else 0) +
              (∑ x ∈ C, ∑ y ∈ C, α * (w x * w y)) := by
              simp only [sum_add_distrib]
        _ = (1 - α) * (∑ x ∈ C, (w x) ^ 2) + α * (∑ x ∈ C, w x) ^ 2 := by
              simp only [sum_ite_eq', pow_two, sum_mul, mul_sum]
              congr 1
              · refine sum_congr rfl fun x hx => by simp [hx]
              · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    rw [hsplit] at hfrob
    have hsum_sq : ∑ x ∈ C, (w x) ^ 2 = 0 := by
      have h1 : 0 ≤ (1 - α) * (∑ x ∈ C, (w x) ^ 2) :=
        mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
      have h2 : 0 ≤ α * (∑ x ∈ C, w x) ^ 2 := mul_nonneg hα_nonneg (sq_nonneg _)
      have h3 : (1 - α) * (∑ x ∈ C, (w x) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left (by linarith)
    intro x
    have hwx0 : (w x.1) ^ 2 = 0 :=
      (sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg (w y)).mp hsum_sq x.1 x.2
    have hwx : w x.1 = 0 := sq_eq_zero_iff.mp hwx0
    simpa [w, x.2] using hwx
  have hcard_le := hli.fintype_card_le_finrank
  simp only [Fintype.card_coe, Module.finrank_pi, card_upperTri] at hcard_le
  exact hcard_le

/-- Gerzon's bound stated in terms of `|⟨x, y⟩| = μ` with `μ < 1`. -/
theorem gerzon_equiangular_bound_abs {C : Finset (Vec d)} {μ : ℝ}
    (hunit : ∀ x ∈ C, IsUnitVec x)
    (heq : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → |dot x y| = μ)
    (hμ : μ < 1) :
    C.card ≤ d * (d + 1) / 2 := by
  by_cases hle1 : C.card ≤ 1
  · exact gerzon_equiangular_bound (α := 0) hunit (fun x hx y hy hxy => by
      have : 1 < C.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hxy⟩
      omega) zero_lt_one
  · obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
    have hμ0 : 0 ≤ μ := by rw [← heq x hx y hy hxy]; exact abs_nonneg _
    have hμsq : μ ^ 2 < 1 := by nlinarith
    exact gerzon_equiangular_bound hunit (fun u hu v hv huv => by
      have hsq := congrArg (fun r : ℝ => r ^ 2) (heq u hu v hv huv)
      simpa [sq_abs] using hsq) hμsq

end
end DelsarteSphericalLP
