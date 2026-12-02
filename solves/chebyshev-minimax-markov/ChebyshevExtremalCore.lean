import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev minimax extremality and derivative inequalities

This module packages and extends Mathlib's Chebyshev extremality lemmas
(`Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal` and `RootsExtrema`).

Among real monic polynomials of positive degree `n`, the unique minimizer of the
uniform norm on `[-1, 1]` is the normalized Chebyshev polynomial of the first kind.
Its factorization at the cosine nodes gives the optimal nodal polynomial (the general
interpolation remainder formula for smooth functions is not formalized here). For
polynomials of degree at most `n`, this gives the exact uniform error of Lagrange
interpolation at the `n` zeros.

The Bernstein and Markov inequalities for the Chebyshev polynomial follow from
the sine multiple-angle formula and the endpoint derivative. For arbitrary bounded
polynomials we also give the exterior growth estimate, the endpoint Markov inequality,
and the Markov inequality throughout the interval in degree at most two.
-/

noncomputable section

namespace ChebyshevExtremalCore

open Polynomial
open Polynomial.Chebyshev hiding C
open Real

/-- The uniform norm of a real polynomial on the closed unit interval. -/
abbrev intervalNorm (P : ℝ[X]) : ℝ :=
  sSup ((fun x ↦ |P.eval x|) '' Set.Icc (-1 : ℝ) 1)

private lemma intervalNorm_isGreatest (P : ℝ[X]) :
    IsGreatest ((fun x ↦ |P.eval x|) '' Set.Icc (-1 : ℝ) 1) (intervalNorm P) :=
  (isCompact_Icc.image P.continuous.abs).isGreatest_sSup
    ((Set.nonempty_Icc.mpr (by norm_num)).image _)

/-- Multiplication by a real constant scales the uniform norm by its absolute value. -/
theorem intervalNorm_C_mul (a : ℝ) (Q : ℝ[X]) :
    intervalNorm (C a * Q) = |a| * intervalNorm Q := by
  have hQ := intervalNorm_isGreatest Q
  have haQ := intervalNorm_isGreatest (C a * Q)
  obtain ⟨x, hx, hmax⟩ := haQ.1
  obtain ⟨y, hy, hmax'⟩ := hQ.1
  apply le_antisymm
  · rw [← hmax]
    simpa [abs_mul] using
      mul_le_mul_of_nonneg_left (hQ.2 (Set.mem_image_of_mem _ hx)) (abs_nonneg a)
  · rw [← hmax']
    simpa [abs_mul] using haQ.2 (Set.mem_image_of_mem _ hy)

/-- The extrema in decreasing order, indexed from zero through the degree. -/
def chebyshevExtremum (n k : ℕ) : ℝ := cos (k * π / n)

theorem chebyshevExtremum_mem_Icc (n k : ℕ) : chebyshevExtremum n k ∈ Set.Icc (-1) 1 :=
  cos_mem_Icc _

/-- The extrema carry alternating values, beginning with one. -/
theorem eval_T_chebyshevExtremum {n k : ℕ} (hk : k ≤ n) :
    (T ℝ n).eval (chebyshevExtremum n k) = (-1) ^ k :=
  eval_T_real_node (Finset.mem_Iic.mpr hk)

/-- The Chebyshev polynomial with the monic normalization for positive degree. -/
def monicChebyshev (n : ℕ) : ℝ[X] := C ((2 : ℝ) ^ (1 - (n : ℤ))) * T ℝ n

private lemma scale_eq_inv {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (1 - (n : ℤ)) = ((2 : ℝ) ^ (n - 1))⁻¹ := by
  rw [show (1 - (n : ℤ)) = -((n - 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]

theorem monicChebyshev_monic {n : ℕ} (hn : 1 ≤ n) : (monicChebyshev n).Monic := by
  simp [Monic, monicChebyshev, leadingCoeff_mul, scale_eq_inv hn]

theorem monicChebyshev_natDegree {n : ℕ} (_hn : 1 ≤ n) :
    (monicChebyshev n).natDegree = n := by
  rw [monicChebyshev, natDegree_C_mul (by positivity), natDegree_T, Int.natAbs_natCast]

/-- The alternating bound is attained at the right endpoint. -/
theorem monicChebyshev_sup_norm_eq {n : ℕ} (_hn : 1 ≤ n) :
    intervalNorm (monicChebyshev n) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  have hm := intervalNorm_isGreatest (monicChebyshev n)
  obtain ⟨x, hx, he⟩ := hm.1
  apply le_antisymm
  · rw [← he]
    simpa [monicChebyshev, abs_mul] using
      mul_le_mul_of_nonneg_left (abs_eval_T_real_le_one n (abs_le.mpr hx))
        (show 0 ≤ (2 : ℝ) ^ (1 - (n : ℤ)) by positivity)
  · have h := hm.2 (Set.mem_image_of_mem (fun y ↦ |(monicChebyshev n).eval y|)
        (show (1 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num))
    simpa [monicChebyshev] using h

/-- Equality in the leading coefficient bound singles out the minimizer. -/
theorem eq_monicChebyshev_of_sup_norm_le {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hm : P.Monic) (hd : P.natDegree = n)
    (h : intervalNorm P ≤ (2 : ℝ) ^ (1 - (n : ℤ))) : P = monicChebyshev n := by
  let a := (2 : ℝ) ^ (n - 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hd' : (C a * P).degree ≤ n := by
    rw [degree_mul, degree_C ha.ne', zero_add, degree_eq_natDegree hm.ne_zero, hd]
  have hb (x : ℝ) (hx : x ∈ Set.Icc (-1) 1) : |(C a * P).eval x| ≤ 1 := by
    have hx' := ((intervalNorm_isGreatest P).2 (Set.mem_image_of_mem _ hx)).trans h
    rw [scale_eq_inv hn] at hx'
    change |P.eval x| ≤ a⁻¹ at hx'
    simpa [abs_mul, abs_of_pos ha, ha.ne'] using mul_le_mul_of_nonneg_left hx' ha.le
  have hc : (C a * P).coeff n = a := by
    rw [coeff_C_mul, ← hd, hm.coeff_natDegree, mul_one]
  have he := (coeff_eq_iff_of_forall_abs_le_one hd' hb).mp hc
  rw [monicChebyshev, scale_eq_inv hn, ← he, ← mul_assoc, ← Polynomial.C_mul]
  simp [a]

/-- Every monic polynomial has uniform norm at least the Chebyshev value. -/
theorem chebyshev_minimax_monic {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hm : P.Monic) (hd : P.natDegree = n) :
    (2 : ℝ) ^ (1 - (n : ℤ)) ≤ intervalNorm P := by
  by_contra! h
  rw [eq_monicChebyshev_of_sup_norm_le hn hm hd h.le, monicChebyshev_sup_norm_eq hn] at h
  exact lt_irrefl _ h

/-- Some point of the interval witnesses the minimax lower bound. -/
theorem chebyshev_minimax_monic_pointwise {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hm : P.Monic) (hd : P.natDegree = n) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, (2 : ℝ) ^ (1 - (n : ℤ)) ≤ |P.eval x| := by
  obtain ⟨x, hx, he⟩ := (intervalNorm_isGreatest P).1
  exact ⟨x, hx, (chebyshev_minimax_monic hn hm hd).trans_eq he.symm⟩

/-! ## The optimal nodal factor -/

/-- The zeros of the Chebyshev polynomial of the first kind. -/
def chebyshevNode (n : ℕ) (k : Fin n) : ℝ :=
  cos ((2 * (k : ℝ) + 1) * π / (2 * n))

theorem eval_T_chebyshevNode (n : ℕ) (k : Fin n) : (T ℝ n).eval (chebyshevNode n k) = 0 := by
  apply (mem_roots (T_ne_zero ℝ n)).mp
  rw [roots_T_real, Finset.mem_val]
  exact Finset.mem_image.mpr ⟨k.val, Finset.mem_range.mpr k.isLt, rfl⟩

/-- The monic nodal factor for interpolation at the Chebyshev zeros. -/
def chebyshevNodalPoly (n : ℕ) : ℝ[X] := ∏ k : Fin n, (X - C (chebyshevNode n k))

theorem chebyshevNodalPoly_eq_monicChebyshev {n : ℕ} (hn : 1 ≤ n) :
    chebyshevNodalPoly n = monicChebyshev n := by
  classical
  let f (k : ℕ) := cos ((2 * (k : ℝ) + 1) * π / (2 * n))
  have hinj : Set.InjOn f (Finset.range n) :=
    (Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n)
  have hr : (monicChebyshev n).roots = ((Finset.range n).image f).val := by
    rw [monicChebyshev, roots_C_mul _ (by positivity)]
    exact roots_T_real n
  have hc : (monicChebyshev n).roots.card = (monicChebyshev n).natDegree := by
    rw [hr, monicChebyshev_natDegree hn, ← Finset.card_def,
      Finset.card_image_of_injOn hinj, Finset.card_range]
  have he := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monicChebyshev_monic hn) hc
  rw [hr] at he
  change (∏ x ∈ (Finset.range n).image f, (X - C x)) = monicChebyshev n at he
  rw [Finset.prod_image hinj] at he
  exact (Fin.prod_univ_eq_prod_range (fun k ↦ X - C (f k)) n).trans he

/-- The exact nodal factor at an arbitrary real argument. -/
theorem chebyshevNode_prod_eq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∏ k : Fin n, (x - chebyshevNode n k) = (2 : ℝ) ^ (1 - (n : ℤ)) * (T ℝ n).eval x := by
  simpa [chebyshevNodalPoly, monicChebyshev, eval_prod] using
    congrArg (eval x) (chebyshevNodalPoly_eq_monicChebyshev hn)

theorem chebyshevNodalPoly_sup_norm_eq {n : ℕ} (hn : 1 ≤ n) :
    intervalNorm (chebyshevNodalPoly n) = (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [chebyshevNodalPoly_eq_monicChebyshev hn, monicChebyshev_sup_norm_eq hn]

/-- The lower bound holds for arbitrary real nodes, including repetitions. -/
theorem nodalPoly_minimax_lower_bound {n : ℕ} (hn : 1 ≤ n) (t : Fin n → ℝ) :
    (2 : ℝ) ^ (1 - (n : ℤ)) ≤ intervalNorm (∏ k, (X - C (t k))) := by
  apply chebyshev_minimax_monic hn (monic_prod_X_sub_C t _)
  simp [natDegree_prod_of_monic, monic_X_sub_C]

/-- The cosine nodes are pairwise distinct. -/
theorem chebyshevNode_injective (n : ℕ) : Function.Injective (chebyshevNode n) := by
  intro i j h
  exact Fin.ext (((Finset.range n).nodup_map_iff_injOn.mp (roots_T_real_nodup n))
    (Finset.mem_range.mpr i.isLt) (Finset.mem_range.mpr j.isLt) h)

/-- Interpolation at the first-kind Chebyshev zeros. -/
def chebyshevInterpolant (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (chebyshevNode n) (fun k ↦ f (chebyshevNode n k))

/-- Up to degree `n`, the interpolation error is exactly the top coefficient
times the monic Chebyshev polynomial. -/
theorem chebyshev_interpolation_error {P : ℝ[X]} {n : ℕ} (hn : 1 ≤ n) (hd : P.degree ≤ n) :
    P - chebyshevInterpolant n P.eval = C (P.coeff n) * monicChebyshev n := by
  let Q := monicChebyshev n
  have hQ : Q.natDegree = n := monicChebyshev_natDegree hn
  have hdeg : (P - C (P.coeff n) * Q).degree < n := by
    apply (degree_lt_iff_coeff_zero _ _).2
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    obtain rfl | hlt := hm.eq_or_lt
    · have hc : Q.coeff n = 1 := hQ ▸ (show Q.coeff Q.natDegree = 1 from
        (monicChebyshev_monic hn).coeff_natDegree)
      rw [hc, mul_one, sub_self]
    · rw [coeff_eq_zero_of_degree_lt (hd.trans_lt (by exact_mod_cast hlt)),
        coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hlt), mul_zero, sub_zero]
  suffices P - C (P.coeff n) * Q = chebyshevInterpolant n P.eval by
    change P - chebyshevInterpolant n P.eval = C (P.coeff n) * Q
    rw [← this, sub_sub_cancel]
  apply Lagrange.eq_interpolate_of_eval_eq _ (chebyshevNode_injective n).injOn (by simpa using hdeg)
  intro i hi
  have hz : Q.eval (chebyshevNode n i) = 0 := by
    rw [show Q = chebyshevNodalPoly n from (chebyshevNodalPoly_eq_monicChebyshev hn).symm]
    exact Lagrange.eval_nodal_at_node hi
  simp [hz]

/-- Exact uniform interpolation error for polynomials of degree at most `n`. -/
theorem chebyshev_interpolation_error_sup_norm {P : ℝ[X]} {n : ℕ}
    (hn : 1 ≤ n) (hd : P.degree ≤ n) :
    intervalNorm (P - chebyshevInterpolant n P.eval) =
      |P.coeff n| * (2 : ℝ) ^ (1 - (n : ℤ)) := by
  rw [chebyshev_interpolation_error hn hd, intervalNorm_C_mul, monicChebyshev_sup_norm_eq hn]

/-! ## Endpoint and interior derivative bounds -/

theorem chebyshev_derivative_eval_one (n : ℕ) :
    (derivative (T ℝ n)).eval 1 = (n : ℝ) ^ 2 := by
  simpa using derivative_T_eval_one (R := ℝ) n

theorem abs_chebyshev_derivative_eval_neg_one (n : ℕ) :
    |(derivative (T ℝ n)).eval (-1)| = (n : ℝ) ^ 2 := by
  simp [T_derivative_eq_U, U_eval_neg_one, abs_mul, sq]

/-- Markov's bound for the first-kind Chebyshev polynomial on the closed interval. -/
theorem chebyshev_markov (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |(derivative (T ℝ n)).eval x| ≤ (n : ℝ) ^ 2 := by
  simpa [chebyshev_derivative_eval_one] using
    abs_iterate_derivative_T_real_le n 1 (abs_le.mpr hx)

/-- Bernstein's interior derivative bound from the sine multiple-angle formula. -/
theorem chebyshev_bernstein (n : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1) :
    |(derivative (T ℝ n)).eval x| ≤ n / sqrt (1 - x ^ 2) := by
  have hs : 0 < sqrt (1 - x ^ 2) :=
    Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr hx.1)])
  have hu := U_real_cos (arccos x) ((n : ℤ) - 1)
  rw [cos_arccos hx.1.le hx.2.le, sin_arccos] at hu
  apply (le_div_iff₀ hs).2
  rw [T_derivative_eq_U, eval_mul, Int.cast_natCast, eval_natCast, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg n), mul_assoc, ← abs_of_pos hs, ← abs_mul, hu]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) (abs_sin_le_one _)

/-! ## Extremal growth of bounded polynomials -/

/-- On the right exterior ray, Chebyshev polynomials majorize every derivative order
of a polynomial bounded on the interval, after scaling by the same bound. -/
theorem abs_iterate_derivative_le_chebyshev {P : ℝ[X]} {n : ℕ} (hd : P.degree ≤ n)
    {M : ℝ} (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M) (k : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    |(derivative^[k] P).eval x| ≤ M * (derivative^[k] (T ℝ n)).eval x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0 (by constructor <;> norm_num))
  obtain rfl | hM := hM.eq_or_lt
  · have hP : P = 0 := P.eq_zero_of_infinite_isRoot <|
      (Set.Icc_infinite (show (-1 : ℝ) < 1 by norm_num)).mono fun y hy ↦
        abs_nonpos_iff.mp (hb y hy)
    simp [hP]
  let Q := C M⁻¹ * P
  have hdQ : Q.degree ≤ n := by
    simpa [Q, degree_mul, degree_C (inv_ne_zero hM.ne')] using hd
  have hbQ (y : ℝ) (hy : y ∈ Set.Icc (-1) 1) : |Q.eval y| ≤ 1 := by
    simpa [Q, abs_mul, abs_of_pos hM, hM.ne'] using
      mul_le_mul_of_nonneg_left (hb y hy) (inv_nonneg.mpr hM.le)
  have hplus := eval_iterate_derivative_le_of_forall_abs_le_one (k := k) hx hdQ hbQ
  have hminus := eval_iterate_derivative_le_of_forall_abs_le_one (k := k) (P := -Q)
    hx (by simpa using hdQ) (fun y hy ↦ by simpa using hbQ y hy)
  have habs : |(derivative^[k] Q).eval x| ≤ (derivative^[k] (T ℝ n)).eval x :=
    abs_le.mpr ⟨by simpa [iterate_derivative_neg, neg_le] using hminus, hplus⟩
  rw [show P = C M * Q by simp [Q, ← mul_assoc, ← Polynomial.C_mul, hM.ne'],
    iterate_derivative_C_mul, eval_mul, eval_C, abs_mul, abs_of_pos hM]
  exact mul_le_mul_of_nonneg_left habs hM.le

private lemma reflected_bound {P : ℝ[X]} {M : ℝ}
    (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M) :
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, |(P.comp (-X)).eval y| ≤ M := by
  intro y hy
  simpa [eval_comp] using hb (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩

/-- Exterior growth bound on both sides of the interval
(sharp; equality holds for `M * T ℝ n`, not formalized here). -/
theorem chebyshev_exterior_growth {P : ℝ[X]} {n : ℕ} (hd : P.degree ≤ n)
    {M : ℝ} (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M)
    {x : ℝ} (hx : 1 ≤ |x|) : |P.eval x| ≤ M * |(T ℝ n).eval x| := by
  rcases le_or_gt 0 x with hp | hn
  · rw [abs_of_nonneg hp] at hx
    simpa [abs_of_nonneg ((one_le_eval_T_real n hx).trans' zero_le_one)] using
      abs_iterate_derivative_le_chebyshev hd hb 0 hx
  · rw [abs_of_neg hn] at hx
    have h := abs_iterate_derivative_le_chebyshev (n := n) (P := P.comp (-X))
      (by simpa using hd) (reflected_bound hb) 0 hx
    have ht : |(T ℝ n).eval x| = (T ℝ n).eval (-x) := by
      calc
        _ = |(T ℝ n).eval (-x)| := by simp [T_eval_neg, abs_mul]
        _ = _ := abs_of_nonneg (zero_le_one.trans (one_le_eval_T_real n hx))
    simpa [eval_comp, ht] using h

/-- The endpoint Markov inequality for arbitrary degree
(sharp; equality holds for `M * T ℝ n`, not formalized here). -/
theorem markov_endpoints {P : ℝ[X]} {n : ℕ} (hd : P.degree ≤ n)
    {M : ℝ} (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M) :
    |P.derivative.eval (-1)| ≤ M * (n : ℝ) ^ 2 ∧
      |P.derivative.eval 1| ≤ M * (n : ℝ) ^ 2 := by
  constructor
  · simpa [derivative_comp, eval_comp, chebyshev_derivative_eval_one] using
      abs_iterate_derivative_le_chebyshev (P := P.comp (-X)) (n := n)
        (by simpa using hd) (reflected_bound hb) 1 (le_refl 1)
  · simpa [chebyshev_derivative_eval_one] using
      abs_iterate_derivative_le_chebyshev hd hb 1 (le_refl 1)

/-- For degree at most two, the derivative is affine, so its endpoint bounds
control the entire interval (the constant four is sharp, attained by `T ℝ 2` at `±1`,
not formalized separately here). -/
theorem markov_quadratic {P : ℝ[X]} (hd : P.natDegree ≤ 2)
    {M : ℝ} (hb : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |P.eval y| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) : |P.derivative.eval x| ≤ 4 * M := by
  obtain ⟨hl, hr⟩ := markov_endpoints (natDegree_le_iff_degree_le.mp hd) hb
  obtain ⟨a, b, he⟩ := exists_eq_X_add_C_of_natDegree_le_one
    (show P.derivative.natDegree ≤ 1 by have := natDegree_derivative_le P; omega)
  rw [he] at hl hr ⊢
  simp only [eval_add, eval_mul, eval_C, eval_X, mul_neg_one, mul_one] at hl hr ⊢
  norm_num at hl hr
  obtain ⟨hl₁, hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁, hr₂⟩ := abs_le.mp hr
  rcases le_or_gt 0 a with ha | ha
  · have bounds := mul_le_mul_of_nonneg_left hx.1 ha
    have bounds' := mul_le_mul_of_nonneg_left hx.2 ha
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have bounds := mul_le_mul_of_nonpos_left hx.1 ha.le
    have bounds' := mul_le_mul_of_nonpos_left hx.2 ha.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end ChebyshevExtremalCore
