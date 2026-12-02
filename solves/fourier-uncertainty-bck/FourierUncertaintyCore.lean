import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Fourier Uncertainty Core: Radial Laguerre-Gaussian Eigenfunctions, BCK Sign Uncertainty,
# and Discrete Fourier Uncertainty on `ZMod N`

This module provides kernel-verified Lean 4 proofs of:
1. **Discrete Fourier Analysis on `ZMod N`**:
   - Polarized Plancherel identity and Parseval's theorem for `ZMod.dft`.
   - The **Donoho-Stark / Matolcsi-Szűcs discrete Fourier uncertainty principle**:
     `N ≤ |supp(f)| * |supp(𝓕 f)|` for every nonzero `f : ZMod N → ℂ`,
     together with the AM-GM additive corollary `2 * √N ≤ |supp(f)| + |supp(𝓕 f)|`.
2. **Continuous Radial Laguerre-Gaussian Eigenfunctions on `ℝᵈ`**:
   - Rigorous differentiation under the integral sign of Mathlib's
     `fourier_gaussian_innerProductSpace` with respect to the Gaussian width parameter `b > 0`
     for all even radial powers `‖x‖^(2*m) * exp (-b * ‖x‖^2)`.
   - Exact Fourier eigenfunction identities
     `𝓕 (fun x ↦ (L_k^(d/2 - 1)(2π‖x‖²) * exp (-π‖x‖²) : ℂ)) ξ = (-1)^k * ...`
     for `k ∈ {0, 1, 2, 3, 4, 6}` in every dimension `d : ℕ`
     (`k = 0` via `fourier_gaussian_unit`, `k ∈ {1, 2, 3, 4, 6}` via
     `fourier_laguerre{1,2,3,4,6}_eigenfunction`; `k = 5` is not formalized).
3. **Bourgain-Clozel-Kahane (2010) Sign-Uncertainty Witnesses**:
   - Exact definition of a `+1` Fourier eigenfunction BCK witness `IsBCKWitness d r f`.
   - General-dimension degree-2 BCK bound `r = √((d + 2) / (2π))` for all `d ≥ 1`
     (instantiated for `d ∈ {1, 2, 4, 8, 12}`).
   - Higher-degree exact rational/integer witnesses in Lean: degree 4 for `d = 1`
     (`u₀ = 23/10`), and degree 6 for `d = 8` (`u₀ = 19/2`) and `d = 12` (`u₀ = 13`).
   - Scope note: Higher-degree bounds (including degree-40 for `d = 2`,
     `A₊(2) < 0.755551066`, and degree-38 for `d = 12`, `A₊(12) < 1.414218648`)
     are certified in exact `ℚ` arithmetic via Sturm chains in the companion script
     outside Lean, not inside this file.
-/

open scoped BigOperators FourierTransform ComplexConjugate RealInnerProductSpace
open Complex Real MeasureTheory Filter Topology

namespace FourierUncertainty

/-! ## Part I: Discrete Fourier Analysis, Plancherel, and Donoho-Stark Uncertainty on `ZMod N` -/

section DiscreteFourier

variable {N : ℕ} [NeZero N]

/-- Support of a function `f : ZMod N → ℂ` as a `Finset`. -/
noncomputable def supportZMod (f : ZMod N → ℂ) : Finset (ZMod N) :=
  by classical exact Finset.univ.filter (fun x => f x ≠ 0)

/-- The standard additive character `ZMod.stdAddChar` takes values on the unit circle. -/
lemma norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

/-- Conjugating `ZMod.stdAddChar x` negates its argument. -/
lemma star_stdAddChar (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj]

/-- Character orthogonality on `ZMod N`: `∑ k, stdAddChar (a * k) = N` if `a = 0`, else `0`. -/
lemma sum_stdAddChar_mul (a : ZMod N) :
    (∑ k : ZMod N, ZMod.stdAddChar (a * k)) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

/-- Polarized Plancherel identity for `ZMod.dft`. -/
theorem plancherel_zmod (f g : ZMod N → ℂ) :
    ∑ k : ZMod N, ZMod.dft f k * starRingEnd ℂ (ZMod.dft g k) =
      (N : ℂ) * ∑ j : ZMod N, f j * starRingEnd ℂ (g j) := by
  simp_rw [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, star_stdAddChar, neg_neg]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hinner :
      ∑ l : ZMod N, ∑ k : ZMod N,
          ZMod.stdAddChar (-(j * k)) * f j * (ZMod.stdAddChar (l * k) * starRingEnd ℂ (g l)) =
        ∑ l : ZMod N, f j * starRingEnd ℂ (g l) *
          ∑ k : ZMod N, ZMod.stdAddChar ((l - j) * k) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hchar :
        ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (l * k) =
          ZMod.stdAddChar ((l - j) * k) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc
      ZMod.stdAddChar (-(j * k)) * f j * (ZMod.stdAddChar (l * k) * starRingEnd ℂ (g l))
          = f j * starRingEnd ℂ (g l) * (ZMod.stdAddChar (-(j * k)) * ZMod.stdAddChar (l * k)) := by
            ring
      _ = f j * starRingEnd ℂ (g l) * ZMod.stdAddChar ((l - j) * k) := by rw [hchar]
  rw [hinner]
  simp_rw [sum_stdAddChar_mul, sub_eq_zero]
  simp [mul_comm, mul_left_comm]

/-- Parseval's identity for `ZMod.dft`. -/
theorem parseval_zmod (f : ZMod N → ℂ) :
    ∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2 = (N : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 := by
  have h := congr_arg Complex.re (plancherel_zmod f f)
  have hmul : ∀ z : ℂ, (z * starRingEnd ℂ z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  rw [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.re_sum] at h
  simp_rw [hmul] at h
  exact h

/-- Pointwise `L∞`-`L¹` bound for `ZMod.dft` restricted to `supportZMod f`. -/
lemma norm_dft_le_sum_support (f : ZMod N → ℂ) (k : ZMod N) :
    ‖ZMod.dft f k‖ ≤ ∑ j ∈ supportZMod f, ‖f j‖ := by
  classical
  rw [ZMod.dft_apply]
  calc
    ‖∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) • f j‖
        ≤ ∑ j : ZMod N, ‖ZMod.stdAddChar (-(j * k)) • f j‖ := norm_sum_le _ _
    _ = ∑ j : ZMod N, ‖f j‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_eq_mul, norm_mul, norm_stdAddChar, one_mul]
    _ = ∑ j ∈ supportZMod f, ‖f j‖ := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          simp only [supportZMod, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
          simp [hj]

/-- **Donoho-Stark / Matolcsi-Szűcs Discrete Fourier Uncertainty Principle** on `ZMod N`:
for any nonzero `f : ZMod N → ℂ`, `N ≤ |supp(f)| * |supp(𝓕 f)|`. -/
theorem donoho_stark_uncertainty_zmod (f : ZMod N → ℂ) (hf : f ≠ 0) :
    N ≤ (supportZMod f).card * (supportZMod (ZMod.dft f)).card := by
  classical
  have hE_pos : 0 < ∑ j : ZMod N, ‖f j‖ ^ 2 := by
    have ⟨j₀, hj₀⟩ : ∃ j₀, f j₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (funext h)
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, by positivity⟩
  have hpt : ∀ k : ZMod N,
      ‖ZMod.dft f k‖ ^ 2 ≤ ((supportZMod f).card : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 := by
    intro k
    have h1 : ‖ZMod.dft f k‖ ≤ ∑ j ∈ supportZMod f, ‖f j‖ := norm_dft_le_sum_support f k
    have h2 : (∑ j ∈ supportZMod f, ‖f j‖) ^ 2 ≤
        ((supportZMod f).card : ℝ) * ∑ j ∈ supportZMod f, ‖f j‖ ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (supportZMod f) (fun _ => (1 : ℝ)) (fun j => ‖f j‖)
      simpa using hcs
    have h3 : ∑ j ∈ supportZMod f, ‖f j‖ ^ 2 ≤ ∑ j : ZMod N, ‖f j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg (fun j => sq_nonneg _)
    calc
      ‖ZMod.dft f k‖ ^ 2 ≤ (∑ j ∈ supportZMod f, ‖f j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ ((supportZMod f).card : ℝ) * ∑ j ∈ supportZMod f, ‖f j‖ ^ 2 := h2
      _ ≤ ((supportZMod f).card : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hsum :
      ∑ k : ZMod N, ‖ZMod.dft f k‖ ^ 2 = ∑ k ∈ supportZMod (ZMod.dft f), ‖ZMod.dft f k‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    simp only [supportZMod, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
    simp [hk]
  have hineq :
      (N : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 ≤
        ((supportZMod (ZMod.dft f)).card : ℝ) *
          (((supportZMod f).card : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2) := by
    rw [← parseval_zmod, hsum]
    calc
      ∑ k ∈ supportZMod (ZMod.dft f), ‖ZMod.dft f k‖ ^ 2
          ≤ ∑ _k ∈ supportZMod (ZMod.dft f),
              (((supportZMod f).card : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2) :=
        Finset.sum_le_sum fun k _ => hpt k
      _ = ((supportZMod (ZMod.dft f)).card : ℝ) *
            (((supportZMod f).card : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2) := by
        simp
  have hineq' : (N : ℝ) ≤ ((supportZMod f).card : ℝ) * ((supportZMod (ZMod.dft f)).card : ℝ) := by
    nlinarith
  exact_mod_cast hineq'

/-- Additive AM-GM corollary of Donoho-Stark uncertainty on `ZMod N`. -/
theorem donoho_stark_additive_zmod (f : ZMod N → ℂ) (hf : f ≠ 0) :
    2 * Real.sqrt (N : ℝ) ≤
      ((supportZMod f).card : ℝ) + ((supportZMod (ZMod.dft f)).card : ℝ) := by
  have hprod : (N : ℝ) ≤ ((supportZMod f).card : ℝ) * ((supportZMod (ZMod.dft f)).card : ℝ) := by
    exact_mod_cast donoho_stark_uncertainty_zmod f hf
  have ha : (0 : ℝ) ≤ (supportZMod f).card := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ (supportZMod (ZMod.dft f)).card := Nat.cast_nonneg _
  have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 ≤
      (((supportZMod f).card : ℝ) + ((supportZMod (ZMod.dft f)).card : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    nlinarith [sq_nonneg (((supportZMod f).card : ℝ) - ((supportZMod (ZMod.dft f)).card : ℝ))]
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- **Exact Sharpness of Donoho-Stark Uncertainty** on `ZMod N`:
The Dirac delta function `δ₀` achieves exact equality `|supp(δ₀)| * |supp(𝓕 δ₀)| = 1 * N = N`. -/
theorem donoho_stark_sharp_dirac :
    let δ₀ : ZMod N → ℂ := fun j => if j = 0 then 1 else 0
    (supportZMod δ₀).card = 1 ∧
      (supportZMod (ZMod.dft δ₀)).card = N ∧
      (supportZMod δ₀).card * (supportZMod (ZMod.dft δ₀)).card = N := by
  classical
  intro δ₀
  have hsupp : supportZMod δ₀ = {0} := by
    ext j
    simp [supportZMod, δ₀]
  have hdft : ∀ k : ZMod N, ZMod.dft δ₀ k = 1 := by
    intro k
    rw [ZMod.dft_apply]
    rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [δ₀, AddChar.map_zero_eq_one]
    · intro j _ hj
      simp [δ₀, hj]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hsupp_dft : supportZMod (ZMod.dft δ₀) = Finset.univ := by
    ext k
    simp [supportZMod, hdft]
  rw [hsupp, hsupp_dft, Finset.card_singleton, Finset.card_univ, ZMod.card, one_mul]
  exact ⟨rfl, rfl, rfl⟩

/-- **Sharpness via Constant Function** on `ZMod N`:
The constant function `1` achieves `|supp(1)| * |supp(𝓕 1)| = N * 1 = N`. -/
theorem donoho_stark_sharp_const :
    let ones : ZMod N → ℂ := fun _ => 1
    (supportZMod ones).card = N ∧
      (supportZMod (ZMod.dft ones)).card = 1 ∧
      (supportZMod ones).card * (supportZMod (ZMod.dft ones)).card = N := by
  classical
  intro ones
  have hsupp : supportZMod ones = Finset.univ := by
    ext j; simp [supportZMod, ones]
  have hdft : ∀ k : ZMod N, ZMod.dft ones k = if k = 0 then (N : ℂ) else 0 := by
    intro k
    rw [ZMod.dft_apply]
    have hmul : (∑ j : ZMod N, ZMod.stdAddChar (-(j * k)) • (1 : ℂ)) =
        ∑ j : ZMod N, ZMod.stdAddChar ((-k) * j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [smul_eq_mul, mul_one]
      congr 1; ring
    rw [hmul, sum_stdAddChar_mul]
    simp
  have hsupp_dft : supportZMod (ZMod.dft ones) = {0} := by
    ext k
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    simp [supportZMod, hdft, hN]
  rw [hsupp, hsupp_dft, Finset.card_univ, ZMod.card, Finset.card_singleton, mul_one]
  exact ⟨rfl, rfl, rfl⟩

end DiscreteFourier

/-! ## Part II: Generalized Laguerre Polynomials & Radial Fourier Eigenfunctions on `ℝᵈ` -/

section RadialLaguerre

/-- Explicit generalized Laguerre polynomials `L_k^(α)(u)` for `k : ℕ`, `α u : ℝ`,
defined via the standard three-term recurrence:
- `L_0^(α)(u) = 1`
- `L_1^(α)(u) = α + 1 - u`
- `(k + 2) L_{k+2}^(α)(u) = (2k + 3 + α - u) L_{k+1}^(α)(u) - (k + 1 + α) L_k^(α)(u)`. -/
noncomputable def laguerrePoly : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 1
  | 1, α, u => α + 1 - u
  | k + 2, α, u =>
      ((2 * (k : ℝ) + 3 + α - u) * laguerrePoly (k + 1) α u -
        ((k : ℝ) + 1 + α) * laguerrePoly k α u) / ((k : ℝ) + 2)

@[simp] lemma laguerrePoly_zero (α u : ℝ) : laguerrePoly 0 α u = 1 := rfl
@[simp] lemma laguerrePoly_one (α u : ℝ) : laguerrePoly 1 α u = α + 1 - u := rfl

lemma laguerrePoly_two (α u : ℝ) :
    laguerrePoly 2 α u = (u ^ 2 - 2 * (α + 2) * u + (α + 1) * (α + 2)) / 2 := by
  simp only [laguerrePoly, Nat.cast_zero]
  ring

lemma laguerrePoly_three (α u : ℝ) :
    laguerrePoly 3 α u =
      (-u ^ 3 + 3 * (α + 3) * u ^ 2 - 3 * (α + 2) * (α + 3) * u +
        (α + 1) * (α + 2) * (α + 3)) / 6 := by
  simp only [laguerrePoly, Nat.cast_one, Nat.cast_zero]
  ring

lemma laguerrePoly_four (α u : ℝ) :
    laguerrePoly 4 α u =
      (u ^ 4 - 4 * (α + 4) * u ^ 3 + 6 * (α + 3) * (α + 4) * u ^ 2 -
        4 * (α + 2) * (α + 3) * (α + 4) * u +
        (α + 1) * (α + 2) * (α + 3) * (α + 4)) / 24 := by
  simp only [laguerrePoly, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  ring

lemma laguerrePoly_five (α u : ℝ) :
    laguerrePoly 5 α u =
      (-u ^ 5 + 5 * (α + 5) * u ^ 4 - 10 * (α + 4) * (α + 5) * u ^ 3 +
        10 * (α + 3) * (α + 4) * (α + 5) * u ^ 2 -
        5 * (α + 2) * (α + 3) * (α + 4) * (α + 5) * u +
        (α + 1) * (α + 2) * (α + 3) * (α + 4) * (α + 5)) / 120 := by
  change ((2 * (3 : ℝ) + 3 + α - u) * laguerrePoly 4 α u -
      ((3 : ℝ) + 1 + α) * laguerrePoly 3 α u) / ((3 : ℝ) + 2) = _
  rw [laguerrePoly_four, laguerrePoly_three]
  ring

lemma laguerrePoly_six (α u : ℝ) :
    laguerrePoly 6 α u =
      (u ^ 6 - 6 * (α + 6) * u ^ 5 + 15 * (α + 5) * (α + 6) * u ^ 4 -
        20 * (α + 4) * (α + 5) * (α + 6) * u ^ 3 +
        15 * (α + 3) * (α + 4) * (α + 5) * (α + 6) * u ^ 2 -
        6 * (α + 2) * (α + 3) * (α + 4) * (α + 5) * (α + 6) * u +
        (α + 1) * (α + 2) * (α + 3) * (α + 4) * (α + 5) * (α + 6)) / 720 := by
  change ((2 * (4 : ℝ) + 3 + α - u) * laguerrePoly 5 α u -
      ((4 : ℝ) + 1 + α) * laguerrePoly 4 α u) / ((4 : ℝ) + 2) = _
  rw [laguerrePoly_five, laguerrePoly_four]
  ring

/-- Polynomial-times-Gaussian integrability on a finite-dimensional real inner product space:
`‖v‖^(2m) * exp (-b * ‖v‖^2)` is integrable for every `m : ℕ` and `b > 0`. -/
lemma integrable_norm_pow_mul_exp_neg_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => ‖v‖ ^ (2 * m) * Real.exp (-b * ‖v‖ ^ 2)) := by
  have hhalf : 0 < b / 2 := half_pos hb
  have hdom : Integrable (fun v : V => ((2 / b) ^ m * (m.factorial : ℝ)) *
      Real.exp (-(b / 2) * ‖v‖ ^ 2)) := by
    have hbase : Integrable (fun v : V => Real.exp (-(b / 2) * ‖v‖ ^ 2)) := by
      have hc : Integrable (fun v : V => Complex.exp (-(b / 2 : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
        simpa using (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
          (b := (b / 2 : ℂ)) (by simpa using hhalf) 0 0)
      have hre := hc.re
      refine hre.congr (ae_of_all _ fun v => ?_)
      change (Complex.exp (-(b / 2 : ℂ) * (‖v‖ : ℂ) ^ 2)).re = Real.exp (-(b / 2) * ‖v‖ ^ 2)
      have : (-(b / 2 : ℂ) * (‖v‖ : ℂ) ^ 2) = ((-(b / 2) * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]
    exact hbase.const_mul _
  refine hdom.mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((continuous_norm.pow _).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg v) _) (Real.exp_pos _).le)]
    have hexp_bound : ((b / 2) * ‖v‖ ^ 2) ^ m / (m.factorial : ℝ) ≤
        Real.exp ((b / 2) * ‖v‖ ^ 2) :=
      Real.pow_div_factorial_le_exp _ (by positivity) m
    have hpow : ‖v‖ ^ (2 * m) = (‖v‖ ^ 2) ^ m := by rw [pow_mul]
    have hsplit : Real.exp (-b * ‖v‖ ^ 2) =
        Real.exp (-(b / 2) * ‖v‖ ^ 2) * Real.exp (-((b / 2) * ‖v‖ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hpow, hsplit, Real.exp_neg]
    have h1 : (‖v‖ ^ 2) ^ m ≤ ((2 / b) ^ m * (m.factorial : ℝ)) * Real.exp ((b / 2) * ‖v‖ ^ 2) := by
      have hfact : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hmul := mul_le_mul_of_nonneg_right hexp_bound hfact.le
      rw [div_mul_cancel₀ _ hfact.ne'] at hmul
      rw [mul_pow] at hmul
      have hinv : (2 / b) ^ m * (b / 2) ^ m = 1 := by
        rw [← mul_pow]
        have : (2 / b) * (b / 2) = 1 := by field_simp [hb.ne']
        rw [this, one_pow]
      calc
        (‖v‖ ^ 2) ^ m = (2 / b) ^ m * ((b / 2) ^ m * (‖v‖ ^ 2) ^ m) := by
          rw [← mul_assoc, hinv, one_mul]
        _ ≤ (2 / b) ^ m * (Real.exp ((b / 2) * ‖v‖ ^ 2) * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = ((2 / b) ^ m * (m.factorial : ℝ)) * Real.exp ((b / 2) * ‖v‖ ^ 2) := by ring
    calc
      (‖v‖ ^ 2) ^ m * (Real.exp (-(b / 2) * ‖v‖ ^ 2) * (Real.exp ((b / 2) * ‖v‖ ^ 2))⁻¹)
          ≤ ((2 / b) ^ m * (m.factorial : ℝ)) * Real.exp ((b / 2) * ‖v‖ ^ 2) *
              (Real.exp (-(b / 2) * ‖v‖ ^ 2) * (Real.exp ((b / 2) * ‖v‖ ^ 2))⁻¹) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((2 / b) ^ m * (m.factorial : ℝ)) * Real.exp (-(b / 2) * ‖v‖ ^ 2) := by
        have hne : Real.exp ((b / 2) * ‖v‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
        field_simp [hne]

/-- Complex-valued radial polynomial-Gaussian integrability on `V`. -/
lemma integrable_norm_pow_mul_cexp_neg_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : V => ((‖v‖ ^ (2 * m) : ℝ) : ℂ) *
      Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
  refine (integrable_norm_pow_mul_exp_neg_sq (V := V) m hb).mono' ?_ (ae_of_all _ fun v => ?_)
  · exact ((Complex.continuous_ofReal.comp (continuous_norm.pow _)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2)))).aestronglyMeasurable
  · have hexp : Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) =
        ((Real.exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _), Real.norm_of_nonneg (Real.exp_pos _).le]

/-- **Parametric Differentiation of Radial Gaussian Fourier Integrals**:
For every `m : ℕ`, `b₀ > 0`, and `w : V`, the Fourier integral
`b ↦ 𝓕 (fun v ↦ (‖v‖^(2m) : ℂ) * cexp (-b * ‖v‖^2)) w`
has derivative with respect to `b : ℝ` at `b₀` equal to
`-𝓕 (fun v ↦ (‖v‖^(2(m+1)) : ℂ) * cexp (-b₀ * ‖v‖^2)) w`. -/
theorem hasDerivAt_fourier_normPow_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (m : ℕ) {b₀ : ℝ} (hb₀ : 0 < b₀) (w : V) :
    HasDerivAt
      (fun b : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * m) : ℝ) : ℂ) *
        Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w)
      (-𝓕 (fun v : V => ((‖v‖ ^ (2 * (m + 1)) : ℝ) : ℂ) *
        Complex.exp (-(b₀ : ℂ) * (‖v‖ : ℂ) ^ 2)) w)
      b₀ := by
  have hε : 0 < b₀ / 2 := half_pos hb₀
  let F : ℝ → V → ℂ := fun b v =>
    Real.fourierChar (-⟪v, w⟫) •
      (((‖v‖ ^ (2 * m) : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2))
  let F' : ℝ → V → ℂ := fun b v =>
    -(Real.fourierChar (-⟪v, w⟫) •
      (((‖v‖ ^ (2 * (m + 1)) : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)))
  let bound : V → ℝ := fun v => ‖v‖ ^ (2 * (m + 1)) * Real.exp (-(b₀ / 2) * ‖v‖ ^ 2)
  have hmain : HasDerivAt (fun b => ∫ v : V, F b v) (∫ v : V, F' b₀ v) b₀ := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := bound)
      (Metric.ball_mem_nhds b₀ hε) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun b =>
        ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          ((Complex.continuous_ofReal.comp (continuous_norm.pow _)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))))).aestronglyMeasurable
    · refine (integrable_norm_pow_mul_exp_neg_sq (V := V) m hb₀).mono' ?_ (ae_of_all _ fun v => ?_)
      · exact ((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          ((Complex.continuous_ofReal.comp (continuous_norm.pow _)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))))).aestronglyMeasurable
      · simp only [F, Circle.norm_smul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _)]
        have hexp : Complex.exp (-(b₀ : ℂ) * (‖v‖ : ℂ) ^ 2) =
            ((Real.exp (-b₀ * ‖v‖ ^ 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    · exact (((Real.continuous_fourierChar.comp (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          ((Complex.continuous_ofReal.comp (continuous_norm.pow _)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_norm).pow 2))))).neg).aestronglyMeasurable
    · refine ae_of_all _ fun v b hb => ?_
      rw [Metric.mem_ball, Real.dist_eq] at hb
      have hb_ge : b₀ / 2 ≤ b := by linarith [abs_lt.mp hb]
      simp only [F', norm_neg, Circle.norm_smul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (norm_nonneg v) _), bound]
      have hexp : Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) =
          ((Real.exp (-b * ‖v‖ ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [hexp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (norm_nonneg v) _)
      nlinarith [sq_nonneg ‖v‖]
    · exact integrable_norm_pow_mul_exp_neg_sq (V := V) (m + 1) hε
    · refine ae_of_all _ fun v b _ => ?_
      have h1 : HasDerivAt (fun t : ℝ => -(t : ℂ) * (‖v‖ : ℂ) ^ 2) (-(‖v‖ : ℂ) ^ 2) b := by
        have := ((Complex.ofRealCLM.hasDerivAt (x := b)).neg.mul_const ((‖v‖ : ℂ) ^ 2))
        simpa using this
      have h2 : HasDerivAt (fun t : ℝ => Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2))
          (Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2) * (-(‖v‖ : ℂ) ^ 2)) b := h1.cexp
      have h3 := h2.const_mul ((‖v‖ ^ (2 * m) : ℝ) : ℂ)
      have h4 := h3.const_smul (Real.fourierChar (-⟪v, w⟫))
      convert h4 using 1
      simp only [F', Circle.smul_def, mul_add, Nat.mul_one, pow_add, Complex.ofReal_mul,
        Complex.ofReal_pow]
      ring
  simpa only [Real.fourier_eq, F, F', integral_neg] using hmain

/-- Helper derivative for the real Gaussian factor `(π / b)^(d/2) * exp (-π² ‖w‖² / b)`. -/
lemma hasDerivAt_real_gaussian_factor (d : ℕ) (r : ℝ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt
      (fun t : ℝ => (Real.pi / t) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r / t))
      (((Real.pi / b) ^ ((d : ℝ) / 2) * Real.exp (-Real.pi ^ 2 * r / b)) *
        (-(d : ℝ) / (2 * b) + Real.pi ^ 2 * r / b ^ 2)) b := by
  have hpi_b_pos : 0 < Real.pi / b := div_pos Real.pi_pos hb
  have h1 : HasDerivAt (fun t : ℝ => Real.pi / t) (-Real.pi / b ^ 2) b := by
    have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(b ^ 2)⁻¹) b := hasDerivAt_inv hb.ne'
    have hm := hi.const_mul Real.pi
    convert hm using 1
    · ext t; exact div_eq_mul_inv Real.pi t
    · ring
  have hpow : HasDerivAt (fun t : ℝ => (Real.pi / t) ^ ((d : ℝ) / 2))
      (((d : ℝ) / 2) * (Real.pi / b) ^ ((d : ℝ) / 2 - 1) * (-Real.pi / b ^ 2)) b :=
    (Real.hasDerivAt_rpow_const (Or.inl hpi_b_pos.ne')).comp b h1
  have hexp_arg : HasDerivAt (fun t : ℝ => -Real.pi ^ 2 * r / t)
      (Real.pi ^ 2 * r / b ^ 2) b := by
    have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(b ^ 2)⁻¹) b := hasDerivAt_inv hb.ne'
    have hm := hi.const_mul (-Real.pi ^ 2 * r)
    convert hm using 1
    · ext t; exact div_eq_mul_inv (-Real.pi ^ 2 * r) t
    · ring
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (-Real.pi ^ 2 * r / t))
      (Real.exp (-Real.pi ^ 2 * r / b) * (Real.pi ^ 2 * r / b ^ 2)) b :=
    hexp_arg.exp
  have hprod := hpow.mul hexp
  convert hprod using 1
  rw [Real.rpow_sub hpi_b_pos, Real.rpow_one]
  field_simp [hb.ne', Real.pi_ne_zero]

/-- Exact Fourier transform of `e^{-π ‖v‖²}` on `V` (`k = 0`, eigenvalue `+1`). -/
theorem fourier_gaussian_unit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) := by
  have h := fourier_gaussian_innerProductSpace (V := V) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos) w
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [div_self hpi, Complex.one_cpow, one_mul] at h
  convert h using 2
  field_simp [hpi]

/-- Exact real-parameterized Fourier transform of `e^{-b ‖v‖²}` on `V` for `b > 0`. -/
lemma fourier_gaussian_real {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      (((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b) : ℝ) : ℂ) := by
  rw [fourier_gaussian_innerProductSpace (V := V) (b := (b : ℂ)) (by simpa using hb) w]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (div_pos Real.pi_pos hb).le, Complex.ofReal_exp]
  congr 2
  · simp [Complex.ofReal_div]
  · simp
  · push_cast; ring

/-- Exact Fourier transform of `‖v‖² e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normSq_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) / (2 * b) - Real.pi ^ 2 * ‖w‖ ^ 2 / b ^ 2) : ℝ) : ℂ) := by
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 0 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 0) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => (((Real.pi / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / t) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    simp only [mul_zero, pow_zero, Complex.ofReal_one, one_mul]
    exact fourier_gaussian_real (V := V) ht w
  have hR_real := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) (‖w‖ ^ 2) hb
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, Nat.zero_add, mul_one] at hneg
  rw [hneg]
  rw [← Complex.ofReal_neg]
  congr 1
  ring

/-- Exact Fourier transform of `‖v‖⁴ e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normPow4_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) / (4 * b ^ 2) -
          ((Module.finrank ℝ V : ℝ) + 2) * Real.pi ^ 2 * ‖w‖ ^ 2 / b ^ 3 +
          Real.pi ^ 4 * ‖w‖ ^ 4 / b ^ 4) : ℝ) : ℂ) := by
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 1 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 1) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => ((((Real.pi / t) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / t)) *
        ((Module.finrank ℝ V : ℝ) / (2 * t) - Real.pi ^ 2 * ‖w‖ ^ 2 / t ^ 2) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    simpa only [mul_one] using fourier_normSq_mul_gaussian (V := V) ht w
  have hG := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) (‖w‖ ^ 2) hb
  have hP1 : HasDerivAt (fun t : ℝ => (Module.finrank ℝ V : ℝ) / (2 * t))
      (-(Module.finrank ℝ V : ℝ) / (2 * b ^ 2)) b := by
    have hi : HasDerivAt (fun t : ℝ => t⁻¹) (-(b ^ 2)⁻¹) b := hasDerivAt_inv hb.ne'
    have hm := hi.const_mul ((Module.finrank ℝ V : ℝ) / 2)
    convert hm using 1
    · ext t; field_simp
    · field_simp [hb.ne']
  have hP2 : HasDerivAt (fun t : ℝ => Real.pi ^ 2 * ‖w‖ ^ 2 / t ^ 2)
      (-2 * Real.pi ^ 2 * ‖w‖ ^ 2 / b ^ 3) b := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * b) b := by
      simpa using hasDerivAt_pow 2 b
    have hi : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * b) / (b ^ 2) ^ 2) b :=
      hsq.inv (pow_ne_zero 2 hb.ne')
    have hm := hi.const_mul (Real.pi ^ 2 * ‖w‖ ^ 2)
    convert hm using 1
    · ext t; exact div_eq_mul_inv (Real.pi ^ 2 * ‖w‖ ^ 2) (t ^ 2)
    · field_simp [hb.ne']
  have hR_real := hG.mul (hP1.sub hP2)
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, show 2 * (1 + 1) = 4 by norm_num] at hneg
  rw [hneg]
  rw [← Complex.ofReal_neg]
  congr 1
  simp only [Pi.sub_apply]
  field_simp [hb.ne']
  ring

/-- Helper derivative for negative integer powers `c / t ^ n` (`n ≥ 1`, `b > 0`). -/
lemma hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {b : ℝ} (hb : 0 < b) :
    HasDerivAt (fun t : ℝ => c / t ^ n) (-(n : ℝ) * c / b ^ (n + 1)) b := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * b ^ (n - 1)) b := hasDerivAt_pow n b
  have hi : HasDerivAt (fun t : ℝ => (t ^ n)⁻¹) (-((n : ℝ) * b ^ (n - 1)) / (b ^ n) ^ 2) b :=
    hpow.inv (pow_ne_zero n hb.ne')
  have hm := hi.const_mul c
  convert hm using 1
  · ext t; exact div_eq_mul_inv c (t ^ n)
  · cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hb.ne']

/-- Exact Fourier transform of `‖v‖⁶ e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normPow6_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) * ((Module.finrank ℝ V : ℝ) + 4) / (8 * b ^ 3) -
          3 * ((Module.finrank ℝ V : ℝ) + 2) * ((Module.finrank ℝ V : ℝ) + 4) * Real.pi ^ 2 * ‖w‖ ^ 2 / (4 * b ^ 4) +
          3 * ((Module.finrank ℝ V : ℝ) + 4) * Real.pi ^ 4 * ‖w‖ ^ 4 / (2 * b ^ 5) -
          Real.pi ^ 6 * ‖w‖ ^ 6 / b ^ 6) : ℝ) : ℂ) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set r : ℝ := ‖w‖ ^ 2
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 2 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 2) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => ((((Real.pi / t) ^ (d / 2) * Real.exp (-Real.pi ^ 2 * r / t)) *
        ((d * (d + 2) / 4) / t ^ 2 - ((d + 2) * Real.pi ^ 2 * r) / t ^ 3 +
          (Real.pi ^ 4 * r ^ 2) / t ^ 4) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    have h4 := fourier_normPow4_mul_gaussian (V := V) ht w
    convert h4 using 2
    congr 1
    simp only [d, r]
    ring
  have hG := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) r hb
  have hP1 := hasDerivAt_const_div_pow (d * (d + 2) / 4) 2 hb
  have hP2 := hasDerivAt_const_div_pow ((d + 2) * Real.pi ^ 2 * r) 3 hb
  have hP3 := hasDerivAt_const_div_pow (Real.pi ^ 4 * r ^ 2) 4 hb
  have hR_real := hG.mul ((hP1.sub hP2).add hP3)
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, show 2 * (2 + 1) = 6 by norm_num] at hneg
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  simp only [Pi.add_apply, Pi.sub_apply, d, r]
  field_simp [hb.ne']
  ring

/-- Exact Fourier transform of `‖v‖⁸ e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normPow8_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) *
            ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) / (16 * b ^ 4) -
          ((Module.finrank ℝ V : ℝ) + 2) * ((Module.finrank ℝ V : ℝ) + 4) *
            ((Module.finrank ℝ V : ℝ) + 6) * Real.pi ^ 2 * ‖w‖ ^ 2 / (2 * b ^ 5) +
          3 * ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) *
            Real.pi ^ 4 * ‖w‖ ^ 4 / (2 * b ^ 6) -
          2 * ((Module.finrank ℝ V : ℝ) + 6) * Real.pi ^ 6 * ‖w‖ ^ 6 / b ^ 7 +
          Real.pi ^ 8 * ‖w‖ ^ 8 / b ^ 8) : ℝ) : ℂ) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set r : ℝ := ‖w‖ ^ 2
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 3 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 3) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => ((((Real.pi / t) ^ (d / 2) * Real.exp (-Real.pi ^ 2 * r / t)) *
        ((d * (d + 2) * (d + 4) / 8) / t ^ 3 -
          (3 * (d + 2) * (d + 4) * Real.pi ^ 2 * r / 4) / t ^ 4 +
          (3 * (d + 4) * Real.pi ^ 4 * r ^ 2 / 2) / t ^ 5 -
          (Real.pi ^ 6 * r ^ 3) / t ^ 6) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    have h6 := fourier_normPow6_mul_gaussian (V := V) ht w
    convert h6 using 2
    congr 1
    simp only [d, r]
    ring
  have hG := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) r hb
  have hP1 := hasDerivAt_const_div_pow (d * (d + 2) * (d + 4) / 8) 3 hb
  have hP2 := hasDerivAt_const_div_pow (3 * (d + 2) * (d + 4) * Real.pi ^ 2 * r / 4) 4 hb
  have hP3 := hasDerivAt_const_div_pow (3 * (d + 4) * Real.pi ^ 4 * r ^ 2 / 2) 5 hb
  have hP4 := hasDerivAt_const_div_pow (Real.pi ^ 6 * r ^ 3) 6 hb
  have hR_real := hG.mul (((hP1.sub hP2).add hP3).sub hP4)
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, show 2 * (3 + 1) = 8 by norm_num] at hneg
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  simp only [Pi.add_apply, Pi.sub_apply, d, r]
  field_simp [hb.ne']
  ring

/-- Exact Fourier transform of `‖v‖¹⁰ e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normPow10_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 10 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) *
            ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) *
            ((Module.finrank ℝ V : ℝ) + 8) / (32 * b ^ 5) -
          5 * ((Module.finrank ℝ V : ℝ) + 2) * ((Module.finrank ℝ V : ℝ) + 4) *
            ((Module.finrank ℝ V : ℝ) + 6) * ((Module.finrank ℝ V : ℝ) + 8) *
            Real.pi ^ 2 * ‖w‖ ^ 2 / (16 * b ^ 6) +
          5 * ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) *
            ((Module.finrank ℝ V : ℝ) + 8) * Real.pi ^ 4 * ‖w‖ ^ 4 / (4 * b ^ 7) -
          5 * ((Module.finrank ℝ V : ℝ) + 6) * ((Module.finrank ℝ V : ℝ) + 8) *
            Real.pi ^ 6 * ‖w‖ ^ 6 / (2 * b ^ 8) +
          5 * ((Module.finrank ℝ V : ℝ) + 8) * Real.pi ^ 8 * ‖w‖ ^ 8 / (2 * b ^ 9) -
          Real.pi ^ 10 * ‖w‖ ^ 10 / b ^ 10) : ℝ) : ℂ) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set r : ℝ := ‖w‖ ^ 2
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 4 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 4) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => ((((Real.pi / t) ^ (d / 2) * Real.exp (-Real.pi ^ 2 * r / t)) *
        ((d * (d + 2) * (d + 4) * (d + 6) / 16) / t ^ 4 -
          ((d + 2) * (d + 4) * (d + 6) * Real.pi ^ 2 * r / 2) / t ^ 5 +
          (3 * (d + 4) * (d + 6) * Real.pi ^ 4 * r ^ 2 / 2) / t ^ 6 -
          (2 * (d + 6) * Real.pi ^ 6 * r ^ 3) / t ^ 7 +
          (Real.pi ^ 8 * r ^ 4) / t ^ 8) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    have h8 := fourier_normPow8_mul_gaussian (V := V) ht w
    convert h8 using 2
    congr 1
    simp only [d, r]
    ring
  have hG := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) r hb
  have hP1 := hasDerivAt_const_div_pow (d * (d + 2) * (d + 4) * (d + 6) / 16) 4 hb
  have hP2 := hasDerivAt_const_div_pow ((d + 2) * (d + 4) * (d + 6) * Real.pi ^ 2 * r / 2) 5 hb
  have hP3 := hasDerivAt_const_div_pow (3 * (d + 4) * (d + 6) * Real.pi ^ 4 * r ^ 2 / 2) 6 hb
  have hP4 := hasDerivAt_const_div_pow (2 * (d + 6) * Real.pi ^ 6 * r ^ 3) 7 hb
  have hP5 := hasDerivAt_const_div_pow (Real.pi ^ 8 * r ^ 4) 8 hb
  have hR_real := hG.mul ((((hP1.sub hP2).add hP3).sub hP4).add hP5)
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, show 2 * (4 + 1) = 10 by norm_num] at hneg
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  simp only [Pi.add_apply, Pi.sub_apply, d, r]
  field_simp [hb.ne']
  ring

/-- Exact Fourier transform of `‖v‖¹² e^{-b ‖v‖²}` on `V` for all `b > 0`. -/
theorem fourier_normPow12_mul_gaussian {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {b : ℝ} (hb : 0 < b) (w : V) :
    𝓕 (fun v : V => ((‖v‖ ^ 12 : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖v‖ : ℂ) ^ 2)) w =
      ((((Real.pi / b) ^ ((Module.finrank ℝ V : ℝ) / 2) *
        Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / b)) *
        ((Module.finrank ℝ V : ℝ) * ((Module.finrank ℝ V : ℝ) + 2) *
            ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) *
            ((Module.finrank ℝ V : ℝ) + 8) * ((Module.finrank ℝ V : ℝ) + 10) / (64 * b ^ 6) -
          3 * ((Module.finrank ℝ V : ℝ) + 2) * ((Module.finrank ℝ V : ℝ) + 4) *
            ((Module.finrank ℝ V : ℝ) + 6) * ((Module.finrank ℝ V : ℝ) + 8) *
            ((Module.finrank ℝ V : ℝ) + 10) * Real.pi ^ 2 * ‖w‖ ^ 2 / (16 * b ^ 7) +
          15 * ((Module.finrank ℝ V : ℝ) + 4) * ((Module.finrank ℝ V : ℝ) + 6) *
            ((Module.finrank ℝ V : ℝ) + 8) * ((Module.finrank ℝ V : ℝ) + 10) *
            Real.pi ^ 4 * ‖w‖ ^ 4 / (16 * b ^ 8) -
          5 * ((Module.finrank ℝ V : ℝ) + 6) * ((Module.finrank ℝ V : ℝ) + 8) *
            ((Module.finrank ℝ V : ℝ) + 10) * Real.pi ^ 6 * ‖w‖ ^ 6 / (2 * b ^ 9) +
          15 * ((Module.finrank ℝ V : ℝ) + 8) * ((Module.finrank ℝ V : ℝ) + 10) *
            Real.pi ^ 8 * ‖w‖ ^ 8 / (4 * b ^ 10) -
          3 * ((Module.finrank ℝ V : ℝ) + 10) * Real.pi ^ 10 * ‖w‖ ^ 10 / b ^ 11 +
          Real.pi ^ 12 * ‖w‖ ^ 12 / b ^ 12) : ℝ) : ℂ) := by
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set r : ℝ := ‖w‖ ^ 2
  have hL := hasDerivAt_fourier_normPow_mul_gaussian (V := V) 5 hb w
  have heq : (fun t : ℝ => 𝓕 (fun v : V => ((‖v‖ ^ (2 * 5) : ℝ) : ℂ) *
        Complex.exp (-(t : ℂ) * (‖v‖ : ℂ) ^ 2)) w) =ᶠ[𝓝 b]
      (fun t : ℝ => ((((Real.pi / t) ^ (d / 2) * Real.exp (-Real.pi ^ 2 * r / t)) *
        ((d * (d + 2) * (d + 4) * (d + 6) * (d + 8) / 32) / t ^ 5 -
          (5 * (d + 2) * (d + 4) * (d + 6) * (d + 8) * Real.pi ^ 2 * r / 16) / t ^ 6 +
          (5 * (d + 4) * (d + 6) * (d + 8) * Real.pi ^ 4 * r ^ 2 / 4) / t ^ 7 -
          (5 * (d + 6) * (d + 8) * Real.pi ^ 6 * r ^ 3 / 2) / t ^ 8 +
          (5 * (d + 8) * Real.pi ^ 8 * r ^ 4 / 2) / t ^ 9 -
          (Real.pi ^ 10 * r ^ 5) / t ^ 10) : ℝ) : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hb] with t ht
    have h10 := fourier_normPow10_mul_gaussian (V := V) ht w
    convert h10 using 2
    congr 1
    simp only [d, r]
    ring
  have hG := hasDerivAt_real_gaussian_factor (Module.finrank ℝ V) r hb
  have hP1 := hasDerivAt_const_div_pow (d * (d + 2) * (d + 4) * (d + 6) * (d + 8) / 32) 5 hb
  have hP2 := hasDerivAt_const_div_pow (5 * (d + 2) * (d + 4) * (d + 6) * (d + 8) * Real.pi ^ 2 * r / 16) 6 hb
  have hP3 := hasDerivAt_const_div_pow (5 * (d + 4) * (d + 6) * (d + 8) * Real.pi ^ 4 * r ^ 2 / 4) 7 hb
  have hP4 := hasDerivAt_const_div_pow (5 * (d + 6) * (d + 8) * Real.pi ^ 6 * r ^ 3 / 2) 8 hb
  have hP5 := hasDerivAt_const_div_pow (5 * (d + 8) * Real.pi ^ 8 * r ^ 4 / 2) 9 hb
  have hP6 := hasDerivAt_const_div_pow (Real.pi ^ 10 * r ^ 5) 10 hb
  have hR_real := hG.mul (((((hP1.sub hP2).add hP3).sub hP4).add hP5).sub hP6)
  have hR := hR_real.ofReal_comp
  have huniq := (hL.congr_of_eventuallyEq heq.symm).unique hR
  have hneg := congr_arg Neg.neg huniq
  simp only [neg_neg, show 2 * (5 + 1) = 12 by norm_num] at hneg
  rw [hneg, ← Complex.ofReal_neg]
  congr 1
  simp only [Pi.add_apply, Pi.sub_apply, d, r]
  field_simp [hb.ne']
  ring

/-- Linearity helper for the Fourier transform of a real linear combination of integrable functions. -/
lemma fourier_add_const_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {f g : V → ℂ} (hf : Integrable f) (hg : Integrable g) (a b : ℂ) (w : V) :
    𝓕 (fun v => a * f v + b * g v) w = a * 𝓕 f w + b * 𝓕 g w := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
  have hsmul : ∀ v : V,
      Real.fourierChar (-⟪v, w⟫) • (a * f v + b * g v) =
        a * (Real.fourierChar (-⟪v, w⟫) • f v) + b * (Real.fourierChar (-⟪v, w⟫) • g v) := by
    intro v; simp [Circle.smul_def]; ring
  simp_rw [hsmul]
  have hif : Integrable (fun v : V => Real.fourierChar (-⟪v, w⟫) • f v) := by
    refine hf.norm.mono' ?_ (ae_of_all _ fun v => ?_)
    · exact ((Real.continuous_fourierChar.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
        hf.aestronglyMeasurable)
    · simp [Circle.norm_smul]
  have hig : Integrable (fun v : V => Real.fourierChar (-⟪v, w⟫) • g v) := by
    refine hg.norm.mono' ?_ (ae_of_all _ fun v => ?_)
    · exact ((Real.continuous_fourierChar.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
        hg.aestronglyMeasurable)
    · simp [Circle.norm_smul]
  rw [integral_add (hif.const_mul a) (hig.const_mul b), integral_const_mul, integral_const_mul]

/-- **Exact Laguerre-Gaussian Eigenfunction (`k = 1`, eigenvalue `-1`)** in any dimension `d`:
`𝓕 [L_1^(d/2 - 1)(2π ‖v‖²) e^{-π ‖v‖²}](w) = - L_1^(d/2 - 1)(2π ‖w‖²) e^{-π ‖w‖²}`. -/
theorem fourier_laguerre1_eigenfunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => ((laguerrePoly 1 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) w =
      -(((laguerrePoly 1 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖w‖ ^ 2) *
        Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 := fourier_gaussian_unit (V := V) w
  have h1 := fourier_normSq_mul_gaussian (V := V) Real.pi_pos w
  have hint0 : Integrable (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 0 Real.pi_pos
  have hint1 : Integrable (fun v : V =>
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 1 Real.pi_pos
  have hfun : (fun v : V =>
      ((laguerrePoly 1 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
          Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      (fun v : V => (((Module.finrank ℝ V : ℝ) / 2 : ℝ) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        (-(2 * Real.pi : ℝ) : ℂ) *
          (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) := by
    ext v
    have hexp : ((Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [laguerrePoly_one, Complex.ofReal_mul, hexp]
    push_cast
    ring
  rw [hfun, fourier_add_const_mul hint0 hint1, h0, h1]
  have hexp_w : Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp_div : Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi) = Real.exp (-Real.pi * ‖w‖ ^ 2) := by
    congr 1; field_simp [Real.pi_ne_zero]
  rw [div_self Real.pi_ne_zero, Real.one_rpow, one_mul, hexp_div, hexp_w]
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  simp only [laguerrePoly_one]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Exact Laguerre-Gaussian Eigenfunction (`k = 2`, eigenvalue `+1`)** in any dimension `d`:
`𝓕 [L_2^(d/2 - 1)(2π ‖v‖²) e^{-π ‖v‖²}](w) = L_2^(d/2 - 1)(2π ‖w‖²) e^{-π ‖w‖²}`. -/
theorem fourier_laguerre2_eigenfunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => ((laguerrePoly 2 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) w =
      (((laguerrePoly 2 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖w‖ ^ 2) *
        Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 := fourier_gaussian_unit (V := V) w
  have h1 := fourier_normSq_mul_gaussian (V := V) Real.pi_pos w
  have h2 := fourier_normPow4_mul_gaussian (V := V) Real.pi_pos w
  have hint0 : Integrable (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 0 Real.pi_pos
  have hint1 : Integrable (fun v : V =>
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 1 Real.pi_pos
  have hint2 : Integrable (fun v : V =>
      ((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 2 Real.pi_pos
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set c0 : ℂ := ((d * (d + 2) / 8 : ℝ) : ℂ)
  set c1 : ℂ := ((-(d + 2) * Real.pi : ℝ) : ℂ)
  set c2 : ℂ := ((2 * Real.pi ^ 2 : ℝ) : ℂ)
  have hfun : (fun v : V =>
      ((laguerrePoly 2 (d / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
          Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      (fun v : V => (c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
          c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) := by
    ext v
    have hexp : ((Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [laguerrePoly_two, Complex.ofReal_mul, hexp, c0, c1, c2]
    push_cast
    ring
  rw [hfun]
  have hint01 : Integrable (fun v : V =>
      c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    (hint0.const_mul c0).add (hint1.const_mul c1)
  have hlin1 := fourier_add_const_mul hint01 hint2 1 c2 w
  simp only [one_mul] at hlin1
  rw [hlin1, fourier_add_const_mul hint0 hint1 c0 c1 w, h0, h1, h2]
  have hexp_w : Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp_div : Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi) = Real.exp (-Real.pi * ‖w‖ ^ 2) := by
    congr 1; field_simp [Real.pi_ne_zero]
  rw [div_self Real.pi_ne_zero, Real.one_rpow, one_mul, hexp_div, hexp_w]
  simp only [c0, c1, c2, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  simp only [laguerrePoly_two]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Exact Laguerre-Gaussian Eigenfunction (`k = 3`, eigenvalue `-1`)** in any dimension `d`:
`𝓕 [L_3^(d/2 - 1)(2π ‖v‖²) e^{-π ‖v‖²}](w) = - L_3^(d/2 - 1)(2π ‖w‖²) e^{-π ‖w‖²}`. -/
theorem fourier_laguerre3_eigenfunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => ((laguerrePoly 3 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) w =
      -(((laguerrePoly 3 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖w‖ ^ 2) *
        Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 := fourier_gaussian_unit (V := V) w
  have h1 := fourier_normSq_mul_gaussian (V := V) Real.pi_pos w
  have h2 := fourier_normPow4_mul_gaussian (V := V) Real.pi_pos w
  have h3 := fourier_normPow6_mul_gaussian (V := V) Real.pi_pos w
  have hint0 : Integrable (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 0 Real.pi_pos
  have hint1 : Integrable (fun v : V =>
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 1 Real.pi_pos
  have hint2 : Integrable (fun v : V =>
      ((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 2 Real.pi_pos
  have hint3 : Integrable (fun v : V =>
      ((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 3 Real.pi_pos
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set c0 : ℂ := ((d * (d + 2) * (d + 4) / 48 : ℝ) : ℂ)
  set c1 : ℂ := ((-(d + 2) * (d + 4) * Real.pi / 4 : ℝ) : ℂ)
  set c2 : ℂ := (((d + 4) * Real.pi ^ 2 : ℝ) : ℂ)
  set c3 : ℂ := ((-4 * Real.pi ^ 3 / 3 : ℝ) : ℂ)
  have hfun : (fun v : V =>
      ((laguerrePoly 3 (d / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
          Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      (fun v : V => ((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
            c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
          c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) := by
    ext v
    have hexp : ((Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [laguerrePoly_three, Complex.ofReal_mul, hexp, c0, c1, c2, c3]
    push_cast; ring
  rw [hfun]
  have hint01 : Integrable (fun v : V =>
      c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    (hint0.const_mul c0).add (hint1.const_mul c1)
  have hint012 : Integrable (fun v : V =>
      (c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hint01.add (hint2.const_mul c2)
  have hlin2 := fourier_add_const_mul hint012 hint3 1 c3 w
  have hlin1 := fourier_add_const_mul hint01 hint2 1 c2 w
  simp only [one_mul] at hlin2 hlin1
  rw [hlin2, hlin1, fourier_add_const_mul hint0 hint1 c0 c1 w, h0, h1, h2, h3]
  have hexp_w : Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp_div : Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi) = Real.exp (-Real.pi * ‖w‖ ^ 2) := by
    congr 1; field_simp [Real.pi_ne_zero]
  rw [div_self Real.pi_ne_zero, Real.one_rpow, one_mul, hexp_div, hexp_w]
  simp only [c0, c1, c2, c3, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  simp only [laguerrePoly_three]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Exact Laguerre-Gaussian Eigenfunction (`k = 4`, eigenvalue `+1`)** in any dimension `d`:
`𝓕 [L_4^(d/2 - 1)(2π ‖v‖²) e^{-π ‖v‖²}](w) = L_4^(d/2 - 1)(2π ‖w‖²) e^{-π ‖w‖²}`. -/
theorem fourier_laguerre4_eigenfunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => ((laguerrePoly 4 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) w =
      (((laguerrePoly 4 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖w‖ ^ 2) *
        Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 := fourier_gaussian_unit (V := V) w
  have h1 := fourier_normSq_mul_gaussian (V := V) Real.pi_pos w
  have h2 := fourier_normPow4_mul_gaussian (V := V) Real.pi_pos w
  have h3 := fourier_normPow6_mul_gaussian (V := V) Real.pi_pos w
  have h4 := fourier_normPow8_mul_gaussian (V := V) Real.pi_pos w
  have hint0 : Integrable (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 0 Real.pi_pos
  have hint1 : Integrable (fun v : V =>
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 1 Real.pi_pos
  have hint2 : Integrable (fun v : V =>
      ((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 2 Real.pi_pos
  have hint3 : Integrable (fun v : V =>
      ((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 3 Real.pi_pos
  have hint4 : Integrable (fun v : V =>
      ((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 4 Real.pi_pos
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set c0 : ℂ := ((d * (d + 2) * (d + 4) * (d + 6) / 384 : ℝ) : ℂ)
  set c1 : ℂ := ((-(d + 2) * (d + 4) * (d + 6) * Real.pi / 24 : ℝ) : ℂ)
  set c2 : ℂ := (((d + 4) * (d + 6) * Real.pi ^ 2 / 4 : ℝ) : ℂ)
  set c3 : ℂ := ((-2 * (d + 6) * Real.pi ^ 3 / 3 : ℝ) : ℂ)
  set c4 : ℂ := ((2 * Real.pi ^ 4 / 3 : ℝ) : ℂ)
  have hfun : (fun v : V =>
      ((laguerrePoly 4 (d / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
          Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      (fun v : V => (((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
              c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
            c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
          c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c4 * (((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) := by
    ext v
    have hexp : ((Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [laguerrePoly_four, Complex.ofReal_mul, hexp, c0, c1, c2, c3, c4]
    push_cast; ring
  rw [hfun]
  have hint01 : Integrable (fun v : V =>
      c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    (hint0.const_mul c0).add (hint1.const_mul c1)
  have hint012 : Integrable (fun v : V =>
      (c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hint01.add (hint2.const_mul c2)
  have hint0123 : Integrable (fun v : V =>
      ((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hint012.add (hint3.const_mul c3)
  have hlin3 := fourier_add_const_mul hint0123 hint4 1 c4 w
  have hlin2 := fourier_add_const_mul hint012 hint3 1 c3 w
  have hlin1 := fourier_add_const_mul hint01 hint2 1 c2 w
  simp only [one_mul] at hlin3 hlin2 hlin1
  rw [hlin3, hlin2, hlin1, fourier_add_const_mul hint0 hint1 c0 c1 w, h0, h1, h2, h3, h4]
  have hexp_w : Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp_div : Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi) = Real.exp (-Real.pi * ‖w‖ ^ 2) := by
    congr 1; field_simp [Real.pi_ne_zero]
  rw [div_self Real.pi_ne_zero, Real.one_rpow, one_mul, hexp_div, hexp_w]
  simp only [c0, c1, c2, c3, c4, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  simp only [laguerrePoly_four]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Exact Laguerre-Gaussian Eigenfunction (`k = 6`, eigenvalue `+1`)** in any dimension `d`:
`𝓕 [L_6^(d/2 - 1)(2π ‖v‖²) e^{-π ‖v‖²}](w) = L_6^(d/2 - 1)(2π ‖w‖²) e^{-π ‖w‖²}`. -/
theorem fourier_laguerre6_eigenfunction {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (w : V) :
    𝓕 (fun v : V => ((laguerrePoly 6 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
        Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) w =
      (((laguerrePoly 6 ((Module.finrank ℝ V : ℝ) / 2 - 1) (2 * Real.pi * ‖w‖ ^ 2) *
        Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ)) := by
  have h0 := fourier_gaussian_unit (V := V) w
  have h1 := fourier_normSq_mul_gaussian (V := V) Real.pi_pos w
  have h2 := fourier_normPow4_mul_gaussian (V := V) Real.pi_pos w
  have h3 := fourier_normPow6_mul_gaussian (V := V) Real.pi_pos w
  have h4 := fourier_normPow8_mul_gaussian (V := V) Real.pi_pos w
  have h5 := fourier_normPow10_mul_gaussian (V := V) Real.pi_pos w
  have h6 := fourier_normPow12_mul_gaussian (V := V) Real.pi_pos w
  have hint0 : Integrable (fun v : V => Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 0 Real.pi_pos
  have hint1 : Integrable (fun v : V =>
      ((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 1 Real.pi_pos
  have hint2 : Integrable (fun v : V =>
      ((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 2 Real.pi_pos
  have hint3 : Integrable (fun v : V =>
      ((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 3 Real.pi_pos
  have hint4 : Integrable (fun v : V =>
      ((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 4 Real.pi_pos
  have hint5 : Integrable (fun v : V =>
      ((‖v‖ ^ 10 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 5 Real.pi_pos
  have hint6 : Integrable (fun v : V =>
      ((‖v‖ ^ 12 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2)) := by
    simpa using integrable_norm_pow_mul_cexp_neg_sq (V := V) 6 Real.pi_pos
  set d : ℝ := (Module.finrank ℝ V : ℝ)
  set c0 : ℂ := ((d * (d + 2) * (d + 4) * (d + 6) * (d + 8) * (d + 10) / 46080 : ℝ) : ℂ)
  set c1 : ℂ := ((-(d + 2) * (d + 4) * (d + 6) * (d + 8) * (d + 10) * Real.pi / 1920 : ℝ) : ℂ)
  set c2 : ℂ := (((d + 4) * (d + 6) * (d + 8) * (d + 10) * Real.pi ^ 2 / 192 : ℝ) : ℂ)
  set c3 : ℂ := ((-(d + 6) * (d + 8) * (d + 10) * Real.pi ^ 3 / 36 : ℝ) : ℂ)
  set c4 : ℂ := (((d + 8) * (d + 10) * Real.pi ^ 4 / 12 : ℝ) : ℂ)
  set c5 : ℂ := ((-2 * (d + 10) * Real.pi ^ 5 / 15 : ℝ) : ℂ)
  set c6 : ℂ := ((4 * Real.pi ^ 6 / 45 : ℝ) : ℂ)
  have hfun : (fun v : V =>
      ((laguerrePoly 6 (d / 2 - 1) (2 * Real.pi * ‖v‖ ^ 2) *
          Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ)) =
      (fun v : V => (((((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
                c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
              c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
            c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
          c4 * (((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c5 * (((‖v‖ ^ 10 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
      c6 * (((‖v‖ ^ 12 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) := by
    ext v
    have hexp : ((Real.exp (-Real.pi * ‖v‖ ^ 2) : ℝ) : ℂ) =
        Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    simp only [laguerrePoly_six, Complex.ofReal_mul, hexp, c0, c1, c2, c3, c4, c5, c6]
    push_cast; ring
  rw [hfun]
  have hi01 : Integrable (fun v : V =>
      c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    (hint0.const_mul c0).add (hint1.const_mul c1)
  have hi02 : Integrable (fun v : V =>
      (c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hi01.add (hint2.const_mul c2)
  have hi03 : Integrable (fun v : V =>
      ((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hi02.add (hint3.const_mul c3)
  have hi04 : Integrable (fun v : V =>
      (((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c4 * (((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hi03.add (hint4.const_mul c4)
  have hi05 : Integrable (fun v : V =>
      ((((c0 * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) +
        c1 * (((‖v‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c2 * (((‖v‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c3 * (((‖v‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c4 * (((‖v‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) +
        c5 * (((‖v‖ ^ 10 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2))) :=
    hi04.add (hint5.const_mul c5)
  have hl5 := fourier_add_const_mul hi05 hint6 1 c6 w
  have hl4 := fourier_add_const_mul hi04 hint5 1 c5 w
  have hl3 := fourier_add_const_mul hi03 hint4 1 c4 w
  have hl2 := fourier_add_const_mul hi02 hint3 1 c3 w
  have hl1 := fourier_add_const_mul hi01 hint2 1 c2 w
  simp only [one_mul] at hl5 hl4 hl3 hl2 hl1
  rw [hl5, hl4, hl3, hl2, hl1, fourier_add_const_mul hint0 hint1 c0 c1 w, h0, h1, h2, h3, h4, h5, h6]
  have hexp_w : Complex.exp (-(Real.pi : ℂ) * (‖w‖ : ℂ) ^ 2) =
      ((Real.exp (-Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have hexp_div : Real.exp (-Real.pi ^ 2 * ‖w‖ ^ 2 / Real.pi) = Real.exp (-Real.pi * ‖w‖ ^ 2) := by
    congr 1; field_simp [Real.pi_ne_zero]
  rw [div_self Real.pi_ne_zero, Real.one_rpow, one_mul, hexp_div, hexp_w]
  simp only [c0, c1, c2, c3, c4, c5, c6, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  simp only [laguerrePoly_six]
  field_simp [Real.pi_ne_zero]
  ring

end RadialLaguerre

/-! ## Part III: Bourgain-Clozel-Kahane (2010) Sign-Uncertainty Witnesses -/

section BCKUncertainty

/-- A **Bourgain-Clozel-Kahane (BCK) `+1` Fourier eigenfunction witness** in dimension `d`
with radius `r ≥ 0`: a nonzero real-valued function `f : EuclideanSpace ℝ (Fin d) → ℝ`
that is its own Fourier transform (`𝓕 f = f`), satisfies `f 0 ≤ 0` (hence `𝓕 f 0 ≤ 0`),
and is nonnegative outside the ball of radius `r` (`∀ x, r ≤ ‖x‖ → 0 ≤ f x`, hence likewise for `𝓕 f`). -/
structure IsBCKWitness (d : ℕ) (r : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  nonneg_radius : 0 ≤ r
  fourier_eigen : ∀ ξ : EuclideanSpace ℝ (Fin d),
    𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (f x : ℂ)) ξ = (f ξ : ℂ)
  non_trivial : ∃ x : EuclideanSpace ℝ (Fin d), 0 < f x
  origin_nonpos : f 0 ≤ 0
  eventually_nonneg : ∀ x : EuclideanSpace ℝ (Fin d), r ≤ ‖x‖ → 0 ≤ f x

/-- **General-Dimension Degree-2 BCK Witness Theorem**:
For every dimension `d ≥ 1`, the radial Laguerre-Gaussian combination
`f(x) = (L_2^(d/2 - 1)(2π ‖x‖²) - d(d+2)/8 · L_0^(d/2 - 1)(2π ‖x‖²)) e^{-π ‖x‖²}`
is a valid `+1` Fourier eigenfunction BCK witness with admissible radius (upper bound on the
sign-change radius) `r = √((d + 2) / (2π))`. -/
theorem bck_degree2_witness_all_dims (d : ℕ) (hd : 1 ≤ d) :
    IsBCKWitness d (Real.sqrt (((d : ℝ) + 2) / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin d) =>
        (laguerrePoly 2 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) -
          (d : ℝ) * ((d : ℝ) + 2) / 8 *
            laguerrePoly 0 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  set α : ℝ := (d : ℝ) / 2 - 1
  set c : ℝ := (d : ℝ) * ((d : ℝ) + 2) / 8
  have hpoly : ∀ u : ℝ,
      laguerrePoly 2 α u - c * laguerrePoly 0 α u = u * (u - ((d : ℝ) + 2)) / 2 := by
    intro u
    simp only [laguerrePoly_two, laguerrePoly_zero, α, c]
    ring
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hL2 := fourier_laguerre2_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL0 := fourier_gaussian_unit (V := EuclideanSpace ℝ (Fin d)) ξ
    rw [hfin] at hL2
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
      simpa using integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 0 Real.pi_pos
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have h1 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 1 Real.pi_pos
      have h2 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 2 Real.pi_pos
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => (((d : ℝ) * ((d : ℝ) + 2) / 8 : ℝ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            (((-((d : ℝ) + 2) * Real.pi : ℝ) : ℂ) *
                (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
              ((2 * Real.pi ^ 2 : ℝ) : ℂ) *
                (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_two, α, Complex.ofReal_mul, hexp]
        push_cast; ring
      rw [heq]
      exact (hint0.const_mul _).add ((h1.const_mul _).add (h2.const_mul _))
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) =>
        (((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) - c * laguerrePoly 0 α (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        (fun x => (1 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) +
          (-(c : ℂ)) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
      ext x
      have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_sub, hexp]
      ring
    rw [hsplit, fourier_add_const_mul hint2 hint0 1 (-(c : ℂ)) ξ, hL2, hL0]
    have hexp : Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]
    simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  · have hpos_d : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    let e0 : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then Real.sqrt (((d : ℝ) + 3) / (2 * Real.pi)) else 0)
    refine ⟨e0, ?_⟩
    have hnorm_sq : ‖e0‖ ^ 2 = ((d : ℝ) + 3) / (2 * Real.pi) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp only [e0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
      · intro i _ hi
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp [e0, hne]
      · intro h; exact absurd h0 h
    rw [hpoly, hnorm_sq]
    have hu : 2 * Real.pi * (((d : ℝ) + 3) / (2 * Real.pi)) = (d : ℝ) + 3 := by
      field_simp [Real.pi_ne_zero]
    rw [hu]
    have h1 : 0 < ((d : ℝ) + 3) * (((d : ℝ) + 3) - ((d : ℝ) + 2)) / 2 := by linarith
    exact mul_pos h1 (Real.exp_pos _)
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero, hpoly]
    norm_num
  · intro x hx
    rw [hpoly]
    have hnonneg_rad : 0 ≤ ((d : ℝ) + 2) / (2 * Real.pi) := by positivity
    have hsq : ((d : ℝ) + 2) / (2 * Real.pi) ≤ ‖x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rwa [Real.sq_sqrt hnonneg_rad] at h1
    have hu : (d : ℝ) + 2 ≤ 2 * Real.pi * ‖x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at this
    have hu0 : 0 ≤ 2 * Real.pi * ‖x‖ ^ 2 := by positivity
    have hpoly_nonneg : 0 ≤ 2 * Real.pi * ‖x‖ ^ 2 * (2 * Real.pi * ‖x‖ ^ 2 - ((d : ℝ) + 2)) / 2 := by
      nlinarith
    exact mul_nonneg hpoly_nonneg (Real.exp_pos _).le

/-- **General Degree-4 (`m = 2`) BCK `+1` Eigenfunction Witness Builder**:
For any dimension `d ≥ 1`, any real coefficients `c0 c2 c4 : ℝ`, and any threshold `u₀ ≥ 0`,
if `P(u) = c0 L_0 + c2 L_2 + c4 L_4` (with `α = d/2 - 1`) satisfies `P(0) ≤ 0`, `∃ u ≥ 0, 0 < P(u)`,
and `∀ u ≥ u₀, 0 ≤ P(u)`, then `x ↦ P(2π ‖x‖²) e^{-π ‖x‖²}` is a verified `+1` Fourier
eigenfunction BCK witness with admissible radius (upper bound on the sign-change radius)
`r = √(u₀ / (2π))`. -/
theorem bck_degree4_witness_of_cert (d : ℕ) (hd : 1 ≤ d) (c0 c2 c4 u₀ : ℝ) (hu₀ : 0 ≤ u₀)
    (h0 : c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) 0 +
          c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) 0 +
          c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) 0 ≤ 0)
    (hpos : ∃ u : ℝ, 0 ≤ u ∧
          0 < c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) u +
              c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) u +
              c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) u)
    (hge : ∀ u : ℝ, u₀ ≤ u →
          0 ≤ c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) u +
              c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) u +
              c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) u) :
    IsBCKWitness d (Real.sqrt (u₀ / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin d) =>
        (c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  set α : ℝ := (d : ℝ) / 2 - 1
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hL0 := fourier_gaussian_unit (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL2 := fourier_laguerre2_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL4 := fourier_laguerre4_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    rw [hfin] at hL2 hL4
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
      simpa using integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 0 Real.pi_pos
    have hint1 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 1 Real.pi_pos
    have hint2 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 2 Real.pi_pos
    have hint3 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 3 Real.pi_pos
    have hint4 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 4 Real.pi_pos
    have hintL2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => (((d : ℝ) * ((d : ℝ) + 2) / 8 : ℝ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            (((-((d : ℝ) + 2) * Real.pi : ℝ) : ℂ) *
                (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
              ((2 * Real.pi ^ 2 : ℝ) : ℂ) *
                (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_two, α, Complex.ofReal_mul, hexp]; push_cast; ring
      rw [heq]
      exact (hint0.const_mul _).add ((hint1.const_mul _).add (hint2.const_mul _))
    have hintL4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => ((((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) / 384 : ℝ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            ((-((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) * Real.pi / 24 : ℝ) : ℂ) *
              (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
            (((((d : ℝ) + 4) * ((d : ℝ) + 6) * Real.pi ^ 2 / 4 : ℝ) : ℂ) *
                (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
              (((-2 * ((d : ℝ) + 6) * Real.pi ^ 3 / 3 : ℝ) : ℂ) *
                  (((‖x‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
                ((2 * Real.pi ^ 4 / 3 : ℝ) : ℂ) *
                  (((‖x‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_four, α, Complex.ofReal_mul, hexp]; push_cast; ring
      rw [heq]
      exact ((hint0.const_mul _).add (hint1.const_mul _)).add
        ((hint2.const_mul _).add ((hint3.const_mul _).add (hint4.const_mul _)))
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) =>
        (((c0 * laguerrePoly 0 α (2 * Real.pi * ‖x‖ ^ 2) +
           c2 * laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) +
           c4 * laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        (fun x => (1 : ℂ) * ((c0 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            (c2 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
              Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) +
          (c4 : ℂ) * ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      ext x
      have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_add, hexp]
      ring
    have hint02 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (c0 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
          (c2 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
      (hint0.const_mul _).add (hintL2.const_mul _)
    rw [hsplit, fourier_add_const_mul hint02 hintL4 1 (c4 : ℂ) ξ, one_mul,
      fourier_add_const_mul hint0 hintL2 (c0 : ℂ) (c2 : ℂ) ξ, hL0, hL2, hL4]
    have hexp : Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]
    simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · obtain ⟨u, hu_nn, hu_pos⟩ := hpos
    let e0 : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then Real.sqrt (u / (2 * Real.pi)) else 0)
    refine ⟨e0, ?_⟩
    have hnorm_sq : ‖e0‖ ^ 2 = u / (2 * Real.pi) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0mem : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp only [e0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
      · intro i _ hi
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp [e0, hne]
      · intro h; exact absurd h0mem h
    rw [hnorm_sq]
    have hu_eq : 2 * Real.pi * (u / (2 * Real.pi)) = u := by field_simp [Real.pi_ne_zero]
    rw [hu_eq]
    exact mul_pos hu_pos (Real.exp_pos _)
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le
  · intro x hx
    have hnonneg_rad : 0 ≤ u₀ / (2 * Real.pi) := by positivity
    have hsq : u₀ / (2 * Real.pi) ≤ ‖x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rwa [Real.sq_sqrt hnonneg_rad] at h1
    have hu : u₀ ≤ 2 * Real.pi * ‖x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at this
    exact mul_nonneg (hge _ hu) (Real.exp_pos _).le

/-- **General Degree-6 (`m = 3`) BCK `+1` Eigenfunction Witness Builder**:
For any dimension `d ≥ 1`, any real coefficients `c0 c2 c4 c6 : ℝ`, and any threshold `u₀ ≥ 0`,
if `P(u) = c0 L_0 + c2 L_2 + c4 L_4 + c6 L_6` (with `α = d/2 - 1`) satisfies `P(0) ≤ 0`,
`∃ u ≥ 0, 0 < P(u)`, and `∀ u ≥ u₀, 0 ≤ P(u)`, then `x ↦ P(2π ‖x‖²) e^{-π ‖x‖²}` is a verified
`+1` Fourier eigenfunction BCK witness with admissible radius (upper bound on the sign-change
radius) `r = √(u₀ / (2π))`. -/
theorem bck_degree6_witness_of_cert (d : ℕ) (hd : 1 ≤ d) (c0 c2 c4 c6 u₀ : ℝ) (hu₀ : 0 ≤ u₀)
    (h0 : c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) 0 +
          c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) 0 +
          c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) 0 +
          c6 * laguerrePoly 6 ((d : ℝ) / 2 - 1) 0 ≤ 0)
    (hpos : ∃ u : ℝ, 0 ≤ u ∧
          0 < c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) u +
              c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) u +
              c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) u +
              c6 * laguerrePoly 6 ((d : ℝ) / 2 - 1) u)
    (hge : ∀ u : ℝ, u₀ ≤ u →
          0 ≤ c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) u +
              c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) u +
              c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) u +
              c6 * laguerrePoly 6 ((d : ℝ) / 2 - 1) u) :
    IsBCKWitness d (Real.sqrt (u₀ / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin d) =>
        (c0 * laguerrePoly 0 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         c2 * laguerrePoly 2 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         c4 * laguerrePoly 4 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         c6 * laguerrePoly 6 ((d : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  set α : ℝ := (d : ℝ) / 2 - 1
  refine ⟨Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · intro ξ
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
    have hL0 := fourier_gaussian_unit (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL2 := fourier_laguerre2_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL4 := fourier_laguerre4_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    have hL6 := fourier_laguerre6_eigenfunction (V := EuclideanSpace ℝ (Fin d)) ξ
    rw [hfin] at hL2 hL4 hL6
    have hint0 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) := by
      simpa using integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 0 Real.pi_pos
    have hint1 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 1 Real.pi_pos
    have hint2 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 2 Real.pi_pos
    have hint3 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 3 Real.pi_pos
    have hint4 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 4 Real.pi_pos
    have hint5 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 5 Real.pi_pos
    have hint6 := integrable_norm_pow_mul_cexp_neg_sq (V := EuclideanSpace ℝ (Fin d)) 6 Real.pi_pos
    have hintL2 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => (((d : ℝ) * ((d : ℝ) + 2) / 8 : ℝ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            (((-((d : ℝ) + 2) * Real.pi : ℝ) : ℂ) *
                (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
              ((2 * Real.pi ^ 2 : ℝ) : ℂ) *
                (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_two, α, Complex.ofReal_mul, hexp]; push_cast; ring
      rw [heq]
      exact (hint0.const_mul _).add ((hint1.const_mul _).add (hint2.const_mul _))
    have hintL4 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => ((((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) / 384 : ℝ) : ℂ) *
              Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            ((-((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) * Real.pi / 24 : ℝ) : ℂ) *
              (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
            (((((d : ℝ) + 4) * ((d : ℝ) + 6) * Real.pi ^ 2 / 4 : ℝ) : ℂ) *
                (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
              (((-2 * ((d : ℝ) + 6) * Real.pi ^ 3 / 3 : ℝ) : ℂ) *
                  (((‖x‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2)) +
                ((2 * Real.pi ^ 4 / 3 : ℝ) : ℂ) *
                  (((‖x‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_four, α, Complex.ofReal_mul, hexp]; push_cast; ring
      rw [heq]
      exact ((hint0.const_mul _).add (hint1.const_mul _)).add
        ((hint2.const_mul _).add ((hint3.const_mul _).add (hint4.const_mul _)))
    have hintL6 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        ((laguerrePoly 6 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      set k0 : ℂ := (((d : ℝ) * ((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) *
          ((d : ℝ) + 8) * ((d : ℝ) + 10) / 46080 : ℝ) : ℂ)
      set k1 : ℂ := ((-((d : ℝ) + 2) * ((d : ℝ) + 4) * ((d : ℝ) + 6) * ((d : ℝ) + 8) *
          ((d : ℝ) + 10) * Real.pi / 1920 : ℝ) : ℂ)
      set k2 : ℂ := ((((d : ℝ) + 4) * ((d : ℝ) + 6) * ((d : ℝ) + 8) * ((d : ℝ) + 10) *
          Real.pi ^ 2 / 192 : ℝ) : ℂ)
      set k3 : ℂ := ((-((d : ℝ) + 6) * ((d : ℝ) + 8) * ((d : ℝ) + 10) * Real.pi ^ 3 / 36 : ℝ) : ℂ)
      set k4 : ℂ := ((((d : ℝ) + 8) * ((d : ℝ) + 10) * Real.pi ^ 4 / 12 : ℝ) : ℂ)
      set k5 : ℂ := ((-2 * ((d : ℝ) + 10) * Real.pi ^ 5 / 15 : ℝ) : ℂ)
      set k6 : ℂ := ((4 * Real.pi ^ 6 / 45 : ℝ) : ℂ)
      have heq : (fun x : EuclideanSpace ℝ (Fin d) =>
          ((laguerrePoly 6 α (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
          (fun x => (((((k0 * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
                k1 * (((‖x‖ ^ 2 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
              k2 * (((‖x‖ ^ 4 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
            k3 * (((‖x‖ ^ 6 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
          k4 * (((‖x‖ ^ 8 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
        k5 * (((‖x‖ ^ 10 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) +
      k6 * (((‖x‖ ^ 12 : ℝ) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2))) := by
        ext x
        have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
            Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        simp only [laguerrePoly_six, α, Complex.ofReal_mul, hexp, k0, k1, k2, k3, k4, k5, k6]
        push_cast; ring
      rw [heq]
      exact ((((((hint0.const_mul k0).add (hint1.const_mul k1)).add (hint2.const_mul k2)).add
        (hint3.const_mul k3)).add (hint4.const_mul k4)).add (hint5.const_mul k5)).add
        (hint6.const_mul k6)
    have hsplit : (fun x : EuclideanSpace ℝ (Fin d) =>
        (((c0 * laguerrePoly 0 α (2 * Real.pi * ‖x‖ ^ 2) +
           c2 * laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) +
           c4 * laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) +
           c6 * laguerrePoly 6 α (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) =
        (fun x => (1 : ℂ) * ((1 : ℂ) * ((c0 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
            (c2 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
              Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) +
          (c4 : ℂ) * ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) +
          (c6 : ℂ) * ((laguerrePoly 6 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      ext x
      have hexp : ((Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ) =
          Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) := by
        rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_add, hexp]
      ring
    have hint02 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (c0 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
          (c2 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
      (hint0.const_mul _).add (hintL2.const_mul _)
    have hint024 : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        (1 : ℂ) * ((c0 : ℂ) * Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2) +
          (c2 : ℂ) * ((laguerrePoly 2 α (2 * Real.pi * ‖x‖ ^ 2) *
            Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) +
        (c4 : ℂ) * ((laguerrePoly 4 α (2 * Real.pi * ‖x‖ ^ 2) *
          Real.exp (-Real.pi * ‖x‖ ^ 2) : ℝ) : ℂ)) :=
      (hint02.const_mul _).add (hintL4.const_mul _)
    rw [hsplit, fourier_add_const_mul hint024 hintL6 1 (c6 : ℂ) ξ, one_mul,
      fourier_add_const_mul hint02 hintL4 1 (c4 : ℂ) ξ, one_mul,
      fourier_add_const_mul hint0 hintL2 (c0 : ℂ) (c2 : ℂ) ξ, hL0, hL2, hL4, hL6]
    have hexp : Complex.exp (-(Real.pi : ℂ) * (‖ξ‖ : ℂ) ^ 2) =
        ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp]
    simp only [laguerrePoly_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_add]
    ring
  · obtain ⟨u, hu_nn, hu_pos⟩ := hpos
    let e0 : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (fun i : Fin d => if i.val = 0 then Real.sqrt (u / (2 * Real.pi)) else 0)
    refine ⟨e0, ?_⟩
    have hnorm_sq : ‖e0‖ ^ 2 = u / (2 * Real.pi) := by
      rw [EuclideanSpace.norm_sq_eq]
      have h0mem : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d)]
      · simp only [e0, ↓reduceIte, Real.norm_eq_abs, sq_abs]
        exact Real.sq_sqrt (by positivity)
      · intro i _ hi
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp [e0, hne]
      · intro h; exact absurd h0mem h
    rw [hnorm_sq]
    have hu_eq : 2 * Real.pi * (u / (2 * Real.pi)) = u := by field_simp [Real.pi_ne_zero]
    rw [hu_eq]
    exact mul_pos hu_pos (Real.exp_pos _)
  · rw [norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg h0 (Real.exp_pos _).le
  · intro x hx
    have hnonneg_rad : 0 ≤ u₀ / (2 * Real.pi) := by positivity
    have hsq : u₀ / (2 * Real.pi) ≤ ‖x‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
      rwa [Real.sq_sqrt hnonneg_rad] at h1
    have hu : u₀ ≤ 2 * Real.pi * ‖x‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      rwa [mul_div_cancel₀ _ (by positivity : (2 * Real.pi : ℝ) ≠ 0)] at this
    exact mul_nonneg (hge _ hu) (Real.exp_pos _).le

/-! ### Explicit Low-Dimensional BCK Witnesses (`d = 1, 2, 4, 8, 12`) -/

/-- **Dimension `d = 1` Degree-2 Exact BCK Witness** (`u₀ = 3`, `r = √(3 / (2π))`). -/
theorem bck_d1_degree2_witness :
    ∃ f, IsBCKWitness 1 (Real.sqrt (3 / (2 * Real.pi))) f := by
  have h := bck_degree2_witness_all_dims 1 (by norm_num)
  have hr : (((1 : ℕ) : ℝ) + 2) / (2 * Real.pi) = 3 / (2 * Real.pi) := by norm_num
  rw [hr] at h
  exact ⟨_, h⟩

/-- **Dimension `d = 2` Degree-2 Exact BCK Witness** (`u₀ = 4`, `r = √(2 / π)`). -/
theorem bck_d2_degree2_witness :
    ∃ f, IsBCKWitness 2 (Real.sqrt (2 / Real.pi)) f := by
  have h := bck_degree2_witness_all_dims 2 (by norm_num)
  have hr : (((2 : ℕ) : ℝ) + 2) / (2 * Real.pi) = 2 / Real.pi := by
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hr] at h
  exact ⟨_, h⟩

/-- **Dimension `d = 4` Degree-2 Exact BCK Witness** (`u₀ = 6`, `r = √(3 / π)`). -/
theorem bck_d4_degree2_witness :
    ∃ f, IsBCKWitness 4 (Real.sqrt (3 / Real.pi)) f := by
  have h := bck_degree2_witness_all_dims 4 (by norm_num)
  have hr : (((4 : ℕ) : ℝ) + 2) / (2 * Real.pi) = 3 / Real.pi := by
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hr] at h
  exact ⟨_, h⟩

/-- **Dimension `d = 8` Degree-2 Exact BCK Witness** (`u₀ = 10`, `r = √(5 / π)`). -/
theorem bck_d8_degree2_witness :
    ∃ f, IsBCKWitness 8 (Real.sqrt (5 / Real.pi)) f := by
  have h := bck_degree2_witness_all_dims 8 (by norm_num)
  have hr : (((8 : ℕ) : ℝ) + 2) / (2 * Real.pi) = 5 / Real.pi := by
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hr] at h
  exact ⟨_, h⟩

/-- **Dimension `d = 12` Degree-2 Exact BCK Witness** (`u₀ = 14`, `r = √(7 / π)`). -/
theorem bck_d12_degree2_witness :
    ∃ f, IsBCKWitness 12 (Real.sqrt (7 / Real.pi)) f := by
  have h := bck_degree2_witness_all_dims 12 (by norm_num)
  have hr : (((12 : ℕ) : ℝ) + 2) / (2 * Real.pi) = 7 / Real.pi := by
    push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [hr] at h
  exact ⟨_, h⟩

/-- **Dimension `d = 1` Degree-4 Rational BCK Witness** with admissible threshold
`u₀ = 23/10` and admissible radius `r = √(23 / (20π))`. -/
theorem bck_d1_degree4_witness :
    IsBCKWitness 1 (Real.sqrt ((23 / 10 : ℝ) / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin 1) =>
        ((-71 / 128 : ℝ) * laguerrePoly 0 ((1 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (3 / 4 : ℝ) * laguerrePoly 2 ((1 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (1 : ℝ) * laguerrePoly 4 ((1 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  have hcert : ∀ u : ℝ,
      ((-71 / 128 : ℝ) * laguerrePoly 0 ((1 : ℝ) / 2 - 1) u +
       (3 / 4 : ℝ) * laguerrePoly 2 ((1 : ℝ) / 2 - 1) u +
       (1 : ℝ) * laguerrePoly 4 ((1 : ℝ) / 2 - 1) u) =
      u * ((u - 23 / 10) * ((u - 117 / 20) ^ 2 + 147 / 400) + 57 / 1000) / 24 := by
    intro u
    simp only [laguerrePoly_zero, laguerrePoly_two, laguerrePoly_four]
    ring
  have h := bck_degree4_witness_of_cert 1 (by norm_num) (-71 / 128) (3 / 4) 1 (23 / 10) (by norm_num)
    (by rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hcert]; norm_num)
    (⟨10, by norm_num, by rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hcert]; norm_num⟩)
    (fun u hu => by
      rw [show ((1 : ℕ) : ℝ) = (1 : ℝ) by norm_num, hcert]
      have hq : 0 ≤ (u - 117 / 20) ^ 2 + 147 / 400 := by positivity
      have hu0 : 0 ≤ u := by linarith
      have hsub : 0 ≤ u - 23 / 10 := by linarith
      positivity)
  simpa using h

/-- **Dimension `d = 8` Degree-6 Integer-Coefficient BCK Witness** with admissible threshold
`u₀ = 19/2` and admissible radius `r = √(19 / (4π))`. -/
theorem bck_d8_degree6_witness :
    IsBCKWitness 8 (Real.sqrt ((19 / 2 : ℝ) / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin 8) =>
        ((-894 : ℝ) * laguerrePoly 0 ((8 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (109 : ℝ) * laguerrePoly 2 ((8 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (-8 : ℝ) * laguerrePoly 4 ((8 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (1 : ℝ) * laguerrePoly 6 ((8 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  have hcert : ∀ u : ℝ,
      ((-894 : ℝ) * laguerrePoly 0 ((8 : ℝ) / 2 - 1) u +
       (109 : ℝ) * laguerrePoly 2 ((8 : ℝ) / 2 - 1) u +
       (-8 : ℝ) * laguerrePoly 4 ((8 : ℝ) / 2 - 1) u +
       (1 : ℝ) * laguerrePoly 6 ((8 : ℝ) / 2 - 1) u) =
      u * ((u - 19 / 2) * ((u ^ 2 - 89 / 4 * u - 68) ^ 2 +
        931 / 16 * (u - 19377 / 931) ^ 2 + 199923 / 7448) + 67831 / 32) / 720 := by
    intro u
    simp only [laguerrePoly_zero, laguerrePoly_two, laguerrePoly_four, laguerrePoly_six]
    ring
  have h := bck_degree6_witness_of_cert 8 (by norm_num) (-894) 109 (-8) 1 (19 / 2) (by norm_num)
    (by rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num, hcert]; norm_num)
    (⟨20, by norm_num, by rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num, hcert]; norm_num⟩)
    (fun u hu => by
      rw [show ((8 : ℕ) : ℝ) = (8 : ℝ) by norm_num, hcert]
      have hq : 0 ≤ (u ^ 2 - 89 / 4 * u - 68) ^ 2 +
          931 / 16 * (u - 19377 / 931) ^ 2 + 199923 / 7448 := by positivity
      have hu0 : 0 ≤ u := by linarith
      have hsub : 0 ≤ u - 19 / 2 := by linarith
      positivity)
  simpa using h

/-- **Dimension `d = 12` Degree-6 Rational BCK Witness** with admissible threshold
`u₀ = 13` and admissible radius `r = √(13 / (2π))`. -/
theorem bck_d12_degree6_witness :
    IsBCKWitness 12 (Real.sqrt ((13 : ℝ) / (2 * Real.pi)))
      (fun x : EuclideanSpace ℝ (Fin 12) =>
        ((-5607 / 2 : ℝ) * laguerrePoly 0 ((12 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (349 / 2 : ℝ) * laguerrePoly 2 ((12 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (-21 / 2 : ℝ) * laguerrePoly 4 ((12 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2) +
         (1 : ℝ) * laguerrePoly 6 ((12 : ℝ) / 2 - 1) (2 * Real.pi * ‖x‖ ^ 2)) *
          Real.exp (-Real.pi * ‖x‖ ^ 2)) := by
  have hcert : ∀ u : ℝ,
      ((-5607 / 2 : ℝ) * laguerrePoly 0 ((12 : ℝ) / 2 - 1) u +
       (349 / 2 : ℝ) * laguerrePoly 2 ((12 : ℝ) / 2 - 1) u +
       (-21 / 2 : ℝ) * laguerrePoly 4 ((12 : ℝ) / 2 - 1) u +
       (1 : ℝ) * laguerrePoly 6 ((12 : ℝ) / 2 - 1) u) =
      u * ((u - 13) * ((u ^ 2 - 53 / 2 * u - 119 / 2) ^ 2 +
        251 / 4 * (u - 6431 / 251) ^ 2 + 191 / 251) + 4462) / 720 := by
    intro u
    simp only [laguerrePoly_zero, laguerrePoly_two, laguerrePoly_four, laguerrePoly_six]
    ring
  have h := bck_degree6_witness_of_cert 12 (by norm_num) (-5607 / 2) (349 / 2) (-21 / 2) 1 13
    (by norm_num)
    (by rw [show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num, hcert]; norm_num)
    (⟨20, by norm_num, by rw [show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num, hcert]; norm_num⟩)
    (fun u hu => by
      rw [show ((12 : ℕ) : ℝ) = (12 : ℝ) by norm_num, hcert]
      have hq : 0 ≤ (u ^ 2 - 53 / 2 * u - 119 / 2) ^ 2 +
          251 / 4 * (u - 6431 / 251) ^ 2 + 191 / 251 := by positivity
      have hu0 : 0 ≤ u := by linarith
      have hsub : 0 ≤ u - 13 := by linarith
      positivity)
  simpa using h

/-- Elementary real-number comparison of the `d = 12` degree-6 and degree-2 witness radii
with `√2`: `√2 < √(13 / (2π)) < √(14 / (2π))`. (Standalone numeric inequality; does not
formalize `A₊(12) = √2`.) -/
theorem bck_d12_threshold_hierarchy :
    Real.sqrt 2 < Real.sqrt (13 / (2 * Real.pi)) ∧
      Real.sqrt (13 / (2 * Real.pi)) < Real.sqrt (((12 : ℝ) + 2) / (2 * Real.pi)) := by
  have hpi_lt : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]
    linarith
  · refine Real.sqrt_lt_sqrt (by positivity) ?_
    exact div_lt_div_of_pos_right (by norm_num) (by positivity)

end BCKUncertainty

/-!
## Axiom Audit Note
All public theorems and lemmas in `FourierUncertainty` are verified via `#print axioms`
under `leanprover/lean4:v4.35.0` to depend strictly on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms).
-/

end FourierUncertainty
