import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-
# Orthogonal Polynomials and Gaussian Quadrature

Self-contained formalization of the classical theory of monic orthogonal polynomials and
Gaussian quadrature over an arbitrary positive-definite linear functional `L : ℝ[X] →ₗ[ℝ] ℝ`
satisfying `p ≠ 0 → 0 < L (p * p)`:

1. Positive-definite linear functionals, polynomial inner product, self-adjointness of
   multiplication by `X`, and the Cauchy-Schwarz inequality.
2. Gram-Schmidt construction of monic orthogonal polynomials `P_n`, orthogonality to all
   polynomials of degree `< n`, Fourier-orthogonal basis expansion, uniqueness of monic
   orthogonal polynomials, and unique `L^2`-norm minimality among monic degree-`n` polynomials.
3. Exact three-term recurrence `X * P_{n+1} = P_{n+2} + α_{n+1} P_{n+1} + β_n P_n` with
   `β_n = ‖P_{n+1}‖² / ‖P_n‖² > 0`, off-diagonal and confluent Christoffel-Darboux formulas,
   strict positivity of the diagonal reproducing kernel, absence of common real roots of
   consecutive orthogonal polynomials, and simplicity of all real roots.
4. Lagrange interpolatory quadrature, Gaussian quadrature exactness for all polynomials of
   degree `< 2n`, strict positivity and sum identity for Gaussian weights, and universal
   sharpness showing no `n`-point rule is exact on degree `2n`.
5. Concrete non-vacuity instantiation on the Legendre integral functional `∫_{-1}^1 f(x) dx`,
   yielding `P_0 = 1`, `P_1 = X`, `P_2 = X^2 - 1/3`, exact 2-point Gauss-Legendre quadrature
   at `±1 / √3` with weights `1, 1` for all polynomials of degree `< 4`, and explicit failure
   at degree `4` (`0 ≠ 8/45`).

Scope note: general existence of `n` distinct real roots of `P_n`, root interlacing between
`P_n` and `P_{n+1}`, and root location inside the support of a representing measure are out of
scope for the abstract functional layer; for the Legendre instantiation at `n = 2`, distinct
real roots in `(-1, 1)` are discharged explicitly.
-/

namespace OrthogonalPolynomialsQuadratureCore

open scoped BigOperators Polynomial
open Finset Polynomial MeasureTheory

noncomputable section

/- ## 1. Positive Linear Functionals and Polynomial Inner Product -/

/-- A positive-definite linear functional on `ℝ[X]`. -/
structure PositiveLinearFunctional where
  toLinearMap : ℝ[X] →ₗ[ℝ] ℝ
  pos_sq : ∀ p : ℝ[X], p ≠ 0 → 0 < toLinearMap (p * p)

namespace PositiveLinearFunctional

variable (L : PositiveLinearFunctional)

/-- The bilinear inner product `⟪p, q⟫ = L (p * q)` induced by `L`. -/
def inner (p q : ℝ[X]) : ℝ :=
  L.toLinearMap (p * q)

/-- The squared `L^2`-norm `‖p‖² = L (p * p)`. -/
def normSq (p : ℝ[X]) : ℝ :=
  L.inner p p

lemma inner_comm (p q : ℝ[X]) : L.inner p q = L.inner q p := by
  simp [inner, mul_comm]

lemma inner_zero_left (q : ℝ[X]) : L.inner 0 q = 0 := by
  simp [inner]

lemma inner_zero_right (p : ℝ[X]) : L.inner p 0 = 0 := by
  simp [inner]

lemma inner_add_left (p₁ p₂ q : ℝ[X]) :
    L.inner (p₁ + p₂) q = L.inner p₁ q + L.inner p₂ q := by
  simp [inner, add_mul, map_add]

lemma inner_add_right (p q₁ q₂ : ℝ[X]) :
    L.inner p (q₁ + q₂) = L.inner p q₁ + L.inner p q₂ := by
  simp [inner, mul_add, map_add]

lemma inner_sub_left (p₁ p₂ q : ℝ[X]) :
    L.inner (p₁ - p₂) q = L.inner p₁ q - L.inner p₂ q := by
  simp [inner, sub_mul, map_sub]

lemma inner_sub_right (p q₁ q₂ : ℝ[X]) :
    L.inner p (q₁ - q₂) = L.inner p q₁ - L.inner p q₂ := by
  simp [inner, mul_sub, map_sub]

lemma inner_smul_left (c : ℝ) (p q : ℝ[X]) :
    L.inner (c • p) q = c * L.inner p q := by
  simp [inner, map_smul, smul_eq_mul]

lemma inner_smul_right (c : ℝ) (p q : ℝ[X]) :
    L.inner p (c • q) = c * L.inner p q := by
  simp [inner, map_smul, smul_eq_mul]

lemma inner_C_mul_left (c : ℝ) (p q : ℝ[X]) :
    L.inner (C c * p) q = c * L.inner p q := by
  rw [← smul_eq_C_mul, inner_smul_left]

lemma inner_C_mul_right (c : ℝ) (p q : ℝ[X]) :
    L.inner p (C c * q) = c * L.inner p q := by
  rw [← smul_eq_C_mul, inner_smul_right]

lemma inner_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (q : ℝ[X]) :
    L.inner (∑ i ∈ s, f i) q = ∑ i ∈ s, L.inner (f i) q := by
  simp [inner, Finset.sum_mul, map_sum]

lemma inner_sum_right {ι : Type*} (s : Finset ι) (p : ℝ[X]) (f : ι → ℝ[X]) :
    L.inner p (∑ i ∈ s, f i) = ∑ i ∈ s, L.inner p (f i) := by
  simp [inner, Finset.mul_sum, map_sum]

/-- Self-adjointness of multiplication by `X` with respect to `L.inner`. -/
lemma inner_X_mul (p q : ℝ[X]) : L.inner (X * p) q = L.inner p (X * q) := by
  simp only [inner]
  congr 1
  ring

lemma normSq_pos_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) : 0 < L.normSq p :=
  L.pos_sq p hp

lemma normSq_nonneg (p : ℝ[X]) : 0 ≤ L.normSq p := by
  by_cases hp : p = 0
  · simp [hp, normSq, inner]
  · exact le_of_lt (L.normSq_pos_of_ne_zero hp)

lemma normSq_eq_zero_iff (p : ℝ[X]) : L.normSq p = 0 ↔ p = 0 := by
  constructor
  · intro h
    by_contra hp
    exact ne_of_gt (L.normSq_pos_of_ne_zero hp) h
  · intro h
    simp [h, normSq, inner]

lemma normSq_add (p q : ℝ[X]) :
    L.normSq (p + q) = L.normSq p + 2 * L.inner p q + L.normSq q := by
  simp only [normSq, inner_add_left, inner_add_right]
  rw [L.inner_comm q p]
  ring

/-- Cauchy-Schwarz inequality for the polynomial inner product `L.inner`. -/
theorem cauchy_schwarz (p q : ℝ[X]) :
    (L.inner p q) ^ 2 ≤ L.normSq p * L.normSq q := by
  by_cases hq : q = 0
  · simp [hq, inner, normSq]
  · have hqpos : 0 < L.normSq q := L.normSq_pos_of_ne_zero hq
    set t : ℝ := -L.inner p q / L.normSq q
    have hnn : 0 ≤ L.normSq (p + t • q) := L.normSq_nonneg _
    have hexp : L.normSq (p + t • q) =
        L.normSq p + 2 * t * L.inner p q + t ^ 2 * L.normSq q := by
      simp only [normSq, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
      rw [L.inner_comm q p]
      ring
    rw [hexp] at hnn
    have hmul : 0 ≤ (L.normSq p + 2 * t * L.inner p q + t ^ 2 * L.normSq q) * L.normSq q :=
      mul_nonneg hnn (le_of_lt hqpos)
    have hsimp :
        (L.normSq p + 2 * t * L.inner p q + t ^ 2 * L.normSq q) * L.normSq q =
          L.normSq p * L.normSq q - (L.inner p q) ^ 2 := by
      dsimp [t]
      field_simp [ne_of_gt hqpos]
      ring
    linarith

/- ## 2. Monic Orthogonal Polynomials via Gram-Schmidt -/

/-- The `n`-th monic orthogonal polynomial constructed by Gram-Schmidt on `{1, X, X^2, ...}`. -/
def monicOrthoPoly : ℕ → ℝ[X]
  | n =>
    X ^ n - ∑ k : Fin n,
      (L.inner (X ^ n) (monicOrthoPoly k.1) /
        L.normSq (monicOrthoPoly k.1)) • monicOrthoPoly k.1

lemma monicOrthoPoly_def (n : ℕ) :
    L.monicOrthoPoly n =
      X ^ n - ∑ k : Fin n,
        (L.inner (X ^ n) (L.monicOrthoPoly k.1) /
          L.normSq (L.monicOrthoPoly k.1)) • L.monicOrthoPoly k.1 := by
  rw [monicOrthoPoly]

private lemma degree_sum_smul_lt {n : ℕ} (f : Fin n → ℝ[X]) (c : Fin n → ℝ)
    (hdeg : ∀ k : Fin n, (f k).degree < n) :
    (∑ k : Fin n, c k • f k).degree < n := by
  refine lt_of_le_of_lt (Polynomial.degree_sum_le Finset.univ _) ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k _ =>
    lt_of_le_of_lt (Polynomial.degree_smul_le (c k) (f k)) (hdeg k)

/-- Combined strong-induction properties of `monicOrthoPoly`: monicity, degree, and
    pairwise orthogonality. -/
private lemma monicOrthoPoly_spec (n : ℕ) :
    (L.monicOrthoPoly n).Monic ∧
    (L.monicOrthoPoly n).natDegree = n ∧
    (∀ j < n, L.inner (L.monicOrthoPoly n) (L.monicOrthoPoly j) = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have hdeg_lt : ∀ k : Fin n, (L.monicOrthoPoly k.1).degree < n := by
      intro k
      have hk := ih k.1 k.2
      rw [Polynomial.degree_eq_natDegree (hk.1.ne_zero), hk.2.1]
      exact WithBot.coe_lt_coe.mpr k.2
    set S : ℝ[X] :=
      ∑ k : Fin n,
        (L.inner (X ^ n) (L.monicOrthoPoly k.1) /
          L.normSq (L.monicOrthoPoly k.1)) • L.monicOrthoPoly k.1
    have hS_deg : S.degree < n :=
      degree_sum_smul_lt (fun k : Fin n => L.monicOrthoPoly k.1) _ hdeg_lt
    have hXn_deg : (X ^ n : ℝ[X]).degree = n := by simp
    have hP_eq : L.monicOrthoPoly n = X ^ n - S := L.monicOrthoPoly_def n
    have hmonic : (L.monicOrthoPoly n).Monic := by
      rw [hP_eq]
      exact (Polynomial.monic_X_pow n).sub_of_left (by rwa [hXn_deg])
    have hdeg : (L.monicOrthoPoly n).natDegree = n := by
      have hdeg_eq : (L.monicOrthoPoly n).degree = n := by
        rw [hP_eq, Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [hXn_deg]), hXn_deg]
      exact Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq
    refine ⟨hmonic, hdeg, ?_⟩
    intro j hj
    have hj_ih := ih j hj
    have hj_ne : L.monicOrthoPoly j ≠ 0 := hj_ih.1.ne_zero
    have hj_pos : L.normSq (L.monicOrthoPoly j) ≠ 0 :=
      ne_of_gt (L.normSq_pos_of_ne_zero hj_ne)
    rw [hP_eq, L.inner_sub_left, L.inner_sum_left]
    have hterm : ∀ k : Fin n,
        L.inner ((L.inner (X ^ n) (L.monicOrthoPoly k.1) /
          L.normSq (L.monicOrthoPoly k.1)) • L.monicOrthoPoly k.1) (L.monicOrthoPoly j) =
        if k = ⟨j, hj⟩ then L.inner (X ^ n) (L.monicOrthoPoly j) else 0 := by
      intro k
      rw [L.inner_smul_left]
      split_ifs with hk
      · subst hk
        change (L.inner (X ^ n) (L.monicOrthoPoly j) / L.normSq (L.monicOrthoPoly j)) *
            L.normSq (L.monicOrthoPoly j) = L.inner (X ^ n) (L.monicOrthoPoly j)
        exact div_mul_cancel₀ _ hj_pos
      · have hne : k.1 ≠ j := fun h => hk (Fin.ext h)
        have horth : L.inner (L.monicOrthoPoly k.1) (L.monicOrthoPoly j) = 0 := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [L.inner_comm]
            exact hj_ih.2.2 k.1 hlt
          · exact (ih k.1 k.2).2.2 j hgt
        rw [horth, mul_zero]
    simp_rw [hterm]
    simp

theorem monicOrthoPoly_monic (n : ℕ) : (L.monicOrthoPoly n).Monic :=
  (L.monicOrthoPoly_spec n).1

theorem monicOrthoPoly_natDegree (n : ℕ) : (L.monicOrthoPoly n).natDegree = n :=
  (L.monicOrthoPoly_spec n).2.1

theorem monicOrthoPoly_ne_zero (n : ℕ) : L.monicOrthoPoly n ≠ 0 :=
  (L.monicOrthoPoly_monic n).ne_zero

theorem monicOrthoPoly_degree (n : ℕ) : (L.monicOrthoPoly n).degree = n := by
  rw [Polynomial.degree_eq_natDegree (L.monicOrthoPoly_ne_zero n), L.monicOrthoPoly_natDegree n]

theorem monicOrthoPoly_normSq_pos (n : ℕ) : 0 < L.normSq (L.monicOrthoPoly n) :=
  L.normSq_pos_of_ne_zero (L.monicOrthoPoly_ne_zero n)

theorem monicOrthoPoly_zero : L.monicOrthoPoly 0 = 1 := by
  rw [L.monicOrthoPoly_def 0]
  simp

/-- Pairwise orthogonality of distinct monic orthogonal polynomials. -/
theorem monicOrthoPoly_orthogonal {m n : ℕ} (h : m ≠ n) :
    L.inner (L.monicOrthoPoly m) (L.monicOrthoPoly n) = 0 := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [L.inner_comm]
    exact (L.monicOrthoPoly_spec n).2.2 m hlt
  · exact (L.monicOrthoPoly_spec m).2.2 n hgt

/-- Every polynomial of degree `< n` is a linear combination of `P_0, ..., P_{n-1}`. -/
theorem exists_ortho_expansion :
    ∀ (n : ℕ) (q : ℝ[X]), q.degree < n →
      ∃ c : Fin n → ℝ, q = ∑ k : Fin n, c k • L.monicOrthoPoly k.1
  | 0, q, hq => by
    have hq0 : q = 0 := by
      by_contra h
      have hle : (0 : WithBot ℕ) ≤ q.degree := by
        rw [Polynomial.degree_eq_natDegree h]
        exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
      exact not_lt_of_ge hle hq
    exact ⟨Fin.elim0, by simp [hq0]⟩
  | n + 1, q, hq => by
    by_cases hq_lt : q.degree < n
    · obtain ⟨c, hc⟩ := exists_ortho_expansion n q hq_lt
      refine ⟨Fin.snoc c 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp [hc]
    · have hq_ne : q ≠ 0 := by
        intro h0
        apply hq_lt
        simp [h0]
      have hdeg_q : q.natDegree = n := by
        rw [Polynomial.degree_eq_natDegree hq_ne] at hq
        have h1 : q.natDegree < n + 1 := WithBot.coe_lt_coe.mp hq
        have h2 : ¬ q.natDegree < n := by
          intro hlt
          apply hq_lt
          rw [Polynomial.degree_eq_natDegree hq_ne]
          exact WithBot.coe_lt_coe.mpr hlt
        omega
      set a : ℝ := q.leadingCoeff
      have ha : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      set r : ℝ[X] := q - a • L.monicOrthoPoly n
      have hr_deg : r.degree < n := by
        have hsmul : a • L.monicOrthoPoly n = C a * L.monicOrthoPoly n := smul_eq_C_mul a
        have hlead : (a • L.monicOrthoPoly n).leadingCoeff = q.leadingCoeff := by
          rw [hsmul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
              (L.monicOrthoPoly_monic n).leadingCoeff, mul_one]
        have hdeg_smul : (a • L.monicOrthoPoly n).degree = q.degree := by
          rw [hsmul, Polynomial.degree_C_mul ha, L.monicOrthoPoly_degree n,
              Polynomial.degree_eq_natDegree hq_ne, hdeg_q]
        have hlt := Polynomial.degree_sub_lt_left hdeg_smul.symm hq_ne hlead.symm
        rwa [Polynomial.degree_eq_natDegree hq_ne, hdeg_q] at hlt
      obtain ⟨c, hc⟩ := exists_ortho_expansion n r hr_deg
      refine ⟨Fin.snoc c a, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last, Fin.val_last]
      rw [← hc]
      simp [r]

/-- Explicit orthogonal projection expansion for any polynomial of degree `< n`. -/
theorem ortho_expansion_eq {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    q = ∑ k : Fin n,
      (L.inner q (L.monicOrthoPoly k.1) /
        L.normSq (L.monicOrthoPoly k.1)) • L.monicOrthoPoly k.1 := by
  obtain ⟨c, hc⟩ := L.exists_ortho_expansion n q hq
  conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  rw [hc, L.inner_sum_left]
  have hterm : ∀ j : Fin n,
      L.inner (c j • L.monicOrthoPoly j.1) (L.monicOrthoPoly k.1) =
        if j = k then c k * L.normSq (L.monicOrthoPoly k.1) else 0 := by
    intro j
    rw [L.inner_smul_left]
    split_ifs with hjk
    · subst hjk; rfl
    · have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
      rw [L.monicOrthoPoly_orthogonal hne, mul_zero]
  simp_rw [hterm]
  simp [mul_div_cancel_right₀ _ (ne_of_gt (L.monicOrthoPoly_normSq_pos k.1))]

/-- Orthogonality of `P_n` to all polynomials of degree `< n` (in `WithBot ℕ`). -/
theorem monicOrthoPoly_inner_eq_zero_of_degree_lt {n : ℕ} {q : ℝ[X]} (hq : q.degree < n) :
    L.inner (L.monicOrthoPoly n) q = 0 := by
  obtain ⟨c, hc⟩ := L.exists_ortho_expansion n q hq
  rw [hc, L.inner_sum_right]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [L.inner_smul_right, L.monicOrthoPoly_orthogonal (ne_of_gt k.2), mul_zero]

/-- Orthogonality of `P_n` to all polynomials of `natDegree < n`. -/
theorem monicOrthoPoly_inner_eq_zero_of_natDegree_lt {n : ℕ} {q : ℝ[X]} (hq : q.natDegree < n) :
    L.inner (L.monicOrthoPoly n) q = 0 := by
  by_cases hq0 : q = 0
  · simp [hq0, inner]
  · apply L.monicOrthoPoly_inner_eq_zero_of_degree_lt
    rw [Polynomial.degree_eq_natDegree hq0]
    exact WithBot.coe_lt_coe.mpr hq

/-- Helper: the difference of two monic polynomials of the same degree `n` has degree `< n`. -/
private lemma degree_sub_lt_of_monic {n : ℕ} {p q : ℝ[X]}
    (hp : p.Monic) (hq : q.Monic) (hdp : p.natDegree = n) (hdq : q.natDegree = n) :
    (p - q).degree < n := by
  have hdeg_eq : p.degree = q.degree := by
    rw [Polynomial.degree_eq_natDegree hp.ne_zero, Polynomial.degree_eq_natDegree hq.ne_zero,
        hdp, hdq]
  have hlead : p.leadingCoeff = q.leadingCoeff := by
    rw [hp.leadingCoeff, hq.leadingCoeff]
  have hlt := Polynomial.degree_sub_lt_left hdeg_eq hp.ne_zero hlead
  rwa [Polynomial.degree_eq_natDegree hp.ne_zero, hdp] at hlt

/-- Uniqueness of the monic orthogonal polynomial of degree `n`. -/
theorem monicOrthoPoly_unique {n : ℕ} {P : ℝ[X]}
    (hmonic : P.Monic) (hdeg : P.natDegree = n)
    (horth : ∀ q : ℝ[X], q.degree < n → L.inner P q = 0) :
    P = L.monicOrthoPoly n := by
  have hsub_deg : (P - L.monicOrthoPoly n).degree < n :=
    degree_sub_lt_of_monic hmonic (L.monicOrthoPoly_monic n) hdeg (L.monicOrthoPoly_natDegree n)
  have hnorm : L.normSq (P - L.monicOrthoPoly n) = 0 := by
    rw [normSq, L.inner_sub_left, horth _ hsub_deg,
        L.monicOrthoPoly_inner_eq_zero_of_degree_lt hsub_deg, sub_zero]
  exact sub_eq_zero.mp ((L.normSq_eq_zero_iff _).mp hnorm)

/-- `L^2`-norm minimality: `P_n` minimizes `L.normSq p` over all monic polynomials of degree `n`. -/
theorem monicOrthoPoly_min_normSq {n : ℕ} {p : ℝ[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = n) :
    L.normSq (L.monicOrthoPoly n) ≤ L.normSq p := by
  set r : ℝ[X] := p - L.monicOrthoPoly n
  have hr_deg : r.degree < n :=
    degree_sub_lt_of_monic hmonic (L.monicOrthoPoly_monic n) hdeg (L.monicOrthoPoly_natDegree n)
  have hp_eq : p = L.monicOrthoPoly n + r := by simp [r]
  rw [hp_eq, L.normSq_add, L.monicOrthoPoly_inner_eq_zero_of_degree_lt hr_deg]
  linarith [L.normSq_nonneg r]

/-- Uniqueness of the `L^2`-norm minimizer among monic polynomials of degree `n`. -/
theorem monicOrthoPoly_min_normSq_eq_iff {n : ℕ} {p : ℝ[X]}
    (hmonic : p.Monic) (hdeg : p.natDegree = n) :
    L.normSq p = L.normSq (L.monicOrthoPoly n) ↔ p = L.monicOrthoPoly n := by
  constructor
  · intro heq
    set r : ℝ[X] := p - L.monicOrthoPoly n
    have hr_deg : r.degree < n :=
      degree_sub_lt_of_monic hmonic (L.monicOrthoPoly_monic n) hdeg (L.monicOrthoPoly_natDegree n)
    have hp_eq : p = L.monicOrthoPoly n + r := by simp [r]
    rw [hp_eq, L.normSq_add, L.monicOrthoPoly_inner_eq_zero_of_degree_lt hr_deg] at heq
    have hr0 : L.normSq r = 0 := by linarith
    exact sub_eq_zero.mp ((L.normSq_eq_zero_iff r).mp hr0)
  · intro h
    rw [h]

/- ## 3. Three-Term Recurrence Relation and Christoffel-Darboux Formulas -/

/-- The diagonal three-term recurrence coefficient `α_n = ⟪X P_n, P_n⟫ / ‖P_n‖²`. -/
def recurrenceAlpha (n : ℕ) : ℝ :=
  L.inner (X * L.monicOrthoPoly n) (L.monicOrthoPoly n) /
    L.normSq (L.monicOrthoPoly n)

/-- The off-diagonal three-term recurrence coefficient `β_n = ‖P_{n+1}‖² / ‖P_n‖²`. -/
def recurrenceBeta (n : ℕ) : ℝ :=
  L.normSq (L.monicOrthoPoly (n + 1)) / L.normSq (L.monicOrthoPoly n)

theorem recurrenceBeta_pos (n : ℕ) : 0 < L.recurrenceBeta n :=
  div_pos (L.monicOrthoPoly_normSq_pos (n + 1)) (L.monicOrthoPoly_normSq_pos n)

private lemma X_mul_monicOrthoPoly_monic (n : ℕ) :
    (X * L.monicOrthoPoly n).Monic :=
  Polynomial.monic_X.mul (L.monicOrthoPoly_monic n)

private lemma X_mul_monicOrthoPoly_natDegree (n : ℕ) :
    (X * L.monicOrthoPoly n).natDegree = n + 1 := by
  rw [Polynomial.natDegree_X_mul (L.monicOrthoPoly_ne_zero n), L.monicOrthoPoly_natDegree n]

/-- Base three-term recurrence: `X * P_0 = P_1 + α_0 * P_0`. -/
theorem three_term_recurrence_zero :
    X * L.monicOrthoPoly 0 =
      L.monicOrthoPoly 1 + C (L.recurrenceAlpha 0) * L.monicOrthoPoly 0 := by
  set d : ℝ[X] := X * L.monicOrthoPoly 0 - L.monicOrthoPoly 1
  have hd_deg : d.degree < ((1 : ℕ) : WithBot ℕ) :=
    degree_sub_lt_of_monic (L.X_mul_monicOrthoPoly_monic 0) (L.monicOrthoPoly_monic 1)
      (L.X_mul_monicOrthoPoly_natDegree 0) (L.monicOrthoPoly_natDegree 1)
  have hexp := L.ortho_expansion_eq hd_deg
  rw [Fin.sum_univ_one] at hexp
  have hinner : L.inner d (L.monicOrthoPoly 0) =
      L.inner (X * L.monicOrthoPoly 0) (L.monicOrthoPoly 0) := by
    simp only [d, L.inner_sub_left]
    rw [L.monicOrthoPoly_orthogonal (by decide : (1 : ℕ) ≠ 0), sub_zero]
  change d = (L.inner d (L.monicOrthoPoly 0) / L.normSq (L.monicOrthoPoly 0)) •
      L.monicOrthoPoly 0 at hexp
  rw [hinner, smul_eq_C_mul] at hexp
  change X * L.monicOrthoPoly 0 - L.monicOrthoPoly 1 =
      C (L.recurrenceAlpha 0) * L.monicOrthoPoly 0 at hexp
  exact sub_eq_iff_eq_add'.mp hexp

/-- Three-term recurrence relation for `n + 1`:
    `X * P_{n+1} = P_{n+2} + α_{n+1} * P_{n+1} + β_n * P_n`. -/
theorem three_term_recurrence_succ (n : ℕ) :
    X * L.monicOrthoPoly (n + 1) =
      L.monicOrthoPoly (n + 2) +
        C (L.recurrenceAlpha (n + 1)) * L.monicOrthoPoly (n + 1) +
        C (L.recurrenceBeta n) * L.monicOrthoPoly n := by
  set d : ℝ[X] := X * L.monicOrthoPoly (n + 1) - L.monicOrthoPoly (n + 2)
  have hd_deg : d.degree < ((n + 2 : ℕ) : WithBot ℕ) :=
    degree_sub_lt_of_monic (L.X_mul_monicOrthoPoly_monic (n + 1)) (L.monicOrthoPoly_monic (n + 2))
      (L.X_mul_monicOrthoPoly_natDegree (n + 1)) (L.monicOrthoPoly_natDegree (n + 2))
  have hexp := L.ortho_expansion_eq hd_deg
  have hcoeff : ∀ k : Fin (n + 2),
      L.inner d (L.monicOrthoPoly k.1) =
        L.inner (X * L.monicOrthoPoly (n + 1)) (L.monicOrthoPoly k.1) := by
    intro k
    simp only [d, L.inner_sub_left]
    rw [L.monicOrthoPoly_orthogonal (ne_of_gt k.2), sub_zero]
  have hvanish : ∀ k : Fin (n + 2), k.1 < n →
      L.inner d (L.monicOrthoPoly k.1) = 0 := by
    intro k hk
    rw [hcoeff k, L.inner_X_mul]
    apply L.monicOrthoPoly_inner_eq_zero_of_natDegree_lt
    rw [L.X_mul_monicOrthoPoly_natDegree k.1]
    omega
  have hinner_n : L.inner d (L.monicOrthoPoly n) = L.normSq (L.monicOrthoPoly (n + 1)) := by
    rw [hcoeff ⟨n, by omega⟩, L.inner_X_mul]
    have hsub : (X * L.monicOrthoPoly n - L.monicOrthoPoly (n + 1)).degree <
        ((n + 1 : ℕ) : WithBot ℕ) :=
      degree_sub_lt_of_monic (L.X_mul_monicOrthoPoly_monic n) (L.monicOrthoPoly_monic (n + 1))
        (L.X_mul_monicOrthoPoly_natDegree n) (L.monicOrthoPoly_natDegree (n + 1))
    have horth := L.monicOrthoPoly_inner_eq_zero_of_degree_lt hsub
    rw [L.inner_sub_right] at horth
    exact sub_eq_zero.mp horth
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hexp
  have hfirst_zero :
      ∑ k : Fin n,
        (L.inner d (L.monicOrthoPoly k.1) / L.normSq (L.monicOrthoPoly k.1)) •
          L.monicOrthoPoly k.1 = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := hvanish ⟨k.1, by omega⟩ k.2
    simp [hk]
  simp only [Fin.val_castSucc, Fin.val_last] at hexp
  rw [hfirst_zero, zero_add, hinner_n, hcoeff ⟨n + 1, by omega⟩] at hexp
  simp only [smul_eq_C_mul] at hexp
  change X * L.monicOrthoPoly (n + 1) - L.monicOrthoPoly (n + 2) =
      C (L.recurrenceBeta n) * L.monicOrthoPoly n +
        C (L.recurrenceAlpha (n + 1)) * L.monicOrthoPoly (n + 1) at hexp
  have hgoal := sub_eq_iff_eq_add'.mp hexp
  rw [hgoal]
  ring

/-- The Christoffel-Darboux reproducing kernel `K_n(x, y) = ∑_{k=0}^n P_k(x) P_k(y) / ‖P_k‖²`. -/
def christoffelDarbouxKernel (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (L.monicOrthoPoly k).eval x * (L.monicOrthoPoly k).eval y /
      L.normSq (L.monicOrthoPoly k)

/-- Off-diagonal Christoffel-Darboux summation formula. -/
theorem christoffelDarboux_off_diag (n : ℕ) (x y : ℝ) :
    (x - y) * L.christoffelDarbouxKernel n x y =
      ((L.monicOrthoPoly (n + 1)).eval x * (L.monicOrthoPoly n).eval y -
        (L.monicOrthoPoly n).eval x * (L.monicOrthoPoly (n + 1)).eval y) /
        L.normSq (L.monicOrthoPoly n) := by
  induction n with
  | zero =>
    simp only [christoffelDarbouxKernel, Nat.zero_add, Finset.sum_range_one,
               L.monicOrthoPoly_zero, Polynomial.eval_one, mul_one, one_mul]
    have h0 := congrArg (Polynomial.eval x) L.three_term_recurrence_zero
    have h1 := congrArg (Polynomial.eval y) L.three_term_recurrence_zero
    simp only [L.monicOrthoPoly_zero, mul_one, Polynomial.eval_add,
               Polynomial.eval_X, Polynomial.eval_C] at h0 h1
    have hnorm0 : L.normSq 1 ≠ 0 := ne_of_gt (L.normSq_pos_of_ne_zero one_ne_zero)
    field_simp [hnorm0]
    linarith
  | succ n ih =>
    rw [christoffelDarbouxKernel, Finset.sum_range_succ, mul_add]
    change (x - y) * L.christoffelDarbouxKernel n x y +
        (x - y) * ((L.monicOrthoPoly (n + 1)).eval x * (L.monicOrthoPoly (n + 1)).eval y /
          L.normSq (L.monicOrthoPoly (n + 1))) = _
    rw [ih]
    have hrx := congrArg (Polynomial.eval x) (L.three_term_recurrence_succ n)
    have hry := congrArg (Polynomial.eval y) (L.three_term_recurrence_succ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
               Polynomial.eval_C] at hrx hry
    have hnn : L.normSq (L.monicOrthoPoly n) ≠ 0 :=
      ne_of_gt (L.monicOrthoPoly_normSq_pos n)
    have hns : L.normSq (L.monicOrthoPoly (n + 1)) ≠ 0 :=
      ne_of_gt (L.monicOrthoPoly_normSq_pos (n + 1))
    have hbeta : L.recurrenceBeta n =
        L.normSq (L.monicOrthoPoly (n + 1)) / L.normSq (L.monicOrthoPoly n) := rfl
    rw [hbeta] at hrx hry
    have hdiff :
        (x - y) * ((L.monicOrthoPoly (n + 1)).eval x * (L.monicOrthoPoly (n + 1)).eval y) =
          (x * (L.monicOrthoPoly (n + 1)).eval x) * (L.monicOrthoPoly (n + 1)).eval y -
            (L.monicOrthoPoly (n + 1)).eval x * (y * (L.monicOrthoPoly (n + 1)).eval y) := by
      ring
    rw [← mul_div_assoc, hdiff, hrx, hry]
    field_simp [hnn, hns]
    ring

/-- Confluent (diagonal) Christoffel-Darboux identity expressed via `Polynomial.derivative`. -/
theorem christoffelDarboux_confluent (n : ℕ) (x : ℝ) :
    L.christoffelDarbouxKernel n x x =
      ((derivative (L.monicOrthoPoly (n + 1))).eval x * (L.monicOrthoPoly n).eval x -
        (derivative (L.monicOrthoPoly n)).eval x * (L.monicOrthoPoly (n + 1)).eval x) /
        L.normSq (L.monicOrthoPoly n) := by
  induction n with
  | zero =>
    simp only [christoffelDarbouxKernel, Nat.zero_add, Finset.sum_range_one,
               L.monicOrthoPoly_zero, Polynomial.eval_one, Polynomial.derivative_one,
               Polynomial.eval_zero, mul_one, zero_mul, sub_zero]
    have hd0 := congrArg (fun p => (derivative p).eval x) L.three_term_recurrence_zero
    simp only [L.monicOrthoPoly_zero, mul_one, Polynomial.derivative_X,
               Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.eval_one,
               add_zero] at hd0
    have hnorm0 : L.normSq 1 ≠ 0 := ne_of_gt (L.normSq_pos_of_ne_zero one_ne_zero)
    field_simp [hnorm0]
    linarith
  | succ n ih =>
    rw [christoffelDarbouxKernel, Finset.sum_range_succ]
    change L.christoffelDarbouxKernel n x x +
        (L.monicOrthoPoly (n + 1)).eval x * (L.monicOrthoPoly (n + 1)).eval x /
          L.normSq (L.monicOrthoPoly (n + 1)) = _
    rw [ih]
    have hrec := congrArg (Polynomial.eval x) (L.three_term_recurrence_succ n)
    have hdrec := congrArg (fun p => (derivative p).eval x) (L.three_term_recurrence_succ n)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
               Polynomial.eval_C] at hrec
    simp only [Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_add,
               Polynomial.derivative_C, zero_mul, zero_add, one_mul,
               Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
               Polynomial.eval_C] at hdrec
    have hnn : L.normSq (L.monicOrthoPoly n) ≠ 0 :=
      ne_of_gt (L.monicOrthoPoly_normSq_pos n)
    have hns : L.normSq (L.monicOrthoPoly (n + 1)) ≠ 0 :=
      ne_of_gt (L.monicOrthoPoly_normSq_pos (n + 1))
    have hbeta : L.recurrenceBeta n =
        L.normSq (L.monicOrthoPoly (n + 1)) / L.normSq (L.monicOrthoPoly n) := rfl
    rw [hbeta] at hrec hdrec
    have hkey :
        (L.monicOrthoPoly (n + 1)).eval x * (L.monicOrthoPoly (n + 1)).eval x =
          ((L.monicOrthoPoly (n + 1)).eval x + x * (derivative (L.monicOrthoPoly (n + 1))).eval x) *
            (L.monicOrthoPoly (n + 1)).eval x -
          (x * (L.monicOrthoPoly (n + 1)).eval x) *
            (derivative (L.monicOrthoPoly (n + 1))).eval x := by
      ring
    rw [hkey, hdrec, hrec]
    field_simp [hnn, hns]
    ring

/-- Strict positivity of the diagonal Christoffel-Darboux reproducing kernel `K_n(x, x) > 0`. -/
theorem christoffelDarbouxKernel_diag_pos (n : ℕ) (x : ℝ) :
    0 < L.christoffelDarbouxKernel n x x := by
  rw [christoffelDarbouxKernel]
  have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  refine Finset.sum_pos' ?_ ⟨0, hmem, ?_⟩
  · intro k _
    exact div_nonneg (mul_self_nonneg _) (le_of_lt (L.monicOrthoPoly_normSq_pos k))
  · rw [L.monicOrthoPoly_zero, Polynomial.eval_one, mul_one]
    exact div_pos one_pos (L.normSq_pos_of_ne_zero one_ne_zero)

/-- Consecutive orthogonal polynomials `P_n` and `P_{n+1}` share no common real root. -/
theorem monicOrthoPoly_no_common_root (n : ℕ) (r : ℝ) :
    ¬ ((L.monicOrthoPoly n).eval r = 0 ∧ (L.monicOrthoPoly (n + 1)).eval r = 0) := by
  rintro ⟨h1, h2⟩
  have hpos := L.christoffelDarbouxKernel_diag_pos n r
  rw [L.christoffelDarboux_confluent n r, h1, h2] at hpos
  simp at hpos

/-- Every real root of `P_{n+1}` is simple (has nonzero derivative). -/
theorem monicOrthoPoly_root_simple (n : ℕ) (r : ℝ)
    (hr : (L.monicOrthoPoly (n + 1)).eval r = 0) :
    (derivative (L.monicOrthoPoly (n + 1))).eval r ≠ 0 := by
  intro hder
  have hpos := L.christoffelDarbouxKernel_diag_pos n r
  rw [L.christoffelDarboux_confluent n r, hr, hder] at hpos
  simp at hpos

/- ## 4. Gaussian Quadrature Exactness, Weight Positivity, and Sharpness -/

/-- The `i`-th interpolatory / Gaussian quadrature weight `w_i = L (L_i)`. -/
def gaussWeight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  L.toLinearMap (Lagrange.basis Finset.univ x i)

/-- The `n`-point interpolatory / Gaussian quadrature rule `∑_i w_i f(x_i)`. -/
def gaussQuad {n : ℕ} (x : Fin n → ℝ) (f : ℝ[X]) : ℝ :=
  ∑ i : Fin n, L.gaussWeight x i * f.eval (x i)

/-- Interpolatory quadrature is exact on all polynomials of degree `< n`. -/
theorem interpolatory_quad_exact {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {f : ℝ[X]} (hf : f.degree < n) :
    L.toLinearMap f = L.gaussQuad x f := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  have hinterp : f = Lagrange.interpolate Finset.univ x (fun i => f.eval (x i)) :=
    Lagrange.eq_interpolate (s := Finset.univ) (v := x) (f := f)
      (Set.injOn_of_injective hx) (by rwa [hcard])
  conv_lhs => rw [hinterp]
  simp only [Lagrange.interpolate_apply, map_sum, gaussQuad, gaussWeight]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

/-- Gaussian Quadrature Exactness Theorem: if `x_1, ..., x_n` are `n` distinct real roots of
    the monic orthogonal polynomial `P_n`, then the Lagrange interpolatory quadrature rule is
    exact for every polynomial `f` of degree `< 2n`. -/
theorem gaussian_quadrature_exact {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroots : ∀ i : Fin n, (L.monicOrthoPoly n).eval (x i) = 0)
    {f : ℝ[X]} (hf : f.degree < ((2 * n : ℕ) : WithBot ℕ)) :
    L.toLinearMap f = L.gaussQuad x f := by
  set P : ℝ[X] := L.monicOrthoPoly n
  have hP_monic : P.Monic := L.monicOrthoPoly_monic n
  have hP_deg : P.degree = n := L.monicOrthoPoly_degree n
  set q : ℝ[X] := f /ₘ P
  set r : ℝ[X] := f %ₘ P
  have hdiv : r + P * q = f := Polynomial.modByMonic_add_div f P
  have hr_deg : r.degree < n := by
    rw [← hP_deg]
    exact Polynomial.degree_modByMonic_lt f hP_monic
  have hq_deg : q.degree < n := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hPq_le : (P * q).degree ≤ f.degree := by
        have hEq : P * q = f - r := eq_sub_of_add_eq' hdiv
        rw [hEq]
        refine le_trans (Polynomial.degree_sub_le f r) (max_le le_rfl ?_)
        by_contra hlt
        push Not at hlt
        have hdeg_fr : (f - r).degree = r.degree :=
          Polynomial.degree_sub_eq_right_of_degree_lt hlt
        rw [← hEq] at hdeg_fr
        have hPq_ge : (n : WithBot ℕ) ≤ (P * q).degree := by
          rw [Polynomial.degree_mul, hP_deg, Polynomial.degree_eq_natDegree hq0]
          exact WithBot.coe_le_coe.mpr (Nat.le_add_right n q.natDegree)
        exact not_lt_of_ge hPq_ge (hdeg_fr ▸ hr_deg)
      have hPq_lt : (P * q).degree < ((2 * n : ℕ) : WithBot ℕ) := lt_of_le_of_lt hPq_le hf
      rw [Polynomial.degree_mul, hP_deg, Polynomial.degree_eq_natDegree hq0] at hPq_lt
      have hnat : n + q.natDegree < 2 * n := by
        exact_mod_cast hPq_lt
      rw [Polynomial.degree_eq_natDegree hq0]
      exact_mod_cast (by omega : q.natDegree < n)
  have hL_f : L.toLinearMap f = L.toLinearMap r := by
    rw [← hdiv, map_add]
    have horth : L.toLinearMap (P * q) = 0 :=
      L.monicOrthoPoly_inner_eq_zero_of_degree_lt hq_deg
    rw [horth, add_zero]
  have hQ_f : L.gaussQuad x f = L.gaussQuad x r := by
    simp only [gaussQuad]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    rw [← hdiv, Polynomial.eval_add, Polynomial.eval_mul, hroots i, zero_mul, add_zero]
  rw [hL_f, hQ_f]
  exact L.interpolatory_quad_exact hx hr_deg

/-- Each Gaussian weight equals the squared `L^2`-norm of its Lagrange basis polynomial:
    `w_i = L (L_i^2)`. -/
theorem gaussWeight_eq_normSq_basis {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroots : ∀ i : Fin n, (L.monicOrthoPoly n).eval (x i) = 0) (i : Fin n) :
    L.gaussWeight x i = L.normSq (Lagrange.basis Finset.univ x i) := by
  set b : ℝ[X] := Lagrange.basis Finset.univ x i
  have hb_deg : b.degree < n := by
    have hnat : b.natDegree = (Finset.univ : Finset (Fin n)).card - 1 :=
      Lagrange.natDegree_basis (Set.injOn_of_injective hx) (Finset.mem_univ i)
    have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have hn_pos : 0 < n := Fin.pos i
    by_cases hb0 : b = 0
    · simp [hb0]
    · rw [Polynomial.degree_eq_natDegree hb0, hnat, hcard]
      exact WithBot.coe_lt_coe.mpr (Nat.sub_lt hn_pos one_pos)
  have hsq_deg : (b * b).degree < ((2 * n : ℕ) : WithBot ℕ) := by
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hb0] at hb_deg
      have hnat : b.natDegree < n := by exact_mod_cast hb_deg
      rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hb0]
      exact_mod_cast (by omega : b.natDegree + b.natDegree < 2 * n)
  have hexact := L.gaussian_quadrature_exact hx hroots hsq_deg
  change L.normSq b = L.gaussQuad x (b * b) at hexact
  rw [hexact, gaussQuad]
  have hterm : ∀ j : Fin n,
      L.gaussWeight x j * (b * b).eval (x j) = if j = i then L.gaussWeight x i else 0 := by
    intro j
    rw [Polynomial.eval_mul]
    by_cases hji : j = i
    · subst hji
      have heval : b.eval (x j) = 1 :=
        Lagrange.eval_basis_self (Set.injOn_of_injective hx) (Finset.mem_univ j)
      simp [heval]
    · have heval : b.eval (x j) = 0 :=
        Lagrange.eval_basis_of_ne (Ne.symm hji) (Finset.mem_univ j)
      simp [hji, heval]
  simp_rw [hterm]
  simp

/-- Strict positivity of every Gaussian quadrature weight `w_i > 0`. -/
theorem gaussWeight_pos {n : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroots : ∀ i : Fin n, (L.monicOrthoPoly n).eval (x i) = 0) (i : Fin n) :
    0 < L.gaussWeight x i := by
  rw [L.gaussWeight_eq_normSq_basis hx hroots i]
  apply L.normSq_pos_of_ne_zero
  intro h0
  have heval : (Lagrange.basis Finset.univ x i).eval (x i) = 1 :=
    Lagrange.eval_basis_self (Set.injOn_of_injective hx) (Finset.mem_univ i)
  rw [h0, Polynomial.eval_zero] at heval
  exact zero_ne_one heval

/-- The Gaussian weights sum to `L(1)` whenever `n > 0`. -/
theorem sum_gaussWeight {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx : Function.Injective x)
    (hroots : ∀ i : Fin n, (L.monicOrthoPoly n).eval (x i) = 0) :
    ∑ i : Fin n, L.gaussWeight x i = L.toLinearMap 1 := by
  have h1_deg : (1 : ℝ[X]).degree < ((2 * n : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_one]
    exact_mod_cast (by omega : (0 : ℕ) < 2 * n)
  have hexact := L.gaussian_quadrature_exact hx hroots h1_deg
  rw [hexact, gaussQuad]
  simp

/-- Sharpness at degree `2n` for Gaussian quadrature: `P_n^2` has degree `2n`, vanishes at
    every Gaussian node, and has strictly positive integral `L(P_n^2) > 0`. -/
theorem gaussian_quadrature_not_exact_two_mul {n : ℕ} {x : Fin n → ℝ}
    (hroots : ∀ i : Fin n, (L.monicOrthoPoly n).eval (x i) = 0) :
    L.gaussQuad x ((L.monicOrthoPoly n) ^ 2) = 0 ∧
      0 < L.toLinearMap ((L.monicOrthoPoly n) ^ 2) ∧
      ((L.monicOrthoPoly n) ^ 2).natDegree = 2 * n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [gaussQuad, Polynomial.eval_pow]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hroots i]
    ring
  · rw [sq]
    exact L.normSq_pos_of_ne_zero (L.monicOrthoPoly_ne_zero n)
  · rw [Polynomial.natDegree_pow, L.monicOrthoPoly_natDegree n]

/-- Universal sharpness: no `n`-point quadrature rule (with arbitrary nodes and weights) can
    be exact on all polynomials of degree `2n`. -/
theorem no_n_point_quadrature_exact_two_mul (n : ℕ) (x w : Fin n → ℝ) :
    ∃ f : ℝ[X], f.natDegree = 2 * n ∧
      (∑ i : Fin n, w i * f.eval (x i)) ≠ L.toLinearMap f := by
  set p : ℝ[X] := ∏ i : Fin n, (X - C (x i))
  have hp_monic : p.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))
  have hp_deg : p.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (x i))]
    simp
  refine ⟨p ^ 2, ?_, ?_⟩
  · rw [Polynomial.natDegree_pow, hp_deg]
  · have hsum0 : ∑ i : Fin n, w i * (p ^ 2).eval (x i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hpi : p.eval (x i) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [Polynomial.eval_pow, hpi]
    rw [hsum0, sq]
    exact ne_of_lt (L.normSq_pos_of_ne_zero hp_monic.ne_zero)

end PositiveLinearFunctional

/- ## 5. Concrete Non-Vacuity Control: Legendre Integral and 2-Point Gauss-Legendre -/

/-- Auxiliary: every nonzero real polynomial is nonzero at some point in `(-1, 1)`. -/
private lemma exists_eval_ne_zero_Ioo {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 1, p.eval c ≠ 0 := by
  by_contra h
  push Not at h
  have hinf : (Set.Ioo (-1 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  have hsub : Set.Ioo (-1 : ℝ) 1 ⊆ {x : ℝ | p.IsRoot x} := by
    intro x hx
    exact h x hx
  have hfin : ({x : ℝ | p.IsRoot x}).Finite := by
    have hrootset : {x : ℝ | p.IsRoot x} = (p.roots.toFinset : Set ℝ) := by
      ext x
      simp [Polynomial.mem_roots hp]
    rw [hrootset]
    exact Finset.finite_toSet _
  exact hinf (hfin.subset hsub)

/-- The classical Legendre positive linear functional `L(f) = ∫_{-1}^1 f(x) dx`. -/
def legendreFunctional : PositiveLinearFunctional where
  toLinearMap :=
    { toFun := fun p => ∫ x in (-1 : ℝ)..1, p.eval x
      map_add' := fun p q => by
        simp only [Polynomial.eval_add]
        exact intervalIntegral.integral_add
          (p.continuous.intervalIntegrable (-1) 1)
          (q.continuous.intervalIntegrable (-1) 1)
      map_smul' := fun c p => by
        simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply]
        exact intervalIntegral.integral_const_mul c (fun x => p.eval x) }
  pos_sq := fun p hp => by
    obtain ⟨c, hc_mem, hc_ne⟩ := exists_eval_ne_zero_Ioo hp
    refine intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
      (p * p).continuous.continuousOn
      (fun x _ => by rw [Polynomial.eval_mul]; exact mul_self_nonneg _)
      ⟨c, Set.Ioo_subset_Icc_self hc_mem, by
        rw [Polynomial.eval_mul]
        exact mul_self_pos.mpr hc_ne⟩

lemma legendreFunctional_apply (p : ℝ[X]) :
    legendreFunctional.toLinearMap p = ∫ x in (-1 : ℝ)..1, p.eval x := rfl

lemma legendre_integral_pow (k : ℕ) :
    legendreFunctional.toLinearMap (X ^ k) =
      (1 ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / ((k : ℝ) + 1) := by
  simp [legendreFunctional_apply, integral_pow]

lemma legendre_integral_one : legendreFunctional.toLinearMap 1 = 2 := by
  have h := legendre_integral_pow 0
  norm_num at h
  simpa using h

lemma legendre_integral_X : legendreFunctional.toLinearMap X = 0 := by
  have h := legendre_integral_pow 1
  norm_num at h
  simpa using h

lemma legendre_integral_X_sq : legendreFunctional.toLinearMap (X ^ 2) = 2 / 3 := by
  have h := legendre_integral_pow 2
  norm_num at h
  simpa using h

lemma legendre_integral_X_cube : legendreFunctional.toLinearMap (X ^ 3) = 0 := by
  have h := legendre_integral_pow 3
  norm_num at h
  simpa using h

lemma legendre_integral_X_four : legendreFunctional.toLinearMap (X ^ 4) = 2 / 5 := by
  have h := legendre_integral_pow 4
  norm_num at h
  simpa using h

theorem legendre_monicOrthoPoly_zero : legendreFunctional.monicOrthoPoly 0 = 1 :=
  legendreFunctional.monicOrthoPoly_zero

theorem legendre_monicOrthoPoly_one : legendreFunctional.monicOrthoPoly 1 = X := by
  symm
  apply legendreFunctional.monicOrthoPoly_unique Polynomial.monic_X Polynomial.natDegree_X
  intro q hq
  have hq_const : q = C (q.coeff 0) := by
    apply Polynomial.eq_C_of_degree_le_zero
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Polynomial.degree_eq_natDegree hq0] at hq ⊢
      have hlt : q.natDegree < 1 := by exact_mod_cast hq
      exact_mod_cast (by omega : q.natDegree ≤ 0)
  rw [hq_const, ← mul_one (C (q.coeff 0)), PositiveLinearFunctional.inner_C_mul_right]
  have : legendreFunctional.inner X 1 = 0 := by
    simp [PositiveLinearFunctional.inner, legendre_integral_X]
  rw [this, mul_zero]

theorem legendre_monicOrthoPoly_two :
    legendreFunctional.monicOrthoPoly 2 = X ^ 2 - C (1 / 3 : ℝ) := by
  set P₂ : ℝ[X] := X ^ 2 - C (1 / 3 : ℝ)
  have hP₂_monic : P₂.Monic := by
    refine (Polynomial.monic_X_pow 2).sub_of_left ?_
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hP₂_deg : P₂.natDegree = 2 := by
    have hlt : (C (1 / 3 : ℝ)).degree < (X ^ 2 : ℝ[X]).degree := by
      rw [Polynomial.degree_X_pow]
      exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
    have hdeg := Polynomial.degree_sub_eq_left_of_degree_lt hlt
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  symm
  apply legendreFunctional.monicOrthoPoly_unique hP₂_monic hP₂_deg
  intro q hq
  have hq_exp : q = C (q.coeff 0) * 1 + C (q.coeff 1) * X := by
    have hnat : q.natDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_eq_natDegree hq0] at hq
        have : q.natDegree < 2 := WithBot.coe_lt_coe.mp hq
        omega
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < k + 2)]
  rw [hq_exp, PositiveLinearFunctional.inner_add_right,
      PositiveLinearFunctional.inner_C_mul_right,
      PositiveLinearFunctional.inner_C_mul_right]
  have h0 : legendreFunctional.inner P₂ 1 = 0 := by
    simp only [P₂, PositiveLinearFunctional.inner, mul_one, map_sub]
    have hC : legendreFunctional.toLinearMap (C (1 / 3 : ℝ)) = 2 / 3 := by
      have hC1 : C (1 / 3 : ℝ) = (1 / 3 : ℝ) • (1 : ℝ[X]) := by simp [Algebra.smul_def]
      rw [hC1, map_smul, smul_eq_mul, legendre_integral_one]
      ring
    rw [legendre_integral_X_sq, hC, sub_self]
  have h1 : legendreFunctional.inner P₂ X = 0 := by
    have hmul : P₂ * X = X ^ 3 - (1 / 3 : ℝ) • X := by
      simp [P₂, sub_mul, Algebra.smul_def]
      ring
    simp only [PositiveLinearFunctional.inner, hmul, map_sub, map_smul, smul_eq_mul,
               legendre_integral_X_cube, legendre_integral_X]
    ring
  rw [h0, h1]
  ring

/-- The two Gauss-Legendre quadrature nodes `±1 / √3`. -/
def legendreNodes2 : Fin 2 → ℝ :=
  ![-1 / Real.sqrt 3, 1 / Real.sqrt 3]

theorem legendreNodes2_injective : Function.Injective legendreNodes2 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : -1 / Real.sqrt 3 ≠ 1 / Real.sqrt 3 := by
    intro h
    have : (-1 : ℝ) / Real.sqrt 3 < 1 / Real.sqrt 3 := by
      apply div_lt_div_of_pos_right (by norm_num) hpos
    exact ne_of_lt this h
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hne
  · exact absurd hij.symm hne
  · rfl

theorem legendreNodes2_roots (i : Fin 2) :
    (legendreFunctional.monicOrthoPoly 2).eval (legendreNodes2 i) = 0 := by
  rw [legendre_monicOrthoPoly_two]
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;>
    simp [legendreNodes2, div_pow, hsq]

private lemma legendre_lagrange_basis_zero :
    Lagrange.basis Finset.univ legendreNodes2 0 =
      C (-Real.sqrt 3 / 2) * (X - C (1 / Real.sqrt 3)) := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [Lagrange.basis]
  have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  rw [herase, Finset.prod_singleton]
  unfold Lagrange.basisDivisor
  simp only [legendreNodes2, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  field_simp [hsqrt]
  ring

private lemma legendre_lagrange_basis_one :
    Lagrange.basis Finset.univ legendreNodes2 1 =
      C (Real.sqrt 3 / 2) * (X - C (-1 / Real.sqrt 3)) := by
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [Lagrange.basis]
  have herase : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  rw [herase, Finset.prod_singleton]
  unfold Lagrange.basisDivisor
  simp only [legendreNodes2, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 2
  field_simp [hsqrt]
  ring

theorem legendre_gaussWeight_zero :
    legendreFunctional.gaussWeight legendreNodes2 0 = 1 := by
  rw [PositiveLinearFunctional.gaussWeight, legendre_lagrange_basis_zero]
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_sub]
  have hC : legendreFunctional.toLinearMap (C (1 / Real.sqrt 3)) = 2 / Real.sqrt 3 := by
    have hC1 : C (1 / Real.sqrt 3) = (1 / Real.sqrt 3) • (1 : ℝ[X]) := by simp [Algebra.smul_def]
    rw [hC1, map_smul, smul_eq_mul, legendre_integral_one]
    ring
  rw [legendre_integral_X, hC]
  field_simp [hsqrt]
  ring

theorem legendre_gaussWeight_one :
    legendreFunctional.gaussWeight legendreNodes2 1 = 1 := by
  rw [PositiveLinearFunctional.gaussWeight, legendre_lagrange_basis_one]
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, map_sub]
  have hC : legendreFunctional.toLinearMap (C (-1 / Real.sqrt 3)) = -2 / Real.sqrt 3 := by
    have hC1 : C (-1 / Real.sqrt 3) = (-1 / Real.sqrt 3) • (1 : ℝ[X]) := by simp [Algebra.smul_def]
    rw [hC1, map_smul, smul_eq_mul, legendre_integral_one]
    ring
  rw [legendre_integral_X, hC]
  field_simp [hsqrt]
  ring

/-- Concrete 2-point Gauss-Legendre exactness: for every polynomial `f` of degree `< 4`,
    `∫_{-1}^1 f(x) dx = f(-1 / √3) + f(1 / √3)`. -/
theorem gauss_legendre_two_point_exact {f : ℝ[X]} (hf : f.degree < ((4 : ℕ) : WithBot ℕ)) :
    (∫ x in (-1 : ℝ)..1, f.eval x) =
      f.eval (-1 / Real.sqrt 3) + f.eval (1 / Real.sqrt 3) := by
  have hexact := legendreFunctional.gaussian_quadrature_exact
    legendreNodes2_injective legendreNodes2_roots (by simpa using hf)
  rw [legendreFunctional_apply, PositiveLinearFunctional.gaussQuad, Fin.sum_univ_two] at hexact
  rw [legendre_gaussWeight_zero, legendre_gaussWeight_one] at hexact
  simpa [legendreNodes2] using hexact

/-- Concrete degree-4 sharpness witness for 2-point Gauss-Legendre quadrature:
    `f = (X^2 - 1/3)^2` has degree `4`, vanishes at both nodes `±1 / √3`, and satisfies
    `∫_{-1}^1 f(x) dx = 8 / 45 > 0`. -/
theorem gauss_legendre_two_point_fails_deg4 :
    let f : ℝ[X] := (X ^ 2 - C (1 / 3 : ℝ)) ^ 2
    f.natDegree = 4 ∧
      f.eval (-1 / Real.sqrt 3) + f.eval (1 / Real.sqrt 3) = 0 ∧
      (∫ x in (-1 : ℝ)..1, f.eval x) = 8 / 45 := by
  intro f
  have hf_eq : f = (legendreFunctional.monicOrthoPoly 2) ^ 2 := by
    simp [f, legendre_monicOrthoPoly_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hf_eq, Polynomial.natDegree_pow, legendreFunctional.monicOrthoPoly_natDegree 2]
  · have h0 := legendreNodes2_roots 0
    have h1 := legendreNodes2_roots 1
    rw [legendre_monicOrthoPoly_two] at h0 h1
    simp only [legendreNodes2, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    simp only [f, Polynomial.eval_pow, h0, h1]
    ring
  · have hC1 : C (1 / 3 : ℝ) ^ 2 = (1 / 9 : ℝ) • (1 : ℝ[X]) := by
      rw [← map_pow, Algebra.smul_def, Polynomial.algebraMap_eq, mul_one]
      congr 1
      norm_num
    have hC2 : (2 : ℝ[X]) * C (1 / 3 : ℝ) = C (2 / 3 : ℝ) := by
      rw [← map_ofNat C 2, ← map_mul]
      congr 1
      norm_num
    have hexp : f = X ^ 4 - (2 / 3 : ℝ) • X ^ 2 + (1 / 9 : ℝ) • (1 : ℝ[X]) := by
      have hsq : f = X ^ 4 - (2 : ℝ[X]) * C (1 / 3 : ℝ) * X ^ 2 + C (1 / 3 : ℝ) ^ 2 := by
        dsimp [f]
        ring
      rw [hsq, hC1, hC2, ← smul_eq_C_mul]
    change legendreFunctional.toLinearMap f = 8 / 45
    rw [hexp, map_add, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        legendre_integral_X_four, legendre_integral_X_sq, legendre_integral_one]
    norm_num

end

end OrthogonalPolynomialsQuadratureCore
