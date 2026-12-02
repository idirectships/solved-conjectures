import Mathlib

/-!
# A degree-70 certificate for positive Fourier sign uncertainty in dimension two

Headline theorems:
- `fourier_laguerre_eigenfunction`: unconditional all-degree radial Fourier–Laguerre
  eigenfunction identity in every dimension $d$.
- `bck_d2_degree70_witness`: degree-70 even Laguerre witness certifying a sign radius
  $r = \sqrt{(8914712 / 2487059) / (2\pi)}$ in $\mathbb{R}^2$.
- `aplus_two_lt_deg70`: pure-kernel shifted-SOS certificate proving $A_+(2) < 0.755302080$.
- `aplus_two_margin_over_cohn_goncalves`: strict margin $A_+(2) + 0.0009049 < 0.756207$
  over the Cohn–Gonçalves (2019) upper bound.
- `d2_degree70_beats_degree40`: strict improvement over the degree-40 certificate
  (`d2_degree40_radius_lt` in `FourierPackingPhase2.lean`, radius $< 0.755551066$).

Conventions: Mathlib's `𝓕` uses the self-dual Fourier convention
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x,\xi\rangle}\,dx$, and the polynomial variable
is $u = 2\pi\|x\|^2$. On the tail $u = T + t$ ($t \ge 0$), subtracting $A(t)^2 + t\,B(t)^2$
leaves a polynomial with all nonnegative rational coefficients, checked in the Lean kernel
via `decide +kernel`.

References:
- J. Bourgain, L. Clozel, and J.-P. Kahane, *Principe d'Heisenberg et fonctions positives*,
  Ann. Inst. Fourier 60 (2010), 1215–1232.
- H. Cohn and F. Gonçalves, *An optimal uncertainty principle in twelve dimensions via
  modular forms*, Invent. Math. 217 (2019), 799–831.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators FourierTransform RealInnerProductSpace SchwartzMap
open Complex Real MeasureTheory Filter Topology Asymptotics

noncomputable section

namespace FourierPacking

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ## Gaussian moments and differentiation in the width parameter -/

/-- `‖v‖^(2m) * exp (-b * ‖v‖^2)` is integrable for every `m : ℕ` and `b > 0`. -/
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

/-! ## Coefficient representation of the generalized Laguerre polynomials -/

namespace Coeff

variable {K : Type*} [Field K]

/-- Coefficients are in ascending order. Trailing zeros are permitted. -/
def eval : List K → K → K
  | [], _ => 0
  | a :: p, x => a + x * eval p x

def add : List K → List K → List K
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def scale (a : K) (p : List K) := p.map (a * ·)

def weighted (s : K) : List K → List K
  | [] => []
  | a :: p => (s * a) :: weighted (s + 1) p

def slope : List K → K → K
  | [], _ => 0
  | _ :: p, x => eval p x + x * slope p x

theorem eval_add (p q : List K) (x : K) :
    eval (add p q) x = eval p x + eval q x := by
  induction p generalizing q with
  | nil => simp [add, eval]
  | cons a p ih => cases q <;> simp [add, eval, ih]; ring

theorem eval_scale (a : K) (p : List K) (x : K) :
    eval (scale a p) x = a * eval p x := by
  induction p with
  | nil => simp [scale, eval]
  | cons b p ih => simp only [scale, List.map_cons, eval] at *; rw [ih]; ring

theorem eval_weighted (s : K) (p : List K) (x : K) :
    eval (weighted s p) x = s * eval p x + x * slope p x := by
  induction p generalizing s with
  | nil => simp [weighted, eval, slope]
  | cons a p ih => simp only [weighted, eval, slope, ih]; ring

theorem hasDerivAt_eval (p : List ℝ) (x : ℝ) :
    HasDerivAt (eval p) (slope p x) x := by
  induction p with
  | nil => exact hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    apply (((hasDerivAt_id x).mul ih).const_add a).congr_deriv
    simp [slope]

/-- Coefficient list of the generalized Laguerre polynomial $L_k^{(\alpha)}(u)$,
built by the differential raising recurrence
`(k+1) L_{k+1} = (k+α+1-u) L_k + u L'_k`. -/
def lag (α : K) : ℕ → List K
  | 0 => [1]
  | k + 1 =>
    let p := lag α k
    scale (1 / ((k : K) + 1)) (add (weighted ((k : K) + α + 1) p) (0 :: scale (-1) p))

end Coeff

/-- The generalized Laguerre polynomial $L_k^{(\alpha)}(u)$ evaluated at `u : ℝ`. -/
noncomputable def laguerrePoly (k : ℕ) (α u : ℝ) : ℝ := Coeff.eval (Coeff.lag α k) u

private lemma lag_raise (k : ℕ) (α u : ℝ) :
    ((k : ℝ) + 1) * laguerrePoly (k+1) α u =
      ((k : ℝ) + α + 1 - u) * laguerrePoly k α u + u * Coeff.slope (Coeff.lag α k) u := by
  simp only [laguerrePoly, Coeff.lag, Coeff.eval_scale, Coeff.eval_add,
    Coeff.eval_weighted, Coeff.eval]
  field_simp [show (k : ℝ)+1 ≠ 0 by positivity]; ring

section Transform

variable {d : ℕ}

private noncomputable def FT (f : Space d → ℝ) (w : Space d) : ℂ :=
  𝓕 (fun x => (f x : ℂ)) w

private lemma ft_linear {f g : Space d → ℝ} (hf : Integrable f) (hg : Integrable g)
    (a b : ℝ) (w : Space d) :
    FT (fun x => a * f x + b * g x) w = (a : ℂ) * FT f w + (b : ℂ) * FT g w := by
  unfold FT
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  apply fourier_add_const_mul
  · exact hf.ofReal
  · exact hg.ofReal

private lemma ft_scale (f : Space d → ℝ) (a : ℝ) (w : Space d) :
    FT (fun x => a * f x) w = (a : ℂ) * FT f w := by
  simp only [FT, Real.fourier_eq, Circle.smul_def, smul_eq_mul, Complex.ofReal_mul]
  simp_rw [show ∀ x : Space d, (Real.fourierChar (-⟪x,w⟫) : ℂ) * ((a : ℂ) * (f x : ℂ)) =
    (a : ℂ) * ((Real.fourierChar (-⟪x,w⟫) : ℂ) * (f x : ℂ)) from fun x => by ring]
  rw [integral_const_mul]

private noncomputable def moment (m : ℕ) (b : ℝ) (x : Space d) : ℝ :=
  ‖x‖ ^ (2*m) * Real.exp (-b * ‖x‖ ^ 2)

private lemma moment_cast (m : ℕ) (b : ℝ) (x : Space d) :
    (moment m b x : ℂ) = ((‖x‖ ^ (2*m) : ℝ) : ℂ) * Complex.exp (-(b : ℂ) * (‖x‖ : ℂ)^2) := by
  simp [moment, Complex.ofReal_exp]

/-- A local differentiation rule together with the integrability needed for addition. -/
private structure FourierJet (z : ℝ) (F : ℝ → Space d → ℝ) (G : Space d → ℝ) : Prop where
  near_int : ∀ᶠ t in 𝓝 z, Integrable (F t)
  deriv_int : Integrable G
  pointwise : ∀ x, HasDerivAt (fun t => F t x) (G x) z
  transformed : ∀ w, HasDerivAt (fun t => FT (F t) w) (FT G w) z

private theorem jet_add {z : ℝ} {F H : ℝ → Space d → ℝ} {G J : Space d → ℝ}
    (h : FourierJet z F G) (j : FourierJet z H J) :
    FourierJet z (fun t x => F t x + H t x) (fun x => G x + J x) := by
  refine ⟨?_, h.deriv_int.add j.deriv_int, fun x => (h.pointwise x).add (j.pointwise x), ?_⟩
  · filter_upwards [h.near_int, j.near_int] with t ht jt using ht.add jt
  · intro w
    have addFT {p q : Space d → ℝ} (hp : Integrable p) (hq : Integrable q) :
        FT (fun x => p x + q x) w = FT p w + FT q w := by
      simpa using ft_linear hp hq 1 1 w
    rw [addFT h.deriv_int j.deriv_int]
    apply ((h.transformed w).add (j.transformed w)).congr_of_eventuallyEq
    filter_upwards [h.near_int, j.near_int] with t ht jt using addFT ht jt

private theorem jet_scale {z : ℝ} {F : ℝ → Space d → ℝ} {G : Space d → ℝ}
    (h : FourierJet z F G) {c : ℝ → ℝ} {c' : ℝ} (hc : HasDerivAt c c' z) :
    FourierJet z (fun t x => c t * F t x) (fun x => c' * F z x + c z * G x) := by
  refine ⟨?_, ((h.near_int.self_of_nhds).const_mul c').add (h.deriv_int.const_mul _),
    fun x => hc.mul (h.pointwise x), ?_⟩
  · filter_upwards [h.near_int] with t ht using ht.const_mul _
  · intro w
    simp only [ft_linear h.near_int.self_of_nhds h.deriv_int, ft_scale]
    exact hc.ofReal_comp.mul (h.transformed w)

private lemma jet_moment (m : ℕ) {z : ℝ} {b : ℝ → ℝ} {b' : ℝ} (hb : HasDerivAt b b' z)
    (hz : 0 < b z) :
    FourierJet z (fun t => moment (d := d) m (b t))
      (fun x => -b' * moment (m+1) (b z) x) := by
  refine ⟨?_, (integrable_norm_pow_mul_exp_neg_sq (V := Space d) (m+1) hz).const_mul _, ?_, ?_⟩
  · filter_upwards [hb.continuousAt (Ioi_mem_nhds hz)] with t ht
    exact integrable_norm_pow_mul_exp_neg_sq m ht
  · intro x
    have h := ((hb.neg.mul_const (‖x‖^2)).exp).const_mul (‖x‖^(2*m))
    convert h using 1 <;> simp [moment, Nat.mul_add, pow_add]; ring
  · intro w
    have hh : HasDerivAt (fun t => FT (moment m t) w) (-FT (moment (m+1) (b z)) w) (b z) := by
      simpa only [FT, moment_cast] using hasDerivAt_fourier_normPow_mul_gaussian m hz w
    apply (hh.scomp z hb).congr_deriv
    rw [ft_scale, Complex.real_smul]
    push_cast
    ring

/-- Termwise differentiation for a finite polynomial in a scaled squared norm.
The extra moment index advances by one in each Horner step. -/
private theorem polynomial_jet (p : List ℝ) (m : ℕ) {z : ℝ} {a s b : ℝ → ℝ}
    (ha : DifferentiableAt ℝ a z) (hs : DifferentiableAt ℝ s z)
    (hb : DifferentiableAt ℝ b z) (hz : 0 < b z) :
    ∃ G, FourierJet z (fun t (x : Space d) =>
      a t * Coeff.eval p (s t * ‖x‖^2) * moment m (b t) x) G := by
  induction p generalizing m a with
  | nil =>
    have h := jet_scale (d := d) (jet_moment m hb.hasDerivAt hz) (hasDerivAt_const z (0 : ℝ))
    exact ⟨fun _ => 0, by simpa [Coeff.eval] using h⟩
  | cons c p ih =>
    obtain ⟨G, hG⟩ := ih (m+1) (a := fun t => a t * s t) (ha.mul hs)
    have h := jet_add (jet_scale (jet_moment m hb.hasDerivAt hz) (ha.hasDerivAt.mul_const c)) hG
    have heq : (fun t (x : Space d) =>
        a t * Coeff.eval (c::p) (s t * ‖x‖^2) * moment m (b t) x) =
        fun t x => (a t*c) * moment m (b t) x +
          (a t*s t) * Coeff.eval p (s t * ‖x‖^2) * moment (m+1) (b t) x := by
      funext t x
      simp only [Coeff.eval, moment, Nat.mul_add, Nat.mul_one, pow_add]
      ring
    rw [heq]
    exact ⟨_, h⟩

/-! ### Differentiating the generating Gaussian

At a parameter `z` the normalized Taylor coefficient of order `k` is a
single Laguerre polynomial. Fourier transformation reflects `z` to `-z`.
-/

private noncomputable def width (z : ℝ) := Real.pi * (1+z) / (1-z)
private noncomputable def argumentScale (z : ℝ) := 2 * Real.pi / (1-z)
private noncomputable def amplitude (d k : ℕ) (z : ℝ) :=
  (1-z) ^ (-((d : ℝ)/2) - (k : ℝ))

private noncomputable def profile (d k : ℕ) (z : ℝ) (x : Space d) :=
  amplitude d k z * laguerrePoly k ((d : ℝ)/2-1) (argumentScale z * ‖x‖^2) *
    Real.exp (-width z * ‖x‖^2)

private lemma profile_deriv (k : ℕ) {z : ℝ} (hz : z < 1) (x : Space d) :
    HasDerivAt (fun t => profile d k t x) (((k : ℝ)+1) * profile d (k+1) z x) z := by
  have hn : 0 < 1-z := by linarith
  let e : ℝ := -((d : ℝ)/2) - (k : ℝ)
  have hsub : HasDerivAt (fun t : ℝ => 1-t) (-1) z := (hasDerivAt_id z).const_sub 1
  have hplus : HasDerivAt (fun t : ℝ => 1+t) 1 z := (hasDerivAt_id z).const_add 1
  have ha : HasDerivAt (amplitude d k)
      (((d : ℝ)/2+k) * amplitude d k z / (1-z)) z := by
    apply ((Real.hasDerivAt_rpow_const (p := e) (Or.inl hn.ne')).comp z hsub).congr_deriv
    rw [Real.rpow_sub_one hn.ne']
    change e * ((1-z)^e / (1-z)) * (-1) = ((d : ℝ)/2+k) * (1-z)^e / (1-z)
    dsimp [e]
    ring
  have hs : HasDerivAt argumentScale (argumentScale z / (1-z)) z := by
    apply ((hasDerivAt_const z (2*Real.pi)).div hsub hn.ne').congr_deriv
    unfold argumentScale; field_simp [hn.ne']; ring
  have hw : HasDerivAt width (argumentScale z / (1-z)) z := by
    apply ((hplus.const_mul Real.pi).div hsub hn.ne').congr_deriv
    unfold argumentScale; field_simp [hn.ne']; ring
  let u := argumentScale z * ‖x‖^2
  let α := (d : ℝ)/2-1
  have hpoly : HasDerivAt (fun t => laguerrePoly k α (argumentScale t * ‖x‖^2))
      (Coeff.slope (Coeff.lag α k) u * (argumentScale z / (1-z) * ‖x‖^2)) z :=
    (Coeff.hasDerivAt_eval (Coeff.lag α k) u).comp z (hs.mul_const (‖x‖^2))
  have he := (hw.neg.mul_const (‖x‖^2)).exp
  have hnext : amplitude d (k+1) z = amplitude d k z / (1-z) := by
    unfold amplitude
    rw [show (-((d : ℝ)/2) - ((k+1 : ℕ) : ℝ)) = e-1 by push_cast; dsimp [e]; ring,
      Real.rpow_sub_one hn.ne']
  apply ((ha.mul hpoly).mul he).congr_deriv
  change (((((d : ℝ)/2+k) * amplitude d k z / (1-z)) * laguerrePoly k α u +
      amplitude d k z * (Coeff.slope (Coeff.lag α k) u * (argumentScale z / (1-z) * ‖x‖^2))) *
      Real.exp (-width z * ‖x‖^2) + (amplitude d k z * laguerrePoly k α u) *
      (Real.exp (-width z * ‖x‖^2) * (-(argumentScale z / (1-z)) * ‖x‖^2))) =
      ((k : ℝ)+1) * (amplitude d (k+1) z * laguerrePoly (k+1) α u *
        Real.exp (-width z * ‖x‖^2))
  rw [hnext]
  have hL := lag_raise k α u
  calc
    _ = (amplitude d k z * Real.exp (-width z * ‖x‖^2) / (1-z)) *
        ((((k : ℝ)+α+1-u) * laguerrePoly k α u) + u * Coeff.slope (Coeff.lag α k) u) := by
      dsimp only [u, α]; ring
    _ = _ := by rw [← hL]; ring

private lemma profile_jet (k : ℕ) {z : ℝ} (hm : -1 < z) (hp : z < 1) :
    FourierJet z (profile d k) (fun x => ((k : ℝ)+1) * profile d (k+1) z x) := by
  have hn : 0 < 1-z := by linarith
  have hp' : 0 < 1+z := by linarith
  have ha : DifferentiableAt ℝ (amplitude d k) z :=
    (show DifferentiableAt ℝ (fun t : ℝ => 1-t) z by fun_prop).rpow_const (Or.inl hn.ne')
  have hs : DifferentiableAt ℝ argumentScale z := by unfold argumentScale; fun_prop (disch := positivity)
  have hb : DifferentiableAt ℝ width z := by unfold width; fun_prop (disch := positivity)
  obtain ⟨G, hG⟩ := polynomial_jet (d := d) (Coeff.lag ((d : ℝ)/2-1) k) 0 ha hs hb
    (show 0 < width z by unfold width; positivity)
  have h : FourierJet z (profile d k) G := by
    change FourierJet z (fun t x => amplitude d k t * Coeff.eval _ (argumentScale t * ‖x‖^2) *
      Real.exp (-width t * ‖x‖^2)) G
    simpa only [moment, mul_zero, pow_zero, one_mul] using hG
  have eqG : G = fun x => ((k : ℝ)+1) * profile d (k+1) z x :=
    funext fun x => (h.pointwise x).unique (profile_deriv k hp x)
  rwa [← eqG]

private theorem fourier_profile (k : ℕ) {z : ℝ} (hm : -1 < z) (hp : z < 1) (w : Space d) :
    FT (profile d k z) w = (-1 : ℂ)^k * (profile d k (-z) w : ℝ) := by
  induction k generalizing z with
  | zero =>
    have h1 : 0 < 1-z := by linarith
    have h2 : 0 < 1+z := by linarith
    have hb : 0 < width z := by unfold width; positivity
    have g := fourier_gaussian_real (V := Space d) hb w
    have base : FT (fun x : Space d => Real.exp (-width z * ‖x‖^2)) w =
        (((Real.pi / width z) ^ ((d : ℝ)/2) * Real.exp (-Real.pi^2 * ‖w‖^2 / width z) : ℝ) : ℂ) := by
      simpa only [FT, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, finrank_euclideanSpace_fin] using g
    have harg : -Real.pi^2 * ‖w‖^2 / width z = -width (-z) * ‖w‖^2 := by
      unfold width; simp only [sub_neg_eq_add, ← sub_eq_add_neg]; field_simp [h1.ne', h2.ne', Real.pi_ne_zero]
    have hratio : Real.pi / width z = (1-z)/(1+z) := by
      unfold width; field_simp [h1.ne', h2.ne', Real.pi_ne_zero]
    have hamp : amplitude d 0 z * (Real.pi / width z)^((d : ℝ)/2) = amplitude d 0 (-z) := by
      unfold amplitude
      rw [hratio, Real.div_rpow h1.le h2.le]
      simp only [Nat.cast_zero, sub_zero, sub_neg_eq_add, Real.rpow_neg h1.le,
        Real.rpow_neg h2.le]
      field_simp [(Real.rpow_pos_of_pos h1 ((d : ℝ)/2)).ne',
        (Real.rpow_pos_of_pos h2 ((d : ℝ)/2)).ne']
    have hzero (t : ℝ) : profile d 0 t = fun x => amplitude d 0 t * Real.exp (-width t * ‖x‖^2) := by
      funext x; simp [profile, laguerrePoly, Coeff.lag, Coeff.eval]
    rw [hzero, ft_scale, base, hzero, pow_zero, one_mul, ← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [← mul_assoc, hamp, harg]
  | succ k ih =>
    have hj := profile_jet (d := d) k hm hp
    have h := hj.transformed w
    have eqn : (fun t => FT (profile d k t) w) =ᶠ[𝓝 z]
        (fun t => (-1 : ℂ)^k * (profile d k (-t) w : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hm, Iio_mem_nhds hp] with t ht ht' using ih ht ht'
    have hr := ((profile_deriv k (z := -z) (by linarith) w).comp z (hasDerivAt_id z).neg).ofReal_comp
    have hu := (h.congr_of_eventuallyEq eqn.symm).unique (hr.const_mul ((-1 : ℂ)^k))
    rw [ft_scale] at hu
    push_cast at hu
    have hn : ((k : ℂ)+1) ≠ 0 := by exact_mod_cast (show (k : ℝ)+1 ≠ 0 by positivity)
    apply mul_left_cancel₀ hn
    rw [hu, pow_succ]
    ring

/-- Fourier–Laguerre identity in arbitrary degree and dimension. -/
theorem fourier_laguerre_eigenfunction (d k : ℕ) (w : Space d) :
    𝓕 (fun x : Space d => ((laguerrePoly k ((d : ℝ)/2-1) (2*Real.pi*‖x‖^2) *
      Real.exp (-Real.pi*‖x‖^2) : ℝ) : ℂ)) w =
      (-1 : ℂ)^k * ((laguerrePoly k ((d : ℝ)/2-1) (2*Real.pi*‖w‖^2) *
      Real.exp (-Real.pi*‖w‖^2) : ℝ) : ℂ) := by
  simpa [FT, profile, amplitude, argumentScale, width] using
    fourier_profile (d := d) k (z := 0) (by norm_num) (by norm_num) w

end Transform

namespace Coeff

variable {K : Type*} [Field K]

/-- Consecutive even Laguerre modes, starting with mode `2*j`. -/
def evenSum (α : K) (j : ℕ) : List K → List K
  | [] => []
  | a :: c => add (scale a (lag α (2*j))) (evenSum α (j+1) c)

def liftQ (p : List ℚ) : List ℝ := p.map (fun a => (a : ℝ))

private lemma lift_add (p q : List ℚ) :
    liftQ (add p q) = add (liftQ p) (liftQ q) := by
  induction p generalizing q with
  | nil => rfl
  | cons a p ih =>
    cases q with
    | nil => rfl
    | cons b q =>
      change ((a+b : ℚ) : ℝ) :: liftQ (add p q) = ((a : ℝ)+(b : ℝ)) :: add (liftQ p) (liftQ q)
      rw [Rat.cast_add, ih]

private lemma lift_scale (a : ℚ) (p : List ℚ) :
    liftQ (scale a p) = scale (a : ℝ) (liftQ p) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    change ((a*b : ℚ) : ℝ) :: liftQ (scale a p) = ((a : ℝ)*(b : ℝ)) :: scale _ (liftQ p)
    rw [Rat.cast_mul, ih]

private lemma lift_weighted (s : ℚ) (p : List ℚ) :
    liftQ (weighted s p) = weighted (s : ℝ) (liftQ p) := by
  induction p generalizing s with
  | nil => rfl
  | cons a p ih =>
    change ((s*a : ℚ) : ℝ) :: liftQ (weighted (s+1) p) = _ :: weighted _ (liftQ p)
    rw [ih]; push_cast; rfl

private lemma lift_cons (a : ℚ) (p : List ℚ) :
    liftQ (a :: p) = (a : ℝ) :: liftQ p := rfl

private lemma lift_lag (α : ℚ) (k : ℕ) :
    liftQ (lag α k) = lag (α : ℝ) k := by
  induction k with
  | zero => simp [lag, liftQ]
  | succ k ih =>
    simp only [lag, lift_scale, lift_add, lift_weighted, lift_cons, ih]
    push_cast; rfl

lemma lift_evenSum (α : ℚ) (j : ℕ) (c : List ℚ) :
    liftQ (evenSum α j c) = evenSum (α : ℝ) j (liftQ c) := by
  induction c generalizing j with
  | nil => rfl
  | cons a c ih =>
    simp only [lift_cons, evenSum, lift_add, lift_scale, lift_lag, ih]

theorem continuous_eval (p : List ℝ) : Continuous (eval p) := by
  exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_eval p x).continuousAt

end Coeff

noncomputable def radial (d : ℕ) (p : List ℝ) (x : Space d) : ℝ :=
  Coeff.eval p (2*Real.pi*‖x‖^2) * Real.exp (-Real.pi*‖x‖^2)

private lemma radial_integrable (d : ℕ) (p : List ℝ) : Integrable (radial d p) := by
  obtain ⟨_, h⟩ := polynomial_jet (d := d) p 0 (z := 0)
    (a := fun _ => 1) (s := fun _ => 2*Real.pi) (b := fun _ => Real.pi)
    (by fun_prop) (by fun_prop) (by fun_prop) Real.pi_pos
  change Integrable (fun x : Space d => Coeff.eval p (2*Real.pi*‖x‖^2) * Real.exp (-Real.pi*‖x‖^2))
  simpa only [moment, mul_zero, pow_zero, one_mul] using h.near_int.self_of_nhds

private theorem evenSum_fourier (d j : ℕ) (c : List ℝ) (w : Space d) :
    let p := Coeff.evenSum ((d : ℝ)/2-1) j c
    FT (radial d p) w = (radial d p w : ℂ) := by
  induction c generalizing j with
  | nil => simp [Coeff.evenSum, radial, Coeff.eval, FT, Real.fourier_eq]
  | cons a c ih =>
    let l := Coeff.lag ((d : ℝ)/2-1) (2*j)
    let p := Coeff.evenSum ((d : ℝ)/2-1) (j+1) c
    have eqf : radial d (Coeff.evenSum ((d : ℝ)/2-1) j (a::c)) =
        fun x => a * radial d l x + 1 * radial d p x := by
      funext x
      simp [radial, Coeff.evenSum, Coeff.eval_add, Coeff.eval_scale, l, p]
      ring
    have hL : FT (radial d l) w = (radial d l w : ℂ) := by
      simpa [FT, radial, l, laguerrePoly, pow_mul] using fourier_laguerre_eigenfunction d (2*j) w
    change FT (radial d _) w = _
    rw [eqf, ft_linear (radial_integrable d l) (radial_integrable d p), hL, ih (j+1)]
    push_cast
    ring

/-- A continuous integrable real even Fourier eigenfunction with a certified sign radius. -/
structure IsBCKWitness (d : ℕ) (r : ℝ) (f : Space d → ℝ) : Prop where
  nonneg_radius : 0 ≤ r
  continuous : Continuous f
  integrable : Integrable f
  even : ∀ x, f (-x) = f x
  fourier_eigen : ∀ w, 𝓕 (fun x => (f x : ℂ)) w = (f w : ℂ)
  non_trivial : ∃ x, 0 < f x
  origin_nonpos : f 0 ≤ 0
  eventually_nonneg : ∀ x, r ≤ ‖x‖ → 0 ≤ f x

/-- Set of admissible values $\sqrt{rs}$ for the Bourgain–Clozel–Kahane / Cohn–Gonçalves
positive-sign Fourier uncertainty constant in dimension `d`. -/
def signProducts (d : ℕ) : Set ℝ := {v | ∃ (f g : Space d → ℝ) (r s : ℝ),
  0 ≤ r ∧ 0 ≤ s ∧ v = Real.sqrt (r*s) ∧ Continuous f ∧ Integrable f ∧
  Continuous g ∧ Integrable g ∧ (∀ x, f (-x) = f x) ∧ (∃ x, f x ≠ 0) ∧
  (∀ w, 𝓕 (fun x => (f x : ℂ)) w = (g w : ℂ)) ∧ f 0 ≤ 0 ∧ g 0 ≤ 0 ∧
  (∀ x, r ≤ ‖x‖ → 0 ≤ f x) ∧ (∀ x, s ≤ ‖x‖ → 0 ≤ g x)}

/-- The positive-sign Fourier uncertainty constant $A_+(d) = \inf (\mathrm{signProducts}\, d)$. -/
noncomputable def Aplus (d : ℕ) := sInf (signProducts d)

theorem IsBCKWitness.bound {d : ℕ} {r : ℝ} {f : Space d → ℝ} (h : IsBCKWitness d r f) :
    Aplus d ≤ r := by
  change sInf (signProducts d) ≤ r
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, _, _, _, rfl, _⟩
    exact Real.sqrt_nonneg _
  · obtain ⟨x, hx⟩ := h.non_trivial
    exact ⟨f, f, r, r, h.nonneg_radius, h.nonneg_radius,
      (by rw [← sq, Real.sqrt_sq h.nonneg_radius]), h.continuous, h.integrable, h.continuous,
      h.integrable, h.even, ⟨x, hx.ne'⟩, h.fourier_eigen, h.origin_nonpos, h.origin_nonpos,
      h.eventually_nonneg, h.eventually_nonneg⟩

/-- Any even Laguerre expansion `p` (from weights `c`) that is nonpositive at `0`,
somewhere positive on `[0, ∞)`, and nonnegative on `[T, ∞)` yields a BCK witness
in dimension `d ≥ 1` with certified sign radius $\sqrt{T / (2\pi)}$. -/
theorem bck_laguerre_witness_of_cert (d : ℕ) (hd : 1 ≤ d) (c : List ℝ) (T : ℝ)
    (hT : 0 ≤ T) (p : List ℝ) (hp : p = Coeff.evenSum ((d : ℝ)/2-1) 0 c)
    (h0 : Coeff.eval p 0 ≤ 0) (hpos : ∃ u : ℝ, 0 ≤ u ∧ 0 < Coeff.eval p u)
    (ht : ∀ u, T ≤ u → 0 ≤ Coeff.eval p u) :
    IsBCKWitness d (Real.sqrt (T/(2*Real.pi))) (radial d p) := by
  refine ⟨Real.sqrt_nonneg _, ?_, radial_integrable _ _, ?_, ?_, ?_, ?_, ?_⟩
  · unfold radial
    exact ((Coeff.continuous_eval p).comp (by fun_prop)).mul (by fun_prop)
  · intro x; simp [radial]
  · subst p; exact evenSum_fourier d 0 c
  · obtain ⟨u, hu_nn, hu_pos⟩ := hpos
    let e0 : Space d :=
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
    unfold radial
    rw [hnorm_sq, mul_div_cancel₀ _ (by positivity : (2*Real.pi : ℝ) ≠ 0)]
    exact mul_pos hu_pos (Real.exp_pos _)
  · simpa [radial] using h0
  · intro x hx
    have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [Real.sq_sqrt (by positivity)] at hs
    have hu := (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mp hs
    exact mul_nonneg (ht _ (by linarith)) (Real.exp_pos _).le

/-! ## Rational polynomial certificates

All arithmetic on coefficient lists takes place in the rationals.
Evaluation in the reals preserves each operation.
-/

namespace Coeff

def value (p : List ℚ) (u : ℝ) := eval (liftQ p) u

theorem value_cons (a : ℚ) (p : List ℚ) (u : ℝ) :
    value (a :: p) u = (a : ℝ) + u * value p u := rfl

theorem value_add (p q : List ℚ) (u : ℝ) :
    value (add p q) u = value p u + value q u := by
  simp only [value, lift_add, eval_add]

theorem value_scale (a : ℚ) (p : List ℚ) (u : ℝ) :
    value (scale a p) u = a * value p u := by
  simp only [value, lift_scale, eval_scale]

def mul (p q : List ℚ) : List ℚ :=
  match p with
  | [] => []
  | a :: r => add (scale a q) (0 :: mul r q)

theorem value_mul (p q : List ℚ) (u : ℝ) :
    value (mul p q) u = value p u * value q u := by
  induction p with
  | nil => simp [mul, value, liftQ, eval]
  | cons a p ih =>
    rw [mul, value_add, value_scale]
    simp only [value_cons, Rat.cast_zero, ih]
    ring

def translate (t : ℚ) : List ℚ → List ℚ
  | [] => []
  | [a] => [a]
  | a :: b :: p => add [a] (mul [t,1] (translate t (b::p)))

theorem value_translate (t : ℚ) (p : List ℚ) (x : ℝ) :
    value (translate t p) x = value p ((t : ℝ)+x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => simp [translate, value, liftQ, eval]
    | cons b p =>
      rw [translate, value_add, value_mul, ih]
      simp [value, liftQ, eval]

theorem value_nonneg (p : List ℚ) (h : ∀ a ∈ p, 0 ≤ a) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ value p x := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    change 0 ≤ (a : ℝ) + x * value p x
    exact add_nonneg (by exact_mod_cast h a (by simp))
      (mul_nonneg hx (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

end Coeff

private def expansion (d : ℕ) (c : List ℚ) := Coeff.evenSum ((d : ℚ)/2-1) 0 c

private theorem rational_witness (d : ℕ) (hd : 1 ≤ d) (c p : List ℚ)
    (he : expansion d c = p) (T : ℝ) (hT : 0 ≤ T) (h0 : Coeff.value p 0 ≤ 0)
    (hpos : ∃ u : ℝ, 0 ≤ u ∧ 0 < Coeff.value p u)
    (ht : ∀ u, T ≤ u → 0 ≤ Coeff.value p u) :
    IsBCKWitness d (Real.sqrt (T/(2*Real.pi))) (radial d (Coeff.liftQ p)) := by
  refine bck_laguerre_witness_of_cert d hd (Coeff.liftQ c) T hT _ ?_ h0 hpos ht
  rw [← he, expansion, Coeff.lift_evenSum]
  push_cast; rfl

private lemma value_at_rat (p : List ℚ) (t : ℚ) :
    Coeff.value p (t : ℝ) = (Coeff.eval p t : ℚ) := by
  induction p with
  | nil => simp [Coeff.value, Coeff.liftQ, Coeff.eval]
  | cons a p ih =>
    change (a : ℝ) + (t : ℝ) * Coeff.value p t = ((a+t*Coeff.eval p t : ℚ) : ℝ)
    rw [ih]; push_cast; rfl

/-- Shifted sum-of-squares residual `p(T + t) - (A(t)^2 + t * B(t)^2)`.
If every coefficient of `residual T p A B` is nonnegative, then `p(u) ≥ 0` for all `u ≥ T`. -/
private def residual (T : ℚ) (p A B : List ℚ) : List ℚ :=
  Coeff.add (Coeff.translate T p)
    (Coeff.scale (-1) (Coeff.add (Coeff.mul A A) (0 :: Coeff.mul B B)))

private theorem sos_tail (T : ℚ) (p A B : List ℚ)
    (hr : (residual T p A B).all (fun a => decide (0 ≤ a)) = true)
    (u : ℝ) (hu : (T : ℝ) ≤ u) : 0 ≤ Coeff.value p u := by
  let t := u - (T : ℝ)
  have ht : 0 ≤ t := sub_nonneg.mpr hu
  have h := Coeff.value_nonneg (residual T p A B)
    (by simpa using hr) ht
  unfold residual at h
  rw [Coeff.value_add, Coeff.value_translate, Coeff.value_scale, Coeff.value_add,
    Coeff.value_mul] at h
  rw [Coeff.value_cons, Coeff.value_mul, show (T : ℝ)+t = u by dsimp [t]; ring] at h
  norm_num only [Rat.cast_neg, Rat.cast_one, Rat.cast_zero, neg_one_mul, zero_add] at h
  nlinarith [sq_nonneg (Coeff.value A t), mul_nonneg ht (sq_nonneg (Coeff.value B t))]

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000


/-! ## The degree-70 Laguerre expansion and its shifted squares -/

/-- Even Laguerre mode weights for the degree-70 witness. The listed integers
carry the `10^18` fixed-point scaling, and multiplying by `70!` clears the Laguerre
denominators. The constant-mode weight cancels the value at zero. -/
private def d2Degree70Weights : List ℚ :=
  Coeff.scale (Nat.factorial 70 : ℚ) [
    -1805457461012478998, 1000000000000000000, 940349627108881536, -248138220575258048,
    68145112473535888, -10792189243613262, 29897421720287080, 3130328220104717, 3227715420593812,
    3688366727375282, -6338272680289250, 5735333779574285, -1476084475012669, 6695231346116218,
    6512279045975917, 5929323867828904, -1483341207840708, -2162989408742742, 1146286782276993,
    506414263513190, -696295101272521, 662670953250142, 182962258014685, -8949775677208,
    305699542043132, -324740429977238, 382221428032716, 179235384449351, 205799594300855,
    -85192831372534, 37877011910608, -122456077396329, 168779037856968, -35412467386617,
    -41614604534376, 74533924930221]

/-- Ascending monomial coefficients of the integer-scaled witness. -/
def d2Degree70Polynomial : List ℚ :=
  [
    0,
    -68468902019612856374369485262109380631411443424072175643452139285879531204348151186533301735000574525440000000000000000,
    89084019570451063702623164348323868026635071418968941260934066080102417442836239431142408135812432527360000000000000000,
    -178523290509426889228416286429618726532571451609748849074141509508099223658206182512399039513489561354240000000000000000,
    330454189022102787804505286515150789811780968367188252318765007315271753808001719593606284864259851550720000000000000000,
    -470448994679980701976035226021230816071577611114064267089488598885887820764519575102031278653776173465600000000000000000,
    536986375145965516532340005310540587123130245527289394155791202305058296805136650838466895194060316737536000000000000000,
    -501134982603117890032704907474863267870870330645594488679372739409689213097565722523258999519236308598784000000000000000,
    383726984975837231413310514984182925633307482035201634727504968798582748653026579723820971966046155046912000000000000000,
    -242001375196107928981002349706937435251805125247477849281335400398209772818538353435642226656461677658112000000000000000,
    126714377485754378299887371427191147418733019770187822610246679037590956068634836785889209403956274606899200000000000000,
    -55657541284032601562041965405092368680922316671637929046223906360844368824738719636176811700829723348172800000000000000,
    20720086451349327353572244767060463137256848925753241816538017513830689377298271081508649516243544860262400000000000000,
    -6598110959209855210731408990953014378332177192587532384461574564954201503516185014572417053485594732134400000000000000,
    1811393511229702258755967540832701783864793631707474461435206642297410399909592119507038961373022676582400000000000000,
    -431588571588656981447081264664508101464115229483445549930272568236839123183673760704996069541494401269760000000000000,
    89764810770166862980838114678055591728552870906163543397569667801399634819956113147722095649531048755200000000000000,
    -16381631948448527212051949629542637064187789174055941628577781174046090953564325852984524914147815587840000000000000,
    2635431491222514617233005479964574929460307580676289896076612374690394409087249209348938938009098649600000000000000,
    -375366598868863542852755763669019385168610061077702265769558370143961256591208624018207941456570613760000000000000,
    47522258532996476483137582814918407705537081501796897528648425295897782076855271651186571092575649792000000000000,
    -5367607782105688857253182246349759406375813280754487231491966191936885876829750131438612658671058944000000000000,
    542745327172949421197613695075207228434581680694678357639060052218480308226154251079016917229371392000000000000,
    -49285887696427696455734490499157502735886365582638501124194739135965960776984013478337180002680832000000000000,
    4031201973812431779725324744645126512288479963355998582255694627844188490453659276937084427829248000000000000,
    -297786843864551853676487941101968558064191182350368117715168889315171470930981223891551886182973440000000000,
    19916482473487344699514040502447391454496109211594817778911824237000009838130125420178372999249920000000000,
    -1208764191227901020426155637207081355159175809844211876730680079662619713818030639809935714549760000000000,
    66710037946965202140624237376512984553145171034855854253845418931071127485289038006179762012160000000000,
    -3354117138431876583399720533010799758657193464918134190985631327279210938337929091441208852480000000000,
    153901197708933233821218366443279573565647188495244865642466521630384232889631045492821458944000000000,
    -6454292410483597309944573638304446676248849964114691534314594644843350936708559344792240128000000000,
    247739387857918793275885420980929622622784396499153584329619955615810009778734472240300032000000000,
    -8713899568619588485582477921822947416668439620932222193343141955398893671456035133456384000000000,
    281170577859069477750131239525219211742591273116634664527276072511864752714039353671680000000000,
    -8330593466796624413720189269690149125625388588495342270456832572725222255972859458355200000000,
    226820337540630809734626554927537428733038515328621286587456028087213376604354274918400000000,
    -5679149293352594843055939538094180079081463144406086365078152450638206752963061350400000000,
    130833904089941863310811456530523724629139984664407619345007764954880773682364416000000000,
    -2774466204722251966010746886471764142482559277828904779784360819002447341656473600000000,
    54174287645069412900673125075791872387183523563763244280898827315639686329794560000000,
    -974181527240487706422824425370613939984862781684521499951642420307714260336640000000,
    16134021657947256128012994478055246441786282148869092226816396028548952883200000000,
    -246075282434782409238693103686567059994546117510075845619816518171586723840000000,
    3455602442008244982759391192542019894687656587296428002395714109413785600000000,
    -44663856092209971524826296850416517278981508927563060899849454902837248000000,
    531063370107536998787463512650715873844691727470766068917371411103744000000,
    -5805042569361239436462033894071547227117778715349847169838333558784000000,
    58286665058039012037511139141855113023582865663331952624309927936000000,
    -537020882899071883951527112707345157950854693405076866370109440000000,
    4534546608706126355736169307822181526324188906885841124681318400000,
    -35039555136882868891593230912278250919203904826420845053214720000,
    247350369362890461848779249041791686022934977075934056939520000,
    -1591890777651659401035715704540611892111606577754727383040000,
    9318130746499663568091627074346780304840569164044861440000,
    -49471309601456495982579681767749765547436369995366400000,
    237452331073525395504564930944578929990968325967872000,
    -1026461228663616286961320895146799014257285107712000,
    3978321939148306390295668507965765270328095744000, -13750917802511644034936880926779882196840448000,
    42117562682883430296697816661815406599219200, -113431575800425278894828255617757140275200,
    266081478250407153072667251256821888000, -537202666735409056554049036890931200,
    919360174880091398732454914337600, -1307121506621364642935233510080, 1501762873904465144921802000,
    -1339101529676934533203680, 869196242112415307370, -365216232158082900, 74533924930221]

private theorem d2Degree70Expansion : expansion 2 d2Degree70Weights = d2Degree70Polynomial := by
  decide +kernel

private def d2Degree70A : List ℚ :=
  Coeff.scale (1 / 100000000000000000000000000000000000000) [
    2354911314222975105754379623829339763423239669360486355959913776920329184084764503760979293,
    -88514250572310325406590954597270365154687789883061955898243802242060535083962786138573790277697927,
    613245103015060769523751341751895883664425607492140934818399013786693825556530369342000012241119977,
    -1315835620576117594706732234263861551089053419030838167634626451276255158440251493187428386116851652,
    1374574312482536971458178241850896206913886236464124493346615708599532530908467436479153342272051574,
    -844759391086014922131000240887769224390085847104314638941415212497891910798385063564853867354987868,
    338455022340713000302578936729484504265941278662863911025718385065406341200986267915214214902642158,
    -94350516165428590906816101451343628599433528900946651342102413839362727912965944148535233586295159,
    19156847100074472180803569783118307507277496584799790977753238723891743099065798345337694567306388,
    -2931497168245569926534062187234276010691733907354346843253283188566034068060526393857435659453825,
    347169719465221252425025704311244914984264258655712546007561103595911661244843749575023300328080,
    -32491471293701279560009814413952653798781129597176666964035088865590439682359213872022476332420,
    2443647678208760525655129836912579053197009422937319433494698701239754484866183176502904603811,
    -149692048238106885201756378802831049155770799512544881317447819259849787095330425162573442670,
    7550423291015230383540272391693083589599065435563151707640937430397896793406253022749149956,
    -316345560954509648121040445856413451282958730569700765332599860505845105416091627410458392,
    11087032822485289123481544552425619892836040479166544349018296712318752637250684403626945,
    -326837036260847030929822755232677232249557823213354480264847801602764796603144193343988,
    8138501732918319825182205394423944488158709799897327771204209601349420041467793446160,
    -171704400920579712453285725688534956978889445318638093174556307763832152339979600365,
    3075348168042898403284541942265801889595519448767676640299135220914518045007610309,
    -46803178461144987987366507495256869252138270305473516676640800081432673978007606,
    605135638268906017335057584182729899374683432183601359669352718192365949167781,
    -6638440251205911384715290317792178789188926909239316880661802685950317098582,
    61633762078746448676451748118538489446908629787840068607152040582127845331,
    -482392224222989946745159996788164849837762998282115664632703496838096546,
    3164963806057353027302302978621658436717145698507946108855926001384433,
    -17273181128398740342906361876583551058894439980872907852298349121353,
    77603259895300594518510003770349945953656271911483600969225059413,
    -282982714392937149265364993721355790449500398824894217583148294,
    821471286250166854612088633308640459214065087339529112439719,
    -1847037796612569922777047648318457431086848000202867957820,
    3088598025119903231561236544904908660995048540822007879,
    -3598837494020791415034635736481638457625728408945817,
    2592870829005256904511258089388805268149731927901, -863330324558456593543751298331268481942909816]

private def d2Degree70B : List ℚ :=
  Coeff.scale (1 / 100000000000000000000000000000000000000) [
    13888834092435648669585350073979525260372069866845540370037511851272030371182354538722061152838527,
    -284147814629208374098541522741962454331258606913066604195087610953860118141612353193800190544452734,
    1000759201046309722637978268464002407565286212010339791050582830622256067206503482860834816980867696,
    -1449841118045762944694683060605327009821019499847009132296271187754552386161513400274863815053137071,
    1142703388960072917366965014906166959322051576987714688576182212408164330557541008491002245002673173,
    -561458604429229973572601698053657695841491420195466226701009717165634276079146122813606435591028473,
    186391862672145848687636700471698285912282680542115246945536382508159093907151373631781416360420033,
    -44128693923135024150953135935921322070555365548635497411151724662278704310039999493148898483523804,
    7749514022812921219581349561046832509597637717161946465603232155407001198848006204818849750846666,
    -1040191529645567940176428741747091743255218788076566809920942681507535708773630654396785658454346,
    109255238559447396901793467265558146288392641150978205886172876440957849528100469261638128855142,
    -9149109326444737336765237355401244507243455019360596464804862991888899112630791334105512230625,
    620066989815598955464618365857442406462187365617590533390609866486631737978003279527236245251,
    -34425186393722036748028744750685879485179655445779229096191243280205358060930969553948897058,
    1581002500850515069767553318351513882592605723662451998044265793839449534520803723161694294,
    -60536251108521436030818786595957165945959542302112952802251712651630346082416593381402748,
    1944616841236823953664199186924944592577104264248961127765473934264026354435379060890780,
    -52661609777694271213580518912926818481999034971703925618261519171250391004861650767914,
    1206608419081919233907651572158720239209682968711112777240896665623170901873297505050,
    -23449262954333996784770003351112729735718061688898898079104678747994530158570883334,
    387071750185923188506302701156268161657758526843072023106066690901986188129685159,
    -5428688562671671929642847129957165722403075823317163374433280117832480128021776,
    64639264722211119674120544453604506290904752321495644843349578096416660292917,
    -652118950638959058173655322602954068870128047416127456725598174804345458228,
    5555471762381629571747478485298948484447071982241059389431103228003423600,
    -39765619537513598835706821649907496554707038092663929743551805721391860,
    237488873575943781833427257082561988150342098943278933323193771872635,
    -1172072257463928326808704884160898962619807189087837785231427682187,
    4717762583439070527178369323475370136676051353224672199761955499,
    -15208629459517391226812457154522200342230821407374655753023882,
    38262116094529158262372301982667753576548778340499455230079,
    -72271779524525619070804629419360509974652893525789712009,
    96278469126303561748956141036779637304403088474309018,
    -80559248487089327138619921685769519112641162863912, 31809736519766369498132719579716319067739437652]

private theorem d2Degree70Residual :
    (residual (8914712 / 2487059) d2Degree70Polynomial d2Degree70A d2Degree70B).all
      (fun a => decide (0 ≤ a)) = true := by decide +kernel

/-- Tail nonnegativity of the degree-70 witness polynomial for `u ≥ 8914712 / 2487059`. -/
theorem d2Degree70Tail (u : ℝ) (hu : (8914712 / 2487059 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree70Polynomial u := by
  apply sos_tail (8914712 / 2487059) _ d2Degree70A d2Degree70B d2Degree70Residual
  norm_num at *
  exact hu

/-- Certified degree-70 radial Fourier eigenfunction witness in dimension 2. -/
theorem bck_d2_degree70_witness :
    IsBCKWitness 2 (Real.sqrt ((8914712 / 2487059 : ℝ) / (2 * Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree70Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree70Weights _ d2Degree70Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree70Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree70Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((200 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree70Polynomial 200 by decide +kernel)
  · exact d2Degree70Tail

/-- Strict numerical upper bound on the degree-70 certified sign radius. -/
theorem d2_degree70_radius_lt :
    Real.sqrt ((8914712 / 2487059 : ℝ) / (2 * Real.pi)) < 0.755302080 := by
  apply (Real.sqrt_lt' (by norm_num)).2
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [Real.pi_gt_d20]

/-- Headline degree-70 upper bound on the 2D positive-sign uncertainty constant:
`A_+(2) < 0.755302080`. -/
theorem aplus_two_lt_deg70 : Aplus 2 < 0.755302080 :=
  lt_of_le_of_lt bck_d2_degree70_witness.bound d2_degree70_radius_lt

/-- Six-decimal rounding of the degree-70 bound: `A_+(2) < 0.755303`. -/
theorem aplus_two_lt_755303 : Aplus 2 < 0.755303 :=
  aplus_two_lt_deg70.trans (by norm_num)

/-- Strict improvement over the Cohn–Gonçalves (2019, Table 1) upper bound `0.756207` for `A_+(2)`. -/
theorem aplus_two_lt_cohn_goncalves : Aplus 2 < 0.756207 :=
  aplus_two_lt_755303.trans (by norm_num)

/-- Certified margin of more than `0.0009049` below the Cohn–Gonçalves (2019, Table 1) bound `0.756207`. -/
theorem aplus_two_margin_over_cohn_goncalves : Aplus 2 + 0.0009049 < 0.756207 := by
  linarith only [aplus_two_lt_deg70]

/-- Strict improvement over the degree-40 certificate (`d2_degree40_radius_lt` in
`FourierPackingPhase2.lean`, certified radius `< 0.755551066`). -/
theorem d2_degree70_beats_degree40 :
    Real.sqrt ((8914712 / 2487059 : ℝ) / (2 * Real.pi)) < 0.755551066 :=
  d2_degree70_radius_lt.trans (by norm_num)

end FourierPacking
