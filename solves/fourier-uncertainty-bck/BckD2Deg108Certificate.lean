import Mathlib

/-!
# A degree-108 certificate for positive Fourier sign uncertainty in dimension two

Headline theorems:
- `fourier_laguerre_eigenfunction`: unconditional all-degree radial Fourier–Laguerre
  eigenfunction identity in every dimension $d$.
- `bck_d2_degree108_witness`: degree-108 even Laguerre witness certifying a sign radius
  $r = \sqrt{(3565854 / 994973) / (2\pi)}$ in $\mathbb{R}^2$.
- `aplus_two_lt_deg108`: pure-kernel shifted-SOS certificate proving $A_+(2) < 0.755242110$.
- `aplus_two_margin_over_cohn_goncalves`: strict margin $A_+(2) + 0.00096489 < 0.756207$
  over the Cohn–Gonçalves (2019) upper bound.
- `d2_degree108_beats_degree70`: strict inequality between the exact degree-108 certified sign
  radius $\sqrt{(3565854 / 994973) / (2\pi)}$ and the exact degree-70 certified sign radius
  $\sqrt{(8914712 / 2487059) / (2\pi)}$ (from companion standalone file
  `BckD2Deg70Certificate.lean`, not imported here).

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

/-- The positive-sign Fourier uncertainty constant $A_+(d) = \inf (\mathrm{signProducts}\, d)$,
defined over continuous $L^1$ witnesses. Restricting to continuous witnesses can only increase
the infimum relative to the classical $L^1$ definition (`Aplus d ≥ A_+(d)_{classical}`), so
upper bounds proved for `Aplus d` strictly imply the corresponding classical upper bounds. -/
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

set_option maxRecDepth 200000
set_option maxHeartbeats 32000000


/-! ## The degree-108 Laguerre expansion and its shifted squares -/

/-- The mode numerators have common denominator `10^14`. The constant mode cancels
their sum at zero, and the factor `108!` clears the Laguerre denominators. -/
def d2Degree108Weights : List ℚ :=
  Coeff.scale (Nat.factorial 108 : ℚ) [
    -181556064963350, 100000000000000, 94076023251285, -24862663283363, 6841345724195,
    -911488696584, 3428246344507, 700496404642, 349859305541, 319578047480, -648036771058,
    594489122867, -194420685412, 648252244764, 610848827550, 580369813634, -146633919885,
    -216293528444, 111938991102, 49405148758, -76718105069, 73397034049, 19444645170, 5178931636,
    23518884247, -29138718098, 53614188788, 27602629372, 20609089044, -13905751588, -5959752154,
    -10029333663, 27656723058, -8757994326, 6683641232, 37891149564, 26928499369, 43402715947,
    23205069868, -12233051218, -19286998369, 748187622, 11092379591, 3986040021, -14036884182,
    8527851660, 1287363672, -2599418022, 21797796, 4345084012, -3763533085, 2829986366, -1238000134,
    -253977251, 698246846]

/-- Ascending monomial coefficients of the integer-scaled witness. -/
def d2Degree108Polynomial : List ℚ :=
  [
    0,
    -781362351425123799928249712188071566800118369375377358762655868677647966892160569040337201260262912036568113972241685820334877665532060520706843157352307104856145920000000000000000000000000,
    1217052655678794704030074091158499236639318496341062648158569963752295360436888335775314115314226596919156526305270099768951875052313792931791284229053457551421603840000000000000000000000000,
    -3584413260252887742281381442548034619167909135974770823894459599339277531663496945299866760328956187363859126966498910721492676849570939912310850338902319197763665920000000000000000000000000,
    10586550808693292635527639307598375853498233240761775068018505492517927761510469637443530015868280492642162778442790739886450104048909751570530567273752323113625845760000000000000000000000000,
    -24385645467833227677076341958155931079683443701365939334897446059442184752577312131904192184413433187026170927602953156700040722995411474575016777109058814325964144640000000000000000000000000,
    42703804121815562388861666600145846186314776528942658118956144264058845610840269143073882915562467326310312282926932189247120901901691666020103084629405156919142776832000000000000000000000000,
    -57396251787544166188225462227706185894780830752473022745846908781638901591290502681737689681673578194943144885709036388708253674469425225774648153820016118671047917568000000000000000000000000,
    60631168021405457758191086041851689235019541450015007424251886491060609074534306364601163980799055707136016563549033366859124249402813652462071972050846105880204673024000000000000000000000000,
    -51743249079659679969183074272851350842553315957360621882699695383559877518060967910981114823821587783526726861171908933224291315043758501604150445466506719667563790336000000000000000000000000,
    36633115624219889677875030963170549582111221273642619155972242513450869267938182244497125944977372714016525582413946346979105134525427990139091002605721985911013926502400000000000000000000000,
    -22026223163563501610523327520859996981047083429118726618245167868547091972493779916800878076919975094862524411888005001149116704124502393308430127243129126554779516928000000000000000000000000,
    11465887300601523687235785586157517454759839654707776785698994309738592596766735039872446451067577794988350146077318583109447794998233911646206287809602130443371544576000000000000000000000000,
    -5242538756827274071831565983472857735347919863044900240233068787882680661210122055922861509309461062392369646880303020083290397688364150053279234760766300698094809907200000000000000000000000,
    2125990196501066580530862787547540443705691884628215034860946377651522599579252123221218057562364646579726569312794303287419835193796824675270078684346430202368858521600000000000000000000000,
    -769163570709564429319652887709037032577790987574815037915004474211725093863384040002596533277189259387043178238679963974239825533143561808902592285790782638419020349440000000000000000000000,
    249100042324253987769706290490114326329424112849712383952223031562289388796466619415319745977309850811133432787099623739112240022635983881288845767133597762374273597440000000000000000000000,
    -72368914273143501721841098465058367214893376005719155237192603093856331761901599698837875486841415846223815725232639041876157351037904311578844743322081700413922344960000000000000000000000,
    18894737418606098729123876954219414258084087600245624666026206488326170999999767437905367333304075048543158357593678926473255807134006338622155493164294063948352716800000000000000000000000,
    -4442173385801899038979919607487433998522053630300077271912291410346506496386828517030362970454601253886063265275338027035837130091358346666475146146854326091508613120000000000000000000000,
    942545855223700025279205604386471253321644469687043574966998444178754406975779765153642616137373630043530649868365402150452844916198484021802663670103979774953127936000000000000000000000,
    -180952337858604774527377041555998928318101524319641097709573209817715996161005591831773970443238635266370467786348212386417016482078592672832202883684438462297014272000000000000000000000,
    31517650135180780670559542396115493464968491987001373031603178169492011915962002818080983520523719886086422022720412920197556262322086908023967614247303988209778688000000000000000000000,
    -4994223636756081736199885238685859116709312608684826370396427944049332545109033323221788273532451324362369823551580012529768798410966850329878558617582864640770048000000000000000000000,
    721919200846483480407481639147830599088124063913299024620833994988988735796170318055449798537983316525524800966390874547225754635091529883897425065764253912268800000000000000000000000,
    -95445796546017382720246248489092498737939489365225107814160922077327781993274940360889436467626728948486196494116060299365295455614772383950379189334776161983528960000000000000000000,
    11570645103431489209277635672551811162778323243280586828333830944897020957901481781927769937638985866618108734430855597285382842466388402206855332176739276538511360000000000000000000,
    -1289176186629092963081202440389523022379480302666086981386854665545854247961741993562281325207469704520373721249774857311748613398264824338089085267252070978682880000000000000000000,
    132305194248006684136518128314256424990809883031244880313494566727755638397732399857850091580381338672390631848226102524414706818703351499415080149661172514160640000000000000000000,
    -12532670050268975215646307831703765096118773927488752693905725505209320674634627535506539645420985795239373420274253401262860537433657602058658160579666279137280000000000000000000,
    1097853172742182955306226181414412863516720662146092956312636233159747749760995375532389198048718246378896100619716530933636930627159923277345438215733128462336000000000000000000,
    -89095290683837389468431357586781279431399268692780747757160903900765640140477722379219336701882484940262730888898489780741812646063191395182882331189544222720000000000000000000,
    6709645375917336964819779090210451566154754131088984723024494703395831714224877972153144989610054412513263919584499457753383026200913252534409186657093812224000000000000000000,
    -469630434571259039795583388304588175331501415640532090753556268398953124295617207633155428162819929550386707460975536849163533022125173974967025256431091712000000000000000000,
    30595626222155854096562050724394407928143586507593453509046134964338857317196002134728575014060666230107022358781237667046200123005555412684418497701216256000000000000000000,
    -1857822454747464474954964525895492244745982149254367030505242694228134299817002635872314605344319836971091644576567891539761030947174535785358171858324684800000000000000000,
    105281001671790767406836086538532541658349331907641729071333035226788316066367955486409113061293564535561053380329368279157132605519081237947904392848998400000000000000000,
    -5574714104059247289247192375229979410450499798471410011448368625828870707182133196269516156298682142707367557960774356696269357564887530698052915429376000000000000000000,
    276132099602052403301516621835636732150637894643939918373810603483033540138027567350048753363397640239769195893572649029121664360630273222431108759552000000000000000000,
    -12808519976201596922640537570936389966897792907394859460556478850971421798218860776799247277395102112128880789139328152829500673713076666987283952435200000000000000000,
    556939178774552769141631683251457401345005322319130984586732805780038439563178317624355565359332574962618889891532167641363017997842792109662273536000000000000000000,
    -22722540636657846285322593907095963551365609468621120714921284984837507612684160773611190315067736385211492496747778469001439628194347059186489098240000000000000000,
    870634251877123661318076870080757136840189141320524462098185749657508347294881391121853837269562938704950983134943852476085437069647385119319654400000000000000000,
    -31355297167570078208682937327671218721812421640420113238222309196618439982661453511082128687899034812561878061037595971167027941664331550414602240000000000000000,
    1062251083843630145855016669672528670481361505528794555343579014784735294203907975360494130387070111863102826276907729810953922540363461532057600000000000000000,
    -33877275586802249950410767290922862323561154591702337109362962181577225617792463698755392222972760724493403890493214530994103101565164968738816000000000000000,
    1017791378278627172448597220660760878287312769667724172823647566211045898972862932796191558440255711908934833031178968043235654924853145763840000000000000000,
    -28824567797331854385034882751543153861542113364811320094072765487324931869702911925254445160109366584865904644014132551520419770093770113024000000000000000,
    769993049652842327344730285051699272600212208322641855404374993517911129709818760468360822531398472237949805379701138085120178084770742272000000000000000,
    -19412392722024645506989070857012559727988914283027199569034732058575128483454720356948792434329348255621415616769543301449039184478076928000000000000000,
    462136761899472663985843701986174788756023467937317431489943326136616730345286179125022499591463835965470408635802849242852162110121574400000000000000,
    -10393819660815525390370578043004104370197463750134761363408524284482223605049928370048630750558843994282690785069273149681640691162152960000000000000,
    220948270484417161971784879071864132153192429407241135487610836354950455208795400159029564941169498856489400352322548118568170841702400000000000000,
    -4441178813648228883335239187114910645903880448298175941968492230832662540556692538390716530618342750857969123772617355307987595427840000000000000,
    84443029363516705888424585717379610231473332188487335458117759896261086972572743132485950214900363922523822093015130568164953292800000000000000,
    -1519278493563110703593754281598245091086853190920557888467619872620593148918469799564462727552292136842937903614172766506462478336000000000000,
    25873420831568748855898647708323638786186019724200111380926215359550490626649257235717246615972342027589546396411104180075233280000000000000,
    -417189033444720866263083711917619624510324016911250433923566093018689693262444208848643714644848597710964896542451527315357696000000000000,
    6370582478759332580082815057201318103228313716617060244576936084278675701863113029109866406256251941680361109136310139879424000000000000,
    -92147236834432499509609660231008645712037819557335893976654936646372208854072015277594669111356158583014226715857850990592000000000000,
    1262749283935653299161738054792979158188546625187502599271620085770027199302680628971513863757671682419324129324130369536000000000000,
    -16396203678416426316984869467644527928603669857789836039910638322580484699531686318109247926411043761215164505011100057600000000000,
    201746241411836435173637813226444575032333621814345188293877359152075831269408503250074141295527897895733245001701785600000000000,
    -2352517845919508506917065492245444563247857882340174608362943871296334190033692552347740530814249738055361255125811200000000000,
    25997979590795776518934616400334679125470345060204123033046486576785143751433523858803759567404737861070507894374400000000000,
    -272284910949009844833170468345365120495565906910058677219939271045623476252851217721953266037502127523494845480960000000000,
    2702507111311720298888375950649278126254632128762948198904746561978866889857074190739429765809386153191963361280000000000,
    -25417618294025015010886515754682122980917039736643557711689767471584133533379361501117961694644460833346682880000000000,
    226504058114854012229094675222323825226450043726865571993630744501224364055299969410336535237813268402667520000000000,
    -1912145702389964805983152238739434706468868777575638452894838535508727814118726800358502556296813362544640000000000,
    15289110557899325281759966613112314467658965487249691608980755744714551239834043157668929554651801452544000000000,
    -115758512068908946275924921992197371723322218274672204309160481831093137583508859992398476761116966912000000000,
    829671701392926702974990989979875803320364933692794153939220157582613892437854497833660737034125312000000000,
    -5627224724266581015055272520280002787420140240120167506500960019470714833483104575868046120321024000000000,
    36103270571104024655379237392454290064326305561998957099174384148689012321022823748364306219008000000000,
    -219012585804298929426171852561945582603565208810820334627936825081864878454090435762808401428480000000,
    1255574439866166579614077127288771963149388237423226535287214419504848662159588007239892336640000000,
    -6798611826896539285050802083886169517469820064149309657719342847661083907374980864294256640000000,
    34747756239822227071529969281068097717964601405897265615617067309245898370221427612712960000000,
    -167515449003247002906008738384894741368305602630702313947640646809295176925781101117440000000,
    761137578264562880640619979450813566787264207152693502032336771949825163458792914944000000,
    -3256664051319902500912679199087405127909769352310029318451042361659459731657326592000000,
    13108851735012244428779187807326217821439938573344157477039077269932238913929216000000,
    -49587656992203908721718696931977355327265609087819487860937746580353715273728000000,
    176069955873073222817123917178200437658174607308562399035362797955534028800000000,
    -586043213091298754722056777086825312549968227953794947015109178129173708800000,
    1825890068066473763965704355103859151745803038534897573120761427591168000000,
    -5316406468264420512298951064332616563451770426351715169310935613440000000,
    14440394589050626113204672000881199243967844538576052027354457702400000,
    -36516212139960628597199370687080716519680264713349941280728678400000,
    85775422220643315772490547258122618039981941450497666890465280000,
    -186687441382750245075837697565503716277527251391361886453760000,
    375410876603537341381165105676061631355961556336556359680000,
    -695244088791664278063929162989665671881272365022412800000,
    1181432600877798247270378298492807387729432449966080000,
    -1834371682567026758760424279511055511889732173824000,
    2589696633122904957979639694575077244959895296000,
    -3305308293564474208512242474869337309332224000, 3788295579298390884801429204336239211456000,
    -3867516294927215224563821523222800640000, 3482585908417642175269703877458586240,
    -2732409405485871325918561856194560, 1839122106549554601398815027200,
    -1040460527925921677587084800, 481103950959359797655880, -174583221282492034320,
    46619403550515972, -8144351211744, 698246846]

theorem d2Degree108Expansion : expansion 2 d2Degree108Weights = d2Degree108Polynomial := by
  decide +kernel

/-- First square in the shifted certificate, scaled by `1 / 10^31`.
Informal note (not formalized below) on why the decimal denominator `10^31` is minimal:
let `Q(x) = P(T + x)` and `c = 698246846` be its leading coefficient. On the coarser
`10⁻³⁰` grid, the leading residual is at least `c - (⌊10³⁰ √c⌋ / 10³⁰)² > 3 / 10²⁶`,
whereas at `x = 237` coefficientwise nonnegativity bounds it above by
`Q(237) / 237¹⁰⁸ < 3 / 10²⁶`. -/
def d2Degree108A : List ℚ :=
  Coeff.scale (1 / 10 ^ 31) [
    -760960598817766807488533596824757884981808456389177474192940097385094265534182448325679397677426552961296192880604201921,
    -1062860911360037619113918556539094279438122047136295002858405802842693536908174864232380792529279980398867143906218088530150829,
    9525135135633157189574434020027889179626340390991676267990255603009541576847575101400682729429344308578571645431286895863951761,
    -25968751911073875866225204995097953202729401760510037295521795022020839264161756857988583931984037941413853669176500783372539089,
    33563730113975679714925235776838013989010468094753843261581450140081080317053361737057982457272598957146141690713107151833997876,
    -24483257614045794579148843663128426510272973018515434344888624292267447869835444457640484048989012568695530661714787955153233453,
    10770821028303663049147632247069800850834413119843828711881778160341159631647830802525258890028762402605578793920203708893949888,
    -2740233139581474793090341182794424089624700498641819135626805651747155328547140732425997840578734898101643916380907009774854423,
    226405865727462744441705125515442353789902138668006717021946116657643846910135685283496142232485810844917030174193371520579677,
    114606064837731926491230023304813713266974218750297820711495244417834528345246878356900842772507476796781865886922232138241545,
    -57264776717816936633032860659240358343409883691688950785978746675442121846804448527009252057957510610745186272553558195172687,
    14740501563483013652564204273009109926630462148821544190672757275894246665765156669639844036704685521551344593969119043052955,
    -2671196358059946709828532784321302545355908158239132323035431807138397277071851758184593371709344037250841036480266020616172,
    372382389665640125791945775401671608412565515551252325273069005227244953687435650287247189752679894655400940225739195968298,
    -41665218924122941432205447987462261922079618526458518757088411687834410270895802018595938879955091896192322791688850434976,
    3838720825470206484251117597610830728178883157944933073280417872204098005163337042062143286858877037201673657257395454775,
    -296402685104344326223916399102237360109657176254329683644500762840701561909952005053978431942532508794298343645017930659,
    19433467932389370803896181479726949736572142494133313379973051462985101175916772582271358606791778967606158548047758607,
    -1093031367525196683811819430767241478927804393627800314040783346240513274948700149230788458353900933028739400823783053,
    53175257286670445517094444216192300300174946254478769151977621347396638812517077912824764754825803771651020733436838,
    -2252843223290774966307959683857823277811627752334169492166319881203867746209397383176500468951073367913805964552161,
    83591647776519858866619282176690834826657956704840357204933569992120141880166595363509110686424987100584841316089,
    -2729526087167620868089567140441161699056973907661437610257812300536769305484685563280067708067351693332916705752,
    78753805318580182507582235404398861462673733958750379924679627967827149896695516698193597285553569848342675410,
    -2014742045419281384438401612864186315054281238017901975741337030074641485039779662523427997143490047275036645,
    45836160311663589429389689586955854398168538576369748627696992632341704425789664559724075852976387648207520,
    -929644282119764239855390601224958481750209637353625789728522669664667073073838571730271468081165565796056,
    16844061044539996539845361383187023189176507688794229973593087222717019290342091508017432727213648103886,
    -273110470998808100493074880877528774509333816299480922782522561210003466973149209258147166267326238074,
    3968089989782101690353471066785450590911281645179620566345266516482974705097217173108201962295400132,
    -51715926892536053433112445839956144333523700315447468767282270064128202565907593511605876868986888,
    605031031600671727765908176402513557044164902237126014687701139308417526569226324357722214530474,
    -6356491380469686897708792082942216181101400656040198424083966984738534418572379999094218167201,
    59976931957927325099277687111499690639453531245710309902799255595290459016162016271652922307,
    -508135922365670100959265372615472537573380003837490464174740682905987529128348774586621335,
    3863329219203374388816404530573126587394110438736719517095244368529846178565249961560360,
    -26334995234467306301834592281224476901507103776667201239749475657472981088321360853331,
    160742747651881624150026984206509364233826032556666590554038129630243572011128711092,
    -877019245513282477813371348383480553181286444153019172426075395782459596094121522,
    4267884043891205174950872925738616822630398825080562076216950042163528133255148,
    -18473585059201506676637829983618247459843930985149215495450477357706454345551,
    70885588117753174826461487909986475351877337376422658112028053023298430015,
    -240125163303084652156493105469685664410737694044228253095871881799488664,
    714491579640764374702430994571313954080804304617932239865721243733676,
    -1855881451287121351615597897390946745501216224563711629902311347874,
    4176250905600291246325179392869603049058636319822398125859672932,
    -8064616010637807897854485642968731651489078233643915824177686,
    13204763454978008243857416612588142119692390209058010531559,
    -18051104103819373018159631537832989618766741659805986875,
    20182789570698005190279623563779419393041718500153240,
    -17941424028557329026535546615285209223963090850221,
    12167293405928795080855082332994911576422434427, -5896160604470935926223056905501229329772120,
    1812053173820856901593854431530774027400, -264243608437365992612224301195440379]

/-- Second square, multiplied by the shifted variable in the certificate. -/
def d2Degree108B : List ℚ :=
  Coeff.scale (1 / 10 ^ 31) [
    -146183868481961371174955838104513784042189680313714966506089477674807900142876778923314351928282497495334799521347875663008861,
    3886928050907195187881986690984182918975725887301175112653299165327809207031761410178686739085276500001636050509321670101107452,
    -17570025570228689504001419129150286379101470227604371390275776809707294510562970870570337889912174399548110465775295100358956622,
    31954025799270066355210040520770391853426296937626891793842635687277217206723337538121170374324358514339476262531433959833894191,
    -30602476758281394758403494369678630058618361862918087026947880257319252484258026767720075500069284779089940484141789009773026805,
    17285422782741882324972680922792844620857252369607749132904947882818820548228999025953048238528136676236525630184095518245803989,
    -5876349288071071883522109674093777898602818882680135534003513794776850638090231055676932443367841581105251381712172284164145044,
    1019386222762595246925681719959860753136195738173994678329941813003271553937966809664267349626177390352718065783594319668751226,
    58623718398162734083525340099572569897136677551791254492346541925053175229873149643414770157368504249898915173849291796472316,
    -92244852787287155967531466130703412272003688771650245438211937175596623466115307736601588555941581091313861714917151890277332,
    30644241467861962126151865935205198729164078064269156981505587742196349955425066272634306349866980094754617746441817558414196,
    -6508777750232216594804216164336035747969215475975899181040418553566246943438249727794307567625529498331523601081508579631128,
    1027283591658679886759842090506678123403880774593701394242814772202563345438167414773801241844389359943013434257740453412477,
    -127795326279479083173984393712336484821117841763955301141779614479403381238381354124788351870934715790126213238950679252372,
    12941664717958409881837966538386121358043467140533173558047094367503134169518446854677809612441620537558835927282903386047,
    -1089514410213486938375948022131209274450149584744509177079344435731978559518798703608278576269946346563982723685367925811,
    77409340217948276053549617585697355435236576916630480732413459778342749588442426661215421937594262734741988211137866902,
    -4695414747523375725679952616116045704793850192994261814139024810076652333551659618696994294166976924203338755553833621,
    245385916644462503214181104109801816261808150833638256108872713586856948722676475746927699245260875655799672419761479,
    -11131739059961069471499854567182492266532555956822867179201670038022583206374958358854462294688003122960365145149382,
    441069637938452179154530849705516415155083565280759265478363993008665064685692696486482003335093398824968592995716,
    -15344252742116778905498205303661584918068733655298253726553454061962712493022943727917055915305740879984051632690,
    470756104361263045836959326391229595782319678411147956955171990750346377710085687916378639182387681016734037364,
    -12784618567273920338183983773678151752146838987278368964278752169700685139445471691875432281854807542101355152,
    308323976846816607411547519037268612491259083881501572081287607642376848472398350247287986986252648574705843,
    -6621084132952417096687560902345273198396099209503045660280341583668045249834219770684181964270973982865421,
    126893826953708956547101520939302325453356749745017034702615339602450431717977192674214934696140427035506,
    -2174501267451324698245588099702252278724967910736630166547564486381388675979938613664144072962412342318,
    33369456638771181204136903358087827933755905143120493175993881131272149479296677482806307527704499161,
    -459119022931711078306158823384966717144746098141271822535131536090636464729861109468863684467170921,
    5668453922531526735993357838719929286182177217830085954334168380425167018374109401550176633545149,
    -62835788448261218981908764016943495306708258630960175065479027908259021948097418767697986245523,
    625542141242231314452734552812689997593018532110965923622557182510918450998867442046849574240,
    -5592151424419381747027249721450038378873964857766768022613566863743161263240223838560234652,
    44874203920558850908817775902030287742453995049734657338386016126870877254602512136278986,
    -322984302347577632001261640014556911608480707435674614392146799981102512477998476364477,
    2082769358808804759131464216011142025204063620250320928243559020469800212742861972861,
    -12014485547802653164663893266033178001440241074942221586077210380645588104408563346,
    61873104216702848220132710047906728158709493343285877475058905312414586356466538,
    -283746710279143585533677803731127782095063305083240514123056961132759026635747,
    1155114353218217858152498249768473075251078067545763045033479736199228676533,
    -4158159817085422895259752571557292117497614039812569444864380162294744289,
    13173262891431404502315768279374746575581442933918891513669848052502358,
    -36514178876663847921406187933184634998815244292942077133382784501527,
    87915414978719479517081621539172825567707621618062487954639930793,
    -182213740448792641431987952304349082228968302805710769515682638,
    321393490020558189524103106913131096880225466011370259011340,
    -475332329616301390413224235489663511882537217284130109989,
    577954826237248951693380674949840800423890091972012095,
    -562164081647537711186742262696033507823151043116603,
    420273682761242919772375191288413247821074841342,
    -226576388408873037309882017453645095244211738, 78358694536621925452253954261615363464817,
    -13047529204177616807669353203961331139]

theorem d2Degree108Residual :
    (residual (3565854 / 994973) d2Degree108Polynomial d2Degree108A d2Degree108B).all
      (fun a => decide (0 ≤ a)) = true := by decide +kernel

/-- Tail nonnegativity of the degree-108 witness polynomial for `u ≥ 3565854 / 994973`. -/
theorem d2Degree108Tail (u : ℝ) (hu : (3565854 / 994973 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree108Polynomial u := by
  apply sos_tail (3565854 / 994973) _ d2Degree108A d2Degree108B d2Degree108Residual
  norm_num at *
  exact hu

/-- Certified degree-108 radial Fourier eigenfunction witness in dimension 2. -/
theorem bck_d2_degree108_witness :
    IsBCKWitness 2 (Real.sqrt ((3565854 / 994973 : ℝ) / (2 * Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree108Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree108Weights _ d2Degree108Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree108Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree108Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((4 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree108Polynomial 4 by decide +kernel)
  · exact d2Degree108Tail

/-- Strict numerical upper bound on the degree-108 certified sign radius. -/
theorem d2_degree108_radius_lt :
    Real.sqrt ((3565854 / 994973 : ℝ) / (2 * Real.pi)) < 0.755242110 := by
  apply (Real.sqrt_lt' (by norm_num)).2
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [Real.pi_gt_d20]

/-- Headline degree-108 upper bound on the 2D positive-sign uncertainty constant:
`A_+(2) < 0.755242110`. -/
theorem aplus_two_lt_deg108 : Aplus 2 < 0.755242110 :=
  lt_of_le_of_lt bck_d2_degree108_witness.bound d2_degree108_radius_lt

/-- Six-decimal rounding of the degree-108 bound: `A_+(2) < 0.755243`. -/
theorem aplus_two_lt_755243 : Aplus 2 < 0.755243 :=
  aplus_two_lt_deg108.trans (by norm_num)

/-- Strict improvement over the Cohn–Gonçalves (2019, Table 1) upper bound `0.756207` for `A_+(2)`. -/
theorem aplus_two_lt_cohn_goncalves : Aplus 2 < 0.756207 :=
  aplus_two_lt_755243.trans (by norm_num)

/-- Certified margin of more than `0.00096489` below the Cohn–Gonçalves (2019, Table 1) bound `0.756207`. -/
theorem aplus_two_margin_over_cohn_goncalves : Aplus 2 + 0.00096489 < 0.756207 := by
  linarith only [aplus_two_lt_deg108]

/-- Strict inequality between the exact degree-108 certified sign radius
`√((3565854 / 994973) / (2π))` and the exact degree-70 certified sign radius
`√((8914712 / 2487059) / (2π))` (from companion standalone file
`BckD2Deg70Certificate.lean`, not imported here). -/
theorem d2_degree108_beats_degree70 :
    Real.sqrt ((3565854 / 994973 : ℝ) / (2 * Real.pi)) <
      Real.sqrt ((8914712 / 2487059 : ℝ) / (2 * Real.pi)) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  exact div_lt_div_of_pos_right (by norm_num) (by positivity)

end FourierPacking
