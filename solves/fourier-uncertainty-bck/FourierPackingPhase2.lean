import Mathlib

/-!
# Lattice packing bounds and radial Fourier sign uncertainty

Headline theorems:
- `cohn_elkies_1d_poisson_lp_bound`: unconditional 1D Cohn–Elkies linear programming bound
  (Poisson summation proved for Schwartz functions).
- `cohn_elkies_linear_image_bound`: $d$-dimensional Cohn–Elkies LP bound for explicit
  linear-image lattices and their true duals (taking Poisson summation `hs` as an explicit
  hypothesis; likewise for `cohn_elkies_lattice_lp_bound` and `cohn_elkies_zlattice_bound`).
- `fourier_laguerre_eigenfunction`: unconditional all-degree radial Fourier–Laguerre
  eigenfunction identity in every dimension $d$.
- `aplus_two_lt` and `aplus_two_lt_cohn_goncalves`: pure-kernel degree-40 shifted-SOS
  certificate proving $A_+(2) < 0.755551066 < 0.756207$.

Conventions: Mathlib's `𝓕` uses the self-dual Fourier convention
$\hat f(\xi) = \int f(x) e^{-2\pi i \langle x,\xi\rangle}\,dx$. The distance parameter $r$
in the packing inequalities is the minimum center separation, and the BCK polynomial variable
is $u = 2\pi\|x\|^2$.

References:
- H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003).
- J. Bourgain, L. Clozel, and J.-P. Kahane, *Principe d'Heisenberg et fonctions positives*,
  Ann. Inst. Fourier 60 (2010).
- H. Cohn and F. Gonçalves, *An optimal uncertainty principle in twelve dimensions via
  modular forms*, Invent. Math. 217 (2019), 799–831.
-/

set_option relaxedAutoImplicit false

open scoped BigOperators FourierTransform RealInnerProductSpace SchwartzMap
open Complex Real MeasureTheory Filter Topology Asymptotics

noncomputable section

namespace FourierPacking

/-- $d$-dimensional real Euclidean space. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Real part of the self-dual Fourier transform `𝓕` of a real-valued function; the LP
inequality depends only on real parts. -/
noncomputable def realFourier {d : ℕ} (f : Space d → ℝ) (w : Space d) : ℝ :=
  (𝓕 (fun x => (f x : ℂ)) w).re

/-- Only the signs of the summands and their sums enter the LP argument. -/
private theorem poisson_ratio {I J : Type*} [Zero I] [Zero J]
    {p : I → ℝ} {q : J → ℝ} {D : ℝ} (hD : 0 < D)
    (hp : Summable p) (hq : Summable q)
    (hs : (∑' i, p i) = (∑' j, q j) / D)
    (ht : ∀ i, i ≠ 0 → p i ≤ 0) (hn : ∀ j, 0 ≤ q j) (hz : 0 < p 0) :
    q 0 / p 0 ≤ D := by
  have hl := hp.neg.le_tsum 0 (fun i hi => neg_nonneg.mpr (ht i hi))
  have hu := hq.le_tsum 0 (fun j _ => hn j)
  rw [tsum_neg] at hl
  apply (div_le_iff₀ hz).2
  have he := (eq_div_iff hD.ne').mp hs
  nlinarith [mul_le_mul_of_nonneg_right (show (∑' i, p i) ≤ p 0 by linarith) hD.le]

/-- The two subgroups enter through the assumed, absolutely convergent Poisson formula. -/
theorem cohn_elkies_lattice_lp_bound {d : ℕ} (L Ldual : AddSubgroup (Space d))
    (f : Space d → ℝ) {D r : ℝ} (hD : 0 < D)
    (hmin : ∀ v : L, v ≠ 0 → r ≤ ‖(v : Space d)‖)
    (ht : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (hn : ∀ x, 0 ≤ realFourier f x)
    (hz : 0 < f 0)
    (hp : Summable fun v : L => f v) (hq : Summable fun w : Ldual => realFourier f w)
    (hs : (∑' v : L, f v) = (∑' w : Ldual, realFourier f w) / D) :
    realFourier f 0 / f 0 ≤ D :=
  poisson_ratio (I := L) (J := Ldual) (p := fun v => f v) (q := fun w => realFourier f w) hD hp hq hs (fun v hv => ht v (hmin v hv)) (fun w => hn w) hz

/-- Specialization to Mathlib's covolume of a full discrete integer submodule.
Here `Ldual` is an arbitrary `AddSubgroup` entering via the assumed Poisson identity `hs`;
see `cohn_elkies_linear_image_bound` for the version using the explicit dual lattice
`dualImageLattice A`. -/
theorem cohn_elkies_zlattice_bound {d : ℕ} (L : Submodule ℤ (Space d))
    [DiscreteTopology L] [IsZLattice ℝ L] (Ldual : AddSubgroup (Space d))
    (f : Space d → ℝ) {r : ℝ} (hmin : ∀ v : L, v ≠ 0 → r ≤ ‖(v : Space d)‖)
    (ht : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (hn : ∀ w, 0 ≤ realFourier f w) (hz : 0 < f 0)
    (hp : Summable fun v : L => f v) (hq : Summable fun w : Ldual => realFourier f w)
    (hs : (∑' v : L, f v) = (∑' w : Ldual, realFourier f w) / ZLattice.covolume L) :
    realFourier f 0 / f 0 ≤ ZLattice.covolume L :=
  cohn_elkies_lattice_lp_bound L.toAddSubgroup Ldual f (ZLattice.covolume_pos L volume)
    hmin ht hn hz hp hq hs

/-- Cohn–Elkies bound on the center density `δ = (r / 2)^d / D` (the sphere packing
density `Δ` multiplies both sides by `vol(B_1^d)`), assuming Poisson summation `hs`. -/
theorem cohn_elkies_packing_density_bound {d : ℕ} (L Ldual : AddSubgroup (Space d))
    (f : Space d → ℝ) {D r : ℝ} (hD : 0 < D) (hr : 0 < r)
    (hmin : ∀ v : L, v ≠ 0 → r ≤ ‖(v : Space d)‖)
    (ht : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (hn : ∀ x, 0 ≤ realFourier f x)
    (hz : 0 < f 0) (hF : 0 < realFourier f 0)
    (hp : Summable fun v : L => f v) (hq : Summable fun w : Ldual => realFourier f w)
    (hs : (∑' v : L, f v) = (∑' w : Ldual, realFourier f w) / D) :
    (r / 2) ^ d / D ≤ (r / 2) ^ d * (f 0 / realFourier f 0) := by
  have h := cohn_elkies_lattice_lp_bound L Ldual f hD hmin ht hn hz hp hq hs
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_div_iff₀ hF).2
  rw [inv_mul_eq_div]
  exact (div_le_iff₀ hD).2 (by linarith [(div_le_iff₀ hz).1 h])

/-- Coordinate image of the integer lattice, in the Euclidean norm. -/
def integerEmbedding (d : ℕ) : (Fin d → ℤ) →+ Space d where
  toFun z := WithLp.toLp 2 fun i => (z i : ℝ)
  map_zero' := by ext i; exact Int.cast_zero
  map_add' x y := by ext i; exact Int.cast_add (x i) (y i)

noncomputable def imageLattice {d : ℕ} (A : Space d →ₗ[ℝ] Space d) : AddSubgroup (Space d) :=
  (A.toAddMonoidHom.comp (integerEmbedding d)).range

/-- In orthonormal coordinates the adjoint of the inverse is the inverse transpose. -/
noncomputable def dualImageLattice {d : ℕ} (A : Space d ≃ₗ[ℝ] Space d) : AddSubgroup (Space d) :=
  imageLattice (LinearMap.adjoint (A.symm : Space d →ₗ[ℝ] Space d))

/-- The measure-theoretic covolume of the linear image of the integer lattice. -/
theorem imageLattice_covolume {d : ℕ} (A : Space d ≃ₗ[ℝ] Space d) :
    ZLattice.covolume (imageLattice A.toLinearMap).toIntSubmodule =
      |LinearMap.det A.toLinearMap| := by
  classical
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let b := o.toBasis
  let c := b.map A
  let L := Submodule.span ℤ (Set.range c)
  have coord (x : Space d) (i : Fin d) : c.repr x i = A.symm x i := by
    change o.toBasis.repr (A.symm x) i = _
    rw [OrthonormalBasis.coe_toBasis_repr_apply]; rfl
  have image_eq : (imageLattice A.toLinearMap).toIntSubmodule = L := by
    ext x
    change (∃ z, A (integerEmbedding d z) = x) ↔ x ∈ Submodule.span ℤ (Set.range c)
    rw [c.mem_span_iff_repr_mem ℤ]
    constructor
    · rintro ⟨z, rfl⟩ i
      refine ⟨z i, ?_⟩
      rw [coord, A.symm_apply_apply]; rfl
    · intro hx
      choose z hz using hx
      refine ⟨z, A.symm.injective ?_⟩
      rw [A.symm_apply_apply]
      ext i
      exact (hz i).trans (coord x i)
  have vol : volume.real (ZSpan.fundamentalDomain b) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped b volume)]
    change (volume (parallelepiped o)).toReal = 1
    rw [o.volume_parallelepiped, ENNReal.toReal_one]
  have basis_eq : ((↑) : L → Space d) ∘ (c.restrictScalars ℤ) = A.toLinearMap ∘ b := by
    funext i
    exact c.restrictScalars_apply ℤ i
  rw [image_eq, ZLattice.covolume_eq_det_mul_measureReal L volume (c.restrictScalars ℤ) b,
    basis_eq, b.det_comp, b.det_self, mul_one, vol, mul_one]

/-- The inverse transpose image consists exactly of the vectors with integral
pairing against the primal lattice. -/
theorem mem_dualImageLattice_iff {d : ℕ} (A : Space d ≃ₗ[ℝ] Space d) (w : Space d) :
    w ∈ dualImageLattice A ↔ ∀ v ∈ imageLattice A.toLinearMap, ∃ n : ℤ, ⟪v,w⟫ = (n : ℝ) := by
  classical
  change (∃ z, LinearMap.adjoint A.symm.toLinearMap (integerEmbedding d z) = w) ↔ _
  constructor
  · rintro ⟨z, rfl⟩ v ⟨y, rfl⟩
    refine ⟨∑ i, z i * y i, ?_⟩
    change ⟪A (integerEmbedding d y), LinearMap.adjoint A.symm.toLinearMap (integerEmbedding d z)⟫ = _
    rw [LinearMap.adjoint_inner_right]
    change ⟪A.symm (A (integerEmbedding d y)), integerEmbedding d z⟫ = _
    rw [A.symm_apply_apply]
    change (∑ i, (z i : ℝ) * (y i : ℝ)) = _
    push_cast; rfl
  · intro h
    let v := LinearMap.adjoint A.toLinearMap w
    have hc (i : Fin d) : ∃ n : ℤ, v i = (n : ℝ) := by
      have hsingle : integerEmbedding d (Pi.single i (1 : ℤ)) = EuclideanSpace.single i 1 := by
        ext j
        change (((Pi.single i (1 : ℤ) : Fin d → ℤ) j : ℤ) : ℝ) = (Pi.single i (1 : ℝ) : Fin d → ℝ) j
        by_cases hj : j = i <;> simp [hj]
      obtain ⟨n, hn⟩ := h (A (integerEmbedding d (Pi.single i 1))) ⟨Pi.single i 1, rfl⟩
      refine ⟨n, ?_⟩
      rw [hsingle] at hn
      change ⟪A.toLinearMap (EuclideanSpace.single i 1), w⟫ = _ at hn
      rw [← LinearMap.adjoint_inner_right, EuclideanSpace.inner_single_left] at hn
      simpa [v] using hn
    choose z hz using hc
    have eqv : integerEmbedding d z = v := by ext i; exact (hz i).symm
    refine ⟨z, ext_inner_left ℝ fun x => ?_⟩
    rw [LinearMap.adjoint_inner_right, eqv]
    change ⟪A.symm x, LinearMap.adjoint A.toLinearMap w⟫ = ⟪x,w⟫
    rw [LinearMap.adjoint_inner_right]
    change ⟪A (A.symm x), w⟫ = _
    rw [A.apply_symm_apply]

theorem cohn_elkies_linear_image_bound {d : ℕ} (A : Space d ≃ₗ[ℝ] Space d)
    (f : Space d → ℝ) {r : ℝ}
    (hmin : ∀ v : imageLattice A.toLinearMap, v ≠ 0 → r ≤ ‖(v : Space d)‖)
    (ht : ∀ x, r ≤ ‖x‖ → f x ≤ 0) (hn : ∀ x, 0 ≤ realFourier f x) (hz : 0 < f 0)
    (hp : Summable fun v : imageLattice A.toLinearMap => f v)
    (hq : Summable fun w : dualImageLattice A => realFourier f w)
    (hs : (∑' v : imageLattice A.toLinearMap, f v) =
      (∑' w : dualImageLattice A, realFourier f w) / |LinearMap.det A.toLinearMap|) :
    realFourier f 0 / f 0 ≤ |LinearMap.det A.toLinearMap| :=
  cohn_elkies_lattice_lp_bound _ _ f (abs_pos.mpr A.isUnit_det'.ne_zero) hmin ht hn hz hp hq hs

/-- Scaling identity for the 1D Fourier transform under dilation by `a > 0`. -/
theorem fourier_dilate (f : ℝ → ℂ) {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x => f (a * x)) w = (a⁻¹ : ℝ) • 𝓕 f (w / a) := by
  simp only [Real.fourier_real_eq]
  let g := fun x : ℝ => Real.fourierChar (-(x * (w / a))) • f x
  calc
    _ = ∫ x : ℝ, g (a * x) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [g]
      rw [show a * x * (w / a) = x * w by field_simp]
    _ = _ := by simpa only [abs_of_pos (inv_pos.mpr ha)] using Measure.integral_comp_mul_left g a

private noncomputable def dilate (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')) f

private lemma dilate_apply (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    dilate f ha x = f (a * x) := by change f (x * a) = _; rw [mul_comm]

private lemma schwartz_samples (f : 𝓢(ℝ, ℂ)) : Summable fun n : ℤ => f n :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

/-- Scaled Poisson summation at the origin for every positive spacing. -/
theorem scaled_poisson_1d (f : 𝓢(ℝ, ℂ)) {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, f (a * n)) = (a⁻¹ : ℝ) • ∑' n : ℤ, 𝓕 (f : ℝ → ℂ) ((n : ℝ) / a) := by
  let g := dilate f ha
  have h := g.tsum_eq_tsum_fourier 0
  have hcoe : (g : ℝ → ℂ) = fun x => f (a * x) := funext (dilate_apply f ha)
  calc
    _ = ∑' n : ℤ, g (0+(n : ℝ)) := by simp [g, dilate_apply]
    _ = _ := h
    _ = ∑' n : ℤ, (a⁻¹ : ℝ) • 𝓕 (f : ℝ → ℂ) ((n : ℝ)/a) := by
      apply tsum_congr
      intro n
      simp [SchwartzMap.fourier_coe, hcoe, fourier_dilate _ ha]
    _ = _ := tsum_const_smul'' _

/-- Real parts suffice, since Poisson summation also holds after taking real parts. -/
theorem cohn_elkies_1d_poisson_lp_bound (f : 𝓢(ℝ, ℂ)) {a r : ℝ} (ha : 0 < a)
    (hmin : r ≤ a) (ht : ∀ x : ℝ, r ≤ |x| → (f x).re ≤ 0)
    (hn : ∀ w : ℝ, 0 ≤ (𝓕 (f : ℝ → ℂ) w).re) (hz : 0 < (f 0).re) :
    (𝓕 (f : ℝ → ℂ) 0).re / (f 0).re ≤ a := by
  have hp : Summable fun n : ℤ => f (a * n) := by
    simpa only [dilate_apply] using schwartz_samples (dilate f ha)
  have hq : Summable fun n : ℤ => 𝓕 (f : ℝ → ℂ) ((n : ℝ) / a) := by
    simpa only [dilate_apply, SchwartzMap.fourier_coe, div_eq_inv_mul] using
      schwartz_samples (dilate (𝓕 f) (inv_pos.mpr ha))
  have he := congrArg Complex.re (scaled_poisson_1d f ha)
  rw [Complex.re_tsum hp, Complex.real_smul, Complex.re_ofReal_mul, Complex.re_tsum hq,
    inv_mul_eq_div] at he
  have h := poisson_ratio ha (Complex.hasSum_re hp.hasSum).summable
    (Complex.hasSum_re hq.hasSum).summable he (fun n hn' => ht _ (by
      rw [abs_mul, abs_of_pos ha]
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
      exact hmin.trans (by simpa using mul_le_mul_of_nonneg_left h1 ha.le))) (fun n => hn _) (by simpa using hz)
  simpa using h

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

/-- The differential raising recurrence
`(k+1)L_{k+1} = (k+α+1-u)L_k + u L'_k`. -/
def lag (α : K) : ℕ → List K
  | 0 => [1]
  | k + 1 =>
    let p := lag α k
    scale (1 / ((k : K) + 1)) (add (weighted ((k : K) + α + 1) p) (0 :: scale (-1) p))

end Coeff

/-- Standard generalized Laguerre polynomial $L_k^{(\alpha)}(u)$, defined via the
recurrence in `Coeff.lag` with normalization $L_k^{(\alpha)}(0) = \binom{k+\alpha}{k}$. -/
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

/-- Radial Gaussian-weighted polynomial $x \mapsto p(2\pi\|x\|^2)\,e^{-\pi\|x\|^2}$. -/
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

/-- Admissible geometric-mean sign radii $\sqrt{rs}$ for the Cohn–Gonçalves / BCK
positive-sign uncertainty constant `Aplus d`. Allowing any valid tail radii $r, s$ (not only
minimal ones) leaves the infimum unchanged. -/
def signProducts (d : ℕ) : Set ℝ := {v | ∃ (f g : Space d → ℝ) (r s : ℝ),
  0 ≤ r ∧ 0 ≤ s ∧ v = Real.sqrt (r*s) ∧ Continuous f ∧ Integrable f ∧
  Continuous g ∧ Integrable g ∧ (∀ x, f (-x) = f x) ∧ (∃ x, f x ≠ 0) ∧
  (∀ w, 𝓕 (fun x => (f x : ℂ)) w = (g w : ℂ)) ∧ f 0 ≤ 0 ∧ g 0 ≤ 0 ∧
  (∀ x, r ≤ ‖x‖ → 0 ≤ f x) ∧ (∀ x, s ≤ ‖x‖ → 0 ≤ g x)}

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

/-- A list `c` of length `m + 1` encodes an even-index Laguerre expansion of degree at most
`2m`, producing a `+1` Fourier eigenfunction BCK witness at radius `√(T / (2π))`. -/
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

/-- Shifted-SOS residual $p(T + t) - A(t)^2 - t\,B(t)^2$: when its coefficients in $t$ are
all nonnegative, $p(u) \ge 0$ for all $u \ge T$. -/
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

private def d2Degree4Weights : List ℚ :=
  [-48, 24, 24]

def d2Degree4Polynomial : List ℚ :=
  [0, -144, 84, -16, 1]

private theorem d2Degree4Expansion : expansion 2 d2Degree4Weights = d2Degree4Polynomial := by
  decide +kernel

theorem d2Degree4Factor (u : ℝ) :
    Coeff.value d2Degree4Polynomial u = u * (u - 4) *
      (u - 6)^2 := by
  norm_num [d2Degree4Polynomial, Coeff.value, Coeff.liftQ, Coeff.eval]; ring

theorem d2Degree4Tail (u : ℝ) (hu : (4 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree4Polynomial u := by
  rw [d2Degree4Factor]
  have hx : 0 ≤ u := by linarith
  have ht := sub_nonneg.mpr hu
  positivity

/-- Sanity/regression witness matching (not improving) the classical BCK quadratic radius
`√((d + 2) / (2π))` for `d = 2`. -/
theorem bck_d2_degree4_witness :
    IsBCKWitness 2 (Real.sqrt ((4 : ℝ)/(2*Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree4Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree4Weights _ d2Degree4Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree4Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree4Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((50 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree4Polynomial 50 by decide +kernel)
  · exact d2Degree4Tail

private def d2Degree6Weights : List ℚ :=
  [-37050 / 7, 22548 / 7, 9462 / 7, 720]

def d2Degree6Polynomial : List ℚ :=
  [0, -113184 / 7, 77460 / 7, -23108 / 7, 14177 / 28, -36, 1]

private theorem d2Degree6Expansion : expansion 2 d2Degree6Weights = d2Degree6Polynomial := by
  decide +kernel

theorem d2Degree6Factor (u : ℝ) :
    Coeff.value d2Degree6Polynomial u = u * (u - 9 / 2) *
      ((u - 4)^2 * ((u - 4 + (-31 / 4))^2 + 2521 / 112) + 1024) := by
  norm_num [d2Degree6Polynomial, Coeff.value, Coeff.liftQ, Coeff.eval]; ring

theorem d2Degree6Tail (u : ℝ) (hu : (9 / 2 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree6Polynomial u := by
  rw [d2Degree6Factor]
  have hx : 0 ≤ u := by linarith
  have ht := sub_nonneg.mpr hu
  positivity

/-- Sanity/regression witness (weaker than the classical BCK quadratic radius `√(4 / (2π))`). -/
theorem bck_d2_degree6_witness :
    IsBCKWitness 2 (Real.sqrt ((9 / 2 : ℝ)/(2*Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree6Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree6Weights _ d2Degree6Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree6Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree6Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((50 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree6Polynomial 50 by decide +kernel)
  · exact d2Degree6Tail

private def d3Degree4Weights : List ℚ :=
  [-2295 / 16, 45, 24]

def d3Degree4Polynomial : List ℚ :=
  [0, -270, 117, -18, 1]

private theorem d3Degree4Expansion : expansion 3 d3Degree4Weights = d3Degree4Polynomial := by
  decide +kernel

theorem d3Degree4Factor (u : ℝ) :
    Coeff.value d3Degree4Polynomial u = u * (u - 6) *
      ((u - 6)^2 + 9) := by
  norm_num [d3Degree4Polynomial, Coeff.value, Coeff.liftQ, Coeff.eval]; ring

theorem d3Degree4Tail (u : ℝ) (hu : (6 : ℝ) ≤ u) :
    0 ≤ Coeff.value d3Degree4Polynomial u := by
  rw [d3Degree4Factor]
  have hx : 0 ≤ u := by linarith
  have ht := sub_nonneg.mpr hu
  positivity

/-- Sanity/regression witness (weaker than the classical BCK quadratic radius `√(5 / (2π))`). -/
theorem bck_d3_degree4_witness :
    IsBCKWitness 3 (Real.sqrt ((6 : ℝ)/(2*Real.pi)))
      (radial 3 (Coeff.liftQ d3Degree4Polynomial)) := by
  apply rational_witness 3 (by decide) d3Degree4Weights _ d3Degree4Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d3Degree4Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d3Degree4Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((50 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d3Degree4Polynomial 50 by decide +kernel)
  · exact d3Degree4Tail

private def d4Degree4Weights : List ℚ :=
  [-342, 74, 24]

def d4Degree4Polynomial : List ℚ :=
  [0, -462, 157, -20, 1]

private theorem d4Degree4Expansion : expansion 4 d4Degree4Weights = d4Degree4Polynomial := by
  decide +kernel

theorem d4Degree4Factor (u : ℝ) :
    Coeff.value d4Degree4Polynomial u = u * (u - 7) *
      ((u - 13 / 2)^2 + 95 / 4) := by
  norm_num [d4Degree4Polynomial, Coeff.value, Coeff.liftQ, Coeff.eval]; ring

theorem d4Degree4Tail (u : ℝ) (hu : (7 : ℝ) ≤ u) :
    0 ≤ Coeff.value d4Degree4Polynomial u := by
  rw [d4Degree4Factor]
  have hx : 0 ≤ u := by linarith
  have ht := sub_nonneg.mpr hu
  positivity

/-- Sanity/regression witness (weaker than the classical BCK quadratic radius `√(6 / (2π))`). -/
theorem bck_d4_degree4_witness :
    IsBCKWitness 4 (Real.sqrt ((7 : ℝ)/(2*Real.pi)))
      (radial 4 (Coeff.liftQ d4Degree4Polynomial)) := by
  apply rational_witness 4 (by decide) d4Degree4Weights _ d4Degree4Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d4Degree4Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d4Degree4Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((50 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d4Degree4Polynomial 50 by decide +kernel)
  · exact d4Degree4Tail

private def d4Degree6Weights : List ℚ :=
  [-703665917 / 4650, 260466499 / 4650, -10116958 / 2325, 720]

def d4Degree6Polynomial : List ℚ :=
  [0, -649368337 / 4650, 175307339 / 9300, -800521 / 1395, 12518521 / 27900, -42, 1]

private theorem d4Degree6Expansion : expansion 4 d4Degree6Weights = d4Degree6Polynomial := by
  decide +kernel

theorem d4Degree6Factor (u : ℝ) :
    Coeff.value d4Degree6Polynomial u = u * (u - 59 / 10) *
      ((u - 21)^2 * ((u - 21 + (479 / 20))^2 + 3772081 / 111600) + 73886 / 15) := by
  norm_num [d4Degree6Polynomial, Coeff.value, Coeff.liftQ, Coeff.eval]; ring

theorem d4Degree6Tail (u : ℝ) (hu : (59 / 10 : ℝ) ≤ u) :
    0 ≤ Coeff.value d4Degree6Polynomial u := by
  rw [d4Degree6Factor]
  have hx : 0 ≤ u := by linarith
  have ht := sub_nonneg.mpr hu
  positivity

theorem bck_d4_degree6_witness :
    IsBCKWitness 4 (Real.sqrt ((59 / 10 : ℝ)/(2*Real.pi)))
      (radial 4 (Coeff.liftQ d4Degree6Polynomial)) := by
  apply rational_witness 4 (by decide) d4Degree6Weights _ d4Degree6Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d4Degree6Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d4Degree6Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((50 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d4Degree6Polynomial 50 by decide +kernel)
  · exact d4Degree6Tail

private def d2Degree8Weights : List ℚ :=
  [-1054080, 576000, 541440, -103680, 40320]

def d2Degree8Polynomial : List ℚ :=
  [0, -3018240, 1699200, -391680, 75360, -13632, 1424, -64, 1]

private theorem d2Degree8Expansion : expansion 2 d2Degree8Weights = d2Degree8Polynomial := by
  decide +kernel

private def d2Degree8ANumerators : List ℚ :=
  [216480562637003946471475744274364145187309907783932453482775564490764498379113411613945967474430223413767297,
    -1401702245766244908079564340392885336169903421703313455333032712473540502879327620245715842842624905246054871,
    581976038987366342040335597936924823040073760000009441406981565079835311731725074563476933024626509660616444,
    -48469781190162068902142775220649768615961560207116995241877936761844758540501330417088646611300204791783975,
    999999999999999999999999999999999999999949999999999999999999999999999999999999998750000000000000000000000]

private def d2Degree8A := Coeff.scale (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d2Degree8ANumerators

private def d2Degree8BNumerators : List ℚ :=
  [1183046621101753585209347335344539171253142124539672019430135156949852413944769041363651712148254240557550840,
    -1035032260031297817818252709754702897200406037387686939718568801692120195366806942414809527104044756267516185,
    212739952380565360865476826468220285381973409330718594327335524413258436132996010123659235045175481153171234,
    -7933445807486437844463423374133682763918647146655956954658377443858129881204898664617573010415792754349784]

private def d2Degree8B := Coeff.scale (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d2Degree8BNumerators

private theorem d2Degree8Residual :
    (residual (15 / 4) d2Degree8Polynomial d2Degree8A d2Degree8B).all
      (fun a => decide (0 ≤ a)) = true := by decide +kernel

theorem d2Degree8Tail (u : ℝ) (hu : (15 / 4 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree8Polynomial u := by
  apply sos_tail (15 / 4) _ d2Degree8A d2Degree8B d2Degree8Residual
  norm_num at *
  exact hu

theorem bck_d2_degree8_witness :
    IsBCKWitness 2 (Real.sqrt ((15 / 4 : ℝ)/(2*Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree8Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree8Weights _ d2Degree8Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree8Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree8Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((200 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree8Polynomial 200 by decide +kernel)
  · exact d2Degree8Tail

private def d3Degree6Weights : List ℚ :=
  [-8189181 / 64, 75075, -30316 / 5, 720]

def d3Degree6Polynomial : List ℚ :=
  [0, -2501499 / 16, 1768767 / 80, 13299 / 10, 17017 / 60, -39, 1]

private theorem d3Degree6Expansion : expansion 3 d3Degree6Weights = d3Degree6Polynomial := by
  decide +kernel

private def d3Degree6ANumerators : List ℚ :=
  [7321574649355879282488212775918276478267608502844761966298429296018630629473282422444141851397386107672997,
    -231026824744278587905900700305229377784051047016380421276804133837197408517293751403232766763003128724972824,
    22876517616582096749868628577035995924224573199249543743954048307789619920432472872831827756685316605675596,
    -499999999999999999999999999999999999999974999999999999999999999999999999999999999375000000000000000000000]

private def d3Degree6A := Coeff.scale (1 / 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d3Degree6ANumerators

private def d3Degree6BNumerators : List ℚ :=
  [461617489463520452615328156199918398035949333241818153186074297869386663755496800415461071300540227759756933,
    -183681541438079088604303604744501921443298559298050137171521239614814877927309073211675865231087261243374943,
    9070064523823873382151668898239322582413167302451521316157763906599128333657829149014668353541722824503594]

private def d3Degree6B := Coeff.scale (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d3Degree6BNumerators

private theorem d3Degree6Residual :
    (residual (124 / 25) d3Degree6Polynomial d3Degree6A d3Degree6B).all
      (fun a => decide (0 ≤ a)) = true := by decide +kernel

theorem d3Degree6Tail (u : ℝ) (hu : (124 / 25 : ℝ) ≤ u) :
    0 ≤ Coeff.value d3Degree6Polynomial u := by
  apply sos_tail (124 / 25) _ d3Degree6A d3Degree6B d3Degree6Residual
  norm_num at *
  exact hu

theorem bck_d3_degree6_witness :
    IsBCKWitness 3 (Real.sqrt ((124 / 25 : ℝ)/(2*Real.pi)))
      (radial 3 (Coeff.liftQ d3Degree6Polynomial)) := by
  apply rational_witness 3 (by decide) d3Degree6Weights _ d3Degree6Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d3Degree6Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d3Degree6Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((200 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d3Degree6Polynomial 200 by decide +kernel)
  · exact d3Degree6Tail

/-- Monic normalization of the degree-40 expansion in the unnormalized Laguerre basis. -/
private def d2Degree40Weights : List ℚ :=
  [-36712119791874088466182057309492318072113306764574720000000000 / 602201533,
    20397882081197443358640281739902897356800000000000000000000000 / 602201533,
    19329464485575192833982904446545089731883093909831680000000000 / 602201533,
    -4943848088866235415641767458259960682209371909783552000000000 / 602201533,
    1303724963055433615777275889395378564475679290687488000000000 / 602201533,
    -274064533104129560382797745717139065243132984557568000000000 / 602201533,
    416010246885521160640653862532879705445129579921408000000000 / 602201533,
    52823263771680259529457562965897049080509925163008000000000 / 602201533,
    126750394322454678258003324857540392890697154297856000000000 / 602201533,
    36363014296854749242759407620612519819316484374528000000000 / 602201533,
    -96959999086062048238553387063501797864440802050048000000000 / 602201533,
    115668363319445080875519761778290615804029631987712000000000 / 602201533,
    -23288334629767051949476802006303501081177002868736000000000 / 602201533,
    123817328642876471904403684683327724426650055606272000000000 / 602201533,
    99760626641542220426582041360663616565404466413568000000000 / 602201533,
    89565138371045243940508635323428965807741978279936000000000 / 602201533,
    -40677836426638460565878260807511527150861739360256000000000 / 602201533,
    -15112908889761413026799639375520668600657007083520000000000 / 602201533,
    18736381544416416989556690159097900513204868481024000000000 / 602201533,
    -4986140181593687455226598261221686530885399085056000000000 / 602201533,
    815915283247897734345611269596115894272000000000]

def d2Degree40Polynomial : List ℚ :=
  [0, -111989123947003238745418900912023801864672734179491840000000000 / 602201533,
    119116642282065295988446757588006725947339163765309440000000000 / 602201533,
    -177861699401870951981215891860982815987637923197485056000000000 / 602201533,
    236399400183568980250302347588401379260222635295899648000000000 / 602201533,
    -208563211299178467895087111836367461744583294284988416000000000 / 602201533,
    125895345494678572909873087631411928278813560984200806400000000 / 602201533,
    -54280136260386240488564424221059559533910232611684352000000000 / 602201533,
    17301691216126735486623110298700219706529463821297254400000000 / 602201533,
    -4197939231932684319213710378135557705636129349723750400000000 / 602201533,
    795774950276175210035465752731336026586826155208212480000000 / 602201533,
    -120781157190039320786485080188859755817940121058017280000000 / 602201533,
    15037791401114551521034748501050961534360426391797760000000 / 602201533,
    -1573026709336979510733893038248913451196922535608320000000 / 602201533,
    141254080511435665986472828223411780363807592284160000000 / 602201533,
    -11054932518618538209745715169873629158413176930304000000 / 602201533,
    758170576877715720934969709499414251496589393920000000 / 602201533,
    -45398822642083192385738742338503991282170134528000000 / 602201533,
    2355576685364783749219651709649367205494800384000000 / 602201533,
    -105531959155219045275895616099732693723578368000000 / 602201533,
    4125319241770638157109808217987921173545779200000 / 602201533,
    -145920486036953299340066545192040780488704000000 / 602201533,
    4980708746853157431663567519958168275763200000 / 602201533,
    -173286670689159228548516247935545943654400000 / 602201533,
    6069685946681298363744951179569360742400000 / 602201533,
    -200193437512622905119505070572573310976000 / 602201533,
    5843286854367972387101316457755770880000 / 602201533, -145773918375314109414693240327966720000 / 602201533,
    3060721540462808394725167817250048000 / 602201533, -53733088447649011607599281208320000 / 602201533,
    785771264337603440738820807628800 / 602201533, -9534214598440228086743248896000 / 602201533,
    95453544030003797571918784800 / 602201533, -782067308235578664912849600 / 602201533,
    5181359805933088883742000 / 602201533, -27283133722628342782080 / 602201533,
    111339467937154287480 / 602201533, -338935138821174480 / 602201533, 723225508792020 / 602201533, -1600, 1]

private theorem d2Degree40Expansion : expansion 2 d2Degree40Weights = d2Degree40Polynomial := by
  decide +kernel

/-- Ascending coefficients of the even square factor, before division by its common denominator. -/
private def d2Degree40ANumerators : List ℚ :=
  [225139540968599010853404656875745531935158549859908178141159478148908819628152258183607825386895363365613833660256160271481824,
    -994698432450704148602315055115082023840294665556398354392424231979735623958908561167470688611002360126047706620207581811377864371678,
    3230561358878287882343182061001571446508625317341943535287544226573451830321932044617446318372444354855881142400455550585231395335858,
    -3349873811395909512803395881214084353636859259390650046666730856077185434048563621084534280682899610134938683451997430786396286564805,
    1689644775641821618162023168635392029496764302374570039988758429775513941727854154195744612098232593589370946011959677334209917020662,
    -488565639589583687461021389120147770042721283060086565080568937818528753125860024933580570156413872418447727279707241940549262605837,
    88804256067361688471376319841777189798313108676467818876745098761472968960505162969042129305723850537044029857368214282548998670754,
    -10795894890075857043813184708298214466875344839736926830566416904583984502073387225809566835853400914174996829480433068516683003687,
    917013697535413360086498711071242888661806854981830121925627715352930022044019117849594399975714985247920342299231982124048588119,
    -56115172616191824552559867152622059350481783080571407306981340585640086014489628844204641127272359343264100924238375292617288139,
    2525664528979891013845303122367564080556840498853695286395620982661987474517165855110729769138628065234394470789614420264748520,
    -84696580137121527213930788502198597528395019876329743629902543504835028580518633186593150596853048233329057337190626704491774,
    2129474948786037884287317369250871598381083188251791239574676993301280686940569447616514208076694210610389058031957567114682,
    -40145231079534442170274193704146340366168457174040257317781074770103054229826340032506646622437477103298352149861931986416,
    563874344179421605588522004706218957740419945034721972964302256406283623834578656095173749599672797151737872455158144355,
    -5818503802369115926250440431366985190839035207008132248514703184970536186571134574315843985992318056865220898426216432,
    43041892195632261312561912900429617706641391629452082372203496123661049221910857017815565372557919687029020192245434,
    -219189425606374292422210082432105135477442397942725482794886897093643709846225808920875932469026706026890871311787,
    717121892874855841622993627028762037272905251502602128097497065205943016455543598066253536494337988639731970717,
    -1322695501187533861131737266483081831802298312669051876161520363042900867723221688663014890655190342976332475,
    999999999999999999999999999999999999999949999999999999999999999999999999999999998750000000000000000000000]

private def d2Degree40A := Coeff.scale (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d2Degree40ANumerators

private def d2Degree40BNumerators : List ℚ :=
  [231088755182453803926555279621702357581554328868351787512837844909392957212275200732371214217994657689615256485236088910347463976961,
    -2174889703830297161770905433334623163730348387219889900574991601560164330120918714284730665664126858512866257321788117366207700863544,
    3657816629262937491080173786083044503787780901551019586959423215507780666500987826988384187265041817866168717706140343512403106243052,
    -2569953039485430056028776002985268712526898629827132814094446061252702059938898201825105773824773540768553936966968849244092793755050,
    967507135012581679937064791325655606125842963479516096854644938383978155008749324099117631146934712490012587658187078880328139836058,
    -219774709123391282951921165270984107476796781236566939819235781077520503603394971165996007636311938433292870804615912734929020820106,
    32459481540562371622913779403334751197914151196156018682659733000221613576779737836429827652239174998082970599604390064704029787534,
    -3283466968702458449120594862739602609453680659331258689673491116252067887541504230196700580091350723741148090424400249115265768397,
    235981144864752573673803287941642879977911526407098418812497843762312075754392511795631696121189271856840810505043516893620962045,
    -12358962931541923173931186382271947816685499537721467815450050329672549404248537548145830692704705888649780208441670397028778821,
    479577123688983768774921498947540132194306665937307461535235261901439316742172075027954751625662720474193084668355857013138176,
    -13919611816930205352744309183518668516993224715597877026483689854719448203318689217337865082328313457365175894594687135242220,
    303162933617098418841614588266200487756175555882786209356026943023167847492870470519579683217624672746976207654947277431133,
    -4939592617288310616447872679855449464855845511512498356182922955568925324686728084991314576769407896106589200538622798454,
    59607159373917992503851320966318859108481621851007115830819650998852365828645067457386277586957883208603674607970391183,
    -522544323658392675007736163284620780323549264305644159519668735129057835076100528240772228592804348885229273204393431,
    3219105032070803628360304829852573917198410625386239113804923269826897119258802271179543598217418840961291806939523,
    -13151089740137761601078897251430299488731125978993439349308158017074127276944630931303967748888345304899890828068,
    31853050404638664034198326071108429499906855859501421133260212507182266516272726519172550799921839413450323587,
    -34479894410274487763568671199421484748669689758954437060505329478351849497517962882244433427788271685472857]

private def d2Degree40B := Coeff.scale (1 / 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) d2Degree40BNumerators

private theorem d2Degree40Residual :
    (residual (554283 / 154534) d2Degree40Polynomial d2Degree40A d2Degree40B).all
      (fun a => decide (0 ≤ a)) = true := by decide +kernel

theorem d2Degree40Tail (u : ℝ) (hu : (554283 / 154534 : ℝ) ≤ u) :
    0 ≤ Coeff.value d2Degree40Polynomial u := by
  apply sos_tail (554283 / 154534) _ d2Degree40A d2Degree40B d2Degree40Residual
  norm_num at *
  exact hu

theorem bck_d2_degree40_witness :
    IsBCKWitness 2 (Real.sqrt ((554283 / 154534 : ℝ)/(2*Real.pi)))
      (radial 2 (Coeff.liftQ d2Degree40Polynomial)) := by
  apply rational_witness 2 (by decide) d2Degree40Weights _ d2Degree40Expansion _ (by norm_num)
  · simpa only [Rat.cast_zero] using (show Coeff.value d2Degree40Polynomial ((0 : ℚ) : ℝ) ≤ 0 by
      rw [value_at_rat]; exact_mod_cast (show Coeff.eval d2Degree40Polynomial 0 ≤ 0 by decide +kernel))
  · refine ⟨((200 : ℚ) : ℝ), by norm_num, ?_⟩
    rw [value_at_rat]; exact_mod_cast (show 0 < Coeff.eval d2Degree40Polynomial 200 by decide +kernel)
  · exact d2Degree40Tail


/-- Numeric enclosure of the degree-40 witness radius (margin $\approx 10^{-9}$, closed via
`Real.pi_gt_d20`). -/
theorem d2_degree40_radius_lt :
    Real.sqrt ((554283 / 154534 : ℝ)/(2*Real.pi)) < 0.755551066 := by
  apply (Real.sqrt_lt' (by norm_num)).2
  apply (div_lt_iff₀ (by positivity)).2
  linarith only [Real.pi_gt_d20]

/-- Pure-kernel upper bound $A_+(2) < 0.755551066$ from the degree-40 shifted-SOS witness. -/
theorem aplus_two_lt : Aplus 2 < 0.755551066 :=
  lt_of_le_of_lt bck_d2_degree40_witness.bound d2_degree40_radius_lt

/-- Strictly beats the Cohn–Gonçalves (Invent. Math. 217, 2019, Table 1) numerical upper
bound $0.756207$ for $A_+(2)$. -/
theorem aplus_two_lt_cohn_goncalves : Aplus 2 < 0.756207 :=
  aplus_two_lt.trans (by norm_num)

/-- Comparison against the classical BCK quadratic ($L_0 + L_2$) baseline radius
`√((d + 2) / (2π)) = √(2 / π)` in dimension `d = 2`. -/
theorem d2_degree40_beats_quadratic :
    Real.sqrt ((554283 / 154534 : ℝ)/(2*Real.pi)) < Real.sqrt (2/Real.pi) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
  linarith only [Real.pi_pos]

theorem d2_degree8_beats_quadratic :
    Real.sqrt ((15 / 4 : ℝ)/(2*Real.pi)) < Real.sqrt (2/Real.pi) := by
  apply Real.sqrt_lt_sqrt (by positivity)
  rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
  linarith only [Real.pi_pos]

theorem d3_degree6_beats_quadratic :
    Real.sqrt ((124 / 25 : ℝ)/(2*Real.pi)) < Real.sqrt (5/(2*Real.pi)) := by
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) (by positivity))

theorem d4_degree6_beats_quadratic :
    Real.sqrt ((59 / 10 : ℝ)/(2*Real.pi)) < Real.sqrt (6/(2*Real.pi)) := by
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_right (by norm_num) (by positivity))

/-! ## A one-dimensional auxiliary function from two Gaussian widths -/

private noncomputable def gauss (a x : ℝ) := Real.exp (-Real.pi * (a*x)^2)

noncomputable def packingGaussian (x : ℝ) := gauss 2 x - gauss 1 x / 4
noncomputable def packingGaussianDual (w : ℝ) := gauss (1/2) w / 2 - gauss 1 w / 4

private lemma gauss_transform {a : ℝ} (ha : 0 < a) (w : ℝ) :
    𝓕 (fun x => (gauss a x : ℂ)) w = (a⁻¹ : ℝ) * (gauss a⁻¹ w : ℂ) := by
  let G := fun x : ℝ => (Real.exp (-Real.pi*x^2) : ℂ)
  have unit (v : ℝ) : 𝓕 G v = G v := by
    have h := fourier_gaussian_real (V := ℝ) Real.pi_pos v
    have he : -Real.pi^2 * v^2 / Real.pi = -Real.pi*v^2 := by field_simp [Real.pi_ne_zero]
    have eqf : (fun x : ℝ => Complex.exp (-(Real.pi : ℂ)*(‖x‖ : ℂ)^2)) = G := by
      funext x
      have hs : (‖x‖ : ℂ)^2 = (x : ℂ)^2 := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Real.norm_eq_abs, sq_abs]
      rw [hs]
      simp [G, Complex.ofReal_exp]
    rw [eqf, div_self Real.pi_ne_zero, Real.one_rpow, one_mul, Real.norm_eq_abs, sq_abs, he] at h
    exact h
  change 𝓕 (fun x : ℝ => G (a*x)) w = _
  rw [fourier_dilate _ ha, unit, Complex.real_smul]
  simp only [G, gauss, div_eq_inv_mul]

private lemma gauss_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun x => (gauss a x : ℂ)) := by
  have h := (integrable_norm_pow_mul_exp_neg_sq (V := ℝ) 0
    (show 0 < Real.pi*a^2 by positivity)).ofReal (𝕜 := ℂ)
  convert h using 1
  funext x
  simp [gauss, Real.norm_eq_abs, mul_pow, mul_assoc, mul_comm]

theorem packingGaussian_fourier (w : ℝ) :
    𝓕 (fun x => (packingGaussian x : ℂ)) w = (packingGaussianDual w : ℂ) := by
  have h := fourier_add_const_mul (gauss_integrable (a := 2) (by norm_num))
    (gauss_integrable (a := 1) (by norm_num)) 1 (-1/4) w
  rw [gauss_transform (by norm_num : (0 : ℝ) < 2),
    gauss_transform (by norm_num : (0 : ℝ) < 1)] at h
  have eqf : (fun x => (packingGaussian x : ℂ)) =
      fun x => (1 : ℂ)*(gauss 2 x : ℂ) + (-1/4 : ℂ)*(gauss 1 x : ℂ) := by
    funext x; unfold packingGaussian; push_cast; ring
  rw [eqf, h]
  unfold packingGaussianDual
  norm_num [one_div]; ring

theorem packingGaussian_signs :
    (∀ x : ℝ, 1 ≤ |x| → packingGaussian x ≤ 0) ∧
    (∀ w : ℝ, 0 ≤ packingGaussianDual w) ∧
    packingGaussian 0 = 3/4 ∧ packingGaussianDual 0 = 1/4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have hsq : 1 ≤ x^2 := (one_le_sq_iff_one_le_abs x).2 hx
    have he := Real.add_one_le_exp (3*Real.pi*x^2)
    have h4 : 4 ≤ Real.exp (3*Real.pi*x^2) := by
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq), Real.pi_gt_three]
    have hh := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-Real.pi*(2*x)^2)).le
    rw [← Real.exp_add, show 3*Real.pi*x^2 + -Real.pi*(2*x)^2 = -Real.pi*(1*x)^2 by ring] at hh
    unfold packingGaussian gauss
    linarith
  · intro w
    have he : gauss 1 w ≤ gauss (1/2) w := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg w)]
    have hp : 0 < gauss 1 w := Real.exp_pos _
    unfold packingGaussianDual
    linarith
  all_goals norm_num [packingGaussian, packingGaussianDual, gauss]

private lemma gauss_decay {a : ℝ} (ha : 0 < a) :
    (fun x => (gauss a x : ℂ)) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  have h := (isLittleO_exp_neg_mul_sq_cocompact (a := ((Real.pi*a^2 : ℝ) : ℂ))
    (by change 0 < Real.pi*a^2; positivity) (-2)).isBigO
  convert h using 1
  funext x
  simp [gauss, Complex.ofReal_exp, mul_pow]; congr 1; ring

/-- Poisson summation for the explicit auxiliary function at unit spacing,
with the LP ratio and its sign conditions discharged. -/
theorem cohn_elkies_gaussian_example :
    (∑' n : ℤ, packingGaussian n) = ∑' n : ℤ, packingGaussianDual n ∧
    packingGaussianDual 0 / packingGaussian 0 ≤ 1 := by
  let f := fun x : ℝ => (packingGaussian x : ℂ)
  have decay : f =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    have h := (gauss_decay (a := 2) (by norm_num)).sub
      ((gauss_decay (a := 1) (by norm_num)).const_mul_left (1/4 : ℂ))
    convert h using 1
    funext x; dsimp [f, packingGaussian]; push_cast; ring
  have dualDecay : (𝓕 f) =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
    have h := ((gauss_decay (a := 1/2) (by norm_num)).const_mul_left (1/2 : ℂ)).sub
      ((gauss_decay (a := 1) (by norm_num)).const_mul_left (1/4 : ℂ))
    convert h using 1
    funext x
    change 𝓕 (fun t => (packingGaussian t : ℂ)) x = _
    rw [packingGaussian_fourier]; dsimp [packingGaussianDual]; push_cast; ring
  have h := Real.tsum_eq_tsum_fourier_of_rpow_decay (f := f)
    (by dsimp [f, packingGaussian, gauss]; fun_prop) one_lt_two decay dualDecay 0
  have hid : (∑' n : ℤ, packingGaussian n) = ∑' n : ℤ, packingGaussianDual n := by
    apply Complex.ofReal_injective
    simpa [Complex.ofReal_tsum, f, packingGaussian_fourier] using h
  refine ⟨hid, ?_⟩
  obtain ⟨ht, hn, hz, _⟩ := packingGaussian_signs
  have hp : Summable fun n : ℤ => packingGaussian n := Complex.summable_ofReal.mp
    (summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two) (decay.comp_tendsto Int.tendsto_coe_cofinite))
  have hq : Summable fun n : ℤ => packingGaussianDual n := by
    apply Complex.summable_ofReal.mp
    have hs := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
      (dualDecay.comp_tendsto Int.tendsto_coe_cofinite)
    simpa [Function.comp_def, f, packingGaussian_fourier] using hs
  have hLP := poisson_ratio (D := 1) zero_lt_one hp hq (by simpa using hid)
    (fun i hi => ht _ (by exact_mod_cast Int.one_le_abs hi)) (fun n => hn _)
    (by simpa only [Int.cast_zero, hz] using (show (0 : ℝ) < 3/4 by norm_num))
  simpa using hLP

end FourierPacking
end
