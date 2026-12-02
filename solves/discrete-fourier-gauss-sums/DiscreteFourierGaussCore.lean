import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Discrete Fourier analysis and quadratic Gauss sums

Conventions: `ZMod.dft f k = ∑ j, ZMod.stdAddChar (-(j * k)) * f j` on `ZMod N` (`[NeZero N]`).
For the quadratic Gauss sum and Legendre character sections, `p` is an odd prime (`p ≠ 2`).
The subset-sum bounds at the end are elementary consequences of zero mean and the trivial
bound `min(|S|, p - |S|)`, not Weil- or Pólya–Vinogradov-type cancellation estimates.
-/

open scoped BigOperators
open Finset

namespace DiscreteFourierGauss

noncomputable section

section Fourier

variable {N : ℕ} [NeZero N]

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

/-- Fourier inversion on `ZMod N`: `f x = N⁻¹ * ∑ ξ, dft f ξ * stdAddChar (ξ * x)`. -/
theorem fourier_inversion_zmod (f : ZMod N → ℂ) (x : ZMod N) :
    f x = (N : ℂ)⁻¹ * ∑ ξ : ZMod N, ZMod.dft f ξ * ZMod.stdAddChar (ξ * x) := by
  simpa only [ZMod.invDFT_apply, smul_eq_mul, mul_comm (ZMod.stdAddChar _)] using
    (congrFun (ZMod.dft.symm_apply_apply f) x).symm

/-- Inverse-normalized Plancherel identity for `ZMod.dft`. -/
theorem plancherel_zmod_inv (f g : ZMod N → ℂ) :
    ∑ x : ZMod N, f x * starRingEnd ℂ (g x) =
      (N : ℂ)⁻¹ * ∑ ξ : ZMod N, ZMod.dft f ξ * starRingEnd ℂ (ZMod.dft g ξ) := by
  rw [plancherel_zmod, inv_mul_cancel_left₀ (NeZero.ne (N : ℂ))]

/-- Inverse-normalized Parseval identity for `ZMod.dft`. -/
theorem parseval_zmod_inv (f : ZMod N → ℂ) :
    ∑ x : ZMod N, ‖f x‖ ^ 2 = (N : ℝ)⁻¹ * ∑ ξ : ZMod N, ‖ZMod.dft f ξ‖ ^ 2 := by
  rw [parseval_zmod, inv_mul_cancel_left₀ (NeZero.ne (N : ℝ))]

/-- The Fourier transform with the unitary counting-measure normalization. -/
def unitaryDft (f : ZMod N → ℂ) (ξ : ZMod N) : ℂ :=
  (Real.sqrt N : ℂ)⁻¹ * ZMod.dft f ξ

private lemma inv_sqrt_mul_inv_sqrt (n : ℕ) :
    (Real.sqrt n : ℂ)⁻¹ * (Real.sqrt n : ℂ)⁻¹ = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← pow_two]
  exact congrArg Inv.inv (by exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n : ℝ)))

/-- Polarized Plancherel identity for `unitaryDft`. -/
theorem unitaryDft_plancherel (f g : ZMod N → ℂ) :
    ∑ ξ : ZMod N, unitaryDft f ξ * starRingEnd ℂ (unitaryDft g ξ) =
      ∑ x : ZMod N, f x * starRingEnd ℂ (g x) := by
  refine Eq.trans ?_ (plancherel_zmod_inv f g).symm
  rw [Finset.mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  simp only [unitaryDft, map_mul, map_inv₀, Complex.conj_ofReal]
  rw [← inv_sqrt_mul_inv_sqrt N]
  ring

/-- Parseval's identity for `unitaryDft`. -/
theorem unitaryDft_parseval (f : ZMod N → ℂ) :
    ∑ ξ : ZMod N, ‖unitaryDft f ξ‖ ^ 2 = ∑ x : ZMod N, ‖f x‖ ^ 2 := by
  have h := congrArg Complex.re (unitaryDft_plancherel f f)
  simpa only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] using h

/-- Fourier inversion for `unitaryDft`. -/
theorem unitaryDft_inversion (f : ZMod N → ℂ) (x : ZMod N) :
    f x = (Real.sqrt N : ℂ)⁻¹ * ∑ ξ : ZMod N, unitaryDft f ξ * ZMod.stdAddChar (ξ * x) := by
  calc
    f x = _ := fourier_inversion_zmod f x
    _ = _ := by
      simp only [unitaryDft, mul_assoc, ← Finset.mul_sum]
      rw [← mul_assoc, inv_sqrt_mul_inv_sqrt]

/-- Circular convolution with counting measure. -/
def circConv (f g : ZMod N → ℂ) (x : ZMod N) : ℂ := ∑ y : ZMod N, f y * g (x - y)

/-- Circular convolution is commutative. -/
theorem circConv_comm (f g : ZMod N → ℂ) : circConv f g = circConv g f := by
  funext x
  apply Fintype.sum_equiv (Equiv.subLeft x)
  intro y
  simp [mul_comm]

/-- Convolution theorem: `ZMod.dft` sends circular convolution to pointwise product. -/
theorem dft_circConv (f g : ZMod N → ℂ) (ξ : ZMod N) :
    ZMod.dft (circConv f g) ξ = ZMod.dft f ξ * ZMod.dft g ξ := by
  simp only [ZMod.dft_apply, smul_eq_mul, circConv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => ?_
  symm
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro z
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add,
    AddChar.map_add_eq_mul]
  ring

/-- Dual convolution theorem: `dft (f * g) = N⁻¹ * (dft f ⋆ dft g)`. -/
theorem dft_mul (f g : ZMod N → ℂ) (ξ : ZMod N) :
    ZMod.dft (fun x => f x * g x) ξ =
      (N : ℂ)⁻¹ * circConv (ZMod.dft f) (ZMod.dft g) ξ := by
  have h := fourier_inversion_zmod (circConv (ZMod.dft f) (ZMod.dft g)) ξ
  simp_rw [dft_circConv, ZMod.dft_dft, smul_eq_mul] at h
  rw [h, ZMod.dft_apply]
  simp only [Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.neg _)
  intro x
  simp only [Equiv.neg_apply, neg_neg, neg_mul, smul_eq_mul]
  field_simp [NeZero.ne (N : ℂ)]

/-- Periodic autocorrelation at lag `h`. -/
def autocorr (f : ZMod N → ℂ) (h : ZMod N) : ℂ :=
  ∑ x : ZMod N, f (x + h) * starRingEnd ℂ (f x)

/-- Wiener–Khinchin theorem: the DFT of the periodic autocorrelation is `‖dft f ξ‖ ^ 2`. -/
theorem wiener_khinchin (f : ZMod N → ℂ) (ξ : ZMod N) :
    ZMod.dft (autocorr f) ξ = ((‖ZMod.dft f ξ‖ ^ 2 : ℝ) : ℂ) := by
  let g := fun x => starRingEnd ℂ (f (-x))
  have h : autocorr f = circConv g f := by
    funext t
    apply Fintype.sum_equiv (Equiv.neg _)
    intro x
    simp [g, sub_neg_eq_add, add_comm, mul_comm]
  have hg : ZMod.dft g ξ = starRingEnd ℂ (ZMod.dft f ξ) := by
    simp only [ZMod.dft_apply, smul_eq_mul, map_sum, map_mul, star_stdAddChar, neg_neg]
    apply Fintype.sum_equiv (Equiv.neg _)
    intro x
    simp [g]
  rw [h, circConv_comm g f, dft_circConv, hg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

end Fourier

section Poisson

variable {d m : ℕ} [NeZero d] [NeZero m]

/-- Restriction to multiples of `m` takes the standard character modulo `d*m`
to the standard character modulo `d`. -/
private lemma stdAddChar_multiple (t : ℕ) :
    ZMod.stdAddChar ((m * t : ℕ) : ZMod (d * m)) = ZMod.stdAddChar (t : ZMod d) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ZMod.toCircle_natCast]
  congr 1
  push_cast
  field_simp [NeZero.ne (m : ℂ), NeZero.ne (d : ℂ)]

private lemma subgroup_character_sum (x : ZMod (d * m)) :
    (∑ j : ZMod d, ZMod.stdAddChar (-(x * ((m * j.val : ℕ) : ZMod (d * m))))) =
      if d ∣ x.val then (d : ℂ) else 0 := by
  have h (j : ZMod d) :
      ZMod.stdAddChar (-(x * ((m * j.val : ℕ) : ZMod (d * m)))) =
        ZMod.stdAddChar ((-(x.val : ZMod d)) * j) := by
    rw [neg_mul, ← star_stdAddChar, ← star_stdAddChar]
    congr 1
    calc
      ZMod.stdAddChar (x * ((m * j.val : ℕ) : ZMod (d * m))) =
          ZMod.stdAddChar ((m * (x.val * j.val) : ℕ) : ZMod (d * m)) := by
            push_cast
            rw [ZMod.natCast_zmod_val]
            ring_nf
      _ = _ := by rw [stdAddChar_multiple, Nat.cast_mul, ZMod.natCast_zmod_val]
  simp only [h, sum_stdAddChar_mul, neg_eq_zero, ZMod.natCast_eq_zero_iff]

private lemma sum_multiples (f : ZMod (d * m) → ℂ) :
    ∑ k : ZMod m, f ((d * k.val : ℕ) : ZMod (d * m)) =
      ∑ x ∈ univ.filter (fun x : ZMod (d * m) => d ∣ x.val), f x := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let i (k : ZMod m) : ZMod (d * m) := (d * k.val : ℕ)
  have hi (k : ZMod m) : (i k).val = d * k.val :=
    ZMod.val_natCast_of_lt (Nat.mul_lt_mul_of_pos_left k.val_lt hd)
  refine sum_bij (fun k _ => i k) (fun k _ => mem_filter.mpr ⟨mem_univ _, hi k ▸ dvd_mul_right ..⟩)
    (fun k _ l _ h => ?_) (fun x hx => ?_) (fun _ _ => rfl)
  · apply ZMod.val_injective
    exact Nat.eq_of_mul_eq_mul_left hd ((hi k).symm.trans ((congrArg ZMod.val h).trans (hi l)))
  · have hdiv := (mem_filter.mp hx).2
    have hlt : x.val / d < m := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using x.val_lt)
    refine ⟨(x.val / d : ℕ), mem_univ _, ZMod.val_injective _ ?_⟩
    rw [hi, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdiv]

/-- Finite Poisson summation for the subgroup of multiples of `d`. -/
theorem discrete_poisson_summation (f : ZMod (d * m) → ℂ) :
    ∑ k : ZMod m, f ((d * k.val : ℕ) : ZMod (d * m)) =
      (d : ℂ)⁻¹ * ∑ j : ZMod d, ZMod.dft f ((m * j.val : ℕ) : ZMod (d * m)) := by
  rw [sum_multiples]
  simp only [ZMod.dft_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, subgroup_character_sum]
  rw [Finset.mul_sum, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp [NeZero.ne (d : ℂ)]

end Poisson

section Quadratic

/-- The quadratic exponential sum with coefficient `a`. -/
def quadGaussSum (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 2)

variable {p : ℕ} [Fact p.Prime]

/-- For an odd prime `p` and `a ≠ 0`, `‖quadGaussSum p a‖ ^ 2 = p` (`p = 2` is excluded since
the sum vanishes there). Proved via the autocorrelation of the quadratic chirp. -/
theorem quadGaussSum_norm_sq (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ‖quadGaussSum p a‖ ^ 2 = (p : ℝ) := by
  let f := fun x : ZMod p => ZMod.stdAddChar (a * x ^ 2)
  have htwo : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hp)
  have hc (h : ZMod p) : autocorr f h = if h = 0 then (p : ℂ) else 0 := by
    calc
      autocorr f h = ZMod.stdAddChar (a * h ^ 2) *
          ∑ x : ZMod p, ZMod.stdAddChar ((2 * a * h) * x) := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [f, star_stdAddChar, ← AddChar.map_add_eq_mul]
        congr 1
        ring
      _ = _ := by
        rw [sum_stdAddChar_mul]
        by_cases h0 : h = 0 <;> simp [h0, ha, htwo]
  have h := wiener_khinchin f 0
  simp only [ZMod.dft_apply_zero, hc, sum_ite_eq', mem_univ, ite_true] at h
  exact_mod_cast h.symm

/-- For an odd prime `p` and `a ≠ 0`, the quadratic Gauss sum has magnitude `√p`. -/
theorem quadGaussSum_norm (hp : p ≠ 2) (a : ZMod p) (ha : a ≠ 0) :
    ‖quadGaussSum p a‖ = Real.sqrt p := by
  rw [← quadGaussSum_norm_sq hp a ha, Real.sqrt_sq (norm_nonneg _)]

/-- The Legendre character with values embedded in the complex numbers. -/
def legendreChar (p : ℕ) [Fact p.Prime] (x : ZMod p) : ℂ := (quadraticChar (ZMod p) x : ℤ)

/-- The Legendre character has zero mean over `ZMod p` for odd prime `p`. -/
theorem legendreChar_sum_zero (hp : p ≠ 2) : ∑ x : ZMod p, legendreChar p x = 0 := by
  unfold legendreChar
  exact_mod_cast quadraticChar_sum_zero ((ZMod.ringChar_zmod_n p).substr hp)

/-- The zero-frequency DFT coefficient of the Legendre character vanishes. -/
theorem dft_legendreChar_zero (hp : p ≠ 2) : ZMod.dft (legendreChar p) 0 = 0 := by
  rw [ZMod.dft_apply_zero, legendreChar_sum_zero hp]

/-- For `ξ ≠ 0`, the DFT of the Legendre character equals `quadGaussSum p (-ξ)`. -/
theorem dft_legendreChar_eq_quadGaussSum (hp : p ≠ 2) (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ZMod.dft (legendreChar p) ξ = quadGaussSum p (-ξ) := by
  let e := fun u : ZMod p => ZMod.stdAddChar ((-ξ) * u)
  have hcard (u : ZMod p) :
      ((univ.filter (fun x : ZMod p => x ^ 2 = u)).card : ℂ) = legendreChar p u + 1 := by
    have h := quadraticChar_card_sqrts ((ZMod.ringChar_zmod_n p).substr hp) u
    rw [Set.toFinset_ofPred] at h
    unfold legendreChar
    exact_mod_cast h
  have he : ∑ u : ZMod p, e u = 0 := by
    simp only [e, sum_stdAddChar_mul, ite_eq_right (neg_ne_zero.mpr hξ)]
  symm
  calc
    quadGaussSum p (-ξ) = ∑ u : ZMod p, ∑ x ∈ univ.filter (fun x : ZMod p => x ^ 2 = u), e u :=
      (univ.sum_fiberwise' (fun x : ZMod p => x ^ 2) e).symm
    _ = ∑ u : ZMod p, legendreChar p u * e u := by
      simp only [sum_const, nsmul_eq_mul, hcard, add_mul, one_mul, sum_add_distrib, he, add_zero]
    _ = _ := by
      rw [ZMod.dft_apply]
      refine sum_congr rfl fun x _ => ?_
      simp [e, mul_comm]

/-- Flat nonzero spectrum: `‖ZMod.dft (legendreChar p) ξ‖ = √p` for all `ξ ≠ 0`. -/
theorem dft_legendreChar_norm (hp : p ≠ 2) (ξ : ZMod p) (hξ : ξ ≠ 0) :
    ‖ZMod.dft (legendreChar p) ξ‖ = Real.sqrt p := by
  rw [dft_legendreChar_eq_quadGaussSum hp ξ hξ, quadGaussSum_norm hp _ (neg_ne_zero.mpr hξ)]

private lemma legendre_sum_le_card (S : Finset (ZMod p)) :
    ‖∑ x ∈ S, legendreChar p x‖ ≤ (S.card : ℝ) := by
  calc
    _ ≤ ∑ x ∈ S, ‖legendreChar p x‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ S, (1 : ℝ) := by
      refine sum_le_sum fun x _ => ?_
      by_cases hx : x = 0
      · simp [legendreChar, hx]
      · rcases quadraticChar_dichotomy hx with h | h <;> simp [legendreChar, h]
    _ = _ := by simp

/-- Elementary geometric-mean bound `‖∑_{x ∈ S} χ(x)‖ ≤ √(|S| (p - |S|))` from zero mean and
the trivial bound `min(|S|, p - |S|)`. Tighter than `√p · √|S|` for large `S`, though not a
Weil- or Pólya–Vinogradov-type cancellation estimate. -/
theorem legendreChar_subset_sum_bound_sharp (hp : p ≠ 2) (S : Finset (ZMod p)) :
    ‖∑ x ∈ S, legendreChar p x‖ ≤ Real.sqrt ((S.card : ℝ) * ((p : ℝ) - S.card)) := by
  have hz := S.sum_add_sum_compl (legendreChar p)
  rw [legendreChar_sum_zero hp] at hz
  have hc := legendre_sum_le_card Sᶜ
  have hs : S.card ≤ p := by simpa only [ZMod.card] using S.card_le_univ
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg]
  apply Real.le_sqrt_of_sq_le
  rw [pow_two]
  rw [Finset.card_compl, ZMod.card, Nat.cast_sub hs] at hc
  have h := legendre_sum_le_card S
  rw [eq_neg_of_add_eq_zero_left hz, norm_neg] at h
  exact mul_le_mul h hc (norm_nonneg _) (Nat.cast_nonneg _)

/-- Elementary corollary `‖∑_{x ∈ S} χ(x)‖ ≤ √p · √|S|` (implied by the trivial bound `|S|`;
not a character-sum cancellation estimate). -/
theorem legendreChar_subset_sum_bound (hp : p ≠ 2) (S : Finset (ZMod p)) :
    ‖∑ x ∈ S, legendreChar p x‖ ≤ Real.sqrt p * Real.sqrt (S.card : ℝ) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg p), mul_comm (p : ℝ)]
  apply (legendreChar_subset_sum_bound_sharp hp S).trans
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self _ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))

end Quadratic

end

end DiscreteFourierGauss
