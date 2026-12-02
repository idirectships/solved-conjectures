import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UniformSpace.HeineCantor

/- The Bernstein operator on the unit interval, its moments, and quantitative
   uniform approximation for continuous and Lipschitz functions. -/

namespace WeierstrassBernsteinApproximationCore

noncomputable section

open Finset
open scoped Polynomial

def bernsteinBasis (n k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)

def bernsteinPoly (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), f ((k : ℝ) / n) * bernsteinBasis n k x

def bernsteinBasisPoly (n k : ℕ) : ℝ[X] := _root_.bernsteinPolynomial ℝ n k

def bernsteinPolynomial (f : ℝ → ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ range (n + 1), Polynomial.C (f ((k : ℝ) / n)) * bernsteinBasisPoly n k

theorem eval_bernsteinBasisPoly (n k : ℕ) (x : ℝ) :
    (bernsteinBasisPoly n k).eval x = bernsteinBasis n k x := by
  simp [bernsteinBasisPoly, _root_.bernsteinPolynomial, bernsteinBasis]

theorem eval_bernsteinPolynomial (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    (bernsteinPolynomial f n).eval x = bernsteinPoly f n x := by
  simp [bernsteinPolynomial, bernsteinPoly, Polynomial.eval_finsetSum, eval_bernsteinBasisPoly]

theorem bernsteinBasis_nonneg (n k : ℕ) {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    0 ≤ bernsteinBasis n k x := by
  have := sub_nonneg.mpr hx₁
  unfold bernsteinBasis
  positivity

private theorem eval_basis (n k : ℕ) (x : ℝ) :
    (_root_.bernsteinPolynomial ℝ n k).eval x = bernsteinBasis n k x :=
  eval_bernsteinBasisPoly n k x

theorem sum_bernsteinBasis (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), bernsteinBasis n k x = 1 := by
  simpa only [Polynomial.eval_finsetSum, eval_basis, Polynomial.eval_one] using
    congrArg (Polynomial.eval x) (_root_.bernsteinPolynomial.sum ℝ n)

theorem bernsteinPoly_id {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinPoly id n x = x := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := congrArg (Polynomial.eval x) (_root_.bernsteinPolynomial.sum_smul ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_natCast, eval_basis, Polynomial.eval_X] at h
  unfold bernsteinPoly
  simp only [id_eq, div_mul_eq_mul_div, ← sum_div, h, mul_div_cancel_left₀ _ hn']

theorem bernstein_variance {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x =
      x * (1 - x) / n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := congrArg (Polynomial.eval x) (_root_.bernsteinPolynomial.variance ℝ n)
  simp only [nsmul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_one, eval_basis] at h
  calc
    _ = (∑ k ∈ range (n + 1), ((n : ℝ) * x - k) ^ 2 * bernsteinBasis n k x) / n ^ 2 := by
      rw [sum_div]
      apply sum_congr rfl
      intro k _
      field_simp
      ring
    _ = _ := by rw [h]; field_simp

theorem bernsteinPoly_sq {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    bernsteinPoly (fun t => t ^ 2) n x = x ^ 2 + x * (1 - x) / n := by
  have h := bernstein_variance hn x
  have hm := bernsteinPoly_id hn x
  change ∑ k ∈ range (n + 1), ((k : ℝ) / n) * bernsteinBasis n k x = x at hm
  have expand (t b : ℝ) : (t - x) ^ 2 * b =
      t ^ 2 * b - (2 * x) * (t * b) + x ^ 2 * b := by ring
  simp_rw [expand, sum_add_distrib, sum_sub_distrib] at h
  simp only [← mul_sum, sum_bernsteinBasis, hm, mul_one] at h
  unfold bernsteinPoly
  linarith

theorem bernstein_variance_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (_hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x ≤
      1 / (4 * (n : ℝ)) := by
  rw [bernstein_variance hn]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  field_simp
  nlinarith [sq_nonneg (2 * x - 1)]

theorem bernsteinPoly_zero (f : ℝ → ℝ) (n : ℕ) : bernsteinPoly f n 0 = f 0 := by
  simp [bernsteinPoly, ← eval_basis, _root_.bernsteinPolynomial.eval_at_0, mul_ite]

theorem bernsteinPoly_one (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) : bernsteinPoly f n 1 = f 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [bernsteinPoly, ← eval_basis, _root_.bernsteinPolynomial.eval_at_1, mul_ite, hn']

private theorem node_mem {n k : ℕ} (hk : k ≤ n) : (k : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩

theorem bernsteinPoly_nonneg {f : ℝ → ℝ} (n : ℕ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ bernsteinPoly f n x := by
  intro x hx
  exact sum_nonneg fun k hk => mul_nonneg (hf _ (node_mem (mem_range_succ_iff.mp hk)))
    (bernsteinBasis_nonneg n k hx.1 hx.2)

theorem bernsteinPoly_le {f g : ℝ → ℝ} (n : ℕ)
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, bernsteinPoly f n x ≤ bernsteinPoly g n x := by
  intro x hx
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (hfg _ (node_mem (mem_range_succ_iff.mp hk))) (bernsteinBasis_nonneg n k hx.1 hx.2)

private theorem abs_weighted_sum (a : ℕ → ℝ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |∑ k ∈ range (n + 1), a k * bernsteinBasis n k x| ≤
      ∑ k ∈ range (n + 1), |a k| * bernsteinBasis n k x := by
  simpa only [abs_mul, abs_of_nonneg (bernsteinBasis_nonneg n _ hx.1 hx.2)] using
    (abs_sum_le_sum_abs (fun k => a k * bernsteinBasis n k x) (range (n + 1)))

theorem bernsteinPoly_contractive {f g : ℝ → ℝ} (n : ℕ) {M : ℝ}
    (hfg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - g t| ≤ M) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |bernsteinPoly f n x - bernsteinPoly g n x| ≤ M := by
  intro x hx
  unfold bernsteinPoly
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  apply (abs_weighted_sum _ n hx).trans
  calc
    _ ≤ ∑ k ∈ range (n + 1), M * bernsteinBasis n k x := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hfg _ (node_mem (mem_range_succ_iff.mp hk)))
        (bernsteinBasis_nonneg n k hx.1 hx.2)
    _ = M := by rw [← mul_sum, sum_bernsteinBasis, mul_one]

/- Shifting the index in the negative part of the basis derivative produces
   the forward difference of the sampled values. The final weight vanishes. -/
private theorem sum_forward_difference (a b : ℕ → ℝ) (n : ℕ) (hb : b n = 0) :
    -(a 0 * b 0) + ∑ k ∈ range n, a (k + 1) * (b k - b (k + 1)) =
      ∑ k ∈ range n, (a (k + 1) - a k) * b k := by
  have h := sum_range_succ' (fun k => a k * b k) n
  rw [sum_range_succ, hb, mul_zero, add_zero] at h
  simp_rw [mul_sub, sub_mul, sum_sub_distrib]
  linarith

theorem hasDerivAt_bernsteinPoly (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (bernsteinPoly f n)
      ((n : ℝ) * ∑ k ∈ range n,
        (f (((k + 1 : ℕ) : ℝ) / n) - f ((k : ℝ) / n)) * bernsteinBasis (n - 1) k x) x := by
  let a (k : ℕ) := f ((k : ℝ) / n)
  let b (k : ℕ) := bernsteinBasis (n - 1) k x
  have hb : b n = 0 := by
    simp [b, bernsteinBasis, Nat.choose_eq_zero_of_lt (show n - 1 < n by omega)]
  have hd := (bernsteinPolynomial f n).hasDerivAt x
  simp only [eval_bernsteinPolynomial] at hd
  apply hd.congr_deriv
  simp only [bernsteinPolynomial, map_sum, Polynomial.derivative_C_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C]
  change ∑ k ∈ range (n + 1), a k * ((_root_.bernsteinPolynomial ℝ n k).derivative.eval x) =
    (n : ℝ) * ∑ k ∈ range n, (a (k + 1) - a k) * b k
  rw [sum_range_succ', ← sum_forward_difference a b n hb]
  simp only [_root_.bernsteinPolynomial.derivative_succ, _root_.bernsteinPolynomial.derivative_zero,
    Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_neg, Polynomial.eval_natCast,
    eval_basis]
  change (∑ k ∈ range n, a (k + 1) * (n * (b k - b (k + 1)))) + a 0 * (-↑n * b 0) = _
  simp_rw [mul_left_comm (a _) (n : ℝ), ← mul_sum]
  ring

theorem deriv_bernsteinPoly (f : ℝ → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    deriv (bernsteinPoly f n) x = (n : ℝ) * ∑ k ∈ range n,
      (f (((k + 1 : ℕ) : ℝ) / n) - f ((k : ℝ) / n)) * bernsteinBasis (n - 1) k x :=
  (hasDerivAt_bernsteinPoly f hn x).deriv

theorem bernsteinPoly_monotoneOn {f : ℝ → ℝ} (n : ℕ) (hf : MonotoneOn f (Set.Icc 0 1)) :
    MonotoneOn (bernsteinPoly f n) (Set.Icc (0 : ℝ) 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x _ y _ _
    simp [bernsteinPoly, bernsteinBasis]
  have hd : Differentiable ℝ (bernsteinPoly f n) := fun x =>
    (hasDerivAt_bernsteinPoly f hn x).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hd.continuous.continuousOn hd.differentiableOn
  intro x hx
  have hx' : x ∈ Set.Icc (0 : ℝ) 1 := interior_subset hx
  rw [deriv_bernsteinPoly f hn]
  refine mul_nonneg (Nat.cast_nonneg n) (sum_nonneg ?_)
  intro k hk
  have hk' := mem_range.mp hk
  refine mul_nonneg ?_ (bernsteinBasis_nonneg _ _ hx'.1 hx'.2)
  exact sub_nonneg.mpr (hf (node_mem hk'.le) (node_mem hk')
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (by positivity)))

private theorem error_le_majorant {f g : ℝ → ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f x| ≤ g t) :
    |bernsteinPoly f n x - f x| ≤ bernsteinPoly g n x := by
  have hc : bernsteinPoly (fun _ => f x) n x = f x := by
    rw [bernsteinPoly, ← mul_sum, sum_bernsteinBasis, mul_one]
  rw [← hc]
  unfold bernsteinPoly
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  exact (abs_weighted_sum _ n hx).trans (bernsteinPoly_le n hg x hx)

theorem bernsteinPoly_chebyshev {f : ℝ → ℝ} {M δ ε : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| < δ → |f s - f t| ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinPoly f n x - f x| ≤ ε + (2 * M) / (4 * (n : ℝ) * δ ^ 2) := by
  let c := (2 * M) / δ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hmajor (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      |f t - f x| ≤ ε + c * (t - x) ^ 2 := by
    by_cases h : |t - x| < δ
    · exact (hnear t ht x hx h).trans (le_add_of_nonneg_right (mul_nonneg hc (sq_nonneg _)))
    · have hsq : δ ^ 2 ≤ (t - x) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (le_of_not_gt h) 2
      calc
        |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
        _ ≤ M + M := add_le_add (hf t ht) (hf x hx)
        _ = c * δ ^ 2 := by dsimp [c]; field_simp; ring
        _ ≤ c * (t - x) ^ 2 := mul_le_mul_of_nonneg_left hsq hc
        _ ≤ _ := le_add_of_nonneg_left hε
  calc
    _ ≤ bernsteinPoly (fun t => ε + c * (t - x) ^ 2) n x := error_le_majorant n hx hmajor
    _ = ε + c * ∑ k ∈ range (n + 1), ((k : ℝ) / n - x) ^ 2 * bernsteinBasis n k x := by
      simp only [bernsteinPoly, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
        sum_bernsteinBasis, mul_one]
    _ ≤ ε + c * (1 / (4 * (n : ℝ))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left (bernstein_variance_le hn hx) hc) _
    _ = _ := by dsimp [c]; ring

theorem bernsteinPoly_chebyshev_simplified {f : ℝ → ℝ} {M δ ε : ℝ}
    (hM : 0 ≤ M) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ M)
    (hnear : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |s - t| < δ → |f s - f t| ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinPoly f n x - f x| ≤ ε + M / (2 * (n : ℝ) * δ ^ 2) := by
  apply (bernsteinPoly_chebyshev hM hδ hε hf hnear hn hx).trans_eq
  ring

theorem bernsteinPoly_uniform {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ Set.Icc (0 : ℝ) 1, |bernsteinPoly f n x - f x| < ε := by
  obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf.abs
  have hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t| ≤ |f u| := fun _ ht => hu ht
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε / 2) (half_pos hε)
  simp only [Real.dist_eq] at hnear
  obtain ⟨N, hN⟩ := exists_nat_gt (|f u| / (ε * δ ^ 2))
  refine ⟨max 1 N, fun n hn x hx => ?_⟩
  obtain ⟨hn₁, hnN⟩ := max_le_iff.mp hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsize : |f u| < (n : ℝ) * (ε * δ ^ 2) :=
    (div_lt_iff₀ (by positivity)).mp (hN.trans_le (by exact_mod_cast hnN))
  apply (bernsteinPoly_chebyshev_simplified (abs_nonneg _) hδ (half_pos hε).le hM
    (fun s hs t ht h => (hnear s hs t ht h).le) hn₁ hx).trans_lt
  have : |f u| / (2 * (n : ℝ) * δ ^ 2) < ε / 2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith only [hsize]
  linarith

theorem polynomial_weierstrass {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ x ∈ Set.Icc (0 : ℝ) 1, |p.eval x - f x| < ε := by
  obtain ⟨N, hN⟩ := bernsteinPoly_uniform hf hε
  exact ⟨bernsteinPolynomial f N, fun x hx => by
    rw [eval_bernsteinPolynomial]
    exact hN N le_rfl x hx⟩

theorem bernsteinPoly_lipschitz_variance {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f s - f t| ≤ L * |s - t|)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinPoly f n x - f x| ≤ L * Real.sqrt (x * (1 - x) / n) := by
  let d (k : ℕ) := (k : ℝ) / n - x
  let b (k : ℕ) := bernsteinBasis n k x
  have hb (k : ℕ) : 0 ≤ b k := bernsteinBasis_nonneg n k hx.1 hx.2
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n + 1))
    (r := fun k => |d k| * b k) (fun k _ => hb k)
    (fun k _ => mul_nonneg (sq_nonneg (d k)) (hb k)) (fun k _ => by
      apply le_of_eq
      rw [mul_pow, sq_abs]; ring)
  simp only [b, d, sum_bernsteinBasis, bernstein_variance hn, one_mul] at hcs
  calc
    _ ≤ bernsteinPoly (fun t => L * |t - x|) n x :=
      error_le_majorant n hx (fun t ht => hf t ht x hx)
    _ = L * ∑ k ∈ range (n + 1), |d k| * b k := by simp [bernsteinPoly, d, b, mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hcs) hL

theorem bernsteinPoly_lipschitz_rate {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, |f s - f t| ≤ L * |s - t|)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinPoly f n x - f x| ≤ L / (2 * Real.sqrt n) := by
  have hv := bernstein_variance_le hn hx
  rw [bernstein_variance hn] at hv
  calc
    _ ≤ L * Real.sqrt (x * (1 - x) / n) := bernsteinPoly_lipschitz_variance hL hf hn hx
    _ ≤ L * Real.sqrt (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv) hL
    _ = _ := by
      have hfour : Real.sqrt 4 = 2 := Real.sqrt_eq_cases.mpr (Or.inl ⟨by norm_num, by norm_num⟩)
      rw [Real.sqrt_div zero_le_one, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour,
        Real.sqrt_one, mul_one_div]

def absHalf (t : ℝ) : ℝ := |t - 1 / 2|

theorem absHalf_lipschitz : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    |absHalf s - absHalf t| ≤ 1 * |s - t| := by
  intro s _ t _
  simpa [absHalf] using abs_abs_sub_abs_le_abs_sub (s - 1 / 2) (t - 1 / 2)

theorem absHalf_rate {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |bernsteinPoly absHalf n x - (|x - 1 / 2|)| ≤ 1 / (2 * Real.sqrt n) :=
  bernsteinPoly_lipschitz_rate zero_le_one absHalf_lipschitz hn hx

end

end WeierstrassBernsteinApproximationCore
