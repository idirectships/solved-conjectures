import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Banach Contraction Mapping Theorem, Perturbation Stability, and Newton–Raphson Quadratic Convergence

## Main results

1. **Banach Contraction Mapping Theorem on Complete Metric Spaces:**
   - `IsContraction.apriori_bound`: quantitative a priori error bound
     `dist (f^[n] x₀) x* ≤ k ^ n / (1 - k) * dist x₀ (f x₀)`.
   - `IsContraction.aposteriori_bound`: quantitative a posteriori error bound
     `dist (f^[n + 1] x₀) x* ≤ k / (1 - k) * dist (f^[n] x₀) (f^[n + 1] x₀)`.
   - `banach_contraction_theorem`: existence, uniqueness, convergence of iterates, and both
     quantitative error bounds on any nonempty complete metric space.
   - `contraction_fixedPoint_perturbation`: perturbation stability of fixed points —
     if `f, g` are contractions with constant `k < 1`, fixed points `x_f, x_g`, and
     `∀ x, dist (f x) (g x) ≤ ε`, then `dist x_f x_g ≤ ε / (1 - k)`.
   - `iterate_contraction_unique_fixedPoint`: iterate-contraction corollary (Bryant/Banach,
     special case of Weissinger's theorem) — if `f^[m]` is a contraction for some `m : ℕ`,
     then `f` has a unique fixed point (both existence and uniqueness).

2. **Newton–Raphson Quadratic Convergence on `ℝ`:**
   - `taylor_lagrange_remainder_order_two` & `taylor_quadratic_bound`: exact second-order
     Lagrange remainder identity `f r - f x - f' x * (r - x) = (f'' c / 2) * (r - x) ^ 2`
     and uniform quadratic remainder bound via Cauchy's Mean Value Theorem.
   - `newtonStep_quadratic_error_bound`: one-step quadratic error bound
     `|newtonStep f f' x - r| ≤ (M / (2 * m)) * |x - r| ^ 2`.
   - `newtonIter_mem_Icc_and_bound`, `newtonIter_doubly_exponential_bound` &
     `newtonIter_tendsto_root`: if `q = (M / (2 * m)) * |x₀ - r| < 1` and `|x₀ - r| ≤ δ`,
     then `newtonIter_mem_Icc_and_bound` keeps all iterates in `[r - δ, r + δ]` with
     `|x_n - r| ≤ q ^ (2 ^ n - 1) * |x₀ - r|`, while `newtonIter_doubly_exponential_bound`
     and `newtonIter_tendsto_root` yield `|x_n - r| ≤ (2 * m / M) * q ^ (2 ^ n)` and
     convergence to `r`.

3. **Concrete Heron Square-Root Application (`f(x) = x² - a`):**
   - `heronStep_eq_newtonStep`: Heron's iteration is Newton–Raphson for `x² - a`.
   - `heronIter_sub_sqrt_succ`: exact quadratic convergence identity
     `x_{n+1} - √a = (x_n - √a)² / (2 * x_n)`.
   - `heronIter_relative_error_exact` & `heronIter_tendsto_sqrt`: exact Cayley-transform
     doubly-exponential identity and global convergence for every `x₀ > 0`.
   - `heron_via_newton_quadratic_convergence`: direct instantiation of the general
     Newton–Raphson theorem to `f(x) = x² - a`.
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace BanachContractionNewtonCore

open Filter Set Topology

/-! ## Part 1: Banach Contraction Mapping Theorem and Perturbation Stability -/

section BanachContraction

/-- A contraction mapping with contraction factor `k ∈ [0, 1)` on a pseudo-metric space. -/
def IsContraction {α : Type*} [PseudoMetricSpace α] (f : α → α) (k : ℝ) : Prop :=
  0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (f x) (f y) ≤ k * dist x y

namespace IsContraction

variable {α : Type*} [PseudoMetricSpace α] {f : α → α} {k : ℝ}

lemma nonneg (hf : IsContraction f k) : 0 ≤ k := hf.1

lemma lt_one (hf : IsContraction f k) : k < 1 := hf.2.1

lemma one_sub_pos (hf : IsContraction f k) : 0 < 1 - k := sub_pos.mpr hf.2.1

lemma dist_le (hf : IsContraction f k) (x y : α) : dist (f x) (f y) ≤ k * dist x y :=
  hf.2.2 x y

/-- Bridge from `IsContraction f k` to Mathlib's `ContractingWith`. -/
theorem toContractingWith {β : Type*} [MetricSpace β] {g : β → β} {c : ℝ}
    (hg : IsContraction g c) :
    ContractingWith ⟨c, hg.nonneg⟩ g := by
  refine ⟨?_, ?_⟩
  · exact_mod_cast hg.lt_one
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    exact hg.dist_le x y

/-- Contraction bound on `n`-fold iterates: `dist (f^[n] x) (f^[n] y) ≤ k ^ n * dist x y`. -/
theorem dist_iterate_le (hf : IsContraction f k) (x y : α) :
    ∀ n : ℕ, dist (f^[n] x) (f^[n] y) ≤ k ^ n * dist x y
  | 0 => by simp
  | n + 1 => by
      simp only [Function.iterate_succ_apply', pow_succ']
      calc
        dist (f (f^[n] x)) (f (f^[n] y)) ≤ k * dist (f^[n] x) (f^[n] y) := hf.dist_le _ _
        _ ≤ k * (k ^ n * dist x y) :=
          mul_le_mul_of_nonneg_left (hf.dist_iterate_le x y n) hf.nonneg
        _ = k * k ^ n * dist x y := (mul_assoc _ _ _).symm

/-- Consecutive iterate step bound: `dist (f^[n] x₀) (f^[n + 1] x₀) ≤ k ^ n * dist x₀ (f x₀)`. -/
theorem dist_iterate_succ (hf : IsContraction f k) (x₀ : α) (n : ℕ) :
    dist (f^[n] x₀) (f^[n + 1] x₀) ≤ k ^ n * dist x₀ (f x₀) := by
  rw [Function.iterate_succ_apply]
  exact hf.dist_iterate_le x₀ (f x₀) n

/-- Geometric decay to any fixed point: `dist (f^[n] x₀) x* ≤ k ^ n * dist x₀ x*`. -/
theorem dist_iterate_fixedPoint_le (hf : IsContraction f k) {x_star : α}
    (hfix : f x_star = x_star) (x₀ : α) (n : ℕ) :
    dist (f^[n] x₀) x_star ≤ k ^ n * dist x₀ x_star := by
  have hiter : f^[n] x_star = x_star := Function.iterate_fixed hfix n
  simpa [hiter] using hf.dist_iterate_le x₀ x_star n

/-- Distance to a fixed point is controlled by one-step displacement. -/
theorem dist_le_div_one_sub (hf : IsContraction f k) {x_star : α}
    (hfix : f x_star = x_star) (x : α) :
    dist x x_star ≤ dist x (f x) / (1 - k) := by
  have htri : dist x x_star ≤ dist x (f x) + dist (f x) x_star := dist_triangle _ _ _
  have hstep : dist (f x) x_star ≤ k * dist x x_star := by
    simpa [hfix] using hf.dist_le x x_star
  have hmul : (1 - k) * dist x x_star ≤ dist x (f x) := by linarith
  exact (le_div_iff₀ hf.one_sub_pos).mpr (by linarith)

/-- **Quantitative a priori error bound** for Banach iteration:
`dist (f^[n] x₀) x* ≤ k ^ n / (1 - k) * dist x₀ (f x₀)`. -/
theorem apriori_bound (hf : IsContraction f k) {x_star : α}
    (hfix : f x_star = x_star) (x₀ : α) (n : ℕ) :
    dist (f^[n] x₀) x_star ≤ k ^ n / (1 - k) * dist x₀ (f x₀) := by
  have hkn : 0 ≤ k ^ n := pow_nonneg hf.nonneg n
  calc
    dist (f^[n] x₀) x_star ≤ k ^ n * dist x₀ x_star :=
      hf.dist_iterate_fixedPoint_le hfix x₀ n
    _ ≤ k ^ n * (dist x₀ (f x₀) / (1 - k)) :=
      mul_le_mul_of_nonneg_left (hf.dist_le_div_one_sub hfix x₀) hkn
    _ = k ^ n / (1 - k) * dist x₀ (f x₀) := by ring

/-- **Quantitative a posteriori error bound** for Banach iteration:
`dist (f^[n + 1] x₀) x* ≤ k / (1 - k) * dist (f^[n] x₀) (f^[n + 1] x₀)`. -/
theorem aposteriori_bound (hf : IsContraction f k) {x_star : α}
    (hfix : f x_star = x_star) (x₀ : α) (n : ℕ) :
    dist (f^[n + 1] x₀) x_star ≤ k / (1 - k) * dist (f^[n] x₀) (f^[n + 1] x₀) := by
  have h1 : dist (f^[n + 1] x₀) x_star ≤ k * dist (f^[n] x₀) x_star := by
    rw [Function.iterate_succ_apply']
    simpa [hfix] using hf.dist_le (f^[n] x₀) x_star
  have h2 : dist (f^[n] x₀) x_star ≤
      dist (f^[n] x₀) (f^[n + 1] x₀) + dist (f^[n + 1] x₀) x_star :=
    dist_triangle _ _ _
  have h3 : dist (f^[n + 1] x₀) x_star ≤
      k * (dist (f^[n] x₀) (f^[n + 1] x₀) + dist (f^[n + 1] x₀) x_star) :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hf.nonneg)
  have h4 : (1 - k) * dist (f^[n + 1] x₀) x_star ≤ k * dist (f^[n] x₀) (f^[n + 1] x₀) := by
    linarith
  have h5 : dist (f^[n + 1] x₀) x_star ≤
      (k * dist (f^[n] x₀) (f^[n + 1] x₀)) / (1 - k) :=
    (le_div_iff₀ hf.one_sub_pos).mpr (by linarith)
  simpa [div_mul_eq_mul_div] using h5

/-- Iterates of a contraction converge to any fixed point. -/
theorem tendsto_iterate_fixedPoint (hf : IsContraction f k) {x_star : α}
    (hfix : f x_star = x_star) (x₀ : α) :
    Tendsto (fun n => f^[n] x₀) atTop (nhds x_star) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => hf.dist_iterate_fixedPoint_le hfix x₀ n) ?_
  have hpow : Tendsto (fun n : ℕ => k ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hf.nonneg hf.lt_one
  simpa using hpow.mul_const (dist x₀ x_star)

/-- Uniqueness of fixed points in a metric space. -/
theorem fixedPoint_unique {β : Type*} [MetricSpace β] {g : β → β} {c : ℝ}
    (hg : IsContraction g c) {x y : β} (hx : g x = x) (hy : g y = y) : x = y := by
  have hle : dist x y ≤ c * dist x y := by
    simpa [hx, hy] using hg.dist_le x y
  have hmul : (1 - c) * dist x y ≤ 0 := by linarith
  have hd0 : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hmul hg.one_sub_pos
  exact dist_le_zero.mp hd0

end IsContraction

/-- **Banach Contraction Mapping Theorem** on a nonempty complete metric space,
bundled with uniqueness, convergence from any starting point, and both quantitative
a priori and a posteriori error bounds. -/
theorem banach_contraction_theorem {α : Type*} [MetricSpace α] [CompleteSpace α] [Nonempty α]
    {f : α → α} {k : ℝ} (hf : IsContraction f k) :
    ∃! x_star : α, f x_star = x_star ∧
      (∀ y : α, f y = y → y = x_star) ∧
      (∀ x₀ : α, Tendsto (fun n => f^[n] x₀) atTop (nhds x_star)) ∧
      (∀ (x₀ : α) (n : ℕ), dist (f^[n] x₀) x_star ≤ k ^ n / (1 - k) * dist x₀ (f x₀)) ∧
      (∀ (x₀ : α) (n : ℕ),
        dist (f^[n + 1] x₀) x_star ≤ k / (1 - k) * dist (f^[n] x₀) (f^[n + 1] x₀)) := by
  have hc : ContractingWith ⟨k, hf.nonneg⟩ f := hf.toContractingWith
  let x_star : α := hc.fixedPoint f
  have hfix : f x_star = x_star := hc.fixedPoint_isFixedPt
  refine ⟨x_star, ⟨hfix, fun y hy => hf.fixedPoint_unique hy hfix,
    fun y => hf.tendsto_iterate_fixedPoint hfix y,
    fun y n => hf.apriori_bound hfix y n, fun y n => hf.aposteriori_bound hfix y n⟩, ?_⟩
  rintro y ⟨hy, -, -, -, -⟩
  exact hf.fixedPoint_unique hy hfix

/-- **Pointwise Perturbation Stability of Fixed Points:**
If `f` is a contraction with constant `k < 1` and fixed point `x_f`, and `g` has a fixed point
`x_g` with `dist (f x_g) (g x_g) ≤ ε`, then `dist x_f x_g ≤ ε / (1 - k)`. -/
theorem contraction_fixedPoint_perturbation_at {α : Type*} [PseudoMetricSpace α]
    {f g : α → α} {k ε : ℝ} {x_f x_g : α}
    (hf : IsContraction f k)
    (hxf : f x_f = x_f) (hxg : g x_g = x_g)
    (hpert : dist (f x_g) (g x_g) ≤ ε) :
    dist x_f x_g ≤ ε / (1 - k) := by
  have htri : dist x_f x_g ≤ dist (f x_f) (f x_g) + dist (f x_g) (g x_g) := by
    simpa [hxf, hxg] using dist_triangle (f x_f) (f x_g) (g x_g)
  have hcon : dist (f x_f) (f x_g) ≤ k * dist x_f x_g := hf.dist_le x_f x_g
  have hmul : (1 - k) * dist x_f x_g ≤ ε := by linarith
  exact (le_div_iff₀ hf.one_sub_pos).mpr (by linarith)

/-- **Uniform Perturbation Stability of Fixed Points:**
If `f, g` are contractions with constant `k < 1`, fixed points `x_f, x_g`, and
`∀ x, dist (f x) (g x) ≤ ε`, then `dist x_f x_g ≤ ε / (1 - k)`. -/
theorem contraction_fixedPoint_perturbation {α : Type*} [PseudoMetricSpace α]
    {f g : α → α} {k ε : ℝ} {x_f x_g : α}
    (hf : IsContraction f k) (_hg : IsContraction g k)
    (hxf : f x_f = x_f) (hxg : g x_g = x_g)
    (hpert : ∀ x, dist (f x) (g x) ≤ ε) :
    dist x_f x_g ≤ ε / (1 - k) :=
  contraction_fixedPoint_perturbation_at hf hxf hxg (hpert x_g)

/-- **Iterate-Contraction Corollary (Bryant/Banach, special case of Weissinger's theorem):**
If `f^[m]` is a contraction on a nonempty complete metric space for some `m : ℕ`,
then `f` has a unique fixed point (both existence and uniqueness). -/
theorem iterate_contraction_unique_fixedPoint {α : Type*} [MetricSpace α] [CompleteSpace α]
    [Nonempty α] {f : α → α} {k : ℝ} {m : ℕ}
    (hfm : IsContraction (f^[m]) k) :
    ∃! x_star : α, f x_star = x_star := by
  have hc : ContractingWith ⟨k, hfm.nonneg⟩ (f^[m]) := hfm.toContractingWith
  let x_star : α := hc.fixedPoint (f^[m])
  have hfix_m : (f^[m]) x_star = x_star := hc.fixedPoint_isFixedPt
  have hfix_fm : (f^[m]) (f x_star) = f x_star := by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix_m]
  have hfix : f x_star = x_star := hfm.fixedPoint_unique hfix_fm hfix_m
  refine ⟨x_star, hfix, fun y hy => ?_⟩
  exact hfm.fixedPoint_unique (Function.iterate_fixed hy m) hfix_m

end BanachContraction

/-! ## Part 2: Second-Order Taylor Remainder and Newton–Raphson Quadratic Convergence on `ℝ` -/

section NewtonRaphson

/-- One step of Newton–Raphson iteration: `x ↦ x - f(x) / f'(x)`. -/
noncomputable def newtonStep (f f' : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - f x / f' x

/-- The `n`-th Newton–Raphson iterate starting from `x₀`. -/
noncomputable def newtonIter (f f' : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (newtonStep f f')^[n] x₀

@[simp]
lemma newtonIter_zero (f f' : ℝ → ℝ) (x₀ : ℝ) :
    newtonIter f f' x₀ 0 = x₀ := rfl

lemma newtonIter_succ (f f' : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    newtonIter f f' x₀ (n + 1) = newtonStep f f' (newtonIter f f' x₀ n) :=
  Function.iterate_succ_apply' (newtonStep f f') n x₀

/-- **Second-Order Lagrange Remainder Identity** via Cauchy's Mean Value Theorem:
if `f, f'` are continuous on `[min x r, max x r]` and differentiable on `(min x r, max x r)`
with derivatives `f', f''` and `x ≠ r`, then there exists `c` strictly between `x` and `r` such that
`f r - f x - f' x * (r - x) = (f'' c / 2) * (r - x) ^ 2`. -/
theorem taylor_lagrange_remainder_order_two {f f' f'' : ℝ → ℝ} {x r : ℝ} (hxr : x ≠ r)
    (hf_cont : ContinuousOn f (Icc (min x r) (max x r)))
    (hf'_cont : ContinuousOn f' (Icc (min x r) (max x r)))
    (hf_deriv : ∀ t ∈ Ioo (min x r) (max x r), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (min x r) (max x r), HasDerivAt f' (f'' t) t) :
    ∃ c ∈ Ioo (min x r) (max x r),
      f r - f x - f' x * (r - x) = (f'' c / 2) * (r - x) ^ 2 := by
  let a := min x r
  let b := max x r
  have hab : a < b := by
    rcases lt_or_gt_of_ne hxr with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
  let u : ℝ → ℝ := fun t => f r - f t - f' t * (r - t)
  let v : ℝ → ℝ := fun t => (r - t) ^ 2
  have hu_cont : ContinuousOn u (Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => f r - f t) (Icc a b) :=
      continuousOn_const.sub hf_cont
    have h2 : ContinuousOn (fun t : ℝ => f' t * (r - t)) (Icc a b) :=
      hf'_cont.mul (continuousOn_const.sub continuousOn_id)
    exact h1.sub h2
  have hv_cont : ContinuousOn v (Icc a b) :=
    (continuousOn_const.sub continuousOn_id).pow 2
  have hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (-f'' t * (r - t)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => f r - f s) (-f' t) t :=
      (hf_deriv t ht).const_sub (f r)
    have hsub : HasDerivAt (fun s => r - s) (-1) t :=
      (hasDerivAt_id t).const_sub r
    have h2 : HasDerivAt (fun s => f' s * (r - s)) (f'' t * (r - t) + f' t * (-1)) t :=
      (hf'_deriv t ht).mul hsub
    have h3 : HasDerivAt u (-f' t - (f'' t * (r - t) + f' t * (-1))) t := h1.sub h2
    convert h3 using 1
    ring
  have hv_deriv : ∀ t ∈ Ioo a b, HasDerivAt v (-2 * (r - t)) t := by
    intro t _
    have hsub : HasDerivAt (fun s => r - s) (-1) t :=
      (hasDerivAt_id t).const_sub r
    have hpow : HasDerivAt (fun s => (r - s) ^ 2) (2 * (r - t) ^ (2 - 1) * (-1)) t :=
      hsub.pow 2
    convert hpow using 1
    ring
  -- Apply Rolle's theorem to w(t) = (v b - v a) * u t - (u b - u a) * v t
  let w : ℝ → ℝ := fun t => (v b - v a) * u t - (u b - u a) * v t
  have hw_cont : ContinuousOn w (Icc a b) :=
    (continuousOn_const.mul hu_cont).sub (continuousOn_const.mul hv_cont)
  have hw_eq : w a = w b := by dsimp [w]; ring
  have hw_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt w ((v b - v a) * (-f'' t * (r - t)) - (u b - u a) * (-2 * (r - t))) t :=
    fun t ht => ((hu_deriv t ht).const_mul (v b - v a)).sub ((hv_deriv t ht).const_mul (u b - u a))
  obtain ⟨c, hc, hratio0⟩ := exists_hasDerivAt_eq_zero hab hw_cont hw_eq hw_deriv
  have hratio : (v b - v a) * (-f'' c * (r - c)) = (u b - u a) * (-2 * (r - c)) := by
    linarith
  have hcr : r - c ≠ 0 := by
    rcases lt_or_gt_of_ne hxr with h | h
    · have hc_lt : c < r := by simpa [b, max_eq_right h.le] using hc.2
      linarith
    · have hr_lt : r < c := by simpa [a, min_eq_right h.le] using hc.1
      linarith
  have hur : u r = 0 := by simp [u]
  have hvr : v r = 0 := by simp [v]
  have hprod : v x * (-f'' c * (r - c)) = u x * (-2 * (r - c)) := by
    rcases lt_or_gt_of_ne hxr with h | h
    · have ha : a = x := min_eq_left h.le
      have hb : b = r := max_eq_right h.le
      rw [ha, hb, hur, hvr] at hratio
      linarith
    · have ha : a = r := min_eq_right h.le
      have hb : b = x := max_eq_left h.le
      rw [ha, hb, hur, hvr] at hratio
      linarith
  refine ⟨c, hc, ?_⟩
  have hkey : (r - c) * (2 * u x - f'' c * (r - x) ^ 2) = 0 := by
    have : v x = (r - x) ^ 2 := rfl
    linarith
  have hzero : 2 * u x - f'' c * (r - x) ^ 2 = 0 :=
    (mul_eq_zero.mp hkey).resolve_left hcr
  change u x = (f'' c / 2) * (r - x) ^ 2
  linarith

/-- Uniform quadratic Taylor remainder bound on `[r - δ, r + δ]`. -/
theorem taylor_quadratic_bound {f f' f'' : ℝ → ℝ} {r δ M : ℝ}
    (hδ : 0 ≤ δ)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (r - δ) (r + δ)) :
    |f r - f x - f' x * (r - x)| ≤ (M / 2) * |x - r| ^ 2 := by
  by_cases hxr : x = r
  · subst hxr; simp
  · have hr : r ∈ Icc (r - δ) (r + δ) := ⟨by linarith, by linarith⟩
    have hsub : Icc (min x r) (max x r) ⊆ Icc (r - δ) (r + δ) := by
      intro t ht
      exact ⟨le_trans (le_min hx.1 hr.1) ht.1, le_trans ht.2 (max_le hx.2 hr.2)⟩
    have hsub_oo : Ioo (min x r) (max x r) ⊆ Ioo (r - δ) (r + δ) := by
      intro t ht
      exact ⟨lt_of_le_of_lt (le_min hx.1 hr.1) ht.1, lt_of_lt_of_le ht.2 (max_le hx.2 hr.2)⟩
    obtain ⟨c, hc, hrem⟩ := taylor_lagrange_remainder_order_two hxr
      (hf_cont.mono hsub) (hf'_cont.mono hsub)
      (fun t ht => hf_deriv t (hsub_oo ht)) (fun t ht => hf'_deriv t (hsub_oo ht))
    rw [hrem, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), sq_abs, abs_sq]
    have hsq : (r - x) ^ 2 = (x - r) ^ 2 := by ring
    rw [hsq]
    have hfc : |f'' c| ≤ M := hf''_bound c (hsub_oo hc)
    have h1 : |f'' c| / 2 ≤ M / 2 := div_le_div_of_nonneg_right hfc (by norm_num)
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

/-- **One-Step Newton–Raphson Quadratic Error Bound:**
For `f, f', f'' : ℝ → ℝ` with root `r`, `f` and `f'` continuous on `[r - δ, r + δ]` and
differentiable with derivatives `f'` and `f''` on `(r - δ, r + δ)`, `|f'(t)| ≥ m > 0` on
`[r - δ, r + δ]`, and `|f''(t)| ≤ M` on `(r - δ, r + δ)`, one Newton step satisfies
`|newtonStep f f' x - r| ≤ (M / (2 * m)) * |x - r| ^ 2`. -/
theorem newtonStep_quadratic_error_bound {f f' f'' : ℝ → ℝ} {r δ m M : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM : 0 ≤ M)
    (hroot : f r = 0)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf'_lower : ∀ t ∈ Icc (r - δ) (r + δ), m ≤ |f' t|)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc (r - δ) (r + δ)) :
    |newtonStep f f' x - r| ≤ (M / (2 * m)) * |x - r| ^ 2 := by
  have hf'x_pos : 0 < |f' x| := lt_of_lt_of_le hm (hf'_lower x hx)
  have hf'x_ne : f' x ≠ 0 := abs_pos.mp hf'x_pos
  have hstep_eq : newtonStep f f' x - r = (f r - f x - f' x * (r - x)) / f' x := by
    unfold newtonStep
    rw [hroot]
    field_simp [hf'x_ne]
    ring
  rw [hstep_eq, abs_div]
  have hrem := taylor_quadratic_bound hδ hf_cont hf'_cont hf_deriv hf'_deriv hf''_bound hx
  have hnum : |f r - f x - f' x * (r - x)| / |f' x| ≤
      ((M / 2) * |x - r| ^ 2) / m := by
    calc
      |f r - f x - f' x * (r - x)| / |f' x|
          ≤ ((M / 2) * |x - r| ^ 2) / |f' x| :=
            div_le_div_of_nonneg_right hrem hf'x_pos.le
      _ ≤ ((M / 2) * |x - r| ^ 2) / m :=
            div_le_div_of_nonneg_left (by positivity) hm (hf'_lower x hx)
  calc
    |f r - f x - f' x * (r - x)| / |f' x|
        ≤ ((M / 2) * |x - r| ^ 2) / m := hnum
    _ = (M / (2 * m)) * |x - r| ^ 2 := by ring

/-- Inductive invariance and doubly-exponential error bound (valid for all `M ≥ 0`):
`|x_n - r| ≤ q ^ (2 ^ n - 1) * |x₀ - r|` where `q = (M / (2 * m)) * |x₀ - r| < 1`. -/
theorem newtonIter_mem_Icc_and_bound {f f' f'' : ℝ → ℝ} {r δ m M x₀ : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM : 0 ≤ M)
    (hroot : f r = 0)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf'_lower : ∀ t ∈ Icc (r - δ) (r + δ), m ≤ |f' t|)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    (hx₀ : |x₀ - r| ≤ δ)
    (hq : (M / (2 * m)) * |x₀ - r| < 1) :
    ∀ n : ℕ,
      newtonIter f f' x₀ n ∈ Icc (r - δ) (r + δ) ∧
      |newtonIter f f' x₀ n - r| ≤ ((M / (2 * m)) * |x₀ - r|) ^ (2 ^ n - 1) * |x₀ - r| := by
  set q := (M / (2 * m)) * |x₀ - r|
  have hq0 : 0 ≤ q := by positivity
  intro n
  induction n with
  | zero =>
      simp only [newtonIter_zero, pow_zero, Nat.sub_self, one_mul]
      refine ⟨?_, le_rfl⟩
      have habs := abs_sub_le_iff.mp hx₀
      exact ⟨by linarith, by linarith⟩
  | succ n ih =>
      obtain ⟨hmem_n, hbound_n⟩ := ih
      have hstep : |newtonIter f f' x₀ (n + 1) - r| ≤
          (M / (2 * m)) * |newtonIter f f' x₀ n - r| ^ 2 := by
        rw [newtonIter_succ]
        exact newtonStep_quadratic_error_bound hδ hm hM hroot hf_cont hf'_cont
          hf_deriv hf'_deriv hf'_lower hf''_bound hmem_n
      have hbound_succ : |newtonIter f f' x₀ (n + 1) - r| ≤
          q ^ (2 ^ (n + 1) - 1) * |x₀ - r| := by
        have hsq : |newtonIter f f' x₀ n - r| ^ 2 ≤
            (q ^ (2 ^ n - 1) * |x₀ - r|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hbound_n 2
        have hpow_eq : q * q ^ (2 * (2 ^ n - 1)) = q ^ (2 ^ (n + 1) - 1) := by
          rw [← pow_succ']
          congr 1
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
          omega
        calc
          |newtonIter f f' x₀ (n + 1) - r|
              ≤ (M / (2 * m)) * |newtonIter f f' x₀ n - r| ^ 2 := hstep
          _ ≤ (M / (2 * m)) * (q ^ (2 ^ n - 1) * |x₀ - r|) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = q * q ^ (2 * (2 ^ n - 1)) * |x₀ - r| := by
              rw [mul_pow, ← pow_mul, mul_comm (2 ^ n - 1) 2]
              dsimp [q]
              ring
          _ = q ^ (2 ^ (n + 1) - 1) * |x₀ - r| := by rw [hpow_eq]
      have hle_δ : |newtonIter f f' x₀ (n + 1) - r| ≤ δ := by
        have hqpow : q ^ (2 ^ (n + 1) - 1) ≤ 1 := pow_le_one₀ hq0 hq.le
        calc
          |newtonIter f f' x₀ (n + 1) - r|
              ≤ q ^ (2 ^ (n + 1) - 1) * |x₀ - r| := hbound_succ
          _ ≤ 1 * |x₀ - r| := mul_le_mul_of_nonneg_right hqpow (abs_nonneg _)
          _ = |x₀ - r| := one_mul _
          _ ≤ δ := hx₀
      have habs := abs_sub_le_iff.mp hle_δ
      exact ⟨⟨by linarith, by linarith⟩, hbound_succ⟩

/-- **Exact One-Step Quadratic Bound along the Newton Sequence:**
`|x_{n+1} - r| ≤ (M / (2 * m)) * |x_n - r| ^ 2` for every `n : ℕ`. -/
theorem newtonIter_quadratic_step_bound {f f' f'' : ℝ → ℝ} {r δ m M x₀ : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM : 0 ≤ M)
    (hroot : f r = 0)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf'_lower : ∀ t ∈ Icc (r - δ) (r + δ), m ≤ |f' t|)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    (hx₀ : |x₀ - r| ≤ δ)
    (hq : (M / (2 * m)) * |x₀ - r| < 1) (n : ℕ) :
    |newtonIter f f' x₀ (n + 1) - r| ≤ (M / (2 * m)) * |newtonIter f f' x₀ n - r| ^ 2 := by
  have hmem := (newtonIter_mem_Icc_and_bound hδ hm hM hroot hf_cont hf'_cont
    hf_deriv hf'_deriv hf'_lower hf''_bound hx₀ hq n).1
  rw [newtonIter_succ]
  exact newtonStep_quadratic_error_bound hδ hm hM hroot hf_cont hf'_cont
    hf_deriv hf'_deriv hf'_lower hf''_bound hmem

/-- **Doubly-Exponential Convergence Rate of Newton–Raphson:**
If `M > 0`, `|x₀ - r| ≤ δ`, and `q = (M / (2 * m)) * |x₀ - r| < 1`, then for all `n : ℕ`,
`|newtonIter f f' x₀ n - r| ≤ (2 * m / M) * q ^ (2 ^ n)`. -/
theorem newtonIter_doubly_exponential_bound {f f' f'' : ℝ → ℝ} {r δ m M x₀ : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM : 0 < M)
    (hroot : f r = 0)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf'_lower : ∀ t ∈ Icc (r - δ) (r + δ), m ≤ |f' t|)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    (hx₀ : |x₀ - r| ≤ δ)
    (hq : (M / (2 * m)) * |x₀ - r| < 1) (n : ℕ) :
    |newtonIter f f' x₀ n - r| ≤ (2 * m / M) * ((M / (2 * m)) * |x₀ - r|) ^ (2 ^ n) := by
  have hbound := (newtonIter_mem_Icc_and_bound hδ hm hM.le hroot hf_cont hf'_cont
    hf_deriv hf'_deriv hf'_lower hf''_bound hx₀ hq n).2
  set q := (M / (2 * m)) * |x₀ - r|
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow : q ^ (2 ^ n) = q ^ (2 ^ n - 1) * q := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ]
  have hrhs : (2 * m / M) * q ^ (2 ^ n) = q ^ (2 ^ n - 1) * |x₀ - r| := by
    rw [hpow]
    dsimp [q]
    field_simp [hm.ne', hM.ne']
  rw [hrhs]
  exact hbound

/-- **Convergence of Newton–Raphson Iterates to the Root:**
Under the local quadratic convergence hypotheses, `newtonIter f f' x₀ n → r` as `n → ∞`. -/
theorem newtonIter_tendsto_root {f f' f'' : ℝ → ℝ} {r δ m M x₀ : ℝ}
    (hδ : 0 ≤ δ) (hm : 0 < m) (hM : 0 ≤ M)
    (hroot : f r = 0)
    (hf_cont : ContinuousOn f (Icc (r - δ) (r + δ)))
    (hf'_cont : ContinuousOn f' (Icc (r - δ) (r + δ)))
    (hf_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f (f' t) t)
    (hf'_deriv : ∀ t ∈ Ioo (r - δ) (r + δ), HasDerivAt f' (f'' t) t)
    (hf'_lower : ∀ t ∈ Icc (r - δ) (r + δ), m ≤ |f' t|)
    (hf''_bound : ∀ t ∈ Ioo (r - δ) (r + δ), |f'' t| ≤ M)
    (hx₀ : |x₀ - r| ≤ δ)
    (hq : (M / (2 * m)) * |x₀ - r| < 1) :
    Tendsto (newtonIter f f' x₀) atTop (nhds r) := by
  set q := (M / (2 * m)) * |x₀ - r|
  have hq0 : 0 ≤ q := by positivity
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (g := fun n : ℕ => q ^ n * |x₀ - r|) (fun _ => dist_nonneg) (fun n => ?_) ?_
  · rw [Real.dist_eq]
    have hbound := (newtonIter_mem_Icc_and_bound hδ hm hM hroot hf_cont hf'_cont
      hf_deriv hf'_deriv hf'_lower hf''_bound hx₀ hq n).2
    have hle_exp : n ≤ 2 ^ n - 1 := by
      have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have hpow_le : q ^ (2 ^ n - 1) ≤ q ^ n :=
      pow_le_pow_of_le_one hq0 hq.le hle_exp
    exact hbound.trans (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _))
  · have hpow : Tendsto (fun n : ℕ => q ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq
    simpa using hpow.mul_const |x₀ - r|

end NewtonRaphson

/-! ## Part 3: Concrete Heron Square-Root Application (`f(x) = x² - a`) -/

section HeronSqrt

/-- One step of Heron's method (Babylonian square-root iteration): `x ↦ (x + a / x) / 2`. -/
noncomputable def heronStep (a x : ℝ) : ℝ :=
  (x + a / x) / 2

/-- The `n`-th Heron iterate starting from `x₀`. -/
noncomputable def heronIter (a x₀ : ℝ) (n : ℕ) : ℝ :=
  (heronStep a)^[n] x₀

@[simp]
lemma heronIter_zero (a x₀ : ℝ) : heronIter a x₀ 0 = x₀ := rfl

lemma heronIter_succ (a x₀ : ℝ) (n : ℕ) :
    heronIter a x₀ (n + 1) = heronStep a (heronIter a x₀ n) :=
  Function.iterate_succ_apply' (heronStep a) n x₀

/-- Heron's iteration coincides with Newton–Raphson for `f(x) = x² - a`. -/
theorem heronStep_eq_newtonStep (a : ℝ) {x : ℝ} (hx : x ≠ 0) :
    heronStep a x = newtonStep (fun y => y ^ 2 - a) (fun y => 2 * y) x := by
  unfold heronStep newtonStep
  field_simp [hx]
  ring

/-- **Exact Quadratic Error Identity for Heron's Method:**
For `a ≥ 0` and `x ≠ 0`, `heronStep a x - √a = (x - √a)² / (2 * x)`. -/
theorem heronStep_sub_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0) :
    heronStep a x - Real.sqrt a = (x - Real.sqrt a) ^ 2 / (2 * x) := by
  unfold heronStep
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  field_simp [hx]
  nlinarith [hsq]

/-- Companion identity: `heronStep a x + √a = (x + √a)² / (2 * x)`. -/
theorem heronStep_add_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : x ≠ 0) :
    heronStep a x + Real.sqrt a = (x + Real.sqrt a) ^ 2 / (2 * x) := by
  unfold heronStep
  have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  field_simp [hx]
  nlinarith [hsq]

/-- For `a ≥ 0` and `x > 0`, one Heron step overshoots or hits `√a`: `√a ≤ heronStep a x`. -/
theorem heronStep_ge_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 < x) :
    Real.sqrt a ≤ heronStep a x := by
  have h := heronStep_sub_sqrt ha hx.ne'
  have hnn : 0 ≤ (x - Real.sqrt a) ^ 2 / (2 * x) := by positivity
  linarith

/-- For `a > 0` and `x > 0`, `heronStep a x > 0`. -/
theorem heronStep_pos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    0 < heronStep a x :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr ha) (heronStep_ge_sqrt ha.le hx)

/-- All Heron iterates remain strictly positive when `a > 0` and `x₀ > 0`. -/
theorem heronIter_pos {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀) :
    ∀ n : ℕ, 0 < heronIter a x₀ n
  | 0 => hx₀
  | n + 1 => by
      rw [heronIter_succ]
      exact heronStep_pos ha (heronIter_pos ha hx₀ n)

/-- **Exact Quadratic Convergence Identity along the Heron Sequence:**
`heronIter a x₀ (n + 1) - √a = (heronIter a x₀ n - √a)² / (2 * heronIter a x₀ n)`. -/
theorem heronIter_sub_sqrt_succ {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀) (n : ℕ) :
    heronIter a x₀ (n + 1) - Real.sqrt a =
      (heronIter a x₀ n - Real.sqrt a) ^ 2 / (2 * heronIter a x₀ n) := by
  rw [heronIter_succ]
  exact heronStep_sub_sqrt ha.le (heronIter_pos ha hx₀ n).ne'

/-- **Exact Cayley-Transform Doubly-Exponential Identity for Heron's Method:**
For `a > 0` and `x₀ > 0`, the relative error satisfies the exact formula
`(x_n - √a) / (x_n + √a) = ((x₀ - √a) / (x₀ + √a)) ^ (2 ^ n)`. -/
theorem heronIter_relative_error_exact {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀) :
    ∀ n : ℕ,
      (heronIter a x₀ n - Real.sqrt a) / (heronIter a x₀ n + Real.sqrt a) =
        ((x₀ - Real.sqrt a) / (x₀ + Real.sqrt a)) ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
      have hxn : 0 < heronIter a x₀ n := heronIter_pos ha hx₀ n
      have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
      have hsum_pos : 0 < heronIter a x₀ n + Real.sqrt a := by linarith
      have hsub := heronStep_sub_sqrt ha.le hxn.ne'
      have hadd := heronStep_add_sqrt ha.le hxn.ne'
      rw [heronIter_succ, hsub, hadd]
      have hdiv :
          ((heronIter a x₀ n - Real.sqrt a) ^ 2 / (2 * heronIter a x₀ n)) /
          ((heronIter a x₀ n + Real.sqrt a) ^ 2 / (2 * heronIter a x₀ n)) =
          ((heronIter a x₀ n - Real.sqrt a) / (heronIter a x₀ n + Real.sqrt a)) ^ 2 := by
        field_simp [hxn.ne', hsum_pos.ne']
      rw [hdiv, heronIter_relative_error_exact ha hx₀ n, ← pow_mul, ← pow_succ]

/-- **Global Convergence of Heron's Square-Root Iteration:**
For every `a > 0` and every starting point `x₀ > 0`, `heronIter a x₀ n → √a` as `n → ∞`. -/
theorem heronIter_tendsto_sqrt {a x₀ : ℝ} (ha : 0 < a) (hx₀ : 0 < x₀) :
    Tendsto (heronIter a x₀) atTop (nhds (Real.sqrt a)) := by
  set r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  set ρ := (x₀ - r) / (x₀ + r)
  have hρ_lt : |ρ| < 1 := by
    rw [abs_div, abs_of_pos (by linarith : 0 < x₀ + r), div_lt_one (by linarith)]
    rw [abs_lt]
    constructor <;> linarith
  have hρ_pow : Tendsto (fun n : ℕ => ρ ^ (2 ^ n)) atTop (nhds 0) := by
    have hpow : Tendsto (fun k : ℕ => ρ ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_abs_lt_one hρ_lt
    have hmono : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    exact hpow.comp hmono
  have hformula : ∀ n : ℕ, heronIter a x₀ n = r * ((1 + ρ ^ (2 ^ n)) / (1 - ρ ^ (2 ^ n))) := by
    intro n
    have hrel := heronIter_relative_error_exact ha hx₀ n
    have hxn : 0 < heronIter a x₀ n := heronIter_pos ha hx₀ n
    have hden : heronIter a x₀ n + r ≠ 0 := by linarith
    have h1sub : 1 - ρ ^ (2 ^ n) ≠ 0 := by
      have hlt : |ρ ^ (2 ^ n)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) hρ_lt (by positivity)
      have := (abs_lt.mp hlt).2
      linarith
    have hcross : heronIter a x₀ n - r = ρ ^ (2 ^ n) * (heronIter a x₀ n + r) :=
      (div_eq_iff hden).mp hrel
    field_simp [h1sub]
    linarith
  have hlim : Tendsto (fun n : ℕ => r * ((1 + ρ ^ (2 ^ n)) / (1 - ρ ^ (2 ^ n)))) atTop (nhds r) := by
    have hnum : Tendsto (fun n : ℕ => 1 + ρ ^ (2 ^ n)) atTop (nhds (1 + 0)) :=
      tendsto_const_nhds.add hρ_pow
    have hden : Tendsto (fun n : ℕ => 1 - ρ ^ (2 ^ n)) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hρ_pow
    have hquot : Tendsto (fun n : ℕ => (1 + ρ ^ (2 ^ n)) / (1 - ρ ^ (2 ^ n))) atTop
        (nhds ((1 + 0) / (1 - 0))) :=
      hnum.div hden (by norm_num)
    simpa using tendsto_const_nhds.mul hquot
  exact hlim.congr (fun n => (hformula n).symm)

/-- **Direct Instantiation of General Newton–Raphson to `f(x) = x² - a`:**
On `[√a - δ, √a + δ]` with `0 ≤ δ < √a`, `m = 2 * (√a - δ)`, and `M = 2`,
the general Newton–Raphson theorem gives doubly-exponential convergence
`|newtonIter (x² - a) (2x) x₀ n - √a| ≤ (2 * (√a - δ)) * (|x₀ - √a| / (2 * (√a - δ))) ^ (2 ^ n)`. -/
theorem heron_via_newton_quadratic_convergence {a δ x₀ : ℝ}
    (ha : 0 < a) (hδ0 : 0 ≤ δ) (hδ : δ < Real.sqrt a)
    (hx₀ : |x₀ - Real.sqrt a| ≤ δ)
    (hq : (2 / (2 * (2 * (Real.sqrt a - δ)))) * |x₀ - Real.sqrt a| < 1) :
    (∀ n : ℕ,
      |newtonIter (fun x => x ^ 2 - a) (fun x => 2 * x) x₀ n - Real.sqrt a| ≤
        (2 * (2 * (Real.sqrt a - δ)) / 2) *
          ((2 / (2 * (2 * (Real.sqrt a - δ)))) * |x₀ - Real.sqrt a|) ^ (2 ^ n)) ∧
    Tendsto (newtonIter (fun x => x ^ 2 - a) (fun x => 2 * x) x₀) atTop (nhds (Real.sqrt a)) := by
  let f : ℝ → ℝ := fun x => x ^ 2 - a
  let f' : ℝ → ℝ := fun x => 2 * x
  let f'' : ℝ → ℝ := fun _ => 2
  have hm : 0 < 2 * (Real.sqrt a - δ) := by linarith
  have hM : (0 : ℝ) < 2 := by norm_num
  have hroot : f (Real.sqrt a) = 0 := by simp [f, Real.sq_sqrt ha.le]
  have hf_cont : ContinuousOn f (Icc (Real.sqrt a - δ) (Real.sqrt a + δ)) :=
    ((continuous_pow 2).sub continuous_const).continuousOn
  have hf'_cont : ContinuousOn f' (Icc (Real.sqrt a - δ) (Real.sqrt a + δ)) :=
    (continuous_const.mul continuous_id).continuousOn
  have hf_deriv : ∀ t ∈ Ioo (Real.sqrt a - δ) (Real.sqrt a + δ), HasDerivAt f (f' t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t ^ (2 - 1)) t := hasDerivAt_pow 2 t
    simpa [f, f'] using h1.sub_const a
  have hf'_deriv : ∀ t ∈ Ioo (Real.sqrt a - δ) (Real.sqrt a + δ), HasDerivAt f' (f'' t) t := by
    intro t _
    simpa [f', f''] using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hf'_lower : ∀ t ∈ Icc (Real.sqrt a - δ) (Real.sqrt a + δ),
      2 * (Real.sqrt a - δ) ≤ |f' t| := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht.1
    rw [abs_of_pos (by linarith : 0 < 2 * t)]
    linarith [ht.1]
  have hf''_bound : ∀ t ∈ Ioo (Real.sqrt a - δ) (Real.sqrt a + δ), |f'' t| ≤ 2 := by
    intro _ _
    simp [f'']
  exact ⟨fun n => newtonIter_doubly_exponential_bound hδ0 hm hM hroot hf_cont hf'_cont
      hf_deriv hf'_deriv hf'_lower hf''_bound hx₀ hq n,
    newtonIter_tendsto_root hδ0 hm hM.le hroot hf_cont hf'_cont
      hf_deriv hf'_deriv hf'_lower hf''_bound hx₀ hq⟩

end HeronSqrt

end BanachContractionNewtonCore
