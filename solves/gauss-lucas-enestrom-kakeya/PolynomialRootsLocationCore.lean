import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
# Location of polynomial roots

Self-contained complex and real polynomial root-location theorems:
- `logDeriv_eq_sum_roots`: polynomial logarithmic derivative `P' / P` as a sum of simple poles.
- `gauss_lucas` and real-rooted derivative corollaries (`real_rooted_derivative_roots_in_Icc`,
  `real_rooted_derivative_is_real`, `real_splits_derivative_roots_in_Icc`): self-contained proof
  via barycentric `Finset.centerMass`.
- Cauchy upper, monic, and lower root bounds (`cauchy_root_bound_sup_lt`, `cauchy_root_bound`,
  `cauchy_monic_root_bound`, `cauchy_lower_root_bound_lt`).
- Uniform Fujiwara-type root bounds (`fujiwara_root_bound_lt`, `fujiwara_root_bound`).
- Eneström–Kakeya (`enestrom_kakeya`), reversed (`enestrom_kakeya_reversed`), and two-sided
  annulus (`enestrom_kakeya_annulus`) root localization.

References: Gauss (1836), Lucas (1874), Cauchy (1829), Fujiwara (1916), Eneström (1893),
Kakeya (1912).
-/

namespace PolynomialRootsLocationCore

noncomputable section

open Polynomial Finset
open scoped ComplexConjugate NNReal

/-- Away from the zeros of `P`, the polynomial logarithmic derivative `P'(z) / P(z)` equals the
sum of simple fractions `(z - r)⁻¹` over the roots `r` counted with multiplicity. -/
theorem logDeriv_eq_sum_roots {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (hz : P.eval z ≠ 0) :
    P.derivative.eval z / P.eval z = (P.roots.map fun r => (z - r)⁻¹).sum := by
  classical
  have hs := IsAlgClosed.splits P
  apply (div_eq_iff hz).2
  -- Expand the differentiated product and cancel the factor indexed by each root.
  rw [mul_comm, hs.eval_derivative, hs.eval_eq_prod_roots]
  simp only [← Multiset.sum_map_mul_left, mul_assoc]
  congrm Multiset.sum $(Multiset.map_congr rfl fun r hr => ?_)
  have hzr : z - r ≠ 0 := sub_ne_zero.mpr fun e =>
    hz (e ▸ (mem_roots hP).mp hr)
  rw [← Multiset.prod_map_erase hr]
  field_simp

/-- Self-contained Gauss–Lucas theorem: every critical point of a nonconstant complex polynomial
belongs to the convex hull of its roots (proved directly via `Finset.centerMass`). -/
theorem gauss_lucas {P : Polynomial ℂ} (hP : 0 < P.natDegree) {z : ℂ}
    (hz : P.derivative.eval z = 0) : z ∈ convexHull ℝ (P.roots.toFinset : Set ℂ) := by
  classical
  have hne : P ≠ 0 := by rintro rfl; simp at hP
  by_cases he : P.eval z = 0
  · exact subset_convexHull ℝ _ (Multiset.mem_toFinset.mpr ((mem_roots hne).2 he))
  let s := P.roots.toFinset
  let w (r : ℂ) : ℝ := P.roots.count r / ‖z - r‖ ^ 2
  have hsep (r : ℂ) (hr : r ∈ s) : z - r ≠ 0 := by
    refine sub_ne_zero.mpr fun e => he (e ▸ ?_)
    exact (mem_roots hne).1 (Multiset.mem_toFinset.1 hr)
  have hw (r : ℂ) (hr : r ∈ s) : 0 < w r := by
    exact div_pos (Nat.cast_pos.mpr (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hr)))
      (sq_pos_of_pos (norm_pos_iff.mpr (hsep r hr)))
  have hs : s.Nonempty := Multiset.toFinset_nonempty.mpr
    ((IsAlgClosed.splits P).roots_ne_zero hP.ne')
  have hsum := Finset.sum_pos hw hs
  have hbalance : ∑ r ∈ s, w r • (z - r) = 0 := calc
    _ = conj (∑ r ∈ s, P.roots.count r • (z - r)⁻¹) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have := hsep r hr
      simp [w, ← Complex.conj_mul', field]
    _ = conj ((P.roots.map fun r => (z - r)⁻¹).sum) := by
      rw [← Finset.sum_multiset_map_count]
    _ = 0 := by rw [← logDeriv_eq_sum_roots hne he, hz]; simp
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    sub_eq_zero] at hbalance
  have hcenter : s.centerMass w id = z := by
    rw [Finset.centerMass]
    change (∑ r ∈ s, w r)⁻¹ • (∑ r ∈ s, w r • r) = z
    rw [← hbalance, inv_smul_smul₀ hsum.ne']
  rw [← hcenter]
  exact s.centerMass_mem_convexHull (fun r hr => (hw r hr).le) hsum (fun _ hr => hr)

private theorem critical_mem {P : Polynomial ℂ} (hP : 0 < P.natDegree)
    {s : Set ℂ} (hs : Convex ℝ s) (hroots : ∀ r ∈ P.roots, r ∈ s)
    {z : ℂ} (hz : z ∈ P.derivative.roots) : z ∈ s :=
  convexHull_min (fun r hr => hroots r (Multiset.mem_toFinset.mp hr)) hs
    (gauss_lucas hP (isRoot_of_mem_roots hz))

/-- A real interval containing all roots also contains all derivative roots. -/
theorem real_rooted_derivative_roots_in_Icc {P : Polynomial ℂ} (hP : 0 < P.natDegree)
    {a b : ℝ} (h : ∀ r ∈ P.roots, r.im = 0 ∧ a ≤ r.re ∧ r.re ≤ b)
    {z : ℂ} (hz : z ∈ P.derivative.roots) : z.im = 0 ∧ a ≤ z.re ∧ z.re ≤ b :=
  critical_mem hP (((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm).inter
    ((convex_Icc a b).linear_preimage Complex.reLm)) h hz

/-- Differentiation preserves real-rootedness. -/
theorem real_rooted_derivative_is_real {P : Polynomial ℂ} (hP : 0 < P.natDegree)
    (h : ∀ r ∈ P.roots, r.im = 0) {z : ℂ} (hz : z ∈ P.derivative.roots) : z.im = 0 :=
  critical_mem hP ((convex_singleton (0 : ℝ)).linear_preimage Complex.imLm) h hz

/-- If a nonconstant real polynomial `P` splits over `ℝ` and all its roots lie in `[a, b]`,
then all roots of `P'` also lie in `[a, b]`. -/
theorem real_splits_derivative_roots_in_Icc {P : Polynomial ℝ} (hP : 0 < P.natDegree)
    (hs : P.Splits) {a b : ℝ} (h : ∀ r ∈ P.roots, a ≤ r ∧ r ≤ b)
    {x : ℝ} (hx : x ∈ P.derivative.roots) : a ≤ x ∧ x ≤ b := by
  let f := Complex.ofRealHom
  have hd : 0 < (P.map f).natDegree := by rwa [natDegree_map]
  have hm : (x : ℂ) ∈ (P.map f).derivative.roots := by
    rw [derivative_map]
    exact (mem_roots_map_of_injective f.injective (ne_zero_of_mem_roots hx)).2
      (by change P.derivative.eval₂ f (f x) = 0
          rw [eval₂_hom, (isRoot_of_mem_roots hx).eq_zero, map_zero])
  apply (real_rooted_derivative_roots_in_Icc hd (a := a) (b := b) ?_ hm).2
  intro r hr
  rw [hs.roots_map, Multiset.mem_map] at hr
  obtain ⟨t, ht, rfl⟩ := hr
  exact ⟨rfl, h t ht⟩

/-- The maximum of the lower coefficient norms divided by the leading norm.
Evaluates to `0` when `P = 0` or `P` is constant (empty range). -/
def cauchyRatioMax (P : Polynomial ℂ) : ℝ :=
  ((range P.natDegree).sup (fun k => ‖P.coeff k‖₊ / ‖P.leadingCoeff‖₊) : ℝ≥0)

/-- Cauchy's strict estimate `‖z‖ < 1 + cauchyRatioMax P`, including monomials (where
`cauchyRatioMax P = 0` gives `‖z‖ < 1`). -/
theorem cauchy_root_bound_sup_lt {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (hz : P.eval z = 0) : ‖z‖ < 1 + cauchyRatioMax P := by
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hP hz
  rw [Polynomial.cauchyBound, NNReal.finset_sup_div, add_comm] at h
  unfold cauchyRatioMax
  exact_mod_cast h

/-- Cauchy's root bound with the explicit finite maximum. -/
theorem cauchy_root_bound_sup {P : Polynomial ℂ} (hP : P ≠ 0) {z : ℂ}
    (hz : P.eval z = 0) : ‖z‖ ≤ 1 + cauchyRatioMax P :=
  (cauchy_root_bound_sup_lt hP hz).le

/-- A uniform upper bound on the coefficient ratios gives a strict root bound `‖z‖ < 1 + M`.
This also holds when the ratio bound is zero. -/
theorem cauchy_root_bound_lt {P : Polynomial ℂ} (hP : P ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k < P.natDegree, ‖P.coeff k‖ / ‖P.leadingCoeff‖ ≤ M)
    {z : ℂ} (hz : P.eval z = 0) : ‖z‖ < 1 + M := by
  have hm : (range P.natDegree).sup (fun k => ‖P.coeff k‖₊ / ‖P.leadingCoeff‖₊) ≤
      (⟨M, hM⟩ : ℝ≥0) := by
    apply Finset.sup_le
    intro k hk
    exact_mod_cast h k (mem_range.mp hk)
  have hmax : cauchyRatioMax P ≤ M := hm
  exact (cauchy_root_bound_sup_lt hP hz).trans_le (add_le_add_right hmax 1)

/-- Cauchy's non-strict upper bound `‖z‖ ≤ 1 + M` for a nonzero polynomial. -/
theorem cauchy_root_bound {P : Polynomial ℂ} (hP : P ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k < P.natDegree, ‖P.coeff k‖ / ‖P.leadingCoeff‖ ≤ M)
    {z : ℂ} (hz : P.eval z = 0) : ‖z‖ ≤ 1 + M :=
  (cauchy_root_bound_lt hP hM h hz).le

/-- For a monic polynomial only the norms of the lower coefficients are needed. -/
theorem cauchy_monic_root_bound {P : Polynomial ℂ} (hP : P.Monic) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k < P.natDegree, ‖P.coeff k‖ ≤ M) {z : ℂ} (hz : P.eval z = 0) :
    ‖z‖ ≤ 1 + M :=
  cauchy_root_bound hP.ne_zero hM (by simpa [hP.leadingCoeff] using h) hz

private theorem reciprocal_root {K : Type*} [Field K] {P : Polynomial K} (f : K →+* ℂ)
    {z : ℂ} (hne : z ≠ 0) (hz : P.eval₂ f z = 0) : P.reverse.eval₂ f z⁻¹ = 0 := by
  let := invertibleOfNonzero hne
  simpa only [invOf_eq_inv] using (eval₂_reverse_eq_zero_iff f z P).2 hz

/-- Applying Cauchy's estimate to the reciprocal polynomial gives the strict lower bound
`‖P.coeff 0‖ / (‖P.coeff 0‖ + M) < ‖z‖` on every root `z`. -/
theorem cauchy_lower_root_bound_lt {P : Polynomial ℂ} (h₀ : P.coeff 0 ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, 1 ≤ k → ‖P.coeff k‖ ≤ M)
    {z : ℂ} (hz : P.eval z = 0) : ‖P.coeff 0‖ / (‖P.coeff 0‖ + M) < ‖z‖ := by
  have hn := norm_pos_iff.mpr h₀
  have hp : P ≠ 0 := by rintro rfl; simp at h₀
  have hzne : z ≠ 0 := by rintro rfl; exact h₀ (P.coeff_zero_eq_eval_zero.trans hz)
  have hz' : P.reverse.eval z⁻¹ = 0 := reciprocal_root (RingHom.id ℂ) hzne hz
  have hc := cauchy_root_bound_lt (P := P.reverse) (by simpa using hp)
    (div_nonneg hM hn.le) (fun k hk => by
      have hk' := hk.trans_le P.reverse_natDegree_le
      rw [reverse_leadingCoeff, trailingCoeff_eq_coeff_zero h₀, coeff_reverse, revAt_le hk'.le]
      exact div_le_div_of_nonneg_right (h _ (by omega)) hn.le) hz'
  rw [norm_inv] at hc
  have hzn := norm_pos_iff.mpr hzne
  rw [div_lt_iff₀ (by positivity : 0 < ‖P.coeff 0‖ + M)]
  field_simp at hc
  nlinarith only [hc]

/-- Cauchy's lower root bound `‖P.coeff 0‖ / (‖P.coeff 0‖ + M) ≤ ‖z‖` in non-strict form. -/
theorem cauchy_lower_root_bound {P : Polynomial ℂ} (h₀ : P.coeff 0 ≠ 0)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ k, 1 ≤ k → ‖P.coeff k‖ ≤ M)
    {z : ℂ} (hz : P.eval z = 0) : ‖P.coeff 0‖ / (‖P.coeff 0‖ + M) ≤ ‖z‖ :=
  (cauchy_lower_root_bound_lt h₀ hM h hz).le

/-- Rescaling the variable preserves degree for a nonzero scale. -/
private theorem scale_natDegree {K : Type*} [Field K] (P : Polynomial K)
    {c : K} (hc : c ≠ 0) : (P.comp (C c * X)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_C_mul hc, natDegree_X, mul_one]

/-- Uniform Fujiwara-type strict bound `‖z‖ < 2 * R` when `‖a_{n-k} / a_n‖ ≤ R ^ k` for all
`1 ≤ k ≤ n` (without the sharpened `1/2` factor on `a₀`), proved by applying Cauchy's estimate
with ratio `1` to the rescaled polynomial `P(R X)`. -/
theorem fujiwara_root_bound_lt {P : Polynomial ℂ} (hP : P ≠ 0) {R : ℝ} (hR : 0 < R)
    (h : ∀ k ∈ Finset.Icc 1 P.natDegree,
      ‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖ ≤ R ^ k)
    {z : ℂ} (hz : P.eval z = 0) : ‖z‖ < 2 * R := by
  let Q := P.comp (C (R : ℂ) * X)
  have hr : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hd : Q.natDegree = P.natDegree := scale_natDegree P hr
  have hl : Q.leadingCoeff = P.leadingCoeff * (R : ℂ) ^ P.natDegree := by
    simp only [leadingCoeff, hd, Q, comp_C_mul_X_coeff]
  have hl' : Q.leadingCoeff ≠ 0 :=
    hl ▸ mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero _ hr)
  have hroot : Q.eval (z / R) = 0 := by simp [Q, eval_comp, mul_div_cancel₀ z hr, hz]
  have hb := cauchy_root_bound_lt (leadingCoeff_ne_zero.mp hl') zero_le_one (fun i hi => by
    rw [hd] at hi
    have hh := h (P.natDegree - i) (Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le ..⟩)
    rw [Nat.sub_sub_self hi.le,
      div_le_iff₀ (norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hP))] at hh
    rw [div_le_one (norm_pos_iff.mpr hl'), hl]
    simp only [Q, comp_C_mul_X_coeff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
    calc
      _ ≤ (R ^ (P.natDegree - i) * ‖P.leadingCoeff‖) * R ^ i := by gcongr
      _ = _ := by rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel hi.le, mul_comm]) hroot
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_lt_iff₀ hR] at hb
  linarith only [hb]

/-- Uniform Fujiwara-type non-strict bound `‖z‖ ≤ 2 * R`, including the degenerate scale `R = 0`
(without the sharpened `1/2` factor on `a₀`). -/
theorem fujiwara_root_bound {P : Polynomial ℂ} (hP : P ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ k ∈ Finset.Icc 1 P.natDegree,
      ‖P.coeff (P.natDegree - k)‖ / ‖P.leadingCoeff‖ ≤ R ^ k)
    {z : ℂ} (hz : P.eval z = 0) : ‖z‖ ≤ 2 * R := by
  by_contra! hlt
  have ht : 0 < ‖z‖ / 2 := by linarith
  have hb := fujiwara_root_bound_lt hP ht (fun k hk =>
    (h k hk).trans (pow_le_pow_left₀ hR (by linarith) k)) hz
  linarith

/-- Multiplying a finite power series by `1 - z` takes successive
differences of the coefficients and produces one final boundary term. -/
private theorem difference_identity (a : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    (1 - z) * (∑ k ∈ range (n + 1), a k * z ^ k) =
      a 0 + (∑ k ∈ range n, (a (k + 1) - a k) * z ^ (k + 1)) - a n * z ^ (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ (n := n + 1), mul_add, ih, sum_range_succ (n := n)]
    ring

/-- A positive constant coefficient and nondecreasing coefficients put all
complex roots in the closed unit disk (Eneström–Kakeya). -/
theorem enestrom_kakeya {P : Polynomial ℝ} (h₀ : 0 < P.coeff 0)
    (h : ∀ k < P.natDegree, P.coeff k ≤ P.coeff (k + 1))
    {z : ℂ} (hz : aeval z P = 0) : ‖z‖ ≤ 1 := by
  by_contra! hout
  let n := P.natDegree
  let d (k : ℕ) := P.coeff (k + 1) - P.coeff k
  have hd (k : ℕ) (hk : k ∈ range n) : 0 ≤ d k := sub_nonneg.mpr (h k (mem_range.mp hk))
  have htel : P.coeff 0 + ∑ k ∈ range n, d k = P.coeff n := by
    rw [show (∑ k ∈ range n, d k) = P.coeff n - P.coeff 0 from sum_range_sub P.coeff n]
    ring
  have hn : 0 < P.coeff n := htel ▸ add_pos_of_pos_of_nonneg h₀ (sum_nonneg hd)
  have hid := difference_identity (fun k => (P.coeff k : ℂ)) z n
  have he : (∑ k ∈ range (n + 1), (P.coeff k : ℂ) * z ^ k) = 0 := by
    simpa only [n, aeval_eq_sum_range, Complex.real_smul] using hz
  rw [he, mul_zero, eq_comm, sub_eq_zero] at hid
  have hzpow : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hout.le
  have hb : P.coeff n * ‖z‖ ^ (n + 1) ≤ P.coeff n * ‖z‖ ^ n := calc
    _ = ‖(P.coeff n : ℂ) * z ^ (n + 1)‖ := by simp [abs_of_pos hn]
    _ ≤ ‖(P.coeff 0 : ℂ)‖ +
        ‖∑ k ∈ range n, (d k : ℂ) * z ^ (k + 1)‖ := by
      rw [← hid]
      simpa only [d, Complex.ofReal_sub] using norm_add_le (P.coeff 0 : ℂ)
        (∑ k ∈ range n, (d k : ℂ) * z ^ (k + 1))
    _ ≤ P.coeff 0 * ‖z‖ ^ n + ∑ k ∈ range n, d k * ‖z‖ ^ n := by
      apply add_le_add
      · simpa [abs_of_pos h₀] using (le_mul_of_one_le_right h₀.le hzpow)
      · apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro k hk
        simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd k hk)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hout.le (mem_range.mp hk)) (hd k hk)
    _ = _ := by rw [← sum_mul, ← add_mul, htel]
  rw [pow_succ, ← mul_assoc] at hb
  exact (lt_mul_of_one_lt_right (mul_pos hn (pow_pos (zero_lt_one.trans hout) n)) hout).not_ge hb

/-- Reversing nonincreasing coefficients puts all roots outside the open
unit disk. -/
theorem enestrom_kakeya_reversed {P : Polynomial ℝ} (hn : 0 < P.coeff P.natDegree)
    (h : ∀ k < P.natDegree, P.coeff (k + 1) ≤ P.coeff k)
    {z : ℂ} (hz : aeval z P = 0) : 1 ≤ ‖z‖ := by
  have hdown (k : ℕ) (hk : k ≤ P.natDegree) : P.coeff k ≤ P.coeff 0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (h k hk).trans (ih (by omega))
  have hc := hn.trans_le (hdown _ le_rfl)
  have hne : z ≠ 0 := by
    rintro rfl
    rw [aeval_def, eval₂_at_zero] at hz
    change (P.coeff 0 : ℂ) = 0 at hz
    exact hc.ne' (Complex.ofReal_eq_zero.mp hz)
  have hz' : aeval z⁻¹ P.reverse = 0 := reciprocal_root (algebraMap ℝ ℂ) hne hz
  have hb := enestrom_kakeya (P := P.reverse)
    (by simpa only [coeff_zero_reverse, leadingCoeff] using hn)
    (fun k hk => by
      have hkn := hk.trans_le P.reverse_natDegree_le
      rw [coeff_reverse, coeff_reverse, revAt_le hkn.le, revAt_le hkn]
      rw [show P.natDegree - k = P.natDegree - (k + 1) + 1 by omega]
      exact h _ (by omega)) hz'
  rw [norm_inv, inv_le_one₀ (norm_pos_iff.mpr hne)] at hb
  exact hb

/-- A positive change of variable sends a root to the corresponding scaled root. -/
private theorem scaled_aeval_zero {P : Polynomial ℝ} {z : ℂ} (hz : aeval z P = 0)
    {t : ℝ} (ht : 0 < t) : aeval (z / t) (P.comp (C t * X)) = 0 := by
  have hne : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [aeval_comp, map_mul, aeval_C, aeval_X]
  change aeval ((t : ℂ) * (z / t)) P = 0
  rwa [mul_div_cancel₀ z hne]

/-- Two-sided bounds on adjacent coefficient ratios confine all roots to
the closed annulus of inner radius `r` and outer radius `R`. -/
theorem enestrom_kakeya_annulus {P : Polynomial ℝ} (hpos : ∀ k ≤ P.natDegree, 0 < P.coeff k)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : ∀ k < P.natDegree,
      r * P.coeff (k + 1) ≤ P.coeff k ∧ P.coeff k ≤ R * P.coeff (k + 1))
    {z : ℂ} (hz : aeval z P = 0) : r ≤ ‖z‖ ∧ ‖z‖ ≤ R := by
  constructor
  · have hb := enestrom_kakeya_reversed (P := P.comp (C r * X))
      (by rw [scale_natDegree P hr.ne', comp_C_mul_X_coeff]
          exact mul_pos (hpos _ le_rfl) (pow_pos hr _))
      (fun k hk => by
        rw [scale_natDegree P hr.ne'] at hk
        simp only [comp_C_mul_X_coeff, pow_succ]
        calc
          _ = (r * P.coeff (k + 1)) * r ^ k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (h k hk).1 (pow_nonneg hr.le k))
      (scaled_aeval_zero hz hr)
    simpa [norm_div, abs_of_pos hr, le_div_iff₀ hr] using hb
  · have hb := enestrom_kakeya (P := P.comp (C R * X))
      (by simpa using hpos 0 (Nat.zero_le _))
      (fun k hk => by
        rw [scale_natDegree P hR.ne'] at hk
        simp only [comp_C_mul_X_coeff, pow_succ]
        calc
          _ ≤ (R * P.coeff (k + 1)) * R ^ k :=
            mul_le_mul_of_nonneg_right (h k hk).2 (pow_nonneg hR.le k)
          _ = _ := by ring)
      (scaled_aeval_zero hz hR)
    simpa [norm_div, abs_of_pos hR, div_le_iff₀ hR] using hb

end

end PolynomialRootsLocationCore
