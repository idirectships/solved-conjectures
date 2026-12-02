import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex optimization and Fenchel duality on finite-dimensional Euclidean space

## Scope and modeling conventions

- **Ambient space**: Finite-dimensional Euclidean space `E n := EuclideanSpace ℝ (Fin n)`.
- **Real-valued objectives**: Functions are global and real-valued (`f : E n → ℝ`), without
  extended-real (`EReal` / `+∞`) values.
- **Fenchel conjugate**: `fenchelConj f y` is defined as `sSup (fenchelSet f y)` in `ℝ`.
  Outside `fenchelDom f` (where the set is not bounded above), `sSup` takes Mathlib's default
  real value `0`; every theorem about `fenchelConj` is guarded by membership in `fenchelDom f`
  (or `fenchelDom f = univ` / `(fenchelDom f).Nonempty`).
- **One-directional biconjugate bounds**: `restrictedBiconj_le` and
  `fenchel_biconj_le_of_dom_univ` establish `f** ≤ f` only. Fenchel–Moreau equality
  (`f** = f`) and lower-semicontinuity / closedness theory are out of scope.
- **First-order oracle models**: `IsStronglyConvex` and `IsLSmooth` are defined directly as
  quadratic lower and upper models with an arbitrary first-order oracle `g : E n → E n`.
  Under `IsStronglyConvex` alone, `g x` is a subgradient selection; `IsLSmooth` encodes the
  one-sided quadratic upper bound directly rather than deriving it from Lipschitz continuity
  of `∇f`.
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace ConvexOptimizationFenchelCore

open Set
open scoped InnerProductSpace

variable {n : ℕ}

/-- Finite-dimensional `n`-dimensional real Euclidean space. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Subgradients and first-order optimality -/

/-- The affine function with slope `g` through `(x, f x)` lies below `f`. -/
def IsSubgrad (f : E n → ℝ) (x g : E n) : Prop :=
  ∀ y, f x + ⟪g, y - x⟫_ℝ ≤ f y

section Optimality

variable {f : E n → ℝ} {x y g gx gy : E n}

theorem isSubgrad_zero_iff_forall_le : IsSubgrad f x 0 ↔ ∀ y, f x ≤ f y := by
  simp [IsSubgrad]

theorem isSubgrad_zero_iff_isMinOn : IsSubgrad f x 0 ↔ IsMinOn f univ x :=
  isSubgrad_zero_iff_forall_le.trans isMinOn_univ_iff.symm

theorem hasGradientAt_isSubgrad (hc : ConvexOn ℝ univ f) (hg : HasGradientAt f g x) :
    IsSubgrad f x g := by
  intro y
  let p : ℝ →ᵃ[ℝ] E n := AffineMap.lineMap x y
  have hd : HasDerivAt (f ∘ p) ⟪g, y - x⟫_ℝ 0 :=
    hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 AffineMap.hasDerivAt_lineMap (by simp [p])
  have hs := (hc.comp_affineMap p).le_slope_of_hasDerivAt
    (x := 0) (y := 1) (mem_univ _) (mem_univ _) zero_lt_one hd
  have : ⟪g, y - x⟫_ℝ ≤ f y - f x := by
    simpa [slope_def_field, p] using hs
  linarith

private theorem gradient_eq_zero_of_min (hg : HasGradientAt f g x) (hm : IsMinOn f univ x) :
    g = 0 := by
  have h := (hm.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero hg.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ (E n)).injective (h.trans (map_zero _).symm)

theorem hasGradientAt_eq_zero_iff_isMinOn (hc : ConvexOn ℝ univ f) (hg : HasGradientAt f g x) :
    g = 0 ↔ IsMinOn f univ x := by
  constructor
  · rintro rfl
    exact isSubgrad_zero_iff_isMinOn.mp (hasGradientAt_isSubgrad hc hg)
  · exact gradient_eq_zero_of_min hg

theorem isSubgrad_monotone (hx : IsSubgrad f x gx) (hy : IsSubgrad f y gy) :
    0 ≤ ⟪gy - gx, y - x⟫_ℝ := by
  have h := hy x
  rw [← neg_sub y x, inner_neg_right] at h
  rw [inner_sub_left]
  linarith [hx y]

theorem hasGradientAt_monotone (hc : ConvexOn ℝ univ f)
    (hx : HasGradientAt f gx x) (hy : HasGradientAt f gy y) :
    0 ≤ ⟪gy - gx, y - x⟫_ℝ :=
  isSubgrad_monotone (hasGradientAt_isSubgrad hc hx) (hasGradientAt_isSubgrad hc hy)

end Optimality

/-! ## Fenchel conjugation and the effective domain -/

/-- Values `{⟪y, x⟫ - f x | x ∈ E n}` whose supremum defines the Fenchel conjugate at `y`. -/
def fenchelSet (f : E n → ℝ) (y : E n) : Set ℝ := range (fun x ↦ ⟪y, x⟫_ℝ - f x)

/-- Effective domain of the real-valued Fenchel conjugate: slopes `y` where `fenchelSet f y` is
bounded above. -/
def fenchelDom (f : E n → ℝ) : Set (E n) := {y | BddAbove (fenchelSet f y)}

/-- Real-valued Fenchel conjugate `f*(y) = sup_x (⟪y, x⟫ - f x)`. Outside `fenchelDom f`,
`sSup` evaluates to `0` by Mathlib's `ℝ` convention; all theorems guard against this. -/
noncomputable def fenchelConj (f : E n → ℝ) (y : E n) : ℝ := sSup (fenchelSet f y)

section Fenchel

variable {f g : E n → ℝ} {x y : E n}

private theorem fenchelTerm_le (hy : y ∈ fenchelDom f) (x : E n) :
    ⟪y, x⟫_ℝ - f x ≤ fenchelConj f y :=
  le_csSup hy (mem_range_self x)

private theorem fenchelConj_le {c : ℝ} (h : ∀ x, ⟪y, x⟫_ℝ - f x ≤ c) :
    fenchelConj f y ≤ c :=
  csSup_le (range_nonempty _) (forall_mem_range.mpr h)

private theorem fenchelTerm_combo {u v : E n} {a b : ℝ} (hab : a + b = 1) (x : E n) :
    ⟪a • u + b • v, x⟫_ℝ - f x =
      a * (⟪u, x⟫_ℝ - f x) + b * (⟪v, x⟫_ℝ - f x) := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination (f x) * hab

private theorem fenchelTerm_combo_le {u v : E n} (hu : u ∈ fenchelDom f) (hv : v ∈ fenchelDom f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : E n) :
    ⟪a • u + b • v, x⟫_ℝ - f x ≤ a * fenchelConj f u + b * fenchelConj f v := by
  rw [fenchelTerm_combo hab]
  exact add_le_add (mul_le_mul_of_nonneg_left (fenchelTerm_le hu x) ha)
    (mul_le_mul_of_nonneg_left (fenchelTerm_le hv x) hb)

theorem fenchelDom_convex (f : E n → ℝ) : Convex ℝ (fenchelDom f) := by
  intro u hu v hv a b ha hb hab
  exact ⟨_, forall_mem_range.mpr (fenchelTerm_combo_le hu hv ha hb hab)⟩

theorem fenchelConj_convexOn (f : E n → ℝ) : ConvexOn ℝ (fenchelDom f) (fenchelConj f) := by
  refine ⟨fenchelDom_convex f, ?_⟩
  intro u hu v hv a b ha hb hab
  exact fenchelConj_le (fenchelTerm_combo_le hu hv ha hb hab)

theorem fenchel_young (hy : y ∈ fenchelDom f) (x : E n) :
    ⟪y, x⟫_ℝ ≤ f x + fenchelConj f y := by
  linarith [fenchelTerm_le hy x]

private theorem subgrad_upper_bound (h : IsSubgrad f x y) (z : E n) :
    ⟪y, z⟫_ℝ - f z ≤ ⟪y, x⟫_ℝ - f x := by
  have hz := h z
  rw [inner_sub_right] at hz
  linarith

theorem isSubgrad_mem_fenchelDom (h : IsSubgrad f x y) : y ∈ fenchelDom f :=
  ⟨_, forall_mem_range.mpr (subgrad_upper_bound h)⟩

theorem fenchel_young_eq_iff (hy : y ∈ fenchelDom f) :
    ⟪y, x⟫_ℝ = f x + fenchelConj f y ↔ IsSubgrad f x y := by
  constructor
  · intro heq z
    rw [inner_sub_right]
    linarith [fenchel_young hy z]
  · intro h
    linarith [fenchelConj_le (subgrad_upper_bound h), fenchel_young hy x]

theorem fenchelConj_antitone (hfg : ∀ x, f x ≤ g x) (hy : y ∈ fenchelDom f) :
    y ∈ fenchelDom g ∧ fenchelConj g y ≤ fenchelConj f y := by
  have h (x : E n) : ⟪y, x⟫_ℝ - g x ≤ fenchelConj f y :=
    (sub_le_sub_left (hfg x) _).trans (fenchelTerm_le hy x)
  exact ⟨⟨_, forall_mem_range.mpr h⟩, fenchelConj_le h⟩

theorem fenchel_biconj_term_le (hy : y ∈ fenchelDom f) (x : E n) :
    ⟪y, x⟫_ℝ - fenchelConj f y ≤ f x := by
  linarith [fenchel_young hy x]

/-- Biconjugate supremum restricted to slopes in `fenchelDom f` where the first supremum is finite.
Evaluates to `0` when `fenchelDom f` is empty, which is why `restrictedBiconj_le` requires
`(fenchelDom f).Nonempty`. -/
noncomputable def restrictedBiconj (f : E n → ℝ) (x : E n) : ℝ :=
  sSup ((fun y ↦ ⟪x, y⟫_ℝ - fenchelConj f y) '' fenchelDom f)

theorem restrictedBiconj_le (hd : (fenchelDom f).Nonempty) (x : E n) :
    restrictedBiconj f x ≤ f x := by
  apply csSup_le (hd.image _)
  rintro _ ⟨y, hy, rfl⟩
  change ⟪x, y⟫_ℝ - fenchelConj f y ≤ f x
  rw [real_inner_comm y x]
  exact fenchel_biconj_term_le hy x

theorem fenchel_biconj_le_of_dom_univ (hd : fenchelDom f = univ) (x : E n) :
    fenchelConj (fenchelConj f) x ≤ f x := by
  apply fenchelConj_le
  intro y
  rw [real_inner_comm y x]
  exact fenchel_biconj_term_le (hd ▸ mem_univ y) x

end Fenchel

/-! ## Quadratic lower and upper models -/

/-- `μ`-strong convexity via a quadratic lower model with first-order oracle `g : E n → E n`
(in particular, `g x` is a subgradient selection for `f` at `x`). -/
def IsStronglyConvex (μ : ℝ) (f : E n → ℝ) (g : E n → E n) : Prop :=
  0 < μ ∧ ∀ x y, f x + ⟪g x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y

/-- One-sided `L`-smoothness via a quadratic upper model with first-order oracle `g : E n → E n`.
This encodes the quadratic upper bound directly rather than deriving it from Lipschitz continuity
of `∇f`. -/
def IsLSmooth (L : ℝ) (f : E n → ℝ) (g : E n → E n) : Prop :=
  0 < L ∧ ∀ x y, f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2

/-- Single fixed-step gradient descent update `x ↦ x - (1 / L) • g x` for oracle `g`. -/
noncomputable def gdStep (L : ℝ) (g : E n → E n) (x : E n) : E n :=
  x - (1 / L) • g x

/-- `k`-th iterate of fixed-step gradient descent starting from `x₀`. -/
noncomputable def gdIterate (L : ℝ) (g : E n → E n) (x₀ : E n) (k : ℕ) : E n :=
  (gdStep L g)^[k] x₀

variable {μ L : ℝ} {f : E n → ℝ} {g : E n → E n} {x_star x₁ x₂ y : E n}

theorem isStronglyConvex_isSubgrad (hc : IsStronglyConvex μ f g) (x : E n) :
    IsSubgrad f x (g x) := by
  intro y
  exact (le_add_of_nonneg_right (mul_nonneg (half_pos hc.1).le (sq_nonneg _))).trans (hc.2 x y)

theorem isStronglyConvex_strict_monotone (hc : IsStronglyConvex μ f g) (x y : E n) :
    μ * ‖y - x‖ ^ 2 ≤ ⟪g y - g x, y - x⟫_ℝ := by
  have h := hc.2 y x
  rw [← neg_sub y x, inner_neg_right, norm_neg] at h
  rw [inner_sub_left]
  linarith [hc.2 x y]

theorem isStronglyConvex_quadratic_growth_of_grad_zero (hc : IsStronglyConvex μ f g)
    (hz : g x_star = 0) (x : E n) :
    (μ / 2) * ‖x - x_star‖ ^ 2 ≤ f x - f x_star := by
  have h := hc.2 x_star x
  simp [hz] at h
  linarith

theorem isStronglyConvex_quadratic_growth (hc : IsStronglyConvex μ f g)
    (hg : HasGradientAt f (g x_star) x_star) (hm : IsMinOn f univ x_star) (x : E n) :
    (μ / 2) * ‖x - x_star‖ ^ 2 ≤ f x - f x_star :=
  isStronglyConvex_quadratic_growth_of_grad_zero hc (gradient_eq_zero_of_min hg hm) x

theorem isStronglyConvex_unique_min_of_grad_zero (hc : IsStronglyConvex μ f g)
    (hz : g x_star = 0) (hm : IsMinOn f univ y) : y = x_star := by
  by_contra hne
  have hpos := mul_pos (half_pos hc.1) (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
  linarith [isStronglyConvex_quadratic_growth_of_grad_zero hc hz y, isMinOn_univ_iff.mp hm x_star]

theorem isStronglyConvex_unique_min (hc : IsStronglyConvex μ f g)
    (hg : HasGradientAt f (g x₁) x₁) (h₁ : IsMinOn f univ x₁) (h₂ : IsMinOn f univ x₂) :
    x₁ = x₂ :=
  (isStronglyConvex_unique_min_of_grad_zero hc (gradient_eq_zero_of_min hg h₁) h₂).symm

/-- Polyak–Łojasiewicz inequality against an arbitrary comparator `y` (taking `y = x⋆` recovers
the standard form). Cauchy–Schwarz reduces the lower model to a scalar quadratic in the distance. -/
theorem isStronglyConvex_polyak_lojasiewicz (hc : IsStronglyConvex μ f g) (x y : E n) :
    2 * μ * (f x - f y) ≤ ‖g x‖ ^ 2 := by
  have h := neg_le_of_abs_le (abs_real_inner_le_norm (g x) (y - x))
  have hmodel : f x - ‖g x‖ * ‖y - x‖ + (μ / 2) * ‖y - x‖ ^ 2 ≤ f y := by
    linarith [hc.2 x y]
  nlinarith only [mul_le_mul_of_nonneg_left hmodel hc.1.le,
    sq_nonneg (‖g x‖ - μ * ‖y - x‖)]

/-! ## Gradient descent -/

/-- One-step sufficient decrease obtained by instantiating the one-sided quadratic upper model
`IsLSmooth` at `y = gdStep L g x`. -/
theorem gdStep_descent (hs : IsLSmooth L f g) (x : E n) :
    f (gdStep L g x) ≤ f x - (1 / (2 * L)) * ‖g x‖ ^ 2 := by
  have hstep : gdStep L g x - x = -((1 / L) • g x) := by
    simp [gdStep, sub_eq_add_neg, add_comm]
  calc
    f (gdStep L g x) ≤ _ := hs.2 x (gdStep L g x)
    _ = f x - (1 / (2 * L)) * ‖g x‖ ^ 2 := by
      rw [hstep, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hs.1)]
      field_simp [hs.1.ne']
      ring

theorem isStronglyConvex_isLSmooth_le (hn : 0 < n)
    (hc : IsStronglyConvex μ f g) (hs : IsLSmooth L f g) : μ ≤ L := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E n)
  have h := (hc.2 0 v).trans (hs.2 0 v)
  have hcoef := le_of_add_le_add_left h
  rw [sub_zero] at hcoef
  have hhalf := le_of_mul_le_mul_right hcoef (sq_pos_of_pos (norm_pos_iff.mpr hv))
  linarith

/-- One-step linear contraction of suboptimality under `IsStronglyConvex` and `IsLSmooth`.
The `IsMinOn f univ x_star` hypothesis is retained for standard optimization readability;
the proof holds for any comparator `x_star` via `isStronglyConvex_polyak_lojasiewicz`. -/
theorem gdStep_linear_convergence (hc : IsStronglyConvex μ f g) (hs : IsLSmooth L f g)
    (x x_star : E n) (_ : IsMinOn f univ x_star) :
    f (gdStep L g x) - f x_star ≤ (1 - μ / L) * (f x - f x_star) := by
  have hpl := isStronglyConvex_polyak_lojasiewicz hc x x_star
  have hdesc := gdStep_descent hs x
  have hL : 0 < 2 * L := mul_pos zero_lt_two hs.1
  calc
    f (gdStep L g x) - f x_star
        ≤ (f x - f x_star) - (1 / (2 * L)) * ‖g x‖ ^ 2 := by linarith
    _ ≤ (f x - f x_star) - (1 / (2 * L)) * (2 * μ * (f x - f x_star)) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hpl (one_div_pos.mpr hL).le) _
    _ = _ := by field_simp [hs.1.ne']

/-- `k`-step linear convergence bound for fixed-step gradient descent.
As in `gdStep_linear_convergence`, `hm : IsMinOn f univ x_star` is retained for readability. -/
theorem gdIterate_linear_convergence (hc : IsStronglyConvex μ f g) (hs : IsLSmooth L f g)
    (x₀ x_star : E n) (hm : IsMinOn f univ x_star) (k : ℕ) :
    f (gdIterate L g x₀ k) - f x_star ≤ (1 - μ / L) ^ k * (f x₀ - f x_star) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have heq (z : E 0) : z = x_star := by
      ext i
      exact Fin.elim0 i
    rw [heq (gdIterate L g x₀ k), heq x₀]
    simp
  · have hrate : 0 ≤ 1 - μ / L :=
      sub_nonneg.mpr ((div_le_one hs.1).mpr (isStronglyConvex_isLSmooth_le hn hc hs))
    induction k with
    | zero => simp [gdIterate]
    | succ k ih =>
      calc
        f (gdIterate L g x₀ (k + 1)) - f x_star
            = f (gdStep L g (gdIterate L g x₀ k)) - f x_star := by
              rw [gdIterate, Function.iterate_succ_apply', gdIterate]
        _ ≤ (1 - μ / L) * (f (gdIterate L g x₀ k) - f x_star) :=
          gdStep_linear_convergence hc hs _ _ hm
        _ ≤ (1 - μ / L) * ((1 - μ / L) ^ k * (f x₀ - f x_star)) :=
          mul_le_mul_of_nonneg_left ih hrate
        _ = _ := by rw [pow_succ', mul_assoc]

end ConvexOptimizationFenchelCore
