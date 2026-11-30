import Mathlib

/-!
# Algebraic certificates for the `(d+1)`-ball covering of large-circumradius sets (`d = 4, 5, 6`)

Scope. This file formalises the *arithmetic* of the certificate in `BLACKBOARD.md`:

* the Jung radius `d/(2(d+1))`, the `d`-contact cap `(d-1)/(2d)` and the window between them;
* the spectral chord identity for `tr M⁻¹`, and the monotone weight-floor quadratic;
* the completed-square step `q² + B q + C = (q + B/2)² + (C - B²/4)`;
* affine interpolation in `r` (so checking the two endpoint radii covers the whole interval);
* the concrete rational certificates for `d = 4` (regression), `d = 5` and `d = 6`;
* the regular-simplex witness (squared circumradius `d/(2(d+1))`, unit edges).

Not formalised (they are the geometric inputs of the argument, written out in `BLACKBOARD.md`):
the existence of the contact simplex, the contact covariance bound `M ⪯ (1/2 - r) I`, the
dual-vector identities and the `‖w‖` Cauchy–Schwarz estimate.
-/

namespace BorsukD5

/-! ## 1. Radii -/

/-- Jung's squared circumradius of a unit-diameter set in `ℝ^d`. -/
def jung (d : ℕ) : ℚ := d / (2 * (d + 1))

/-- Variance cap of `d` points of diameter `≤ 1` (the `(d-1)`-simplex), i.e. the `d`-contact cap. -/
def cap (d : ℕ) : ℚ := (d - 1) / (2 * d)

theorem jung_four : jung 4 = 2 / 5 := by unfold jung; norm_num
theorem jung_five : jung 5 = 5 / 12 := by unfold jung; norm_num
theorem jung_six : jung 6 = 3 / 7 := by unfold jung; norm_num
theorem cap_five : cap 5 = 2 / 5 := by unfold cap; norm_num
theorem cap_six : cap 6 = 5 / 12 := by unfold cap; norm_num

/-- The cap of `d + 1` points equals Jung's radius in dimension `d`. -/
theorem cap_succ (d : ℕ) (hd : 0 < d) : cap (d + 1) = jung d := by
  unfold cap jung
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

/-! ## 2. Spectral chord identity and weight floor -/

/-- With `L = r - (d-1) U`, the chord bound `(d (L+U) - r)/(L U)` equals `(d-1)/U + 1/L`. -/
theorem trace_identity (d r U : ℚ) (hU : U ≠ 0) (hL : r - (d - 1) * U ≠ 0) :
    (d * ((r - (d - 1) * U) + U) - r) / ((r - (d - 1) * U) * U) =
      (d - 1) / U + 1 / (r - (d - 1) * U) := by
  field_simp
  ring

/-- Weight-floor quadratic `g(l) = J'(1-l)² - r0 (1-2l)`. -/
def wfloor (Jp r0 l : ℚ) : ℚ := Jp * l ^ 2 + (2 * r0 - 2 * Jp) * l + Jp - r0

theorem wfloor_eq (Jp r0 l : ℚ) : wfloor Jp r0 l = Jp * (1 - l) ^ 2 - r0 * (1 - 2 * l) := by
  unfold wfloor; ring

/-- `g` is strictly increasing on `[0, ∞)` once `r0 > J' > 0`; so `g(m0) < 0` forces `l > m0`. -/
theorem wfloor_lt_of_floor (Jp r0 m0 l : ℚ) (hJ : 0 < Jp) (hr : Jp < r0) (hm : 0 ≤ m0)
    (hl : 0 ≤ l) (hle : l ≤ m0) : wfloor Jp r0 l ≤ wfloor Jp r0 m0 := by
  have h1 : 0 ≤ Jp * (m0 + l) + 2 * (r0 - Jp) := by nlinarith
  have h2 : 0 ≤ (m0 - l) * (Jp * (m0 + l) + 2 * (r0 - Jp)) :=
    mul_nonneg (sub_nonneg.2 hle) h1
  unfold wfloor
  nlinarith [h2]

/-- If the true weight `l` satisfies the variance constraint `g(l) ≥ 0` and `g(m0) < 0`, then `m0 < l`. -/
theorem weight_floor (Jp r0 m0 l : ℚ) (hJ : 0 < Jp) (hr : Jp < r0) (hm : 0 ≤ m0)
    (hl : 0 ≤ l) (hg : wfloor Jp r0 m0 < 0) (hcon : 0 ≤ wfloor Jp r0 l) : m0 < l := by
  by_contra h
  have h' : l ≤ m0 := not_lt.1 h
  have := wfloor_lt_of_floor Jp r0 m0 l hJ hr hm hl h'
  linarith

/-! ## 3. Completed square and affine interpolation -/

/-- `q² + B q + C = (q + B/2)² + (C - B²/4)`. -/
theorem completed_square (q B C : ℚ) : q ^ 2 + B * q + C = (q + B / 2) ^ 2 + (C - B ^ 2 / 4) := by
  ring

/-- A positive completed-square margin gives positivity for every `q`. -/
theorem quad_pos (B C : ℚ) (h : 0 < C - B ^ 2 / 4) (q : ℚ) : 0 < q ^ 2 + B * q + C := by
  rw [completed_square]
  nlinarith [sq_nonneg (q + B / 2)]

/-- The covering polynomial `(H-q)(1-r-q) + 4 a q - σ E (2 A0 - 1 + r + q)`. -/
def cover (H a A0 E σ r q : ℚ) : ℚ :=
  (H - q) * (1 - r - q) + 4 * a * q - σ * E * (2 * A0 - 1 + r + q)

/-- Its quadratic coefficients at fixed `r`. -/
def linB (H a E σ r : ℚ) : ℚ := -H - (1 - r) + 4 * a - σ * E
def conC (H A0 E σ r : ℚ) : ℚ := H * (1 - r) - σ * E * (2 * A0 - 1 + r)

theorem cover_eq (H a A0 E σ r q : ℚ) :
    cover H a A0 E σ r q = q ^ 2 + linB H a E σ r * q + conC H A0 E σ r := by
  unfold cover linB conC; ring

/-- Affine in `r`: the value at `r` is the convex combination of the endpoint values. -/
theorem cover_affine (H a A0 E σ r0 r1 r q : ℚ) :
    (r1 - r0) * cover H a A0 E σ r q =
      (r1 - r) * cover H a A0 E σ r0 q + (r - r0) * cover H a A0 E σ r1 q := by
  unfold cover; ring

theorem cover_pos_between (H a A0 E σ r0 r1 r q : ℚ) (h : r0 < r1) (hr0 : r0 ≤ r) (hr1 : r ≤ r1)
    (h0 : 0 < cover H a A0 E σ r0 q) (h1 : 0 < cover H a A0 E σ r1 q) :
    0 < cover H a A0 E σ r q := by
  have key := cover_affine H a A0 E σ r0 r1 r q
  have hd : 0 < r1 - r0 := sub_pos.2 h
  by_contra hneg
  have hneg' : cover H a A0 E σ r q ≤ 0 := not_lt.1 hneg
  have : (r1 - r0) * cover H a A0 E σ r q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hneg'
  rcases eq_or_lt_of_le hr0 with e0 | l0
  · subst e0; nlinarith
  rcases eq_or_lt_of_le hr1 with e1 | l1
  · subst e1; nlinarith
  nlinarith [mul_pos (sub_pos.2 l1) h0, mul_pos (sub_pos.2 l0) h1]

/-! ## 4. Certificates -/

structure Cert where
  d : ℕ
  r0 : ℚ
  a : ℚ
  A0 : ℚ
  m0 : ℚ
  W : ℚ
  nb : ℚ
  c : ℚ

namespace Cert

def U (P : Cert) : ℚ := 1 / 2 - P.r0
def L (P : Cert) : ℚ := P.r0 - (P.d - 1) * P.U
def v (P : Cert) : ℚ := 2 * P.U
def S (P : Cert) : ℚ := (P.d * (P.L + P.U) - P.r0) / (P.L * P.U)
def Hmax (P : Cert) : ℚ := (1 / P.L + 1 / P.U) * (1 / P.m0 - 1) - P.r0 / (P.L * P.U)
def Hmin (P : Cert) : ℚ := 4 * P.r0 / P.v ^ 2
def b (P : Cert) : ℚ := P.a ^ 2 / (2 * (P.A0 - P.a))
def H (P : Cert) : ℚ := P.c - P.a ^ 2 * P.S - P.b ^ 2 * P.W ^ 2
def E (P : Cert) : ℚ := 2 * P.b * P.W * P.nb
/-- Completed-square margin at radius `r` and sign `σ`. -/
def margin (P : Cert) (r σ : ℚ) : ℚ :=
  conC P.H P.A0 P.E σ r - linB P.H P.a P.E σ r ^ 2 / 4

/-- All finite checks of the chain.  Every clause is a closed rational inequality. -/
def Valid (P : Cert) : Prop :=
  cap P.d < P.r0 ∧ P.r0 < jung P.d ∧ 0 < P.L ∧ P.L < P.U ∧
  0 < P.m0 ∧ P.m0 < P.v ∧ P.v < 1 / 2 ∧
  wfloor (cap P.d) P.r0 P.m0 < 0 ∧
  P.Hmin < P.S ∧ P.S < (P.Hmax + P.Hmin) / 2 ∧
  P.U * (P.Hmax - P.S) * (P.S - P.Hmin) < P.W ^ 2 ∧
  0 < P.a ∧ P.a < P.A0 ∧ jung P.d < P.nb ^ 2 ∧
  0 < P.margin P.r0 (-1) ∧ 0 < P.margin P.r0 1 ∧
  0 < P.margin (jung P.d) (-1) ∧ 0 < P.margin (jung P.d) 1 ∧
  4 * P.c < 1

/-- `4c < 1` means the squared diameter bound of a part is below one. -/
theorem Valid.diam (P : Cert) (h : P.Valid) : 4 * P.c < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- Positivity of the covering polynomial for every real-rational `q` and every `r` in the window. -/
theorem Valid.cover_pos (P : Cert) (h : P.Valid) (σ : ℚ) (hσ : σ = -1 ∨ σ = 1)
    (r q : ℚ) (hr0 : P.r0 ≤ r) (hr1 : r ≤ jung P.d) :
    0 < cover P.H P.a P.A0 P.E σ r q := by
  obtain ⟨hc, hrj, -, -, -, -, -, -, -, -, -, -, -, -, m1, m2, m3, m4, -⟩ := h
  have hlt : P.r0 < jung P.d := hrj
  have e0 : 0 < cover P.H P.a P.A0 P.E σ P.r0 q := by
    rw [cover_eq]
    rcases hσ with rfl | rfl
    · exact quad_pos _ _ m1 q
    · exact quad_pos _ _ m2 q
  have e1 : 0 < cover P.H P.a P.A0 P.E σ (jung P.d) q := by
    rw [cover_eq]
    rcases hσ with rfl | rfl
    · exact quad_pos _ _ m3 q
    · exact quad_pos _ _ m4 q
  exact cover_pos_between _ _ _ _ _ _ _ _ _ hlt hr0 hr1 e0 e1

/-- The three certificates.  Constants coincide with `verify_borsuk_d5.py`. -/
def c4 : Cert := ⟨4, 123 / 320, 1 / 30, 141 / 1000, 13507 / 100000, 1531 / 100, 19 / 30, 2499 / 10000⟩
def c5 : Cert := ⟨5, 51 / 125, 3 / 100, 33 / 250, 6141 / 50000, 599 / 50, 13 / 20, 249 / 1000⟩
def c6 : Cert := ⟨6, 17 / 40, 17 / 600, 127 / 1000, 6141 / 50000, 141 / 25, 2 / 3, 2495 / 10000⟩

theorem c4_valid : c4.Valid := by
  norm_num [Valid, c4, U, L, v, S, Hmax, Hmin, b, H, E, margin, cap, jung, wfloor, conC, linB]

theorem c5_valid : c5.Valid := by
  norm_num [Valid, c5, U, L, v, S, Hmax, Hmin, b, H, E, margin, cap, jung, wfloor, conC, linB]

theorem c6_valid : c6.Valid := by
  norm_num [Valid, c6, U, L, v, S, Hmax, Hmin, b, H, E, margin, cap, jung, wfloor, conC, linB]

end Cert

/-! ## 5. Windows and part diameters -/

theorem window_five : jung 5 - 51 / 125 = 13 / 1500 := by unfold jung; norm_num
theorem window_six : jung 6 - 17 / 40 = 1 / 280 := by unfold jung; norm_num
theorem window_four : jung 4 - 123 / 320 = 1 / 64 := by unfold jung; norm_num

theorem diam_five : 4 * (249 / 1000 : ℚ) = 249 / 250 ∧ (249 / 250 : ℚ) < 1 := by norm_num
theorem diam_six : 4 * (2495 / 10000 : ℚ) = 499 / 500 ∧ (499 / 500 : ℚ) < 1 := by norm_num

/-- The `d = 5` threshold lies strictly inside `(2/5, 5/12)`, below Jung's value. -/
theorem threshold_five : (2 : ℚ) / 5 < 51 / 125 ∧ (51 / 125 : ℚ) < 5 / 12 := by norm_num
theorem threshold_six : (5 : ℚ) / 12 < 17 / 40 ∧ (17 / 40 : ℚ) < 3 / 7 := by norm_num

/-! ## 6. Regular simplex witness -/

/-- Squared norm of `e_i - 1/n` in `ℝ^n`, halved: `(n-1)/(2n)`. -/
theorem simplex_circumradius (n : ℚ) (hn : n ≠ 0) :
    (((1 - 1 / n) ^ 2 + (n - 1) * (1 / n) ^ 2) / 2) = (n - 1) / (2 * n) := by
  field_simp
  ring

/-- Squared distance of two distinct points `e_i - 1/n`, halved, is one. -/
theorem simplex_edge : ((1 : ℚ) ^ 2 + (-1) ^ 2) / 2 = 1 := by norm_num

end BorsukD5
