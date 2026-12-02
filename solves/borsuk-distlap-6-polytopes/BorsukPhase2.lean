import Mathlib

/-! # BorsukPhase2 — Kernel-Checked Arithmetic and Certificate Identities Supporting the Borsuk & Distance-Laplacian Polytopes Program

This standalone Lean 4 / Mathlib module kernel-checks rational certificate inequalities,
algebraic barycenter criteria, spectral moment consistency identities, rational Kirchhoff
evaluations, and the cubic-slack upper bound `r * M < W + choose (r + 2) 3` for the
**distance-Laplacian Brouwer-type analogue** (analogous to Brouwer's graph-Laplacian
conjecture `∑_{i≤r} λ_i ≤ m + choose (r + 1) 2`, here `∑_{i≤r} θ_i ≤ W + choose (r + 2) 3`
for the distance-Laplacian spectrum `{θ_i}` and Wiener index `W`).

All theorems compile with zero `sorry`, zero `native_decide`, and only the standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Contact-Simplex Certificate Inequalities (`d = 4, 5, 6`)**: Verifies the closed
   rational certificate predicate `Cert.Valid` for `r_0(4) = 3843/10000 < 123/320`,
   `r_0(5) = 4077/10000 < 51/125`, and `r_0(6) = 2123/5000 < 17/40` with covering radius
   `c = 24999/100000 < 1/4`.
2. **Spherical Two-Distance Barycenter Criterion, Hypersimplices `Δ(n, 2)`, & Odd Demicubes `hγ_n`**:
   Algebraic `< 1/4` barycenter equivalence, explicit proper `(n - 2)`-coloring of `KG(n, 2)`
   (`n ≥ 5`), star/triangle chromatic lower-bound inequality `u^2 - 7u + 18 > 0`, hypersimplex
   ratio `(n - 2)/(4(n - 1)) < 1/4`, and **exact coordinate barycenter derivation** for the
   4-part partition of odd demicubes `hγ_n` (`n ≥ 5` odd) yielding `‖v - b‖² = n - 2`,
   `D² = 4(n - 1)`, and exact barycenter squared-radius ratio `(n - 2)/(4(n - 1)) < 1/4`
   (including `n = 7`, `N = 64`, `R²/D² = 7/24`, ratio `5/24 < 1/4`).
3. **Root Polytope Family `D_n` (`n ≥ 4`)**: Shell/transmission/Wiener arithmetic, spectral
   trace and Frobenius consistency for the stated 4-block distance-Laplacian spectrum,
   24-cell specialization, and cubic-slack bound `r * eigTop n < W n + choose (r + 2) 3`
   for all `n ≥ 4`, `r ≥ 1`.
4. **Hypercube `Q_n` & Halved-Cube `hγ_n` Families**: Spectral trace/Frobenius consistency
   for `Q_n` (`n ≥ 2`) and `hγ_n` (`n ≥ 4`), parametric cubic-slack bound for `Q_n` (`n ≥ 4`)
   and `hγ_n` (`n ≥ 4`), plus exact partial-sum base cases for `Q_2` (unique equality `Δ_2 = 0`)
   and `Q_3` (unique strict minimum `Δ_4 = 8`).
5. **Johnson Family `J(n, 2)`**: Spectral trace/Frobenius consistency for `n ≥ 4`, parametric
   cubic-slack bound for `n ≥ 5`, plus exact partial-sum base case for `J(4, 2)` (octahedron).
6. **Kirchhoff Index Checks**: Closed-form `D_n` and `J(n, 2)` formulas evaluated at `n = 4, 5`
   and exact rational arithmetic checks of tabulated effective-resistance sums for the 24-cell,
   `E_6`, `E_7`, `E_8`, and 600-cell.
7. **120-Cell (`N = 600`, `D_g = 15`, below threshold `1821`)**: Shell/transmission/Wiener
   arithmetic, distance-Laplacian trace and Frobenius consistency, adjacency polynomial
   spectral moments (`∑ m λ^k` for `k = 0..4`), rational Kirchhoff evaluation
   `7821350755 / 51359`, strict top-eigenvalue bound `4679 + z < 5504` from `z^2 - 823z - 869 = 0`,
   and composed cubic-slack theorem `top_eigenvalue_cubic_slack_from_root`.

## Honest Scope Notice (What Is NOT Formalized in Lean)

- **No polytope, graph, distance matrix, Laplacian, or covering construction:** Apart from
  the explicit pair coloring `kneserColor` and the explicit coordinate barycenter proof
  `odd_demicube_coord_barycenter`, no geometric polytope, graph, distance matrix, eigenvalue
  computation, or ball covering is constructed in Lean.
- **Certificate soundness lives in the companion paper:** `ContactSimplexPhase2.Cert.Valid`
  is a predicate of closed rational inequalities; the geometric proof that `Cert.Valid`
  implies a contact-simplex cover of radius `c` on `[r, J]` is in the paper.
- **Spectral consistency vs. spectral derivation:** All `spectral_identities` theorems check
  multiplicity sums, trace (`= 2W`), and squared Frobenius norm of the stated closed-form
  spectra (necessary consistency checks, not derivations of characteristic polynomials).
- **Cubic-slack bound vs. partial eigenvalue sums:** All `top_eigenvalue_cubic_slack_*`
  theorems prove `r * M < W + choose (r + 2) 3` for the stated top-eigenvalue bound `M`
  (this implies the distance-Laplacian Brouwer inequality `∑_{i≤r} θ_i ≤ r * M < W + C(r+2,3)`
  once `θ_1 ≤ M` is established; note this is the distance-Laplacian analogue, not standard
  graph-Laplacian Brouwer).
- **Kirchhoff evaluations:** `kfDn` and `kfJohnson` are evaluated at `n = 4` and `n = 5`;
  the `E_6`, `E_7`, `E_8`, 600-cell, and 120-cell Kirchhoff identities verify exact rational
  arithmetic on the paper's effective-resistance and adjacency-factor tables.
-/

namespace BorsukPhase2

/-! ## 0. Shared Combinatorial & Cubic-Slack Lemmas -/

/-- Closed form for `Nat.choose (r + 2) 3`. -/
lemma choose_add_two_three (r : Nat) :
    Nat.choose (r + 2) 3 = (r + 2) * (r + 1) * r / 6 := by
  induction r with
  | zero => decide
  | succ n ih =>
    have h2 : Nat.choose (n + 2) 2 = (n + 2) * (n + 1) / 2 := by
      rw [Nat.choose_two_right]
      simp
    have hstep : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 2 + Nat.choose (n + 2) 3 := by
      exact Nat.choose_succ_succ (n + 2) 2
    rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega]
    rw [hstep, h2, ih]
    have hdiv2 : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(k + 1) * (2 * k + 1), ?_⟩
        rw [hk]; ring
      · refine ⟨(2 * k + 3) * (k + 1), ?_⟩
        rw [hk]; ring
    have hdiv6 : 6 ∣ (n + 2) * (n + 1) * n := by
      have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hmod with h | h | h | h | h | h <;>
        exact Nat.dvd_of_mod_eq_zero (by simp [Nat.mul_mod, Nat.add_mod, h])
    have hdiv6' : 6 ∣ (n + 3) * (n + 2) * (n + 1) := by
      have hmod : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by
        omega
      rcases hmod with h | h | h | h | h | h <;>
        exact Nat.dvd_of_mod_eq_zero (by simp [Nat.mul_mod, Nat.add_mod, h])
    rcases hdiv2 with ⟨a, ha⟩
    rcases hdiv6 with ⟨b, hb⟩
    rcases hdiv6' with ⟨c, hc⟩
    rw [hb, hc, ha]
    have hmul : 6 * (a + b) = 6 * c := by
      have h1 : 3 * (2 * a) + 6 * b = 6 * c := by
        rw [← ha, ← hb, ← hc]; ring
      omega
    have hsimp : a + b = c := by omega
    simp [hsimp]

/-- Exact divisibility of `(r + 2) * (r + 1) * r` by `6`. -/
lemma six_dvd_falling_three (r : Nat) : 6 ∣ (r + 2) * (r + 1) * r := by
  have hmod : r % 6 = 0 ∨ r % 6 = 1 ∨ r % 6 = 2 ∨ r % 6 = 3 ∨ r % 6 = 4 ∨ r % 6 = 5 := by
    omega
  rcases hmod with h | h | h | h | h | h <;>
    exact Nat.dvd_of_mod_eq_zero (by simp [Nat.mul_mod, Nat.add_mod, h])

/-- Real-valued closed form for `Nat.choose (r + 2) 3`. -/
lemma choose_add_two_three_real (r : Nat) :
    (Nat.choose (r + 2) 3 : ℝ) = ((r : ℝ) + 2) * ((r : ℝ) + 1) * (r : ℝ) / 6 := by
  rw [choose_add_two_three]
  obtain ⟨k, hk⟩ := six_dvd_falling_three r
  have hk_nat : (r + 2) * (r + 1) * r / 6 = k := by
    rw [hk]
    exact Nat.mul_div_right k (by decide)
  rw [hk_nat]
  have hk_real : (((r + 2) * (r + 1) * r : Nat) : ℝ) = (6 : ℝ) * (k : ℝ) := by
    exact_mod_cast hk
  push_cast at hk_real
  linarith

/-- Strict lower bound `r^3 / 6 < choose (r + 2) 3` for every `r ≥ 1`. -/
lemma choose_add_two_three_gt_cube_div_six {r : Nat} (hr : 0 < r) :
    (r : ℝ) ^ 3 / 6 < (Nat.choose (r + 2) 3 : ℝ) := by
  rw [choose_add_two_three_real]
  have hr' : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  nlinarith [sq_nonneg (r : ℝ)]

/-- Universal cubic-slack criterion for the distance-Laplacian Brouwer-type bound:
if `0 ≤ W`, `0 ≤ M`, and `8 * M^3 ≤ 9 * W^2`, then `r * M < W + choose (r + 2) 3`
for every positive integer rank `r ≥ 1`. When `M` upper-bounds the top distance-Laplacian
eigenvalue `θ_1`, this implies `∑_{i≤r} θ_i ≤ r * M < W + choose (r + 2) 3`. -/
theorem cubic_brouwer_sufficient {W M : ℝ} (hW : 0 ≤ W) (hM : 0 ≤ M)
    (hWM : 8 * M ^ 3 ≤ 9 * W ^ 2) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * M < W + (Nat.choose (r + 2) 3 : ℝ) := by
  set x : ℝ := (r : ℝ)
  set s : ℝ := Real.sqrt (2 * M)
  have hx : 0 ≤ x := by positivity
  have hs : 0 ≤ s := Real.sqrt_nonneg (2 * M)
  have hs2 : s ^ 2 = 2 * M := Real.sq_sqrt (by linarith)
  have hpoly : 0 ≤ (x - s) ^ 2 * (x + 2 * s) := by positivity
  have hcube : 6 * M * x - x ^ 3 ≤ 4 * M * s := by
    nlinarith [hpoly, hs2]
  have hsq : (4 * M * s) ^ 2 ≤ (6 * W) ^ 2 := by
    have h1 : (4 * M * s) ^ 2 = 16 * M ^ 2 * s ^ 2 := by ring
    rw [h1, hs2]
    nlinarith
  have hms : 4 * M * s ≤ 6 * W := by
    have hms0 : 0 ≤ 4 * M * s := by positivity
    have h6w0 : 0 ≤ 6 * W := by positivity
    nlinarith [sq_nonneg (6 * W - 4 * M * s)]
  have hgt : x ^ 3 / 6 < (Nat.choose (r + 2) 3 : ℝ) := choose_add_two_three_gt_cube_div_six hr
  linarith

/-! ## 1. Tighter Contact-Simplex Threshold Certificates (`d = 4, 5, 6`) -/

namespace ContactSimplexPhase2

/-- Rational certificate record for the contact-simplex covering theorem in dimension `d`.
Fields (parameters of the paper's quadratic-margin contact-simplex reduction):
- `d`  : ambient dimension
- `r`  : lower squared-radius threshold `r_0(d)` on `[r, J]`
- `m0` : lower bound on the minimum barycentric weight of the contact simplex
- `a`  : linear perturbation parameter
- `A0` : upper bound parameter (`a < A0`)
- `W0` : variance / spectral-spread upper bound parameter (`W0 > 0`)
- `nu` : upper bound on `√J` (`J < nu^2`)
- `c`  : uniform covering squared-radius bound (`c < 1/4`)

Note: `Cert.Valid` below checks the closed rational certificate inequalities; the geometric
proof that `Cert.Valid` implies a covering of radius `c` on `[r, J]` is in the companion paper. -/
structure Cert where
  d  : Nat
  r  : ℚ
  m0 : ℚ
  a  : ℚ
  A0 : ℚ
  W0 : ℚ
  nu : ℚ
  c  : ℚ

def Cert.J (C : Cert) : ℚ := (C.d : ℚ) / (2 * (C.d : ℚ) + 2)
def Cert.J' (C : Cert) : ℚ := ((C.d : ℚ) - 1) / (2 * (C.d : ℚ))
def Cert.U (C : Cert) : ℚ := 1 / 2 - C.r
def Cert.L (C : Cert) : ℚ := C.r - ((C.d : ℚ) - 1) * C.U
def Cert.g (C : Cert) (t : ℚ) : ℚ := C.J' * (1 - t) ^ 2 - C.r * (1 - 2 * t)
def Cert.S_star (C : Cert) : ℚ := ((C.d : ℚ) * (C.L + C.U) - C.r) / (C.L * C.U)
def Cert.H_star (C : Cert) : ℚ := (1 / C.L + 1 / C.U) * (1 / C.m0 - 1) - C.r / (C.L * C.U)
def Cert.h_star (C : Cert) : ℚ := C.r / (C.U ^ 2)
def Cert.b (C : Cert) : ℚ := C.a ^ 2 / (2 * (C.A0 - C.a))
def Cert.H (C : Cert) : ℚ := C.c - C.a ^ 2 * C.S_star - C.b ^ 2 * C.W0 ^ 2
def Cert.E (C : Cert) : ℚ := 2 * C.b * C.W0 * C.nu
def Cert.B (C : Cert) (t σ : ℚ) : ℚ := -C.H - 1 + t + 4 * C.a - σ * C.E
def Cert.Cpoly (C : Cert) (t σ : ℚ) : ℚ := C.H * (1 - t) - σ * C.E * (2 * C.A0 - 1 + t)
def Cert.margin (C : Cert) (t σ : ℚ) : ℚ := C.Cpoly t σ - (C.B t σ) ^ 2 / 4

/-- Closed rational certificate predicate for the contact-simplex cover on `[r, J]`
(soundness of `Cert.Valid → covering` is established in the companion paper). -/
def Cert.Valid (C : Cert) : Prop :=
  C.J' < C.r ∧ C.r < C.J ∧
  0 < C.U ∧ 0 < C.L ∧
  0 < C.m0 ∧ C.g C.m0 < 0 ∧
  C.a < C.A0 ∧ 0 < C.W0 ∧
  2 * C.S_star < C.H_star + C.h_star ∧
  C.U * (C.H_star - C.S_star) * (C.S_star - C.h_star) < C.W0 ^ 2 ∧
  C.J < C.nu ^ 2 ∧
  C.c < 1 / 4 ∧
  0 < C.margin C.r (-1) ∧
  0 < C.margin C.r 1 ∧
  0 < C.margin C.J (-1) ∧
  0 < C.margin C.J 1

/-- Completing-the-square algebraic lemma justifying why a positive `Cert.margin`
certifies strict positivity of the endpoint quadratic `q^2 + B q + C` for all real `q`. -/
theorem endpoint_poly_pos {B C q : ℝ} (hm : 0 < C - B ^ 2 / 4) :
    0 < q ^ 2 + B * q + C := by
  nlinarith [sq_nonneg (q + B / 2)]

/-- Improved `d = 4` certificate: `r = 3843/10000 < 123/320`, `c = 24999/100000`. -/
def certD4 : Cert :=
  { d := 4
    r := 3843 / 10000
    m0 := 134620 / 1000000
    a := 3222 / 100000
    A0 := 13878 / 100000
    W0 := 15511 / 1000
    nu := 633 / 1000
    c := 24999 / 100000 }

/-- Improved `d = 5` certificate: `r = 4077/10000 < 51/125`, `c = 24999/100000`. -/
def certD5 : Cert :=
  { d := 5
    r := 4077 / 10000
    m0 := 120823 / 1000000
    a := 2967 / 100000
    A0 := 13128 / 100000
    W0 := 12882 / 1000
    nu := 646 / 1000
    c := 24999 / 100000 }

/-- Improved `d = 6` certificate: `r = 2123/5000 < 17/40`, `c = 24999/100000`. -/
def certD6 : Cert :=
  { d := 6
    r := 2123 / 5000
    m0 := 120252 / 1000000
    a := 2795 / 100000
    A0 := 12652 / 100000
    W0 := 6555 / 1000
    nu := 655 / 1000
    c := 24999 / 100000 }

theorem cert_d4_valid : certD4.Valid := by
  simp only [Cert.Valid, Cert.J, Cert.J', Cert.U, Cert.L, Cert.g, Cert.S_star, Cert.H_star,
    Cert.h_star, Cert.b, Cert.H, Cert.E, Cert.B, Cert.Cpoly, Cert.margin, certD4]
  norm_num

theorem cert_d5_valid : certD5.Valid := by
  simp only [Cert.Valid, Cert.J, Cert.J', Cert.U, Cert.L, Cert.g, Cert.S_star, Cert.H_star,
    Cert.h_star, Cert.b, Cert.H, Cert.E, Cert.B, Cert.Cpoly, Cert.margin, certD5]
  norm_num

theorem cert_d6_valid : certD6.Valid := by
  simp only [Cert.Valid, Cert.J, Cert.J', Cert.U, Cert.L, Cert.g, Cert.S_star, Cert.H_star,
    Cert.h_star, Cert.b, Cert.H, Cert.E, Cert.B, Cert.Cpoly, Cert.margin, certD6]
  norm_num

/-- Arithmetic difference between the prior Phase-1 rational thresholds (`123/320`, `51/125`,
`17/40`) and the improved `certD4/5/6.r` thresholds in `d = 4, 5, 6`. -/
theorem threshold_improvements :
    (123 / 320 : ℚ) - certD4.r = 3 / 40000 ∧
    (51 / 125 : ℚ) - certD5.r = 3 / 10000 ∧
    (17 / 40 : ℚ) - certD6.r = 1 / 2500 := by
  simp only [certD4, certD5, certD6]
  norm_num

end ContactSimplexPhase2

/-! ## 2. Universal Two-Distance Formula, Hypersimplices `Δ(n, 2)`, & Odd Demicubes -/

namespace SphericalDiameterGraphs

/-- Algebraic two-distance barycenter criterion: for `t_- < 1` and `k > 0`, the barycenter
squared-radius ratio `(k - 1)/k * (1 - t_+)/(2(1 - t_-))` is strictly below `1/4` iff
`2(k - 1)(1 - t_+) < k(1 - t_-)`. (Applies geometrically to two-distance spherical vertex sets
with `t_- < t_+ < 1` and largest color-class size `k`.) -/
theorem two_distance_barycenter_iff {t_minus t_plus : ℝ} (hminus : t_minus < 1)
    {k : ℝ} (hk : 0 < k) :
    ((k - 1) / k) * ((1 - t_plus) / (2 * (1 - t_minus))) < 1 / 4 ↔
      2 * (k - 1) * (1 - t_plus) < k * (1 - t_minus) := by
  have hden : 0 < 2 * (1 - t_minus) := by linarith
  have hkden : 0 < k * (2 * (1 - t_minus)) := mul_pos hk hden
  rw [div_mul_div_comm, div_lt_div_iff₀ hkden (by norm_num : (0 : ℝ) < 4)]
  constructor <;> intro h <;> linarith

/-- Explicit `(n - 2)`-coloring of pairs `(i, j)` with `i < j < n` for the Kneser graph `KG(n, 2)`:
color `(i, j)` by `min i (n - 3)`. -/
def kneserColor (n : Nat) (p : Nat × Nat) : Nat :=
  min p.1 (n - 3)

/-- Any pair `(i, j)` with `i < j < n` receives a color `< n - 2` when `n ≥ 5`. -/
theorem kneserColor_lt {n : Nat} (hn : 5 ≤ n) (p : Nat × Nat) :
    kneserColor n p < n - 2 := by
  unfold kneserColor
  omega

/-- Properness of `kneserColor` for `KG(n, 2)`: any two pairs `(i, j)` and `(a, b)` with
`i < j < n`, `a < b < n`, and the same color must intersect (hence are non-adjacent in `KG(n, 2)`). -/
theorem kneserColor_proper {n : Nat} (hn : 5 ≤ n) {i j a b : Nat}
    (hij : i < j) (hjn : j < n) (hab : a < b) (hbn : b < n)
    (hcol : kneserColor n (i, j) = kneserColor n (a, b)) :
    i = a ∨ i = b ∨ j = a ∨ j = b := by
  unfold kneserColor at hcol
  by_cases hi : i < n - 3
  · have h1 : min i (n - 3) = i := Nat.min_eq_left (by omega)
    rw [h1] at hcol
    have ha : a < n - 3 := by omega
    have h2 : min a (n - 3) = a := Nat.min_eq_left (by omega)
    rw [h2] at hcol
    exact Or.inl hcol
  · have h1 : min i (n - 3) = n - 3 := Nat.min_eq_right (by omega)
    rw [h1] at hcol
    have ha : n - 3 ≤ a := by omega
    -- Both pairs are 2-subsets of the 3-element set `{n - 3, n - 2, n - 1}`, so they intersect.
    omega

/-- Algebraic inequality underlying the star/triangle chromatic lower-bound obstruction for
`KG(n, 2)`: for every integer `u`, `u^2 - 7u + 18 > 0` and `6(u - 3) < u(u - 1)`. -/
theorem kneser_lower_bound_obstruction (u : ℤ) :
    0 < u ^ 2 - 7 * u + 18 ∧ 6 * (u - 3) < u * (u - 1) := by
  have h1 : 4 * (u ^ 2 - 7 * u + 18) = (2 * u - 7) ^ 2 + 23 := by ring
  have hpos : 0 < u ^ 2 - 7 * u + 18 := by nlinarith [sq_nonneg (2 * u - 7)]
  exact ⟨hpos, by nlinarith⟩

/-- Hypersimplex `Δ(n, 2)` (`n ≥ 5`) barycenter ratio arithmetic:
`(n - 2)/(4(n - 1)) < 1/4` with exact slack `1/(4(n - 1))`. -/
theorem hypersimplex_bounds {n : Nat} (hn : 5 ≤ n) :
    (((n : ℝ) - 2) / (4 * ((n : ℝ) - 1))) < 1 / 4 ∧
    (1 : ℝ) / 4 - ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) = 1 / (4 * ((n : ℝ) - 1)) := by
  have hn' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : (0 : ℝ) < 4 * ((n : ℝ) - 1) := by linarith
  constructor
  · rw [div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
    linarith
  · have hne : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]
    ring

/-- Specialization at `Δ(5, 2)` in `ℝ^4` (Petersen diameter graph): `R^2/D^2 = 3/10` lies
strictly below the `d = 4` contact-simplex threshold `r_0(4) = 3843/10000`, and the barycenter
ratio is `3/16 < 1/4`. -/
theorem hypersimplex_d4_petersen :
    (((5 : ℚ) - 2) / (2 * 5)) = 3 / 10 ∧
    (3 / 10 : ℚ) < 3843 / 10000 ∧
    (((5 : ℚ) - 2) / (4 * (5 - 1))) = 3 / 16 ∧
    (3 / 16 : ℚ) < 1 / 4 := by
  norm_num

/-- **Exact Coordinate Barycenter Derivation for Odd Demicubes `hγ_n` (`n ≥ 5` odd):**
Represent `hγ_n` by all `2^(n-1)` vertices `v ∈ {-1, +1}^n` with even parity (`∏ v_i = 1`).
Because `n` is odd, `-v ∉ hγ_n`, so diameter pairs differ in `n - 1` coordinates with
`D² = 4(n - 1)` and `R²/D² = n/(4(n - 1))`. Partitioning `hγ_n` into the 4 classes
`C_{s0, s1} = {v ∈ hγ_n : v_0 = s0, v_1 = s1}` (each of size `k = 2^(n-3)`, no diameter pairs
since any two vertices in `C_{s0, s1}` agree in ≥ 2 coordinates), the exact barycenter of
`C_{s0, s1}` is `b = (s0, s1, 0, ..., 0)` (for `n ≥ 5`, the remaining `n - 2 ≥ 3` parity-constrained
coordinates average to `0`). For every vertex `v ∈ C_{s0, s1}`, the squared distance to `b`
is identically `‖v - b‖² = n - 2`, giving exact barycenter squared-radius ratio
`‖v - b‖² / D² = (n - 2) / (4(n - 1)) < 1/4`.

Note: for odd `n ≥ 7`, `hγ_n` is a *multi-distance* set (not two-distance), so applying the
two-distance formula with worst-case `t_+ = (6 - n)/n` would over-estimate the radius; the
exact ratio uses the true barycenter `b` (equivalently the average intra-class inner product). -/
theorem odd_demicube_coord_barycenter {n : Nat} (hn : 5 ≤ n)
    (s0 s1 : ℝ) (v : Fin n → ℝ) (hv : ∀ i : Fin n, (v i) ^ 2 = 1)
    (h0 : v ⟨0, by omega⟩ = s0) (h1 : v ⟨1, by omega⟩ = s1) :
    let b : Fin n → ℝ := fun i => if i.val = 0 then s0 else if i.val = 1 then s1 else 0
    (∑ i : Fin n, (v i - b i) ^ 2) = (n : ℝ) - 2 ∧
    (∑ i : Fin n, (v i - b i) ^ 2) / (4 * ((n : ℝ) - 1)) = ((n : ℝ) - 2) / (4 * ((n : ℝ) - 1)) ∧
    (∑ i : Fin n, (v i - b i) ^ 2) / (4 * ((n : ℝ) - 1)) < 1 / 4 := by
  intro b
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro h
    have := congrArg Fin.val h
    norm_num [i0, i1] at this
  have hterm : ∀ i : Fin n, (v i - b i) ^ 2 = if i = i0 ∨ i = i1 then 0 else 1 := by
    intro i
    by_cases hi0 : i = i0
    · subst hi0
      simp [b, i0, h0]
    · by_cases hi1 : i = i1
      · subst hi1
        simp [b, i1, h1]
      · have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
        simp only [hi0, hi1, or_self, ↓reduceIte, b, hv0, hv1, sub_zero]
        exact hv i
  have hsum : (∑ i : Fin n, (v i - b i) ^ 2) = (n : ℝ) - 2 := by
    simp_rw [hterm]
    have hsplit :
        (∑ i : Fin n, (if i = i0 ∨ i = i1 then (0 : ℝ) else 1)) +
          (∑ i : Fin n, (if i = i0 ∨ i = i1 then (1 : ℝ) else 0)) = (n : ℝ) := by
      rw [← Finset.sum_add_distrib]
      have h1' : ∀ i : Fin n,
          (if i = i0 ∨ i = i1 then (0 : ℝ) else 1) +
            (if i = i0 ∨ i = i1 then (1 : ℝ) else 0) = 1 := by
        intro i; by_cases h : i = i0 ∨ i = i1 <;> simp [h]
      simp_rw [h1']
      simp
    have htwo : (∑ i : Fin n, (if i = i0 ∨ i = i1 then (1 : ℝ) else 0)) = 2 := by
      have hmem : ∀ i : Fin n,
          (if i = i0 ∨ i = i1 then (1 : ℝ) else 0) =
            (if i ∈ ({i0, i1} : Finset (Fin n)) then (1 : ℝ) else 0) := by
        intro i; simp
      simp_rw [hmem]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Finset.card_pair hne]
      norm_num
    linarith
  refine ⟨hsum, by rw [hsum], ?_⟩
  rw [hsum]
  exact (hypersimplex_bounds hn).1

/-- Specialization of `odd_demicube_coord_barycenter` at `n = 7` (`N = 64`, 4 classes of size
`k = 16`): `R²/D² = 7/24`, average intra-class inner product among the `15` other vertices in
`C_{s0, s1}` is `t̄ = (10 · (3/7) + 5 · (-1/7)) / 15 = 5/21`, and both the direct coordinate
formula `(7 - 2)/(4(7 - 1))` and the exact average-inner-product formula
`(15/16) · (1 - 5/21) / (2(1 - (-5/7)))` equal `5/24 < 1/4`. -/
theorem odd_demicube_d7 :
    (7 : ℚ) / (4 * (7 - 1)) = 7 / 24 ∧
    ((10 * (3 / 7 : ℚ) + 5 * (-1 / 7)) / 15) = 5 / 21 ∧
    ((16 - 1 : ℚ) / 16) * ((1 - 5 / 21) / (2 * (1 - (-5 / 7)))) = 5 / 24 ∧
    (7 - 2 : ℚ) / (4 * (7 - 1)) = 5 / 24 ∧
    (5 / 24 : ℚ) < 1 / 4 := by
  norm_num

end SphericalDiameterGraphs

/-! ## 3. Infinite Root Polytope Family `D_n` (`n ≥ 4`) -/

namespace RootPolytopeDn

def b (n : Nat) : Nat := n * (n - 1) / 2
def N (n : Nat) : Nat := 2 * n * (n - 1)
def deg (n : Nat) : Nat := 4 * (n - 2)
def shell2 (n : Nat) : Nat := 2 * n ^ 2 - 6 * n + 6
def T (n : Nat) : Nat := 4 * n ^ 2 - 8 * n + 7
def W (n : Nat) : Nat := n * (n - 1) * (4 * n ^ 2 - 8 * n + 7)
def eigTop (n : Nat) : Nat := T n + 2 * n - 1
def eig2 (n : Nat) : Nat := T n + 2 * n - 7
def eig3 (n : Nat) : Nat := T n + 1
def eig4 (n : Nat) : Nat := T n - 3
def F (n : Nat) : Nat := 4 * N n + 1 - 3 * deg n

lemma two_mul_b (n : Nat) : 2 * b n = n * (n - 1) := by
  unfold b
  have h2 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩
      ring
    · refine ⟨(2 * k + 1) * k, ?_⟩
      simp only [Nat.add_sub_cancel]
      ring
  exact Nat.mul_div_cancel' h2

/-- Exact shell count, transmission, and Wiener index identities for `D_n` (`n ≥ 4`). -/
theorem shell_and_wiener {n : Nat} (hn : 4 ≤ n) :
    1 + deg n + shell2 n + 1 = N n ∧
    deg n + 2 * shell2 n + 3 = T n ∧
    N n * T n = 2 * W n := by
  have h1 : 1 ≤ n := by omega
  have h2 : 2 ≤ n := by omega
  have h3 : 6 * n ≤ 2 * n ^ 2 := by nlinarith
  have h4 : 8 * n ≤ 4 * n ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · unfold deg shell2 N
    zify [h1, h2, h3]
    ring
  · unfold deg shell2 T
    zify [h2, h3, h4]
    ring
  · unfold N T W
    zify [h1, h4]
    ring

/-- Exact multiplicity sum, spectral trace `= 2W`, and Frobenius norm `= N(T^2 + F)` for all `D_n` (`n ≥ 4`). -/
theorem spectral_identities {n : Nat} (hn : 4 ≤ n) :
    n + (n - 1) + (b n + n * (n - 2)) + (b n - n) + 1 = N n ∧
    n * eigTop n + (n - 1) * eig2 n + (b n + n * (n - 2)) * eig3 n + (b n - n) * eig4 n =
      2 * W n ∧
    n * eigTop n ^ 2 + (n - 1) * eig2 n ^ 2 + (b n + n * (n - 2)) * eig3 n ^ 2 +
      (b n - n) * eig4 n ^ 2 = N n * (T n ^ 2 + F n) := by
  have h1n : 1 ≤ n := by omega
  have h2n : 2 ≤ n := by omega
  have h8n : 8 * n ≤ 4 * n ^ 2 := by nlinarith
  have h2b : 2 * b n = n * (n - 1) := two_mul_b n
  have hbn : n ≤ b n := by
    have hmul : 2 * n ≤ n * (n - 1) := by
      calc 2 * n = n * 2 := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have hTge : 3 ≤ T n := by
    unfold T
    have : 4 * n ^ 2 - 8 * n + 7 ≥ 7 := by omega
    omega
  have hFge : 3 * deg n ≤ 4 * N n + 1 := by
    unfold deg N
    have hNge : 24 ≤ 2 * n * (n - 1) := by
      have : 3 ≤ n - 1 := by omega
      nlinarith
    have : 12 * (n - 2) ≤ 8 * n * (n - 1) + 1 := by
      zify [h1n, h2n]; nlinarith
    linarith
  have hT_z : (T n : ℤ) = 4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 := by
    unfold T; zify [h8n]
  have hN_z : (N n : ℤ) = 2 * (n : ℤ) * ((n : ℤ) - 1) := by
    unfold N; zify [h1n]
  have hW_z : (W n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7) := by
    unfold W; zify [h1n, h8n]
  have h2b_z : 2 * (b n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have := congrArg (Int.ofNat) h2b
    simpa [Int.ofNat_eq_natCast, h1n] using this
  have hdeg_z : (deg n : ℤ) = 4 * ((n : ℤ) - 2) := by
    unfold deg; zify [h2n]
  have hF_z : (F n : ℤ) = 4 * (N n : ℤ) + 1 - 3 * (deg n : ℤ) := by
    unfold F; zify [hFge]
  have h1 : (eigTop n : ℤ) = (T n : ℤ) + 2 * (n : ℤ) - 1 := by
    unfold eigTop; omega
  have h2 : (eig2 n : ℤ) = (T n : ℤ) + 2 * (n : ℤ) - 7 := by
    unfold eig2; omega
  have h3 : (eig3 n : ℤ) = (T n : ℤ) + 1 := by
    unfold eig3; omega
  have h4 : (eig4 n : ℤ) = (T n : ℤ) - 3 := by
    unfold eig4; omega
  refine ⟨?_, ?_, ?_⟩
  · zify [hbn, h1n, h2n]
    linarith [h2b_z, hN_z]
  · zify [hbn, h1n, h2n]
    rw [h1, h2, h3, h4, hT_z, hW_z]
    have hmul : 2 * ((n : ℤ) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 2 * (n : ℤ) - 1) +
        ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 2 * (n : ℤ) - 7) +
        ((b n : ℤ) + (n : ℤ) * ((n : ℤ) - 2)) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 1) +
        ((b n : ℤ) - (n : ℤ)) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 - 3)) =
        4 * ((n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7)) := by
      linear_combination (8 * (n : ℤ) ^ 2 - 16 * (n : ℤ) + 12) * h2b_z
    linarith
  · zify [hbn, h1n, h2n]
    rw [h1, h2, h3, h4, hF_z, hdeg_z, hT_z, hN_z]
    have hmul : 2 * ((n : ℤ) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 2 * (n : ℤ) - 1) ^ 2 +
        ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 2 * (n : ℤ) - 7) ^ 2 +
        ((b n : ℤ) + (n : ℤ) * ((n : ℤ) - 2)) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 + 1) ^ 2 +
        ((b n : ℤ) - (n : ℤ)) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 - 3) ^ 2) =
        2 * (2 * (n : ℤ) * ((n : ℤ) - 1) *
          ((4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7) ^ 2 +
            (4 * (2 * (n : ℤ) * ((n : ℤ) - 1)) + 1 - 3 * (4 * ((n : ℤ) - 2))))) := by
      linear_combination (32 * (n : ℤ) ^ 4 - 128 * (n : ℤ) ^ 3 + 224 * (n : ℤ) ^ 2 -
        192 * (n : ℤ) + 80) * h2b_z
    linarith

/-- Specialization of `D_n` at `n = 4` recovers the 24-cell (`46^4, 40^17, 36^2, 0`). -/
theorem specialization_24cell :
    N 4 = 24 ∧ T 4 = 39 ∧ W 4 = 468 ∧
    eigTop 4 = 46 ∧ eig2 4 = 40 ∧ eig3 4 = 40 ∧ eig4 4 = 36 ∧
    (4 - 1) + (b 4 + 4 * (4 - 2)) = 17 ∧ b 4 - 4 = 2 := by
  decide

/-- Distance-Laplacian cubic-slack bound (`D_n` branch, `n ≥ 4`):
for every `n ≥ 4` and positive rank `r ≥ 1`, `r * eigTop n < W n + choose (r + 2) 3`,
via `8 * eigTop(n)^3 ≤ 9 * W(n)^2`. -/
theorem top_eigenvalue_cubic_slack_strict {n : Nat} (hn : 4 ≤ n) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * (eigTop n : ℝ) < (W n : ℝ) + (Nat.choose (r + 2) 3 : ℝ) := by
  apply cubic_brouwer_sufficient (by positivity) (by positivity) _ hr
  have h1n : 1 ≤ n := by omega
  have h8n : 8 * n ≤ 4 * n ^ 2 := by nlinarith
  have hT_r : (T n : ℝ) = 4 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 7 := by
    exact_mod_cast (show (T n : ℤ) = 4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7 by
      unfold T; zify [h8n])
  have hW_r : (W n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * (4 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 7) := by
    exact_mod_cast (show (W n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * (4 * (n : ℤ) ^ 2 - 8 * (n : ℤ) + 7) by
      unfold W; zify [h1n, h8n])
  have hM_r : (eigTop n : ℝ) = 4 * (n : ℝ) ^ 2 - 6 * (n : ℝ) + 6 := by
    have hM_z : (eigTop n : ℤ) = (T n : ℤ) + 2 * (n : ℤ) - 1 := by unfold eigTop; omega
    have hM_r' : (eigTop n : ℝ) = (T n : ℝ) + 2 * (n : ℝ) - 1 := by exact_mod_cast hM_z
    linarith
  rw [hW_r, hM_r]
  set s : ℝ := (n : ℝ) - 4
  have hs : 0 ≤ s := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_eq : (n : ℝ) = s + 4 := by ring
  rw [hn_eq]
  have hdiff :
      9 * ((s + 4) * (s + 4 - 1) * (4 * (s + 4) ^ 2 - 8 * (s + 4) + 7)) ^ 2 -
        8 * (4 * (s + 4) ^ 2 - 6 * (s + 4) + 6) ^ 3 =
      144 * s ^ 8 + 3744 * s ^ 7 + 42184 * s ^ 6 + 269088 * s ^ 5 + 1061457 * s ^ 4 +
        2642798 * s ^ 3 + 4031169 * s ^ 2 + 3405480 * s + 1192528 := by
    ring
  nlinarith [sq_nonneg s, pow_nonneg hs 3, pow_nonneg hs 4, pow_nonneg hs 5,
    pow_nonneg hs 6, pow_nonneg hs 7, pow_nonneg hs 8]

end RootPolytopeDn

/-! ## 4. Infinite Hypercube `Q_n` (`n ≥ 2`) & Halved-Cube `hγ_n` (`n ≥ 4`) Families -/

namespace CubeFamilies

/-- Cube `Q_n`: `N = 2^n`, `T = n * 2^(n-1)`, `W = n * 2^(2n-2)`, `M = (n+1) * 2^(n-1)`. -/
def qN (n : Nat) : Nat := 2 ^ n
def qT (n : Nat) : Nat := n * 2 ^ (n - 1)
def qW (n : Nat) : Nat := n * 2 ^ (2 * n - 2)
def qM (n : Nat) : Nat := (n + 1) * 2 ^ (n - 1)

/-- Halved cube `hγ_n` (`n ≥ 4`): `N = 2^(n-1)`, `T = n * 2^(n-3)`, `W = n * 2^(2n-5)`,
`M = (n+1) * 2^(n-3)`. -/
def hN (n : Nat) : Nat := 2 ^ (n - 1)
def hT (n : Nat) : Nat := n * 2 ^ (n - 3)
def hW (n : Nat) : Nat := n * 2 ^ (2 * n - 5)
def hM (n : Nat) : Nat := (n + 1) * 2 ^ (n - 3)

/-- Exact multiplicity, trace, and Frobenius identities for `Q_n` (`n ≥ 2`). -/
theorem cube_spectral_identities {n : Nat} (hn : 2 ≤ n) :
    n + (qN n - 1 - n) + 1 = qN n ∧
    n * qM n + (qN n - 1 - n) * qT n = 2 * qW n ∧
    n * qM n ^ 2 + (qN n - 1 - n) * qT n ^ 2 =
      qN n * qT n ^ 2 + n * (n + 1) * 2 ^ (2 * n - 2) := by
  have hpow : 1 + n ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk
      · decide
      · have ih' := ih (by omega)
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have h2sq : 2 ^ (2 * n - 2) = 2 ^ (n - 1) * 2 ^ (n - 1) := by
    rw [← pow_add, show (n - 1) + (n - 1) = 2 * n - 2 by omega]
  have hsub1 : 1 ≤ 2 ^ n := by omega
  have hsub2 : n ≤ 2 ^ n - 1 := by omega
  have h2pow_z : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by exact_mod_cast h2pow
  have h2sq_z : (2 : ℤ) ^ (2 * n - 2) = (2 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (n - 1) := by
    exact_mod_cast h2sq
  refine ⟨by unfold qN; omega, ?_, ?_⟩
  · unfold qN qM qT qW
    zify [hsub1, hsub2]
    rw [h2pow_z, h2sq_z]
    ring
  · unfold qN qM qT
    zify [hsub1, hsub2]
    rw [h2pow_z, h2sq_z]
    ring

/-- Exact multiplicity, trace, and Frobenius identities for the halved cube `hγ_n` (`n ≥ 4`). -/
theorem halved_cube_spectral_identities {n : Nat} (hn : 4 ≤ n) :
    n + (hN n - 1 - n) + 1 = hN n ∧
    n * hM n + (hN n - 1 - n) * hT n = 2 * hW n ∧
    n * hM n ^ 2 + (hN n - 1 - n) * hT n ^ 2 =
      hN n * hT n ^ 2 + n * (n + 1) * 2 ^ (2 * n - 6) := by
  have hsub : n + 1 ≤ hN n := by
    unfold hN
    induction n with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk
      · decide
      · have ih' := ih (by omega)
        have hstep : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        simp only [Nat.add_sub_cancel]
        omega
  have h2pow : 2 ^ (n - 1) = 4 * 2 ^ (n - 3) := by
    conv_lhs => rw [show n - 1 = (n - 3) + 2 by omega, pow_add]
    ring
  have h2w : 2 ^ (2 * n - 5) = 2 * 2 ^ (n - 3) * 2 ^ (n - 3) := by
    have : 2 ^ (n - 3) * 2 ^ (n - 3) = 2 ^ (2 * n - 6) := by
      rw [← pow_add, show (n - 3) + (n - 3) = 2 * n - 6 by omega]
    rw [mul_assoc, this, ← pow_succ', show 2 * n - 6 + 1 = 2 * n - 5 by omega]
  have h2f : 2 ^ (2 * n - 6) = 2 ^ (n - 3) * 2 ^ (n - 3) := by
    rw [← pow_add, show (n - 3) + (n - 3) = 2 * n - 6 by omega]
  have hsub1 : 1 ≤ 2 ^ (n - 1) := by unfold hN at hsub; omega
  have hsub2 : n ≤ 2 ^ (n - 1) - 1 := by unfold hN at hsub; omega
  have h1 : (2 : ℤ) ^ (n - 1) = 4 * (2 : ℤ) ^ (n - 3) := by exact_mod_cast h2pow
  have h2w_z : (2 : ℤ) ^ (2 * n - 5) = 2 * (2 : ℤ) ^ (n - 3) * (2 : ℤ) ^ (n - 3) := by
    exact_mod_cast h2w
  have h2f_z : (2 : ℤ) ^ (2 * n - 6) = (2 : ℤ) ^ (n - 3) * (2 : ℤ) ^ (n - 3) := by
    exact_mod_cast h2f
  refine ⟨by unfold hN at hsub ⊢; omega, ?_, ?_⟩
  · unfold hN hM hT hW
    zify [hsub1, hsub2]
    rw [h1, h2w_z]
    ring
  · unfold hN hM hT
    zify [hsub1, hsub2]
    rw [h1, h2f_z]
    ring

/-- Core exponential inequality `8 * (n + 1)^3 ≤ 9 * 2^(n - 1) * n^2` for all `n ≥ 4`,
governing both `Q_n` and `hγ_n` simultaneously. -/
lemma cube_ratio_ineq {n : Nat} (hn : 4 ≤ n) :
    8 * (n + 1) ^ 3 ≤ 9 * 2 ^ (n - 1) * n ^ 2 := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (show 3 ≤ k by omega) with rfl | hk
    · decide
    · have ih' := ih (by omega)
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      have hstep : (k + 2) ^ 3 * k ^ 2 ≤ 2 * (k + 1) ^ 3 * (k + 1) ^ 2 := by
        obtain ⟨s, rfl⟩ : ∃ s, k = s + 4 := ⟨k - 4, by omega⟩
        have hpoly : 2 * (s + 4 + 1) ^ 3 * (s + 4 + 1) ^ 2 =
            (s + 4 + 2) ^ 3 * (s + 4) ^ 2 +
            (s ^ 5 + 24 * s ^ 4 + 232 * s ^ 3 + 1132 * s ^ 2 + 2794 * s + 2794) := by ring
        omega
      nlinarith

/-- Distance-Laplacian cubic-slack bound (`Q_n` branch, `n ≥ 4`):
for every `n ≥ 4` and `r ≥ 1`, `r * qM n < qW n + choose (r + 2) 3`. -/
theorem cube_top_eigenvalue_cubic_slack_strict {n : Nat} (hn : 4 ≤ n) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * (qM n : ℝ) < (qW n : ℝ) + (Nat.choose (r + 2) 3 : ℝ) := by
  apply cubic_brouwer_sufficient (by positivity) (by positivity) _ hr
  have hineq : (8 : ℝ) * ((n : ℝ) + 1) ^ 3 ≤ 9 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 := by
    exact_mod_cast cube_ratio_ineq hn
  have hW : (qW n : ℝ) = (n : ℝ) * (2 : ℝ) ^ (2 * n - 2) := by
    unfold qW; push_cast; rfl
  have hM : (qM n : ℝ) = ((n : ℝ) + 1) * (2 : ℝ) ^ (n - 1) := by
    unfold qM; push_cast; rfl
  rw [hW, hM]
  have h2pow : ((2 : ℝ) ^ (2 * n - 2)) ^ 2 = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 1)) ^ 3 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  have h3nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (n - 1)) ^ 3 := by positivity
  calc
    8 * (((n : ℝ) + 1) * (2 : ℝ) ^ (n - 1)) ^ 3
        = (8 * ((n : ℝ) + 1) ^ 3) * ((2 : ℝ) ^ (n - 1)) ^ 3 := by ring
    _ ≤ (9 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ (n - 1)) ^ 3 :=
        mul_le_mul_of_nonneg_right hineq h3nonneg
    _ = 9 * ((n : ℝ) * (2 : ℝ) ^ (2 * n - 2)) ^ 2 := by
        rw [mul_pow, h2pow]; ring

/-- Distance-Laplacian cubic-slack bound (Halved-cube `hγ_n` branch, `n ≥ 4`):
for every `n ≥ 4` and `r ≥ 1`, `r * hM n < hW n + choose (r + 2) 3`. -/
theorem halved_cube_top_eigenvalue_cubic_slack_strict {n : Nat} (hn : 4 ≤ n) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * (hM n : ℝ) < (hW n : ℝ) + (Nat.choose (r + 2) 3 : ℝ) := by
  apply cubic_brouwer_sufficient (by positivity) (by positivity) _ hr
  have hineq : (8 : ℝ) * ((n : ℝ) + 1) ^ 3 ≤ 9 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2 := by
    exact_mod_cast cube_ratio_ineq hn
  have hW : (hW n : ℝ) = (n : ℝ) * (2 : ℝ) ^ (2 * n - 5) := by
    unfold hW; push_cast; rfl
  have hM : (hM n : ℝ) = ((n : ℝ) + 1) * (2 : ℝ) ^ (n - 3) := by
    unfold hM; push_cast; rfl
  rw [hW, hM]
  have h2pow : ((2 : ℝ) ^ (2 * n - 5)) ^ 2 = (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ (n - 3)) ^ 3 := by
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  have h3nonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ (n - 3)) ^ 3 := by positivity
  calc
    8 * (((n : ℝ) + 1) * (2 : ℝ) ^ (n - 3)) ^ 3
        = (8 * ((n : ℝ) + 1) ^ 3) * ((2 : ℝ) ^ (n - 3)) ^ 3 := by ring
    _ ≤ (9 * (2 : ℝ) ^ (n - 1) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ (n - 3)) ^ 3 :=
        mul_le_mul_of_nonneg_right hineq h3nonneg
    _ = 9 * ((n : ℝ) * (2 : ℝ) ^ (2 * n - 5)) ^ 2 := by
        rw [mul_pow, h2pow]; ring

/-- Base cases `Q_2` (unique equality `Δ_2 = 0`) and `Q_3` (unique strict minimum `Δ_4 = 8`). -/
def q2Spec : List Nat := [6, 6, 4, 0]
def q3Spec : List Nat := [16, 16, 16, 12, 12, 12, 12, 0]

theorem q2_brouwer_exact :
    (∀ i : Fin 4, (q2Spec.take (i.val + 1)).sum ≤ 8 + Nat.choose (i.val + 3) 3) ∧
    (8 + Nat.choose 4 3 - (q2Spec.take 2).sum = 0) ∧
    (∀ i : Fin 4, i.val + 1 ≠ 2 → (q2Spec.take (i.val + 1)).sum < 8 + Nat.choose (i.val + 3) 3) := by
  decide

theorem q3_brouwer_exact :
    (∀ i : Fin 8, (q3Spec.take (i.val + 1)).sum < 48 + Nat.choose (i.val + 3) 3) ∧
    (48 + Nat.choose 6 3 - (q3Spec.take 4).sum = 8) ∧
    (∀ i : Fin 8, i.val + 1 ≠ 4 →
      8 < 48 + Nat.choose (i.val + 3) 3 - (q3Spec.take (i.val + 1)).sum) := by
  decide

end CubeFamilies

/-! ## 5. Infinite Johnson Family `J(n, 2)` (`n ≥ 4`) -/

namespace JohnsonFamily

def N (n : Nat) : Nat := n * (n - 1) / 2
def deg (n : Nat) : Nat := 2 * (n - 2)
def T (n : Nat) : Nat := (n - 1) * (n - 2)
def W (n : Nat) : Nat := N n * T n / 2
def eigTop (n : Nat) : Nat := n * (n - 2)
def F (n : Nat) : Nat := 4 * (N n - 1) - 3 * deg n

lemma two_mul_N (n : Nat) : 2 * N n = n * (n - 1) := by
  unfold N
  have h2 : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨k * (2 * k - 1), ?_⟩; ring
    · refine ⟨(2 * k + 1) * k, ?_⟩; simp only [Nat.add_sub_cancel]; ring
  exact Nat.mul_div_cancel' h2

lemma four_mul_W (n : Nat) : 4 * W n = n * (n - 1) * (n - 1) * (n - 2) := by
  unfold W T
  have h2N := two_mul_N n
  have hdvd : 2 ∣ N n * ((n - 1) * (n - 2)) := by
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨N n * (k * (n - 2)), ?_⟩; rw [hk]; ring
    · rcases Nat.even_or_odd (n - 2) with ⟨m, hm⟩ | ⟨m, hm⟩
      · refine ⟨N n * ((n - 1) * m), ?_⟩; rw [hm]; ring
      · omega
  have h2W : 2 * (N n * ((n - 1) * (n - 2)) / 2) = N n * ((n - 1) * (n - 2)) :=
    Nat.mul_div_cancel' hdvd
  calc
    4 * (N n * ((n - 1) * (n - 2)) / 2)
        = 2 * (2 * (N n * ((n - 1) * (n - 2)) / 2)) := by ring
    _ = 2 * (N n * ((n - 1) * (n - 2))) := by rw [h2W]
    _ = (2 * N n) * ((n - 1) * (n - 2)) := by ring
    _ = n * (n - 1) * (n - 1) * (n - 2) := by rw [h2N]; ring

/-- Exact multiplicity, trace, and Frobenius identities for `J(n, 2)` (`n ≥ 4`). -/
theorem spectral_identities {n : Nat} (hn : 4 ≤ n) :
    (n - 1) + (N n - n) + 1 = N n ∧
    (n - 1) * eigTop n + (N n - n) * T n = 2 * W n ∧
    (n - 1) * eigTop n ^ 2 + (N n - n) * T n ^ 2 = N n * (T n ^ 2 + F n) := by
  have h1n : 1 ≤ n := by omega
  have h2n : 2 ≤ n := by omega
  have h2N := two_mul_N n
  have h4W := four_mul_W n
  have hNn : n ≤ N n := by
    have hmul : 2 * n ≤ n * (n - 1) := by
      calc 2 * n = n * 2 := by ring
      _ ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    omega
  have h2N_z : 2 * (N n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    have := congrArg (Int.ofNat) h2N
    simpa [Int.ofNat_eq_natCast, h1n] using this
  have h4W_z : 4 * (W n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have := congrArg (Int.ofNat) h4W
    simpa [Int.ofNat_eq_natCast, h1n, h2n] using this
  have hFge : 3 * deg n ≤ 4 * (N n - 1) := by
    unfold deg
    have : 1 ≤ N n := by omega
    zify [this, h2n]
    nlinarith [h2N_z]
  have hT_z : (T n : ℤ) = ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    unfold T; zify [h1n, h2n]
  have hM_z : (eigTop n : ℤ) = (n : ℤ) * ((n : ℤ) - 2) := by
    unfold eigTop; zify [h2n]
  have hF_z : (F n : ℤ) = 4 * ((N n : ℤ) - 1) - 6 * ((n : ℤ) - 2) := by
    have h1N : 1 ≤ N n := by omega
    have hFge' : 3 * (2 * (n - 2)) ≤ 4 * (N n - 1) := hFge
    unfold F deg
    zify [hFge', h1N, h2n]
    ring
  refine ⟨by omega, ?_, ?_⟩
  · zify [hNn, h1n]
    rw [hM_z, hT_z]
    have hmul : 2 * (((n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 2)) +
        ((N n : ℤ) - (n : ℤ)) * (((n : ℤ) - 1) * ((n : ℤ) - 2))) = 4 * (W n : ℤ) := by
      linear_combination (((n : ℤ) - 1) * ((n : ℤ) - 2)) * h2N_z - h4W_z
    linarith
  · zify [hNn, h1n]
    rw [hM_z, hT_z, hF_z]
    have hmul : 2 * (((n : ℤ) - 1) * ((n : ℤ) * ((n : ℤ) - 2)) ^ 2 +
        ((N n : ℤ) - (n : ℤ)) * (((n : ℤ) - 1) * ((n : ℤ) - 2)) ^ 2) =
        2 * ((N n : ℤ) * ((((n : ℤ) - 1) * ((n : ℤ) - 2)) ^ 2 +
          (4 * ((N n : ℤ) - 1) - 6 * ((n : ℤ) - 2)))) := by
      linear_combination (-(4 * (N n : ℤ)) - 2 * (n : ℤ) * ((n : ℤ) - 1) +
          (6 * (n : ℤ) - 8)) * h2N_z
    linarith

/-- Distance-Laplacian cubic-slack bound (`J(n, 2)` branch, `n ≥ 5`):
for every `n ≥ 5` and `r ≥ 1`, `r * eigTop n < W n + choose (r + 2) 3`. -/
theorem top_eigenvalue_cubic_slack_strict {n : Nat} (hn : 5 ≤ n) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * (eigTop n : ℝ) < (W n : ℝ) + (Nat.choose (r + 2) 3 : ℝ) := by
  apply cubic_brouwer_sufficient (by positivity) (by positivity) _ hr
  have h1n : 1 ≤ n := by omega
  have h2n : 2 ≤ n := by omega
  have h4W_z : 4 * (W n : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
    have := congrArg (Int.ofNat) (four_mul_W n)
    simpa [Int.ofNat_eq_natCast, h1n, h2n] using this
  have h4W_r : 4 * (W n : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    exact_mod_cast h4W_z
  have hM_z : (eigTop n : ℤ) = (n : ℤ) * ((n : ℤ) - 2) := by
    unfold eigTop; zify [h2n]
  have hM_r : (eigTop n : ℝ) = (n : ℝ) * ((n : ℝ) - 2) := by
    exact_mod_cast hM_z
  set s : ℝ := (n : ℝ) - 5
  have hs : 0 ≤ s := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn_eq : (n : ℝ) = s + 5 := by ring
  have hpoly : 0 ≤ 9 * ((n : ℝ) - 1) ^ 4 - 128 * (n : ℝ) * ((n : ℝ) - 2) := by
    rw [hn_eq]
    have : 9 * (s + 5 - 1) ^ 4 - 128 * (s + 5) * (s + 5 - 2) =
        9 * s ^ 4 + 144 * s ^ 3 + 736 * s ^ 2 + 1280 * s + 384 := by ring
    nlinarith [sq_nonneg s, pow_nonneg hs 3, pow_nonneg hs 4]
  have hfac : 0 ≤ ((n : ℝ) * ((n : ℝ) - 2)) ^ 2 := by positivity
  have hmain : 128 * ((n : ℝ) * ((n : ℝ) - 2)) ^ 3 ≤
      9 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ^ 2 := by
    have hdiff :
        9 * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) ^ 2 -
          128 * ((n : ℝ) * ((n : ℝ) - 2)) ^ 3 =
        ((n : ℝ) * ((n : ℝ) - 2)) ^ 2 * (9 * ((n : ℝ) - 1) ^ 4 - 128 * (n : ℝ) * ((n : ℝ) - 2)) := by
      ring
    nlinarith [mul_nonneg hfac hpoly]
  rw [hM_r]
  nlinarith [h4W_r]

/-- Base case `J(4, 2)` (octahedron `K_{2,2,2}`): unique strict minimum slack `4` at rank `r = 3`. -/
def j4Spec : List Nat := [8, 8, 8, 6, 6, 0]

theorem j4_brouwer_exact :
    (∀ i : Fin 6, (j4Spec.take (i.val + 1)).sum < 18 + Nat.choose (i.val + 3) 3) ∧
    (18 + Nat.choose 5 3 - (j4Spec.take 3).sum = 4) ∧
    (∀ i : Fin 6, i.val + 1 ≠ 3 →
      4 < 18 + Nat.choose (i.val + 3) 3 - (j4Spec.take (i.val + 1)).sum) := by
  decide

end JohnsonFamily

/-! ## 6. Exact Kirchhoff Indices & Effective Resistance Certificates -/

namespace KirchhoffIndices

/-- Closed-form Kirchhoff index of `D_n` (`n ≥ 4`). -/
def kfDn (n : ℚ) : ℚ :=
  let b := n * (n - 1) / 2
  let N := 4 * b
  let k := 4 * (n - 2)
  N * ((n - 1) / (k - 2 * (n - 4)) + (b - n) / (k + 4) + b / k +
       n / (k - 2 * (n - 2)) + n * (n - 2) / (k + 2))

/-- Closed-form Kirchhoff index of `J(n, 2)` (`n ≥ 4`). -/
def kfJohnson (n : ℚ) : ℚ :=
  let N := n * (n - 1) / 2
  N * ((n - 1) / n + (N - n) / (2 * (n - 1)))

/-- Tabulated rational Kirchhoff index arithmetic checks: evaluates `kfDn` at `n = 4` and
`kfJohnson` at `n = 5`, and verifies the exact rational sums `Kf = (N/2) * ∑ m_i r_i` for the
paper's effective-resistance tables of the 24-cell (`D_4`), `E_6`, `E_7`, `E_8`, and 600-cell. -/
theorem exceptional_kirchhoff_exact :
    kfDn 4 = 371 / 5 ∧
    kfJohnson 5 = 57 / 4 ∧
    -- 24-cell (`N = 24`)
    (24 / 2 : ℚ) * (8 * (23 / 96) + 6 * (11 / 40) + 8 * (139 / 480) + 1 * (3 / 10)) = 371 / 5 ∧
    -- Schläfli `2_21` (`E_6`, `N = 27`)
    (27 / 2 : ℚ) * (16 * (13 / 108) + 10 * (7 / 54)) = 87 / 2 ∧
    -- Gosset `3_21` (`E_7`, `N = 56`)
    (56 / 2 : ℚ) * (27 * (55 / 756) + 27 * (289 / 3780) + 1 * (7 / 90)) = 5174 / 45 ∧
    -- Gosset `4_21` (`E_8`, `N = 240`)
    (240 / 2 : ℚ) * (56 * (239 / 6720) + 126 * (5339 / 146160) +
      56 * (7171 / 194880) + 1 * (15 / 406)) = 211733 / 203 ∧
    -- 600-cell (`N = 120`)
    (120 / 2 : ℚ) * (12 * (119 / 720) + 20 * (14293 / 75600) + 12 * (737 / 3780) +
      30 * (1903 / 9450) + 12 * (37 / 180) + 20 * (5231 / 25200) +
      12 * (3179 / 15120) + 1 * (40 / 189)) = 29608 / 21 := by
  simp only [kfDn, kfJohnson]
  norm_num

end KirchhoffIndices

/-! ## 7. 120-Cell Exact Distance-Laplacian Spectrum, Kirchhoff Index, & All-Rank Brouwer -/

namespace Cell120

def shells : List Nat := [1, 4, 12, 24, 36, 52, 68, 76, 78, 72, 64, 56, 40, 12, 4, 1]

def N : Nat := 600
def T : Nat := 4679
def W : Nat := 1403700

/-- Diameter-based sufficient order threshold `⌈4 * (D_g + 1)^3 / 9⌉ = 1821 > 600` at
diameter `D_g = 15` (Huang-type cubic-slack order threshold for distance-Laplacian Brouwer). -/
def huangThresholdD15 : Nat := (4 * (15 + 1) ^ 3 + 8) / 9

/-- Exact shell sum, transmission, Wiener index, and squared-distance sum `F` for the 120-cell. -/
theorem shell_and_wiener :
    shells.sum = N ∧
    (shells.zipIdx.map (fun p => p.1 * p.2)).sum = T ∧
    (shells.zipIdx.map (fun p => p.1 * p.2 * p.2)).sum = 41113 ∧
    N * T = 2 * W ∧
    N * (T ^ 2 + 41113) = 13160492400 ∧
    huangThresholdD15 = 1821 ∧
    N < huangThresholdD15 := by
  decide

/-- Exact multiplicity sum, shifted trace `= 0`, unshifted trace `= 2W = 2807400`, and squared
Frobenius norm `= 13160492400` from the exact factorized distance-Laplacian characteristic
polynomial in `z = x - 4679` (via Newton's identities `∑ z_i = -c_1`, `∑ z_i^2 = c_1^2 - 2 c_2`). -/
theorem distlap_spectral_identities :
    -- Multiplicity sum (6 linear + 7 quadratic + 2 cubic factors)
    (1 + 18 + 8 + 40 + 96 + 8) +
      2 * (4 + 16 + 9 + 24 + 24 + 30 + 16) +
      3 * (36 + 25) = 600 ∧
    -- Sum of shifted roots `∑ m_i z_i = 0`
    (1 * (-4679 : ℤ) + 18 * 9 + 8 * 6 + 40 * 2 + 96 * 0 + 8 * (-1) +
      4 * 823 + 16 * 40 + 9 * 23 + 24 * 8 + 24 * 3 + 30 * (-1) + 16 * (-30) +
      36 * 14 + 25 * 0) = 0 ∧
    -- Unshifted trace `∑ x_i = 600 * 4679 + ∑ z_i = 2807400 = 2 * W`
    (600 * (4679 : ℤ) = 2807400 ∧ (2807400 : ℤ) = 2 * (W : ℤ)) ∧
    -- Sum of squared shifted roots `∑ m_i z_i^2` via `c_1^2 - 2 c_2`
    (let sumZ2 : ℤ :=
      1 * (-4679) ^ 2 + 18 * 9 ^ 2 + 8 * 6 ^ 2 + 40 * 2 ^ 2 + 96 * 0 ^ 2 + 8 * (-1) ^ 2 +
      4 * (823 ^ 2 - 2 * (-869)) +
      16 * (40 ^ 2 - 2 * 100) +
      9 * (23 ^ 2 - 2 * 71) +
      24 * (8 ^ 2 - 2 * (-4)) +
      24 * (3 ^ 2 - 2 * (-9)) +
      30 * ((-1) ^ 2 - 2 * (-1)) +
      16 * ((-30) ^ 2 - 2 * 14) +
      36 * (14 ^ 2 - 2 * 40) +
      25 * (0 ^ 2 - 2 * (-202))
     sumZ2 = 24667800 ∧ 600 * (4679 : ℤ) ^ 2 + sumZ2 = 13160492400) := by
  decide

/-- Spectral moment sanity check for the 120-cell adjacency characteristic polynomial used in
`kirchhoff_120cell_exact`: via Newton's identities on the principal factor `(x - 4)` plus all
nonprincipal linear, quadratic, and cubic factors, verifies `∑ m = 600`, `∑ m λ = 0`,
`∑ m λ^2 = 2400 = 4 * 600` (4-regularity), `∑ m λ^3 = 0` (triangle-free), and
`∑ m λ^4 = 16800 = 28 * 600` (girth ≥ 5, no 4-cycles). -/
theorem adjacency_spectral_moments :
    -- Helper Newton power sums `(p1, p2, p3, p4)` for `x^2 - e1*x + e2` and `x^3 - e1*x^2 + e2*x - e3`
    let qp : ℤ → ℤ → ℤ × ℤ × ℤ × ℤ := fun e1 e2 =>
      let p1 := e1
      let p2 := e1 ^ 2 - 2 * e2
      let p3 := e1 * p2 - e2 * p1
      let p4 := e1 * p3 - e2 * p2
      (p1, p2, p3, p4)
    let cp : ℤ → ℤ → ℤ → ℤ × ℤ × ℤ × ℤ := fun e1 e2 e3 =>
      let p1 := e1
      let p2 := e1 ^ 2 - 2 * e2
      let p3 := e1 * p2 - e2 * p1 + 3 * e3
      let p4 := e1 * p3 - e2 * p2 + e3 * p1
      (p1, p2, p3, p4)
    let q1 := qp 5 5
    let q2 := qp 3 (-1)
    let q3 := qp 1 (-11)
    let q4 := qp 1 (-1)
    let q5 := qp 0 (-5)
    let q6 := qp (-1) (-5)
    let q7 := qp (-2) (-1)
    let q8 := qp (-3) 1
    let c1 := cp 1 (-7) (-4)
    let c2 := cp 1 (-7) (-8)
    -- Total multiplicity
    (1 + 40 + 18 + 8 + 8 + 2 * (9 + 16 + 4 + 24 + 24 + 16 + 48 + 30) + 3 * (25 + 36) = 600) ∧
    -- `∑ m λ = 0`
    (1 * (4 : ℤ) + 40 * 1 + 18 * 0 + 8 * (-1) + 8 * (-2) +
      9 * q1.1 + 16 * q2.1 + 4 * q3.1 + 24 * q4.1 + 24 * q5.1 + 16 * q6.1 + 48 * q7.1 + 30 * q8.1 +
      25 * c1.1 + 36 * c2.1 = 0) ∧
    -- `∑ m λ^2 = 2400`
    (1 * (16 : ℤ) + 40 * 1 + 18 * 0 + 8 * 1 + 8 * 4 +
      9 * q1.2.1 + 16 * q2.2.1 + 4 * q3.2.1 + 24 * q4.2.1 + 24 * q5.2.1 + 16 * q6.2.1 +
      48 * q7.2.1 + 30 * q8.2.1 + 25 * c1.2.1 + 36 * c2.2.1 = 2400) ∧
    -- `∑ m λ^3 = 0`
    (1 * (64 : ℤ) + 40 * 1 + 18 * 0 + 8 * (-1) + 8 * (-8) +
      9 * q1.2.2.1 + 16 * q2.2.2.1 + 4 * q3.2.2.1 + 24 * q4.2.2.1 + 24 * q5.2.2.1 + 16 * q6.2.2.1 +
      48 * q7.2.2.1 + 30 * q8.2.2.1 + 25 * c1.2.2.1 + 36 * c2.2.2.1 = 0) ∧
    -- `∑ m λ^4 = 16800`
    (1 * (256 : ℤ) + 40 * 1 + 18 * 0 + 8 * 1 + 8 * 16 +
      9 * q1.2.2.2 + 16 * q2.2.2.2 + 4 * q3.2.2.2 + 24 * q4.2.2.2 + 24 * q5.2.2.2 + 16 * q6.2.2.2 +
      48 * q7.2.2.2 + 30 * q8.2.2.2 + 25 * c1.2.2.2 + 36 * c2.2.2.2 = 16800) := by
  decide

/-- Tabulated rational Kirchhoff index check for the 120-cell: `Kf = 7821350755 / 51359`,
evaluated via the logarithmic derivative `600 * ∑ m_i f_i'(4) / f_i(4)` over all
nonprincipal irreducible factors of its adjacency characteristic polynomial. -/
theorem kirchhoff_120cell_exact :
    (600 : ℚ) * (
      -- Linear nonprincipal factors: (x-1)^40, x^18, (x+1)^8, (x+2)^8
      40 * (1 / 3) + 18 * (1 / 4) + 8 * (1 / 5) + 8 * (1 / 6) +
      -- Quadratic factors (f'(4) / f(4)):
      -- x^2-5x+5, x^2-3x-1, x^2-x-11, x^2-x-1, x^2-5, x^2+x-5, x^2+2x-1, x^2+3x+1
      9 * ((2 * 4 - 5) / (4 ^ 2 - 5 * 4 + 5)) +
      16 * ((2 * 4 - 3) / (4 ^ 2 - 3 * 4 - 1)) +
      4 * ((2 * 4 - 1) / (4 ^ 2 - 4 - 11)) +
      24 * ((2 * 4 - 1) / (4 ^ 2 - 4 - 1)) +
      24 * ((2 * 4) / (4 ^ 2 - 5)) +
      16 * ((2 * 4 + 1) / (4 ^ 2 + 4 - 5)) +
      48 * ((2 * 4 + 2) / (4 ^ 2 + 2 * 4 - 1)) +
      30 * ((2 * 4 + 3) / (4 ^ 2 + 3 * 4 + 1)) +
      -- Cubic factors: (x^3-x^2-7x+4)^25, (x^3-x^2-7x+8)^36
      25 * ((3 * 4 ^ 2 - 2 * 4 - 7) / (4 ^ 3 - 4 ^ 2 - 7 * 4 + 4)) +
      36 * ((3 * 4 ^ 2 - 2 * 4 - 7) / (4 ^ 3 - 4 ^ 2 - 7 * 4 + 8))
    ) = 7821350755 / 51359 := by
  norm_num

/-- Strict bounds on any root `z` of `z^2 - 823z - 869 = 0`:
since `z^2 - 823z - 869 = (z - 825)(z + 2) + 781`, we have `-2 < z < 825`, hence
`0 < 4679 + z < 5504`. -/
theorem top_eigenvalue_bounds {z : ℝ} (hz : z ^ 2 - 823 * z - 869 = 0) :
    0 < 4679 + z ∧ 4679 + z < 5504 := by
  have hfac : (z - 825) * (z + 2) = -781 := by
    have : z ^ 2 - 823 * z - 869 = (z - 825) * (z + 2) + 781 := by ring
    linarith
  have hlt : z < 825 := by
    by_contra h
    have hge : 825 ≤ z := not_lt.mp h
    nlinarith
  have hgt : -2 < z := by
    by_contra h
    have hle : z ≤ -2 := not_lt.mp h
    nlinarith
  constructor <;> linarith

/-- Strict upper bound `4679 + z < 5504` on any root `z` of `z^2 - 823z - 869 = 0`. -/
theorem top_eigenvalue_lt_5504 {z : ℝ} (hz : z ^ 2 - 823 * z - 869 = 0) :
    4679 + z < 5504 :=
  (top_eigenvalue_bounds hz).2

/-- Distance-Laplacian cubic-slack bound for the 120-cell (despite `N = 600 < 1821` lying
below the diameter-15 order threshold): for every `M ∈ [0, 5504]` and every rank `r ≥ 1`,
`r * M < W + choose (r + 2) 3`. -/
theorem top_eigenvalue_cubic_slack_strict {M : ℝ} (hM0 : 0 ≤ M) (hM : M ≤ 5504)
    {r : Nat} (hr : 0 < r) :
    (r : ℝ) * M < (W : ℝ) + (Nat.choose (r + 2) 3 : ℝ) := by
  apply cubic_brouwer_sufficient (by positivity) hM0 _ hr
  have h5504 : (8 : ℝ) * 5504 ^ 3 ≤ 9 * (W : ℝ) ^ 2 := by
    unfold W
    norm_num
  have hpow : M ^ 3 ≤ 5504 ^ 3 := by
    nlinarith [sq_nonneg M, sq_nonneg (5504 - M)]
  linarith

/-- Composed 120-cell cubic-slack theorem: directly composes `top_eigenvalue_bounds` /
`top_eigenvalue_lt_5504` with `top_eigenvalue_cubic_slack_strict` for any root `z` of
`z^2 - 823z - 869 = 0` and every rank `r ≥ 1`. -/
theorem top_eigenvalue_cubic_slack_from_root {z : ℝ}
    (hz : z ^ 2 - 823 * z - 869 = 0) {r : Nat} (hr : 0 < r) :
    (r : ℝ) * (4679 + z) < (W : ℝ) + (Nat.choose (r + 2) 3 : ℝ) :=
  top_eigenvalue_cubic_slack_strict (le_of_lt (top_eigenvalue_bounds hz).1)
    (le_of_lt (top_eigenvalue_lt_5504 hz)) hr

end Cell120

end BorsukPhase2

#print axioms BorsukPhase2.cubic_brouwer_sufficient
#print axioms BorsukPhase2.ContactSimplexPhase2.cert_d4_valid
#print axioms BorsukPhase2.SphericalDiameterGraphs.odd_demicube_coord_barycenter
#print axioms BorsukPhase2.SphericalDiameterGraphs.odd_demicube_d7
#print axioms BorsukPhase2.RootPolytopeDn.top_eigenvalue_cubic_slack_strict
#print axioms BorsukPhase2.Cell120.top_eigenvalue_cubic_slack_from_root
