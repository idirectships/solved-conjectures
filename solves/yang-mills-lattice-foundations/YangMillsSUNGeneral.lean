import Mathlib

/-!
# General SU(N) Casimir Scaling, 't Hooft Large-N Limit, and d-Dimensional Plaquette Animals

## Honest Scope Notice

This standalone Lean 4 / Mathlib module formalizes `SU(N)` (`N ≥ 2`) quadratic Casimir scaling,
't Hooft large-`N` coupling scaling, and `d`-dimensional (`d ≥ 2`) hypercubic plaquette-animal
counting and majorant decay bounds on `ℤ^d`, with zero `sorry`, zero `native_decide`, and only the
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General `SU(N)` (`N ≥ 2`) Casimirs & 't Hooft Large-`N` Scaling:**
   The Weyl dimensions and quadratic Casimir eigenvalues for the fundamental, adjoint,
   symmetric-2, and antisymmetric-2 representations are taken as the representation-theoretic inputs
   (in the standard normalization `C₂^adj(N) = N`, `C₂^fund(N) = (N² - 1) / (2N)`). We prove exact
   dimension and Casimir trace sum rules, the exact Casimir scaling ratio
   `C₂^adj(N) / C₂^fund(N) = 2N² / (N² - 1)` (recovering `8/3` for `SU(2)`, `9/4` for `SU(3)`,
   and strict monotone convergence to `2⁺` as `N → ∞`), and exact 't Hooft large-`N` coupling
   scaling (`λ = g² N` held fixed implies `σ_fund(N) = (λ/4)(1 - 1/N²) → λ/4`, while
   `σ_adj(N) = λ/2`).
2. **General `d`-Dimensional Plaquette Edge-Adjacency & Plaquette-Animal Bound (`ℤ^d`, `d ≥ 2`):**
   On the infinite `d`-dimensional hypercubic lattice `ℤ^d`, we construct the edge-adjacency graph
   of unoriented 2-plaquettes, prove that distinct plaquettes share at most one boundary edge, and
   prove that every 2-plaquette has exact edge-neighbor degree `4(2d - 3)` (recovering `4` in 2D,
   `12` in 3D, `20` in 4D). A spanning-tree Euler-tour encoding bounds rooted connected plaquette
   animals of area `A` by `(4(2d - 3))^(2(A - 1))`, yielding an explicit convergence radius
   `β₀(d) = 1 / (4(2d - 3))² > 0`, exponential decay in `ℓ¹` base-site distance, and a positive
   exponential decay rate of the plaquette-animal majorant `Δ_d(β) = -log(K_d · β) / 2 > 0` for
   all `d ≥ 2` and `0 < β < β₀(d)`.

**What is NOT formalized here:** These are kernel-checked algebraic, combinatorial, and
plaquette-animal majorant theorems, NOT a construction of interacting continuum `SU(N)` Yang–Mills
theory in `d = 4` or a proof of the Clay Millennium mass gap problem, which remains open.
Application of the plaquette-animal majorant to interacting lattice gauge-field correlations
requires control of the polymer expansion activities beyond the planar heat-kernel input used here.
-/

open scoped BigOperators
open Filter Topology

namespace YangMillsSUNGeneral

/-! ## General SU(N) dimensions and quadratic Casimir eigenvalues -/

/-- Dimension of the fundamental representation of `SU(N)`. -/
def sunDimFund (N : ℕ) : ℕ := N

/-- Dimension of the adjoint representation of `SU(N)`. -/
def sunDimAdj (N : ℕ) : ℕ := N ^ 2 - 1

/-- Dimension of the symmetric-2 tensor representation `Sym²(□)` of `SU(N)`. -/
def sunDimSym2 (N : ℕ) : ℕ := N * (N + 1) / 2

/-- Dimension of the antisymmetric-2 tensor representation `Λ²(□)` of `SU(N)`. -/
def sunDimAnti2 (N : ℕ) : ℕ := N * (N - 1) / 2

theorem two_dvd_mul_succ (N : ℕ) : 2 ∣ N * (N + 1) := by
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

theorem two_dvd_mul_pred (N : ℕ) : 2 ∣ N * (N - 1) := by
  cases N with
  | zero => simp
  | succ m =>
    simpa [Nat.mul_comm] using two_dvd_mul_succ m

theorem sunDimSym2_cast (N : ℕ) :
    (sunDimSym2 N : ℝ) = ((N : ℝ) * ((N : ℝ) + 1)) / 2 := by
  rw [sunDimSym2, Nat.cast_div (two_dvd_mul_succ N) (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast
  ring

theorem sunDimAnti2_cast {N : ℕ} (hN : 1 ≤ N) :
    (sunDimAnti2 N : ℝ) = ((N : ℝ) * ((N : ℝ) - 1)) / 2 := by
  rw [sunDimAnti2, Nat.cast_div (two_dvd_mul_pred N) (by norm_num : (2 : ℝ) ≠ 0)]
  rw [Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
  norm_num

theorem sunDimAdj_cast {N : ℕ} (hN : 1 ≤ N) :
    (sunDimAdj N : ℝ) = (N : ℝ) ^ 2 - 1 := by
  have h1 : 1 ≤ N ^ 2 := by nlinarith
  rw [sunDimAdj, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]

/-- Tensor-product dimension decomposition `□ ⊗ □ = Sym²(□) ⊕ Λ²(□)`. -/
theorem sunDimSym2_add_sunDimAnti2 (N : ℕ) : sunDimSym2 N + sunDimAnti2 N = N ^ 2 := by
  unfold sunDimSym2 sunDimAnti2
  cases N with
  | zero => simp
  | succ m =>
    have h1 := Nat.div_mul_cancel (two_dvd_mul_succ (m + 1))
    have h2 := Nat.div_mul_cancel (two_dvd_mul_pred (m + 1))
    simp only [Nat.add_sub_cancel] at h2 ⊢
    have hsum : (m + 1) * (m + 1 + 1) + (m + 1) * m = 2 * (m + 1) ^ 2 := by ring
    omega

/-- Tensor-product dimension decomposition `□ ⊗ □̄ = 1 ⊕ Adj`. -/
theorem one_add_sunDimAdj {N : ℕ} (hN : 1 ≤ N) : 1 + sunDimAdj N = N ^ 2 := by
  unfold sunDimAdj
  have h1 : 1 ≤ N ^ 2 := by nlinarith
  omega

theorem sunDimAdj_two : sunDimAdj 2 = 3 := rfl
theorem sunDimAdj_three : sunDimAdj 3 = 8 := rfl
theorem sunDimSym2_two : sunDimSym2 2 = 3 := rfl
theorem sunDimSym2_three : sunDimSym2 3 = 6 := rfl
theorem sunDimAnti2_two : sunDimAnti2 2 = 1 := rfl
theorem sunDimAnti2_three : sunDimAnti2 3 = 3 := rfl

/-- Fundamental quadratic Casimir `C₂^fund(N) = (N² - 1) / (2N)` (standard Casimir value assumed as definition). -/
noncomputable def sunCasimirFund (N : ℕ) : ℝ :=
  ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))

/-- Adjoint quadratic Casimir `C₂^adj(N) = N` (standard Casimir value assumed as definition). -/
noncomputable def sunCasimirAdj (N : ℕ) : ℝ :=
  (N : ℝ)

/-- Symmetric-2 quadratic Casimir `C₂^sym2(N) = (N + 2)(N - 1) / N` (standard Casimir value assumed as definition). -/
noncomputable def sunCasimirSym2 (N : ℕ) : ℝ :=
  (((N : ℝ) + 2) * ((N : ℝ) - 1)) / (N : ℝ)

/-- Antisymmetric-2 quadratic Casimir `C₂^anti2(N) = (N - 2)(N + 1) / N` (standard Casimir value assumed as definition). -/
noncomputable def sunCasimirAnti2 (N : ℕ) : ℝ :=
  (((N : ℝ) - 2) * ((N : ℝ) + 1)) / (N : ℝ)

theorem sunCasimirFund_two : sunCasimirFund 2 = 3 / 4 := by norm_num [sunCasimirFund]
theorem sunCasimirFund_three : sunCasimirFund 3 = 4 / 3 := by norm_num [sunCasimirFund]
theorem sunCasimirAdj_two : sunCasimirAdj 2 = 2 := by norm_num [sunCasimirAdj]
theorem sunCasimirAdj_three : sunCasimirAdj 3 = 3 := by norm_num [sunCasimirAdj]
theorem sunCasimirSym2_two : sunCasimirSym2 2 = 2 := by norm_num [sunCasimirSym2]
theorem sunCasimirSym2_three : sunCasimirSym2 3 = 10 / 3 := by norm_num [sunCasimirSym2]
theorem sunCasimirAnti2_two : sunCasimirAnti2 2 = 0 := by norm_num [sunCasimirAnti2]
theorem sunCasimirAnti2_three : sunCasimirAnti2 3 = 4 / 3 := by norm_num [sunCasimirAnti2]

private theorem nat_real_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  exact_mod_cast (by omega : 0 < N)

private theorem nat_real_sq_sub_one_pos {N : ℕ} (hN : 2 ≤ N) : (0 : ℝ) < (N : ℝ) ^ 2 - 1 := by
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem sunCasimirFund_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sunCasimirFund N := by
  unfold sunCasimirFund
  exact div_pos (nat_real_sq_sub_one_pos hN) (mul_pos two_pos (nat_real_pos hN))

theorem sunCasimirAdj_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sunCasimirAdj N :=
  nat_real_pos hN

theorem sunCasimirSym2_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sunCasimirSym2 N := by
  unfold sunCasimirSym2
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by nlinarith) (nat_real_pos hN)

theorem sunCasimirAnti2_nonneg {N : ℕ} (hN : 2 ≤ N) : 0 ≤ sunCasimirAnti2 N := by
  unfold sunCasimirAnti2
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_nonneg (by nlinarith) (nat_real_pos hN).le

theorem sunCasimirAnti2_pos {N : ℕ} (hN : 3 ≤ N) : 0 < sunCasimirAnti2 N := by
  unfold sunCasimirAnti2
  have h : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos (by nlinarith) (by linarith)

theorem sunCasimirFund_lt_adj {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirFund N < sunCasimirAdj N := by
  unfold sunCasimirFund sunCasimirAdj
  have hpos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos (nat_real_pos hN)
  rw [div_lt_iff₀ hpos]
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem sunCasimirAdj_le_sym2 {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirAdj N ≤ sunCasimirSym2 N := by
  unfold sunCasimirAdj sunCasimirSym2
  rw [le_div_iff₀ (nat_real_pos hN)]
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem sunCasimirAdj_lt_sym2 {N : ℕ} (hN : 3 ≤ N) :
    sunCasimirAdj N < sunCasimirSym2 N := by
  unfold sunCasimirAdj sunCasimirSym2
  rw [lt_div_iff₀ (nat_real_pos (by omega))]
  have h : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem sunCasimirAnti2_lt_adj {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirAnti2 N < sunCasimirAdj N := by
  unfold sunCasimirAnti2 sunCasimirAdj
  rw [div_lt_iff₀ (nat_real_pos hN)]
  have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

theorem sunCasimirFund_le_anti2 {N : ℕ} (hN : 3 ≤ N) :
    sunCasimirFund N ≤ sunCasimirAnti2 N := by
  unfold sunCasimirFund sunCasimirAnti2
  have hpos : (0 : ℝ) < (N : ℝ) := nat_real_pos (by omega)
  have h2pos : (0 : ℝ) < 2 * (N : ℝ) := mul_pos two_pos hpos
  rw [div_le_div_iff₀ h2pos hpos]
  have h : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Exact Casimir trace sum rule for `□ ⊗ □ = Sym²(□) ⊕ Λ²(□)` (standard Casimir values assumed). -/
theorem sunCasimir_tensor_square_trace {N : ℕ} (hN : 2 ≤ N) :
    (sunDimSym2 N : ℝ) * sunCasimirSym2 N + (sunDimAnti2 N : ℝ) * sunCasimirAnti2 N =
      2 * (N : ℝ) ^ 2 * sunCasimirFund N := by
  rw [sunDimSym2_cast, sunDimAnti2_cast (by omega), sunCasimirSym2, sunCasimirAnti2, sunCasimirFund]
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  field_simp [hne]
  ring

/-- Exact Casimir trace sum rule for `□ ⊗ □̄ = 1 ⊕ Adj` (standard Casimir values assumed). -/
theorem sunCasimir_adj_trace {N : ℕ} (hN : 2 ≤ N) :
    (sunDimAdj N : ℝ) * sunCasimirAdj N = 2 * (N : ℝ) ^ 2 * sunCasimirFund N := by
  rw [sunDimAdj_cast (by omega), sunCasimirAdj, sunCasimirFund]
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  field_simp [hne]

/-! ## Exact Casimir scaling ratios and monotone convergence to `2⁺` -/

/-- Exact adjoint-to-fundamental Casimir ratio `C₂^adj(N) / C₂^fund(N) = 2N² / (N² - 1)`
(standard Casimir values assumed). -/
theorem sunCasimirRatio_adj_fund {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirAdj N / sunCasimirFund N = 2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1) := by
  unfold sunCasimirAdj sunCasimirFund
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := (nat_real_sq_sub_one_pos hN).ne'
  field_simp [hne, hsq]

theorem sunCasimirRatio_adj_fund_two :
    sunCasimirAdj 2 / sunCasimirFund 2 = 8 / 3 := by
  rw [sunCasimirRatio_adj_fund (by omega)]
  norm_num

theorem sunCasimirRatio_adj_fund_three :
    sunCasimirAdj 3 / sunCasimirFund 3 = 9 / 4 := by
  rw [sunCasimirRatio_adj_fund (by omega)]
  norm_num

theorem sunCasimirRatio_adj_fund_eq_two_add {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirAdj N / sunCasimirFund N = 2 + 2 / ((N : ℝ) ^ 2 - 1) := by
  rw [sunCasimirRatio_adj_fund hN]
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := (nat_real_sq_sub_one_pos hN).ne'
  field_simp [hsq]
  ring

theorem two_lt_sunCasimirRatio_adj_fund {N : ℕ} (hN : 2 ≤ N) :
    2 < sunCasimirAdj N / sunCasimirFund N := by
  rw [sunCasimirRatio_adj_fund_eq_two_add hN]
  linarith [div_pos two_pos (nat_real_sq_sub_one_pos hN)]

/-- Strict monotone decrease of `C₂^adj(N) / C₂^fund(N)` for `2 ≤ N < M`. -/
theorem sunCasimirRatio_adj_fund_strictAnti {N M : ℕ} (hN : 2 ≤ N) (hNM : N < M) :
    sunCasimirAdj M / sunCasimirFund M < sunCasimirAdj N / sunCasimirFund N := by
  have hM : 2 ≤ M := by omega
  rw [sunCasimirRatio_adj_fund_eq_two_add hN, sunCasimirRatio_adj_fund_eq_two_add hM]
  have hlt : (N : ℝ) ^ 2 - 1 < (M : ℝ) ^ 2 - 1 := by
    have hlt' : (N : ℝ) < (M : ℝ) := by exact_mod_cast hNM
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    nlinarith
  have hdiv : 2 / ((M : ℝ) ^ 2 - 1) < 2 / ((N : ℝ) ^ 2 - 1) :=
    div_lt_div_of_pos_left two_pos (nat_real_sq_sub_one_pos hN) hlt
  linarith

theorem sunCasimirRatio_sym2_fund {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirSym2 N / sunCasimirFund N = 2 * ((N : ℝ) + 2) / ((N : ℝ) + 1) := by
  unfold sunCasimirSym2 sunCasimirFund
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  have h1 : (N : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := (nat_real_sq_sub_one_pos hN).ne'
  field_simp [hne, h1, h2, hsq]
  ring

theorem sunCasimirRatio_anti2_fund {N : ℕ} (hN : 2 ≤ N) :
    sunCasimirAnti2 N / sunCasimirFund N = 2 * ((N : ℝ) - 2) / ((N : ℝ) - 1) := by
  unfold sunCasimirAnti2 sunCasimirFund
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  have h1 : (N : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h2 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsq : (N : ℝ) ^ 2 - 1 ≠ 0 := (nat_real_sq_sub_one_pos hN).ne'
  field_simp [hne, h1, h2, hsq]
  ring

private theorem tendsto_inv_nat_sq_sub_one :
    Tendsto (fun N : ℕ => 1 / ((N : ℝ) ^ 2 - 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 - 1) atTop atTop :=
    h2.atTop_add tendsto_const_nhds
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h3

/-- Convergence `C₂^adj(N) / C₂^fund(N) → 2` as `N → ∞` (standard Casimir values assumed). -/
theorem sunCasimirRatio_adj_fund_tendsto :
    Tendsto (fun N : ℕ => sunCasimirAdj N / sunCasimirFund N) atTop (nhds 2) := by
  have hlim : Tendsto (fun N : ℕ => 2 + 2 * (1 / ((N : ℝ) ^ 2 - 1))) atTop (nhds (2 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_nat_sq_sub_one)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sunCasimirRatio_adj_fund_eq_two_add hN]
  ring

/-- Convergence from above: `C₂^adj(N) / C₂^fund(N) → 2⁺` as `N → ∞`. -/
theorem sunCasimirRatio_adj_fund_tendsto_nhdsGT :
    Tendsto (fun N : ℕ => sunCasimirAdj N / sunCasimirFund N) atTop (nhdsWithin 2 (Set.Ioi 2)) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨sunCasimirRatio_adj_fund_tendsto, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact two_lt_sunCasimirRatio_adj_fund hN

/-- Large-`N` factorization for `Sym²(□)`: `C₂^sym2(N) / C₂^fund(N) → 2` as `N → ∞`. -/
theorem sunCasimirRatio_sym2_fund_tendsto :
    Tendsto (fun N : ℕ => sunCasimirSym2 N / sunCasimirFund N) atTop (nhds 2) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun N : ℕ => 2 + 2 * ((N : ℝ) + 1)⁻¹) atTop (nhds (2 + 2 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul h1)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sunCasimirRatio_sym2_fund hN]
  have hpos : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Large-`N` factorization for `Λ²(□)`: `C₂^anti2(N) / C₂^fund(N) → 2` as `N → ∞`. -/
theorem sunCasimirRatio_anti2_fund_tendsto :
    Tendsto (fun N : ℕ => sunCasimirAnti2 N / sunCasimirFund N) atTop (nhds 2) := by
  have h1 : Tendsto (fun N : ℕ => ((N : ℝ) - 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim : Tendsto (fun N : ℕ => 2 - 2 * ((N : ℝ) - 1)⁻¹) atTop (nhds (2 - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
  rw [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  rw [sunCasimirRatio_anti2_fund hN]
  have hpos : (N : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  field_simp [hpos]
  ring

/-! ## Planar heat-kernel string tensions and 't Hooft large-`N` scaling -/

/-- Planar heat-kernel fundamental string tension `σ_fund(N, g²) = (g²/2) C₂^fund(N)`. -/
noncomputable def sunStringTensionFund (N : ℕ) (gSq : ℝ) : ℝ :=
  (gSq / 2) * sunCasimirFund N

/-- Planar heat-kernel adjoint string tension `σ_adj(N, g²) = (g²/2) C₂^adj(N)`. -/
noncomputable def sunStringTensionAdj (N : ℕ) (gSq : ℝ) : ℝ :=
  (gSq / 2) * sunCasimirAdj N

/-- Fundamental planar heat-kernel weight `exp(-σ_fund(N, g²))`. -/
noncomputable def sunHeatKernelWeightFund (N : ℕ) (gSq : ℝ) : ℝ :=
  Real.exp (-sunStringTensionFund N gSq)

theorem sunStringTensionFund_pos {N : ℕ} {gSq : ℝ} (hN : 2 ≤ N) (hg : 0 < gSq) :
    0 < sunStringTensionFund N gSq :=
  mul_pos (half_pos hg) (sunCasimirFund_pos hN)

theorem sunStringTensionAdj_pos {N : ℕ} {gSq : ℝ} (hN : 2 ≤ N) (hg : 0 < gSq) :
    0 < sunStringTensionAdj N gSq :=
  mul_pos (half_pos hg) (sunCasimirAdj_pos hN)

theorem sunStringTension_adj_div_fund {N : ℕ} {gSq : ℝ} (hN : 2 ≤ N) (hg : gSq ≠ 0) :
    sunStringTensionAdj N gSq / sunStringTensionFund N gSq =
      2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1) := by
  unfold sunStringTensionAdj sunStringTensionFund
  have hhalf : gSq / 2 ≠ 0 := div_ne_zero hg (by norm_num)
  rw [mul_div_mul_left _ _ hhalf]
  exact sunCasimirRatio_adj_fund hN

theorem sunHeatKernel_areaLaw (N A : ℕ) (gSq : ℝ) :
    sunHeatKernelWeightFund N gSq ^ A = Real.exp (-sunStringTensionFund N gSq * (A : ℝ)) := by
  rw [mul_comm, Real.exp_nat_mul, sunHeatKernelWeightFund]

/-- Fundamental string tension under 't Hooft scaling `g² = λ / N` with fixed `λ = g² N`. -/
noncomputable def thooftStringTensionFund (N : ℕ) (lam : ℝ) : ℝ :=
  sunStringTensionFund N (lam / (N : ℝ))

/-- Adjoint string tension under 't Hooft scaling `g² = λ / N` with fixed `λ = g² N`. -/
noncomputable def thooftStringTensionAdj (N : ℕ) (lam : ℝ) : ℝ :=
  sunStringTensionAdj N (lam / (N : ℝ))

/-- Exact 't Hooft scaling identity: `σ_fund(N) = (λ / 4) (1 - 1 / N²)`
(standard Casimir values assumed). -/
theorem thooftStringTensionFund_eq {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) :
    thooftStringTensionFund N lam = (lam / 4) * (1 - 1 / (N : ℝ) ^ 2) := by
  unfold thooftStringTensionFund sunStringTensionFund sunCasimirFund
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  field_simp [hne]
  ring

/-- Exact 't Hooft scaling for adjoint tension: `σ_adj(N) = λ / 2`, independent of `N`
(standard Casimir values assumed). -/
theorem thooftStringTensionAdj_eq {N : ℕ} (hN : 2 ≤ N) (lam : ℝ) :
    thooftStringTensionAdj N lam = lam / 2 := by
  unfold thooftStringTensionAdj sunStringTensionAdj sunCasimirAdj
  have hne : (N : ℝ) ≠ 0 := (nat_real_pos hN).ne'
  field_simp [hne]

theorem thooftStringTensionFund_pos {N : ℕ} {lam : ℝ} (hN : 2 ≤ N) (hlam : 0 < lam) :
    0 < thooftStringTensionFund N lam := by
  rw [thooftStringTensionFund_eq hN]
  have hsq : (1 : ℝ) < (N : ℝ) ^ 2 := by
    have h : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have h1 : 1 / (N : ℝ) ^ 2 < 1 := (div_lt_one (by linarith)).2 hsq
  exact mul_pos (div_pos hlam (by norm_num)) (sub_pos.mpr h1)

theorem thooftStringTensionFund_lt_limit {N : ℕ} {lam : ℝ} (hN : 2 ≤ N) (hlam : 0 < lam) :
    thooftStringTensionFund N lam < lam / 4 := by
  rw [thooftStringTensionFund_eq hN]
  have hpos : (0 : ℝ) < 1 / (N : ℝ) ^ 2 := by positivity
  nlinarith [div_pos hlam (by norm_num : (0 : ℝ) < 4)]

theorem thooftStringTensionFund_strictMono {N M : ℕ} {lam : ℝ}
    (hN : 2 ≤ N) (hNM : N < M) (hlam : 0 < lam) :
    thooftStringTensionFund N lam < thooftStringTensionFund M lam := by
  have hM : 2 ≤ M := by omega
  rw [thooftStringTensionFund_eq hN, thooftStringTensionFund_eq hM]
  have hlt : (N : ℝ) ^ 2 < (M : ℝ) ^ 2 := by
    have hlt' : (N : ℝ) < (M : ℝ) := by exact_mod_cast hNM
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    nlinarith
  have hdiv : 1 / (M : ℝ) ^ 2 < 1 / (N : ℝ) ^ 2 :=
    div_lt_div_of_pos_left one_pos (by positivity) hlt
  nlinarith [div_pos hlam (by norm_num : (0 : ℝ) < 4)]

/-- Exact 't Hooft large-`N` limit: `σ_fund(N) = (λ/4)(1 - 1/N²) → λ/4` as `N → ∞`. -/
theorem thooftStringTensionFund_tendsto (lam : ℝ) :
    Tendsto (fun N : ℕ => thooftStringTensionFund N lam) atTop (nhds (lam / 4)) := by
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ) ^ 2) atTop (nhds 0) := by
    have hsq : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
  have hlim : Tendsto (fun N : ℕ => (lam / 4) * (1 - 1 / (N : ℝ) ^ 2)) atTop
      (nhds ((lam / 4) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
  rw [sub_zero, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (thooftStringTensionFund_eq hN lam).symm

/-! ## Cubical incidence in general dimension `d ≥ 2` -/

abbrev LatticePoint (d : ℕ) := Fin d → ℤ

/-- An unoriented unit edge `(base, dir)` joining `base` to `base + e_dir` in `ℤ^d`. -/
structure Edge (d : ℕ) where
  base : LatticePoint d
  dir : Fin d

instance (d : ℕ) : DecidableEq (Edge d)
  | ⟨x, i⟩, ⟨y, j⟩ => decidable_of_iff (x = y ∧ i = j) (Edge.mk.injEq ..).symm.to_iff

/-- An unordered pair of distinct coordinate axes in `ℤ^d`, written canonically with `i < j`. -/
structure CoordPlane (d : ℕ) where
  i : Fin d
  j : Fin d
  hij : i < j

instance (d : ℕ) : DecidableEq (CoordPlane d)
  | ⟨i₁, j₁, _⟩, ⟨i₂, j₂, _⟩ =>
    decidable_of_iff (i₁ = i₂ ∧ j₁ = j₂) (CoordPlane.mk.injEq ..).symm.to_iff

/-- Construct the canonical coordinate plane spanned by two distinct axes `a ≠ b`. -/
def CoordPlane.mkUnordered {d : ℕ} (a b : Fin d) (hab : a ≠ b) : CoordPlane d :=
  if h : a < b then ⟨a, b, h⟩
  else ⟨b, a, lt_of_le_of_ne (not_lt.mp h) hab.symm⟩

private theorem CoordPlane.mkUnordered_symm {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    CoordPlane.mkUnordered a b hab = CoordPlane.mkUnordered b a hab.symm := by
  unfold CoordPlane.mkUnordered
  by_cases h : a < b
  · have h' : ¬ b < a := not_lt.mpr h.le
    simp [h, h']
  · have h' : b < a := lt_of_le_of_ne (not_lt.mp h) hab.symm
    simp [h, h']

private theorem CoordPlane.mkUnordered_eq_iff {d : ℕ} (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) :
    CoordPlane.mkUnordered a b hab = CoordPlane.mkUnordered a c hac ↔ b = c := by
  constructor
  · intro heq
    unfold CoordPlane.mkUnordered at heq
    split_ifs at heq with h1 h2 h2
    · exact (CoordPlane.mk.injEq ..).mp heq |>.2
    · exfalso
      have := (CoordPlane.mk.injEq ..).mp heq
      exact hac this.1
    · exfalso
      have := (CoordPlane.mk.injEq ..).mp heq
      exact hab this.1.symm
    · exact (CoordPlane.mk.injEq ..).mp heq |>.1
  · rintro rfl
    rfl

private theorem CoordPlane.mkUnordered_self {d : ℕ} (a : CoordPlane d) :
    CoordPlane.mkUnordered a.i a.j a.hij.ne = a := by
  simp [CoordPlane.mkUnordered, a.hij]

/-- An elementary 2-plaquette in `ℤ^d` with coordinatewise least corner `base`. -/
structure Plaquette (d : ℕ) where
  base : LatticePoint d
  plane : CoordPlane d

instance (d : ℕ) : DecidableEq (Plaquette d)
  | ⟨x, a⟩, ⟨y, b⟩ => decidable_of_iff (x = y ∧ a = b) (Plaquette.mk.injEq ..).symm.to_iff

/-- Unit basis vector in coordinate direction `k : Fin d`. -/
def unitVec {d : ℕ} (k : Fin d) : LatticePoint d :=
  fun m => if m = k then 1 else 0

private theorem unitVec_apply_self {d : ℕ} (k : Fin d) : unitVec k k = 1 := by
  simp [unitVec]

private theorem unitVec_apply_ne {d : ℕ} {k m : Fin d} (h : m ≠ k) : unitVec k m = 0 := by
  simp [unitVec, h]

private theorem unitVec_ne_zero {d : ℕ} (k : Fin d) : unitVec k ≠ 0 := by
  intro h
  have := congrFun h k
  simp [unitVec] at this

private theorem unitVec_injective {d : ℕ} : Function.Injective (@unitVec d) := by
  intro a b h
  by_contra hne
  have := congrFun h a
  simp [unitVec, hne] at this

private theorem unitVec_add_unitVec_ne_zero {d : ℕ} (a b : Fin d) :
    unitVec a + unitVec b ≠ 0 := by
  intro h
  have := congrFun h a
  by_cases hab : a = b <;> simp [unitVec, hab] at this

/-- The four boundary edges of a 2-plaquette in `ℤ^d`. -/
def plaquetteEdges {d : ℕ} (p : Plaquette d) : Finset (Edge d) :=
  {⟨p.base, p.plane.i⟩, ⟨p.base + unitVec p.plane.j, p.plane.i⟩,
   ⟨p.base, p.plane.j⟩, ⟨p.base + unitVec p.plane.i, p.plane.j⟩}

theorem plaquetteEdges_card {d : ℕ} (p : Plaquette d) : (plaquetteEdges p).card = 4 := by
  unfold plaquetteEdges
  have hij : p.plane.i ≠ p.plane.j := p.plane.hij.ne
  have h12 : (⟨p.base, p.plane.i⟩ : Edge d) ≠ ⟨p.base + unitVec p.plane.j, p.plane.i⟩ := by
    intro h
    have hb := congrArg Edge.base h
    exact unitVec_ne_zero p.plane.j (by simpa using hb.symm)
  have h13 : (⟨p.base, p.plane.i⟩ : Edge d) ≠ ⟨p.base, p.plane.j⟩ :=
    fun h => hij (congrArg Edge.dir h)
  have h14 : (⟨p.base, p.plane.i⟩ : Edge d) ≠ ⟨p.base + unitVec p.plane.i, p.plane.j⟩ :=
    fun h => hij (congrArg Edge.dir h)
  have h23 : (⟨p.base + unitVec p.plane.j, p.plane.i⟩ : Edge d) ≠ ⟨p.base, p.plane.j⟩ :=
    fun h => hij (congrArg Edge.dir h)
  have h24 : (⟨p.base + unitVec p.plane.j, p.plane.i⟩ : Edge d) ≠
      ⟨p.base + unitVec p.plane.i, p.plane.j⟩ :=
    fun h => hij (congrArg Edge.dir h)
  have h34 : (⟨p.base, p.plane.j⟩ : Edge d) ≠ ⟨p.base + unitVec p.plane.i, p.plane.j⟩ := by
    intro h
    have hb := congrArg Edge.base h
    exact unitVec_ne_zero p.plane.i (by simpa using hb.symm)
  simp [h12, h13, h14, h23, h24, h34]

/-- Two distinct plaquettes are edge-adjacent if they share a boundary edge. -/
def plaquetteAdj {d : ℕ} (p q : Plaquette d) : Prop :=
  p ≠ q ∧ ¬ Disjoint (plaquetteEdges p) (plaquetteEdges q)

theorem plaquetteAdj_symm {d : ℕ} {p q : Plaquette d} (h : plaquetteAdj p q) :
    plaquetteAdj q p :=
  ⟨h.1.symm, fun hd => h.2 hd.symm⟩

/-- The simple graph joining 2-plaquettes in `ℤ^d` that share a boundary edge. -/
def plaquetteGraph (d : ℕ) : SimpleGraph (Plaquette d) where
  Adj := plaquetteAdj
  symm := ⟨fun _ _ => plaquetteAdj_symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The unique 2-plaquette incident to edge `e` extending in direction `±ν` (`ν ≠ e.dir`). -/
def incidentPlaquette {d : ℕ} (e : Edge d) (ν : {k : Fin d // k ≠ e.dir}) (s : Bool) :
    Plaquette d :=
  ⟨if s then e.base - unitVec ν.1 else e.base, CoordPlane.mkUnordered e.dir ν.1 ν.2.symm⟩

private theorem incidentPlaquette_injective {d : ℕ} (e : Edge d) :
    Function.Injective (fun x : {k : Fin d // k ≠ e.dir} × Bool => incidentPlaquette e x.1 x.2) := by
  rintro ⟨ν₁, s₁⟩ ⟨ν₂, s₂⟩ h
  have hplane : CoordPlane.mkUnordered e.dir ν₁.1 ν₁.2.symm =
      CoordPlane.mkUnordered e.dir ν₂.1 ν₂.2.symm := congrArg Plaquette.plane h
  have hνval : ν₁.1 = ν₂.1 := (CoordPlane.mkUnordered_eq_iff e.dir ν₁.1 ν₂.1 _ _).mp hplane
  have hν : ν₁ = ν₂ := Subtype.ext hνval
  subst hν
  have hbase := congrArg Plaquette.base h
  dsimp [incidentPlaquette] at hbase
  cases s₁ <;> cases s₂
  · rfl
  · exfalso
    exact unitVec_ne_zero ν₁.1 (by simpa using hbase.symm)
  · exfalso
    exact unitVec_ne_zero ν₁.1 (by simpa using hbase)
  · rfl

/-- All 2-plaquettes in `ℤ^d` containing a given edge `e`. -/
def edgeIncidentPlaquettes {d : ℕ} (e : Edge d) : Finset (Plaquette d) :=
  Finset.univ.image (fun x : {k : Fin d // k ≠ e.dir} × Bool => incidentPlaquette e x.1 x.2)

theorem edgeIncidentPlaquettes_card {d : ℕ} (e : Edge d) :
    (edgeIncidentPlaquettes e).card = 2 * (d - 1) := by
  rw [edgeIncidentPlaquettes, Finset.card_image_of_injective _ (incidentPlaquette_injective e)]
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_fin, Fintype.card_unique]
  ring

theorem mem_edgeIncidentPlaquettes {d : ℕ} (e : Edge d) (q : Plaquette d) :
    q ∈ edgeIncidentPlaquettes e ↔ e ∈ plaquetteEdges q := by
  constructor
  · intro h
    obtain ⟨⟨ν, s⟩, _, rfl⟩ := Finset.mem_image.1 h
    cases e with
    | mk x μ =>
      by_cases hlt : μ < ν.1
      · cases s <;> simp [incidentPlaquette, plaquetteEdges, CoordPlane.mkUnordered, hlt]
      · cases s <;> simp [incidentPlaquette, plaquetteEdges, CoordPlane.mkUnordered, hlt]
  · intro h
    rw [plaquetteEdges] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · refine Finset.mem_image.2 ⟨(⟨q.plane.j, q.plane.hij.ne'⟩, false), Finset.mem_univ _, ?_⟩
      simp [incidentPlaquette, CoordPlane.mkUnordered_self]
    · refine Finset.mem_image.2 ⟨(⟨q.plane.j, q.plane.hij.ne'⟩, true), Finset.mem_univ _, ?_⟩
      simp [incidentPlaquette, CoordPlane.mkUnordered_self]
    · refine Finset.mem_image.2 ⟨(⟨q.plane.i, q.plane.hij.ne⟩, false), Finset.mem_univ _, ?_⟩
      simp [incidentPlaquette, CoordPlane.mkUnordered_symm q.plane.j q.plane.i q.plane.hij.ne',
        CoordPlane.mkUnordered_self]
    · refine Finset.mem_image.2 ⟨(⟨q.plane.i, q.plane.hij.ne⟩, true), Finset.mem_univ _, ?_⟩
      simp [incidentPlaquette, CoordPlane.mkUnordered_symm q.plane.j q.plane.i q.plane.hij.ne',
        CoordPlane.mkUnordered_self]

/-- Helper: if an edge `e` belongs to `plaquetteEdges p`, then `e.base` differs from `p.base`
by at most `unitVec` in the complementary axis of `p`. -/
private theorem edge_mem_plaquette_iff {d : ℕ} (e : Edge d) (p : Plaquette d) :
    e ∈ plaquetteEdges p ↔
      (e.dir = p.plane.i ∧ (e.base = p.base ∨ e.base = p.base + unitVec p.plane.j)) ∨
      (e.dir = p.plane.j ∧ (e.base = p.base ∨ e.base = p.base + unitVec p.plane.i)) := by
  cases e with
  | mk x μ =>
    simp only [plaquetteEdges, Finset.mem_insert, Finset.mem_singleton, Edge.mk.injEq]
    tauto

private theorem edge_eq_of_fields {d : ℕ} {e₁ e₂ : Edge d}
    (hb : e₁.base = e₂.base) (hd : e₁.dir = e₂.dir) : e₁ = e₂ := by
  cases e₁; cases e₂; cases hb; cases hd; rfl

private theorem coordPlane_eq_of_fields {d : ℕ} {a b : CoordPlane d}
    (hi : a.i = b.i) (hj : a.j = b.j) : a = b := by
  cases a; cases b; dsimp at hi hj; cases hi; cases hj; rfl

private theorem plaquette_eq_of_fields {d : ℕ} {p q : Plaquette d}
    (hb : p.base = q.base) (hi : p.plane.i = q.plane.i) (hj : p.plane.j = q.plane.j) : p = q := by
  cases p with | mk pb pp =>
  cases q with | mk qb qp =>
  dsimp at hb hi hj
  cases hb
  rw [coordPlane_eq_of_fields hi hj]

/-- Two distinct 2-plaquettes in `ℤ^d` share at most one boundary edge. -/
theorem plaquette_unique_shared_edge {d : ℕ} {p q : Plaquette d} {e₁ e₂ : Edge d}
    (hp₁ : e₁ ∈ plaquetteEdges p) (hp₂ : e₂ ∈ plaquetteEdges p)
    (hq₁ : e₁ ∈ plaquetteEdges q) (hq₂ : e₂ ∈ plaquetteEdges q)
    (hne : e₁ ≠ e₂) : p = q := by
  -- Helper: two parallel edges of a plaquette determine its base and complementary axis.
  have parallel_eq : ∀ (x y : LatticePoint d) (α β : Fin d),
      (x = y ∧ x + unitVec α = y + unitVec β) ∨ (x = y + unitVec β ∧ x + unitVec α = y) →
      x = y ∧ α = β := by
    rintro x y α β (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
    · exact ⟨rfl, unitVec_injective (by simpa using h2)⟩
    · exfalso
      have h0 : unitVec β + unitVec α = 0 := add_left_cancel (a := y) (by
        calc y + (unitVec β + unitVec α) = (y + unitVec β) + unitVec α := by rw [add_assoc]
          _ = y := h2
          _ = y + 0 := (add_zero y).symm)
      exact unitVec_add_unitVec_ne_zero β α h0
  -- Helper: if two plaquettes have the same plane and share an `i`-edge and a `j`-edge, they agree.
  have perp_eq : ∀ (a : CoordPlane d) (x y : LatticePoint d) (b₁ b₂ : LatticePoint d),
      (b₁ = x ∨ b₁ = x + unitVec a.j) → (b₁ = y ∨ b₁ = y + unitVec a.j) →
      (b₂ = x ∨ b₂ = x + unitVec a.i) → (b₂ = y ∨ b₂ = y + unitVec a.i) → x = y := by
    intro a x y b₁ b₂ hx₁ hy₁ hx₂ hy₂
    funext k
    have hki : ∀ m, m ≠ a.j → x m = y m := by
      intro m hm
      have h1 : b₁ m = x m := by
        rcases hx₁ with rfl | rfl
        · rfl
        · simp [unitVec_apply_ne hm]
      have h2 : b₁ m = y m := by
        rcases hy₁ with rfl | rfl
        · rfl
        · simp [unitVec_apply_ne hm]
      exact h1.symm.trans h2
    have hkj : ∀ m, m ≠ a.i → x m = y m := by
      intro m hm
      have h1 : b₂ m = x m := by
        rcases hx₂ with rfl | rfl
        · rfl
        · simp [unitVec_apply_ne hm]
      have h2 : b₂ m = y m := by
        rcases hy₂ with rfl | rfl
        · rfl
        · simp [unitVec_apply_ne hm]
      exact h1.symm.trans h2
    by_cases hk : k = a.j
    · exact hkj k (hk ▸ a.hij.ne')
    · exact hki k hk
  -- Case split on whether `e₁` and `e₂` have the same direction or perpendicular directions.
  by_cases hdir : e₁.dir = e₂.dir
  · have mk_pair : ∀ (x : LatticePoint d) (α : Fin d),
        (e₁.base = x ∨ e₁.base = x + unitVec α) →
        (e₂.base = x ∨ e₂.base = x + unitVec α) →
        (e₁.base = x ∧ e₂.base = x + unitVec α) ∨
        (e₁.base = x + unitVec α ∧ e₂.base = x) := by
      intro x α h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (edge_eq_of_fields (h1.trans h2.symm) hdir) hne
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (edge_eq_of_fields (h1.trans h2.symm) hdir) hne
    have combine_pairs : ∀ (x y : LatticePoint d) (α β : Fin d),
        ((e₁.base = x ∧ e₂.base = x + unitVec α) ∨ (e₁.base = x + unitVec α ∧ e₂.base = x)) →
        ((e₁.base = y ∧ e₂.base = y + unitVec β) ∨ (e₁.base = y + unitVec β ∧ e₂.base = y)) →
        x = y ∧ α = β := by
      intro x y α β hp hq
      apply parallel_eq x y α β
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h1.symm.trans h3, h2.symm.trans h4⟩
      · exact Or.inr ⟨h2.symm.trans h4, h1.symm.trans h3⟩
      · exact Or.inl ⟨h2.symm.trans h4, h1.symm.trans h3⟩
    rcases (edge_mem_plaquette_iff e₁ p).1 hp₁ with ⟨hd₁p, hb₁p⟩ | ⟨hd₁p, hb₁p⟩
    · have hd₂p : e₂.dir = p.plane.i := hdir.symm.trans hd₁p
      have hb₂p : e₂.base = p.base ∨ e₂.base = p.base + unitVec p.plane.j := by
        rcases (edge_mem_plaquette_iff e₂ p).1 hp₂ with ⟨_, hb⟩ | ⟨hd, _⟩
        · exact hb
        · exact absurd (hd₂p.symm.trans hd) p.plane.hij.ne
      have hpair_p := mk_pair p.base p.plane.j hb₁p hb₂p
      rcases (edge_mem_plaquette_iff e₁ q).1 hq₁ with ⟨hd₁q, hb₁q⟩ | ⟨hd₁q, hb₁q⟩
      · have hd₂q : e₂.dir = q.plane.i := hdir.symm.trans hd₁q
        have hb₂q : e₂.base = q.base ∨ e₂.base = q.base + unitVec q.plane.j := by
          rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨_, hb⟩ | ⟨hd, _⟩
          · exact hb
          · exact absurd (hd₂q.symm.trans hd) q.plane.hij.ne
        have ⟨hbase, hj⟩ := combine_pairs p.base q.base p.plane.j q.plane.j hpair_p
          (mk_pair q.base q.plane.j hb₁q hb₂q)
        exact plaquette_eq_of_fields hbase (hd₁p.symm.trans hd₁q) hj
      · have hd₂q : e₂.dir = q.plane.j := hdir.symm.trans hd₁q
        have hb₂q : e₂.base = q.base ∨ e₂.base = q.base + unitVec q.plane.i := by
          rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨hd, _⟩ | ⟨_, hb⟩
          · exact absurd (hd₂q.symm.trans hd) q.plane.hij.ne'
          · exact hb
        have ⟨_, hji⟩ := combine_pairs p.base q.base p.plane.j q.plane.i hpair_p
          (mk_pair q.base q.plane.i hb₁q hb₂q)
        have hi : p.plane.i = q.plane.j := hd₁p.symm.trans hd₁q
        exact absurd (p.plane.hij.trans (hji ▸ q.plane.hij)) (by rw [hi]; exact lt_irrefl _)
    · have hd₂p : e₂.dir = p.plane.j := hdir.symm.trans hd₁p
      have hb₂p : e₂.base = p.base ∨ e₂.base = p.base + unitVec p.plane.i := by
        rcases (edge_mem_plaquette_iff e₂ p).1 hp₂ with ⟨hd, _⟩ | ⟨_, hb⟩
        · exact absurd (hd₂p.symm.trans hd) p.plane.hij.ne'
        · exact hb
      have hpair_p := mk_pair p.base p.plane.i hb₁p hb₂p
      rcases (edge_mem_plaquette_iff e₁ q).1 hq₁ with ⟨hd₁q, hb₁q⟩ | ⟨hd₁q, hb₁q⟩
      · have hd₂q : e₂.dir = q.plane.i := hdir.symm.trans hd₁q
        have hb₂q : e₂.base = q.base ∨ e₂.base = q.base + unitVec q.plane.j := by
          rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨_, hb⟩ | ⟨hd, _⟩
          · exact hb
          · exact absurd (hd₂q.symm.trans hd) q.plane.hij.ne
        have ⟨_, hij⟩ := combine_pairs p.base q.base p.plane.i q.plane.j hpair_p
          (mk_pair q.base q.plane.j hb₁q hb₂q)
        have hj : p.plane.j = q.plane.i := hd₁p.symm.trans hd₁q
        exact absurd (p.plane.hij.trans (hj ▸ q.plane.hij)) (by rw [hij]; exact lt_irrefl _)
      · have hd₂q : e₂.dir = q.plane.j := hdir.symm.trans hd₁q
        have hb₂q : e₂.base = q.base ∨ e₂.base = q.base + unitVec q.plane.i := by
          rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨hd, _⟩ | ⟨_, hb⟩
          · exact absurd (hd₂q.symm.trans hd) q.plane.hij.ne'
          · exact hb
        have ⟨hbase, hi⟩ := combine_pairs p.base q.base p.plane.i q.plane.i hpair_p
          (mk_pair q.base q.plane.i hb₁q hb₂q)
        exact plaquette_eq_of_fields hbase hi (hd₁p.symm.trans hd₁q)
  · -- Perpendicular directions: `e₁.dir ≠ e₂.dir` forces `p.plane = q.plane` and then `p.base = q.base`.
    rcases (edge_mem_plaquette_iff e₁ p).1 hp₁ with ⟨hd₁p, hb₁p⟩ | ⟨hd₁p, hb₁p⟩
    · rcases (edge_mem_plaquette_iff e₂ p).1 hp₂ with ⟨hd₂p, _⟩ | ⟨hd₂p, hb₂p⟩
      · exact absurd (hd₁p.trans hd₂p.symm) hdir
      · have hlt : e₁.dir < e₂.dir := hd₁p ▸ hd₂p ▸ p.plane.hij
        rcases (edge_mem_plaquette_iff e₁ q).1 hq₁ with ⟨hd₁q, hb₁q⟩ | ⟨hd₁q, _⟩
        · rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨hd₂q, _⟩ | ⟨hd₂q, hb₂q⟩
          · exact absurd (hd₁q.trans hd₂q.symm) hdir
          · have hi : p.plane.i = q.plane.i := hd₁p.symm.trans hd₁q
            have hj : p.plane.j = q.plane.j := hd₂p.symm.trans hd₂q
            have hplane : p.plane = q.plane := coordPlane_eq_of_fields hi hj
            have hbase : p.base = q.base := by
              rw [← hplane] at hb₁q hb₂q
              exact perp_eq p.plane p.base q.base e₁.base e₂.base hb₁p hb₁q hb₂p hb₂q
            exact plaquette_eq_of_fields hbase hi hj
        · rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨hd₂q, _⟩ | ⟨hd₂q, _⟩
          · exact absurd (hlt.trans (hd₂q ▸ hd₁q ▸ q.plane.hij)) (lt_irrefl _)
          · exact absurd (hd₁q.trans hd₂q.symm) hdir
    · rcases (edge_mem_plaquette_iff e₂ p).1 hp₂ with ⟨hd₂p, hb₂p⟩ | ⟨hd₂p, _⟩
      · have hlt : e₂.dir < e₁.dir := hd₂p ▸ hd₁p ▸ p.plane.hij
        rcases (edge_mem_plaquette_iff e₂ q).1 hq₂ with ⟨hd₂q, hb₂q⟩ | ⟨hd₂q, _⟩
        · rcases (edge_mem_plaquette_iff e₁ q).1 hq₁ with ⟨hd₁q, _⟩ | ⟨hd₁q, hb₁q⟩
          · exact absurd (hd₁q.trans hd₂q.symm) hdir
          · have hi : p.plane.i = q.plane.i := hd₂p.symm.trans hd₂q
            have hj : p.plane.j = q.plane.j := hd₁p.symm.trans hd₁q
            have hplane : p.plane = q.plane := coordPlane_eq_of_fields hi hj
            have hbase : p.base = q.base := by
              rw [← hplane] at hb₁q hb₂q
              exact perp_eq p.plane p.base q.base e₂.base e₁.base hb₂p hb₂q hb₁p hb₁q
            exact plaquette_eq_of_fields hbase hi hj
        · rcases (edge_mem_plaquette_iff e₁ q).1 hq₁ with ⟨hd₁q, _⟩ | ⟨hd₁q, _⟩
          · exact absurd (hlt.trans (hd₁q ▸ hd₂q ▸ q.plane.hij)) (lt_irrefl _)
          · exact absurd (hd₁q.trans hd₂q.symm) hdir
      · exact absurd (hd₁p.trans hd₂p.symm) hdir

/-- Exact edge-neighbor set of a 2-plaquette `p` in `ℤ^d`. -/
def plaquetteNeighbors {d : ℕ} (p : Plaquette d) : Finset (Plaquette d) :=
  (plaquetteEdges p).biUnion fun e => (edgeIncidentPlaquettes e).erase p

theorem mem_plaquetteNeighbors {d : ℕ} (p q : Plaquette d) :
    q ∈ plaquetteNeighbors p ↔ plaquetteAdj p q := by
  simp only [plaquetteNeighbors, Finset.mem_biUnion, Finset.mem_erase,
    mem_edgeIncidentPlaquettes, plaquetteAdj, Finset.not_disjoint_iff]
  constructor
  · rintro ⟨e, hep, hqp, heq⟩
    exact ⟨hqp.symm, e, hep, heq⟩
  · rintro ⟨hpq, e, hep, heq⟩
    exact ⟨e, hep, hpq.symm, heq⟩

/-- Exact edge-neighbor degree `4(2d - 3)` of every 2-plaquette in `ℤ^d` (`d ≥ 2`). -/
def plaquetteDegree (d : ℕ) : ℕ := 4 * (2 * d - 3)

theorem plaquetteDegree_2D : plaquetteDegree 2 = 4 := rfl
theorem plaquetteDegree_3D : plaquetteDegree 3 = 12 := rfl
theorem plaquetteDegree_4D : plaquetteDegree 4 = 20 := rfl

theorem plaquetteDegree_pos {d : ℕ} (hd : 2 ≤ d) : 0 < plaquetteDegree d := by
  unfold plaquetteDegree
  omega

/-- Every 2-plaquette in `ℤ^d` witnesses `2 ≤ d`. -/
theorem plaquette_dim_ge_two {d : ℕ} (p : Plaquette d) : 2 ≤ d := by
  have h1 : p.plane.i.val < p.plane.j.val := p.plane.hij
  have h2 : p.plane.j.val < d := p.plane.j.isLt
  omega

/-- Every 2-plaquette in `ℤ^d` (`d ≥ 2`) has exact edge-neighbor degree `4(2d - 3)`. -/
theorem plaquetteNeighbors_card {d : ℕ} (p : Plaquette d) :
    (plaquetteNeighbors p).card = plaquetteDegree d := by
  have hd : 2 ≤ d := plaquette_dim_ge_two p
  unfold plaquetteNeighbors plaquetteDegree
  have hdisj : Set.PairwiseDisjoint (↑(plaquetteEdges p) : Set (Edge d))
      (fun e => (edgeIncidentPlaquettes e).erase p) := by
    intro e₁ he₁ e₂ he₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    have hqne : q ≠ p := (Finset.mem_erase.1 hq₁).1
    have he₁q : e₁ ∈ plaquetteEdges q :=
      (mem_edgeIncidentPlaquettes e₁ q).1 (Finset.mem_erase.1 hq₁).2
    have he₂q : e₂ ∈ plaquetteEdges q :=
      (mem_edgeIncidentPlaquettes e₂ q).1 (Finset.mem_erase.1 hq₂).2
    exact hqne (plaquette_unique_shared_edge he₁ he₂ he₁q he₂q hne).symm
  rw [Finset.card_biUnion hdisj]
  have hterm : ∀ e ∈ plaquetteEdges p, ((edgeIncidentPlaquettes e).erase p).card = 2 * d - 3 := by
    intro e he
    have hp : p ∈ edgeIncidentPlaquettes e := (mem_edgeIncidentPlaquettes e p).2 he
    rw [Finset.card_erase_of_mem hp, edgeIncidentPlaquettes_card]
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, plaquetteEdges_card, smul_eq_mul]

/-- `ℓ¹` distance on `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : LatticePoint d) : ℕ :=
  ∑ i : Fin d, (x i - y i).natAbs

theorem l1Dist_self {d : ℕ} (x : LatticePoint d) : l1Dist x x = 0 := by
  simp [l1Dist]

theorem l1Dist_symm {d : ℕ} (x y : LatticePoint d) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.natAbs_neg, neg_sub]

theorem l1Dist_triangle {d : ℕ} (x y z : LatticePoint d) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (x i - y i) (y i - z i)

private theorem l1Dist_add_unitVec {d : ℕ} (x : LatticePoint d) (k : Fin d) :
    l1Dist x (x + unitVec k) = 1 := by
  unfold l1Dist
  rw [Finset.sum_eq_single k]
  · simp [unitVec]
  · intro b _ hbk
    simp [unitVec, hbk]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private theorem l1Dist_base_of_mem_edges {d : ℕ} {e : Edge d} {p : Plaquette d}
    (h : e ∈ plaquetteEdges p) : l1Dist p.base e.base ≤ 1 := by
  rcases (edge_mem_plaquette_iff e p).1 h with ⟨_, hb | hb⟩ | ⟨_, hb | hb⟩ <;>
    rw [hb] <;> simp [l1Dist_self, l1Dist_add_unitVec]

/-- Edge-adjacent 2-plaquettes in `ℤ^d` have base sites within `ℓ¹` distance `2`. -/
theorem plaquetteAdj_step {d : ℕ} {p q : Plaquette d} (h : plaquetteAdj p q) :
    l1Dist p.base q.base ≤ 2 := by
  obtain ⟨e, hep, heq⟩ := Finset.not_disjoint_iff.1 h.2
  have h1 : l1Dist p.base e.base ≤ 1 := l1Dist_base_of_mem_edges hep
  have h2 : l1Dist e.base q.base ≤ 1 := by
    rw [l1Dist_symm]
    exact l1Dist_base_of_mem_edges heq
  exact (l1Dist_triangle p.base e.base q.base).trans (Nat.add_le_add h1 h2)

/-! ## Spanning-tree tours of connected plaquette animals in `ℤ^d` -/

/-- A rooted connected plaquette animal of area `A` in `ℤ^d`. -/
def IsPlaquetteAnimal {d : ℕ} (root : Plaquette d) (A : ℕ) (S : Finset (Plaquette d)) : Prop :=
  root ∈ S ∧ S.card = A ∧ ∀ q ∈ S,
    Relation.ReflTransGen (fun u v => plaquetteAdj u v ∧ v ∈ S) root q

private theorem exists_frontier {d : ℕ} {root : Plaquette d} {A : ℕ} {S : Finset (Plaquette d)}
    (h : IsPlaquetteAnimal root A S)
    {T : Finset (Plaquette d)} (hr : root ∈ T) (hsub : T ⊆ S) (hne : T ≠ S) :
    ∃ e : Plaquette d × Plaquette d, e.1 ∈ T ∧ e.2 ∈ S ∧ e.2 ∉ T ∧ plaquetteAdj e.1 e.2 := by
  by_contra! hc
  apply hne
  apply Finset.Subset.antisymm hsub
  intro q hq
  have reach := h.2.2 q hq
  clear hq
  induction reach with
  | refl => exact hr
  | tail path edge ih =>
    by_contra hn
    exact hc (_, _) ih edge.2 hn edge.1

private noncomputable def growAnimal {d : ℕ} {root : Plaquette d} {A : ℕ} {S : Finset (Plaquette d)}
    (h : IsPlaquetteAnimal root A S)
    {P : Finset (Plaquette d) → Sort*} (start : P {root})
    (grow : ∀ T u v, root ∈ T → u ∈ T → v ∉ T → plaquetteAdj u v → P T → P (insert v T)) :
    P S := by
  classical
  let rec extend (T : Finset (Plaquette d)) (hr : root ∈ T) (hsub : T ⊆ S) (ht : P T) : P S := by
    by_cases he : T = S
    · exact he ▸ ht
    let e := (exists_frontier h hr hsub he).choose
    obtain ⟨hu, hv, hf, ha⟩ := (exists_frontier h hr hsub he).choose_spec
    exact extend (insert e.2 T) (Finset.mem_insert_of_mem hr) (Finset.insert_subset hv hsub)
      (grow T e.1 e.2 hr hu hf ha ht)
  termination_by S.card - T.card
  decreasing_by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, he⟩)
    rw [Finset.card_insert_of_notMem hf]
    omega
  exact extend {root} (by simp) (Finset.singleton_subset_iff.2 h.1) start

private noncomputable def neighborIndex {d : ℕ} (p : Plaquette d) :
    ↥(plaquetteNeighbors p) ≃ Fin (plaquetteDegree d) :=
  Fintype.equivFinOfCardEq (by simpa using plaquetteNeighbors_card p)

private noncomputable def nextFace {d : ℕ} (p : Plaquette d)
    (i : Fin (plaquetteDegree d)) : Plaquette d :=
  ((neighborIndex p).symm i).val

private noncomputable def edgeLetter {d : ℕ} {p q : Plaquette d}
    (h : plaquetteAdj p q) : {i : Fin (plaquetteDegree d) // nextFace p i = q} := by
  refine ⟨neighborIndex p ⟨q, (mem_plaquetteNeighbors p q).2 h⟩, ?_⟩
  simp [nextFace]

/-- Replay a word of local neighbor indices, collecting visited plaquettes. -/
noncomputable def tourSupport {d : ℕ} (p : Plaquette d) :
    List (Fin (plaquetteDegree d)) → Finset (Plaquette d)
  | [] => {p}
  | i :: w => insert p (tourSupport (nextFace p i) w)

private theorem root_in_tour {d : ℕ} (p : Plaquette d)
    (w : List (Fin (plaquetteDegree d))) : p ∈ tourSupport p w := by
  cases w <;> simp [tourSupport]

private noncomputable def spliceLeaf {d : ℕ} {u v : Plaquette d}
    (ha : plaquetteAdj u v) (w : List (Fin (plaquetteDegree d))) (p : Plaquette d)
    (hu : u ∈ tourSupport p w) :
    {w' : List (Fin (plaquetteDegree d)) //
      w'.length = w.length + 2 ∧ tourSupport p w' = insert v (tourSupport p w)} := by
  induction w generalizing p with
  | nil =>
    have he : u = p := by simpa [tourSupport] using hu
    subst p
    obtain ⟨i, hi⟩ := edgeLetter ha
    obtain ⟨j, hj⟩ := edgeLetter (plaquetteAdj_symm ha)
    exact ⟨[i, j], rfl, by simp [tourSupport, hi, hj]⟩
  | cons k w ih =>
    by_cases he : u = p
    · subst p
      obtain ⟨i, hi⟩ := edgeLetter ha
      obtain ⟨j, hj⟩ := edgeLetter (plaquetteAdj_symm ha)
      refine ⟨i :: j :: k :: w, by simp, ?_⟩
      change insert u (insert (nextFace u i) (tourSupport _ (k :: w))) = _
      rw [hi, hj, Finset.insert_comm u v, Finset.insert_eq_of_mem (root_in_tour u _)]
    · have hu' : u ∈ tourSupport (nextFace p k) w :=
        (Finset.mem_insert.1 hu).resolve_left he
      obtain ⟨w', hl, hs⟩ := ih _ hu'
      exact ⟨k :: w', by simp [hl], by simp only [tourSupport, hs, Finset.insert_comm p v]⟩

private noncomputable def animalTour {d : ℕ} {root : Plaquette d} {A : ℕ}
    {S : Finset (Plaquette d)} (h : IsPlaquetteAnimal root A S) :
    {w : List (Fin (plaquetteDegree d)) //
      w.length = 2 * (S.card - 1) ∧ tourSupport root w = S} := by
  apply growAnimal h (P := fun T => {w : List (Fin (plaquetteDegree d)) //
    w.length = 2 * (T.card - 1) ∧ tourSupport root w = T})
  · exact ⟨[], by simp, rfl⟩
  · rintro T u v hr hu hf ha ⟨w, hl, rfl⟩
    obtain ⟨w', hl', hs⟩ := spliceLeaf ha w root hu
    have hp := Finset.card_pos.mpr ⟨root, hr⟩
    exact ⟨w', by rw [Finset.card_insert_of_notMem hf]; omega, hs⟩

theorem plaquetteAnimal_distance {d : ℕ} {root q : Plaquette d} {A : ℕ}
    {S : Finset (Plaquette d)} (h : IsPlaquetteAnimal root A S) (hq : q ∈ S) :
    l1Dist root.base q.base ≤ 2 * (S.card - 1) := by
  apply growAnimal h (P := fun T => ∀ x ∈ T, l1Dist root.base x.base ≤ 2 * (T.card - 1))
    _ _ q hq
  · simp [l1Dist]
  · intro T u v hr hu hf ha ih x hx
    rw [Finset.card_insert_of_notMem hf]
    have hp := Finset.card_pos.mpr ⟨root, hr⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := l1Dist_triangle root.base u.base x.base
      have := plaquetteAdj_step ha
      have := ih u hu
      omega
    · have := ih x hx
      omega

/-- Fixed-length Euler tour words for area `A` in `ℤ^d`. -/
abbrev TourWord (d A : ℕ) := Fin (2 * (A - 1)) → Fin (plaquetteDegree d)

private noncomputable def encodedTour {d : ℕ} {root : Plaquette d} {A : ℕ}
    {S : Finset (Plaquette d)} (h : IsPlaquetteAnimal root A S) :
    {f : TourWord d A // tourSupport root (List.ofFn f) = S} := by
  obtain ⟨w, hl, hs⟩ := animalTour h
  rw [h.2.1] at hl
  refine ⟨fun i => w.get (Fin.cast hl.symm i), ?_⟩
  rwa [← List.ofFn_congr hl w.get, List.ofFn_get]

/-- Injective Euler-tour encoding of rooted connected plaquette animals in `ℤ^d`. -/
noncomputable def animalEncoding {d : ℕ} (root : Plaquette d) (A : ℕ) :
    {S // IsPlaquetteAnimal root A S} ↪ TourWord d A where
  toFun s := (encodedTour s.property).val
  inj' := by
    intro s t he
    apply Subtype.ext
    exact (encodedTour s.property).property.symm.trans
      ((congrArg (fun w : TourWord d A => tourSupport root (List.ofFn w)) he).trans
        (encodedTour t.property).property)

instance rootedAnimalsFinite {d : ℕ} (root : Plaquette d) (A : ℕ) :
    Finite {S // IsPlaquetteAnimal root A S} :=
  Finite.of_injective _ (animalEncoding root A).injective

/-- Number of rooted connected 2-plaquette animals of area `A` in `ℤ^d`. -/
noncomputable def surfaceAnimalCount {d : ℕ} (root : Plaquette d) (A : ℕ) : ℕ :=
  Nat.card {S // IsPlaquetteAnimal root A S}

/-- Number of rooted connected 2-plaquette animals of area `A` containing `q` in `ℤ^d`. -/
noncomputable def connectingAnimalCount {d : ℕ} (p q : Plaquette d) (A : ℕ) : ℕ :=
  Nat.card {S : {S // IsPlaquetteAnimal p A S} // q ∈ S.val}

/-- Spanning-tree plaquette-animal entropy base `K_d = (4(2d - 3))²` per plaquette step. -/
def K_d (d : ℕ) : ℕ := (plaquetteDegree d) ^ 2

theorem K_d_2D : K_d 2 = 16 := rfl
theorem K_d_3D : K_d 3 = 144 := rfl
theorem K_d_4D : K_d 4 = 400 := rfl

theorem K_d_pos {d : ℕ} (hd : 2 ≤ d) : 0 < K_d d :=
  Nat.pow_pos (plaquetteDegree_pos hd)

/-- Plaquette-animal bound `(4(2d - 3))^(2(A - 1)) = K_d^(A - 1)` for every `d ≥ 2`. -/
theorem surfaceAnimalCount_le_tour {d : ℕ} (p : Plaquette d) (A : ℕ) :
    surfaceAnimalCount p A ≤ K_d d ^ (A - 1) := by
  have h := Nat.card_le_card_of_injective _ (animalEncoding p A).injective
  simpa [surfaceAnimalCount, TourWord, Nat.card_eq_fintype_card, K_d, pow_mul] using h

theorem surfaceAnimalCount_le_pow {d : ℕ} (p : Plaquette d) (A : ℕ) :
    surfaceAnimalCount p A ≤ K_d d ^ A :=
  (surfaceAnimalCount_le_tour p A).trans
    (Nat.pow_le_pow_right (K_d_pos (plaquette_dim_ge_two p)) (by omega))

theorem surfaceAnimalCount_zero {d : ℕ} (p : Plaquette d) : surfaceAnimalCount p 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨S, hp, hcard, _⟩
  exact (Finset.card_pos.mpr ⟨p, hp⟩).ne' hcard

theorem surfaceAnimalCount_one {d : ℕ} (p : Plaquette d) : surfaceAnimalCount p 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨{p}, by simp [IsPlaquetteAnimal, Relation.ReflTransGen.refl]⟩, ?_⟩
  rintro ⟨S, hp, hcard, _⟩
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain rfl := Finset.mem_singleton.mp hp
  rfl

theorem connectingAnimalCount_le {d : ℕ} (p q : Plaquette d) (A : ℕ) :
    connectingAnimalCount p q A ≤ surfaceAnimalCount p A :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem connectingAnimalCount_zero_of_lt {d : ℕ} {p q : Plaquette d} {A : ℕ}
    (hdist : 2 * A < l1Dist p.base q.base + 2) : connectingAnimalCount p q A = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨⟨S, hs⟩, hq⟩
  change q ∈ S at hq
  have hd := plaquetteAnimal_distance hs hq
  have hpos := Finset.card_pos.mpr ⟨q, hq⟩
  have harea := hs.2.1
  omega

/-! ## Explicit convergence radius and exponential decay rate of the `d`-dimensional plaquette-animal majorant -/

/-- Explicit convergence radius `β₀(d) = 1 / (4(2d - 3))²` of the plaquette-animal majorant. -/
noncomputable def beta0 (d : ℕ) : ℝ := 1 / (K_d d : ℝ)

theorem beta0_pos {d : ℕ} (hd : 2 ≤ d) : 0 < beta0 d :=
  div_pos one_pos (by exact_mod_cast K_d_pos hd)

/-- Positive exponential decay rate `Δ_d(β) = -log(K_d · β) / 2` of the `d`-dimensional
plaquette-animal majorant. -/
noncomputable def animalDecayRate (d : ℕ) (β : ℝ) : ℝ :=
  -Real.log ((K_d d : ℝ) * β) / 2

/-- Geometric-tail prefactor for the `d`-dimensional plaquette-animal majorant. -/
noncomputable def clusterPrefactor (d : ℕ) (β : ℝ) : ℝ :=
  ((K_d d : ℝ) * β) / (1 - (K_d d : ℝ) * β)

private theorem K_d_real_pos {d : ℕ} (hd : 2 ≤ d) : (0 : ℝ) < (K_d d : ℝ) := by
  exact_mod_cast K_d_pos hd

private theorem activity_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) :
    0 < (K_d d : ℝ) * β :=
  mul_pos (K_d_real_pos hd) hβ

private theorem activity_lt_one {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hb : β < beta0 d) :
    (K_d d : ℝ) * β < 1 := by
  simpa only [mul_comm β] using (lt_div_iff₀ (K_d_real_pos hd)).1 hb

theorem animalDecayRate_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hb : β < beta0 d) :
    0 < animalDecayRate d β :=
  div_pos (neg_pos.mpr (Real.log_neg (activity_pos hd hβ) (activity_lt_one hd hb))) (by norm_num)

theorem clusterPrefactor_pos {d : ℕ} (hd : 2 ≤ d) {β : ℝ} (hβ : 0 < β) (hb : β < beta0 d) :
    0 < clusterPrefactor d β :=
  div_pos (activity_pos hd hβ) (sub_pos.mpr (activity_lt_one hd hb))

private theorem weight_le_geometric {d c A : ℕ} {β : ℝ} (hc : c ≤ K_d d ^ A) (hβ : 0 ≤ β) :
    (c : ℝ) * β ^ A ≤ ((K_d d : ℝ) * β) ^ A := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hβ A)
  exact_mod_cast hc

theorem surfaceAnimal_summable {d : ℕ} (hd : 2 ≤ d) (p : Plaquette d) {β : ℝ}
    (hβ : 0 < β) (hb : β < beta0 d) :
    Summable (fun A : ℕ => (surfaceAnimalCount p A : ℝ) * β ^ A) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun A => weight_le_geometric (surfaceAnimalCount_le_pow p A) hβ.le)
    (summable_geometric_of_lt_one (activity_pos hd hβ).le (activity_lt_one hd hb))

theorem connectingAnimal_summable {d : ℕ} (hd : 2 ≤ d) (p q : Plaquette d) {β : ℝ}
    (hβ : 0 < β) (hb : β < beta0 d) :
    Summable (fun A : ℕ => (connectingAnimalCount p q A : ℝ) * β ^ A) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun A => weight_le_geometric ((connectingAnimalCount_le p q A).trans
      (surfaceAnimalCount_le_pow p A)) hβ.le)
    (summable_geometric_of_lt_one (activity_pos hd hβ).le (activity_lt_one hd hb))

private theorem geometric_tail_bound {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : Summable f) (hbound : ∀ A, f A ≤ r ^ A) (L : ℕ) (hz : ∀ A < L, f A = 0) :
    ∑' A, f A ≤ (1 - r)⁻¹ * r ^ L := by
  have hg := summable_geometric_of_lt_one hr hr'
  rw [← hs.sum_add_tsum_nat_add L, Finset.sum_eq_zero (fun A hA => hz A (Finset.mem_range.mp hA)),
    zero_add]
  calc
    _ ≤ ∑' n : ℕ, r ^ (n + L) := ((summable_nat_add_iff L).2 hs).tsum_le_tsum
      (fun n => hbound (n + L)) ((summable_nat_add_iff L).2 hg)
    _ = _ := by simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr']

theorem surfaceAnimal_tsum_le {d : ℕ} (hd : 2 ≤ d) (p : Plaquette d) {β : ℝ}
    (hβ : 0 < β) (hb : β < beta0 d) :
    ∑' A : ℕ, (surfaceAnimalCount p A : ℝ) * β ^ A ≤ clusterPrefactor d β := by
  simpa only [clusterPrefactor, pow_one, div_eq_inv_mul] using
    geometric_tail_bound (activity_pos hd hβ).le (activity_lt_one hd hb)
      (surfaceAnimal_summable hd p hβ hb)
      (fun A => weight_le_geometric (surfaceAnimalCount_le_pow p A) hβ.le) 1
      (fun A hA => by
        obtain rfl : A = 0 := by omega
        simp [surfaceAnimalCount_zero])

/-- Exponential decay of connecting plaquette animals in `ℤ^d` with decay rate `Δ_d(β) > 0`. -/
theorem connectingAnimal_exp_decay {d : ℕ} (hd : 2 ≤ d) (p q : Plaquette d) {β : ℝ}
    (hβ : 0 < β) (hb : β < beta0 d) :
    ∑' A : ℕ, (connectingAnimalCount p q A : ℝ) * β ^ A ≤
      clusterPrefactor d β * Real.exp (-animalDecayRate d β * (l1Dist p.base q.base : ℝ)) := by
  let dist := l1Dist p.base q.base
  let n := (dist + 1) / 2
  let r := (K_d d : ℝ) * β
  have hr : 0 < r := activity_pos hd hβ
  have hr' : r < 1 := activity_lt_one hd hb
  have htail := geometric_tail_bound hr.le hr' (connectingAnimal_summable hd p q hβ hb)
    (fun A => weight_le_geometric ((connectingAnimalCount_le p q A).trans
      (surfaceAnimalCount_le_pow p A)) hβ.le) (n + 1) (by
        intro A hA
        have h : 2 * A < dist + 2 := by dsimp [n] at hA; omega
        simp [connectingAnimalCount_zero_of_lt h])
  have hdist : (dist : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (show dist ≤ 2 * n by dsimp [n]; omega)
  have hpow : r ^ n ≤ Real.exp (-animalDecayRate d β * (dist : ℝ)) := by
    rw [← Real.exp_log hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (n : ℝ) * Real.log r ≤ -(-Real.log r / 2) * (dist : ℝ)
    nlinarith [mul_le_mul_of_nonpos_right hdist (Real.log_neg hr hr').le]
  calc
    _ ≤ (1 - r)⁻¹ * r ^ (n + 1) := htail
    _ = clusterPrefactor d β * r ^ n := by
      change _ = (r / (1 - r)) * _
      rw [pow_succ, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (clusterPrefactor_pos hd hβ hb).le

/-! ## Scalar threshold comparison and summary bundle -/

/-- Convergence and exponential decay package for `ℤ^d` plaquette-animal majorants at activity `β`. -/
structure ClusterEstimates (d : ℕ) (β : ℝ) : Prop where
  decayRate_pos : 0 < animalDecayRate d β
  prefactor_pos : 0 < clusterPrefactor d β
  rooted_summable : ∀ p : Plaquette d,
    Summable (fun A : ℕ => (surfaceAnimalCount p A : ℝ) * β ^ A)
  rooted_bound : ∀ p : Plaquette d,
    ∑' A : ℕ, (surfaceAnimalCount p A : ℝ) * β ^ A ≤ clusterPrefactor d β
  connecting_summable : ∀ p q : Plaquette d,
    Summable (fun A : ℕ => (connectingAnimalCount p q A : ℝ) * β ^ A)
  decay : ∀ p q : Plaquette d,
    ∑' A : ℕ, (connectingAnimalCount p q A : ℝ) * β ^ A ≤
      clusterPrefactor d β * Real.exp (-animalDecayRate d β * (l1Dist p.base q.base : ℝ))

theorem clusterEstimates_of_lt_radius {d : ℕ} (hd : 2 ≤ d) {β : ℝ}
    (hβ : 0 < β) (hb : β < beta0 d) : ClusterEstimates d β :=
  ⟨animalDecayRate_pos hd hβ hb, clusterPrefactor_pos hd hβ hb,
   fun p => surfaceAnimal_summable hd p hβ hb,
   fun p => surfaceAnimal_tsum_le hd p hβ hb,
   fun p q => connectingAnimal_summable hd p q hβ hb,
   fun p q => connectingAnimal_exp_decay hd p q hβ hb⟩

/-- Scalar threshold comparison between the 2D planar `SU(N)` fundamental heat-kernel weight
`exp(-σ_fund(N, g²))` and the `d`-dimensional plaquette-animal convergence radius `β₀(d)`
(standard Casimir values assumed).
Note: this is a pure scalar threshold equivalence, NOT a bound on the interacting `d`-dimensional
lattice gauge-theory polymer activity. In particular, it compares only the bare fundamental
weight `exp(-g² C₂^fund / 2)` and omits representation dimension factors `d_r` (which grow with
`N`) and non-fundamental representations; consequently, under 't Hooft scaling `g² = λ / N`,
the resulting `N`-independent threshold does not represent a true large-`N` strong-coupling
convergence threshold. -/
theorem sunHeatKernelWeightFund_lt_beta0_iff {N d : ℕ} (hN : 2 ≤ N) (hd : 2 ≤ d) (gSq : ℝ) :
    sunHeatKernelWeightFund N gSq < beta0 d ↔
      (4 * (N : ℝ) / ((N : ℝ) ^ 2 - 1)) * Real.log (K_d d : ℝ) < gSq := by
  have hk : 0 < (K_d d : ℝ) := K_d_real_pos hd
  have hNpos : 0 < (N : ℝ) := nat_real_pos hN
  have hsq : 0 < (N : ℝ) ^ 2 - 1 := nat_real_sq_sub_one_pos hN
  have hbeta : beta0 d = Real.exp (-Real.log (K_d d : ℝ)) := by
    rw [beta0, one_div, Real.exp_neg, Real.exp_log hk]
  rw [sunHeatKernelWeightFund, hbeta, Real.exp_lt_exp]
  have hten : sunStringTensionFund N gSq = gSq * ((N : ℝ) ^ 2 - 1) / (4 * (N : ℝ)) := by
    unfold sunStringTensionFund sunCasimirFund
    ring
  rw [hten]
  constructor
  · intro h
    have h1 : Real.log (K_d d : ℝ) < gSq * ((N : ℝ) ^ 2 - 1) / (4 * (N : ℝ)) := by linarith
    have h2 : Real.log (K_d d : ℝ) * (4 * (N : ℝ)) < gSq * ((N : ℝ) ^ 2 - 1) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N : ℝ))).1 h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hsq]
    linarith
  · intro h
    have h1 : Real.log (K_d d : ℝ) * (4 * (N : ℝ)) < gSq * ((N : ℝ) ^ 2 - 1) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hsq] at h
      linarith
    have h2 : Real.log (K_d d : ℝ) < gSq * ((N : ℝ) ^ 2 - 1) / (4 * (N : ℝ)) :=
      (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N : ℝ))).2 h1
    linarith

/-- Summary theorem combining general `SU(N)` (`N ≥ 2`) Casimir scaling (standard Casimir values
assumed), 't Hooft large-`N` scaling, exact `d`-dimensional (`d ≥ 2`) plaquette degree `4(2d - 3)`,
and exponentially decaying plaquette-animal majorants with positive exponential decay rate
`Δ_d(β) > 0`. -/
theorem sun_casimir_plaquetteAnimal_majorant {N d : ℕ} {β gSq lam : ℝ}
    (hN : 2 ≤ N) (hd : 2 ≤ d) (hβ : 0 < β) (hb : β < beta0 d) (hg : 0 < gSq) :
    sunCasimirAdj N / sunCasimirFund N = 2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1) ∧
    2 < sunCasimirAdj N / sunCasimirFund N ∧
    sunStringTensionAdj N gSq / sunStringTensionFund N gSq =
      2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1) ∧
    thooftStringTensionFund N lam = (lam / 4) * (1 - 1 / (N : ℝ) ^ 2) ∧
    (∀ p : Plaquette d, (plaquetteNeighbors p).card = 4 * (2 * d - 3)) ∧
    (∀ p : Plaquette d, ∀ A : ℕ, surfaceAnimalCount p A ≤ (4 * (2 * d - 3)) ^ (2 * (A - 1))) ∧
    0 < beta0 d ∧
    ClusterEstimates d β := by
  refine ⟨sunCasimirRatio_adj_fund hN, two_lt_sunCasimirRatio_adj_fund hN,
    sunStringTension_adj_div_fund hN hg.ne',
    thooftStringTensionFund_eq hN lam, fun p => plaquetteNeighbors_card p,
    fun p A => ?_, beta0_pos hd, clusterEstimates_of_lt_radius hd hβ hb⟩
  simpa [K_d, plaquetteDegree, pow_mul] using surfaceAnimalCount_le_tour p A

end YangMillsSUNGeneral
