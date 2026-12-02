import Mathlib.Tactic
import Mathlib.Algebra.Order.Chebyshev

/-!
# Alan Lew's Conjecture 1.5 — Kernel-Verified Algebraic & Finite-Certificate Theorems (Lean 4.35.0)

This module formally verifies the algebraic cores, spectral moment bounds,
signed obstruction identities, equality-family sum identities, and finite
clique-certificate arithmetic for Alan Lew's upper-Laplacian partial eigenvalue
sum conjecture (`arXiv:2508.04209`):
  S_k(L_{r-1}^+(X)) ≤ f_r(X) + r k + k(k-1)/2.

Verification boundary:
- All algebraic, spectral-moment, signed-obstruction, and finite-certificate
  statements below are kernel-checked in Lean 4.35.0 + Mathlib v4.35.0
  (`-DwarningAsError=true`).
- The reductions from simplicial complexes to these algebraic and finite
  statements are proved in the companion manuscript.
- Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.
- All finite certificate reductions use `decide +kernel`.
- Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AlanLewPhase2

/-! ## Section 1: Exact One-Sided Spectral Moment Envelope (Theorem 1) -/

/-- Two-block Cauchy–Schwarz algebraic core for trace-zero spectra. -/
theorem blockVariance (u w s t E F : ℝ) (hu : 0 < u) (hw : 0 < w)
    (ht : t = -s) (he : s^2 ≤ u * E) (hf : t^2 ≤ w * F) :
    (u + w) * s^2 ≤ u * w * (E + F) := by
  subst t
  nlinarith [mul_nonneg (le_of_lt hw) (sub_nonneg.mpr he),
             mul_nonneg (le_of_lt hu) (sub_nonneg.mpr hf)]

/-- Theorem 1 (Upper Bounds): For any trace-zero real spectrum split into
blocks of sizes `k` and `l` with lower floor `-a` on the trailing block,
the leading sum obeys both `∑ x ≤ l * a` and the centered second-moment bound
`(k + l) (∑ x)^2 ≤ k * l * (∑ x^2 + ∑ y^2)`. -/
theorem oneSidedSpectrum {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (x : Fin k → ℝ) (y : Fin l → ℝ) (a : ℝ)
    (traceZero : (∑ i, x i) + (∑ j, y j) = 0) (floorY : ∀ j, -a ≤ y j) :
    (∑ i, x i) ≤ (l : ℝ) * a ∧
      ((k : ℝ) + l) * (∑ i, x i)^2 ≤ (k : ℝ) * l * ((∑ i, (x i)^2) + (∑ j, (y j)^2)) := by
  have low := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin l)))
    (fun j _ => floorY j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at low
  constructor
  · linarith
  · apply blockVariance (k : ℝ) (l : ℝ) _ (∑ j, y j)
    · exact_mod_cast hk
    · exact_mod_cast hl
    · linarith
    · simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    · simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)

/-- Theorem 1 (Sharpness — Square-Root Branch): For `0 ≤ s ≤ l * a` with
`(k + l) * s^2 = k * l * T`, the two-level spectrum `(s/k)^[k], (-s/l)^[l]`
has trace zero, floor `-a`, top-`k` sum `s`, and square sum `T`. -/
theorem sqrtBranchAttained (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (a s T : ℝ) (hs0 : 0 ≤ s) (hsl : s ≤ (l : ℝ) * a)
    (hT : ((k : ℝ) + l) * s^2 = (k : ℝ) * l * T) :
    let x : Fin k → ℝ := fun _ => s / (k : ℝ)
    let y : Fin l → ℝ := fun _ => -(s / (l : ℝ))
    (∑ i, x i) = s ∧
    (∑ i, x i) + (∑ j, y j) = 0 ∧
    (∀ j, -a ≤ y j) ∧
    (∀ i j, y j ≤ x i) ∧
    (∑ i, (x i)^2) + (∑ j, (y j)^2) = T := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hl)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hlpos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hk']
  · field_simp [hk', hl']; ring
  · intro _
    have h1 : s / (l : ℝ) ≤ a := (div_le_iff₀ hlpos).mpr (by linarith)
    linarith
  · intro _ _
    have h1 : 0 ≤ s / (k : ℝ) := div_nonneg hs0 (le_of_lt hkpos)
    have h2 : 0 ≤ s / (l : ℝ) := div_nonneg hs0 (le_of_lt hlpos)
    linarith
  · have hsum :
        (k : ℝ) * (s / (k : ℝ))^2 + (l : ℝ) * (-(s / (l : ℝ)))^2 =
        ((k : ℝ) + l) * s^2 / ((k : ℝ) * l) := by
      field_simp [hk', hl']; ring
    rw [hsum, hT]
    field_simp [hk', hl']

/-- Theorem 1 (Sharpness — Floor Branch, `k ≥ 2`): For `d ≥ 0` with `d ≤ u + a`
where `u = l * a / k`, the spectrum `u + (k-1)*d, (u - d)^[k-1], (-a)^[l]`
has trace zero, floor `-a`, top-`k` sum `l * a`, and exact square sum
`((k + l) * l * a^2 / k) + k * (k - 1) * d^2`. -/
theorem floorBranchAttained (k l : ℕ) (hk : 2 ≤ k) (a d : ℝ)
    (ha : 0 ≤ a) (hd0 : 0 ≤ d) (hdu : d ≤ (l : ℝ) * a / (k : ℝ) + a) :
    let u : ℝ := (l : ℝ) * a / (k : ℝ)
    let x : Fin k → ℝ := fun i => if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d
    let y : Fin l → ℝ := fun _ => -a
    (∑ i, x i) = (l : ℝ) * a ∧
    (∑ i, x i) + (∑ j, y j) = 0 ∧
    (∀ i, -a ≤ x i) ∧
    (∀ j, -a ≤ y j) ∧
    (∑ i, (x i)^2) + (∑ j, (y j)^2) =
      ((k : ℝ) + l) * l * a^2 / (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) * d^2 := by
  have hkpos_nat : 0 < k := by omega
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hkpos_nat)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos_nat
  set u : ℝ := (l : ℝ) * a / (k : ℝ) with hu_def
  let z0 : Fin k := ⟨0, hkpos_nat⟩
  have hsum_x : (∑ i : Fin k, if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d) = (l : ℝ) * a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ Finset.univ.erase z0,
        (if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d) = ((k : ℝ) - 1) * (u - d) := by
      have hconst : ∀ i ∈ Finset.univ.erase z0,
          (if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d) = u - d := by
        intro i hi
        have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
        have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ z0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1k : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1k
      rw [hcast]
    rw [hrest]
    simp only [z0, ↓reduceIte, hu_def]
    field_simp [hk']; ring
  have hsum_sq_x : (∑ i : Fin k, (if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d)^2) =
      (k : ℝ) * u^2 + (k : ℝ) * ((k : ℝ) - 1) * d^2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z0)]
    have hrest : ∑ i ∈ Finset.univ.erase z0,
        (if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d)^2 = ((k : ℝ) - 1) * (u - d)^2 := by
      have hconst : ∀ i ∈ Finset.univ.erase z0,
          (if i.val = 0 then u + ((k : ℝ) - 1) * d else u - d)^2 = (u - d)^2 := by
        intro i hi
        have hne : i ≠ z0 := (Finset.mem_erase.mp hi).1
        have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [hv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ z0),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h1k : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1k
      rw [hcast]
    rw [hrest]
    simp only [z0, ↓reduceIte]
    ring
  refine ⟨hsum_x, ?_, ?_, ?_, ?_⟩
  · rw [hsum_x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · intro i
    dsimp only
    split_ifs
    · have hu0 : 0 ≤ u := div_nonneg (mul_nonneg (Nat.cast_nonneg l) ha) (le_of_lt hkpos)
      have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        linarith
      nlinarith
    · linarith
  · intro _; exact le_rfl
  · rw [hsum_sq_x]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu_def]
    field_simp [hk']; ring

/-! ## Section 2: All-Dimension Vertex-Moment Threshold (Theorem 4) -/

theorem thresholdPolynomial (r v R k : ℝ) :
    (2 * r + k - 1) * (r * R + k) - 2 * v * ((r - 1) * R + k) =
    k^2 + (r * R + 2 * r - 1 - 2 * v) * k + R * (r * (2 * r - 1) - 2 * v * (r - 1)) := by
  ring

theorem roundingIdentity (r v R k T : ℝ) (ht : r * T = 2 * v * (r - 1) - r * (2 * r - 1)) :
    r * ((2 * r + k - 1) * (r * R + k) - 2 * v * ((r - 1) * R + k)) =
    (r * R + k) * (r * k - r * T) - 2 * v * k := by
  linear_combination (r * R + k) * ht

set_option maxHeartbeats 1000000 in
/-- Theorem 4 (All-Dimension Integer Threshold): For every `r ≥ 3`, `v ≥ 16`,
`v ≥ r + 4`, and `R ≥ (v-1)*(v-2)*(v-3)/6`, the closed-form integer
`k0 = 2*v - 2*r + 2 - (2*v + r - 1)/r` satisfies the vertex-moment inequality
`(2*r + k - 1)*(r*R + k) ≥ 2*v*((r - 1)*R + k)` for all `k ≥ k0`, and every
positive integer `k < k0` fails it. -/
theorem allDimVertexThreshold (r v R k : ℕ)
    (hr : 3 ≤ r) (hv16 : 16 ≤ v) (hvr : r + 4 ≤ v)
    (hR : (v - 1) * (v - 2) * (v - 3) ≤ 6 * R) :
    let k0 : ℕ := 2 * v - 2 * r + 2 - (2 * v + r - 1) / r
    (k0 ≤ k → 2 * v * ((r - 1) * R + k) ≤ (2 * r + k - 1) * (r * R + k)) ∧
    (0 < k → k < k0 → (2 * r + k - 1) * (r * R + k) < 2 * v * ((r - 1) * R + k)) := by
  intro k0
  have hrpos : 0 < r := by omega
  -- Let q = (2*v + r - 1) / r = ceil(2v/r). Then r*(q-1) < 2*v ≤ r*q.
  set q : ℕ := (2 * v + r - 1) / r with hq_def
  have hdiv : r * q + (2 * v + r - 1) % r = 2 * v + r - 1 := by
    rw [hq_def]; exact Nat.div_add_mod (2 * v + r - 1) r
  have hmod : (2 * v + r - 1) % r < r := Nat.mod_lt (2 * v + r - 1) hrpos
  have hq_upper : 2 * v ≤ r * q := by omega
  have hq_lower : r * q < 2 * v + r := by omega
  -- Show q ≤ 2*v - 2*r + 1 so Nat subtraction in k0 doesn't underflow.
  have hq_le : q ≤ 2 * v - 2 * r + 1 := by
    have h1 : r * q < r * (2 * v - 2 * r + 2) := by
      have hvr2 : 2 * r ≤ 2 * v := by omega
      have hz : (2 : ℤ) * (v : ℤ) + (r : ℤ) ≤ (r : ℤ) * (2 * (v : ℤ) - 2 * (r : ℤ) + 2) := by
        nlinarith
      have hnat : 2 * v + r ≤ r * (2 * v - 2 * r + 2) := by
        zify [hvr2]
        linarith
      omega
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h1)
  have hk0_eq : k0 + q = 2 * v - 2 * r + 2 := by
    dsimp [k0]
    omega
  have hk0_z : (k0 : ℤ) + (q : ℤ) = 2 * (v : ℤ) - 2 * (r : ℤ) + 2 := by
    have hvr2 : 2 * r ≤ 2 * v := by omega
    zify [hvr2] at hk0_eq
    linarith
  -- Cast to ℤ for clean polynomial inequalities.
  have hR_bound : 4 * (v : ℤ)^2 ≤ 3 * (R : ℤ) := by
    have hv1 : (4 : ℤ) * (v : ℤ) ≤ 5 * ((v : ℤ) - 1) := by omega
    have hv2 : (4 : ℤ) * (v : ℤ) ≤ 5 * ((v : ℤ) - 2) := by omega
    have hv3 : (4 : ℤ) * (v : ℤ) ≤ 5 * ((v : ℤ) - 3) := by omega
    have hprod : (64 : ℤ) * (v : ℤ)^3 ≤ 125 * (((v : ℤ) - 1) * ((v : ℤ) - 2) * ((v : ℤ) - 3)) := by
      have h12 : (16 : ℤ) * (v : ℤ)^2 ≤ 25 * (((v : ℤ) - 1) * ((v : ℤ) - 2)) := by nlinarith
      nlinarith
    have hR_z : ((v : ℤ) - 1) * ((v : ℤ) - 2) * ((v : ℤ) - 3) ≤ 6 * (R : ℤ) := by
      have hsub1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := Nat.cast_sub (by omega)
      have hsub2 : ((v - 2 : ℕ) : ℤ) = (v : ℤ) - 2 := Nat.cast_sub (by omega)
      have hsub3 : ((v - 3 : ℕ) : ℤ) = (v : ℤ) - 3 := Nat.cast_sub (by omega)
      have hz : (((v - 1) * (v - 2) * (v - 3) : ℕ) : ℤ) ≤ ((6 * R : ℕ) : ℤ) := by
        exact_mod_cast hR
      push_cast [hsub1, hsub2, hsub3] at hz
      linarith
    nlinarith
  constructor
  · intro hk
    -- Suffices to show r * (LHS - RHS) ≥ 0 in ℤ.
    have hdiff_k0 : (1 : ℤ) ≤ (r : ℤ) * (k0 : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1)) := by
      have hql : (r : ℤ) * (q : ℤ) < 2 * (v : ℤ) + (r : ℤ) := by exact_mod_cast hq_lower
      nlinarith
    have hdiff_k : (1 : ℤ) ≤ (r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1)) := by
      have : (k0 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hmain : (0 : ℤ) ≤ (r : ℤ) * ((2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) -
        2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ))) := by
      have hid : (r : ℤ) * ((2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) -
          2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ))) =
          ((r : ℤ) * (R : ℤ) + (k : ℤ)) *
            ((r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1))) -
          2 * (v : ℤ) * (k : ℤ) := by ring
      rw [hid]
      have hRk_nonneg : (0 : ℤ) ≤ (r : ℤ) * (R : ℤ) + (k : ℤ) := by positivity
      by_cases hk2v : (k : ℤ) ≤ 2 * (v : ℤ)
      · have h1 : 2 * (v : ℤ) * (k : ℤ) ≤ (r : ℤ) * (R : ℤ) := by nlinarith
        have h2 : (r : ℤ) * (R : ℤ) + (k : ℤ) ≤
            ((r : ℤ) * (R : ℤ) + (k : ℤ)) *
              ((r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1))) := by
          have := mul_le_mul_of_nonneg_left hdiff_k hRk_nonneg
          linarith
        linarith
      · have hbig : 2 * (v : ℤ) ≤ (r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1)) := by
          nlinarith
        have h2 : ((r : ℤ) * (R : ℤ) + (k : ℤ)) * (2 * (v : ℤ)) ≤
            ((r : ℤ) * (R : ℤ) + (k : ℤ)) *
              ((r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1))) :=
          mul_le_mul_of_nonneg_left hbig hRk_nonneg
        have h3 : (0 : ℤ) ≤ (r : ℤ) * (R : ℤ) * (2 * (v : ℤ)) := by positivity
        linarith
    have hnonneg : (0 : ℤ) ≤ (2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) -
        2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ)) := by
      nlinarith
    zify [Nat.one_le_iff_ne_zero.mpr (by omega : r ≠ 0),
          Nat.one_le_iff_ne_zero.mpr (by omega : 2 * r + k ≠ 0)]
    linarith
  · intro hkpos hklt
    have hle : (r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1)) ≤ 0 := by
      have hqu : 2 * (v : ℤ) ≤ (r : ℤ) * (q : ℤ) := by exact_mod_cast hq_upper
      have hk1 : (k : ℤ) + 1 ≤ (k0 : ℤ) := by exact_mod_cast hklt
      nlinarith
    have hneg : (r : ℤ) * ((2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) -
        2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ))) < 0 := by
      have hid : (r : ℤ) * ((2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) -
          2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ))) =
          ((r : ℤ) * (R : ℤ) + (k : ℤ)) *
            ((r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1))) -
          2 * (v : ℤ) * (k : ℤ) := by ring
      rw [hid]
      have hRk_nonneg : (0 : ℤ) ≤ (r : ℤ) * (R : ℤ) + (k : ℤ) := by positivity
      have hprod_nonpos : ((r : ℤ) * (R : ℤ) + (k : ℤ)) *
          ((r : ℤ) * (k : ℤ) - (2 * (v : ℤ) * ((r : ℤ) - 1) - (r : ℤ) * (2 * (r : ℤ) - 1))) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hRk_nonneg hle
      have hvk_pos : (0 : ℤ) < 2 * (v : ℤ) * (k : ℤ) := by positivity
      linarith
    have hlt_z : (2 * (r : ℤ) + (k : ℤ) - 1) * ((r : ℤ) * (R : ℤ) + (k : ℤ)) <
        2 * (v : ℤ) * (((r : ℤ) - 1) * (R : ℤ) + (k : ℤ)) := by
      nlinarith
    zify [Nat.one_le_iff_ne_zero.mpr (by omega : r ≠ 0),
          Nat.one_le_iff_ne_zero.mpr (by omega : 2 * r + k ≠ 0)]
    linarith

/-! ## Section 3: Induced Signed Obstructions & Small-Family Clique Certificate (Lemmas 5–6, Theorem 7) -/

def pairs (n : Nat) : Nat := n * (n - 1) / 2

def wedgeOK (n h e : Nat) : Bool :=
  decide (2 * (e : Int)^2 ≤ (n : Int) * (2 * (h : Int) - 7) * e + 4 * n * (pairs n : Int))

def descend (n h : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 => if wedgeOK n h (e + 1) then e + 1 else descend n h e

/-- Every edge count obeying the wedge test and the deletion bound is bounded
by the result of the downward search. -/
theorem descend_upper (n h e cap : Nat) (fits : e ≤ cap)
    (wedges : wedgeOK n h e = true) : e ≤ descend n h cap := by
  induction cap with
  | zero => simpa [descend] using fits
  | succ d ih =>
    simp only [descend]
    split
    · exact fits
    · rename_i failed
      apply ih
      by_cases eq : e = d + 1
      · subst e; exact False.elim (failed wedges)
      · omega

/-- Oriented incidence inner product on the two trailing symbols (after common
prefix `H'`, ordered increasingly). -/
def incidenceDot (a b c d : Nat) : Int :=
  (if b = d then 1 else 0) - (if b = c then 1 else 0) -
    (if a = d then 1 else 0) + (if a = c then 1 else 0)

def pathSign (i j : Nat) : Int := incidenceDot 1 2 i j * incidenceDot i j 3 4

/-- Lemma 5 (Distance-2 Path Signs): For nonadjacent facets `H' ∪ {1,2}` and
`H' ∪ {3,4}`, the four possible common neighbors `13, 14, 23, 24` have exact
2-path sign products `[-1, 1, 1, -1]`. -/
theorem distanceTwoSigns :
    [pathSign 1 3, pathSign 1 4, pathSign 2 3, pathSign 2 4] = [-1, 1, 1, -1] := by
  decide +kernel

/-- Lemma 5 (Chordless C4 Positivity): Every pair of nonadjacent corners
`(13, 24)` or `(14, 23)` gives a chordless 4-cycle with product `+1`. -/
theorem chordlessC4Positive :
    pathSign 1 3 * pathSign 2 4 = 1 ∧ pathSign 1 4 * pathSign 2 3 = 1 := by
  decide +kernel

/-- Lemma 5 (Signed Cancellation): For any subset of the 4 common neighbors of
a distance-2 pair, `|(A^2)_{ij}| ≤ 2`. -/
theorem distanceTwoCancellation : ∀ a b c d : Bool,
    let s := (if a then pathSign 1 3 else 0) + (if b then pathSign 1 4 else 0) +
      (if c then pathSign 2 3 else 0) + (if d then pathSign 2 4 else 0);
    -2 ≤ s ∧ s ≤ 2 := by
  decide +kernel

/-- Lemma 5 (Diamond Frustration): In a diamond `K_4 - e` with shared edge
`(u, v)` and opposite tips `s` (star-type, triangle product `+1`) and `t`
(top-type, triangle product `-1`), the two triangles have opposite products
and the 4-cycle perimeter has product `-1` regardless of switching. -/
theorem diamondObstruction (σu σv σs σt : Int)
    (hu : σu^2 = 1) (hv : σv^2 = 1) (hs : σs^2 = 1) (ht : σt^2 = 1) :
    let starTri := (σu * σv) * (σu * σs) * (σv * σs)
    let topTri := (σu * σv) * (σu * σt) * (-(σv * σt))
    let perim := (σu * σs) * (σv * σs) * (σu * σt) * (-(σv * σt))
    starTri = 1 ∧ topTri = -1 ∧ perim = -1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc (σu * σv) * (σu * σs) * (σv * σs) = σu^2 * σv^2 * σs^2 := by ring
      _ = 1 := by rw [hu, hv, hs]; norm_num
  · calc (σu * σv) * (σu * σt) * -(σv * σt) = -(σu^2 * σv^2 * σt^2) := by ring
      _ = -1 := by rw [hu, hv, ht]; norm_num
  · calc (σu * σs) * (σv * σs) * (σu * σt) * -(σv * σt) = -(σu^2 * σv^2 * σs^2 * σt^2) := by ring
      _ = -1 := by rw [hu, hv, hs, ht]; norm_num

theorem shiftMoments (m h e z σ : ℝ) (hσ : σ^2 = 1) :
    m * (2 * e - 2 * z * h * (h - 1) + z^2 * h^2) - (-σ * z * h)^2 =
    2 * m * e - 2 * z * m * h * (h - 1) + z^2 * h^2 * (m - 1) := by
  linear_combination -z^2 * h^2 * hσ

theorem wedgePolynomial (m h e : ℝ) :
    (2 * e * (2 * e - m) ≤ 2 * m * (2 * (h - 2) * e + 4 * (m * (m - 1) / 2 - e))) ↔
    (2 * e^2 ≤ m * (2 * h - 7) * e + 4 * m * (m * (m - 1) / 2)) := by
  constructor <;> intro hineq <;> nlinarith only [hineq]

abbrev Rows := Array (Array Nat)

def cell (rows : Rows) (n h : Nat) : Nat :=
  let t := n - h
  descend n h (pairs h + min 2 (h - 1) * t + (rows[t]!)[min t h]!)

def row (rows : Rows) (n : Nat) : Array Nat := Id.run do
  let mut acc := #[0]
  for j in [0:n] do
    acc := acc.push (max acc.back! (cell rows n (j + 1)))
  return acc

def build (n : Nat) : Rows := Id.run do
  let mut rows : Rows := #[#[0]]
  for j in [0:n] do
    rows := rows.push (row rows (j + 1))
  return rows

def scalarTest (n k h e : Nat) : Bool :=
  let b := n - k + pairs k
  let s := max (h - 1 - (k - 1 - (n - h))) (min k (h - 1))
  let moment := 2 * k * (n - k) * e ≤ n * b^2
  let split := s ≤ b ∧ 2 * k * (n - k) * (e - pairs h) ≤ n * (b - s)^2
  decide moment || decide split ||
    (List.range 20).any fun i =>
      let j : Int := i + 1
      let m : Int := n
      let a : Int := h
      let d := 10 * m * b - j * a * (max k (n - k) : Nat)
      decide (0 ≤ d ∧ (k : Int) * (n - k : Nat) *
        (200 * m * e - 20 * j * m * a * (a - 1) + j^2 * a^2 * (m - 1)) ≤ d^2)

def passes (rows : Rows) (k last : Nat) : Bool :=
  (List.range (last + 1 - k)).all fun i =>
    let n := k + i
    (List.range n).all fun j =>
      scalarTest n k (j + 1) (cell rows n (j + 1))

def cutoffs : List (Nat × Nat) :=
  [(5, 15), (6, 20), (7, 25), (8, 31), (9, 37), (10, 43), (11, 49), (12, 57)]

def certificate : Bool :=
  let rows := build 57
  cutoffs.all fun p => passes rows p.1 p.2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Theorem 7 (Dimension-Independent Small-Family Improvements):
Kernel-verified proof that every cell `(n, h)` for `k ≤ n ≤ M(k)` across
`(5,15), (6,20), (7,25), (8,31), (9,37), (10,43), (11,49), (12,57)` passes
the global variance, signed-clique deletion, or rank-one shift test. -/
theorem smallFamilyArithmetic : certificate = true := by decide +kernel

def survivingCliqueSizes (n k : Nat) : List Nat :=
  let rows := build n
  ((List.range n).map (· + 1)).filter fun h => !scalarTest n k h (cell rows n h)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Theorem 7 (First Open Size `m = 16, k = 5`): Only maximum clique sizes
`h ∈ {4, 5, 6, 8}` survive the clique-certificate scalar tests. -/
theorem firstRankFiveCells : survivingCliqueSizes 16 5 = [4, 5, 6, 8] := by decide +kernel

/-! ## Section 4: Abstract Signed Obstructions & Exact PSD Thresholds (Proposition 8, Theorem 9) -/

theorem conferencePSD (r t : ℤ) :
    (r + 4) * (r + t) - 10 * t = r * (r + 4) + (r - 6) * t := by ring

/-- Proposition 8 (Exact PSD Determinant Thresholds for `C_{10}` Extension):
Verifies the PSD determinant inequality `(r + 4) * (r + t) - 10 * t ≥ 0`
for `r = 6` (all `t ≥ 1`; monotonicity for `r > 6` follows immediately from
`(r - 6) * t ≥ 0` via `conferencePSD`) and the exact integer thresholds
`t ≤ 3, 7, 16, 45` for `r = 2, 3, 4, 5`. -/
theorem conferencePSDIntervals (t : ℤ) (ht : 1 ≤ t) :
    (0 ≤ (6 + 4) * (6 + t) - 10 * t) ∧
    (0 ≤ (2 + 4) * (2 + t) - 10 * t ↔ t ≤ 3) ∧
    (0 ≤ (3 + 4) * (3 + t) - 10 * t ↔ t ≤ 7) ∧
    (0 ≤ (4 + 4) * (4 + t) - 10 * t ↔ t ≤ 16) ∧
    (0 ≤ (5 + 4) * (5 + t) - 10 * t ↔ t ≤ 45) := by
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 9 (Abstract Violations at Every `k ≥ 2`): The `(k+1)`-class blowup
of size `t` has exact excess `(k - 1) * (t - k / 2)` over the conjectured
signed budget `D = m - k + k(k-1)/2`. -/
theorem classBlowupSlack (k t : ℚ) :
    k * (2 * t - 1) - ((k + 1) * t - k + k * (k - 1) / 2) = (k - 1) * (t - k / 2) := by
  ring

/-- Theorem 9 (Conference Comparison Polynomial Identity): Proves the
underlying integer identity `4 * (2 * k - 1) - (k + 1)^2 = -(k - 1) * (k - 5)`
comparing `S_k = k * sqrt(2k - 1)` against `D = k(k + 1)/2` for a symmetric
conference matrix of order `2k` (nonnegative iff `1 ≤ k ≤ 5`). -/
theorem conferenceOrder2kComparison (k : ℤ) :
    4 * (2 * k - 1) - (k + 1)^2 = -(k - 1) * (k - 5) := by
  ring

/-! ## Section 5: Equality Families & Full-Star Rigidity (Theorem 10, Corollary 11, Proposition 12) -/

theorem starSlack (d : ℕ) (hd : 1 ≤ d) :
    ((d : ℤ) - 1) * ((d : ℤ) - 2) ≥ 0 := by
  rcases Nat.eq_or_lt_of_le hd with h | h
  · subst d; norm_num
  · exact mul_nonneg (by omega) (by omega)

/-- Theorem 10 (Per-Facet Algebraic Identity): Proves the per-facet identity
`2 - 2 * d + d * (d - 1) = (d - 1) * (d - 2)` (i.e., `1 - d + C(d,2) = C(d-1,2)`)
underlying the full-star slack formula of Theorem 10. -/
theorem starFacetIdentity (d : ℤ) :
    2 - 2 * d + d * (d - 1) = (d - 1) * (d - 2) := by
  ring

/-- Corollary 11 (Exact Equality for Split-Graph Lifts): With `n = k + w` and
`m = k(k-1)/2 + k*w`, the top-`k` sum `k*(n + r - 1)` equals `m + r*k + k(k-1)/2`. -/
theorem splitGraphEquality (r k w : ℚ) :
    k * (k + w + r - 1) = (k * (k - 1) / 2 + k * w) + r * k + k * (k - 1) / 2 := by
  ring

/-- Proposition 12 (Nonconstant-Leading Equality Families): Summing
`n_j + k - j + r - 1` over `j = 1..k` equals `m + r*k + k(k-1)/2` where
`m = ∑ (n_j - 1)`. -/
theorem nonconstantLeadingEquality (r k : ℕ) (n : Fin k → ℚ) :
    (∑ j : Fin k, (n j + (k : ℚ) - ((j.val : ℚ) + 1) + (r : ℚ) - 1)) =
      (∑ j : Fin k, (n j - 1)) + (r : ℚ) * (k : ℚ) + (k : ℚ) * ((k : ℚ) - 1) / 2 := by
  have hsum_j : (∑ j : Fin k, (j.val : ℚ)) = (k : ℚ) * ((k : ℚ) - 1) / 2 := by
    clear n
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      push_cast
      ring
  have hsplit :
      (∑ j : Fin k, (n j + (k : ℚ) - ((j.val : ℚ) + 1) + (r : ℚ) - 1)) =
      (∑ j : Fin k, (n j - 1)) + (∑ _ : Fin k, ((k : ℚ) - 1 + (r : ℚ))) -
      (∑ j : Fin k, (j.val : ℚ)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hsplit, hsum_j]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-! ## Section 6: Connected-Support Bound at the First Open Frontier (Theorem 13) -/

/-- Theorem 13 (Active-Vertex Arithmetic Bound at `m = 16, k = 5`): Proves the
arithmetic inequality `c + (15 - c) * sqrt 15 ≤ 21 = D` for `c ∈ [13, 15]`,
which rules out `v ≥ 20` at `r = 6, m = 16, k = 5` via `v = r + 1 + c`. -/
theorem connectedSixteen (c : ℕ) (hc : 13 ≤ c) (hc' : c ≤ 15) :
    (c : ℝ) + (15 - c : ℕ) * Real.sqrt 15 ≤ 21 := by
  have rt : Real.sqrt 15 ≤ 4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have a := mul_le_mul_of_nonneg_left rt (Nat.cast_nonneg (15 - c) : (0 : ℝ) ≤ (15 - c : ℕ))
  rw [Nat.cast_sub hc'] at a ⊢
  push_cast at a ⊢
  have cmin : (13 : ℝ) ≤ c := by exact_mod_cast hc
  linarith

/-! ## Section 7: Foundation & Axiom Audit -/

#print axioms blockVariance
#print axioms oneSidedSpectrum
#print axioms sqrtBranchAttained
#print axioms floorBranchAttained
#print axioms thresholdPolynomial
#print axioms roundingIdentity
#print axioms allDimVertexThreshold
#print axioms descend_upper
#print axioms distanceTwoSigns
#print axioms chordlessC4Positive
#print axioms distanceTwoCancellation
#print axioms diamondObstruction
#print axioms shiftMoments
#print axioms wedgePolynomial
#print axioms smallFamilyArithmetic
#print axioms firstRankFiveCells
#print axioms conferencePSD
#print axioms conferencePSDIntervals
#print axioms classBlowupSlack
#print axioms conferenceOrder2kComparison
#print axioms starSlack
#print axioms starFacetIdentity
#print axioms splitGraphEquality
#print axioms nonconstantLeadingEquality
#print axioms connectedSixteen

end AlanLewPhase2
