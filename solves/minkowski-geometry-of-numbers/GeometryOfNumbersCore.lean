import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic

/-!
# Geometry of numbers

Lattice points are stated in ambient coordinates. Determinants measure covolume,
and the bounds use squared Euclidean length even on the coordinate function space.
-/

set_option relaxedAutoImplicit false

namespace GeometryOfNumbersCore

open Module MeasureTheory Set
open scoped Pointwise BigOperators

noncomputable section

variable {n : ℕ}

/-! ## Blichfeldt's principle and Minkowski's convex body theorem -/

private instance latticeCountable {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : Basis (Fin n) ℝ E) : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
  Countable.of_equiv (Fin n → ℤ) (b.restrictScalars ℤ).equivFun.symm.toEquiv

/-- A set larger than a fundamental domain has overlapping distinct lattice translates. -/
theorem blichfeldt_lattice (b : Basis (Fin n) ℝ (Fin n → ℝ)) {S : Set (Fin n → ℝ)}
    (hm : NullMeasurableSet S volume) (h : ENNReal.ofReal |(Matrix.of b).det| < volume S) :
    ∃ x y : (Submodule.span ℤ (range b)).toAddSubgroup,
      x ≠ y ∧ ¬Disjoint (x +ᵥ S) (y +ᵥ S) :=
  exists_pair_mem_lattice_not_disjoint_vadd (ZSpan.isAddFundamentalDomain' b volume) hm
    (by simpa using h)

/-- A symmetric convex set above the critical volume contains a nonzero lattice point. -/
theorem minkowski_convex_body_strict (b : Basis (Fin n) ℝ (Fin n → ℝ)) {S : Set (Fin n → ℝ)}
    (hs : ∀ x ∈ S, -x ∈ S) (hc : Convex ℝ S)
    (h : ENNReal.ofReal |(Matrix.of b).det| * 2 ^ n < volume S) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧ v ∈ S := by
  obtain ⟨v, hv, hS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc (by simpa using h)
  exact ⟨v, v.property, fun e => hv (Subtype.ext e), hS⟩

/-- Compactness allows equality at the critical volume in positive dimension. -/
theorem minkowski_convex_body_compact [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ))
    {S : Set (Fin n → ℝ)} (hs : ∀ x ∈ S, -x ∈ S) (hc : Convex ℝ S) (hk : IsCompact S)
    (h : ENNReal.ofReal |(Matrix.of b).det| * 2 ^ n ≤ volume S) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧ v ∈ S := by
  obtain ⟨v, hv, hS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hk (by simpa using h)
  exact ⟨v, v.property, fun e => hv (Subtype.ext e), hS⟩

/-- The coordinate unit lattice has determinant one. -/
theorem zn_det (n : ℕ) : (Matrix.of (Pi.basisFun ℝ (Fin n))).det = 1 := by
  have h : Matrix.of (Pi.basisFun ℝ (Fin n)) = 1 := by
    ext i j
    simp [Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_one]

private theorem intPoint {S : Set (Fin n → ℝ)}
    (h : ∃ v ∈ Submodule.span ℤ (range (Pi.basisFun ℝ (Fin n))), v ≠ 0 ∧ v ∈ S) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ S := by
  obtain ⟨v, hv, h0, hS⟩ := h
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = v i :=
    ((Pi.basisFun ℝ (Fin n)).mem_span_iff_repr_mem ℤ v).mp hv i
  choose z hz using hi
  refine ⟨z, ?_, (funext hz).symm ▸ hS⟩
  intro e
  exact h0 (funext fun i => by simpa [e] using (hz i).symm)

/-- Strict convex body theorem for integer coordinates. -/
theorem minkowski_convex_body_int_strict {S : Set (Fin n → ℝ)} (hs : ∀ x ∈ S, -x ∈ S)
    (hc : Convex ℝ S) (h : (2 : ENNReal) ^ n < volume S) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ S :=
  intPoint (minkowski_convex_body_strict _ hs hc (by simpa [zn_det] using h))

/-- Compact convex body theorem for integer coordinates. -/
theorem minkowski_convex_body_int_compact [NeZero n] {S : Set (Fin n → ℝ)}
    (hs : ∀ x ∈ S, -x ∈ S) (hc : Convex ℝ S) (hk : IsCompact S)
    (h : (2 : ENNReal) ^ n ≤ volume S) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (fun i => (z i : ℝ)) ∈ S :=
  intPoint (minkowski_convex_body_compact _ hs hc hk (by simpa [zn_det] using h))

private theorem euclideanCovolume (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    volume (ZSpan.fundamentalDomain b) =
      ENNReal.ofReal |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [ZSpan.measure_fundamentalDomain b volume e]
  suffices volume (ZSpan.fundamentalDomain e) = 1 by rw [this, mul_one]
  rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
    (ZSpan.fundamentalDomain_measurableSet e).nullMeasurableSet]
  change volume (ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin n))) = 1
  simp [zn_det]

/-- Compact convex body theorem in Euclidean coordinates relative to an orthonormal frame. -/
theorem minkowski_convex_body_euclidean_compact [NeZero n]
    (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {S : Set (EuclideanSpace ℝ (Fin n))}
    (hs : ∀ x ∈ S, -x ∈ S) (hc : Convex ℝ S) (hk : IsCompact S)
    (h : ENNReal.ofReal |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| * 2 ^ n ≤ volume S) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧ v ∈ S := by
  obtain ⟨v, hv, hS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs hc hk (by simpa [euclideanCovolume] using h)
  exact ⟨v, v.property, fun e => hv (Subtype.ext e), hS⟩

/-! ## Boxes, balls, and bounds on shortest vectors -/

private theorem boxProduct (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (∏ i, ENNReal.ofReal (c i - -c i)) = ENNReal.ofReal (∏ i, c i) * 2 ^ n := by
  simp_rw [show ∀ i, c i - -c i = c i * 2 by intro i; ring]
  simp [ENNReal.ofReal_mul (hc _), Finset.prod_mul_distrib,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => hc i)]

private theorem closedBoxPoint [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ))
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) (h : |(Matrix.of b).det| ≤ ∏ i, c i) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧ ∀ i, |v i| ≤ c i := by
  let S := univ.pi fun i => Icc (-c i) (c i)
  have mem (x : Fin n → ℝ) : x ∈ S ↔ ∀ i, |x i| ≤ c i := by
    simp only [S, mem_univ_pi, mem_Icc, abs_le]
  obtain ⟨v, hv, h0, hS⟩ := minkowski_convex_body_compact b (S := S)
    (fun x hx => (mem _).mpr (by simpa using (mem x).mp hx))
    (convex_pi fun _ _ => convex_Icc ..) (isCompact_univ_pi fun _ => isCompact_Icc) (by
      simp only [S, volume_pi, Measure.pi_pi, Real.volume_Icc, boxProduct c hc]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) (by positivity))
  exact ⟨v, hv, h0, (mem v).mp hS⟩

/-- The closed cube of this half-side has exactly the critical volume. -/
theorem minkowski_cube_bound [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧
      ∀ i, |v i| ≤ |(Matrix.of b).det| ^ (1 / (n : ℝ)) := by
  apply closedBoxPoint b _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp [Real.rpow_inv_natCast_pow (abs_nonneg _) (NeZero.ne n)]

private theorem sq_rootPower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (x ^ (1 / (n : ℝ))) ^ 2 = x ^ (2 / (n : ℝ)) := by
  rw [← Real.rpow_mul_natCast hx]
  congr 1
  push_cast
  ring

/-- A single cube witness satisfies both the squared and unsquared Euclidean bounds. -/
theorem minkowski_euclidean_sq_bound [NeZero n] (b : Basis (Fin n) ℝ (Fin n → ℝ)) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧
      (∑ i, (v i) ^ 2) ≤ (n : ℝ) * |(Matrix.of b).det| ^ (2 / (n : ℝ)) ∧
      Real.sqrt (∑ i, (v i) ^ 2) ≤ Real.sqrt n * |(Matrix.of b).det| ^ (1 / (n : ℝ)) := by
  obtain ⟨v, hv, h0, h⟩ := minkowski_cube_bound b
  let r := |(Matrix.of b).det| ^ (1 / (n : ℝ))
  have hr : 0 ≤ r := Real.rpow_nonneg (abs_nonneg _) _
  have hs : (∑ i, (v i) ^ 2) ≤ n * r ^ 2 := calc
    _ ≤ ∑ _ : Fin n, r ^ 2 := Finset.sum_le_sum fun i _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp
  refine ⟨v, hv, h0, ?_, ?_⟩
  · simpa only [r, sq_rootPower (abs_nonneg _)] using hs
  · simpa only [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hr] using Real.sqrt_le_sqrt hs

/-- Volume of the Euclidean unit ball in dimension `n`. -/
def unitBallVolume (n : ℕ) : ℝ := Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)

/-- The unit ball volume is positive, also in dimension zero. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n :=
  div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))

/-- The critical closed Euclidean ball gives both forms of the Hermite ball bound. -/
theorem minkowski_ball_bound [NeZero n] (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧
      ‖v‖ ≤ 2 * (|(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| / unitBallVolume n) ^
        (1 / (n : ℝ)) ∧
      ‖v‖ ^ 2 ≤ (4 / unitBallVolume n ^ (2 / (n : ℝ))) *
        |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b| ^ (2 / (n : ℝ)) := by
  let D := |(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b|
  let w := unitBallVolume n
  let r := 2 * (D / w) ^ (1 / (n : ℝ))
  have hD : 0 ≤ D := abs_nonneg _
  have hw : 0 < w := unitBallVolume_pos n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hvol : r ^ n * w = D * 2 ^ n := by
    dsimp only [r]
    rw [mul_pow, one_div,
      Real.rpow_inv_natCast_pow (by positivity) (NeZero.ne n)]
    field_simp
  obtain ⟨v, hv, h0, h⟩ := minkowski_convex_body_euclidean_compact b
    (S := Metric.closedBall 0 r) (fun x hx => by simpa using hx) (convex_closedBall ..)
    (isCompact_closedBall ..) (by
      rw [EuclideanSpace.volume_closedBall, Fintype.card_fin]
      change ENNReal.ofReal D * 2 ^ n ≤ ENNReal.ofReal r ^ n * ENNReal.ofReal w
      rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr _), hvol,
        ENNReal.ofReal_mul hD, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num)
  have hn : ‖v‖ ≤ r := by simpa using h
  refine ⟨v, hv, h0, hn, (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq ?_⟩
  change (2 * (D / w) ^ (1 / (n : ℝ))) ^ 2 = 4 / w ^ (2 / (n : ℝ)) * D ^ (2 / (n : ℝ))
  rw [mul_pow, sq_rootPower (div_nonneg hD hw.le), Real.div_rpow hD hw.le]
  ring

/-! ### Exact witnesses in the unit, hexagonal, and checkerboard lattices -/

private theorem nonzero_coordinate {R : Type*} [Zero R] {z : Fin n → R} (hz : z ≠ 0) :
    ∃ i, z i ≠ 0 := by
  by_contra! h
  exact hz (funext h)

/-- Every nonzero integer vector has squared Euclidean length at least one. -/
theorem zn_shortest_lower [NeZero n] (z : Fin n → ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ ∑ i, (z i : ℝ) ^ 2 := by
  obtain ⟨i, hi⟩ := nonzero_coordinate hz
  have h : (1 : ℤ) ≤ z i ^ 2 := (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs hi)
  exact (show (1 : ℝ) ≤ (z i : ℝ) ^ 2 by exact_mod_cast h).trans
    (Finset.single_le_sum (fun j _ => sq_nonneg (z j : ℝ)) (Finset.mem_univ i))

/-- The first coordinate vector attains the unit lattice minimum. -/
theorem zn_shortest_witness (n : ℕ) [NeZero n] :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∑ i, (z i : ℝ) ^ 2) = 1 := by
  refine ⟨Pi.single (0 : Fin n) 1, ?_, ?_⟩
  · intro e
    simpa using congrFun e 0
  · simp [Pi.single_apply]

private theorem image_sq_pos (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (z : Fin n → ℤ) (hz : z ≠ 0) :
    0 < ∑ i, (A.mulVec (fun j => (z j : ℝ)) i) ^ 2 := by
  have h : A.mulVec (fun j => (z j : ℝ)) ≠ 0 := by
    intro e
    have he := Matrix.mulVec_injective_of_det_ne_zero hA (e.trans A.mulVec_zero.symm)
    exact hz (funext fun i => by
      have hi : (z i : ℝ) = 0 := congrFun he i
      exact_mod_cast hi)
  obtain ⟨i, hi⟩ := nonzero_coordinate h
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (fun j _ => sq_nonneg (A.mulVec (fun k => (z k : ℝ)) j))
      (Finset.mem_univ i))

/-- Columns of a unit-side hexagonal lattice basis. -/
def a2Matrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1 / 2; 0, Real.sqrt 3 / 2]

/-- The hexagonal fundamental parallelogram has area √3 / 2. -/
theorem a2_det : |a2Matrix.det| = Real.sqrt 3 / 2 := by
  simp [a2Matrix, Matrix.det_fin_two]
  positivity

private theorem a2_length (z : Fin 2 → ℤ) :
    (∑ i, (a2Matrix.mulVec (fun j => (z j : ℝ)) i) ^ 2) =
      ((z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 : ℤ) : ℝ) := by
  simp [a2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination ((z 1 : ℝ) ^ 2 / 4) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- The positive integral hexagonal norm form has minimum at least one. -/
theorem a2_shortest_lower (z : Fin 2 → ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ ∑ i, (a2Matrix.mulVec (fun j => (z j : ℝ)) i) ^ 2 := by
  have hd : 0 < |a2Matrix.det| := by rw [a2_det]; positivity
  have h := image_sq_pos _ (abs_pos.mp hd) z hz
  rw [a2_length] at h ⊢
  have hp : (0 : ℤ) < z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by exact_mod_cast h
  exact_mod_cast Int.add_one_le_iff.mpr hp

/-- The first hexagonal basis vector has squared length one. -/
theorem a2_shortest_witness :
    (∑ i, (a2Matrix.mulVec (fun j => ((![1, 0] : Fin 2 → ℤ) j : ℝ)) i) ^ 2) = 1 := by
  rw [a2_length]
  norm_num

/-- Hermite ratio of the hexagonal lattice. -/
theorem a2_hermite_ratio : 1 / |a2Matrix.det| = 2 / Real.sqrt 3 := by
  rw [a2_det]
  ring

/-- A basis matrix for the four-dimensional even-coordinate-sum lattice. -/
def d4Matrix : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 2]

/-- The checkerboard fundamental parallelepiped has volume two. -/
theorem d4_det : |d4Matrix.det| = 2 := by
  have ht : d4Matrix.IsLowerTriangular := by
    intro i j h
    change i < j at h
    fin_cases i <;> fin_cases j <;> norm_num [d4Matrix] at *
  rw [Matrix.det_of_isLowerTriangular _ ht]
  norm_num [d4Matrix, Fin.prod_univ_succ]

-- Each diagonal coefficient and each mixed coefficient of the squared norm is even.
private theorem d4_length (z : Fin 4 → ℤ) :
    (∑ i, (d4Matrix.mulVec (fun j => (z j : ℝ)) i) ^ 2) =
      2 * ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 2 * z 3 ^ 2 +
        z 0 * z 1 + z 1 * z 2 + 2 * z 2 * z 3 : ℤ) : ℝ) := by
  simp [d4Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- The checkerboard squared norm is a positive even integer away from the origin. -/
theorem d4_shortest_lower (z : Fin 4 → ℤ) (hz : z ≠ 0) :
    (2 : ℝ) ≤ ∑ i, (d4Matrix.mulVec (fun j => (z j : ℝ)) i) ^ 2 := by
  have hd : 0 < |d4Matrix.det| := by rw [d4_det]; norm_num
  have h := image_sq_pos _ (abs_pos.mp hd) z hz
  rw [d4_length] at h ⊢
  generalize (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + 2 * z 3 ^ 2 +
    z 0 * z 1 + z 1 * z 2 + 2 * z 2 * z 3) = k at *
  have hk : (0 : ℝ) < k := by linarith
  have hp : (0 : ℤ) < k := by exact_mod_cast hk
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.mpr hp
  linarith

/-- The first checkerboard basis vector has squared length two. -/
theorem d4_shortest_witness :
    (∑ i, (d4Matrix.mulVec (fun j => ((![1, 0, 0, 0] : Fin 4 → ℤ) j : ℝ)) i) ^ 2) = 2 := by
  rw [d4_length]
  norm_num

/-- Hermite ratio of the four-dimensional checkerboard lattice. -/
theorem d4_hermite_ratio : 2 / |d4Matrix.det| ^ (1 / 2 : ℝ) = Real.sqrt 2 := by
  rw [d4_det, ← Real.sqrt_eq_rpow, div_eq_iff (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ## Linear forms and simultaneous rational approximation -/

private theorem openBoxPoint (b : Basis (Fin n) ℝ (Fin n → ℝ)) (c : Fin n → ℝ)
    (hc : ∀ i, 0 < c i) (h : |(Matrix.of b).det| < ∏ i, c i) :
    ∃ v ∈ Submodule.span ℤ (range b), v ≠ 0 ∧ ∀ i, |v i| < c i := by
  let S := univ.pi fun i => Ioo (-c i) (c i)
  have mem (x : Fin n → ℝ) : x ∈ S ↔ ∀ i, |x i| < c i := by
    simp only [S, mem_univ_pi, mem_Ioo, abs_lt]
  obtain ⟨v, hv, h0, hS⟩ := minkowski_convex_body_strict b (S := S)
    (fun x hx => (mem _).mpr (by simpa using (mem x).mp hx))
    (convex_pi fun _ _ => convex_Ioo ..) (by
      simp only [S, volume_pi, Measure.pi_pi, Real.volume_Ioo, boxProduct c (fun i => (hc i).le)]
      exact (ENNReal.mul_lt_mul_iff_left (by positivity) (by finiteness)).2
        ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).2 h))
  exact ⟨v, hv, h0, (mem v).mp hS⟩

private theorem columnBasis (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0) :
    ∃ b : Basis (Fin n) ℝ (Fin n → ℝ), ⇑b = A.col ∧ (Matrix.of b).det = A.det := by
  classical
  let b := basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_cols_of_det_ne_zero hA)
  have hb : ⇑b = A.col := coe_basisOfPiSpaceOfLinearIndependent _
  refine ⟨b, hb, ?_⟩
  rw [hb]
  exact Matrix.det_transpose A

private theorem columnCoefficients (A : Matrix (Fin n) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ∈ Submodule.span ℤ (range A.col)) (h0 : v ≠ 0) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, (∑ j, A i j * (z j : ℝ)) = v i := by
  obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv
  refine ⟨z, ?_, fun i => ?_⟩
  · intro e
    exact h0 (by simpa [e] using hz.symm)
  · simpa [Finset.sum_apply, Matrix.col, zsmul_eq_mul, mul_comm] using congrFun hz i

/-- Minkowski's theorem for strict simultaneous bounds on the rows of a nonsingular matrix. -/
theorem minkowski_linear_forms_strict (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (h : |A.det| < ∏ i, c i) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |∑ j, A i j * (x j : ℝ)| < c i := by
  obtain ⟨b, hb, hd⟩ := columnBasis A hA
  obtain ⟨v, hv, h0, hbox⟩ := openBoxPoint b c hc (hd.symm ▸ h)
  obtain ⟨z, hz, he⟩ := columnCoefficients A (hb ▸ hv) h0
  exact ⟨z, hz, fun i => (he i).symm ▸ hbox i⟩

/-- At the determinant threshold the closed coordinate box still has an integer witness. -/
theorem minkowski_linear_forms_le [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) (h : |A.det| ≤ ∏ i, c i) :
    ∃ x : Fin n → ℤ, x ≠ 0 ∧ ∀ i, |∑ j, A i j * (x j : ℝ)| ≤ c i := by
  obtain ⟨b, hb, hd⟩ := columnBasis A hA
  obtain ⟨v, hv, h0, hbox⟩ := closedBoxPoint b c (fun i => (hc i).le) (hd.symm ▸ h)
  obtain ⟨z, hz, he⟩ := columnCoefficients A (hb ▸ hv) h0
  exact ⟨z, hz, fun i => (he i).symm ▸ hbox i⟩

-- Put the denominator first. The remaining rows subtract its multiples of α
-- from the integer numerators, so the lower-right block is the identity.
private def dirichletMatrix {d : ℕ} (α : Fin d → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0)
    (fun i => Fin.cons (-α i) ((1 : Matrix (Fin d) (Fin d) ℝ) i)))

private theorem dirichletMatrix_det {d : ℕ} (α : Fin d → ℝ) : (dirichletMatrix α).det = 1 := by
  have h : (dirichletMatrix α).submatrix Fin.succ Fin.succ = 1 := by ext; rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [dirichletMatrix, Fin.succAbove_zero]
  exact congrArg Matrix.det h |>.trans Matrix.det_one

/-- Simultaneous Dirichlet approximation with a real upper bound on the positive denominator. -/
theorem simultaneous_dirichlet_approximation {d : ℕ} [NeZero d] (α : Fin d → ℝ)
    (Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ (q : ℤ) (p : Fin d → ℤ), 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
      ∀ i, |(q : ℝ) * α i - (p i : ℝ)| ≤ Q ^ (-(1 : ℝ) / (d : ℝ)) := by
  rcases hQ.eq_or_lt with rfl | hQ
  · refine ⟨1, fun i => round (α i), le_rfl, by norm_num, fun i => ?_⟩
    simpa using (abs_sub_round (α i)).trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hQ0 : 0 < Q := by linarith
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  let r := Q ^ (-(1 : ℝ) / (d : ℝ))
  have hr : 0 < r := Real.rpow_pos_of_pos hQ0 _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hQ (div_neg_of_neg_of_pos (by norm_num) hd)
  let c : Fin (d + 1) → ℝ := Fin.cons Q (fun _ => r)
  have hc : ∀ i, 0 < c i := Fin.cases hQ0 (fun _ => hr)
  have hprod : (∏ i, c i) = 1 := by
    simp only [c, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show r = (Q ^ (1 / (d : ℝ)))⁻¹ by rw [← Real.rpow_neg hQ0.le, ← neg_div],
      inv_pow, one_div, Real.rpow_inv_natCast_pow hQ0.le (NeZero.ne d), mul_inv_cancel₀ hQ0.ne']
  obtain ⟨x, hx, h⟩ := minkowski_linear_forms_le (dirichletMatrix α)
    (by rw [dirichletMatrix_det]; norm_num) c hc (by rw [dirichletMatrix_det, hprod]; norm_num)
  have hden : |(x 0 : ℝ)| ≤ Q := by
    simpa [dirichletMatrix, c, Fin.sum_univ_succ] using h 0
  have herr (i : Fin d) : |(x 0 : ℝ) * α i - (x i.succ : ℝ)| ≤ r := by
    rw [abs_sub_comm]
    simpa [dirichletMatrix, c, Fin.sum_univ_succ, Matrix.one_apply, sub_eq_add_neg,
      add_comm, mul_comm] using h i.succ
  have hne : x 0 ≠ 0 := by
    intro e
    apply hx
    funext j
    refine Fin.cases e (fun i => ?_) j
    have hi : |(x i.succ : ℝ)| < 1 := by simpa [e] using (herr i).trans_lt hr1
    exact Int.abs_lt_one_iff.mp (by exact_mod_cast hi)
  rcases lt_or_gt_of_ne hne with hn | hp
  · refine ⟨-x 0, fun i => -x i.succ, by omega, ?_, fun i => ?_⟩
    · simpa [abs_of_neg (show (x 0 : ℝ) < 0 by exact_mod_cast hn)] using hden
    · rw [Int.cast_neg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
      exact herr i
  · exact ⟨x 0, fun i => x i.succ, by omega, (le_abs_self _).trans hden, herr⟩

/-- One-dimensional Dirichlet approximation with error at most the reciprocal of `Q`. -/
theorem dirichlet_1d_approximation (α Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ q p : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ |(q : ℝ) * α - (p : ℝ)| ≤ 1 / Q := by
  obtain ⟨q, p, hq, hQ', h⟩ := simultaneous_dirichlet_approximation (d := 1) (fun _ => α) Q hQ
  exact ⟨q, p 0, hq, hQ', by simpa [one_div, Real.rpow_neg_one] using h 0⟩

end
end GeometryOfNumbersCore
