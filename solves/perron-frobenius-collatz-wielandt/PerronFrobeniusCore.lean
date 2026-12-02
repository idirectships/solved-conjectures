import Mathlib

/-! # Perron–Frobenius theory for strictly positive real matrices

The existence proof maximizes the lower Collatz–Wielandt quotient on the
image of the simplex (Wielandt 1950; Collatz 1942). Strict positivity turns
any nonzero slack vector into a strict improvement in every coordinate.

Scope: Perron's theorem for entrywise-positive real matrices only.
Irreducible/nonnegative (Frobenius) extensions and algebraic simplicity
(characteristic-polynomial root multiplicity 1) are not covered; "simple"
below refers to geometric simplicity (`finrank ker (A - ρ • I) = 1`).
-/

noncomputable section

open Matrix
open scoped BigOperators

namespace PerronFrobenius

variable {n : ℕ}

/-- Strict positivity in every matrix entry. -/
def IsEntrywisePos (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, 0 < A i j

/-- The lower Collatz–Wielandt quotient. -/
def cwMin [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => (A *ᵥ x) i / x i

/-- The upper Collatz–Wielandt quotient. -/
def cwMax [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => (A *ᵥ x) i / x i

def rowSum (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ := ∑ j, A i j

variable {A B : Matrix (Fin n) (Fin n) ℝ} {x y v w : Fin n → ℝ} {a b r : ℝ}

theorem cwMin_le [NeZero n] (i : Fin n) : cwMin A x ≤ (A *ᵥ x) i / x i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem le_cwMax [NeZero n] (i : Fin n) : (A *ᵥ x) i / x i ≤ cwMax A x :=
  Finset.le_sup' (fun i => (A *ᵥ x) i / x i) (Finset.mem_univ i)

theorem cwMin_mul_le [NeZero n] (hx : ∀ i, 0 < x i) (i : Fin n) :
    cwMin A x * x i ≤ (A *ᵥ x) i :=
  (le_div_iff₀ (hx i)).mp (cwMin_le i)

theorem le_cwMax_mul [NeZero n] (hx : ∀ i, 0 < x i) (i : Fin n) :
    (A *ᵥ x) i ≤ cwMax A x * x i :=
  (div_le_iff₀ (hx i)).mp (le_cwMax i)

theorem le_cwMin [NeZero n] (h : ∀ i, a ≤ (A *ᵥ x) i / x i) : a ≤ cwMin A x :=
  Finset.le_inf' _ _ fun i _ => h i

theorem cwMax_le [NeZero n] (h : ∀ i, (A *ᵥ x) i / x i ≤ a) : cwMax A x ≤ a :=
  Finset.sup'_le _ _ fun i _ => h i

private theorem lt_cwMin [NeZero n] (h : ∀ i, a < (A *ᵥ x) i / x i) : a < cwMin A x :=
  (Finset.lt_inf'_iff _).2 fun i _ => h i

private theorem ne_zero_of_pos [NeZero n] (hx : ∀ i, 0 < x i) : x ≠ 0 :=
  fun h => (hx 0).ne' (congrFun h 0)

theorem mulVec_pos_of_nonneg (hA : IsEntrywisePos A) (hv : ∀ i, 0 ≤ v i) (hne : v ≠ 0)
    (i : Fin n) : 0 < (A *ᵥ v) i := by
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  exact (mul_pos (hA i j) ((hv j).lt_of_ne' hj)).trans_le
    (Finset.single_le_sum (f := fun k => A i k * v k)
      (fun k _ => mul_nonneg (hA i k).le (hv k)) (Finset.mem_univ j))

private theorem mulVec_mono_vec (hA : IsEntrywisePos A) (h : ∀ j, x j ≤ y j) (i : Fin n) :
    (A *ᵥ x) i ≤ (A *ᵥ y) i :=
  show ∑ j, A i j * x j ≤ ∑ j, A i j * y j from
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hA i j).le

/-- A positive subeigenvector and a positive supereigenvector compare their scalars. -/
private theorem compare_scalars [NeZero n] (hA : IsEntrywisePos A)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (ha : ∀ i, a * x i ≤ (A *ᵥ x) i) (hb : ∀ i, (A *ᵥ y) i ≤ b * y i) : a ≤ b := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => x i / y i)
    Finset.univ_nonempty
  let t := x k / y k
  have ht : 0 < t := div_pos (hx k) (hy k)
  have he : t * y k = x k := div_mul_cancel₀ _ (hy k).ne'
  have hxy (j : Fin n) : x j ≤ (t • y) j :=
    (div_le_iff₀ (hy j)).mp (hk j (Finset.mem_univ j))
  apply le_of_mul_le_mul_right _ (hx k)
  calc
    a * x k ≤ (A *ᵥ x) k := ha k
    _ ≤ (A *ᵥ (t • y)) k := mulVec_mono_vec hA hxy k
    _ = t * (A *ᵥ y) k := congrFun (mulVec_smul A t y) k
    _ ≤ t * (b * y k) := mul_le_mul_of_nonneg_left (hb k) ht.le
    _ = b * x k := by rw [mul_left_comm, he]

theorem collatz_wielandt [NeZero n] (hA : IsEntrywisePos A) (hv : ∀ i, 0 < v i)
    (he : A *ᵥ v = r • v) (hx : ∀ i, 0 < x i) : cwMin A x ≤ r ∧ r ≤ cwMax A x :=
  ⟨compare_scalars hA hx hv (cwMin_mul_le hx) (fun i => (congrFun he i).le),
   compare_scalars hA hv hx (fun i => (congrFun he i).ge) (le_cwMax_mul hx)⟩

theorem nonneg_eigenpair_pos [NeZero n] (hA : IsEntrywisePos A) (hv : ∀ i, 0 ≤ v i)
    (hne : v ≠ 0) (he : A *ᵥ v = r • v) : 0 < r ∧ ∀ i, 0 < v i := by
  have hp (i : Fin n) : 0 < r * v i := by
    exact (mulVec_pos_of_nonneg hA hv hne i).trans_eq (congrFun he i)
  have hr := pos_of_mul_pos_left (hp 0) (hv 0)
  exact ⟨hr, fun i => pos_of_mul_pos_right (hp i) hr.le⟩

theorem rowSum_sandwich [NeZero n] (hA : IsEntrywisePos A) (hv : ∀ i, 0 ≤ v i)
    (hne : v ≠ 0) (he : A *ᵥ v = r • v) :
    Finset.univ.inf' Finset.univ_nonempty (rowSum A) ≤ r ∧
      r ≤ Finset.univ.sup' Finset.univ_nonempty (rowSum A) := by
  have hp := (nonneg_eigenpair_pos hA hv hne he).2
  simpa [cwMin, cwMax, Matrix.mulVec, dotProduct, rowSum] using
    (collatz_wielandt hA hp he (x := fun _ => 1) (fun _ => zero_lt_one))

/-- The probability simplex in coordinate space. -/
def simplex (n : ℕ) : Set (Fin n → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}

theorem isCompact_simplex (n : ℕ) : IsCompact (simplex n) := by
  have hc : IsCompact (Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · change IsClosed ({y : Fin n → ℝ | ∀ i, 0 ≤ y i} ∩ {y | ∑ i, y i = 1})
    apply IsClosed.inter
    · have h : {y : Fin n → ℝ | ∀ i, 0 ≤ y i} = ⋂ i, {y | 0 ≤ y i} := by
        ext y
        simp
      rw [h]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro y hy i _
    exact ⟨hy.1 i, hy.2 ▸ Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)⟩

theorem simplex_nonempty (n : ℕ) [NeZero n] : (simplex n).Nonempty := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs <;> norm_num
  · simp

/-- The unnormalized image of the simplex under the matrix. -/
def imageSimplex (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  (fun y => A *ᵥ y) '' simplex n

theorem isCompact_imageSimplex (A : Matrix (Fin n) (Fin n) ℝ) : IsCompact (imageSimplex A) :=
  (isCompact_simplex n).image (continuous_const.matrix_mulVec continuous_id)

theorem imageSimplex_nonempty [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    (imageSimplex A).Nonempty := (simplex_nonempty n).image _

theorem imageSimplex_pos (hA : IsEntrywisePos A) (hx : x ∈ imageSimplex A) :
    ∀ i, 0 < x i := by
  obtain ⟨y, hy, rfl⟩ := hx
  apply mulVec_pos_of_nonneg hA hy.1
  intro he
  have hs := hy.2
  simp [he] at hs

theorem continuousOn_cwMin [NeZero n] (hA : IsEntrywisePos A) :
    ContinuousOn (cwMin A) (imageSimplex A) := by
  apply ContinuousOn.finset_inf'_apply (f := fun i (x : Fin n → ℝ) => (A *ᵥ x) i / x i)
  intro i _
  exact (((continuous_apply i).comp
    (continuous_const.matrix_mulVec (continuous_id : Continuous (id : (Fin n → ℝ) → Fin n → ℝ)))).continuousOn).div
    (continuous_apply i).continuousOn
    (fun x hx => (imageSimplex_pos hA hx i).ne')

/-- Applying a positive matrix to a nonzero slack makes every inequality strict. -/
private theorem improve (hA : IsEntrywisePos A) (h : ∀ i, r * v i ≤ (A *ᵥ v) i)
    (hne : A *ᵥ v ≠ r • v) (i : Fin n) :
    r * (A *ᵥ v) i < (A *ᵥ (A *ᵥ v)) i := by
  have hp := mulVec_pos_of_nonneg hA (v := A *ᵥ v - r • v)
    (fun j => sub_nonneg.mpr (h j)) (sub_ne_zero.mpr hne) i
  rw [mulVec_sub, mulVec_smul] at hp
  exact sub_pos.mp hp

theorem exists_perron_eigenpair [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsEntrywisePos A) :
    ∃ r : ℝ, 0 < r ∧ ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ A *ᵥ v = r • v := by
  obtain ⟨v, hv, hmax⟩ := (isCompact_imageSimplex A).exists_isMaxOn
    (imageSimplex_nonempty A) (continuousOn_cwMin hA)
  have hvp := imageSimplex_pos hA hv
  have hAv := mulVec_pos_of_nonneg hA (fun i => (hvp i).le) (ne_zero_of_pos hvp)
  let r := cwMin A v
  refine ⟨r, lt_cwMin (fun i => div_pos (hAv i) (hvp i)), v, hvp, ?_⟩
  by_contra hne
  have hstrict := improve hA (r := r) (cwMin_mul_le hvp) hne
  let s := (∑ j, v j)⁻¹
  have hsum : 0 < ∑ j, v j := Finset.sum_pos (fun j _ => hvp j) Finset.univ_nonempty
  have hs : 0 < s := inv_pos.mpr hsum
  have hnorm : s • v ∈ simplex n := by
    refine ⟨fun i => (mul_pos hs (hvp i)).le, ?_⟩
    change ∑ i, s * v i = 1
    rw [← Finset.mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  let u := s • (A *ᵥ v)
  have hu : u ∈ imageSimplex A := ⟨s • v, hnorm, mulVec_smul A s v⟩
  apply (not_lt_of_ge (isMaxOn_iff.mp hmax u hu))
  apply lt_cwMin
  intro i
  apply (lt_div_iff₀ (mul_pos hs (hAv i))).mpr
  change r * (s * (A *ᵥ v) i) < (A *ᵥ (s • (A *ᵥ v))) i
  rw [mulVec_smul]
  change r * (s * (A *ᵥ v) i) < s * (A *ᵥ (A *ᵥ v)) i
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left (hstrict i) hs

/-- The Perron root of an entrywise-positive matrix: the unique eigenvalue
admitting a positive eigenvector (`perronRoot_eq_of_pos_eigenvector`). -/
def perronRoot [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsEntrywisePos A) : ℝ :=
  (exists_perron_eigenpair A hA).choose

/-- A chosen strictly positive eigenvector for `perronRoot A hA`.
Unnormalized; unique up to positive scalar multiplication (`nonneg_eigenpair_unique`). -/
def perronVec [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsEntrywisePos A) : Fin n → ℝ :=
  (exists_perron_eigenpair A hA).choose_spec.2.choose

theorem perronRoot_pos [NeZero n] (hA : IsEntrywisePos A) : 0 < perronRoot A hA :=
  (exists_perron_eigenpair A hA).choose_spec.1

theorem perronVec_pos [NeZero n] (hA : IsEntrywisePos A) : ∀ i, 0 < perronVec A hA i :=
  (exists_perron_eigenpair A hA).choose_spec.2.choose_spec.1

theorem mulVec_perronVec [NeZero n] (hA : IsEntrywisePos A) :
    A *ᵥ perronVec A hA = perronRoot A hA • perronVec A hA :=
  (exists_perron_eigenpair A hA).choose_spec.2.choose_spec.2

section Spectrum

variable {z : Fin n → ℂ} {μ : ℂ}

private theorem complexify_eigenpair (he : A *ᵥ v = r • v) :
    A.map Complex.ofReal *ᵥ (fun i => (v i : ℂ)) =
      (r : ℂ) • (fun i => (v i : ℂ)) := by
  funext i
  calc
    _ = ((A *ᵥ v) i : ℂ) := (Complex.ofRealHom.map_mulVec A v i).symm
    _ = (r : ℂ) * (v i : ℂ) := by rw [he]; exact Complex.ofReal_mul _ _

private theorem complexify_ne_zero (hw : w ≠ 0) : (fun i => (w i : ℂ)) ≠ 0 := by
  intro h
  apply hw
  funext i
  exact congrArg Complex.re (congrFun h i)

private theorem complex_row_bound (hA : IsEntrywisePos A)
    (he : A.map Complex.ofReal *ᵥ z = μ • z) (i : Fin n) :
    ‖μ‖ * ‖z i‖ ≤ (A *ᵥ (fun j => ‖z j‖)) i := by
  have hi : ∑ j, (A i j : ℂ) * z j = μ * z i := congrFun he i
  calc
    ‖μ‖ * ‖z i‖ = ‖∑ j, (A i j : ℂ) * z j‖ := by rw [hi, norm_mul]
    _ ≤ ∑ j, ‖(A i j : ℂ) * z j‖ := norm_sum_le _ _
    _ = ∑ j, A i j * ‖z j‖ := Finset.sum_congr rfl fun j _ => by
      rw [norm_mul, Complex.norm_of_nonneg (hA i j).le]

/-- At a maximizing coordinate the norm bound touches a multiple of the
positive vector. The multiple is strictly positive for every nonzero vector. -/
private theorem max_norm_ratio [NeZero n] (hv : ∀ i, 0 < v i) (hz : z ≠ 0) :
    ∃ (t : ℝ) (k : Fin n), 0 < t ∧ (∀ j, ‖z j‖ ≤ t * v j) ∧ ‖z k‖ = t * v k := by
  let f := fun i => ‖z i‖ / v i
  let t := Finset.univ.sup' Finset.univ_nonempty f
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  have hle (j : Fin n) : ‖z j‖ ≤ t * v j :=
    (div_le_iff₀ (hv j)).mp (Finset.le_sup' f (Finset.mem_univ j))
  obtain ⟨j, hj⟩ : ∃ j, z j ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  have ht := pos_of_mul_pos_left ((norm_pos_iff.mpr hj).trans_le (hle j)) (hv j).le
  exact ⟨t, k, ht, hle, ((eq_div_iff (hv k).ne').mp hk).symm⟩

/-- The only way a rotated complex row can attain its real upper bound is
for every coordinate to attain that bound on the real axis. -/
private theorem row_rigidity (hA : IsEntrywisePos A) (k : Fin n) {q : Fin n → ℂ}
    {d : Fin n → ℝ} (hle : ∀ j, ‖q j‖ ≤ d j)
    (he : ∑ j, A k j * (q j).re = ∑ j, A k j * d j) :
    ∀ j, q j = (d j : ℂ) := by
  have hterm (j : Fin n) : A k j * (q j).re ≤ A k j * d j :=
    mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hle j)) (hA k j).le
  intro j
  have hj := (Finset.sum_eq_sum_iff_of_le (fun i _ => hterm i)).mp he j (Finset.mem_univ j)
  have hre : (q j).re = d j := mul_left_cancel₀ (hA k j).ne' hj
  have hn : (q j).re = ‖q j‖ :=
    le_antisymm (Complex.re_le_norm _) ((hle j).trans_eq hre.symm)
  apply Complex.ext hre
  apply Complex.abs_re_eq_norm.mp
  rw [hn, abs_of_nonneg (norm_nonneg _)]

/-- Complex spectral bound and its complete equality case, for any positive eigenpair. -/
theorem complex_spectral_bound_and_rigidity [NeZero n] (hA : IsEntrywisePos A)
    (hr : 0 < r) (hv : ∀ i, 0 < v i) (hAv : A *ᵥ v = r • v) (hz : z ≠ 0)
    (he : A.map Complex.ofReal *ᵥ z = μ • z) :
    ‖μ‖ ≤ r ∧ (‖μ‖ = r → μ = (r : ℂ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ z = c • (fun i => (v i : ℂ))) := by
  obtain ⟨t, k, ht, hle, hk⟩ := max_norm_ratio hv hz
  have hzk : 0 < ‖z k‖ := hk.symm ▸ mul_pos ht (hv k)
  have hsum : ∑ j, A k j * (t * v j) = r * ‖z k‖ := calc
    _ = (A *ᵥ (t • v)) k := rfl
    _ = t * (r * v k) := by rw [mulVec_smul, hAv]; rfl
    _ = r * ‖z k‖ := by rw [hk, mul_left_comm]
  have hupper : ‖μ‖ * ‖z k‖ ≤ r * ‖z k‖ :=
    (complex_row_bound hA he k).trans <|
      (mulVec_mono_vec hA (y := t • v) hle k).trans_eq hsum
  refine ⟨le_of_mul_le_mul_right hupper hzk, ?_⟩
  intro hμ
  let S := μ * z k
  have hS : ‖S‖ = r * ‖z k‖ := by rw [show ‖S‖ = ‖μ‖ * ‖z k‖ from norm_mul _ _, hμ]
  have hSp : 0 < ‖S‖ := hS.symm ▸ mul_pos hr hzk
  have hSn : S ≠ 0 := norm_pos_iff.mp hSp
  let θ : ℂ := (‖S‖ : ℂ) / S
  have hθ : ‖θ‖ = 1 := by
    change ‖(‖S‖ : ℂ) / S‖ = 1
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self hSp.ne']
  have hθn : θ ≠ 0 := by
    intro h
    simp [h] at hθ
  have hrot : ∑ j, (A k j : ℂ) * (θ * z j) = (‖S‖ : ℂ) := calc
    _ = θ * ∑ j, (A k j : ℂ) * z j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = θ * S := congrArg (θ * ·) (congrFun he k)
    _ = (‖S‖ : ℂ) := div_mul_cancel₀ _ hSn
  have hreal : ∑ j, A k j * (θ * z j).re = ∑ j, A k j * (t * v j) := by
    rw [hsum, ← hS]
    simpa only [Complex.re_sum, Complex.re_ofReal_mul, Complex.ofReal_re] using
      congrArg Complex.re hrot
  have hq := row_rigidity hA k (q := fun j => θ * z j) (d := fun j => t * v j)
    (fun j => by rw [norm_mul, hθ, one_mul]; exact hle j) hreal
  let c : ℂ := θ⁻¹ * (t : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero hθn) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hform : z = c • (fun i => (v i : ℂ)) := by
    funext j
    change z j = (θ⁻¹ * (t : ℂ)) * (v j : ℂ)
    calc
      z j = θ⁻¹ * (θ * z j) := (inv_mul_cancel_left₀ hθn _).symm
      _ = _ := by rw [hq j, Complex.ofReal_mul, mul_assoc]
  refine ⟨?_, c, hc, hform⟩
  have hec := complexify_eigenpair hAv
  rw [hform, mulVec_smul, hec] at he
  have hk' := congrFun he k
  change c * ((r : ℂ) * (v k : ℂ)) = μ * (c * (v k : ℂ)) at hk'
  rw [mul_left_comm] at hk'
  exact mul_right_cancel₀ (mul_ne_zero hc (Complex.ofReal_ne_zero.mpr (hv k).ne')) hk'.symm

theorem complex_spectral_bound [NeZero n] (hA : IsEntrywisePos A) (hz : z ≠ 0)
    (he : A.map Complex.ofReal *ᵥ z = μ • z) : ‖μ‖ ≤ perronRoot A hA :=
  (complex_spectral_bound_and_rigidity hA (perronRoot_pos hA) (perronVec_pos hA)
    (mulVec_perronVec hA) hz he).1

theorem complex_peripheral_eigenpair [NeZero n] (hA : IsEntrywisePos A) (hz : z ≠ 0)
    (he : A.map Complex.ofReal *ᵥ z = μ • z) (hm : ‖μ‖ = perronRoot A hA) :
    μ = (perronRoot A hA : ℂ) ∧
      ∃ c : ℂ, c ≠ 0 ∧ z = c • (fun i => (perronVec A hA i : ℂ)) :=
  (complex_spectral_bound_and_rigidity hA (perronRoot_pos hA) (perronVec_pos hA)
    (mulVec_perronVec hA) hz he).2 hm

theorem complex_strict_dominance [NeZero n] (hA : IsEntrywisePos A) (hz : z ≠ 0)
    (he : A.map Complex.ofReal *ᵥ z = μ • z) (hm : μ ≠ (perronRoot A hA : ℂ)) :
    ‖μ‖ < perronRoot A hA :=
  (complex_spectral_bound hA hz he).lt_of_ne fun h =>
    hm (complex_peripheral_eigenpair hA hz he h).1

theorem real_spectral_bound [NeZero n] (hA : IsEntrywisePos A) (hw : w ≠ 0)
    (he : A *ᵥ w = a • w) : |a| ≤ perronRoot A hA := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    complex_spectral_bound hA (complexify_ne_zero hw) (complexify_eigenpair he)

theorem real_strict_dominance [NeZero n] (hA : IsEntrywisePos A) (hw : w ≠ 0)
    (he : A *ᵥ w = a • w) (ha : a ≠ perronRoot A hA) : |a| < perronRoot A hA := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    complex_strict_dominance hA (complexify_ne_zero hw) (complexify_eigenpair he)
      (fun h => ha (Complex.ofReal_inj.mp h))

/-- Geometric simplicity of the real Perron eigenspace: every real eigenvector
for `perronRoot A hA` is a scalar multiple of `perronVec A hA`
(geometric multiplicity 1; algebraic multiplicity is not proved here). -/
theorem real_eigenspace_simple [NeZero n] (hA : IsEntrywisePos A)
    (he : A *ᵥ w = perronRoot A hA • w) : ∃ c : ℝ, w = c • perronVec A hA := by
  by_cases hw : w = 0
  · exact ⟨0, hw.trans (zero_smul _ _).symm⟩
  obtain ⟨_, c, _, hc⟩ := complex_peripheral_eigenpair hA (complexify_ne_zero hw)
    (complexify_eigenpair he) (Complex.norm_of_nonneg (perronRoot_pos hA).le)
  refine ⟨c.re, funext fun i => ?_⟩
  have hi : (w i : ℂ) = c * (perronVec A hA i : ℂ) := congrFun hc i
  exact (congrArg Complex.re hi).trans (Complex.re_mul_ofReal _ _)

/-- The real Perron eigenspace has geometric multiplicity 1 (`finrank = 1`,
not algebraic multiplicity). -/
theorem perron_eigenspace_finrank [NeZero n] (hA : IsEntrywisePos A) :
    Module.finrank ℝ (LinearMap.ker (A.mulVecLin - perronRoot A hA • LinearMap.id)) = 1 := by
  let K := LinearMap.ker (A.mulVecLin - perronRoot A hA • LinearMap.id)
  have hmem (u : Fin n → ℝ) : u ∈ K ↔ A *ᵥ u = perronRoot A hA • u := by
    change A *ᵥ u - perronRoot A hA • u = 0 ↔ _
    exact sub_eq_zero
  have heq : K = Submodule.span ℝ {perronVec A hA} := by
    apply le_antisymm
    · intro u hu
      obtain ⟨c, hc⟩ := real_eigenspace_simple hA ((hmem u).mp hu)
      exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
    · apply Submodule.span_le.mpr
      intro u hu
      obtain rfl : u = perronVec A hA := Set.mem_singleton_iff.mp hu
      exact (hmem _).mpr (mulVec_perronVec hA)
  change Module.finrank ℝ K = 1
  rw [heq]
  exact finrank_span_singleton (ne_zero_of_pos (perronVec_pos hA))

end Spectrum

private theorem quotients_of_eigenpair (hv : ∀ i, 0 < v i) (he : A *ᵥ v = r • v)
    (i : Fin n) : (A *ᵥ v) i / v i = r :=
  (div_eq_iff (hv i).ne').mpr (congrFun he i)

/-- Both extrema over the positive cone are attained at the Perron vector. -/
theorem collatz_wielandt_minmax [NeZero n] (hA : IsEntrywisePos A) :
    IsGreatest (cwMin A '' {x | ∀ i, 0 < x i}) (perronRoot A hA) ∧
      IsLeast (cwMax A '' {x | ∀ i, 0 < x i}) (perronRoot A hA) := by
  have hv := perronVec_pos hA
  have he := mulVec_perronVec hA
  have hq := quotients_of_eigenpair hv he
  refine ⟨⟨⟨_, hv, ?_⟩, ?_⟩, ⟨⟨_, hv, ?_⟩, ?_⟩⟩
  · exact le_antisymm (collatz_wielandt hA hv he hv).1 (le_cwMin fun i => (hq i).ge)
  · rintro _ ⟨x, hx, rfl⟩
    exact (collatz_wielandt hA hv he hx).1
  · exact le_antisymm (cwMax_le fun i => (hq i).le) (collatz_wielandt hA hv he hv).2
  · rintro _ ⟨x, hx, rfl⟩
    exact (collatz_wielandt hA hv he hx).2

theorem perronRoot_eq_of_pos_eigenvector [NeZero n] (hA : IsEntrywisePos A)
    (hw : ∀ i, 0 < w i) (he : A *ᵥ w = a • w) : a = perronRoot A hA := by
  have hcw := collatz_wielandt hA (perronVec_pos hA) (mulVec_perronVec hA) hw
  have hq := quotients_of_eigenpair hw he
  exact le_antisymm ((le_cwMin fun i => (hq i).ge).trans hcw.1)
    (hcw.2.trans (cwMax_le fun i => (hq i).le))

theorem nonneg_eigenpair_unique [NeZero n] (hA : IsEntrywisePos A)
    (hw : ∀ i, 0 ≤ w i) (hne : w ≠ 0) (he : A *ᵥ w = a • w) :
    a = perronRoot A hA ∧ ∃ c : ℝ, 0 < c ∧ w = c • perronVec A hA := by
  have hp := (nonneg_eigenpair_pos hA hw hne he).2
  have ha := perronRoot_eq_of_pos_eigenvector hA hp he
  rw [ha] at he
  obtain ⟨c, hc⟩ := real_eigenspace_simple hA he
  have hcp : 0 < c * perronVec A hA 0 := (hp 0).trans_eq (congrFun hc 0)
  exact ⟨ha, c, pos_of_mul_pos_left hcp (perronVec_pos hA 0).le, hc⟩

private theorem mulVec_mono_matrix (hAB : ∀ i j, A i j ≤ B i j) (hx : ∀ i, 0 < x i)
    (i : Fin n) : (A *ᵥ x) i ≤ (B *ᵥ x) i :=
  show ∑ j, A i j * x j ≤ ∑ j, B i j * x j from
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (hx j).le

theorem perronRoot_mono [NeZero n] (hA : IsEntrywisePos A) (hB : IsEntrywisePos B)
    (hAB : ∀ i j, A i j ≤ B i j) : perronRoot A hA ≤ perronRoot B hB := by
  have hv := perronVec_pos hA
  apply compare_scalars hB hv (perronVec_pos hB)
  · exact fun i => (congrFun (mulVec_perronVec hA) i).ge.trans (mulVec_mono_matrix hAB hv i)
  · exact fun i => (congrFun (mulVec_perronVec hB) i).le

theorem perronRoot_strict_mono [NeZero n] (hA : IsEntrywisePos A) (hB : IsEntrywisePos B)
    (hAB : ∀ i j, A i j ≤ B i j) (hne : A ≠ B) : perronRoot A hA < perronRoot B hB := by
  let v := perronVec A hA
  let r := perronRoot A hA
  have hv : ∀ i, 0 < v i := perronVec_pos hA
  have he : A *ᵥ v = r • v := mulVec_perronVec hA
  have hle (i : Fin n) : r * v i ≤ (B *ᵥ v) i :=
    (congrFun he i).ge.trans (mulVec_mono_matrix hAB hv i)
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j < B i j := by
    by_contra! h
    exact hne (Matrix.ext fun i j => le_antisymm (hAB i j) (h i j))
  have hlt : (A *ᵥ v) i < (B *ᵥ v) i :=
    Finset.sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_right (hAB i k) (hv k).le)
      ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_right hij (hv j)⟩
  have hne' : B *ᵥ v ≠ r • v := fun h => hlt.ne (congrFun (he.trans h.symm) i)
  have hx := mulVec_pos_of_nonneg hB (fun k => (hv k).le) (ne_zero_of_pos hv)
  have hstrict : r < cwMin B (B *ᵥ v) :=
    lt_cwMin fun k => (lt_div_iff₀ (hx k)).mpr (improve hB hle hne' k)
  exact hstrict.trans_le (collatz_wielandt hB (perronVec_pos hB) (mulVec_perronVec hB) hx).1

end PerronFrobenius
