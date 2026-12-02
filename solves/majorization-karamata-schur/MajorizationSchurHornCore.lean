import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Majorization, Karamata's inequality, and Schur's diagonal–eigenvalue theorem

This module formalizes:
- decreasing rearrangement (`sortDesc`) and majorization (`Majorizes y x`, written `x ≺ y`
  under `open scoped MajorizationSchurHorn`), including the subset-sum characterization;
- Karamata's inequality (1932) for globally convex functions `f : ℝ → ℝ` (`ConvexOn ℝ Set.univ f`);
- the Hardy–Littlewood–Pólya (1929) forward implication: if `P` is doubly stochastic, then
  `P *ᵥ y ≺ y`;
- Schur's theorem (1923, the forward direction of Schur–Horn) for real symmetric
  (`Matrix.IsHermitian` over `ℝ`) matrices: `A.diag ≺ eigVal hA`, together with the
  resulting convex trace inequalities.

**Scope.** Only the forward Schur direction (`diag ≺ eigenvalues`) is formalized; Horn's
converse (1954), complex Hermitian matrices, and convex functions defined only on a proper
subinterval of `ℝ` are outside the scope of this file.
-/

namespace MajorizationSchurHorn

open Finset Matrix
open scoped BigOperators

noncomputable section

variable {n : ℕ} {x y z : Fin n → ℝ} {f : ℝ → ℝ}

/-- The decreasing rearrangement, obtained by sorting in the dual order. -/
def sortDesc (x : Fin n → ℝ) : Fin n → ℝ :=
  x ∘ Tuple.sort (OrderDual.toDual ∘ x)

theorem sortDesc_antitone (x : Fin n → ℝ) : Antitone (sortDesc x) :=
  Tuple.monotone_sort (OrderDual.toDual ∘ x)

theorem exists_perm_sortDesc (x : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), sortDesc x = x ∘ σ :=
  ⟨_, rfl⟩

private theorem sum_apply_sortDesc (g : ℝ → ℝ) (x : Fin n → ℝ) :
    ∑ i, g (sortDesc x i) = ∑ i, g (x i) := by
  obtain ⟨σ, hσ⟩ := exists_perm_sortDesc x
  rw [hσ]
  exact Equiv.sum_comp σ (g ∘ x)

theorem sum_sortDesc (x : Fin n → ℝ) : ∑ i, sortDesc x i = ∑ i, x i :=
  sum_apply_sortDesc id x

theorem sortDesc_comp_perm (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortDesc (x ∘ σ) = sortDesc x :=
  Tuple.comp_perm_comp_sort_eq_comp_sort (f := OrderDual.toDual ∘ x) (σ := σ)

theorem sortDesc_eq_self_of_antitone (hx : Antitone x) : sortDesc x = x := by
  have h : Monotone (OrderDual.toDual ∘ x) := hx
  simp [sortDesc, Tuple.sort_eq_refl_iff_monotone.mpr h]

/-- `Majorizes y x` (written `x ≺ y` under `open scoped MajorizationSchurHorn`) means that `y`
majorizes `x`: every sorted prefix sum of `x` is bounded above by the corresponding sorted prefix
sum of `y`, and their total sums agree. -/
def Majorizes (y x : Fin n → ℝ) : Prop :=
  (∀ k : Fin n, ∑ i ∈ Iic k, sortDesc x i ≤ ∑ i ∈ Iic k, sortDesc y i) ∧
    ∑ i, x i = ∑ i, y i

scoped notation:50 x " ≺ " y => Majorizes y x

theorem majorizes_refl (x : Fin n → ℝ) : Majorizes x x := ⟨fun _ ↦ le_rfl, rfl⟩

theorem majorizes_trans (hzy : Majorizes z y) (hyx : Majorizes y x) : Majorizes z x :=
  ⟨fun k ↦ (hyx.1 k).trans (hzy.1 k), hyx.2.trans hzy.2⟩

theorem majorizes_perm_left (h : Majorizes y x) (σ : Equiv.Perm (Fin n)) :
    Majorizes (y ∘ σ) x := by
  simpa only [Majorizes, sortDesc_comp_perm, Function.comp_apply, Equiv.sum_comp σ y] using h

theorem majorizes_perm_right (h : Majorizes y x) (σ : Equiv.Perm (Fin n)) :
    Majorizes y (x ∘ σ) := by
  simpa only [Majorizes, sortDesc_comp_perm, Function.comp_apply, Equiv.sum_comp σ x] using h

private def first (n k : ℕ) : Finset (Fin n) := univ.filter (fun i ↦ i.val < k)

private theorem first_succ (i : Fin n) : first n (i.val + 1) = Iic i := by
  ext j
  simp only [first, mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def, Nat.lt_succ_iff]

private theorem card_first {k : ℕ} (hk : k ≤ n) : (first n k).card = k := by
  cases k with
  | zero => simp [first]
  | succ k =>
    let i : Fin n := ⟨k, hk⟩
    exact (congrArg card (first_succ i)).trans (Fin.card_Iic i)

/-- Fractional selection of `k` entries is bounded by the sum of the first
`k` sorted entries. Subtracting the pivot makes the comparison termwise. -/
private theorem weighted_sum_le_first (y c : Fin n → ℝ) {k : ℕ} (hk : k ≤ n)
    (hc₀ : ∀ i, 0 ≤ c i) (hc₁ : ∀ i, c i ≤ 1) (hc : ∑ i, c i = k) :
    ∑ i, c i * y i ≤ ∑ i ∈ first n k, sortDesc y i := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_sortDesc y
  let a := sortDesc y
  let w := c ∘ σ
  let s := first n k
  have hw : ∑ i, w i = k := (Equiv.sum_comp σ c).trans hc
  have hcard : s.card = k := card_first hk
  cases k with
  | zero =>
    have hzero := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ hc₀ i)).mp (by simpa using hc)
    simp [fun i ↦ hzero i (mem_univ i), first]
  | succ m =>
    let p : Fin n := ⟨m, hk⟩
    have hs : s = Iic p := first_succ p
    have hterm (i : Fin n) :
        w i * (a i - a p) ≤ if i ∈ s then a i - a p else 0 := by
      by_cases hi : i ∈ s
      · rw [ite_eq_left hi]
        exact mul_le_of_le_one_left (sub_nonneg.mpr (sortDesc_antitone y (mem_Iic.mp (hs ▸ hi))))
          (hc₁ (σ i))
      · rw [ite_eq_right hi]
        have hpi : p ≤ i := le_of_lt (lt_of_not_ge (fun h ↦ hi (hs ▸ mem_Iic.mpr h)))
        exact mul_nonpos_of_nonneg_of_nonpos (hc₀ (σ i)) (sub_nonpos.mpr (sortDesc_antitone y hpi))
    have hsum := sum_le_sum (s := univ) (fun i _ ↦ hterm i)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hw, sum_ite_mem, univ_inter,
      sum_const, nsmul_eq_mul, hcard] at hsum
    have heq : ∑ i, w i * a i = ∑ i, c i * y i := by
      simpa only [w, a, hσ, Function.comp_apply] using Equiv.sum_comp σ (fun i ↦ c i * y i)
    rw [← heq]
    change ∑ i, w i * a i ≤ ∑ i ∈ s, a i
    linarith

/-- Subset-sum characterization of majorization: `x ≺ y` iff every `k`-element subset sum of `x`
is bounded above by the sum of the `k` largest entries of `y`, and the total sums agree. -/
theorem majorizes_iff_forall_finset_sum_le :
    Majorizes y x ↔
      (∀ S : Finset (Fin n), ∑ i ∈ S, x i ≤
        ∑ i ∈ univ.filter (fun j : Fin n ↦ j.val < S.card), sortDesc y i) ∧
        ∑ i, x i = ∑ i, y i := by
  classical
  constructor
  · rintro ⟨hp, ht⟩
    refine ⟨fun S ↦ ?_, ht⟩
    have hk : S.card ≤ n := by simpa using S.card_le_univ
    have hw := weighted_sum_le_first x (fun i ↦ if i ∈ S then 1 else 0) hk
      (fun i ↦ by split <;> norm_num) (fun i ↦ by split <;> norm_num) (by simp)
    simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter] at hw
    apply hw.trans
    change ∑ i ∈ first n S.card, sortDesc x i ≤ ∑ i ∈ first n S.card, sortDesc y i
    cases h : S.card with
    | zero => simp [first]
    | succ m =>
      let i : Fin n := ⟨m, by omega⟩
      simpa only [← first_succ i] using hp i
  · rintro ⟨hs, ht⟩
    refine ⟨fun k ↦ ?_, ht⟩
    obtain ⟨σ, hσ⟩ := exists_perm_sortDesc x
    have h := hs ((Iic k).map σ.toEmbedding)
    rw [sum_map, card_map, Fin.card_Iic] at h
    change (∑ i ∈ Iic k, x (σ i)) ≤ ∑ i ∈ first n (k.val + 1), sortDesc y i at h
    simpa only [first_succ, hσ, Function.comp_apply] using h

/-- Slopes of chords ending at `t` and starting strictly to its left. -/
def leftSecants (f : ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {m | ∃ u < t, m = (f t - f u) / (t - u)}

theorem leftSecants_nonempty (f : ℝ → ℝ) (t : ℝ) : (leftSecants f t).Nonempty :=
  ⟨_, t - 1, by linarith, rfl⟩

private theorem leftSecants_eq_image (f : ℝ → ℝ) (t : ℝ) :
    leftSecants f t = slope f t '' {u | u ∈ (Set.univ : Set ℝ) ∧ u < t} := by
  ext m
  simp only [leftSecants, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
  constructor <;> rintro ⟨u, hu, hm⟩ <;> refine ⟨u, hu, ?_⟩
  · rwa [slope_comm, slope_def_field, eq_comm]
  · rwa [slope_comm, slope_def_field, eq_comm] at hm

theorem leftSecants_bddAbove (hf : ConvexOn ℝ Set.univ f) (t : ℝ) :
    BddAbove (leftSecants f t) := by
  rw [leftSecants_eq_image]
  exact bddAbove_slope_gt_of_mem_interior hf (by simp)

/-- For a convex function `f` on `ℝ`, the left derivative at `t`, expressed as the supremum of
the left secant slopes. -/
def leftSlope (f : ℝ → ℝ) (t : ℝ) : ℝ := sSup (leftSecants f t)

private theorem leftSlope_eq_derivWithin (hf : ConvexOn ℝ Set.univ f) (t : ℝ) :
    leftSlope f t = derivWithin f (Set.Iio t) t := by
  rw [leftSlope, leftSecants_eq_image, hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]

theorem leftSlope_mono (hf : ConvexOn ℝ Set.univ f) : Monotone (leftSlope f) := by
  intro t u h
  rw [leftSlope_eq_derivWithin hf, leftSlope_eq_derivWithin hf]
  exact hf.monotoneOn_leftDeriv (by simp) (by simp) h

theorem leftSlope_support (hf : ConvexOn ℝ Set.univ f) (t u : ℝ) :
    f t + leftSlope f t * (u - t) ≤ f u := by
  have ht : t ∈ interior (Set.univ : Set ℝ) := by simp
  rcases lt_trichotomy t u with h | rfl | h
  · have hs := (hf.leftDeriv_le_rightDeriv_of_mem_interior ht).trans
      (hf.rightDeriv_le_slope_of_mem_interior ht (Set.mem_univ u) h)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    rw [leftSlope_eq_derivWithin hf]
    linarith
  · simp
  · have hs := hf.slope_le_leftDeriv_of_mem_interior (Set.mem_univ u) ht h
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    rw [leftSlope_eq_derivWithin hf]
    linarith

/-- Abel's inequality for antitone weights and nonnegative prefix sums.
The induction retains the last weight times the current prefix as a lower bound. -/
private theorem abel_nonneg (c d : Fin n → ℝ) (hc : Antitone c)
    (hp : ∀ k, 0 ≤ ∑ i ∈ Iic k, d i) (ht : ∑ i, d i = 0) :
    0 ≤ ∑ i, c i * d i := by
  cases n with
  | zero => simp
  | succ m =>
    have aux (k : Fin (m + 1)) :
        c k * (∑ i ∈ Iic k, d i) ≤ ∑ i ∈ Iic k, c i * d i := by
      induction k using Fin.induction with
      | zero =>
        have hz : Iic (0 : Fin (m + 1)) = {0} := by
          ext j
          simp
        simp [hz]
      | succ i ih =>
        have he : Iic i.succ = insert i.succ (Iic i.castSucc) := by
          ext j
          simp only [mem_Iic, mem_insert, Fin.le_def, Fin.ext_iff, Fin.val_succ,
            Fin.val_castSucc]
          omega
        have hn : i.succ ∉ Iic i.castSucc := by simp
        rw [he, sum_insert hn, sum_insert hn, mul_add]
        exact add_le_add_right
          ((mul_le_mul_of_nonneg_right (hc (Fin.castSucc_le_succ i)) (hp i.castSucc)).trans ih) _
    have he : Iic (Fin.last m) = univ := by
      ext j
      simp [Fin.le_last]
    simpa [he, ht] using aux (Fin.last m)

/-- Karamata's inequality for convex functions on the real line. -/
theorem karamata (hf : ConvexOn ℝ Set.univ f) (h : Majorizes y x) :
    ∑ i, f (x i) ≤ ∑ i, f (y i) := by
  let a := sortDesc x
  let b := sortDesc y
  let c := leftSlope f ∘ a
  have hc : Antitone c := (leftSlope_mono hf).comp_antitone (sortDesc_antitone x)
  have hw := abel_nonneg c (fun i ↦ b i - a i) hc
    (fun k ↦ by rw [sum_sub_distrib]; exact sub_nonneg.mpr (h.1 k))
    (by simp only [sum_sub_distrib, a, b, sum_sortDesc, h.2, sub_self])
  have hs := sum_le_sum (s := univ) (fun i _ ↦ leftSlope_support hf (a i) (b i))
  change (∑ i, (f (a i) + c i * (b i - a i))) ≤ ∑ i, f (b i) at hs
  rw [sum_add_distrib] at hs
  rw [← sum_apply_sortDesc f x, ← sum_apply_sortDesc f y]
  change ∑ i, f (a i) ≤ ∑ i, f (b i)
  linarith

theorem karamata_abs_sub (h : Majorizes y x) (t : ℝ) :
    ∑ i, |x i - t| ≤ ∑ i, |y i - t| := by
  simpa only [Real.dist_eq] using karamata (convexOn_dist t convex_univ) h

theorem karamata_sq (h : Majorizes y x) : ∑ i, (x i) ^ 2 ≤ ∑ i, (y i) ^ 2 :=
  karamata (Even.convexOn_pow (by decide : Even 2)) h

/-- Nonnegative entries, with every row and every column summing to one. -/
def IsDoublyStochastic (P : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1)

variable {P : Matrix (Fin n) (Fin n) ℝ}

/-- Hardy–Littlewood–Pólya (forward direction): multiplying `y` by a doubly stochastic matrix `P`
produces a vector majorized by `y` (`P *ᵥ y ≺ y`). -/
theorem majorizes_of_doublyStochastic (hP : IsDoublyStochastic P) (y : Fin n → ℝ) :
    Majorizes y (P *ᵥ y) := by
  have expand (S : Finset (Fin n)) :
      ∑ i ∈ S, (P *ᵥ y) i = ∑ j, (∑ i ∈ S, P i j) * y j := by
    simp only [Matrix.mulVec, dotProduct, sum_mul]
    exact sum_comm
  apply majorizes_iff_forall_finset_sum_le.mpr
  constructor
  · intro S
    rw [expand]
    apply weighted_sum_le_first y _ (by simpa using S.card_le_univ)
    · exact fun j ↦ sum_nonneg (fun i _ ↦ hP.1 i j)
    · intro j
      rw [← hP.2.2 j]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ ↦ hP.1 i j)
    · rw [sum_comm]
      simp [hP.2.1]
  · rw [expand]
    simp [hP.2.2]

theorem sum_convex_mulVec_le (hP : IsDoublyStochastic P) (hf : ConvexOn ℝ Set.univ f)
    (y : Fin n → ℝ) : ∑ i, f ((P *ᵥ y) i) ≤ ∑ i, f (y i) :=
  karamata hf (majorizes_of_doublyStochastic hP y)

/-- Every vector majorizes its constant mean vector. -/
theorem majorizes_uniform (y : Fin n → ℝ) :
    Majorizes y (fun _ ↦ (∑ i, y i) / n) := by
  cases n with
  | zero => exact ⟨fun i ↦ i.elim0, by simp⟩
  | succ m =>
    let Q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := fun _ _ ↦ ((m + 1 : ℕ) : ℝ)⁻¹
    have hQ : IsDoublyStochastic Q := by
      refine ⟨fun _ _ ↦ by dsimp [Q]; positivity, ?_, ?_⟩ <;>
        simp [Q, mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0)]
    have he : Q *ᵥ y = fun _ ↦ (∑ i, y i) / (m + 1 : ℕ) := by
      ext i
      simp only [Q, Matrix.mulVec, dotProduct, ← mul_sum, div_eq_inv_mul]
    exact he ▸ majorizes_of_doublyStochastic hQ y

section Spectral

variable {A : Matrix (Fin n) (Fin n) ℝ}

/-- Eigenvalues of a real symmetric (`IsHermitian`) matrix indexed by `Fin n` via
`Matrix.IsHermitian.eigenvalues₀` (majorization itself is permutation-invariant). -/
def eigVal (hA : A.IsHermitian) (k : Fin n) : ℝ :=
  hA.eigenvalues₀ (k.cast (Fintype.card_fin n).symm)

private def eigenIndex (n : ℕ) : Equiv.Perm (Fin n) :=
  (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin n))

/-- The orthonormal eigenbasis in the same order as `eigVal`. -/
def orderedEigenbasis (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  hA.eigenvectorBasis.reindex (eigenIndex n)

private theorem eigenvalues_eq_comp (hA : A.IsHermitian) :
    hA.eigenvalues = eigVal hA ∘ eigenIndex n := by
  funext i
  simp [eigVal, eigenIndex, IsHermitian.eigenvalues]

private theorem apply_orderedEigenbasis (hA : A.IsHermitian) (j : Fin n) :
    toEuclideanLin A (orderedEigenbasis hA j) = eigVal hA j • orderedEigenbasis hA j := by
  rw [orderedEigenbasis, OrthonormalBasis.reindex_apply]
  have he := hA.mulVec_eigenvectorBasis ((eigenIndex n).symm j)
  rw [eigenvalues_eq_comp, Function.comp_apply, Equiv.apply_symm_apply] at he
  exact congrArg (WithLp.toLp 2) he

/-- Expansion of the quadratic form in the ordered eigenbasis. -/
theorem inner_toEuclideanLin_eq_sum (hA : A.IsHermitian) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (toEuclideanLin A v) =
      ∑ j, eigVal hA j * inner ℝ (orderedEigenbasis hA j) v ^ 2 := by
  rw [← (orderedEigenbasis hA).sum_inner_mul_inner v (toEuclideanLin A v)]
  apply sum_congr rfl
  intro j _
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hA) (orderedEigenbasis hA j) v,
    apply_orderedEigenbasis, real_inner_smul_left, real_inner_comm (orderedEigenbasis hA j) v]
  ring

/-- Squared overlaps of the coordinate basis with the ordered eigenbasis. -/
def orthostochasticMatrix (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ inner ℝ (orderedEigenbasis hA j) (EuclideanSpace.single i 1) ^ 2

private theorem parseval_sq (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) : ∑ i, inner ℝ (b i) v ^ 2 = inner ℝ v v := by
  rw [← b.sum_inner_mul_inner v v]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm (b i) v, sq]

theorem isDoublyStochastic_orthostochasticMatrix (hA : A.IsHermitian) :
    IsDoublyStochastic (orthostochasticMatrix hA) := by
  refine ⟨fun _ _ ↦ sq_nonneg _, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [orthostochasticMatrix, parseval_sq, EuclideanSpace.inner_single_left,
      map_one, one_mul, PiLp.single_eq_same]
  · let b := orderedEigenbasis hA
    have h := parseval_sq (EuclideanSpace.basisFun (Fin n) ℝ) (b j)
    simp only [EuclideanSpace.basisFun_apply, real_inner_comm (b j)] at h
    rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_left rfl] at h
    exact h

theorem diag_eq_orthostochasticMatrix_mulVec (hA : A.IsHermitian) :
    A.diag = orthostochasticMatrix hA *ᵥ eigVal hA := by
  funext i
  have h := inner_toEuclideanLin_eq_sum hA (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul, toEuclideanLin,
    toLpLin_apply, PiLp.ofLp_single, mulVec_single_one] at h
  exact h.trans (sum_congr rfl (fun j _ ↦ mul_comm (eigVal hA j) _))

/-- Schur's theorem (1923): the diagonal of a real symmetric matrix is majorized by its
eigenvalues (`A.diag ≺ eigVal hA`). -/
theorem schur_majorizes_diag (hA : A.IsHermitian) : Majorizes (eigVal hA) A.diag := by
  rw [diag_eq_orthostochasticMatrix_mulVec hA]
  exact majorizes_of_doublyStochastic (isDoublyStochastic_orthostochasticMatrix hA) _

/-- Schur's theorem stated directly in terms of Mathlib's `hA.eigenvalues` (`A.diag ≺ hA.eigenvalues`). -/
theorem schur_majorizes_eigenvalues_diag (hA : A.IsHermitian) :
    Majorizes hA.eigenvalues A.diag := by
  rw [eigenvalues_eq_comp]
  exact majorizes_perm_left (schur_majorizes_diag hA) _

/-- Convex trace inequality (Schur + Karamata): `∑ i, f (A i i) ≤ ∑ i, f (eigVal hA i)` for
every convex function `f : ℝ → ℝ`. -/
theorem schur_convex_diag_le (hA : A.IsHermitian) (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (A i i) ≤ ∑ i, f (eigVal hA i) :=
  karamata hf (schur_majorizes_diag hA)

/-- Convex trace inequality stated directly in terms of Mathlib's `hA.eigenvalues`. -/
theorem schur_convex_diag_le_eigenvalues (hA : A.IsHermitian) (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (A i i) ≤ ∑ i, f (hA.eigenvalues i) :=
  karamata hf (schur_majorizes_eigenvalues_diag hA)

/-- Sum of squared diagonal entries is bounded by the sum of squared eigenvalues. -/
theorem schur_sum_diag_sq_le (hA : A.IsHermitian) :
    ∑ i, (A i i) ^ 2 ≤ ∑ i, (eigVal hA i) ^ 2 :=
  karamata_sq (schur_majorizes_diag hA)

/-- Sum of `|A i i - t|` is bounded by the sum of `|eigVal hA i - t|`. -/
theorem schur_sum_diag_abs_sub_le (hA : A.IsHermitian) (t : ℝ) :
    ∑ i, |A i i - t| ≤ ∑ i, |eigVal hA i - t| :=
  karamata_abs_sub (schur_majorizes_diag hA) t

private example (hA : A.IsHermitian) : A.diag ≺ eigVal hA :=
  schur_majorizes_diag hA

end Spectral
end
end MajorizationSchurHorn
