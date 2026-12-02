import Mathlib

set_option relaxedAutoImplicit false

namespace CooleyTukeyFftNttCore

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The normalization and character sum used by the forward and inverse transforms. -/
structure DftSetup (R : Type*) [CommRing R] (N : ℕ) where
  pos : 0 < N
  ω : R
  invN : R
  invN_mul : invN * (N : R) = 1
  pow_eq_one : ω ^ N = 1
  ortho : ∀ m : ℕ, ∑ k : Fin N, ω ^ (k.val * m) = if N ∣ m then (N : R) else 0

/-- Unit differences allow cancellation in the geometric sum even over rings with zero divisors. -/
def DftSetup.ofUnitSub (hN : 0 < N) (ω invN : R) (hinv : invN * (N : R) = 1)
    (hω : ω ^ N = 1) (hu : ∀ m : ℕ, 0 < m → m < N → IsUnit (ω ^ m - 1)) :
    DftSetup R N where
  pos := hN
  ω := ω
  invN := invN
  invN_mul := hinv
  pow_eq_one := hω
  ortho m := by
    simp_rw [pow_mul']
    by_cases hd : N ∣ m
    · obtain ⟨q, rfl⟩ := hd
      simp [pow_mul, hω]
    · rw [ite_eq_right hd, Fin.sum_univ_eq_sum_range]
      apply ((hu (m % N) (Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h)))
        (Nat.mod_lt _ hN))).mul_left_inj.mp
      rw [← pow_eq_pow_mod m hω, zero_mul, geom_sum_mul, ← pow_mul, Nat.mul_comm m N,
        pow_mul, hω, one_pow, sub_self]

namespace DftSetup

def ωInv (S : DftSetup R N) : R := S.ω ^ (N - 1)

theorem mul_ωInv (S : DftSetup R N) : S.ω * S.ωInv = 1 := by
  have h := S.pos
  rw [ωInv, ← pow_succ', show N - 1 + 1 = N by omega, S.pow_eq_one]

theorem ωInv_pow (S : DftSetup R N) : S.ωInv ^ N = 1 := by
  rw [ωInv, ← pow_mul, Nat.mul_comm, pow_mul, S.pow_eq_one, one_pow]

end DftSetup

/-- The least nonnegative residues identify the two index types. -/
def residueEquiv (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun j := (j.val : ZMod N)
  invFun j := ⟨j.val, j.val_lt⟩
  left_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  right_inv j := ZMod.natCast_zmod_val j

private theorem residueEquiv_val [NeZero N] (j : Fin N) :
    ((residueEquiv N) j).val = j.val := ZMod.val_natCast_of_lt j.isLt

def dftFin (ω : R) (N : ℕ) (f : Fin N → R) (k : Fin N) : R :=
  ∑ j : Fin N, f j * ω ^ (j.val * k.val)

def dft (S : DftSetup R N) (f : ZMod N → R) (k : ZMod N) : R :=
  let _ : NeZero N := ⟨S.pos.ne'⟩
  ∑ j : ZMod N, f j * S.ω ^ (j.val * k.val)

def idft (S : DftSetup R N) (g : ZMod N → R) (j : ZMod N) : R :=
  let _ : NeZero N := ⟨S.pos.ne'⟩
  S.invN * ∑ k : ZMod N, g k * S.ωInv ^ (j.val * k.val)

theorem dftFin_eq_dft [NeZero N] (S : DftSetup R N) (f : ZMod N → R) (k : Fin N) :
    dftFin S.ω N (f ∘ residueEquiv N) k = dft S f (residueEquiv N k) := by
  unfold dft dftFin
  rw [← (residueEquiv N).sum_comp]
  simp only [Function.comp_apply, residueEquiv_val]

theorem character_add (S : DftSetup R N) (a b k : ZMod N) :
    S.ω ^ ((a + b).val * k.val) =
      S.ω ^ (a.val * k.val) * S.ω ^ (b.val * k.val) := by
  let _ : NeZero N := ⟨S.pos.ne'⟩
  rw [ZMod.val_add, pow_mul, ← pow_eq_pow_mod _ S.pow_eq_one, ← pow_mul, Nat.add_mul, pow_add]

theorem character_sub (S : DftSetup R N) (a b k : ZMod N) :
    S.ω ^ ((a - b).val * k.val) =
      S.ω ^ (a.val * k.val) * S.ωInv ^ (b.val * k.val) := by
  have h := character_add S (a - b) b k
  rw [sub_add_cancel] at h
  rw [h, mul_assoc, ← mul_pow, S.mul_ωInv, one_pow, mul_one]

theorem character_orthogonality [NeZero N] (S : DftSetup R N) (k l : ZMod N) :
    ∑ j : ZMod N, S.ω ^ (j.val * k.val) * S.ωInv ^ (j.val * l.val) =
      if k = l then (N : R) else 0 := by
  simp_rw [Nat.mul_comm _ k.val, Nat.mul_comm _ l.val, ← character_sub,
    Nat.mul_comm (k - l).val]
  rw [← (residueEquiv N).sum_comp]
  simp only [residueEquiv_val, S.ortho]
  have h : N ∣ (k - l).val ↔ k = l := by
    rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, sub_eq_zero]
  simp only [h]

/-- Contract two finite kernels after exchanging the input and frequency sums. -/
private theorem contract {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : ι → ι → R)
    (c : R) (orth : ∀ i j, ∑ k, A i k * B j k = if i = j then c else 0)
    (f : ι → R) (j : ι) :
    ∑ k, (∑ i, f i * A i k) * B j k = f j * c := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth, mul_ite, mul_zero]
  simp

private theorem inverse_sum [NeZero N] (S : DftSetup R N) (f : ZMod N → R) (j : ZMod N) :
    ∑ k : ZMod N, dft S f k * S.ωInv ^ (j.val * k.val) = f j * (N : R) := by
  apply contract (fun i k : ZMod N => S.ω ^ (i.val * k.val))
    (fun i k : ZMod N => S.ωInv ^ (i.val * k.val))
  intro i l
  simpa only [Nat.mul_comm] using character_orthogonality S i l

theorem idft_dft (S : DftSetup R N) (f : ZMod N → R) : idft S (dft S f) = f := by
  funext j
  let _ : NeZero N := ⟨S.pos.ne'⟩
  rw [idft, inverse_sum, mul_left_comm, S.invN_mul, mul_one]

theorem dft_idft (S : DftSetup R N) (g : ZMod N → R) : dft S (idft S g) = g := by
  funext j
  let _ : NeZero N := ⟨S.pos.ne'⟩
  unfold dft idft
  simp_rw [mul_assoc S.invN, ← Finset.mul_sum]
  have h := contract (fun i k : ZMod N => S.ωInv ^ (k.val * i.val))
    (fun i k : ZMod N => S.ω ^ (k.val * i.val)) (N : R) (fun i l => by
      simpa only [mul_comm, eq_comm] using character_orthogonality S l i) g j
  rw [h, mul_left_comm, S.invN_mul, mul_one]

theorem dft_zero (S : DftSetup R N) : dft S 0 = 0 := by
  ext k
  simp [dft]

theorem dft_add (S : DftSetup R N) (f g : ZMod N → R) :
    dft S (f + g) = dft S f + dft S g := by
  funext k
  simp [dft, add_mul, Finset.sum_add_distrib]

theorem dft_smul (S : DftSetup R N) (c : R) (f : ZMod N → R) :
    dft S (c • f) = c • dft S f := by
  funext k
  simp [dft, mul_assoc, Finset.mul_sum]

theorem idft_add (S : DftSetup R N) (f g : ZMod N → R) :
    idft S (f + g) = idft S f + idft S g := by
  funext k
  simp [idft, add_mul, Finset.sum_add_distrib, mul_add]

theorem idft_smul (S : DftSetup R N) (c : R) (f : ZMod N → R) :
    idft S (c • f) = c • idft S f := by
  funext k
  simp only [idft, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_left_comm ..

def circShift (a : ZMod N) (f : ZMod N → R) (j : ZMod N) : R := f (j - a)

theorem dft_circShift (S : DftSetup R N) (a : ZMod N) (f : ZMod N → R) (k : ZMod N) :
    dft S (circShift a f) k = S.ω ^ (a.val * k.val) * dft S f k := by
  let _ : NeZero N := ⟨S.pos.ne'⟩
  unfold dft
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight a)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change f (j + a - a) * S.ω ^ ((j + a).val * k.val) = _
  rw [add_sub_cancel_right, character_add]
  ac_rfl

def circConv [NeZero N] (f g : ZMod N → R) (n : ZMod N) : R :=
  ∑ j : ZMod N, f j * g (n - j)

theorem dft_circConv [NeZero N] (S : DftSetup R N) (f g : ZMod N → R) (k : ZMod N) :
    dft S (circConv f g) k = dft S f k * dft S g k := by
  unfold dft circConv
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := dft_circShift S j g k
  change (∑ n : ZMod N, g (n - j) * _) = _ at h
  rw [h]
  rfl

theorem circConv_eq_idft [NeZero N] (S : DftSetup R N) (f g : ZMod N → R) :
    circConv f g = idft S (fun k => dft S f k * dft S g k) := by
  simp_rw [← dft_circConv, idft_dft]

theorem circConv_comm [NeZero N] (f g : ZMod N → R) : circConv f g = circConv g f := by
  funext n
  unfold circConv
  conv_lhs => rw [← Equiv.sum_comp (Equiv.subLeft n)]
  simp [mul_comm]

theorem circConv_assoc [NeZero N] (f g h : ZMod N → R) :
    circConv (circConv f g) h = circConv f (circConv g h) := by
  funext n
  unfold circConv
  simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight i)]
  simp [sub_sub, add_comm]

variable {M : ℕ}

def evenHalf (f : Fin (2 * M) → R) (j : Fin M) : R := f ⟨2 * j.val, by omega⟩

def oddHalf (f : Fin (2 * M) → R) (j : Fin M) : R := f ⟨2 * j.val + 1, by omega⟩

/-- Evaluate the polynomial whose coefficients are the input samples. -/
private def evalCoeffs (f : Fin M → R) (x : R) : R := ∑ j, f j * x ^ j.val

private theorem dftFin_eval (ω : R) (f : Fin M → R) (k : Fin M) :
    dftFin ω M f k = evalCoeffs f (ω ^ k.val) := by
  simp only [dftFin, evalCoeffs, pow_mul']

private theorem evalCoeffs_split (f : Fin (2 * M) → R) (x : R) :
    evalCoeffs f x = evalCoeffs (evenHalf f) (x ^ 2) + x * evalCoeffs (oddHalf f) (x ^ 2) := by
  let e : Fin M × Fin 2 ≃ Fin (2 * M) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm M 2))
  unfold evalCoeffs
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_two]
  have he : e (j, 0) = ⟨2 * j.val, by omega⟩ := Fin.ext (Nat.zero_add _)
  have ho : e (j, 1) = ⟨2 * j.val + 1, by omega⟩ := Fin.ext (Nat.add_comm 1 _)
  rw [he, ho]
  simp only [evenHalf, oddHalf, pow_succ]
  ring

theorem cooley_tukey_butterfly_top (ω : R) (f : Fin (2 * M) → R) (k : Fin M) :
    dftFin ω (2 * M) f ⟨k.val, by omega⟩ =
      dftFin (ω ^ 2) M (evenHalf f) k + ω ^ k.val * dftFin (ω ^ 2) M (oddHalf f) k := by
  simp only [dftFin_eval]
  rw [evalCoeffs_split, ← pow_mul, Nat.mul_comm k.val 2, pow_mul]

theorem cooley_tukey_butterfly_bot (ω : R) (hω : ω ^ M = -1)
    (f : Fin (2 * M) → R) (k : Fin M) :
    dftFin ω (2 * M) f ⟨k.val + M, by omega⟩ =
      dftFin (ω ^ 2) M (evenHalf f) k - ω ^ k.val * dftFin (ω ^ 2) M (oddHalf f) k := by
  simp only [dftFin_eval, pow_add, hω, mul_neg_one]
  rw [evalCoeffs_split, neg_sq, ← pow_mul, Nat.mul_comm k.val 2, pow_mul, neg_mul, sub_eq_add_neg]

private theorem radixLength (d : ℕ) : 2 * 2 ^ d = 2 ^ (d + 1) := by
  rw [pow_succ, Nat.mul_comm]

/-- Recursively transform the even and odd samples, then combine the two halves. -/
def fft : (d : ℕ) → R → (Fin (2 ^ d) → R) → Fin (2 ^ d) → R
  | 0, _, f => f
  | d + 1, ω, f =>
    let samples := f ∘ Fin.cast (radixLength d)
    let E := fft d (ω ^ 2) (evenHalf samples)
    let O := fft d (ω ^ 2) (oddHalf samples)
    fun k => if h : k.val < 2 ^ d then
      E ⟨k.val, h⟩ + ω ^ k.val * O ⟨k.val, h⟩
    else
      let j : Fin (2 ^ d) := ⟨k.val - 2 ^ d, by have := radixLength d; have := k.isLt; omega⟩
      E j - ω ^ j.val * O j

private theorem dftFin_cast {n m : ℕ} (h : n = m) (ω : R) (f : Fin m → R) (k : Fin n) :
    dftFin ω n (f ∘ Fin.cast h) k = dftFin ω m f (Fin.cast h k) := by
  subst m
  rfl

theorem fft_eq_dftFin (d : ℕ) (ω : R) (f : Fin (2 ^ d) → R)
    (hω : d = 0 ∨ ω ^ (2 ^ (d - 1)) = -1) : fft d ω f = dftFin ω (2 ^ d) f := by
  induction d generalizing ω with
  | zero =>
    funext k
    have hk : k = 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst k
    simp [fft, dftFin]
  | succ d ih =>
    have hroot : ω ^ (2 ^ d) = -1 := by simpa using hω
    have hchild : d = 0 ∨ (ω ^ 2) ^ (2 ^ (d - 1)) = -1 := by
      cases d with
      | zero => exact Or.inl rfl
      | succ t => simpa [pow_mul, ← radixLength] using Or.inr (a := t + 1 = 0) hroot
    funext k
    let samples := f ∘ Fin.cast (radixLength d)
    change (if h : k.val < 2 ^ d then _ else _) = _
    split
    next h =>
      let j : Fin (2 ^ d) := ⟨k.val, h⟩
      have ht := cooley_tukey_butterfly_top ω samples j
      rw [dftFin_cast] at ht
      rw [ih _ _ hchild, ih _ _ hchild]
      exact ht.symm
    next h =>
      have hk := k.isLt
      have hlen := radixLength d
      let j : Fin (2 ^ d) := ⟨k.val - 2 ^ d, by omega⟩
      have hb := cooley_tukey_butterfly_bot ω hroot samples j
      rw [dftFin_cast] at hb
      have he : Fin.cast (radixLength d) ⟨j.val + 2 ^ d, by have := j.isLt; omega⟩ = k :=
        Fin.ext (Nat.sub_add_cancel (by omega))
      rw [he] at hb
      rw [ih _ _ hchild, ih _ _ hchild]
      exact hb.symm

theorem fft_eq_dft (d : ℕ) (S : DftSetup R (2 ^ d)) (f : ZMod (2 ^ d) → R)
    (hω : d = 0 ∨ S.ω ^ (2 ^ (d - 1)) = -1) (k : Fin (2 ^ d)) :
    fft d S.ω (f ∘ residueEquiv (2 ^ d)) k = dft S f (residueEquiv (2 ^ d) k) := by
  rw [fft_eq_dftFin _ _ _ hω, dftFin_eq_dft]

noncomputable section

def omegaComplex (N : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

theorem omegaComplex_primitive (N : ℕ) (hN : 0 < N) : IsPrimitiveRoot (omegaComplex N) N := by
  simpa only [omegaComplex, neg_mul, neg_div, Complex.exp_neg] using
    (Complex.isPrimitiveRoot_exp N hN.ne').inv

def complexDftSetup (N : ℕ) (hN : 0 < N) : DftSetup ℂ N :=
  DftSetup.ofUnitSub hN (omegaComplex N) (N : ℂ)⁻¹ (inv_mul_cancel₀ (by exact_mod_cast hN.ne'))
    (omegaComplex_primitive N hN).pow_eq_one fun _ hm hlt =>
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr
        ((omegaComplex_primitive N hN).pow_ne_one_of_pos_of_lt hm.ne' hlt))

theorem omegaComplex_conj (N : ℕ) (hN : 0 < N) :
    star (omegaComplex N) = (complexDftSetup N hN).ωInv := by
  have h := (complexDftSetup N hN).mul_ωInv
  change omegaComplex N * _ = 1 at h
  rw [← inv_eq_of_mul_eq_one_right h]
  simp [omegaComplex, ← Complex.exp_conj, ← Complex.exp_neg, map_ofNat, neg_div]

theorem plancherel_complex (N : ℕ) (hN : 0 < N) (f g : ZMod N → ℂ) :
    let _ : NeZero N := ⟨hN.ne'⟩
    ∑ k : ZMod N, dft (complexDftSetup N hN) f k * star (dft (complexDftSetup N hN) g k) =
      (N : ℂ) * ∑ j : ZMod N, f j * star (g j) := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let S := complexDftSetup N hN
  have hc (k : ZMod N) : star (dft S g k) =
      ∑ j : ZMod N, star (g j) * S.ωInv ^ (j.val * k.val) := by
    change star (∑ j : ZMod N, g j * omegaComplex N ^ (j.val * k.val)) = _
    simp only [star_sum, star_mul', star_pow, omegaComplex_conj N hN]
    rfl
  change ∑ k, dft S f k * star (dft S g k) = _
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [mul_left_comm (dft S f _) (star (g j)), ← Finset.mul_sum, inverse_sum]
  ring

theorem parseval_complex (N : ℕ) (hN : 0 < N) (f : ZMod N → ℂ) :
    let _ : NeZero N := ⟨hN.ne'⟩
    ∑ k : ZMod N, ‖dft (complexDftSetup N hN) f k‖ ^ 2 =
      (N : ℝ) * ∑ j : ZMod N, ‖f j‖ ^ 2 := by
  let _ : NeZero N := ⟨hN.ne'⟩
  have h := plancherel_complex N hN f f
  simp only [Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

theorem complex_fft_eq_dftFin (d : ℕ) (f : Fin (2 ^ d) → ℂ) :
    fft d (omegaComplex (2 ^ d)) f = dftFin (omegaComplex (2 ^ d)) (2 ^ d) f := by
  apply fft_eq_dftFin
  cases d with
  | zero => exact Or.inl rfl
  | succ t =>
    right
    simp only [Nat.add_sub_cancel]
    have hp := omegaComplex_primitive (2 ^ (t + 1)) (by positivity)
    apply (sq_eq_one_iff.mp ?_).resolve_left
    · apply hp.pow_ne_one_of_pos_of_lt (by positivity)
      rw [← radixLength]
      have : 0 < 2 ^ t := by positivity
      omega
    · rw [← pow_mul, ← pow_succ]
      exact hp.pow_eq_one

end

def nttSetup17 : DftSetup (ZMod 17) 4 :=
  DftSetup.ofUnitSub (by decide) 4 13 (by decide) (by decide) (by
    let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
    intro m hm hlt
    apply isUnit_iff_ne_zero.mpr
    interval_cases m <;> decide)

theorem ntt17_inv (f : ZMod 4 → ZMod 17) : idft nttSetup17 (dft nttSetup17 f) = f :=
  idft_dft nttSetup17 f

theorem ntt17_fft_eq_dftFin (f : Fin 4 → ZMod 17) :
    fft 2 (4 : ZMod 17) f = dftFin (4 : ZMod 17) 4 f :=
  fft_eq_dftFin 2 4 f (by decide)

theorem ntt17_circConv_recovery (f g : ZMod 4 → ZMod 17) :
    circConv f g = idft nttSetup17 (fun k => dft nttSetup17 f k * dft nttSetup17 g k) :=
  circConv_eq_idft nttSetup17 f g

/-- Two length-four inputs and their complete circular convolution modulo seventeen. -/
theorem ntt17_concrete_convolution_example :
    let u : ZMod 4 → ZMod 17 := ![1, 2, 3, 4]
    let v : ZMod 4 → ZMod 17 := ![5, 1, 0, 2]
    circConv u v = idft nttSetup17 (fun k => dft nttSetup17 u k * dft nttSetup17 v k) ∧
      circConv u v = (![13, 0, 8, 8] : Fin 4 → ZMod 17) := by
  dsimp only
  refine ⟨ntt17_circConv_recovery _ _, funext ?_⟩
  intro j
  change Fin 4 at j
  fin_cases j <;> decide

end CooleyTukeyFftNttCore
