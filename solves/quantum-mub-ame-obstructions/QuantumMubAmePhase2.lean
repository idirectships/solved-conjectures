import Mathlib

/-! # Mutually unbiased bases and absolutely maximally entangled states

This file formalizes six tracks on mutually unbiased bases (MUBs) and
absolutely maximally entangled (AME) states, with all state amplitudes over `ℂ`:

1. **Welch defect & MUB frame potential** (`IsMUB`, `frame_potential`, `welch_identity`,
   `mub_bound`, `design_iff`, and arithmetic corollaries `gap_*`). The frame potential
   is unnormalized and counts ordered vector pairs.
2. **Real Hadamard & odd quaternary Butson obstructions** (`SignHadamard`, `four_dvd_order`,
   `no_odd_butson`, `real_pair_order`, `no_real_pair_six_or_ten`). This track applies to
   real orthonormal bases (and quaternary Butson matrices) only; it is independent of
   complex `IsMUB` and does not restrict complex `MUB(6)` or `MUB(10)`.
3. **Four-qubit AME nonexistence via `Y^{⊗4}`** (`FourQubits.IsAbsolutelyMaximal`,
   `spin_flip_identity`, `no_four_qubit_ame`).
4. **Rains shadow inequalities & AME-prescribed shadow tables** (`Shadow.FlatPurities`,
   `outcome_nonneg`, `subset_shadow_nonneg`, `shadow_exclusions`, and standalone rational
   tables `shadow`, `qubit_shadow_witnesses`, `seven_qubit_table`, `eight_ququart_table`).
   Here `shadow n d j` computes the AME-prescribed rational shadow coefficient from
   `purityEnumerator`, normalized by `2^n` and indexed by the number `j` of locally
   symmetric factors; it is a standalone rational formula evaluated without a state.
5. **Scott even-qubit packing bound** (`Scott.UniformThrough`, `packing`, `even_qubit_bound`).
6. **General `IsAME` & `AME(8,4)` support bound** (`IsAME`, `word_probability_bound`,
   `support_bound`, `eight_ququart_support`).

**Predicate bridging & non-vacuity:** The final section bridges the general `IsAME`
predicate into `Shadow.FlatPurities`, `FourQubits.IsAbsolutelyMaximal` (at `n = 4, d = 2`),
and `Scott.UniformThrough` (for `n = 2t + 4, d = 2`), yielding unified `¬ IsAME ψ`
exclusions for `(4,2)`, `(8,2)`, `(10,2)`, and all even qubit counts `n ≥ 4` with `n ≠ 6`.
In-file positive witnesses certify non-vacuity of `IsMUB` (`d = 2, m = 3`), `SignHadamard`
(`d = 4`), `IsAME` and `Shadow.FlatPurities` (2-qubit Bell state), and `Scott.UniformThrough`
(at `k = 1` on `Sites 0`).
-/

namespace QuantumMubAme
open scoped ComplexConjugate
open Finset
noncomputable section
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def pairing (u v : ι → ℂ) : ℂ := ∑ i, conj (u i) * v i

private theorem pairing_sum_l (f : κ → ι → ℂ) (v : ι → ℂ) :
    pairing (fun i => ∑ k, f k i) v = ∑ k, pairing (f k) v := by
  simp only [pairing, map_sum, sum_mul]
  exact sum_comm

private theorem pairing_sum_r (f : κ → ι → ℂ) (v : ι → ℂ) :
    pairing v (fun i => ∑ k, f k i) = ∑ k, pairing v (f k) := by
  simp only [pairing, mul_sum]
  exact sum_comm

def tensor (u : ι → ℂ) (v : κ → ℂ) (p : ι × κ) := u p.1 * v p.2

private theorem pairing_tensor (a b : ι → ℂ) (c e : κ → ℂ) :
    pairing (tensor a c) (tensor b e) = pairing a b * pairing c e := by
  simp [pairing,tensor,Fintype.sum_prod_type,mul_sum,mul_comm,mul_left_comm,mul_assoc]
  exact sum_comm

private theorem pairing_conj (u v : ι → ℂ) :
    pairing (fun i => conj (u i)) (fun i => conj (v i)) = conj (pairing u v) := by
  simp [pairing]

def atom (v : ι → ℂ) :=
  tensor (tensor v v) (fun i => conj (tensor v v i))

private theorem atom_gram (v w : ι → ℂ) : pairing (atom v) (atom w) =
    (pairing v w * conj (pairing v w)) ^ 2 := by
  simp [atom,pairing_tensor,pairing_conj]
  ring

/-- Orthonormality within each row basis and flat transition probabilities. -/
def IsMUB {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) : Prop :=
  (∀ a i j, pairing (B a i) (B a j) = if i = j then 1 else 0) ∧
  ∀ a b, a ≠ b → ∀ i j,
    pairing (B a i) (B b j) * conj (pairing (B a i) (B b j)) = (d : ℂ)⁻¹

/-- Matrix entries of the sum of tensor squares of rank-one projectors. -/
def moment {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) (p) :=
  ∑ a, ∑ i, atom (B a i) p

def symKernel (d : ℕ) (p : (Fin d × Fin d) × (Fin d × Fin d)) : ℂ :=
  (if p.1 = p.2 then 1 else 0) + (if p.1.swap = p.2 then 1 else 0)

private theorem pair_sym (d : ℕ) (u : ((Fin d × Fin d) × (Fin d × Fin d)) → ℂ) :
    pairing u (symKernel d) = ∑ p, (conj (u (p,p)) + conj (u (p,p.swap))) := by
  classical
  simp [pairing,symKernel,Fintype.sum_prod_type,mul_add,sum_add_distrib,mul_ite]

private theorem atom_sym {d : ℕ} (v : Fin d → ℂ) (hv : pairing v v = 1) :
    pairing (atom v) (symKernel d) = 2 := by
  rw [pair_sym]
  have e : ∀ p : Fin d × Fin d, conj (atom v (p,p)) + conj (atom v (p,p.swap)) =
      2 * (conj (v p.1) * v p.1) * (conj (v p.2) * v p.2) := by
    intro p
    simp [atom,tensor]
    ring
  simp_rw [e]
  unfold pairing at hv
  simp [Fintype.sum_prod_type, ← mul_sum,hv]

private theorem conj_two : conj (2 : ℂ) = 2 := map_ofNat _ _

private theorem sym_gram (d : ℕ) : pairing (symKernel d) (symKernel d) =
    2 * d * (d+1) := by
  rw [pair_sym]
  classical
  have diag (i j : Fin d) : conj (symKernel d ((i,j),(i,j))) +
      conj (symKernel d ((i,j),(j,i))) = 2 + (if i=j then 2 else 0) := by
    by_cases h : i=j <;> norm_num [symKernel,h,Ne.symm,Prod.ext_iff,conj_two]
  rw [Fintype.sum_prod_type]
  simp only [Prod.swap_prod_mk,diag,sum_add_distrib]
  simp
  ring

theorem frame_potential {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : pairing (moment B) (moment B) = (m : ℂ) * (d + m - 1) := by
  classical
  have dz : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have block (a b : Fin m) : (∑ i, ∑ j, pairing (atom (B a i)) (atom (B b j))) =
      if a = b then (d : ℂ) else 1 := by
    split_ifs with hab
    · subst b
      simp [atom_gram,h.1,apply_ite]
    · simp [atom_gram,h.2 a b hab]
      field_simp
  unfold moment
  simp_rw [pairing_sum_l,pairing_sum_r]
  calc
    _ = ∑ a, ∑ b, ∑ i, ∑ j, pairing (atom (B a i)) (atom (B b j)) := by
      congr 1
      funext a
      exact sum_comm
    _ = _ := by
      simp_rw [block]
      have e (a b : Fin m) : (if a = b then (d : ℂ) else 1) =
          1 + (if a = b then (d : ℂ)-1 else 0) := by split_ifs <;> ring
      simp [e,sum_add_distrib]
      ring

private theorem pairing_swap (u v : ι → ℂ) : pairing v u = conj (pairing u v) := by
  simp [pairing,mul_comm]

private theorem pairing_pos (u : ι → ℂ) : 0 ≤ (pairing u u).re := by
  simp only [pairing,Complex.re_sum,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  exact sum_nonneg fun i _ => by nlinarith [sq_nonneg (u i).re,sq_nonneg (u i).im]

private theorem pairing_zero (u : ι → ℂ) (h : pairing u u = 0) : ∀ i, u i = 0 := by
  have hr := congrArg Complex.re h
  simp only [pairing,Complex.re_sum, Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.zero_re] at hr
  have nonneg (i : ι) : 0 ≤ (u i).re * (u i).re - -(u i).im * (u i).im := by
    nlinarith [sq_nonneg (u i).re,sq_nonneg (u i).im]
  intro i
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => nonneg j)).mp hr i (mem_univ i)
  apply Complex.ext <;> simp <;> nlinarith [sq_nonneg (u i).re,sq_nonneg (u i).im]

def defect {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) (p) :=
  ((d : ℂ)+1) * moment B p - m * symKernel d p

theorem welch_identity {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : pairing (defect B) (defect B) =
    (m : ℂ)*(d+1)*(d-1)*(d+1-m) := by
  have cross : pairing (moment B) (symKernel d) = 2 * m * d := by
    have ev (a i) := atom_sym (B a i) (by simp [h.1])
    unfold moment
    simp [pairing_sum_l,ev]
    ring
  have rev := pairing_swap (moment B) (symKernel d)
  rw [cross] at rev
  norm_num [conj_two] at rev
  have expand (p) : conj (defect B p) * defect B p =
      ((d : ℂ)+1)^2 * (conj (moment B p) * moment B p) -
      ((d : ℂ)+1)*m * (conj (moment B p) * symKernel d p) -
      ((d : ℂ)+1)*m * (conj (symKernel d p) * moment B p) +
      (m : ℂ)^2 * (conj (symKernel d p) * symKernel d p) := by simp [defect]; ring
  unfold pairing
  simp_rw [expand]
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum]
  change _^2 * pairing (moment B) (moment B) - _ * pairing (moment B) (symKernel d) - _ * pairing (symKernel d) (moment B) + _ * pairing (symKernel d) (symKernel d) = _
  rw [frame_potential hd h,cross,rev,sym_gram]
  ring

theorem mub_bound {m d : ℕ} (hd : 2 ≤ d) {B : Fin m → Fin d → Fin d → ℂ}
    (h : IsMUB B) : m ≤ d+1 := by
  have hp := pairing_pos (defect B)
  rw [welch_identity hd h] at hp
  simp at hp
  by_contra! hn
  have h1 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have h3 : (d : ℝ)+1 < m := by exact_mod_cast hn
  have := mul_neg_of_pos_of_neg (show 0 < (m : ℝ)*(d+1)*(d-1) by positivity) (sub_neg.mpr h3)
  linarith

theorem design_iff {m d : ℕ} (hm : 0 < m) (hd : 2 ≤ d)
    {B : Fin m → Fin d → Fin d → ℂ} (h : IsMUB B) :
    (∀ p, ((d : ℂ)+1) * moment B p = m * symKernel d p) ↔ m = d+1 := by
  constructor
  · intro he
    have hz : pairing (defect B) (defect B) = 0 := by simp [defect,he,pairing]
    rw [welch_identity hd h] at hz
    have ha : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hb : (d : ℂ)+1 ≠ 0 := by exact_mod_cast (by omega : d+1 ≠ 0)
    have hc : (d : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ 1))
    have := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (mul_ne_zero ha hb) hc))
    exact_mod_cast this.symm
  · intro he
    have hz := welch_identity hd h
    have hcast : (m : ℂ) = d+1 := by exact_mod_cast he
    rw [show (d : ℂ)+1-m = 0 by rw [hcast]; ring, mul_zero] at hz
    exact fun p => sub_eq_zero.mp (pairing_zero _ hz p)

/-- Unnormalized frame potential minus the second Welch bound. -/
def welchGap {m d : ℕ} (B : Fin m → Fin d → Fin d → ℂ) : ℂ :=
  pairing (moment B) (moment B) - 2*(m : ℂ)^2*d/(d+1)

/-- Arithmetic corollary of `frame_potential` at `(m, d) = (3, 6)` (not an MUB obstruction). -/
theorem gap_six_three {B : Fin 3 → Fin 6 → Fin 6 → ℂ} (h : IsMUB B) :
    welchGap B = 60/7 := by norm_num [welchGap,frame_potential (by decide) h]

/-- Arithmetic corollary of `frame_potential` at `(m, d) = (3, 10)` (not an MUB obstruction). -/
theorem gap_ten_three {B : Fin 3 → Fin 10 → Fin 10 → ℂ} (h : IsMUB B) :
    welchGap B = 216/11 := by norm_num [welchGap,frame_potential (by decide) h]

/-- Arithmetic corollary of `frame_potential` at `(m, d) = (4, 10)` (not an MUB obstruction;
conditional on the open existence of 4 MUBs in dimension 10). -/
theorem gap_ten_four {B : Fin 4 → Fin 10 → Fin 10 → ℂ} (h : IsMUB B) :
    welchGap B = 252/11 := by norm_num [welchGap,frame_potential (by decide) h]

end
end QuantumMubAme

namespace QuantumMubAme
open Finset
open scoped ComplexConjugate

/-- An unscaled real Hadamard matrix, with its signs encoded by integers. -/
def SignHadamard {d : ℕ} (H : Fin d → Fin d → ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
  ∀ i j, i ≠ j → ∑ k, H i k * H j k = 0

theorem four_dvd_order {d : ℕ} (hd : 3 ≤ d) {H : Fin d → Fin d → ℤ}
    (h : SignHadamard H) : 4 ∣ d := by
  let a : Fin d := ⟨0, by omega⟩
  let b : Fin d := ⟨1, by omega⟩
  let c : Fin d := ⟨2, by omega⟩
  have hab := h.2 a b (by simp [a,b])
  have hac := h.2 a c (by simp [a,c])
  have hbc := h.2 b c (by simp [b,c])
  let f (k : Fin d) : ℤ := if H a k = H b k ∧ H a k = H c k then 1 else 0
  have e (k : Fin d) : 4 * f k =
      1 + H a k * H b k + H a k * H c k + H b k * H c k := by
    rcases h.1 a k with ha|ha <;> rcases h.1 b k with hb|hb <;>
      rcases h.1 c k with hc|hc <;> norm_num [f,ha,hb,hc]
  have he := congrArg (fun g : Fin d → ℤ => ∑ k, g k) (funext e)
  simp [sum_add_distrib, ← mul_sum, hab,hac,hbc] at he
  exact_mod_cast (show (4 : ℤ) ∣ (d : ℤ) from ⟨_, he.symm⟩)

/-- Exponent encoding of the fourth roots of unity. -/
def phase (a : Fin 4) : ℂ := Complex.I ^ a.val

theorem even_of_phase_cancel {n : ℕ} (a b : Fin n → Fin 4)
    (hz : ∑ k, phase (a k) * conj (phase (b k)) = 0) : 2 ∣ n := by
  let z (k : Fin n) := phase (a k) * conj (phase (b k))
  let f (k : Fin n) : ℤ := if (a k).val = (b k).val ∨
      (a k).val = ((b k).val + 1) % 4 then 1 else 0
  have e (k : Fin n) : (2 : ℝ) * (f k : ℝ) = 1 + (z k).re + (z k).im := by
    generalize ha : a k = u
    generalize hb : b k = v
    fin_cases u <;> fin_cases v <;> norm_num [f,z,ha,hb,phase,Complex.ext_iff,
      Complex.mul_re,Complex.mul_im,pow_succ]
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  have he := congrArg (fun g : Fin n → ℝ => ∑ k, g k) (funext e)
  simp [Complex.re_sum] at hr
  simp [Complex.im_sum] at hi
  simp [sum_add_distrib, ← mul_sum,z,hr,hi] at he
  have hi' : (2 : ℤ) * (∑ k, f k) = n := by exact_mod_cast he
  exact_mod_cast (show (2 : ℤ) ∣ (n : ℤ) from ⟨_, hi'.symm⟩)

theorem no_odd_butson {n : ℕ} (hn : 2 ≤ n) (ho : ¬ 2 ∣ n)
    (H : Fin n → Fin n → Fin 4) :
    ¬ ∀ i j, i ≠ j → ∑ k, phase (H i k) * conj (phase (H j k)) = 0 := by
  intro h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  exact ho (even_of_phase_cancel _ _ (h i j (by simp [i,j])))

/-- Direct specialization of `no_odd_butson` at `n = 5` (neither injectivity of `r, c`
nor the ambient `Fin 10` is needed). -/
theorem no_five_by_five (H : Fin 10 → Fin 10 → Fin 4) (r c : Fin 5 → Fin 10) :
    ¬ ∀ i j, i ≠ j → ∑ k, phase (H (r i) (c k)) * conj (phase (H (r j) (c k))) = 0 :=
  no_odd_butson (by decide) (by decide) (fun i j => H (r i) (c j))

/-- Orthonormal real bases are represented by their row matrices. This obstruction applies
to real bases only and does not restrict complex MUBs in dimensions 6 or 10. -/
theorem real_pair_order {d : ℕ} (hd : 3 ≤ d) (A B : Matrix (Fin d) (Fin d) ℝ)
    (ha : A * A.transpose = 1) (hb : B * B.transpose = 1)
    (hu : ∀ i j, ((A * B.transpose) i j)^2 = 1/(d : ℝ)) : 4 ∣ d := by
  classical
  let O := A * B.transpose
  have ortho : O * O.transpose = 1 := by
    have hb' := mul_eq_one_comm.mp hb
    simp only [O,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc B.transpose B, hb',one_mul,ha]
  let R (i j) := Real.sqrt d * O i j
  have dz : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have sq (i j) : (R i j)^2 = 1 := by
    dsimp only [R]
    rw [mul_pow,Real.sq_sqrt (by positivity),show O i j ^ 2 = _ from hu i j]
    field_simp
  let H (i j : Fin d) : ℤ := if R i j = 1 then 1 else -1
  have castH (i j) : (H i j : ℝ) = R i j := by
    by_cases hh : R i j = 1
    · simp [H,hh]
    · have he : (R i j-1)*(R i j+1) = 0 := by nlinarith [sq i j]
      rcases mul_eq_zero.mp he with he|he
      · exact (hh (by linarith)).elim
      · simp [H,hh]; linarith
  apply four_dvd_order hd (H := H)
  constructor
  · intro i j
    simp only [H]; split <;> simp
  · intro i j hij
    have hv := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) ortho
    simp [Matrix.mul_apply,hij] at hv
    have hr : ∑ k, (H i k : ℝ) * H j k = 0 := by
      simp_rw [castH]
      calc
        _ = (Real.sqrt d)^2 * (∑ k, O i k * O j k) := by
          rw [mul_sum]; apply sum_congr rfl; intro k _; dsimp [R]; ring
        _ = 0 := by rw [hv,mul_zero]
    exact_mod_cast hr

/-- No pair of real mutually unbiased bases exists in dimension 6 or 10
(real bases only; complex MUBs in `d = 6, 10` are unaffected). -/
theorem no_real_pair_six_or_ten {d : ℕ} (hd : d = 6 ∨ d = 10)
    (A B : Matrix (Fin d) (Fin d) ℝ) (ha : A * A.transpose = 1)
    (hb : B * B.transpose = 1) :
    ¬ ∀ i j, ((A * B.transpose) i j)^2 = 1/(d : ℝ) := by
  intro h
  have := real_pair_order (by omega) A B ha hb h
  omega

end QuantumMubAme

namespace QuantumMubAme.FourQubits
noncomputable section
open Finset Matrix
open scoped ComplexConjugate

abbrev Index := Fin 16
abbrev State := Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ

/-- Flatten a four-qubit state tensor to `Fin 16` using little-endian bit order
(qubit 0 is the least significant bit `i.val % 2`, qubit 3 is `i.val / 8`). -/
def amplitudes (ψ : State) (i : Index) : ℂ :=
  ψ (Fin.ofNat 2 i.val) (Fin.ofNat 2 (i.val/2))
    (Fin.ofNat 2 (i.val/4)) (Fin.ofNat 2 (i.val/8))

/-- A bipartition, with an explicit indexing of its coefficient matrix. -/
structure Cut where
  rows : ℕ
  cols : ℕ
  index : Fin rows × Fin cols ≃ Index

def flatten (C : Cut) (v : Index → ℂ) : Matrix (Fin C.rows) (Fin C.cols) ℂ :=
  fun i j => v (C.index (i,j))

def density {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℂ) := M * Mᴴ

def purity {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℂ) := ((density M) * (density M)).trace

def oppositePurity {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℂ) := purity Mᴴ

theorem complementary_purity {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℂ) :
    oppositePurity M = purity M := by
  simp only [oppositePurity,purity,density,conjTranspose_conjTranspose]
  calc
    _ = (Mᴴ * (M * Mᴴ * M)).trace := by simp [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp [Matrix.mul_assoc]

def splice (C : Cut) (x y : Index) : Index := C.index ((C.index.symm x).1,(C.index.symm y).2)

private def swapped (C : Cut) (v : Index → ℂ) (x y : Index) :=
  v (splice C x y) * v (splice C y x)

private def weight (v : Index → ℂ) (x y : Index) := conj (v x) * conj (v y)

private theorem swap_trace (C : Cut) (v : Index → ℂ) :
    purity (flatten C v) = ∑ x, ∑ y, weight v x y * swapped C v x y := by
  rw [← C.index.sum_comp]
  simp_rw [← C.index.sum_comp (fun y => weight v _ y * swapped C v _ y)]
  simp only [Fintype.sum_prod_type,purity,density,Matrix.trace,Matrix.diag,
    Matrix.mul_apply,Matrix.conjTranspose_apply,flatten,weight,swapped,splice,
    Equiv.symm_apply_apply,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  simp only [← Complex.star_def]
  ring

/-- Read selected bits into consecutive low-order positions. -/
private def gather (sites : List ℕ) (x : ℕ) : ℕ :=
  sites.foldr (fun i acc => (x / 2^i) % 2 + 2*acc) 0

/-- Write consecutive low-order bits into the indicated sites. -/
private def scatter : List ℕ → ℕ → ℕ
  | [], _ => 0
  | i :: is, x => (x % 2) * 2^i + scatter is (x/2)

private def joinBits (r c : List ℕ) (p : Fin (2^r.length) × Fin (2^c.length)) : Index :=
  Fin.ofNat 16 (scatter r p.1.val + scatter c p.2.val)

private def splitBits (r c : List ℕ) (x : Index) : Fin (2^r.length) × Fin (2^c.length) :=
  (Fin.ofNat _ (gather r x.val), Fin.ofNat _ (gather c x.val))

private def indexedCut (r c : List ℕ)
    (left : Function.LeftInverse (splitBits r c) (joinBits r c))
    (right : Function.RightInverse (splitBits r c) (joinBits r c)) : Cut :=
  ⟨_, _, ⟨joinBits r c, splitBits r c, left, right⟩⟩

/- Subscripts encode the selected sites as a four-bit mask. Each listed cut
and its complement together cover two of the sixteen reductions. -/
/-- Bipartition `∅ | {0,1,2,3}`. -/
def cut0 := indexedCut [] [0, 1, 2, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{0} | {1,2,3}`. -/
def cut1 := indexedCut [0] [1, 2, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{1} | {0,2,3}`. -/
def cut2 := indexedCut [1] [0, 2, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{2} | {0,1,3}`. -/
def cut4 := indexedCut [2] [0, 1, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{3} | {0,1,2}`. -/
def cut8 := indexedCut [3] [0, 1, 2] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{0,1} | {2,3}`. -/
def cut3 := indexedCut [0, 1] [2, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{0,2} | {1,3}`. -/
def cut5 := indexedCut [0, 2] [1, 3] (by decide +kernel) (by decide +kernel)
/-- Bipartition `{0,3} | {1,2}`. -/
def cut9 := indexedCut [0, 3] [1, 2] (by decide +kernel) (by decide +kernel)

/-- Weight-0 unnormalized purity sum `∑_{|S|=0} Tr(ρ_S^2)`. -/
def A0 (v : Index → ℂ) := purity (flatten cut0 v)
/-- Weight-1 unnormalized purity sum `∑_{|S|=1} Tr(ρ_S^2)`. -/
def A1 (v : Index → ℂ) := purity (flatten cut1 v) + purity (flatten cut2 v) + purity (flatten cut4 v) + purity (flatten cut8 v)
/-- Weight-2 unnormalized purity sum `∑_{|S|=2} Tr(ρ_S^2)`. -/
def A2 (v : Index → ℂ) := (purity (flatten cut3 v) + oppositePurity (flatten cut3 v)) + (purity (flatten cut5 v) + oppositePurity (flatten cut5 v)) + (purity (flatten cut9 v) + oppositePurity (flatten cut9 v))
/-- Weight-3 unnormalized purity sum `∑_{|S|=3} Tr(ρ_S^2)`. -/
def A3 (v : Index → ℂ) := oppositePurity (flatten cut1 v) + oppositePurity (flatten cut2 v) + oppositePurity (flatten cut4 v) + oppositePurity (flatten cut8 v)
/-- Weight-4 unnormalized purity sum `∑_{|S|=4} Tr(ρ_S^2)`. -/
def A4 (v : Index → ℂ) := oppositePurity (flatten cut0 v)

private def flip (x : Index) : Index := ⟨15-x.val,by omega⟩
private def sgn (x : Index) : ℤ := if x.val ∈ [1,2,4,7,8,11,13,14] then -1 else 1

/-- Bilinear spin-flip amplitude for four qubits. -/
def spin (v : Index → ℂ) := ∑ x, (sgn x : ℂ) * v x * v (flip x)

private def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0,-Complex.I;Complex.I,0]

def fourfoldY (x y : Index) : ℂ :=
  ∏ j : Fin 4, pauliY (Fin.ofNat 2 (x.val / 2^j.val)) (Fin.ofNat 2 (y.val / 2^j.val))

set_option maxHeartbeats 4000000 in
private theorem fourfoldY_entry (x y : Index) :
    fourfoldY x y = if y = flip x then (sgn x : ℂ) else 0 := by
  fin_cases x <;> fin_cases y <;>
    norm_num [fourfoldY,Fin.prod_univ_succ,pauliY,flip,sgn,Fin.ofNat,Complex.I_mul_I]

/-- The first factor is unconjugated because the bra is that of the
complex-conjugated state. -/
theorem spin_is_pauli_contraction (v : Index → ℂ) :
    spin v = ∑ x, v x * ∑ y, fourfoldY x y * v y := by
  simp [fourfoldY_entry,spin,mul_comm,mul_left_comm]

private def localAlt (v : Index → ℂ) (x y : Index) :=
  2 * (swapped cut0 v x y - (swapped cut1 v x y + swapped cut2 v x y + swapped cut4 v x y + swapped cut8 v x y) + (swapped cut3 v x y + swapped cut5 v x y + swapped cut9 v x y))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem local_identity (v : Index → ℂ) (x y : Index) :
    localAlt v x y = if y = flip x then (sgn x : ℂ) * spin v else 0 := by
  have reduce (i j : Index) (h : i = j) : v i = v j := congrArg v h
  fin_cases x <;> fin_cases y <;>
    norm_num [localAlt,swapped,flip,sgn,spin,Fin.sum_univ_succ] <;>
    simp (disch := decide +kernel) only [reduce _ 0, reduce _ 1, reduce _ 2, reduce _ 3, reduce _ 4, reduce _ 5,
      reduce _ 6, reduce _ 7, reduce _ 8, reduce _ 9, reduce _ 10, reduce _ 11,
      reduce _ 12, reduce _ 13, reduce _ 14, reduce _ 15] <;> ring!

/-- Alternating sum of four-qubit subsystem purities equals `|⟨ψ*|Y^{⊗4}|ψ⟩|^2`. -/
theorem spin_flip_identity (v : Index → ℂ) :
    A0 v - A1 v + A2 v - A3 v + A4 v = conj (spin v) * spin v := by
  calc
    _ = ∑ x, ∑ y, weight v x y * localAlt v x y := by
      simp only [A0,A1,A2,A3,A4,complementary_purity,swap_trace,localAlt,
        mul_add,mul_sub,show (2 : ℂ) = 1+1 by norm_num,add_mul,one_mul,sum_add_distrib,sum_sub_distrib]
      ring
    _ = _ := by
      simp_rw [local_identity]
      simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,weight,spin,map_sum,map_mul,
        map_intCast,sum_mul]
      apply sum_congr rfl
      intro i _
      ring

theorem spin_flip_shadow (ψ : State) :
    (A0 (amplitudes ψ) - A1 (amplitudes ψ) + A2 (amplitudes ψ) -
      A3 (amplitudes ψ) + A4 (amplitudes ψ)).re = Complex.normSq (spin (amplitudes ψ)) := by
  rw [spin_flip_identity]
  simp [Complex.normSq_apply,Complex.mul_re]

/-- The three inequivalent balanced bipartitions, with one row side chosen
from each complementary pair. -/
def IsAbsolutelyMaximal (ψ : State) : Prop :=
  let v := amplitudes ψ
  (∑ i, Complex.normSq (v i)) = 1 ∧
  density (flatten cut3 v) = (1/4 : ℂ) • 1 ∧
  density (flatten cut5 v) = (1/4 : ℂ) • 1 ∧
  density (flatten cut9 v) = (1/4 : ℂ) • 1

private def sample (i j : Fin 2) := Fin.ofNat 4 (i.val + 2*j.val)

private def singleCut : Fin 4 → Cut := ![cut1,cut2,cut4,cut8]
private def doubleCut : Fin 4 → Cut := ![cut3,cut3,cut5,cut9]

private theorem single_rows : ∀ s, (singleCut s).rows = 2 := by decide +kernel
private theorem double_rows : ∀ s, (doubleCut s).rows = 4 := by decide +kernel

private def bitRow (site : Fin 4) (i j : Fin 2) : Fin 4 :=
  if site = 0 then sample i j else sample j i

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem compress (v : Index → ℂ) (s : Fin 4) (i j : Fin 2) :
    (density (flatten (singleCut s) v))
      (i.cast (single_rows s).symm) (j.cast (single_rows s).symm) =
    ∑ k : Fin 2, (density (flatten (doubleCut s) v))
      ((bitRow s i k).cast (double_rows s).symm) ((bitRow s j k).cast (double_rows s).symm) := by
  have reduce (i j : Index) (h : i=j) : v i = v j := congrArg v h
  simp only [density,Matrix.mul_apply,Matrix.conjTranspose_apply,flatten]
  fin_cases s <;> fin_cases i <;> fin_cases j <;>
    change (∑ p : Fin 8, _) = ∑ k : Fin 2, ∑ l : Fin 4, _ <;>
    simp only [Fin.sum_univ_succ,Fintype.sum_empty,add_zero] <;>
    simp (disch := decide +kernel) only [reduce _ 0, reduce _ 1, reduce _ 2, reduce _ 3, reduce _ 4, reduce _ 5,
      reduce _ 6, reduce _ 7, reduce _ 8, reduce _ 9, reduce _ 10, reduce _ 11,
      reduce _ 12, reduce _ 13, reduce _ 14, reduce _ 15] <;> ring!

private theorem trace_density (C : Cut) (v : Index → ℂ) :
    (density (flatten C v)).trace = ∑ x, (Complex.normSq (v x) : ℂ) := by
  rw [← C.index.sum_comp]
  simp [Fintype.sum_prod_type,Matrix.trace,Matrix.diag,density,Matrix.mul_apply,
    flatten,Matrix.conjTranspose_apply,Complex.mul_conj]

private theorem singleton_one (M : Matrix (Fin 1) (Fin 1) ℂ) (h : M.trace = 1) : M = 1 := by
  ext i j
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  rw [Matrix.one_apply_eq]
  change (∑ i : Fin 1, M i i) = 1 at h
  rwa [Fin.sum_univ_one] at h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem no_four_qubit_ame (ψ : State) : ¬ IsAbsolutelyMaximal ψ := by
  rintro ⟨hn,h3,h5,h9⟩
  let v := amplitudes ψ
  have h0 : density (flatten cut0 v) = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    have ht := trace_density cut0 v
    have hu : (∑ x, (Complex.normSq (v x) : ℂ)) = 1 := by exact_mod_cast hn
    rw [hu] at ht
    exact singleton_one _ ht
  have singles (s : Fin 4) :
      density (flatten (singleCut s) v) = (1/2 : ℂ) • 1 := by
    have hd : density (flatten (doubleCut s) v) = (1/4 : ℂ) • 1 := by
      fin_cases s <;> first | exact h3 | exact h5 | exact h9
    ext i j
    let u := i.cast (single_rows s)
    let w := j.cast (single_rows s)
    have hc := compress v s u w
    rw [hd] at hc
    change density (flatten (singleCut s) v) i j = _ at hc
    rw [hc]
    fin_cases s <;> fin_cases i <;> fin_cases j <;>
      norm_num [u,w,Fin.sum_univ_two,Matrix.one_apply,bitRow,sample,Fin.ofNat] <;> decide +kernel
  have h1 := singles 0
  have h2 := singles 1
  have h4 := singles 2
  have h8 := singles 3
  have hp := Complex.normSq_nonneg (spin (amplitudes ψ))
  rw [← spin_flip_shadow] at hp
  change density (flatten cut1 (amplitudes ψ)) = ((1/2 : ℂ) • 1) at h1
  change density (flatten cut2 (amplitudes ψ)) = ((1/2 : ℂ) • 1) at h2
  change density (flatten cut4 (amplitudes ψ)) = ((1/2 : ℂ) • 1) at h4
  change density (flatten cut8 (amplitudes ψ)) = ((1/2 : ℂ) • 1) at h8
  change density (flatten cut0 (amplitudes ψ)) = 1 at h0
  norm_num [A0,A1,A2,A3,A4,complementary_purity,purity,h0,h1,h2,h4,h8,h3,h5,h9,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_one,
    cut0,cut1,cut2,cut4,cut8,cut3,cut5,cut9,indexedCut] at hp
end
end QuantumMubAme.FourQubits

namespace QuantumMubAme.Shadow
open Finset Matrix
open scoped ComplexConjugate
noncomputable section

abbrev Pair (d : ℕ) := Fin d × Fin d
abbrev Register (n d : ℕ) := Fin n → Pair d

/-- Local two-copy SWAP operator on `Fin d × Fin d`. -/
def exchange (d : ℕ) : Matrix (Pair d) (Pair d) ℂ :=
  fun x y => if x.swap = y then 1 else 0

private theorem exchange_self (d : ℕ) : (exchange d)ᴴ = exchange d := by
  ext x y
  by_cases h : x.swap = y
  · subst y; simp [exchange]
  · have h' : y.swap ≠ x := by
      intro e; exact h (by rw [← e]; simp)
    simp [exchange,h,h',Matrix.conjTranspose_apply]

private theorem exchange_sq (d : ℕ) : exchange d * exchange d = 1 := by
  ext x y
  simp only [Matrix.mul_apply,exchange,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,Prod.swap_swap,Matrix.one_apply]

private def localTest (d : ℕ) (b : Bool) : Matrix (Pair d) (Pair d) ℂ :=
  if b then 1 + exchange d else 1 - exchange d

private theorem local_sq (d : ℕ) (b : Bool) :
    (localTest d b)ᴴ * localTest d b = (2 : ℂ) • localTest d b := by
  cases b <;>
    simp [localTest,Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
      exchange_self,exchange_sq,two_smul] <;> abel

/-- Tensor product of local two-copy operators across `n` sites. -/
def productOp {n d : ℕ} (A : Fin n → Matrix (Pair d) (Pair d) ℂ) :
    Matrix (Register n d) (Register n d) ℂ := fun x y => ∏ i, A i (x i) (y i)

private theorem product_gram {n d : ℕ} (A : Fin n → Matrix (Pair d) (Pair d) ℂ) :
    (productOp A)ᴴ * productOp A = productOp (fun i => (A i)ᴴ * A i) := by
  ext x y
  simp only [Matrix.mul_apply,productOp,Matrix.conjTranspose_apply,star_prod,
    ← prod_mul_distrib,Fintype.prod_sum]

def twoCopies {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) : Matrix (Register n d) Unit ℂ :=
  fun x _ => ψ (fun i => (x i).1) * ψ (fun i => (x i).2)

/-- Unnormalized joint local SWAP-test expectation. A true bit selects the
symmetric factor. Its normalized probability is obtained by dividing by 2^n. -/
def outcome {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (b : Fin n → Bool) : ℝ :=
  ((twoCopies ψ)ᴴ * productOp (fun i => localTest d (b i)) * twoCopies ψ).trace.re

theorem outcome_nonneg {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (b : Fin n → Bool) :
    0 ≤ outcome ψ b := by
  let A := productOp (fun i => localTest d (b i))
  let v := twoCopies ψ
  have sq : Aᴴ * A = (2^n : ℂ) • A := by
    rw [show Aᴴ * A = _ from product_gram _]
    simp_rw [local_sq]
    ext x y
    simp [A,productOp,prod_mul_distrib]
  have pos : 0 ≤ (((A*v)ᴴ * (A*v)).trace).re := by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.re_sum,Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc vᴴ,sq,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul] at pos
  change 0 ≤ (((vᴴ * A * v).trace)).re
  have hp : (0 : ℝ) < 2^n := by positivity
  have hc : (2^n : ℂ) = ((2^n : ℝ) : ℂ) := by norm_cast
  rw [hc] at pos
  simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at pos
  exact (mul_nonneg_iff_of_pos_left hp).mp pos

/-- Two-copy tensor product of SWAP on sites in `s` and identity outside `s`. -/
def maskOp {n : ℕ} (d : ℕ) (s : Finset (Fin n)) :=
  productOp (fun i => if i ∈ s then exchange d else 1)

def swapPurity {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (s : Finset (Fin n)) : ℂ :=
  ((twoCopies ψ)ᴴ * maskOp d s * twoCopies ψ).trace

/-- Sign `1` for symmetric (`true`) and `-1` for antisymmetric (`false`) local factors. -/
def sign (b : Bool) : ℂ := if b then 1 else -1

private theorem expanded {n d : ℕ} (b : Fin n → Bool) :
    productOp (fun i => localTest d (b i)) =
      ∑ s : Finset (Fin n), (∏ i ∈ s, sign (b i)) • maskOp d s := by
  classical
  ext x y
  have entry (i : Fin n) : localTest d (b i) (x i) (y i) =
      sign (b i) * exchange d (x i) (y i) + (1 : Matrix (Pair d) (Pair d) ℂ) (x i) (y i) := by
    cases b i <;> simp [sign,localTest] <;> ring
  change (∏ i, localTest d (b i) (x i) (y i)) = _
  simp_rw [entry]
  rw [Fintype.prod_add]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro s _
  rw [prod_mul_distrib,mul_assoc]
  congr 1
  unfold maskOp productOp
  rw [← Finset.prod_mul_prod_compl s]
  congr 1
  · apply prod_congr rfl
    intro i hi
    simp [hi]
  · apply prod_congr rfl
    intro i hi
    simp [mem_compl.mp hi]

/-- Subset form of the shadow inequality for the amplitudes of any pure state. -/
theorem subset_shadow_nonneg {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) (b : Fin n → Bool) :
    0 ≤ (∑ s : Finset (Fin n), (∏ i ∈ s, sign (b i)) * swapPurity ψ s).re := by
  have hp := outcome_nonneg ψ b
  simpa only [outcome,expanded,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,swapPurity] using hp

/-- The purity profile prescribed by an AME across all cuts. -/
def FlatPurities {n d : ℕ} (ψ : (Fin n → Fin d) → ℂ) : Prop :=
  ∀ s, swapPurity ψ s = 1/(d : ℂ)^min s.card (n-s.card)

private def predicted (n d : ℕ) (b : Fin n → Bool) : ℚ :=
  ∑ s : Finset (Fin n), (∏ i ∈ s, if b i then (1 : ℚ) else -1) *
    (1/(d : ℚ)^min s.card (n-s.card))

private theorem predicted_nonneg {n d : ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (h : FlatPurities ψ) (b : Fin n → Bool) : 0 ≤ predicted n d b := by
  have hp := subset_shadow_nonneg ψ b
  have he : ((predicted n d b : ℚ) : ℂ) =
      ∑ s : Finset (Fin n), (∏ i ∈ s, sign (b i)) * swapPurity ψ s := by
    unfold FlatPurities at h
    simp [predicted,sign,h,apply_ite]
  rw [← he] at hp
  exact_mod_cast hp

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
/-- One individual exchange outcome already excludes `FlatPurities` for 4, 8, and 10 qubits
(bridged to `¬ IsAME` via `isAME_imp_flatPurities` in `no_ame_qubits_4_8_10`). -/
theorem shadow_exclusions :
    (∀ ψ : (Fin 4 → Fin 2) → ℂ, ¬ FlatPurities ψ) ∧
    (∀ ψ : (Fin 8 → Fin 2) → ℂ, ¬ FlatPurities ψ) ∧
    (∀ ψ : (Fin 10 → Fin 2) → ℂ, ¬ FlatPurities ψ) := by
  have h4 : predicted 4 2 (fun _ => false) < 0 := by decide +kernel
  have h8 : predicted 8 2 (fun _ => false) < 0 := by decide +kernel
  have h10 : predicted 10 2 (fun i => decide (i.val < 2)) < 0 := by decide +kernel
  exact ⟨fun _ h => h4.not_ge (predicted_nonneg h _),
    fun _ h => h8.not_ge (predicted_nonneg h _),
    fun _ h => h10.not_ge (predicted_nonneg h _)⟩

end
end QuantumMubAme.Shadow

namespace QuantumMubAme
open Finset

/-- The total purity at weight `k` prescribed by absolute maximal entanglement. -/
def purityEnumerator (n d k : ℕ) : ℚ :=
  n.choose k / (d : ℚ) ^ min k (n-k)

/-- AME-prescribed rational shadow coefficient with exactly `j` locally symmetric factors,
computed standalone from `purityEnumerator` and normalized by `2^n` (takes no state). -/
def shadow (n d j : ℕ) : ℚ :=
  ((List.range (n+1)).map fun k => purityEnumerator n d k *
    ((List.range (j+1)).map fun l => (-1 : ℚ) ^ (k-l) * k.choose l * (n-k).choose (j-l)).sum).sum / 2^n

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Exact AME-prescribed qubit shadow coefficients at `(4,2)`, `(8,2)`, and `(10,2)`.
Note that `shadow 10 2 0 = 23/8192 > 0` is non-obstructing; the obstruction for 10 qubits
occurs at `j = 2` (`shadow 10 2 2 = -135/8192 < 0`). -/
theorem qubit_shadow_witnesses :
    shadow 4 2 0 = -1/32 ∧ shadow 8 2 0 = -13/2048 ∧
    shadow 10 2 0 = 23/8192 ∧ shadow 10 2 2 = -135/8192 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Complete AME-prescribed shadow table for `AME(7,2)`. Every entry is nonnegative, so
Rains shadow inequalities alone do not obstruct `AME(7,2)` (its nonexistence requires
separate methods). -/
theorem seven_qubit_table :
    (List.range 8).map (shadow 7 2) =
      [0,7/512,0,35/512,0,357/512,0,113/512] := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Complete AME-prescribed shadow table for `AME(8,4)`. Every entry is nonnegative, so
Rains shadow inequalities do not obstruct `AME(8,4)`. -/
theorem eight_ququart_table :
    (List.range 9).map (shadow 8 4) =
      [3/32768,0,525/8192,0,6825/16384,0,3885/8192,0,1475/32768] := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
/-- Nonnegativity of all AME-prescribed shadow coefficients for `AME(8,4)` (confirming
no shadow obstruction). -/
theorem eight_ququart_shadow_nonneg (j : ℕ) (hj : j ≤ 8) :
    0 ≤ shadow 8 4 j := by interval_cases j <;> decide +kernel

end QuantumMubAme

namespace QuantumMubAme.Scott
open Finset Matrix
open scoped ComplexConjugate
noncomputable section

abbrev Local := Matrix (Fin 2) (Fin 2) ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Column (ι : Type*) := Matrix (ι → Fin 2) Unit ℂ

def observable (A : ι → Local) : Matrix (ι → Fin 2) (ι → Fin 2) ℂ :=
  fun x y => ∏ i, A i (x i) (y i)

/-- A state has maximally mixed marginals through order k exactly when its
expectation on each such product observable is the normalized trace.
Matrix units on the selected sites suffice to recover every density entry. -/
def UniformThrough (v : Column ι) (k : ℕ) : Prop :=
  ∀ (s : Finset ι), s.card ≤ k → ∀ A : ι → Local, (∀ i ∉ s, A i = 1) →
    (vᴴ * observable A * v) () () = ∏ i, (A i).trace / 2

private theorem observable_gram (A B : ι → Local) :
    (observable A)ᴴ * observable B = observable (fun i => (A i)ᴴ * B i) := by
  ext x y
  simp only [Matrix.mul_apply,observable,Matrix.conjTranspose_apply,star_prod,
    ← prod_mul_distrib,Fintype.prod_sum]

private def pauli : Fin 4 → Local :=
  ![1, !![0,1;1,0], !![1,0;0,-1], !![0,1;-1,0]]

private theorem local_gram (a b : Fin 4) :
    ((pauli a)ᴴ * pauli b).trace / 2 = if a=b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [pauli,Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Fin.sum_univ_two,Matrix.one_apply,Complex.star_def]

abbrev Sites (t : ℕ) := Fin t ⊕ Fin (t+4)
abbrev ErrorLabel (t : ℕ) := (Fin t → Fin 4) × Option (Fin (t+4) × Fin 3)

private def position {t : ℕ} : Option (Fin (t+4) × Fin 3) → Fin (t+4)
  | none => 0
  | some p => p.1

private def singleError {t : ℕ} : Option (Fin (t+4) × Fin 3) → Fin (t+4) → Fin 4
  | none, _ => 0
  | some (j,a), i => if i=j then a.succ else 0

private theorem single_injective {t : ℕ} : Function.Injective (@singleError t) := by
  rintro (_|⟨i,a⟩) (_|⟨j,b⟩) h
  · rfl
  · have hh := congrFun h j
    exact (Fin.succ_ne_zero b (by simpa [singleError] using hh.symm)).elim
  · have := congrFun h i; simp [singleError] at this
  · have hi := congrFun h i
    by_cases e : i=j
    · subst j; simpa [singleError] using hi
    · simp [singleError,e] at hi

private def label {t : ℕ} (e : ErrorLabel t) : Sites t → Fin 4 :=
  Sum.elim e.1 (singleError e.2)

private theorem label_injective {t : ℕ} : Function.Injective (@label t) := by
  intro a b h
  exact Prod.ext (funext fun i => congrFun h (.inl i))
    (single_injective (funext fun i => congrFun h (.inr i)))

/-- The single-error packing inequality after reserving t qubits for
arbitrary Pauli strings. The total number of qubits is 2t+4. -/
theorem packing {t : ℕ} (v : Column (Sites t)) (h : UniformThrough v (t+2)) :
    4^t * (1+3*(t+4)) ≤ 2^(2*t+4) := by
  classical
  let P (a : ErrorLabel t) := observable (fun i => pauli (label a i))
  let M : Matrix (Sites t → Fin 2) (ErrorLabel t) ℂ := fun x a => (P a * v) x ()
  have gram : Mᴴ * M = 1 := by
    ext a b
    change ((P a * v)ᴴ * (P b * v)) () () = _
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc,Matrix.mul_assoc vᴴ,show
        (P a)ᴴ * P b = _ from observable_gram _ _]
    let s : Finset (Sites t) := insert (.inr (position a.2)) (insert (.inr (position b.2))
      (univ.map (Function.Embedding.inl : Fin t ↪ Sites t)))
    have hs : s.card ≤ t+2 := by
      dsimp [s]
      grw [card_insert_le,card_insert_le]
      simp
    rw [h s hs]
    · simp_rw [local_gram]
      by_cases hab : a=b
      · subst b; simp
      · obtain ⟨i,hi⟩ : ∃ i, label a i ≠ label b i := by
          by_contra! hh
          exact hab (label_injective (funext hh))
        rw [prod_eq_zero (mem_univ i) (by simp [hi])]
        simp [hab]
    · intro i hi
      cases i with
      | inl j => simp [s] at hi
      | inr j =>
        have hz (e : ErrorLabel t) (hh : j ≠ position e.2) : label e (.inr j) = 0 := by
          rcases e with ⟨_,_|⟨u,c⟩⟩ <;> simp_all [label,singleError,position]
        simp [s] at hi
        simp [hz a hi.1,hz b hi.2,pauli]
  have bound := (Matrix.rank_mul_le_left Mᴴ M).trans Mᴴ.rank_le_card_width
  rw [gram,Matrix.rank_one] at bound
  rw [show 2*t+4 = t+(t+4) by omega]
  simpa [ErrorLabel,Sites,Fintype.card_option,two_mul,add_assoc,add_comm,add_left_comm,
    mul_comm] using bound

/-- Any `(2t + 4)`-qubit state with maximally mixed marginals through `t + 2` satisfies
`t ≤ 1`, excluding all even qubit counts `n ≥ 8`. -/
theorem even_qubit_bound {t : ℕ} (v : Column (Sites t)) (h : UniformThrough v (t+2)) :
    t ≤ 1 := by
  have hb := packing v h
  rw [pow_add, pow_mul] at hb
  norm_num at hb
  have hp : 0 < 4^t := pow_pos (by decide) _
  nlinarith
end
end QuantumMubAme.Scott

namespace QuantumMubAme
open Finset Matrix
open scoped ComplexConjugate
noncomputable section
abbrev Word (n d : ℕ) := Fin n → Fin d

private def flags {n d} (a x : Word n d) (i : Fin n) := decide (a i = x i)

def agrees {n d} (s : List (Fin n)) (a x : Word n d) : Bool :=
  s.all (flags a x)

def cylinder {n d} (ψ : Word n d → ℂ) (s : List (Fin n)) (a : Word n d) : ℝ :=
  ∑ x, (if agrees s a x then (1 : ℝ) else 0) * Complex.normSq (ψ x)

/-- Matrix entry of the partial trace. Only the restrictions of a and b
to the listed sites index the entry. -/
def reduced {n d} (ψ : Word n d → ℂ) (s : List (Fin n)) (a b : Word n d) : ℂ :=
  ∑ x, if agrees s a x then ψ x * conj (ψ (fun i => if i ∈ s then b i else x i)) else 0

/-- Unit norm and maximally mixed reductions, in diagonal/off-diagonal form. -/
def IsAME {n d} (ψ : Word n d → ℂ) : Prop :=
  (∑ x, Complex.normSq (ψ x)) = 1 ∧
  ∀ s : List (Fin n), s.Nodup → s.length ≤ n/2 →
    (∀ a, cylinder ψ s a = 1 / (d : ℝ)^s.length) ∧
    (∀ a b, agrees s a b = false → reduced ψ s a b = 0)

def supp {n d} (ψ : Word n d → ℂ) : Finset (Word n d) := by
  classical exact univ.filter fun x => ψ x ≠ 0

private def hit (u : Fin 8 → Bool) (s : List (Fin 8)) : ℤ := if s.all u then 1 else 0

/-- On the event of matching the first two symbols this is the polynomial
(T-1)(T-2), where T counts matches at the remaining six sites. -/
private def factorialTest {R : Type*} [CommRing R] (f : List (Fin 8) → R) : R :=
  2*f [0,1] - 2*(∑ i : Fin 6, f [0,1,i.succ.succ]) +
    ∑ i : Fin 6, ∑ j : Fin 6, if i = j then 0 else f [0,1,i.succ.succ,j.succ.succ]

private theorem match_certificate : ∀ u : Fin 8 → Bool,
    20 * hit u [0,1,2,3,4,5,6,7] ≤ factorialTest (hit u) := by decide +kernel

theorem word_probability_bound {ψ : Word 8 4 → ℂ} (h : IsAME ψ) (a : Word 8 4) :
    Complex.normSq (ψ a) ≤ 7/2560 := by
  classical
  let w (s : List (Fin 8)) (x : Word 8 4) :=
    ((hit (flags a x) s : ℤ) : ℝ) * Complex.normSq (ψ x)
  have step (x : Word 8 4) : 20 * w [0,1,2,3,4,5,6,7] x ≤ factorialTest (fun s => w s x) := by
    let u := flags a x
    have hc := match_certificate u
    have castTest : ((factorialTest (hit u) : ℤ) : ℝ) =
        factorialTest (fun s => (hit u s : ℝ)) := by
      simp [factorialTest,apply_ite]
    have hr : (20 : ℝ) * hit u [0,1,2,3,4,5,6,7] ≤ ((factorialTest (hit u) : ℤ) : ℝ) := by
      exact_mod_cast hc
    rw [castTest] at hr
    have scale := mul_le_mul_of_nonneg_right hr (Complex.normSq_nonneg (ψ x))
    simpa only [factorialTest,add_mul,sub_mul,mul_assoc,sum_mul,ite_mul,zero_mul,w,u] using scale
  have total := sum_le_sum (s := (univ : Finset (Word 8 4))) (fun x _ => step x)
  simp only [factorialTest,Fin.sum_univ_succ] at total
  norm_num only [Fin.reduceEq,ite_false,ite_true,Fin.reduceFinMk,Fin.reduceSucc,
    add_zero,zero_add] at total
  simp only [sum_add_distrib,sum_sub_distrib, ← mul_sum] at total
  have ev (s : List (Fin 8)) (hn : s.Nodup) (hl : s.length ≤ 4) :
      (∑ x, w s x) = 1/(4 : ℝ)^s.length := by
    simpa [w,hit,cylinder,agrees,apply_ite] using (h.2 s hn hl).1 a
  have allhit (x : Word 8 4) : agrees [0, 1, 2, 3, 4, 5, 6, 7] a x = true ↔ x = a := by
    simp only [agrees,flags,List.all_eq_true,decide_eq_true_eq]
    constructor
    · intro hh
      funext i
      exact (hh i (by fin_cases i <;> decide)).symm
    · rintro rfl
      simp
  have single : (∑ x, w [0, 1, 2, 3, 4, 5, 6, 7] x) = Complex.normSq (ψ a) := by
    simpa [w,hit,agrees,apply_ite,ite_mul] using (show (∑ x, (if agrees [0,1,2,3,4,5,6,7] a x then (1 : ℝ) else 0) * Complex.normSq (ψ x)) = _ by simp [allhit,ite_mul])
  rw [single] at total
  simp (disch := decide) only [ev] at total
  norm_num at total
  linarith

private def sites {n k : ℕ} (hk : k ≤ n) : List (Fin n) :=
  List.ofFn (Fin.castLE hk)

private theorem sites_mass {n d k : ℕ} (hd : 0 < d) (hk : k ≤ n/2)
    {ψ : Word n d → ℂ} (h : IsAME ψ) (a : Word k d) :
    ∑ x ∈ (supp ψ).filter (fun x => (fun i => x (Fin.castLE (by omega : k ≤ n) i)) = a),
      Complex.normSq (ψ x) = 1/(d : ℝ)^k := by
  classical
  let hn : k ≤ n := by omega
  let extA (i : Fin n) := if h : i.val < k then a ⟨i,h⟩ else ⟨0,hd⟩
  have ev := (h.2 (sites hn) (by simp [sites,List.nodup_ofFn,Function.Injective,Fin.ext_iff])
    (by simpa [sites] using hk)).1 extA
  have eqv (x : Word n d) : agrees (sites hn) extA x = true ↔
      (fun i => x (Fin.castLE hn i)) = a := by
    constructor
    · intro ha
      funext i
      have hh := List.all_eq_true.mp ha (Fin.castLE hn i) (by simp [sites])
      exact (by simpa [extA] using (of_decide_eq_true hh).symm)
    · intro ha
      apply List.all_eq_true.mpr
      intro i hi
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hi
      simpa [flags,extA] using (congrFun ha j).symm
  simp only [sites,List.length_ofFn] at ev
  change cylinder ψ (sites hn) extA = _ at ev
  rw [← ev]
  unfold cylinder
  unfold supp
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases hx : ψ x = 0 <;> simp [hx,ite_mul,eqv]

theorem support_bound {n d k : ℕ} (hd : 0 < d) (hk : k ≤ n/2)
    {ψ : Word n d → ℂ} (h : IsAME ψ) : d^k ≤ (supp ψ).card := by
  classical
  let proj (x : Word n d) (i : Fin k) := x (Fin.castLE (by omega : k ≤ n) i)
  have lower (a : Word k d) : 1 ≤ ((supp ψ).filter (fun x => proj x = a)).card := by
    have hs := sites_mass hd hk h a
    by_contra! hh
    have hempty := card_eq_zero.mp (show ((supp ψ).filter (fun x => proj x = a)).card = 0 by omega)
    change (∑ x ∈ (supp ψ).filter (fun x => proj x = a), _) = _ at hs
    rw [hempty,sum_empty] at hs
    have : (0 : ℝ) < 1/(d : ℝ)^k := by positivity
    linarith
  have ht := sum_le_sum (s := (univ : Finset (Word k d))) (fun a _ => lower a)
  rw [← card_eq_sum_card_fiberwise (fun x (_ : x ∈ supp ψ) => mem_univ (proj x))] at ht
  simpa using ht

theorem eight_ququart_support {ψ : Word 8 4 → ℂ} (h : IsAME ψ) : 512 ≤ (supp ψ).card := by
  classical
  let proj (x : Word 8 4) (i : Fin 4) := x (Fin.castLE (by decide : 4 ≤ 8) i)
  have lower (a : Word 4 4) : 2 ≤ ((supp ψ).filter (fun x => proj x = a)).card := by
    let F := (supp ψ).filter (fun x => proj x = a)
    have hs : (∑ x ∈ F, Complex.normSq (ψ x)) = 1/(4 : ℝ)^4 :=
      sites_mass (by decide) (by decide) h a
    have hb := sum_le_sum (s := F) (fun x _ => word_probability_bound h x)
    rw [hs,sum_const,nsmul_eq_mul] at hb
    change 2 ≤ F.card
    by_contra! hh
    have hc : (F.card : ℝ) ≤ 1 := by exact_mod_cast (by omega : F.card ≤ 1)
    linarith
  have ht := sum_le_sum (s := (univ : Finset (Word 4 4))) (fun a _ => lower a)
  rw [← card_eq_sum_card_fiberwise (fun x (_ : x ∈ supp ψ) => mem_univ (proj x))] at ht
  simpa using ht

/-! ## Predicate bridges and unified exclusions -/

private theorem agrees_iff {n d : ℕ} (s : List (Fin n)) (a x : Word n d) :
    agrees s a x = true ↔ ∀ i ∈ s, a i = x i := by
  simp [agrees, flags]

private theorem reduced_eq_of_isAME {n d : ℕ} {ψ : Word n d → ℂ} (h : IsAME ψ)
    {s : List (Fin n)} (hn : s.Nodup) (hl : s.length ≤ n / 2) (a b : Word n d) :
    reduced ψ s a b = if agrees s a b then (1 / (d : ℂ) ^ s.length) else 0 := by
  by_cases hab : agrees s a b
  · simp only [hab, ite_true]
    have hdiag : reduced ψ s a b = (cylinder ψ s a : ℂ) := by
      unfold reduced cylinder
      push_cast
      apply sum_congr rfl
      intro x _
      by_cases hax : agrees s a x
      · have hfun : (fun i => if i ∈ s then b i else x i) = x := by
          funext i
          by_cases hi : i ∈ s
          · simp only [hi, ite_true]
            exact ((agrees_iff s a b).mp hab i hi).symm.trans ((agrees_iff s a x).mp hax i hi)
          · simp [hi]
        simp [hax, hfun, Complex.mul_conj]
      · simp [hax]
    rw [hdiag, (h.2 s hn hl).1 a]
    push_cast
    rfl
  · have hbf : agrees s a b = false := Bool.eq_false_iff.mpr hab
    simp [hab, (h.2 s hn hl).2 a b hbf]

private theorem swapPurity_eq_sum {n d : ℕ} (ψ : Word n d → ℂ) (s : Finset (Fin n)) :
    Shadow.swapPurity ψ s =
      ∑ u : Word n d, ∑ v : Word n d,
        conj (ψ u) * conj (ψ v) *
          ψ (fun i => if i ∈ s then v i else u i) *
          ψ (fun i => if i ∈ s then u i else v i) := by
  classical
  have hmask : ∀ x y : Shadow.Register n d,
      Shadow.maskOp d s x y =
        if y = (fun i => if i ∈ s then (x i).swap else x i) then 1 else 0 := by
    intro x y
    by_cases hy : y = (fun i => if i ∈ s then (x i).swap else x i)
    · subst hy
      simp only [ite_true]
      unfold Shadow.maskOp Shadow.productOp
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ s
      · simp [hi, Shadow.exchange]
      · simp only [hi, ite_false]
        exact Matrix.one_apply_eq (x i)
    · simp only [hy, ite_false]
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ (if i ∈ s then (x i).swap else x i) := by
        by_contra! hall
        exact hy (funext hall)
      unfold Shadow.maskOp Shadow.productOp
      apply prod_eq_zero (mem_univ i)
      by_cases his : i ∈ s
      · simp only [his, ite_true] at hi ⊢
        simp [Shadow.exchange, Ne.symm hi]
      · simp only [his, ite_false] at hi ⊢
        simp [Ne.symm hi]
  let e : Shadow.Register n d ≃ Word n d × Word n d :=
    { toFun := fun x => (fun i => (x i).1, fun i => (x i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htr : Shadow.swapPurity ψ s =
      ∑ x : Shadow.Register n d,
        conj (Shadow.twoCopies ψ x ()) *
          Shadow.twoCopies ψ (fun i => if i ∈ s then (x i).swap else x i) () := by
    simp only [Shadow.swapPurity, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fintype.sum_unique, Complex.star_def]
    calc
      ∑ y : Shadow.Register n d, (∑ x : Shadow.Register n d,
          conj (Shadow.twoCopies ψ x ()) * Shadow.maskOp d s x y) *
          Shadow.twoCopies ψ y ()
          = ∑ x : Shadow.Register n d, ∑ y : Shadow.Register n d,
              conj (Shadow.twoCopies ψ x ()) * Shadow.maskOp d s x y *
                Shadow.twoCopies ψ y () := by
            simp_rw [sum_mul]
            exact sum_comm
      _ = ∑ x : Shadow.Register n d,
            conj (Shadow.twoCopies ψ x ()) *
              Shadow.twoCopies ψ (fun i => if i ∈ s then (x i).swap else x i) () := by
            apply sum_congr rfl
            intro x _
            simp [hmask]
  rw [htr, ← e.symm.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have h1 : (fun i => ((if i ∈ s then (u i, v i).swap else (u i, v i)).1)) =
      fun i => if i ∈ s then v i else u i := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  have h2 : (fun i => ((if i ∈ s then (u i, v i).swap else (u i, v i)).2)) =
      fun i => if i ∈ s then u i else v i := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  simp only [Shadow.twoCopies, e, Equiv.coe_fn_symm_mk, map_mul, h1, h2]
  ring

private theorem swapPurity_compl {n d : ℕ} (ψ : Word n d → ℂ) (s : Finset (Fin n)) :
    Shadow.swapPurity ψ sᶜ = Shadow.swapPurity ψ s := by
  rw [swapPurity_eq_sum, swapPurity_eq_sum]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  have h1 : (fun i => if i ∈ sᶜ then v i else u i) = fun i => if i ∈ s then u i else v i := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  have h2 : (fun i => if i ∈ sᶜ then u i else v i) = fun i => if i ∈ s then v i else u i := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [h1, h2]
  ring

private theorem swapPurity_eq_of_isAME_le {n d : ℕ} {ψ : Word n d → ℂ} (h : IsAME ψ)
    (s : Finset (Fin n)) (hs : s.card ≤ n / 2) :
    Shadow.swapPurity ψ s = 1 / (d : ℂ) ^ s.card := by
  classical
  have hne : Nonempty (Word n d) := by
    by_contra! hempty
    have h0 : (∑ x : Word n d, Complex.normSq (ψ x)) = 0 := by
      rw [Fintype.sum_empty]
    linarith [h.1]
  obtain ⟨w₀⟩ := hne
  let e : Word n d ≃ ({i // i ∈ s} → Fin d) × ({i // i ∉ s} → Fin d) :=
    Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin d)
  let ext (a : {i // i ∈ s} → Fin d) (x : {i // i ∉ s} → Fin d) : Word n d :=
    e.symm (a, x)
  have hext_mem (a : {i // i ∈ s} → Fin d) (x : {i // i ∉ s} → Fin d) (i : Fin n) (hi : i ∈ s) :
      ext a x i = a ⟨i, hi⟩ := by
    simp [ext, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hext_notMem (a : {i // i ∈ s} → Fin d) (x : {i // i ∉ s} → Fin d) (i : Fin n) (hi : i ∉ s) :
      ext a x i = x ⟨i, hi⟩ := by
    simp [ext, e, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  let x₀ : {i // i ∉ s} → Fin d := fun i => w₀ i.1
  have hred (a b : {i // i ∈ s} → Fin d) :
      (∑ x : {i // i ∉ s} → Fin d, ψ (ext a x) * conj (ψ (ext b x))) =
        reduced ψ s.toList (ext a x₀) (ext b x₀) := by
    unfold reduced
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hagree (a' : {i // i ∈ s} → Fin d) (x : {i // i ∉ s} → Fin d) :
        agrees s.toList (ext a x₀) (e.symm (a', x)) = true ↔ a' = a := by
      rw [agrees_iff]
      constructor
      · intro hall
        funext ⟨i, hi⟩
        have h1 := hall i (Finset.mem_toList.mpr hi)
        rw [hext_mem a x₀ i hi, show e.symm (a', x) i = a' ⟨i, hi⟩ from hext_mem a' x i hi] at h1
        exact h1.symm
      · rintro rfl i hi
        have his := Finset.mem_toList.mp hi
        rw [hext_mem a' x₀ i his, show e.symm (a', x) i = a' ⟨i, his⟩ from hext_mem a' x i his]
    calc
      ∑ x : {i // i ∉ s} → Fin d, ψ (ext a x) * conj (ψ (ext b x))
          = ∑ x : {i // i ∉ s} → Fin d,
              if agrees s.toList (ext a x₀) (e.symm (a, x)) then
                ψ (e.symm (a, x)) * conj (ψ (fun i => if i ∈ s.toList then ext b x₀ i else e.symm (a, x) i))
              else 0 := by
            apply sum_congr rfl
            intro x _
            have hta : agrees s.toList (ext a x₀) (e.symm (a, x)) = true := (hagree a x).mpr rfl
            have hrepl : (fun i => if i ∈ s.toList then ext b x₀ i else e.symm (a, x) i) = ext b x := by
              funext i
              by_cases hi : i ∈ s
              · simp [Finset.mem_toList, hi, hext_mem]
              · simp [Finset.mem_toList, hi, show e.symm (a, x) i = x ⟨i, hi⟩ from hext_notMem a x i hi, hext_notMem]
            simp only [hta, ite_true]
            rw [hrepl]
      _ = ∑ a' : {i // i ∈ s} → Fin d, ∑ x : {i // i ∉ s} → Fin d,
            if agrees s.toList (ext a x₀) (e.symm (a', x)) then
              ψ (e.symm (a', x)) * conj (ψ (fun i => if i ∈ s.toList then ext b x₀ i else e.symm (a', x) i))
            else 0 := by
            rw [Finset.sum_eq_single a]
            · intro a' _ hne'
              apply Finset.sum_eq_zero
              intro x _
              have hf : ¬ (agrees s.toList (ext a x₀) (e.symm (a', x)) = true) := by
                rw [hagree]; exact hne'
              simp [hf]
            · intro habs; exact (habs (mem_univ a)).elim
  have hval (a b : {i // i ∈ s} → Fin d) :
      (∑ x : {i // i ∉ s} → Fin d, conj (ψ (ext a x)) * ψ (ext b x)) =
        if a = b then (1 / (d : ℂ) ^ s.card) else 0 := by
    have hconj : (∑ x : {i // i ∉ s} → Fin d, conj (ψ (ext a x)) * ψ (ext b x)) =
        conj (reduced ψ s.toList (ext a x₀) (ext b x₀)) := by
      rw [← hred a b, map_sum]
      apply sum_congr rfl
      intro x _
      simp
    rw [hconj, reduced_eq_of_isAME h (Finset.nodup_toList s) (by simpa using hs)]
    have hagree : agrees s.toList (ext a x₀) (ext b x₀) = true ↔ a = b := by
      rw [agrees_iff]
      constructor
      · intro hall
        funext ⟨i, hi⟩
        have h1 := hall i (Finset.mem_toList.mpr hi)
        rw [hext_mem a x₀ i hi, hext_mem b x₀ i hi] at h1
        exact h1
      · rintro rfl i hi
        rfl
    by_cases hab : a = b
    · have ht : agrees s.toList (ext a x₀) (ext b x₀) = true := hagree.mpr hab
      simp only [ht, ite_true]
      simp [hab]
    · have hf : ¬ (agrees s.toList (ext a x₀) (ext b x₀) = true) := by
        rw [hagree]; exact hab
      simp only [hf, hab, ite_false]
      simp
  rw [swapPurity_eq_sum, ← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hstep (a : {i // i ∈ s} → Fin d) (x : {i // i ∉ s} → Fin d)
      (b : {i // i ∈ s} → Fin d) (y : {i // i ∉ s} → Fin d) :
      conj (ψ (e.symm (a, x))) * conj (ψ (e.symm (b, y))) *
        ψ (fun i => if i ∈ s then e.symm (b, y) i else e.symm (a, x) i) *
        ψ (fun i => if i ∈ s then e.symm (a, x) i else e.symm (b, y) i) =
      (conj (ψ (ext a x)) * ψ (ext b x)) * (conj (ψ (ext b y)) * ψ (ext a y)) := by
    have h1 : (fun i => if i ∈ s then e.symm (b, y) i else e.symm (a, x) i) = ext b x := by
      funext i; by_cases hi : i ∈ s
      · simp [hi, show e.symm (b, y) i = b ⟨i, hi⟩ from hext_mem b y i hi, hext_mem]
      · simp [hi, show e.symm (a, x) i = x ⟨i, hi⟩ from hext_notMem a x i hi, hext_notMem]
    have h2 : (fun i => if i ∈ s then e.symm (a, x) i else e.symm (b, y) i) = ext a y := by
      funext i; by_cases hi : i ∈ s
      · simp [hi, show e.symm (a, x) i = a ⟨i, hi⟩ from hext_mem a x i hi, hext_mem]
      · simp [hi, show e.symm (b, y) i = y ⟨i, hi⟩ from hext_notMem b y i hi, hext_notMem]
    rw [h1, h2]
    change (conj (ψ (ext a x)) * conj (ψ (ext b y)) * ψ (ext b x) * ψ (ext a y)) = _
    ring
  simp_rw [hstep]
  calc
    ∑ a, ∑ x, ∑ b, ∑ y,
        (conj (ψ (ext a x)) * ψ (ext b x)) * (conj (ψ (ext b y)) * ψ (ext a y))
        = ∑ a, ∑ b,
            (∑ x, conj (ψ (ext a x)) * ψ (ext b x)) *
            (∑ y, conj (ψ (ext b y)) * ψ (ext a y)) := by
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
          apply sum_congr rfl
          intro b _
          simp_rw [sum_mul, mul_sum]
    _ = ∑ a : {i // i ∈ s} → Fin d, ∑ b : {i // i ∈ s} → Fin d,
          (if a = b then (1 / (d : ℂ) ^ s.card) else 0) *
          (if b = a then (1 / (d : ℂ) ^ s.card) else 0) := by
          simp_rw [hval]
    _ = ∑ _a : {i // i ∈ s} → Fin d, (1 / (d : ℂ) ^ s.card) * (1 / (d : ℂ) ^ s.card) := by
          apply sum_congr rfl
          intro a _
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [hba]
          · intro habs; exact (habs (mem_univ a)).elim
    _ = 1 / (d : ℂ) ^ s.card := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
          by_cases hd : (d : ℂ) ^ s.card = 0
          · have hs0 : s.card = 0 := by
              by_contra hne0
              have hd0 : d = 0 := by
                have := eq_zero_of_pow_eq_zero hd
                exact_mod_cast this
              subst hd0
              have hn0 : 0 < n := by omega
              exact Fin.elim0 (w₀ ⟨0, hn0⟩)
            simp [hs0] at hd
          · push_cast
            field_simp [hd]

/-- Bridge 1: Any `IsAME` state has flat subsystem purities (`Shadow.FlatPurities`). -/
theorem isAME_imp_flatPurities {n d : ℕ} {ψ : Word n d → ℂ} (h : IsAME ψ) :
    Shadow.FlatPurities ψ := by
  intro s
  by_cases hs : s.card ≤ n / 2
  · have hmin : min s.card (n - s.card) = s.card := by omega
    rw [hmin]
    exact swapPurity_eq_of_isAME_le h s hs
  · have hsc : sᶜ.card ≤ n / 2 := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hmin : min s.card (n - s.card) = sᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [hmin, ← swapPurity_compl]
    exact swapPurity_eq_of_isAME_le h sᶜ hsc

/-- Unified shadow exclusion for `IsAME` at 4, 8, and 10 qubits. -/
theorem no_ame_qubits_4_8_10 :
    (∀ ψ : Word 4 2 → ℂ, ¬ IsAME ψ) ∧
    (∀ ψ : Word 8 2 → ℂ, ¬ IsAME ψ) ∧
    (∀ ψ : Word 10 2 → ℂ, ¬ IsAME ψ) :=
  ⟨fun _ h => Shadow.shadow_exclusions.1 _ (isAME_imp_flatPurities h),
   fun _ h => Shadow.shadow_exclusions.2.1 _ (isAME_imp_flatPurities h),
   fun _ h => Shadow.shadow_exclusions.2.2 _ (isAME_imp_flatPurities h)⟩

/-- Convert a 4-qubit word state to `FourQubits.State`. -/
def toFourQubitState (ψ : Word 4 2 → ℂ) : FourQubits.State :=
  fun b0 b1 b2 b3 => ψ ![b0, b1, b2, b3]

private def indexToWord (i : FourQubits.Index) : Word 4 2 :=
  ![Fin.ofNat 2 i.val, Fin.ofNat 2 (i.val / 2), Fin.ofNat 2 (i.val / 4), Fin.ofNat 2 (i.val / 8)]

private def wordToIndex (w : Word 4 2) : FourQubits.Index :=
  Fin.ofNat 16 ((w 0).val + 2 * (w 1).val + 4 * (w 2).val + 8 * (w 3).val)

private theorem amplitudes_toFourQubitState (ψ : Word 4 2 → ℂ) (i : FourQubits.Index) :
    FourQubits.amplitudes (toFourQubitState ψ) i = ψ (indexToWord i) := rfl

private def indexWordEquiv : FourQubits.Index ≃ Word 4 2 :=
  ⟨indexToWord, wordToIndex, by decide +kernel, by decide +kernel⟩

private theorem fourQubits_cut_density_eq {ψ : Word 4 2 → ℂ} (h : IsAME ψ)
    (C : FourQubits.Cut) (hcols : 0 < C.cols) (s : List (Fin 4))
    (hn : s.Nodup) (hl : s.length = 2)
    (hagree : ∀ (i r : Fin C.rows) (k : Fin C.cols),
      agrees s (indexToWord (C.index (i, ⟨0, hcols⟩))) (indexToWord (C.index (r, k))) =
        decide (i = r))
    (hsubst : ∀ (i j : Fin C.rows) (k : Fin C.cols),
      (fun p => if p ∈ s then indexToWord (C.index (j, ⟨0, hcols⟩)) p
        else indexToWord (C.index (i, k)) p) = indexToWord (C.index (j, k))) :
    FourQubits.density (FourQubits.flatten C (FourQubits.amplitudes (toFourQubitState ψ))) =
      (1 / 4 : ℂ) • 1 := by
  ext i j
  let k0 : Fin C.cols := ⟨0, hcols⟩
  let a := indexToWord (C.index (i, k0))
  let b := indexToWord (C.index (j, k0))
  have hred := reduced_eq_of_isAME h hn (by omega) a b
  have hred_sum : reduced ψ s a b =
      FourQubits.density (FourQubits.flatten C (FourQubits.amplitudes (toFourQubitState ψ))) i j := by
    unfold reduced
    rw [← (C.index.trans indexWordEquiv).sum_comp]
    simp only [Equiv.trans_apply, Fintype.sum_prod_type]
    change ∑ r : Fin C.rows, ∑ k : Fin C.cols,
        (if agrees s a (indexToWord (C.index (r, k))) then
          ψ (indexToWord (C.index (r, k))) *
            conj (ψ (fun p => if p ∈ s then b p else indexToWord (C.index (r, k)) p))
        else 0) = _
    have hinner : ∀ r : Fin C.rows,
        (∑ k : Fin C.cols,
          if agrees s a (indexToWord (C.index (r, k))) then
            ψ (indexToWord (C.index (r, k))) *
              conj (ψ (fun p => if p ∈ s then b p else indexToWord (C.index (r, k)) p))
          else 0) =
        if i = r then
          ∑ k : Fin C.cols,
            ψ (indexToWord (C.index (i, k))) * conj (ψ (indexToWord (C.index (j, k))))
        else 0 := by
      intro r
      by_cases hir : i = r
      · subst hir
        simp only [ite_true]
        apply Finset.sum_congr rfl
        intro k _
        rw [show agrees s a (indexToWord (C.index (i, k))) = true by simpa [a, k0] using hagree i i k]
        simp only [ite_true, b, k0, hsubst i j k]
      · simp only [hir, ite_false]
        apply Finset.sum_eq_zero
        intro k _
        rw [show agrees s a (indexToWord (C.index (r, k))) = false by
          simpa [a, k0, hir] using hagree i r k]
        simp
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp [FourQubits.density, FourQubits.flatten, Matrix.mul_apply, Matrix.conjTranspose_apply,
      amplitudes_toFourQubitState]
  rw [← hred_sum, hred, hl]
  have hab : agrees s a b = decide (i = j) := by simpa [a, b, k0] using hagree i j k0
  rw [hab]
  by_cases hij : i = j
  · subst hij
    simp
    norm_num
  · simp [hij]

/-- Bridge 2: Any 4-qubit `IsAME` state satisfies `FourQubits.IsAbsolutelyMaximal`,
proved directly from normalization and the three `2|2` balanced-cut marginals. -/
theorem isAME_imp_fourQubits {ψ : Word 4 2 → ℂ} (h : IsAME ψ) :
    FourQubits.IsAbsolutelyMaximal (toFourQubitState ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [amplitudes_toFourQubitState, indexWordEquiv] using
      (indexWordEquiv.sum_comp (fun x => Complex.normSq (ψ x))).trans h.1
  · exact fourQubits_cut_density_eq h FourQubits.cut3 (by decide) [0, 1]
      (by decide) rfl (by decide +kernel) (by decide +kernel)
  · exact fourQubits_cut_density_eq h FourQubits.cut5 (by decide) [0, 2]
      (by decide) rfl (by decide +kernel) (by decide +kernel)
  · exact fourQubits_cut_density_eq h FourQubits.cut9 (by decide) [0, 3]
      (by decide) rfl (by decide +kernel) (by decide +kernel)

/-- Equivalence between `Scott.Sites t = Fin t ⊕ Fin (t + 4)` and `Fin (2 * t + 4)`. -/
def sitesEquiv (t : ℕ) : Scott.Sites t ≃ Fin (2 * t + 4) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Convert a `(2t + 4)`-qubit word state to a `Scott.Column (Scott.Sites t)`. -/
def toScottColumn {t : ℕ} (ψ : Word (2 * t + 4) 2 → ℂ) : Scott.Column (Scott.Sites t) :=
  fun x _ => ψ (x ∘ (sitesEquiv t).symm)

/-- Bridge 3: Any `(2t + 4)`-qubit `IsAME` state has maximally mixed marginals through
`t + 2` in the Pauli-observable formulation `Scott.UniformThrough`. -/
theorem isAME_imp_uniformThrough {t : ℕ} {ψ : Word (2 * t + 4) 2 → ℂ} (h : IsAME ψ) :
    Scott.UniformThrough (toScottColumn ψ) (t + 2) := by
  classical
  intro s hs A hA
  let eS := sitesEquiv t
  let s' : Finset (Fin (2 * t + 4)) := s.map eS.toEmbedding
  have hs' : s'.card ≤ (2 * t + 4) / 2 := by
    rw [Finset.card_map]
    omega
  let eqSplit : (Scott.Sites t → Fin 2) ≃ ({i // i ∈ s} → Fin 2) × ({i // i ∉ s} → Fin 2) :=
    Equiv.piEquivPiSubtypeProd (· ∈ s) (fun _ => Fin 2)
  let ext (a : {i // i ∈ s} → Fin 2) (u : {i // i ∉ s} → Fin 2) : Scott.Sites t → Fin 2 :=
    eqSplit.symm (a, u)
  have hext_mem (a : {i // i ∈ s} → Fin 2) (u : {i // i ∉ s} → Fin 2) (i : Scott.Sites t) (hi : i ∈ s) :
      ext a u i = a ⟨i, hi⟩ := by
    simp [ext, eqSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  have hext_notMem (a : {i // i ∈ s} → Fin 2) (u : {i // i ∉ s} → Fin 2) (i : Scott.Sites t) (hi : i ∉ s) :
      ext a u i = u ⟨i, hi⟩ := by
    simp [ext, eqSplit, Equiv.piEquivPiSubtypeProd_symm_apply, hi]
  let u₀ : {i // i ∉ s} → Fin 2 := fun _ => 0
  have hobs (a b : {i // i ∈ s} → Fin 2) (u w : {i // i ∉ s} → Fin 2) :
      Scott.observable A (ext a u) (ext b w) =
        (∏ i : {i // i ∈ s}, A i (a i) (b i)) * (if u = w then 1 else 0) := by
    unfold Scott.observable
    rw [← Finset.prod_mul_prod_compl s]
    have h1 : (∏ i ∈ s, A i (ext a u i) (ext b w i)) = ∏ i : {i // i ∈ s}, A i (a i) (b i) := by
      rw [← Finset.prod_coe_sort s]
      apply prod_congr rfl
      intro i _
      rw [hext_mem a u i.1 i.2, hext_mem b w i.1 i.2]
    have h2 : (∏ i ∈ sᶜ, A i (ext a u i) (ext b w i)) = if u = w then 1 else 0 := by
      by_cases huw : u = w
      · subst huw
        simp only [ite_true]
        apply prod_eq_one
        intro i hi
        have hni : i ∉ s := mem_compl.mp hi
        rw [hA i hni, hext_notMem a u i hni, hext_notMem b u i hni]
        exact Matrix.one_apply_eq (u ⟨i, hni⟩)
      · simp only [huw, ite_false]
        obtain ⟨⟨i, hni⟩, hne⟩ : ∃ i : {i // i ∉ s}, u i ≠ w i := by
          by_contra! hall
          exact huw (funext hall)
        apply prod_eq_zero (mem_compl.mpr hni)
        rw [hA i hni, hext_notMem a u i hni, hext_notMem b w i hni, Matrix.one_apply_ne hne]
    rw [h1, h2]
  have hred (a b : {i // i ∈ s} → Fin 2) :
      (∑ u : {i // i ∉ s} → Fin 2,
          conj (toScottColumn ψ (ext a u) ()) * toScottColumn ψ (ext b u) ()) =
        if a = b then (1 / (2 : ℂ) ^ s.card) else 0 := by
    let wa : Word (2 * t + 4) 2 := ext a u₀ ∘ eS.symm
    let wb : Word (2 * t + 4) 2 := ext b u₀ ∘ eS.symm
    have hsum :
        (∑ u : {i // i ∉ s} → Fin 2,
            toScottColumn ψ (ext a u) () * conj (toScottColumn ψ (ext b u) ())) =
          reduced ψ s'.toList wa wb := by
      unfold reduced
      let eW : Word (2 * t + 4) 2 ≃ ({i // i ∈ s} → Fin 2) × ({i // i ∉ s} → Fin 2) :=
        (Equiv.arrowCongr eS.symm (Equiv.refl (Fin 2))).trans eqSplit
      have heW_symm (a' : {i // i ∈ s} → Fin 2) (u : {i // i ∉ s} → Fin 2) :
          eW.symm (a', u) = ext a' u ∘ eS.symm := rfl
      rw [← eW.symm.sum_comp, Fintype.sum_prod_type]
      have hagree (a' : {i // i ∈ s} → Fin 2) (u : {i // i ∉ s} → Fin 2) :
          agrees s'.toList wa (eW.symm (a', u)) = true ↔ a' = a := by
        rw [agrees_iff]
        constructor
        · intro hall
          funext ⟨i, hi⟩
          have hmem : eS i ∈ s'.toList := Finset.mem_toList.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
          have h1 := hall (eS i) hmem
          simp only [wa, heW_symm, Function.comp_apply, Equiv.symm_apply_apply] at h1
          rw [hext_mem a u₀ i hi, hext_mem a' u i hi] at h1
          exact h1.symm
        · rintro rfl j hj
          have hmem := Finset.mem_toList.mp hj
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hmem
          simp only [wa, heW_symm, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
          rw [hext_mem a' u₀ i hi, hext_mem a' u i hi]
      rw [Finset.sum_eq_single a]
      · apply sum_congr rfl
        intro u _
        have hta : agrees s'.toList wa (eW.symm (a, u)) = true := (hagree a u).mpr rfl
        have hrepl : (fun j => if j ∈ s'.toList then wb j else eW.symm (a, u) j) = ext b u ∘ eS.symm := by
          funext j
          by_cases hj : eS.symm j ∈ s
          · have hmem : j ∈ s'.toList := by
              rw [Finset.mem_toList]
              exact Finset.mem_map.mpr ⟨eS.symm j, hj, by simp⟩
            simp only [hmem, ite_true, wb, Function.comp_apply]
            rw [hext_mem b u₀ (eS.symm j) hj, hext_mem b u (eS.symm j) hj]
          · have hmem : j ∉ s'.toList := by
              rw [Finset.mem_toList, Finset.mem_map]
              rintro ⟨i, hi, hij⟩
              have : i = eS.symm j := by rw [← hij]; simp
              subst this
              exact hj hi
            simp only [hmem, ite_false, heW_symm, Function.comp_apply]
            rw [hext_notMem a u (eS.symm j) hj, hext_notMem b u (eS.symm j) hj]
        simp only [hta, ite_true]
        rw [hrepl]
        rfl
      · intro a' _ hne'
        apply Finset.sum_eq_zero
        intro u _
        have hf : ¬ (agrees s'.toList wa (eW.symm (a', u)) = true) := by
          rw [hagree]; exact hne'
        simp [hf]
      · intro habs; exact (habs (mem_univ a)).elim
    have hconj :
        (∑ u : {i // i ∉ s} → Fin 2,
            conj (toScottColumn ψ (ext a u) ()) * toScottColumn ψ (ext b u) ()) =
          conj (reduced ψ s'.toList wa wb) := by
      rw [← hsum, map_sum]
      apply sum_congr rfl
      intro u _
      simp
    rw [hconj, reduced_eq_of_isAME h (Finset.nodup_toList s') (by simpa using hs')]
    have hagree : agrees s'.toList wa wb = true ↔ a = b := by
      rw [agrees_iff]
      constructor
      · intro hall
        funext ⟨i, hi⟩
        have hmem : eS i ∈ s'.toList := Finset.mem_toList.mpr (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
        have h1 := hall (eS i) hmem
        simp only [wa, wb, Function.comp_apply, Equiv.symm_apply_apply] at h1
        rw [hext_mem a u₀ i hi, hext_mem b u₀ i hi] at h1
        exact h1
      · rintro rfl j hj
        rfl
    have hlen : s'.toList.length = s.card := by simp [s']
    rw [hlen]
    by_cases hab : a = b
    · have ht : agrees s'.toList wa wb = true := hagree.mpr hab
      simp only [ht, hab, ite_true]
      norm_num [conj_two]
    · have hf : ¬ (agrees s'.toList wa wb = true) := by
        rw [hagree]; exact hab
      simp only [hf, hab, ite_false]
      simp
  have hexp :
      ((toScottColumn ψ)ᴴ * Scott.observable A * toScottColumn ψ) () () =
        ∑ x : Scott.Sites t → Fin 2, ∑ y : Scott.Sites t → Fin 2,
          conj (toScottColumn ψ x ()) * Scott.observable A x y * toScottColumn ψ y () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, sum_mul]
    exact sum_comm
  rw [hexp, ← eqSplit.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [← eqSplit.symm.sum_comp, Fintype.sum_prod_type]
  change ∑ a, ∑ u, ∑ b, ∑ w,
      conj (toScottColumn ψ (ext a u) ()) * Scott.observable A (ext a u) (ext b w) *
        toScottColumn ψ (ext b w) () = _
  simp_rw [hobs]
  calc
    ∑ a, ∑ u, ∑ b, ∑ w,
        conj (toScottColumn ψ (ext a u) ()) *
          ((∏ i : {i // i ∈ s}, A i (a i) (b i)) * (if u = w then 1 else 0)) *
          toScottColumn ψ (ext b w) ()
        = ∑ a, ∑ b, (∏ i : {i // i ∈ s}, A i (a i) (b i)) *
            (∑ u, conj (toScottColumn ψ (ext a u) ()) * toScottColumn ψ (ext b u) ()) := by
          apply sum_congr rfl
          intro a _
          rw [sum_comm]
          apply sum_congr rfl
          intro b _
          rw [mul_sum]
          apply sum_congr rfl
          intro u _
          rw [Finset.sum_eq_single u]
          · simp; ring
          · intro w _ hwu; simp [Ne.symm hwu]
          · intro habs; exact (habs (mem_univ u)).elim
    _ = ∑ a : {i // i ∈ s} → Fin 2,
          (∏ i : {i // i ∈ s}, A i (a i) (a i)) * (1 / (2 : ℂ) ^ s.card) := by
          simp_rw [hred]
          apply sum_congr rfl
          intro a _
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro habs; exact (habs (mem_univ a)).elim
    _ = (∏ i : {i // i ∈ s}, (A i).trace) * (1 / (2 : ℂ) ^ s.card) := by
          rw [← sum_mul]
          congr 1
          exact (Fintype.prod_sum (fun (i : {i // i ∈ s}) (c : Fin 2) => A i.1 c c)).symm
    _ = ∏ i : {i // i ∈ s}, (A i).trace / 2 := by
          rw [Finset.prod_div_distrib, Finset.prod_const, card_univ, Fintype.card_coe]
          ring
    _ = ∏ i : Scott.Sites t, (A i).trace / 2 := by
          rw [← Finset.prod_mul_prod_compl s]
          have hcomp : (∏ i ∈ sᶜ, (A i).trace / 2) = 1 := by
            apply prod_eq_one
            intro i hi
            rw [hA i (mem_compl.mp hi)]
            norm_num [Matrix.trace_one]
          rw [hcomp, mul_one, ← Finset.prod_coe_sort s]

/-- Unified Scott exclusion: no `(2t + 4)`-qubit `IsAME` state exists for `t ≥ 2` (even `n ≥ 8`). -/
theorem no_even_qubit_ame_ge_eight {t : ℕ} (ht : 2 ≤ t) (ψ : Word (2 * t + 4) 2 → ℂ) :
    ¬ IsAME ψ := by
  intro h
  have hle := Scott.even_qubit_bound (toScottColumn ψ) (isAME_imp_uniformThrough h)
  omega

/-- Unified even-qubit AME exclusion: no `AME(n, 2)` state exists for any even `n ≥ 4` with `n ≠ 6`. -/
theorem no_even_qubit_ame_except_six {n : ℕ} (heven : 2 ∣ n) (h4 : 4 ≤ n) (h6 : n ≠ 6)
    (ψ : Word n 2 → ℂ) : ¬ IsAME ψ := by
  rcases heven with ⟨k, rfl⟩
  by_cases hk : k = 2
  · subst hk
    exact no_ame_qubits_4_8_10.1 ψ
  · have ht : 2 ≤ k - 2 := by omega
    have hn : 2 * k = 2 * (k - 2) + 4 := by omega
    intro h
    exact no_even_qubit_ame_ge_eight ht (fun w => ψ (w ∘ (finCongr hn))) (by
      have hcast : ∀ (m : ℕ) (hm : 2 * k = m),
          ∀ (φ : Word m 2 → ℂ), (∀ w, φ w = ψ (w ∘ finCongr hm)) → IsAME φ := by
        rintro m rfl φ hφ
        have : φ = ψ := funext fun w => by simpa using hφ w
        rwa [this]
      exact hcast (2 * (k - 2) + 4) hn _ (fun _ => rfl))

/-! ## Positive non-vacuity controls -/

/-- Positive control for `IsMUB`: the three Pauli eigenbases form a complete MUB triple in `d = 2`. -/
theorem mub_two_three_exists : ∃ B : Fin 3 → Fin 2 → Fin 2 → ℂ, IsMUB B := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hrc : conj r = r := by simp [r]
  have hr2 : r ^ 2 = 1 / 2 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    dsimp only [r]
    rw [inv_pow, hs]
    norm_num
  have hr4 : r ^ 4 = 1 / 4 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hr2]
    norm_num
  let B : Fin 3 → Fin 2 → Fin 2 → ℂ :=
    ![![![1, 0], ![0, 1]],
      ![![r, r], ![r, -r]],
      ![![r, r * Complex.I], ![r, -(r * Complex.I)]]]
  refine ⟨B, ?_, ?_⟩
  · intro a i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [B, pairing, Fin.sum_univ_two, hrc] <;>
      ring_nf <;> norm_num [hr2, hr4]
  · intro a b hab i j
    fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | (
      fin_cases i <;> fin_cases j <;>
      simp [B, pairing, Fin.sum_univ_two, hrc] <;>
      ring_nf <;> norm_num [hr2, hr4])

/-- Positive control for `SignHadamard`: the Sylvester Hadamard matrix `H_4`. -/
theorem signHadamard_four_exists : ∃ H : Fin 4 → Fin 4 → ℤ, SignHadamard H :=
  ⟨![![1, 1, 1, 1], ![1, -1, 1, -1], ![1, 1, -1, -1], ![1, -1, -1, 1]],
    by decide, by decide⟩

/-- Positive control for `IsAME`: the two-qubit Bell state `(1/√2)(|00⟩ + |11⟩)`. -/
theorem bell_isAME : ∃ ψ : Word 2 2 → ℂ, IsAME ψ := by
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hnorm : Complex.normSq r = 1 / 2 := by
    simp only [r, Complex.normSq_inv, Complex.normSq_ofReal]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let ψ : Word 2 2 → ℂ := fun w => if w 0 = w 1 then r else 0
  have heq : ∀ f : Word 2 2 → ℝ,
      (∑ x : Word 2 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e : Fin 2 × Fin 2 ≃ Word 2 2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun w => (w 0, w 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by funext i; fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp [e, Fin.sum_univ_two]
    ring
  have heqC : ∀ f : Word 2 2 → ℂ,
      (∑ x : Word 2 2, f x) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    let e : Fin 2 × Fin 2 ≃ Word 2 2 :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun w => (w 0, w 1)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun w => by funext i; fin_cases i <;> rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp [e, Fin.sum_univ_two]
    ring
  refine ⟨ψ, ?_, ?_⟩
  · rw [heq]
    norm_num [ψ, hnorm]
  · intro s _ hl
    match s with
    | [] =>
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · unfold cylinder
        rw [heq]
        norm_num [agrees, ψ, hnorm]
      · simp [agrees] at hab
    | [p] =>
      refine ⟨fun a => ?_, fun a b hab => ?_⟩
      · unfold cylinder
        rw [heq]
        fin_cases p
        · have ha : a 0 = 0 ∨ a 0 = 1 := by omega
          rcases ha with ha | ha <;> simp [agrees, flags, ψ, ha, hnorm]
        · have ha : a 1 = 0 ∨ a 1 = 1 := by omega
          rcases ha with ha | ha <;> simp [agrees, flags, ψ, ha, hnorm]
      · unfold reduced
        rw [heqC]
        fin_cases p
        · have hne : a 0 ≠ b 0 := by simpa [agrees, flags] using hab
          have ha : a 0 = 0 ∨ a 0 = 1 := by omega
          have hb : b 0 = 0 ∨ b 0 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp [agrees, flags, ψ, ha, hb] at hne ⊢
        · have hne : a 1 ≠ b 1 := by simpa [agrees, flags] using hab
          have ha : a 1 = 0 ∨ a 1 = 1 := by omega
          have hb : b 1 = 0 ∨ b 1 = 1 := by omega
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            simp [agrees, flags, ψ, ha, hb] at hne ⊢
    | _ :: _ :: _ =>
      simp at hl

/-- Positive control for `Shadow.FlatPurities`, obtained directly from `bell_isAME` via Bridge 1. -/
theorem bell_flatPurities : ∃ ψ : Word 2 2 → ℂ, Shadow.FlatPurities ψ :=
  let ⟨ψ, hψ⟩ := bell_isAME
  ⟨ψ, isAME_imp_flatPurities hψ⟩

/-- Positive control for `Scott.UniformThrough`: the 4-qubit GHZ state on `Sites 0`
has maximally mixed 1-qubit marginals (`UniformThrough v 1`). -/
theorem uniformThrough_nonempty : ∃ v : Scott.Column (Scott.Sites 0), Scott.UniformThrough v 1 := by
  classical
  let r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  have hr2 : conj r * r = 1 / 2 := by
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hs
      norm_num at hs
    dsimp only [r]
    simp only [map_inv₀, Complex.conj_ofReal]
    rw [← mul_inv, hs]
    norm_num
  let c0 : Scott.Sites 0 → Fin 2 := fun _ => 0
  let c1 : Scott.Sites 0 → Fin 2 := fun _ => 1
  have hc01 : c0 ≠ c1 := by
    intro h
    have := congrFun h (.inr 0)
    simp [c0, c1] at this
  let v : Scott.Column (Scott.Sites 0) := fun x _ => if x = c0 ∨ x = c1 then r else 0
  refine ⟨v, ?_⟩
  intro s hs A hA
  have hexp :
      (vᴴ * Scott.observable A * v) () () =
        ∑ x : Scott.Sites 0 → Fin 2, ∑ y : Scott.Sites 0 → Fin 2,
          conj (v x ()) * Scott.observable A x y * v y () := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, sum_mul]
    exact sum_comm
  rw [hexp]
  have hcollapse :
      (∑ x : Scott.Sites 0 → Fin 2, ∑ y : Scott.Sites 0 → Fin 2,
          conj (v x ()) * Scott.observable A x y * v y ()) =
        conj r * Scott.observable A c0 c0 * r + conj r * Scott.observable A c1 c1 * r := by
    have hinner (x : Scott.Sites 0 → Fin 2) :
        (∑ y : Scott.Sites 0 → Fin 2, conj (v x ()) * Scott.observable A x y * v y ()) =
          if x = c0 ∨ x = c1 then
            conj r * Scott.observable A x c0 * r + conj r * Scott.observable A x c1 * r
          else 0 := by
      by_cases hx : x = c0 ∨ x = c1
      · simp only [hx, ite_true]
        rw [Finset.sum_eq_add c0 c1 hc01]
        · simp [v, hx]
        · intro y _ ⟨hy0, hy1⟩
          simp [v, hy0, hy1]
        · intro habs; exact (habs (mem_univ c0)).elim
        · intro habs; exact (habs (mem_univ c1)).elim
      · simp [v, hx]
    simp_rw [hinner]
    rw [Finset.sum_eq_add c0 c1 hc01]
    · have hcross01 : Scott.observable A c0 c1 = 0 := by
        have hlt : s.card < Fintype.card (Scott.Sites 0) := by
          simp only [Scott.Sites, Fintype.card_sum, Fintype.card_fin]
          omega
        obtain ⟨q, hq⟩ : ∃ q : Scott.Sites 0, q ∉ s := by
          by_contra! hall
          have hsub : (univ : Finset (Scott.Sites 0)) ⊆ s := fun q _ => hall q
          have := Finset.card_le_card hsub
          rw [card_univ] at this
          omega
        unfold Scott.observable
        apply prod_eq_zero (mem_univ q)
        rw [hA q hq]
        simp [c0, c1]
      have hcross10 : Scott.observable A c1 c0 = 0 := by
        have hlt : s.card < Fintype.card (Scott.Sites 0) := by
          simp only [Scott.Sites, Fintype.card_sum, Fintype.card_fin]
          omega
        obtain ⟨q, hq⟩ : ∃ q : Scott.Sites 0, q ∉ s := by
          by_contra! hall
          have hsub : (univ : Finset (Scott.Sites 0)) ⊆ s := fun q _ => hall q
          have := Finset.card_le_card hsub
          rw [card_univ] at this
          omega
        unfold Scott.observable
        apply prod_eq_zero (mem_univ q)
        rw [hA q hq]
        simp [c0, c1]
      simp [hcross01, hcross10]
    · intro x _ ⟨hx0, hx1⟩
      simp [hx0, hx1]
    · intro habs; exact (habs (mem_univ c0)).elim
    · intro habs; exact (habs (mem_univ c1)).elim
  rw [hcollapse]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
  · have hse : s = ∅ := Finset.card_eq_zero.mp h0
    subst hse
    have hobs0 : Scott.observable A c0 c0 = 1 := by
      unfold Scott.observable
      apply prod_eq_one; intro i _; rw [hA i (notMem_empty i)]; simp
    have hobs1 : Scott.observable A c1 c1 = 1 := by
      unfold Scott.observable
      apply prod_eq_one; intro i _; rw [hA i (notMem_empty i)]; simp
    have hrhs : (∏ i : Scott.Sites 0, (A i).trace / 2) = 1 := by
      apply prod_eq_one; intro i _; rw [hA i (notMem_empty i)]; norm_num [Matrix.trace_one]
    rw [hobs0, hobs1, hrhs]
    calc
      conj r * 1 * r + conj r * 1 * r = 2 * (conj r * r) := by ring
      _ = 1 := by rw [hr2]; norm_num
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hobs0 : Scott.observable A c0 c0 = A p 0 0 := by
      unfold Scott.observable
      rw [Finset.prod_eq_single p]
      · intro i _ hip; rw [hA i (by simp [hip])]; simp
      · intro habs; exact (habs (mem_univ p)).elim
    have hobs1 : Scott.observable A c1 c1 = A p 1 1 := by
      unfold Scott.observable
      rw [Finset.prod_eq_single p]
      · intro i _ hip; rw [hA i (by simp [hip])]; simp
      · intro habs; exact (habs (mem_univ p)).elim
    have hrhs : (∏ i : Scott.Sites 0, (A i).trace / 2) = (A p).trace / 2 := by
      rw [Finset.prod_eq_single p]
      · intro i _ hip; rw [hA i (by simp [hip])]; norm_num [Matrix.trace_one]
      · intro habs; exact (habs (mem_univ p)).elim
    rw [hobs0, hobs1, hrhs]
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    calc
      conj r * A p 0 0 * r + conj r * A p 1 1 * r = (conj r * r) * (A p 0 0 + A p 1 1) := by ring
      _ = (A p 0 0 + A p 1 1) / 2 := by rw [hr2]; ring

end
end QuantumMubAme
