import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace SumOfSquaresGaussianLagrangeCore

def IsSumTwoSq (n : ℕ) : Prop :=
  ∃ a b : ℕ, a ^ 2 + b ^ 2 = n

def IsSumThreeSq (n : ℕ) : Prop :=
  ∃ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = n

def IsSumFourSq (n : ℕ) : Prop :=
  ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n

theorem brahmagupta_fibonacci_int (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

theorem brahmagupta_fibonacci_int_alt (a b c d : ℤ) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) =
      (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 := by
  ring

private theorem twoSq_of_int {n : ℕ} (x y : ℤ) (h : x ^ 2 + y ^ 2 = (n : ℤ)) :
    IsSumTwoSq n := by
  refine ⟨x.natAbs, y.natAbs, ?_⟩
  zify
  simpa only [Int.natCast_natAbs, sq_abs] using h

theorem isSumTwoSq_mul {m n : ℕ} (hm : IsSumTwoSq m) (hn : IsSumTwoSq n) :
    IsSumTwoSq (m * n) := by
  obtain ⟨a, b, rfl⟩ := hm
  obtain ⟨c, d, rfl⟩ := hn
  apply twoSq_of_int ((a : ℤ) * c - (b : ℤ) * d) ((a : ℤ) * d + (b : ℤ) * c)
  push_cast
  exact (brahmagupta_fibonacci_int a b c d).symm

theorem isSumTwoSq_sq_mul (m : ℕ) {n : ℕ} (hn : IsSumTwoSq n) :
    IsSumTwoSq (m ^ 2 * n) :=
  isSumTwoSq_mul ⟨m, 0, by simp⟩ hn

theorem isSumTwoSq_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, IsSumTwoSq (f i)) : IsSumTwoSq (∏ i ∈ s, f i) :=
  s.prod_induction f IsSumTwoSq (fun _ _ => isSumTwoSq_mul) ⟨1, 0, rfl⟩ h

theorem gaussianInt_norm_eq_sum_two_sq (z : GaussianInt) :
    z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [Zsqrtd.norm_def]
  ring

theorem gaussianInt_norm_isSumTwoSq (z : GaussianInt) : IsSumTwoSq z.norm.natAbs := by
  refine ⟨z.re.natAbs, z.im.natAbs, ?_⟩
  simpa only [pow_two] using (GaussianInt.natAbs_norm_eq z).symm

theorem isSumTwoSq_iff_gaussianInt_norm (n : ℕ) :
    IsSumTwoSq n ↔ ∃ z : GaussianInt, z.norm = (n : ℤ) := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨⟨a, b⟩, ?_⟩
    rw [gaussianInt_norm_eq_sum_two_sq]
    push_cast
    rfl
  · rintro ⟨z, hz⟩
    exact twoSq_of_int z.re z.im ((gaussianInt_norm_eq_sum_two_sq z).symm.trans hz)

theorem gaussianInt_norm_mul (z w : GaussianInt) :
    (z * w).norm = z.norm * w.norm :=
  Zsqrtd.norm_mul z w

private theorem sq_mod_four (x : ℕ) : x ^ 2 % 4 = x % 2 := by
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  have h : x % 2 = (x % 4) % 2 := by omega
  rw [h, Nat.pow_mod]
  interval_cases x % 4 <;> decide

theorem not_isSumTwoSq_of_mod_four_eq_three {n : ℕ} (hn : n % 4 = 3) :
    ∀ a b : ℕ, a ^ 2 + b ^ 2 ≠ n := by
  intro a b
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  omega

theorem not_isSumTwoSq_mod_four {n : ℕ} (hn : n % 4 = 3) : ¬ IsSumTwoSq n := by
  rintro ⟨a, b, h⟩
  exact not_isSumTwoSq_of_mod_four_eq_three hn a b h

theorem prime_mod_four_eq_three_dvd_sum_two_sq {q a b : ℕ} (hq : q.Prime)
    (hmod : q % 4 = 3) (hd : q ∣ a ^ 2 + b ^ 2) : q ∣ a ∧ q ∣ b := by
  let : Fact q.Prime := ⟨hq⟩
  have hz := (ZMod.natCast_eq_zero_iff (a ^ 2 + b ^ 2) q).2 hd
  push_cast at hz
  have hab : (a : ZMod q) ^ 2 = -(b : ZMod q) ^ 2 := eq_neg_of_add_eq_zero_left hz
  have hb : (b : ZMod q) = 0 := by
    by_contra h
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' h hab hmod
  have ha : (a : ZMod q) = 0 := by simpa [hb] using hab
  exact ⟨(ZMod.natCast_eq_zero_iff a q).1 ha, (ZMod.natCast_eq_zero_iff b q).1 hb⟩

theorem prime_sq_dvd_sum_two_sq_of_mod_four_eq_three {q a b : ℕ} (hq : q.Prime)
    (hmod : q % 4 = 3) (hd : q ∣ a ^ 2 + b ^ 2) : q ^ 2 ∣ a ^ 2 + b ^ 2 := by
  obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := prime_mod_four_eq_three_dvd_sum_two_sq hq hmod hd
  exact ⟨x ^ 2 + y ^ 2, by ring⟩

theorem not_isSumTwoSq_of_odd_padicValNat {q n : ℕ} (hq : q.Prime)
    (hmod : q % 4 = 3) (hn : n ≠ 0) (hodd : Odd (padicValNat q n)) :
    ¬ IsSumTwoSq n := by
  let : Fact q.Prime := ⟨hq⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rintro ⟨a, b, hab⟩
    have hd : q ∣ n := padicValNat.dvd_of_ne_zero (by
      obtain ⟨j, hj⟩ := hodd
      omega)
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ :=
      prime_mod_four_eq_three_dvd_sum_two_sq hq hmod (hab.symm ▸ hd : q ∣ a ^ 2 + b ^ 2)
    let t := x ^ 2 + y ^ 2
    have he : n = q ^ 2 * t := by
      rw [← hab]
      dsimp [t]
      ring
    have ht : t ≠ 0 := by
      intro h
      simp [he, h] at hn
    have hlt : t < n := by
      rw [he]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht) (one_lt_pow₀ hq.one_lt (by decide))
    rw [he, padicValNat.mul (pow_ne_zero 2 hq.ne_zero) ht, padicValNat.prime_pow] at hodd
    apply ih t hlt ht _ ⟨x, y, rfl⟩
    rw [Nat.odd_iff] at hodd ⊢
    omega

theorem fermat_two_square_odd_prime {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p % 4 = 1 ↔ IsSumTwoSq p := by
  let : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    exact Nat.Prime.sq_add_sq (by omega)
  · intro hs
    have h₁ := hp.odd_of_ne_two hodd
    have h₂ : p % 4 ≠ 3 := fun h => not_isSumTwoSq_mod_four h hs
    rw [Nat.odd_iff] at h₁
    omega

theorem two_isSumTwoSq : IsSumTwoSq 2 := ⟨1, 1, rfl⟩

theorem fermat_two_square_prime {p : ℕ} (hp : p.Prime) :
    (p = 2 ∨ p % 4 = 1) ↔ IsSumTwoSq p := by
  by_cases h : p = 2
  · subst p
    simp [two_isSumTwoSq]
  · simpa only [h, false_or] using fermat_two_square_odd_prime hp h

private theorem sq_mod_eight (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hx := Nat.mod_lt x (by decide : 0 < 8)
  rw [Nat.pow_mod]
  interval_cases x % 8 <;> decide

theorem sq_add_sq_add_sq_mod_eight_ne_seven (a b c : ℕ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have ha := sq_mod_eight a
  have hb := sq_mod_eight b
  have hc := sq_mod_eight c
  omega

theorem not_isSumThreeSq_of_mod_eight_eq_seven {n : ℕ} (hn : n % 8 = 7) :
    ¬ IsSumThreeSq n := by
  rintro ⟨a, b, c, rfl⟩
  exact sq_add_sq_add_sq_mod_eight_ne_seven a b c hn

theorem dvd_two_of_four_dvd_sum_three_sq {a b c : ℕ}
    (hd : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have ha := sq_mod_four a
  have hb := sq_mod_four b
  have hc := sq_mod_four c
  omega

theorem legendre_three_square_obstruction (k m : ℕ) :
    ∀ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 ≠ 4 ^ k * (8 * m + 7) := by
  induction k with
  | zero =>
    intro a b c h
    apply sq_add_sq_add_sq_mod_eight_ne_seven a b c
    simp [h]
  | succ k ih =>
    intro a b c h
    rw [pow_succ' 4 k, mul_assoc] at h
    obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩, ⟨z, rfl⟩⟩ :=
      dvd_two_of_four_dvd_sum_three_sq (⟨_, h⟩ : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2)
    exact ih x y z (by nlinarith only [h])

theorem not_isSumThreeSq_four_pow_mul_eight_add_seven (k m : ℕ) :
    ¬ IsSumThreeSq (4 ^ k * (8 * m + 7)) := by
  rintro ⟨a, b, c, h⟩
  exact legendre_three_square_obstruction k m a b c h

theorem euler_four_square_identity_int (a1 b1 c1 d1 a2 b2 c2 d2 : ℤ) :
    (a1 ^ 2 + b1 ^ 2 + c1 ^ 2 + d1 ^ 2) * (a2 ^ 2 + b2 ^ 2 + c2 ^ 2 + d2 ^ 2) =
      (a1 * a2 - b1 * b2 - c1 * c2 - d1 * d2) ^ 2 +
      (a1 * b2 + b1 * a2 + c1 * d2 - d1 * c2) ^ 2 +
      (a1 * c2 - b1 * d2 + c1 * a2 + d1 * b2) ^ 2 +
      (a1 * d2 + b1 * c2 - c1 * b2 + d1 * a2) ^ 2 := by
  ring

theorem quaternion_normSq_eq_sum_four_sq (q : Quaternion ℤ) :
    Quaternion.normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 :=
  Quaternion.normSq_def' q

theorem quaternion_normSq_mul (q r : Quaternion ℤ) :
    Quaternion.normSq (q * r) = Quaternion.normSq q * Quaternion.normSq r :=
  map_mul Quaternion.normSq q r

private theorem quaternion_of_fourSq {n : ℕ} (h : IsSumFourSq n) :
    ∃ q : Quaternion ℤ, Quaternion.normSq q = (n : ℤ) := by
  obtain ⟨a, b, c, d, rfl⟩ := h
  refine ⟨⟨a, b, c, d⟩, ?_⟩
  rw [quaternion_normSq_eq_sum_four_sq]
  push_cast
  rfl

theorem isSumFourSq_mul {m n : ℕ} (hm : IsSumFourSq m) (hn : IsSumFourSq n) :
    IsSumFourSq (m * n) := by
  obtain ⟨q, hq⟩ := quaternion_of_fourSq hm
  obtain ⟨r, hr⟩ := quaternion_of_fourSq hn
  let s := q * r
  have hs : Quaternion.normSq s = ((m * n : ℕ) : ℤ) := by
    simp only [s, quaternion_normSq_mul, hq, hr, Nat.cast_mul]
  rw [quaternion_normSq_eq_sum_four_sq] at hs
  refine ⟨s.re.natAbs, s.imI.natAbs, s.imJ.natAbs, s.imK.natAbs, ?_⟩
  zify
  simpa only [Nat.cast_mul, Int.natCast_natAbs, sq_abs] using hs

theorem lagrange_four_square (n : ℕ) : IsSumFourSq n :=
  Nat.sum_four_squares n

theorem lagrange_four_square_int (n : ℕ) :
    ∃ a b c d : ℤ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  obtain ⟨a, b, c, d, h⟩ := lagrange_four_square n
  exact ⟨a, b, c, d, by exact_mod_cast h⟩

theorem lagrange_four_square_quaternion (n : ℕ) :
    ∃ q : Quaternion ℤ, Quaternion.normSq q = (n : ℤ) :=
  quaternion_of_fourSq (lagrange_four_square n)

theorem not_isSumThreeSq_7 : ¬ IsSumThreeSq 7 :=
  not_isSumThreeSq_four_pow_mul_eight_add_seven 0 0

theorem not_isSumThreeSq_15 : ¬ IsSumThreeSq 15 :=
  not_isSumThreeSq_four_pow_mul_eight_add_seven 0 1

theorem not_isSumThreeSq_23 : ¬ IsSumThreeSq 23 :=
  not_isSumThreeSq_four_pow_mul_eight_add_seven 0 2

theorem not_isSumThreeSq_28 : ¬ IsSumThreeSq 28 :=
  not_isSumThreeSq_four_pow_mul_eight_add_seven 1 0

theorem not_isSumThreeSq_31 : ¬ IsSumThreeSq 31 :=
  not_isSumThreeSq_four_pow_mul_eight_add_seven 0 3

theorem four_square_tight_7 : IsSumFourSq 7 ∧ ¬ IsSumThreeSq 7 :=
  ⟨⟨2, 1, 1, 1, rfl⟩, not_isSumThreeSq_7⟩

theorem four_square_tight_15 : IsSumFourSq 15 ∧ ¬ IsSumThreeSq 15 :=
  ⟨⟨3, 2, 1, 1, rfl⟩, not_isSumThreeSq_15⟩

theorem four_square_tight_23 : IsSumFourSq 23 ∧ ¬ IsSumThreeSq 23 :=
  ⟨⟨3, 3, 2, 1, rfl⟩, not_isSumThreeSq_23⟩

theorem four_square_tight_28 : IsSumFourSq 28 ∧ ¬ IsSumThreeSq 28 :=
  ⟨⟨5, 1, 1, 1, rfl⟩, not_isSumThreeSq_28⟩

theorem four_square_tight_31 : IsSumFourSq 31 ∧ ¬ IsSumThreeSq 31 :=
  ⟨⟨5, 2, 1, 1, rfl⟩, not_isSumThreeSq_31⟩

theorem two_square_witness_2 : IsSumTwoSq 2 ∧ (1 : ℕ) ^ 2 + 1 ^ 2 = 2 :=
  ⟨⟨1, 1, rfl⟩, rfl⟩

theorem two_square_witness_5 : IsSumTwoSq 5 ∧ (2 : ℕ) ^ 2 + 1 ^ 2 = 5 :=
  ⟨⟨2, 1, rfl⟩, rfl⟩

theorem two_square_witness_13 : IsSumTwoSq 13 ∧ (3 : ℕ) ^ 2 + 2 ^ 2 = 13 :=
  ⟨⟨3, 2, rfl⟩, rfl⟩

theorem two_square_witness_17 : IsSumTwoSq 17 ∧ (4 : ℕ) ^ 2 + 1 ^ 2 = 17 :=
  ⟨⟨4, 1, rfl⟩, rfl⟩

theorem two_square_witness_29 : IsSumTwoSq 29 ∧ (5 : ℕ) ^ 2 + 2 ^ 2 = 29 :=
  ⟨⟨5, 2, rfl⟩, rfl⟩

theorem two_square_witness_37 : IsSumTwoSq 37 ∧ (6 : ℕ) ^ 2 + 1 ^ 2 = 37 :=
  ⟨⟨6, 1, rfl⟩, rfl⟩

theorem two_square_witness_41 : IsSumTwoSq 41 ∧ (5 : ℕ) ^ 2 + 4 ^ 2 = 41 :=
  ⟨⟨5, 4, rfl⟩, rfl⟩

end SumOfSquaresGaussianLagrangeCore
