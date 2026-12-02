import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Four squares, three squares, and Fermat's descent

Euler's norm identity gives a descent on a prime's multiplier. Reduction modulo
eight and division by four give the `4^k (8b + 7)` three-square obstruction
(the necessity direction of Legendre's theorem). Two successive applications of
Mathlib's primitive Pythagorean-triple parametrization give a descent on a
Fermat hypotenuse.
-/

set_option relaxedAutoImplicit false

namespace SumsOfSquaresObstructionCore

/-- Euler's four-square identity expresses the multiplicativity of the quaternion norm
over any commutative ring. -/
theorem euler_four_square_identity {R : Type*} [CommRing R]
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : R) :
    (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 + a₄ ^ 2) * (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2 + b₄ ^ 2) =
      (a₁ * b₁ - a₂ * b₂ - a₃ * b₃ - a₄ * b₄) ^ 2 +
      (a₁ * b₂ + a₂ * b₁ + a₃ * b₄ - a₄ * b₃) ^ 2 +
      (a₁ * b₃ - a₂ * b₄ + a₃ * b₁ + a₄ * b₂) ^ 2 +
      (a₁ * b₄ + a₂ * b₃ - a₃ * b₂ + a₄ * b₁) ^ 2 := by
  ring

private theorem natAbs_four {a b c d : ℤ} {n : ℕ} :
    a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 + d.natAbs ^ 2 = n ↔
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (n : ℤ) := by
  rw [← @Nat.cast_inj ℤ]
  push_cast [sq_abs]
  rfl

/-- Products of sums of four natural squares are sums of four natural squares. -/
theorem isSumFourSquares_mul {m n : ℕ}
    (hm : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m)
    (hn : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m * n := by
  obtain ⟨a, b, c, d, rfl⟩ := hm
  obtain ⟨w, x, y, z, rfl⟩ := hn
  exact ⟨_, _, _, _, natAbs_four.mpr (by
    push_cast
    exact (euler_four_square_identity (a : ℤ) b c d w x y z).symm)⟩

/-- Each image of the half-range has `p / 2 + 1` elements. Thus some square
`x²` coincides with a translated negative square `-1 - y²` modulo `p`. -/
theorem exists_sq_add_sq_add_one_dvd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    ∃ x y : ℕ, x ≤ p / 2 ∧ y ≤ p / 2 ∧ p ∣ x ^ 2 + y ^ 2 + 1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let s := Finset.range (p / 2 + 1)
  let f (x : ℕ) := (x : ZMod p) ^ 2
  let g (x : ℕ) := -1 - f x
  obtain ⟨k, hk⟩ := hodd
  have inj : Set.InjOn f s := by
    intro x hx y hy h
    have hx' := Finset.mem_range.mp hx
    have hy' := Finset.mem_range.mp hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with heq | hneg
    · simpa only [ZMod.val_natCast_of_lt (show x < p by omega),
        ZMod.val_natCast_of_lt (show y < p by omega)] using congrArg ZMod.val heq
    · have hzero : ((x + y : ℕ) : ZMod p) = 0 := by
        push_cast
        rw [hneg, neg_add_cancel]
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have : x + y = 0 := by
        by_contra! hpos
        have := Nat.le_of_dvd (by omega : 0 < x + y) hd
        omega
      omega
  have inj' : Set.InjOn g s := by
    intro x hx y hy h
    exact inj hx hy (sub_right_inj.mp h)
  have hover : (Finset.univ : Finset (ZMod p)).card <
      (s.image f).card + (s.image g).card := by
    rw [Finset.card_image_of_injOn inj, Finset.card_image_of_injOn inj',
      Finset.card_univ, ZMod.card, Finset.card_range]
    omega
  obtain ⟨v, hv⟩ := Finset.inter_nonempty_of_card_lt_card_add_card
    (Finset.subset_univ _) (Finset.subset_univ _) hover
  obtain ⟨hx, hy⟩ := Finset.mem_inter.mp hv
  obtain ⟨x, hxs, hfx⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hys, hgy⟩ := Finset.mem_image.mp hy
  have h := hgy.trans hfx.symm
  refine ⟨x, y, Nat.le_of_lt_succ (Finset.mem_range.mp hxs),
    Nat.le_of_lt_succ (Finset.mem_range.mp hys), (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  change -1 - (y : ZMod p) ^ 2 = (x : ZMod p) ^ 2 at h
  linear_combination -h

/-- If `r ≡ a (mod m)` and `(2 * r)² = m²`, the squares agree modulo `m²`.
This handles the boundary of the balanced residue interval. -/
private theorem corner_square {m : ℕ} {a r : ℤ} (hr : (r : ZMod m) = a)
    (h : (2 * r) ^ 2 = (m : ℤ) ^ 2) : (m : ℤ) ^ 2 ∣ a ^ 2 - r ^ 2 := by
  have hd : (m : ℤ) ∣ a - r := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hr]
  have htwo : (m : ℤ) ∣ 2 * r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e <;> simp [e]
  have hs : (m : ℤ) ∣ a + r := by
    convert dvd_add hd htwo using 1
    ring
  convert mul_dvd_mul hd hs using 1 <;> ring

/-- Multiply by the conjugate residue quaternion. Its four coefficients vanish
modulo `m`, so dividing them by `m` divides the norm by `m²`. -/
private theorem divide_euler {m k p : ℕ} (hm : 0 < m) {a b c d r s t u : ℤ}
    (ha : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = ↑(m * p))
    (hr : r ^ 2 + s ^ 2 + t ^ 2 + u ^ 2 = ↑(m * k))
    (er : (r : ZMod m) = a) (es : (s : ZMod m) = b)
    (et : (t : ZMod m) = c) (eu : (u : ZMod m) = d) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = k * p := by
  have hzero := congrArg (fun v : ℤ => (v : ZMod m)) ha
  push_cast at hzero
  simp only [ZMod.natCast_self, zero_mul] at hzero
  have he := euler_four_square_identity a b c d r (-s) (-t) (-u)
  rw [neg_sq, neg_sq, neg_sq, ha, hr] at he
  have coord {v : ℤ} (h : (v : ZMod m) = 0) : ∃ q, v = (m : ℤ) * q :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  obtain ⟨A, hA⟩ := coord (v := a * r - b * (-s) - c * (-t) - d * (-u)) (by
    push_cast
    rw [er, es, et, eu]
    linear_combination hzero)
  obtain ⟨B, hB⟩ := coord (v := a * (-s) + b * r + c * (-u) - d * (-t)) (by
    push_cast
    rw [er, es, et, eu]
    ring)
  obtain ⟨C, hC⟩ := coord (v := a * (-t) - b * (-u) + c * r + d * (-s)) (by
    push_cast
    rw [er, es, et, eu]
    ring)
  obtain ⟨D, hD⟩ := coord (v := a * (-u) + b * (-t) - c * (-s) + d * r) (by
    push_cast
    rw [er, es, et, eu]
    ring)
  rw [hA, hB, hC, hD] at he
  refine ⟨_, _, _, _, (natAbs_four (a := A) (b := B) (c := C) (d := D)).mpr ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne' : (m : ℤ) ≠ 0))
  push_cast at he ⊢
  linear_combination -he

/-- Descend from a representation of `m * p`. The zero residue and the four
endpoint residues both force `m ∣ p`; every other residue norm is strictly
between zero and `m²`. -/
private theorem descend_multiplier {m p : ℕ} (hp : p.Prime) (hm : 1 < m) (hmp : m < p)
    {a b c d : ℕ} (ha : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m * p) :
    ∃ k, 0 < k ∧ k < m ∧ ∃ A B C D : ℕ, A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 = k * p := by
  have : NeZero m := ⟨by omega⟩
  let r (x : ℕ) := (x : ZMod m).valMinAbs
  have er (x : ℕ) : (r x : ZMod m) = x := ZMod.coe_valMinAbs _
  have bound (x : ℕ) : 2 * (r x).natAbs ≤ m := by
    have := ZMod.natAbs_valMinAbs_le (x : ZMod m)
    change 2 * (x : ZMod m).valMinAbs.natAbs ≤ m
    omega
  have ha' : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = ↑(m * p) := by exact_mod_cast ha
  obtain ⟨k, hk⟩ : m ∣ (r a).natAbs ^ 2 + (r b).natAbs ^ 2 + (r c).natAbs ^ 2 + (r d).natAbs ^ 2 := by
    rw [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast [sq_abs, er]
    norm_cast
    simp [ha]
  have hr := natAbs_four.mp hk
  have noSquare : ¬ m ^ 2 ∣ m * p := by
    rw [sq, Nat.mul_dvd_mul_iff_left (by omega : 0 < m)]
    intro hd
    exact (hp.eq_one_or_self_of_dvd _ hd).elim (by omega) (by omega)
  have hpos : 0 < k := by
    by_contra! hz
    have hz' : r a = 0 ∧ r b = 0 ∧ r c = 0 ∧ r d = 0 := by
      simpa [show k = 0 by omega, and_assoc] using hk
    have hd (x : ℕ) (hx : r x = 0) : m ∣ x := by
      rw [← ZMod.natCast_eq_zero_iff, ← er, hx, Int.cast_zero]
    obtain ⟨A, eA⟩ := hd a hz'.1
    obtain ⟨B, eB⟩ := hd b hz'.2.1
    obtain ⟨C, eC⟩ := hd c hz'.2.2.1
    obtain ⟨D, eD⟩ := hd d hz'.2.2.2
    exact noSquare ⟨A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2, by rw [← ha, eA, eB, eC, eD]; ring⟩
  have bs (x : ℕ) : (2 * (r x).natAbs) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (bound x) 2
  have hs := bs a
  have ht := bs b
  have hu := bs c
  have hv := bs d
  have hlt : k < m := by
    by_contra! hge
    have hmk := Nat.mul_le_mul_left m hge
    have edge (x : ℕ) (he : (2 * (r x).natAbs) ^ 2 = m ^ 2) :
        (m : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 - (r x) ^ 2 := by
      apply corner_square (by simpa using er x)
      have hz : ((2 * (r x).natAbs : ℕ) : ℤ) ^ 2 = (m : ℤ) ^ 2 := by exact_mod_cast he
      simpa [mul_pow, sq_abs] using hz
    have hall : (2 * (r a).natAbs) ^ 2 = m ^ 2 ∧ (2 * (r b).natAbs) ^ 2 = m ^ 2 ∧
        (2 * (r c).natAbs) ^ 2 = m ^ 2 ∧ (2 * (r d).natAbs) ^ 2 = m ^ 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hk, hmk, hs, ht, hu, hv]
    obtain ⟨ea, eb, ec, ed⟩ := hall
    have hsum := dvd_add (dvd_add (dvd_add (edge a ea) (edge b eb)) (edge c ec)) (edge d ed)
    have hkm : k = m := by
      by_contra hne
      have hstrict := Nat.mul_lt_mul_of_pos_left (show m < k by omega) (show 0 < m by omega)
      linarith only [hk, hs, ht, hu, hv, hstrict]
    apply noSquare
    rw [← Int.natCast_dvd_natCast]
    push_cast
    obtain ⟨q, hq⟩ := hsum
    refine ⟨q + 1, ?_⟩
    rw [hkm] at hr
    push_cast at hr ha'
    linear_combination ha'.symm + hq + hr
  refine ⟨k, hpos, hlt, divide_euler (by omega) ha' hr ?_ ?_ ?_ ?_⟩ <;> simpa using er _

/-- Euler's descent on the multiplier gives four squares for each prime. -/
theorem prime_isSumFourSquares {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact ⟨1, 1, 0, 0, rfl⟩
  obtain ⟨x, y, hx, hy, m, h⟩ := exists_sq_add_sq_add_one_dvd_prime hp hodd
  rw [mul_comm] at h
  have hm : 0 < m := by
    by_contra! hz
    simp [show m = 0 by omega] at h
  have hmp : m < p := by
    obtain ⟨t, ht⟩ := hodd
    have h₁ : x ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) _
    have h₂ : y ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) _
    have := hp.two_le
    by_contra! hge
    nlinarith [Nat.mul_le_mul_right p hge]
  have descend (j : ℕ) (hj : 0 < j) (hjp : j < p)
      (rep : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = j * p) :
      ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases h₁ : j = 1
      · simpa [h₁] using rep
      obtain ⟨a, b, c, d, he⟩ := rep
      obtain ⟨k, hk, hkj, hrep⟩ := descend_multiplier hp (by omega) hjp he
      exact ih k hkj hk (hkj.trans hjp) hrep
  exact descend m hm hmp ⟨x, y, 1, 0, by simpa using h⟩

/-- Lagrange's theorem, by removing the least prime factor at each step. -/
theorem lagrange_four_squares (n : ℕ) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨0, 0, 0, 0, rfl⟩
    by_cases h₁ : n + 1 = 1
    · exact ⟨1, 0, 0, 0, by omega⟩
    have hp := Nat.minFac_prime h₁
    have hd := Nat.minFac_dvd (n + 1)
    have hlt := Nat.div_lt_self (Nat.succ_pos n) hp.one_lt
    simpa only [Nat.mul_div_cancel' hd] using
      isSumFourSquares_mul (prime_isSumFourSquares hp) (ih _ hlt)

/-! ## The three-square obstruction -/

/-- A square modulo eight is zero, one, or four. -/
private theorem square_mod_eight (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x % 8 < 8 := Nat.mod_lt _ (by decide)
  rw [Nat.pow_mod]
  interval_cases x % 8 <;> decide

/-- Three squares cannot sum to seven modulo eight. -/
theorem sum_three_squares_mod_eight_ne_seven (a b c : ℕ) :
    (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
  have := square_mod_eight a
  have := square_mod_eight b
  have := square_mod_eight c
  omega

/-- If four divides a sum of three squares, all three coordinates are even. -/
theorem four_dvd_sum_three_squares (a b c : ℕ) (h : 4 ∣ a ^ 2 + b ^ 2 + c ^ 2) :
    2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have parity (x : ℕ) : x ^ 2 % 4 = x % 2 := by
    have hx : x % 4 < 4 := Nat.mod_lt _ (by decide)
    have hmod : x % 2 = (x % 4) % 2 := by omega
    rw [hmod, Nat.pow_mod]
    interval_cases x % 4 <;> decide
  have := parity a
  have := parity b
  have := parity c
  omega

/-- Strip factors of four until the residue seven modulo eight is exposed. -/
theorem legendre_three_square_obstruction (k b : ℕ) :
    ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 4 ^ k * (8 * b + 7) := by
  induction k with
  | zero =>
    rintro ⟨x, y, z, h⟩
    apply sum_three_squares_mod_eight_ne_seven x y z
    simp [h]
  | succ k ih =>
    rintro ⟨x, y, z, h⟩
    rw [pow_succ' 4 k, mul_assoc] at h
    obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩, ⟨w, rfl⟩⟩ :=
      four_dvd_sum_three_squares x y z ⟨_, h⟩
    exact ih ⟨u, v, w, by nlinarith only [h]⟩

/-- Seven is the first obstruction. -/
theorem seven_not_sum_three_squares : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 7 :=
  legendre_three_square_obstruction 0 0

/-- Fifteen is seven modulo eight. -/
theorem fifteen_not_sum_three_squares : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 15 :=
  legendre_three_square_obstruction 0 1

/-- Twenty-three is seven modulo eight. -/
theorem twenty_three_not_sum_three_squares : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 23 :=
  legendre_three_square_obstruction 0 2

/-- Twenty-eight descends to seven after division by four. -/
theorem twenty_eight_not_sum_three_squares : ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = 28 :=
  legendre_three_square_obstruction 1 0

/-- Arbitrarily large numbers are sums of four squares but cannot be written as sums of three squares. -/
theorem lagrange_four_squares_sharp (N : ℕ) :
    ∃ n ≥ N, (∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n) ∧
      ¬ ∃ x y z : ℕ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  refine ⟨8 * N + 7, by omega, lagrange_four_squares _, ?_⟩
  simpa using legendre_three_square_obstruction 0 N

/-! ## Fermat's descent -/

/-- For a primitive natural triple with a positive even leg and a specified odd
leg, choose positive Euclidean parameters. -/
private theorem parameters {a b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hodd : a % 2 = 1) (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m.Coprime n ∧
      a + n ^ 2 = m ^ 2 ∧ b = 2 * m * n ∧ c = m ^ 2 + n ^ 2 := by
  have ht : PythagoreanTriple (a : ℤ) b c := by
    unfold PythagoreanTriple
    exact_mod_cast (by simpa only [sq] using h)
  obtain ⟨m, n, h₁, h₂, h₃, hcop, _, hm⟩ := ht.coprime_classification'
    (by exact hab) (by exact_mod_cast hodd) (by exact_mod_cast hc)
  have hn : 0 < n := pos_of_mul_pos_right (h₂ ▸ (by exact_mod_cast hb : 0 < (b : ℤ)))
    (mul_nonneg (by decide) hm)
  lift m to ℕ using hm
  lift n to ℕ using hn.le
  refine ⟨m, n, ?_, by exact_mod_cast hn, hcop, ?_, by exact_mod_cast h₂, by exact_mod_cast h₃⟩
  · by_contra! hz
    simp [show m = 0 by omega] at h₂
    omega
  · exact_mod_cast (show (a : ℤ) + n ^ 2 = (m : ℤ) ^ 2 by linarith)

/-- Coprime factors of a natural square are themselves squares. -/
private theorem square_factor {u v w : ℕ} (hc : u.Coprime v) (h : u * v = w ^ 2) :
    ∃ s : ℕ, u = s ^ 2 :=
  exists_eq_pow_of_mul_eq_pow (by simpa [hc.gcd_eq_one]) h

/-- Parametrize first the triple with legs `x²,y²`, then the one with legs
`x,n`. Coprimality splits the resulting square into three square factors. -/
private theorem primitive_descent {x y z : ℕ} (hy : 0 < y) (hz : 0 < z)
    (hc : x.Coprime y) (hodd : x % 2 = 1) (h : x ^ 4 + y ^ 4 = z ^ 2) :
    ∃ i j k : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ k < z ∧ i ^ 4 + j ^ 4 = k ^ 2 := by
  obtain ⟨m, n, hm, hn, hmn, hx, he, hz'⟩ := parameters (a := x ^ 2) (b := y ^ 2)
    (by positivity) hz (hc.pow _ _) (by rw [Nat.pow_mod, hodd])
    (by simpa only [← pow_mul] using h)
  have hxn : x.Coprime n := by
    apply (Nat.coprime_pow_left_iff (by decide : 0 < 2) _ _).mp
    have hc' := hmn.pow_left 2
    rw [← hx] at hc'
    simpa [sq] using hc'
  obtain ⟨r, s, hr, hs, hrs, _, hn', hm'⟩ := parameters hn hm hxn hodd hx
  have hmr : m.Coprime (r * s) := by
    rw [hm', Nat.coprime_mul_iff_right]
    constructor
    · simpa [sq] using hrs.symm.pow_left 2
    · simpa [sq] using hrs.pow_left 2
  obtain ⟨v, hv⟩ : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow
    (show 2 ∣ y ^ 2 by rw [he]; exact ⟨m * n, by ring⟩)
  have hprod : m * (r * s) = v ^ 2 := by
    rw [hv, hn'] at he
    linarith only [he]
  obtain ⟨k, hk⟩ := square_factor hmr hprod
  obtain ⟨t, ht⟩ := square_factor hmr.symm (by rwa [mul_comm])
  obtain ⟨i, hi⟩ := square_factor hrs ht
  obtain ⟨j, hj⟩ := square_factor hrs.symm (by rwa [mul_comm])
  rw [hi, hj, hk] at hm'
  rw [hi] at hr
  rw [hj] at hs
  rw [hk] at hm hz'
  refine ⟨i, j, k, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero fun e => by simp [e] at hr
  · exact Nat.pos_of_ne_zero fun e => by simp [e] at hs
  · exact Nat.pos_of_ne_zero fun e => by simp [e] at hm
  · calc
      k ≤ k ^ 2 := Nat.le_self_pow (by decide) _
      _ ≤ (k ^ 2) ^ 2 := Nat.le_self_pow (by decide) _
      _ < z := by rw [hz']; exact Nat.lt_add_of_pos_right (by positivity)
  · simpa only [← pow_mul] using hm'.symm

/-- Strong induction on the hypotenuse proves Fermat's fourth-power obstruction. -/
theorem fermat_no_pos_sol_x4_y4_eq_z2 (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 2 := by
  induction z using Nat.strong_induction_on generalizing x y with
  | h z ih =>
    intro he
    by_cases hc : x.Coprime y
    · have hor : x % 2 = 1 ∨ y % 2 = 1 := by
        by_contra! h
        have hd := Nat.dvd_gcd (show 2 ∣ x by omega) (show 2 ∣ y by omega)
        rw [hc.gcd_eq_one] at hd
        omega
      have smaller := hor.elim (fun hodd => primitive_descent hy hz hc hodd he)
        (fun hodd => primitive_descent hx hz hc.symm hodd (by rwa [add_comm]))
      obtain ⟨i, j, k, hi, hj, hk, hlt, eqn⟩ := smaller
      exact ih k hlt i j hi hj hk eqn
    · obtain ⟨p, hp, ⟨u, rfl⟩, ⟨v, rfl⟩⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hd : p ^ 2 ∣ z := by
        apply (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
        exact ⟨u ^ 4 + v ^ 4, by rw [← he]; ring⟩
      obtain ⟨w, rfl⟩ := hd
      have hw := Nat.pos_of_mul_pos_left hz
      have hlt : w < p ^ 2 * w := by
        exact lt_mul_of_one_lt_left hw (Nat.one_lt_pow (by decide) hp.one_lt)
      apply ih w hlt u v (Nat.pos_of_mul_pos_left hx) (Nat.pos_of_mul_pos_left hy) hw
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 4)
      calc
        p ^ 4 * (u ^ 4 + v ^ 4) = (p * u) ^ 4 + (p * v) ^ 4 := by ring
        _ = (p ^ 2 * w) ^ 2 := he
        _ = p ^ 4 * w ^ 2 := by ring

/-- The fourth-power case follows by taking the square hypotenuse `z²`. -/
theorem flt_four (x y z : ℕ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    x ^ 4 + y ^ 4 ≠ z ^ 4 := by
  rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]
  exact fermat_no_pos_sol_x4_y4_eq_z2 x y (z ^ 2) hx hy (by positivity)

end SumsOfSquaresObstructionCore
