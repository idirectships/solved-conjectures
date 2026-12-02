import Mathlib.NumberTheory.LegendreSymbol.GaussEisensteinLemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Quadratic reciprocity and Fermat's two-square theorem

Eisenstein's floor sum counts a strict half of a rectangle of lattice points.
Counting both halves gives the sign in quadratic reciprocity. The first
supplement also explains why a prime congruent to three modulo four can divide
a sum of two squares only by dividing both coordinates.

Scope: Euler's criterion, the first and second supplements in square form,
Gauss's and Eisenstein's lemmas, the natural Brahmagupta–Fibonacci closure, and
the existence half of Fermat's two-square theorem are restated from Mathlib in
`((p - 1) / 2)` half-interval normalization. Proved directly here: the
Eisenstein lattice-point rectangle identity and diagonal exclusion, the assembly
of quadratic reciprocity from it, the mod-16 exponent form of the second
supplement, the 3-mod-4 divisibility obstruction, and the converse direction of
Fermat's two-square characterization.
-/

set_option relaxedAutoImplicit false

namespace QuadraticReciprocityFermatCore

open Finset

section Supplements

variable {p : ℕ} [Fact p.Prime]

private theorem prime_mod_two (hp : p ≠ 2) : p % 2 = 1 :=
  (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).2 hp

private theorem half_eq (hp : p ≠ 2) : (p - 1) / 2 = p / 2 := by
  have := prime_mod_two hp
  omega

/-- Euler's criterion, with the integer Legendre symbol reduced modulo the prime. -/
theorem euler_criterion_legendre (hp : p ≠ 2) (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ ((p - 1) / 2) := by
  rw [half_eq hp, legendreSym.eq_pow]

/-- Euler's criterion as a test for a nonzero residue to be a square. -/
theorem euler_criterion_isSquare (hp : p ≠ 2) {a : ZMod p} (ha : a ≠ 0) :
    IsSquare a ↔ a ^ ((p - 1) / 2) = 1 := by
  rw [half_eq hp]
  exact ZMod.euler_criterion p ha

/-- The first supplement in exponent form. -/
theorem first_supplement_pow (hp : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ ((p - 1) / 2) := by
  rw [legendreSym.at_neg_one hp, ZMod.χ₄_eq_neg_one_pow (prime_mod_two hp), half_eq hp]

/-- Minus one is a square precisely at the odd primes congruent to one modulo four. -/
theorem first_supplement_isSquare (hp : p ≠ 2) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
  rw [ZMod.exists_sq_eq_neg_one_iff]
  have := prime_mod_two hp
  omega

/-- The second supplement in exponent form. The odd square modulo sixteen
determines the parity of the exponent after subtraction and division by eight. -/
theorem second_supplement_pow (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hodd := prime_mod_two hp
  have table : ∀ r : Fin 16, r.val % 2 = 1 →
      r.val ^ 2 % 16 = if r.val % 8 = 1 ∨ r.val % 8 = 7 then 1 else 9 := by decide
  have hs := table ⟨p % 16, Nat.mod_lt _ (by decide)⟩ (by dsimp; omega)
  change (p % 16) ^ 2 % 16 = _ at hs
  rw [← Nat.pow_mod, Nat.mod_mod_of_dvd p (by decide : 8 ∣ 16)] at hs
  rw [legendreSym.at_two hp, ZMod.χ₈_nat_eq_if_mod_eight, ite_eq_right (by omega),
    neg_one_pow_eq_pow_mod_two]
  split <;> rename_i h
  · rw [ite_eq_left h] at hs
    rw [show (p ^ 2 - 1) / 8 % 2 = 0 by omega, pow_zero]
  · rw [ite_eq_right h] at hs
    rw [show (p ^ 2 - 1) / 8 % 2 = 1 by omega, pow_one]

/-- Two is a square precisely in the residue classes one and seven modulo eight. -/
theorem second_supplement_isSquare (hp : p ≠ 2) :
    IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7 :=
  ZMod.exists_sq_eq_two_iff hp

end Supplements

section Lattice

/-- The positive lattice rectangle with side lengths given by the half intervals. -/
abbrev latticeRectangle (p q : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 ((p - 1) / 2) ×ˢ Icc 1 ((q - 1) / 2)

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- On the diagonal, coprimality would force the positive first coordinate,
which is smaller than the prime, to be divisible by it. -/
theorem no_lattice_point_on_diagonal (hpq : p ≠ q) {pt : ℕ × ℕ}
    (hpt : pt ∈ latticeRectangle p q) : q * pt.1 ≠ p * pt.2 := by
  intro heq
  have hx := mem_Icc.mp (mem_product.mp hpt).1
  have hcop := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).2 hpq
  have hd := hcop.dvd_of_dvd_mul_left (heq ▸ Nat.dvd_mul_right p pt.2 : p ∣ q * pt.1)
  have := Nat.le_of_dvd hx.1 hd
  omega

private theorem half_interval_eq_Ico (hp : p ≠ 2) :
    Icc 1 ((p - 1) / 2) = Ico 1 (p / 2).succ := by
  rw [half_eq hp]
  exact (Ico_succ_right_eq_Icc 1 (p / 2)).symm

/-- In column k the admissible ordinates are exactly the positive integers
at most ⌊kq/p⌋. The diagonal exclusion makes the weak bound strict. -/
theorem card_lower_triangle (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    ((latticeRectangle p q).filter (fun pt => p * pt.2 < q * pt.1)).card =
      ∑ k ∈ Icc 1 ((p - 1) / 2), k * q / p := by
  have hweak := filter_congr (s := latticeRectangle p q) fun pt hpt =>
    (lt_iff_le_and_ne.trans (and_iff_left (no_lattice_point_on_diagonal hpq hpt).symm))
  rw [hweak]
  simp only [latticeRectangle, card_eq_sum_ones, sum_filter, sum_product]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p / 2 := half_eq hp ▸ (mem_Icc.mp hk).2
  have hbound : k * q / p ≤ q / 2 :=
    (Nat.div_le_div_right (Nat.mul_le_mul_right q hk')).trans (Nat.div_mul_div_le_div p q 2)
  rw [half_interval_eq_Ico hq, ZMod.div_eq_filter_card (Fact.out : p.Prime).pos hbound]
  simp only [card_eq_sum_ones, sum_filter, mul_comm p, mul_comm q k]

/-- Swapping the coordinates identifies the upper triangle with the lower
triangle of the transposed rectangle. -/
theorem card_upper_triangle (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    ((latticeRectangle p q).filter (fun pt => q * pt.1 < p * pt.2)).card =
      ∑ j ∈ Icc 1 ((q - 1) / 2), j * p / q := by
  rw [← card_lower_triangle hq hp hpq.symm]
  apply card_equiv (Equiv.prodComm ℕ ℕ)
  rintro ⟨x, y⟩
  simp [latticeRectangle, and_comm]

/-- Eisenstein's rectangle identity, obtained by partitioning the lattice
rectangle into the two strict triangles along its empty diagonal. -/
theorem eisenstein_lattice_rectangle (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    (∑ k ∈ Icc 1 ((p - 1) / 2), k * q / p) +
      (∑ j ∈ Icc 1 ((q - 1) / 2), j * p / q) = ((p - 1) / 2) * ((q - 1) / 2) := by
  rw [← card_lower_triangle hp hq hpq, ← card_upper_triangle hp hq hpq]
  have hcompl : (latticeRectangle p q).filter (fun pt => q * pt.1 < p * pt.2) =
      (latticeRectangle p q).filter (fun pt => ¬p * pt.2 < q * pt.1) := by
    apply filter_congr
    intro pt hpt
    have := no_lattice_point_on_diagonal hpq hpt
    omega
  rw [hcompl, card_filter_add_card_filter_not]
  simp [latticeRectangle]

end Lattice

section Reciprocity

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

/-- Gauss's lemma counts the multiples whose least residues lie above the midpoint
(restating Mathlib's `ZMod.gauss_lemma` over `Icc 1 ((p - 1) / 2)`). -/
theorem gauss_lemma_form (hp : p ≠ 2) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1 : ℤ) ^
      ((Icc 1 ((p - 1) / 2)).filter fun (k : ℕ) => p / 2 < ((a : ZMod p) * k).val).card := by
  rw [half_interval_eq_Ico hp]
  exact ZMod.gauss_lemma hp ha

/-- Eisenstein's version of Gauss's lemma for odd natural multipliers
(restating Mathlib's `ZMod.eisenstein_lemma` over `Icc 1 ((p - 1) / 2)`). -/
theorem eisenstein_lemma_Icc (hp : p ≠ 2) {a : ℕ} (ha : Odd a) (ha0 : (a : ZMod p) ≠ 0) :
    legendreSym p a = (-1 : ℤ) ^ (∑ k ∈ Icc 1 ((p - 1) / 2), k * a / p) := by
  rw [half_interval_eq_Ico hp]
  exact ZMod.eisenstein_lemma hp (Nat.odd_iff.mp ha) ha0

/-- The two Eisenstein signs multiply, and their exponents count the whole rectangle. -/
theorem quadratic_reciprocity_from_eisenstein (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  rw [eisenstein_lemma_Icc hq ((Fact.out : p.Prime).odd_of_ne_two hp)
        (ZMod.prime_ne_zero q p hpq.symm),
      eisenstein_lemma_Icc hp ((Fact.out : q.Prime).odd_of_ne_two hq)
        (ZMod.prime_ne_zero p q hpq),
      ← pow_add, add_comm, eisenstein_lattice_rectangle hp hq hpq]

/-- Mathlib's quadratic reciprocity law in the same half-interval normalization. -/
theorem quadratic_reciprocity_mathlib_bridge (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  rw [half_eq hp, half_eq hq]
  exact legendreSym.quadratic_reciprocity hp hq hpq

end Reciprocity

section TwoSquares

/-- The Brahmagupta–Fibonacci identity in a commutative ring. -/
theorem brahmagupta_fibonacci_ring {R : Type*} [CommRing R] (a b c d : R) :
    (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 := by
  ring

/-- Natural sums of two squares are closed under multiplication
(restating Mathlib's `Nat.sq_add_sq_mul`). -/
theorem brahmagupta_fibonacci_nat (a b c d : ℕ) :
    ∃ u v : ℕ, (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = u ^ 2 + v ^ 2 :=
  Nat.sq_add_sq_mul rfl rfl

/-- At a prime congruent to three modulo four, a nonzero second coordinate
would make the quotient of the coordinates a square root of minus one. -/
theorem prime_mod_four_eq_three_dvd_of_dvd_sq_add_sq {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) {a b : ℤ} (hd : (p : ℤ) ∣ a ^ 2 + b ^ 2) :
    (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b := by
  let : Fact p.Prime := ⟨hp⟩
  have hsum := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast at hsum
  have hb : (b : ZMod p) = 0 := by
    by_contra h
    have hs : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p) / b, ?_⟩
      rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 h)]
      linear_combination -hsum
    have := (first_supplement_isSquare (p := p) (by omega)).1 hs
    omega
  have ha : (a : ZMod p) = 0 := by simpa [hb] using hsum
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).1 ha, (ZMod.intCast_zmod_eq_zero_iff_dvd b p).1 hb⟩

/-- The corresponding divisibility obstruction for natural coordinates. -/
theorem prime_mod_four_eq_three_dvd_of_dvd_sq_add_sq_nat {p : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) {a b : ℕ} (hd : p ∣ a ^ 2 + b ^ 2) : p ∣ a ∧ p ∣ b := by
  have h := prime_mod_four_eq_three_dvd_of_dvd_sq_add_sq hp hp3
    (a := (a : ℤ)) (b := (b : ℤ)) (by exact_mod_cast hd)
  exact_mod_cast h

/-- Fermat's two-square theorem for primes congruent to one modulo four
(restating Mathlib's `Nat.Prime.sq_add_sq`). -/
theorem fermat_two_squares_of_mod_four_eq_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ x y : ℕ, x ^ 2 + y ^ 2 = p := by
  let : Fact p.Prime := ⟨hp⟩
  exact Nat.Prime.sq_add_sq (by omega)

/-- Each square contributes zero or one modulo four, so an odd sum of two squares
is congruent to one modulo four. -/
theorem mod_four_eq_one_of_odd_prime_eq_sq_add_sq {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hs : ∃ x y : ℕ, x ^ 2 + y ^ 2 = p) : p % 4 = 1 := by
  obtain ⟨x, y, hxy⟩ := hs
  have hpar := hp.mod_two_eq_one_iff_ne_two.mpr hodd
  have sq_mod (n : ℕ) : n ^ 2 % 4 = n % 2 := by exact_mod_cast Int.sq_emod_four (n : ℤ)
  have hm := congrArg (· % 4) hxy
  change (x ^ 2 + y ^ 2) % 4 = p % 4 at hm
  rw [Nat.add_mod, sq_mod, sq_mod] at hm
  omega

/-- An odd prime is a sum of two natural squares exactly when it is one modulo four. -/
theorem fermat_two_squares_iff {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    (∃ x y : ℕ, x ^ 2 + y ^ 2 = p) ↔ p % 4 = 1 :=
  ⟨mod_four_eq_one_of_odd_prime_eq_sq_add_sq hp hodd, fermat_two_squares_of_mod_four_eq_one hp⟩

end TwoSquares

end QuadraticReciprocityFermatCore
