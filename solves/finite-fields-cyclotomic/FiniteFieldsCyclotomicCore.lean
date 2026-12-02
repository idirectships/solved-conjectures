import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.GCD.Basic

set_option relaxedAutoImplicit false

namespace FiniteFieldsCyclotomicCore

open Polynomial

section Frobenius

variable (R : Type*) [CommSemiring R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- The Frobenius endomorphism raises each element to its characteristic power. -/
def frobeniusEnd : R →+* R := frobenius R p

@[simp] theorem frobeniusEnd_apply (x : R) : frobeniusEnd R p x = x ^ p := rfl

theorem add_pow_prime (x y : R) : (x + y) ^ p = x ^ p + y ^ p :=
  (frobeniusEnd R p).map_add x y

theorem add_pow_prime_pow (k : ℕ) (x y : R) :
    (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) :=
  (iterateFrobenius R p k).map_add x y

end Frobenius

theorem frobeniusEnd_injective (R : Type*) [CommRing R] [IsReduced R]
    (p : ℕ) [Fact p.Prime] [CharP R p] : Function.Injective (frobeniusEnd R p) :=
  frobenius_inj R p

theorem frobeniusEnd_bijective (F : Type*) [Field F] [Finite F]
    (p : ℕ) [Fact p.Prime] [CharP F p] : Function.Bijective (frobeniusEnd F p) :=
  bijective_frobenius F p

section FiniteField

variable {F : Type*} [Field F] [Fintype F]

theorem pow_card (x : F) : x ^ Fintype.card F = x := FiniteField.pow_card x

theorem pow_card_sub_one {x : F} (hx : x ≠ 0) : x ^ (Fintype.card F - 1) = 1 :=
  FiniteField.pow_card_sub_one_eq_one x hx

variable (F)

theorem units_cyclic : IsCyclic Fˣ := inferInstance

theorem exists_generator : ∃ g : Fˣ, Subgroup.zpowers g = ⊤ ∧
    orderOf g = Fintype.card F - 1 ∧ orderOf (g : F) = Fintype.card F - 1 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (units_cyclic F)
  have ho : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_units, Nat.card_eq_fintype_card]
  exact ⟨g, hg, ho, orderOf_units.trans ho⟩

theorem card_prime_power :
    ∃ p n : ℕ, p.Prime ∧ CharP F p ∧ 1 ≤ n ∧ Fintype.card F = p ^ n := by
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  exact ⟨p, n, hp, hchar, n.pos, hcard⟩

theorem nonempty_ringEquiv_of_card_eq {K : Type*} [Field K] [Fintype K]
    (h : Fintype.card F = Fintype.card K) : Nonempty (F ≃+* K) :=
  ⟨FiniteField.ringEquivOfCardEq h⟩

/-- The cardinality polynomial factors over `F` as `X^q - X = ∏_{a ∈ F} (X - a)`. -/
theorem X_pow_card_sub_X_eq_prod :
    (X ^ Fintype.card F - X : F[X]) = ∏ a : F, (X - C a) := by
  have hs : (X ^ Fintype.card F - X : F[X]).Splits := by
    simpa only [Nat.card_eq_fintype_card] using (splits_X_pow_nat_card_sub_X (K := F))
  have hm : (X ^ Fintype.card F - X : F[X]).Monic := by
    apply monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  rw [hs.eq_prod_roots_of_monic hm, FiniteField.roots_X_pow_card_sub_X]
  rfl

end FiniteField

/-- For `2 ≤ p`, divisibility of exponents `d ∣ n` is equivalent to `p ^ d - 1 ∣ p ^ n - 1`. -/
theorem dvd_iff_pow_sub_one_dvd {p d n : ℕ} (hp : 2 ≤ p) :
    d ∣ n ↔ p ^ d - 1 ∣ p ^ n - 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.pow_sub_one_mod_pow_sub_one]
  constructor
  · intro h
    simp [h]
  · contrapose
    intro h
    have := Nat.one_lt_pow h hp
    omega

section FixedSubfield

variable (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- The equalizer of the iterated Frobenius and the identity. -/
def fixedSubfield (d : ℕ) : Subfield F :=
  (iterateFrobenius F p d).eqLocusField (RingHom.id F)

@[simp] theorem mem_fixedSubfield {d : ℕ} {a : F} :
    a ∈ fixedSubfield F p d ↔ a ^ (p ^ d) = a := Iff.rfl

theorem pow_fixed_of_dvd {d n : ℕ} (hdn : d ∣ n) {a : F} (ha : a ^ (p ^ d) = a) :
    a ^ (p ^ n) = a := by
  obtain ⟨k, rfl⟩ := hdn
  change iterateFrobenius F p (d * k) a = a
  rw [iterateFrobenius_mul_apply]
  exact Function.IsFixedPt.iterate (f := iterateFrobenius F p d) ha k

theorem fixedSubfield_le_of_dvd {d n : ℕ} (hdn : d ∣ n) :
    fixedSubfield F p d ≤ fixedSubfield F p n :=
  fun _ ha ↦ pow_fixed_of_dvd F p hdn ha

theorem fixedSubfield_eq_top_of_card [Fintype F] {n : ℕ} (hcard : Fintype.card F = p ^ n) :
    fixedSubfield F p n = ⊤ := by
  apply top_unique
  intro a _
  exact (mem_fixedSubfield F p).mpr (hcard ▸ pow_card a)

private theorem unit_mem_fixedSubfield_iff (d : ℕ) (u : Fˣ) :
    (u : F) ∈ fixedSubfield F p d ↔ u ^ (p ^ d - 1) = 1 := by
  have hpos : 1 ≤ p ^ d := Nat.one_le_pow d p (Fact.out : p.Prime).pos
  rw [mem_fixedSubfield, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one]
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hpos, pow_succ]
  exact mul_eq_right₀ u.ne_zero

/-- The nonzero fixed elements form the kernel of the corresponding power map on units. -/
private def fixedUnitsEquivKer (d : ℕ) :
    (fixedSubfield F p d)ˣ ≃ (powMonoidHom (p ^ d - 1) : Fˣ →* Fˣ).ker where
  toFun u :=
    let v := Units.map (fixedSubfield F p d).subtype.toMonoidHom u
    ⟨v, (unit_mem_fixedSubfield_iff F p d v).mp u.val.property⟩
  invFun v := Units.mk0
    (⟨(v.val : F), (unit_mem_fixedSubfield_iff F p d v.val).mpr v.property⟩ :
      fixedSubfield F p d) (fun h ↦ v.val.ne_zero (congrArg Subtype.val h))
  left_inv _ := Units.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Units.ext rfl)

/-- In a field of size `p^n`, exactly `p^(gcd n d)` elements are fixed. -/
theorem card_fixedSubfield [Finite F] {n : ℕ} (hcard : Nat.card F = p ^ n) (d : ℕ) :
    Nat.card (fixedSubfield F p d) = p ^ n.gcd d := by
  rw [Nat.card_eq_card_units_add_one, Nat.card_congr (fixedUnitsEquivKer F p d),
    IsCyclic.card_powMonoidHom_ker, Nat.card_units, hcard, Nat.pow_sub_one_gcd_pow_sub_one]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)

theorem card_fixedSubfield_of_dvd [Finite F] {d n : ℕ} (hcard : Nat.card F = p ^ n)
    (hdn : d ∣ n) : Nat.card (fixedSubfield F p d) = p ^ d := by
  rw [card_fixedSubfield F p hcard, Nat.gcd_eq_right hdn]

end FixedSubfield

section Cyclotomic

variable (R : Type*) [CommRing R]

theorem cyclotomic_product {n : ℕ} (hn : 1 ≤ n) :
    ∏ d ∈ n.divisors, cyclotomic d R = X ^ n - 1 :=
  prod_cyclotomic_eq_X_pow_sub_one hn R

theorem cyclotomic_degree [Nontrivial R] (n : ℕ) :
    (cyclotomic n R).natDegree = Nat.totient n := natDegree_cyclotomic n R

theorem cyclotomic_int_monic (n : ℕ) : (cyclotomic n ℤ).Monic := cyclotomic.monic n ℤ

theorem cyclotomic_from_int (n : ℕ) :
    (cyclotomic n ℤ).map (Int.castRingHom R) = cyclotomic n R := map_cyclotomic_int n R

theorem cyclotomic_rat_irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn

theorem cyclotomic_prime_sum (p : ℕ) [Fact p.Prime] :
    cyclotomic p R = ∑ i ∈ Finset.range p, X ^ i := cyclotomic_prime R p

theorem cyclotomic_prime_at_one (p : ℕ) [Fact p.Prime] :
    (cyclotomic p R).eval 1 = (p : R) := eval_one_cyclotomic_prime

theorem phi_one : cyclotomic 1 R = X - 1 := cyclotomic_one R

theorem phi_two : cyclotomic 2 R = X + 1 := cyclotomic_two R

theorem phi_three : cyclotomic 3 R = X ^ 2 + X + 1 := cyclotomic_three R

theorem phi_four : cyclotomic 4 R = X ^ 2 + 1 := by
  rw [show 4 = 2 * 2 by rfl, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2)]
  simp

theorem phi_six : cyclotomic 6 R = X ^ 2 - X + 1 := cyclotomic_six R

theorem phi_twelve : cyclotomic 12 R = X ^ 4 - X ^ 2 + 1 := by
  rw [show 12 = 6 * 2 by rfl, ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 6)]
  simp [← pow_mul]

end Cyclotomic

end FiniteFieldsCyclotomicCore
