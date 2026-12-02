import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Möbius inversion and Ramanujan sums

Divisor-sum Möbius inversion (additive, ring-valued, and multiplicative) yields:
- Euler totient and von Mangoldt inversion identities (`totient_eq_sum_moebius_*`,
  `vonMangoldt_eq_*`);
- the Liouville divisor-sum square detector (`sum_liouville_divisors`);
- the squarefree indicator (`sum_moebius_sq_dvd`) and counting formula
  `Q(N) = ∑_{1 ≤ d ≤ √N} μ(d) ⌊N / d²⌋` (`card_squarefree_Icc`);
- Kluyver's formula (`ramanujanSum_eq_sum_gcd_divisors`), integrality
  (`ramanujanSum_eq_intCast`, `ramanujanSum_isInt`), and special values (`0`, `1`, primes)
  for Ramanujan sums.
-/

set_option relaxedAutoImplicit false

namespace MobiusDirichletCore

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-! ## Divisor sums and Möbius inversion -/

/-- The divisor sum of the Möbius function is the unit for Dirichlet convolution. -/
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, μ d) = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

/-- The Möbius function is multiplicative. -/
theorem moebius_isMultiplicative : ArithmeticFunction.IsMultiplicative μ :=
  isMultiplicative_moebius

/-- The Möbius function takes coprime products to products. -/
theorem moebius_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    μ (m * n) = μ m * μ n :=
  moebius_isMultiplicative.map_mul_of_coprime h

/-- Additive Möbius inversion, indexed by the argument of the function being inverted. -/
theorem moebius_inversion_add {R : Type*} [AddCommGroup R] {f g : ℕ → R} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, μ (n / d) • g d = f n := by
  simpa only [Nat.sum_divisorsAntidiagonal' (fun a b => μ a • g b)] using
    (sum_eq_iff_sum_smul_moebius_eq (f := f) (g := g))

/-- Ring-valued Möbius inversion. -/
theorem moebius_inversion_ring {R : Type*} [NonAssocRing R] {f g : ℕ → R} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∑ d ∈ n.divisors, (μ (n / d) : R) * g d = f n := by
  simpa only [zsmul_eq_mul] using (moebius_inversion_add (f := f) (g := g))

/-- Multiplicative Möbius inversion in a commutative group. -/
theorem moebius_inversion_mul {G : Type*} [CommGroup G] {f g : ℕ → G} :
    (∀ n > 0, ∏ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∏ d ∈ n.divisors, g d ^ μ (n / d) = f n := by
  simpa only [Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)] using
    (prod_eq_iff_prod_pow_moebius_eq (f := f) (g := g))

/-- Multiplicative inversion for functions nonzero on the positive integers. -/
theorem moebius_inversion_mul_of_nonzero {G : Type*} [CommGroupWithZero G] {f g : ℕ → G}
    (hf : ∀ n > 0, f n ≠ 0) (hg : ∀ n > 0, g n ≠ 0) :
    (∀ n > 0, ∏ d ∈ n.divisors, f d = g n) ↔
      ∀ n > 0, ∏ d ∈ n.divisors, g d ^ μ (n / d) = f n := by
  simpa only [Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)] using
    (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg)

/-! ## Classical arithmetic functions -/

/-- Euler's totient sums to the modulus over its divisors. -/
theorem sum_totient_divisors (n : ℕ) : ∑ d ∈ n.divisors, Nat.totient d = n :=
  Nat.sum_totient n

/-- Möbius inversion of the totient divisor sum, weighted by the divisor. -/
theorem totient_eq_sum_moebius_div_mul (n : ℕ) :
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  exact (moebius_inversion_ring (f := fun d => (Nat.totient d : ℤ)) (g := Nat.cast)
    |>.mp (fun m _ => by exact_mod_cast Nat.sum_totient m) n hn).symm

/-- Möbius inversion of the totient divisor sum, weighted by the complementary divisor. -/
theorem totient_eq_sum_moebius_mul_div (n : ℕ) :
    (Nat.totient n : ℤ) = ∑ d ∈ n.divisors, μ d * ((n / d : ℕ) : ℤ) := by
  rw [totient_eq_sum_moebius_div_mul,
    ← Nat.sum_divisorsAntidiagonal' (fun a b => μ a * (b : ℤ)),
    Nat.sum_divisorsAntidiagonal (fun a b => μ a * (b : ℤ))]

/-- The von Mangoldt function sums to the logarithm over divisors. -/
theorem sum_vonMangoldt_divisors (n : ℕ) : ∑ d ∈ n.divisors, Λ d = Real.log n :=
  vonMangoldt_sum

/-- The von Mangoldt function as a negative Möbius-weighted logarithmic sum. -/
theorem vonMangoldt_eq_neg_sum_moebius_mul_log (n : ℕ) :
    Λ n = - ∑ d ∈ n.divisors, (μ d : ℝ) * Real.log d := by
  rw [← neg_neg (Λ n), ← sum_moebius_mul_log_eq]
  rfl

/-- The von Mangoldt function as the convolution of Möbius with the logarithm. -/
theorem vonMangoldt_eq_sum_moebius_mul_log_div (n : ℕ) :
    Λ n = ∑ d ∈ n.divisors, (μ (n / d) : ℝ) * Real.log d := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  exact (moebius_inversion_ring (f := Λ) (g := fun m => Real.log m)
    |>.mp (fun m _ => sum_vonMangoldt_divisors m) n hn).symm

/-- A product of coprime natural numbers is a square iff both factors are squares. -/
private theorem isSquare_mul_iff_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    IsSquare (a * b) ↔ IsSquare a ∧ IsSquare b := by
  refine ⟨fun h => ?_, fun ⟨ha, hb⟩ => ha.mul hb⟩
  have both (p : ℕ) (hp : p.Prime) : Even (a.factorization p) ∧ Even (b.factorization p) := by
    have he := Nat.isSquare_iff_even_factorization.mp h p hp
    rw [Nat.factorization_mul_apply_of_coprime hab] at he
    by_cases ha : p ∣ a
    · have hb : ¬p ∣ b := fun hb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd ha hb)
      simpa [Nat.factorization_eq_zero_of_not_dvd hb] using he
    · simpa [Nat.factorization_eq_zero_of_not_dvd ha] using he
  exact ⟨Nat.isSquare_iff_even_factorization.mpr (fun p hp => (both p hp).1),
    Nat.isSquare_iff_even_factorization.mpr (fun p hp => (both p hp).2)⟩

/-- The divisor sum of Liouville detects squares on the positive integers. -/
theorem sum_liouville_divisors {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, liouville d) = if IsSquare n then 1 else 0 := by
  rw [← coe_mul_zeta_apply]
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hn rfl).elim
  | one => simp [liouville_apply_one]
  | prime_pow p k hp _ =>
    have hs : IsSquare (p ^ k) ↔ Even k := by
      refine ⟨fun h => ?_, fun h => h.isSquare_pow p⟩
      simpa only [Nat.factorization_pow_self hp] using
        Nat.isSquare_iff_even_factorization.mp h p hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    simp only [liouville_apply (pow_ne_zero _ hp.ne_zero), cardFactors_apply_prime_pow hp, hs]
    simpa only [Fin.sum_univ_eq_sum_range, Nat.even_add_one, ite_not] using
      Fin.sum_neg_one_pow ℤ (k + 1)
  | coprime a b ha hb hab iha ihb =>
    rw [(isMultiplicative_liouville.mul isMultiplicative_zeta.natCast).map_mul_of_coprime hab,
      iha (by omega), ihb (by omega)]
    simp only [isSquare_mul_iff_of_coprime hab]
    split_ifs <;> simp_all

/-- Summing Möbius over divisors `d` with `d ^ 2 ∣ n` detects squarefree integers. -/
theorem sum_moebius_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), μ d) = if Squarefree n then 1 else 0 := by
  have hr : Nat.floorRoot 2 n ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hn⟩
  have hdiv : n.divisors.filter (fun d => d ^ 2 ∣ n) = (Nat.floorRoot 2 n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, ← Nat.pow_dvd_iff_dvd_floorRoot]
    constructor
    · exact fun h => ⟨h.2, hr⟩
    · rintro ⟨hs, _⟩
      exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hs, hn⟩, hs⟩
  have hs : Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
    constructor
    · intro h d hd
      apply Nat.isUnit_iff.mpr
      apply Nat.eq_one_of_dvd_one
      rw [← h, ← Nat.pow_dvd_iff_dvd_floorRoot, pow_two]
      exact hd
    · intro h
      exact Nat.isUnit_iff.mp (h _ (by simpa only [← pow_two] using
        (Nat.floorRoot_pow_dvd (n := 2) (a := n))))
  simp only [hdiv, sum_moebius_divisors, hs]

/-- Count the squarefree integers from one through `N`:
`Q(N) = ∑_{1 ≤ d ≤ √N} μ(d) ⌊N / d²⌋`. -/
theorem card_squarefree_Icc (N : ℕ) :
    (((Icc 1 N).filter Squarefree).card : ℤ) =
      ∑ d ∈ Icc 1 (Nat.sqrt N), μ d * ((N / d ^ 2 : ℕ) : ℤ) := by
  have hdiv {n : ℕ} (hn : n ∈ Icc 1 N) :
      n.divisors.filter (fun d => d ^ 2 ∣ n) =
        (Icc 1 N.sqrt).filter (fun d => d ^ 2 ∣ n) := by
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    ext d
    simp only [mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hs⟩
      have hbound := (Nat.le_of_dvd hn₁ hs).trans hn₂
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn₁, Nat.le_sqrt'.mpr hbound⟩, hs⟩
    · rintro ⟨_, hs⟩
      exact ⟨⟨(dvd_pow_self d (by decide : 2 ≠ 0)).trans hs, by omega⟩, hs⟩
  have hI : Icc 1 N = Ioc 0 N := Icc_succ_left_eq_Ioc 0 N
  calc
    _ = ∑ n ∈ Icc 1 N, (if Squarefree n then (1 : ℤ) else 0) := (sum_boole ..).symm
    _ = ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N.sqrt, if d ^ 2 ∣ n then μ d else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [← sum_moebius_sq_dvd (Nat.ne_of_gt (mem_Icc.mp hn).1), hdiv hn, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← sum_filter, sum_const, hI, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

/-! ## Ramanujan sums -/

/-- The Ramanujan sum `c_q(n)` over reduced residues `1 ≤ a ≤ q` for `n : ℕ`
(taking the junk value `0` at `q = 0`). -/
noncomputable def ramanujanSum (q n : ℕ) : ℂ :=
  ∑ a ∈ (Icc 1 q).filter (fun a => a.Coprime q),
    Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * (n : ℂ) / (q : ℂ))

/-- Orthogonality of the exponential characters on a complete residue system. -/
theorem sum_exp_Icc {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ a ∈ Icc 1 q, Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * n / q)) =
      if q ∣ n then (q : ℂ) else 0 := by
  let z := Complex.exp (2 * Real.pi * Complex.I / (q : ℂ))
  have hz : IsPrimitiveRoot z q := Complex.isPrimitiveRoot_exp q hq.ne'
  have term (a : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * n / q) = (z ^ n) ^ a := by
    dsimp [z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [term]
  by_cases hd : q ∣ n
  · simp [(hz.pow_eq_one_iff_dvd n).mpr hd, hd]
  · have hne : z ^ n ≠ 1 := mt (hz.pow_eq_one_iff_dvd n).mp hd
    have hpow : (z ^ n) ^ q = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [ite_eq_right hd, ← Ico_succ_right_eq_Icc 1 q, sum_Ico_eq_sum_range]
    change (∑ k ∈ range q, (z ^ n) ^ (1 + k)) = 0
    simp only [pow_add, pow_one, ← mul_sum]
    rw [geom_sum_eq hne, hpow]
    simp

/-- Multiplication by `g` identifies the reduced residues modulo `d` with the
residues modulo `g * d` having gcd exactly `g`, preserving the exponential. -/
private theorem ramanujanSum_gcd_fiber {g d : ℕ} (hg : 0 < g) (n : ℕ) :
    ramanujanSum d n =
      ∑ a ∈ (Icc 1 (g * d)).filter (fun a => a.gcd (g * d) = g),
        Complex.exp (2 * Real.pi * Complex.I * (a : ℂ) * n / (g * d : ℕ)) := by
  unfold ramanujanSum
  apply sum_bij (fun b _ => g * b)
  · intro b hb
    obtain ⟨hb, hc⟩ := mem_filter.mp hb
    obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg hb₁, Nat.mul_le_mul_left g hb₂⟩,
      by rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hg h
  · intro a ha
    obtain ⟨ha, he⟩ := mem_filter.mp ha
    obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
    obtain ⟨b, rfl⟩ : g ∣ a := he ▸ Nat.gcd_dvd_left a (g * d)
    have hb : 0 < b := Nat.pos_of_mul_pos_left ha₁
    have hc : b.gcd d = 1 := by
      apply Nat.eq_of_mul_eq_mul_left hg
      simpa only [Nat.gcd_mul_left, mul_one] using he
    exact ⟨b, mem_filter.mpr ⟨mem_Icc.mpr ⟨hb, Nat.le_of_mul_le_mul_left ha₂ hg⟩, hc⟩, rfl⟩
  · intro b _
    have hg' : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
    push_cast
    congr 1
    ring_nf
    simp [hg']

/-- Summing Ramanujan sums over all divisors recovers the complete exponential sum. -/
theorem sum_ramanujanSum_divisors {q : ℕ} (hq : 0 < q) (n : ℕ) :
    (∑ d ∈ q.divisors, ramanujanSum d n) = if q ∣ n then (q : ℂ) else 0 := by
  rw [← sum_exp_Icc hq, ← Nat.sum_div_divisors q (fun d => ramanujanSum d n)]
  have hmap (a : ℕ) (_ : a ∈ Icc 1 q) : a.gcd q ∈ q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q, hq.ne'⟩
  refine (sum_congr rfl (fun g hg => ?_)).trans (sum_fiberwise_of_maps_to hmap _)
  obtain ⟨d, hd⟩ := Nat.dvd_of_mem_divisors hg
  have hg' := Nat.pos_of_mem_divisors hg
  subst q
  rw [Nat.mul_div_cancel_left d hg']
  exact ramanujanSum_gcd_fiber hg' n

/-- Kluyver's formula expresses the Ramanujan sum as a sum over the divisors of the gcd. -/
theorem ramanujanSum_eq_sum_gcd_divisors {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ramanujanSum q n = ∑ d ∈ (Nat.gcd q n).divisors, (d : ℂ) * (μ (q / d) : ℂ) := by
  have hinv := (moebius_inversion_ring (f := fun d => ramanujanSum d n)
    (g := fun d => if d ∣ n then (d : ℂ) else 0)).mp
      (fun _ hd => sum_ramanujanSum_divisors hd n) q hq
  have hdiv : q.divisors.filter (fun d => d ∣ n) = (q.gcd n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hg : q.gcd n ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_left n hq)
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, hg⟩, fun h => ⟨⟨h.1.1, hq.ne'⟩, h.1.2⟩⟩
  rw [← hinv, ← hdiv, sum_filter]
  apply sum_congr rfl
  intro d _
  split_ifs <;> simp [mul_comm]

/-- The integer whose complex cast is the Ramanujan sum. -/
theorem ramanujanSum_eq_intCast {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ramanujanSum q n = ((∑ d ∈ (Nat.gcd q n).divisors, (d : ℤ) * μ (q / d) : ℤ) : ℂ) := by
  rw [ramanujanSum_eq_sum_gcd_divisors hq]
  push_cast
  rfl

/-- Every Ramanujan sum of positive modulus is an integer. -/
theorem ramanujanSum_isInt {q : ℕ} (hq : 0 < q) (n : ℕ) :
    ∃ k : ℤ, ramanujanSum q n = k :=
  ⟨_, ramanujanSum_eq_intCast hq n⟩

/-- At frequency zero, the Ramanujan sum counts reduced residues. -/
theorem ramanujanSum_zero {q : ℕ} (hq : 0 < q) :
    ramanujanSum q 0 = (Nat.totient q : ℂ) := by
  rw [ramanujanSum_eq_intCast hq, Nat.gcd_zero_right]
  have h := (totient_eq_sum_moebius_div_mul q).symm
  rw [sum_congr rfl (fun d (_ : d ∈ q.divisors) => mul_comm (d : ℤ) (μ (q / d))), h]
  rfl

/-- At frequency one, the Ramanujan sum is the Möbius function. -/
theorem ramanujanSum_one {q : ℕ} (hq : 0 < q) : ramanujanSum q 1 = (μ q : ℂ) := by
  simp [ramanujanSum_eq_sum_gcd_divisors hq]

/-- A prime modulus gives two values, determined by divisibility of the frequency. -/
theorem ramanujanSum_prime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ramanujanSum p n = if p ∣ n then ((p : ℂ) - 1) else -1 := by
  rw [ramanujanSum_eq_sum_gcd_divisors hp.pos]
  by_cases hd : p ∣ n
  · rw [ite_eq_left hd, Nat.gcd_eq_left_iff_dvd.mpr hd, hp.divisors,
      sum_insert (by simpa using hp.ne_one.symm), sum_singleton]
    simp [moebius_apply_prime hp, Nat.div_self hp.pos, sub_eq_neg_add]
  · simp [hd, (hp.coprime_iff_not_dvd.mpr hd).gcd_eq_one, moebius_apply_prime hp]

end MobiusDirichletCore
