import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Modular Number Theory Classics Core

Four foundational theorems of elementary and algebraic modular number theory,
verified end-to-end with zero `sorry` and standard axioms only:

1. **Wilson's Theorem (Full Biconditional):**
   For `n ≥ 2`, `((n - 1)! : ℤ) ≡ -1 [ZMOD n] ↔ n.Prime`, together with the
   `ZMod n` and natural-number divisibility forms.
2. **Euler's Totient Theorem, Fermat's Little Theorem, Primitive Roots, and
   RSA Correctness:**
   `Nat.Coprime a n → a ^ Nat.totient n ≡ 1 [MOD n]`, Fermat's Little Theorem,
   existence of a primitive root modulo every prime `p`, Carmichael's
   semiprime exponent `Nat.lcm (p - 1) (q - 1)`, and full **RSA correctness**
   `(m ^ e) ^ d ≡ m [MOD p * q]` for **all** `m : ℕ` (including `m` not
   coprime to `p * q`, via CRT).
3. **Constructive Chinese Remainder Theorem (Pairwise Coprime Finite System):**
   Explicit Lagrange/CRT reconstruction formula
   `crtReconstruct m a = ∑ i, a i * M_i * y_i` using Bézout modular inverses,
   satisfying `∀ i, crtReconstruct m a ≡ a i [MOD m i]` and uniqueness modulo
   `∏ i, m i`.
4. **Lucas's Theorem (1878) & Corollaries:**
   Polynomial proof via `(1 + X)^p = 1 + X^p` in `(ZMod p)[X]` that
   `(Nat.choose m n : ZMod p) = (Nat.choose (m / p) (n / p) : ZMod p) * (Nat.choose (m % p) (n % p) : ZMod p)`,
   followed by **Units-Digit Borrow Divisibility (special case of Kummer's theorem)**,
   the base-`p` digit
   domination characterization, and **Sierpiński's Parity Corollary**
   `Odd (Nat.choose m n) ↔ (n &&& m) = n`.
-/

set_option relaxedAutoImplicit false

namespace ModularNumberTheoryClassicsCore

open Finset Polynomial

/-!
## Part 1: Wilson's Theorem (Full Biconditional)
-/

section Wilson

/-- In a field, the only solutions to `x ^ 2 = 1` are `1` and `-1`. -/
theorem zmod_sq_eq_one_iff {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  have h : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  constructor
  · intro hx
    have h0 : (x - 1) * (x + 1) = 0 := by rw [← h, hx, sub_self]
    rcases mul_eq_zero.mp h0 with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  · rintro (rfl | rfl) <;> ring

/-- Wilson's theorem (necessity, `ZMod` form): for prime `p`, `((p - 1)! : ZMod p) = -1`. -/
theorem wilson_zmod_of_prime {p : ℕ} (hp : p.Prime) :
    ((p - 1).factorial : ZMod p) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.wilsons_lemma p

/-- Wilson's theorem (necessity, `ZMOD` form): for prime `p`, `((p - 1)! : ℤ) ≡ -1 [ZMOD p]`. -/
theorem wilson_intModEq_of_prime {p : ℕ} (hp : p.Prime) :
    ((p - 1).factorial : ℤ) ≡ -1 [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact wilson_zmod_of_prime hp

/-- Wilson's theorem (sufficiency / converse): if `n ≥ 2` and `((n - 1)! : ℤ) ≡ -1 [ZMOD n]`,
then `n` is prime. Proved directly via the smallest nontrivial divisor of a composite `n`. -/
theorem prime_of_wilson_intModEq {n : ℕ} (hn : 2 ≤ n)
    (hw : ((n - 1).factorial : ℤ) ≡ -1 [ZMOD n]) : n.Prime := by
  by_contra hnotp
  have hne1 : n ≠ 1 := by omega
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hmin_ge2 : 2 ≤ n.minFac := hmin_prime.two_le
  have hmin_lt : n.minFac < n := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hmin_dvd) with hlt | heq
    · exact hlt
    · exfalso; exact hnotp (heq ▸ hmin_prime)
  have hmin_le : n.minFac ≤ n - 1 := by omega
  have hdvd_fac : n.minFac ∣ (n - 1).factorial :=
    Nat.dvd_factorial (by omega) hmin_le
  have hdvd_succ : n ∣ (n - 1).factorial + 1 := by
    have hsub : (n : ℤ) ∣ ((n - 1).factorial : ℤ) - (-1) :=
      (Int.modEq_iff_dvd.mp hw.symm)
    have hadd : (n : ℤ) ∣ (((n - 1).factorial + 1 : ℕ) : ℤ) := by
      push_cast
      simpa [sub_neg_eq_add] using hsub
    exact Int.natCast_dvd_natCast.mp hadd
  have hdvd_one : n.minFac ∣ 1 := by
    have h1 : n.minFac ∣ (n - 1).factorial + 1 := dvd_trans hmin_dvd hdvd_succ
    exact (Nat.dvd_add_right hdvd_fac).mp h1
  exact absurd (Nat.le_of_dvd zero_lt_one hdvd_one) (by omega)

/-- **Wilson's Theorem (Full Biconditional, `ZMOD` form):**
For `n ≥ 2`, `((n - 1)! : ℤ) ≡ -1 [ZMOD n] ↔ n.Prime`. -/
theorem wilson_intModEq_iff {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1).factorial : ℤ) ≡ -1 [ZMOD n] ↔ n.Prime :=
  ⟨prime_of_wilson_intModEq hn, wilson_intModEq_of_prime⟩

/-- **Wilson's Theorem (Natural Divisibility Biconditional):**
For `n ≥ 2`, `n ∣ (n - 1)! + 1 ↔ n.Prime`. -/
theorem wilson_dvd_iff {n : ℕ} (hn : 2 ≤ n) :
    n ∣ (n - 1).factorial + 1 ↔ n.Prime := by
  rw [← wilson_intModEq_iff hn]
  constructor
  · intro hd
    have hdZ : (n : ℤ) ∣ ((n - 1).factorial : ℤ) - (-1) := by
      rw [sub_neg_eq_add]
      exact_mod_cast hd
    exact (Int.modEq_iff_dvd.mpr hdZ).symm
  · intro hw
    have hdZ : (n : ℤ) ∣ ((n - 1).factorial : ℤ) - (-1) :=
      Int.modEq_iff_dvd.mp hw.symm
    rw [sub_neg_eq_add] at hdZ
    exact_mod_cast hdZ

/-- **Wilson's Theorem (`ZMod` Biconditional):**
For `n ≥ 2`, `((n - 1)! : ZMod n) = -1 ↔ n.Prime`. -/
theorem wilson_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1).factorial : ZMod n) = -1 ↔ n.Prime := by
  rw [← wilson_intModEq_iff hn, ← ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

end Wilson

/-!
## Part 2: Euler's Totient Theorem, Primitive Roots, and RSA Correctness
-/

section EulerAndRSA

/-- **Euler's Totient Theorem (`Nat.ModEq` form):**
If `Nat.Coprime a n`, then `a ^ Nat.totient n ≡ 1 [MOD n]`. -/
theorem euler_totient_theorem {a n : ℕ} (h : Nat.Coprime a n) :
    a ^ Nat.totient n ≡ 1 [MOD n] :=
  Nat.ModEq.pow_totient h

/-- **Euler's Totient Theorem (`ZMod` form):**
If `Nat.Coprime a n`, then `(a : ZMod n) ^ Nat.totient n = 1`. -/
theorem euler_totient_zmod {a n : ℕ} (h : Nat.Coprime a n) :
    (a : ZMod n) ^ Nat.totient n = 1 := by
  have hm := euler_totient_theorem h
  have hz := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
  simpa using hz

/-- **Fermat's Little Theorem (Coprime Form):**
For prime `p` and `¬ p ∣ a`, `a ^ (p - 1) ≡ 1 [MOD p]`. -/
theorem fermat_little_coprime {p a : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ a) :
    a ^ (p - 1) ≡ 1 [MOD p] := by
  have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  simpa [Nat.totient_prime hp] using euler_totient_theorem hcop

/-- **Fermat's Little Theorem (Universal Form):**
For prime `p` and any `a : ℕ`, `a ^ p ≡ a [MOD p]`. -/
theorem fermat_little_all {p a : ℕ} (hp : p.Prime) :
    a ^ p ≡ a [MOD p] := by
  by_cases hdvd : p ∣ a
  · have hp_pos : 0 < p := hp.pos
    have h1 : p ∣ a ^ p := dvd_pow hdvd (by omega)
    have hm1 : a ^ p ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr h1
    have hm2 : a ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdvd
    exact hm1.trans hm2.symm
  · have h1 := fermat_little_coprime hp hdvd
    have hmul : a * a ^ (p - 1) ≡ a * 1 [MOD p] := h1.mul_left a
    have hexp : a * a ^ (p - 1) = a ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp.one_lt.le]
    simpa [hexp] using hmul

/-- Every unit in `(ZMod n)ˣ` has multiplicative order dividing `Nat.totient n`. -/
theorem orderOf_zmod_unit_dvd_totient {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) :
    orderOf u ∣ Nat.totient n := by
  rw [← ZMod.card_units_eq_totient n]
  exact orderOf_dvd_card

/-- **Primitive Root Existence (Gauss):**
For every prime `p`, `(ZMod p)ˣ` has a generator `g` of exact order `p - 1`. -/
theorem exists_primitive_root_mod_prime {p : ℕ} (hp : p.Prime) :
    ∃ g : (ZMod p)ˣ, orderOf g = p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, ?_⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units p]

/-- **Carmichael's Universal Exponent for Semiprimes:**
For distinct primes `p ≠ q` and `a` coprime to `p * q`,
`a ^ Nat.lcm (p - 1) (q - 1) ≡ 1 [MOD p * q]`. -/
theorem carmichael_semiprime_modEq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hcop : Nat.Coprime a (p * q)) :
    a ^ Nat.lcm (p - 1) (q - 1) ≡ 1 [MOD p * q] := by
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hcop_p : Nat.Coprime a p := Nat.Coprime.coprime_mul_right_right hcop
  have hcop_q : Nat.Coprime a q := Nat.Coprime.coprime_mul_left_right hcop
  have hp_mod : a ^ Nat.lcm (p - 1) (q - 1) ≡ 1 [MOD p] := by
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_left (p - 1) (q - 1)
    rw [hk, pow_mul]
    have h1 : a ^ (p - 1) ≡ 1 [MOD p] := by
      simpa [Nat.totient_prime hp] using euler_totient_theorem hcop_p
    simpa using h1.pow k
  have hq_mod : a ^ Nat.lcm (p - 1) (q - 1) ≡ 1 [MOD q] := by
    obtain ⟨k, hk⟩ := Nat.dvd_lcm_right (p - 1) (q - 1)
    rw [hk, pow_mul]
    have h1 : a ^ (q - 1) ≡ 1 [MOD q] := by
      simpa [Nat.totient_prime hq] using euler_totient_theorem hcop_q
    simpa using h1.pow k
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp ⟨hp_mod, hq_mod⟩

/-- Auxiliary lemma for RSA: if `p` is prime and `k ≥ 1` with `p - 1 ∣ k - 1`,
then `m ^ k ≡ m [MOD p]` for **every** `m : ℕ` (whether or not `p ∣ m`). -/
theorem pow_modEq_self_of_prime {p m k : ℕ} (hp : p.Prime) (hk_pos : 1 ≤ k)
    (hdvd : p - 1 ∣ k - 1) : m ^ k ≡ m [MOD p] := by
  by_cases hm : p ∣ m
  · have h1 : p ∣ m ^ k := dvd_pow hm (by omega)
    exact (Nat.modEq_zero_iff_dvd.mpr h1).trans (Nat.modEq_zero_iff_dvd.mpr hm).symm
  · obtain ⟨t, ht⟩ := hdvd
    have hk_eq : k = 1 + (p - 1) * t := by omega
    rw [hk_eq, pow_add, pow_one, pow_mul]
    have hf : m ^ (p - 1) ≡ 1 [MOD p] := fermat_little_coprime hp hm
    have hft : (m ^ (p - 1)) ^ t ≡ 1 [MOD p] := by simpa using hf.pow t
    simpa using hft.mul_left m

/-- **RSA Correctness Theorem (Carmichael / Tight Exponent Form):**
For distinct primes `p ≠ q`, `N = p * q`, and `e * d ≡ 1 [MOD Nat.lcm (p - 1) (q - 1)]`,
`(m ^ e) ^ d ≡ m [MOD N]` holds for **all** `m : ℕ` (including `m` not coprime to `N`). -/
theorem rsa_correctness_carmichael {p q e d m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d ≡ 1 [MOD Nat.lcm (p - 1) (q - 1)]) :
    (m ^ e) ^ d ≡ m [MOD p * q] := by
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hlcm_ge2 : 2 ≤ Nat.lcm (p - 1) (q - 1) := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpos_p : 0 < p - 1 := by omega
    have hpos_q : 0 < q - 1 := by omega
    have hpos_lcm : 0 < Nat.lcm (p - 1) (q - 1) := Nat.lcm_pos hpos_p hpos_q
    by_cases hp_eq2 : p = 2
    · have hq_ge3 : 3 ≤ q := by omega
      have := Nat.le_of_dvd hpos_lcm (Nat.dvd_lcm_right (p - 1) (q - 1))
      omega
    · have hp_ge3 : 3 ≤ p := by omega
      have := Nat.le_of_dvd hpos_lcm (Nat.dvd_lcm_left (p - 1) (q - 1))
      omega
  have hed_ge1 : 1 ≤ e * d := by
    by_contra h0
    have hz : e * d = 0 := by omega
    rw [hz] at hed
    have h1 : 0 % Nat.lcm (p - 1) (q - 1) = 1 % Nat.lcm (p - 1) (q - 1) := hed
    rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at h1
    omega
  have hdvd_lcm : Nat.lcm (p - 1) (q - 1) ∣ e * d - 1 :=
    (Nat.modEq_iff_dvd' hed_ge1).mp hed.symm
  have hdvd_p : p - 1 ∣ e * d - 1 := dvd_trans (Nat.dvd_lcm_left _ _) hdvd_lcm
  have hdvd_q : q - 1 ∣ e * d - 1 := dvd_trans (Nat.dvd_lcm_right _ _) hdvd_lcm
  rw [← pow_mul]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_pq).mp
    ⟨pow_modEq_self_of_prime hp hed_ge1 hdvd_p,
     pow_modEq_self_of_prime hq hed_ge1 hdvd_q⟩

/-- **RSA Correctness Theorem (Euler Totient Form):**
For distinct primes `p ≠ q`, `N = p * q`, and `e * d ≡ 1 [MOD (p - 1) * (q - 1)]`,
`(m ^ e) ^ d ≡ m [MOD N]` holds for **all** `m : ℕ` (including `m` not coprime to `N`). -/
theorem rsa_correctness {p q e d m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hed : e * d ≡ 1 [MOD (p - 1) * (q - 1)]) :
    (m ^ e) ^ d ≡ m [MOD p * q] :=
  rsa_correctness_carmichael hp hq hpq (hed.of_dvd (Nat.lcm_dvd_mul (p - 1) (q - 1)))

end EulerAndRSA

/-!
## Part 3: Constructive Chinese Remainder Theorem (Pairwise Coprime Finite System)
-/

section ConstructiveCRT

/-- Explicit Bézout-derived modular inverse of `a` modulo `n` in `ℕ`.
When `Nat.Coprime a n`, satisfies `a * crtInv a n ≡ 1 [MOD n]`. -/
def crtInv (a n : ℕ) : ℕ :=
  if n = 0 then 1 else (Nat.gcdA a n % (n : ℤ)).toNat

/-- Correctness of `crtInv`: for any `Nat.Coprime a n`, `a * crtInv a n ≡ 1 [MOD n]`. -/
theorem mul_crtInv_modEq_one {a n : ℕ} (hcop : Nat.Coprime a n) :
    a * crtInv a n ≡ 1 [MOD n] := by
  unfold crtInv
  split_ifs with hn
  · subst hn
    have ha : a = 1 := by simpa [Nat.Coprime] using hcop
    simp [ha]
  · have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hrem_nonneg : 0 ≤ Nat.gcdA a n % (n : ℤ) := Int.emod_nonneg _ (ne_of_gt hn_pos)
    rw [← Int.natCast_modEq_iff]
    push_cast
    rw [Int.toNat_of_nonneg hrem_nonneg]
    have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a n + (n : ℤ) * Nat.gcdB a n := by
      have hg := Nat.gcd_eq_gcd_ab a n
      rw [hcop.gcd_eq_one] at hg
      simpa using hg
    have hmod_inv : Nat.gcdA a n % (n : ℤ) ≡ Nat.gcdA a n [ZMOD n] :=
      Int.mod_modEq (Nat.gcdA a n) (n : ℤ)
    have hmul : (a : ℤ) * (Nat.gcdA a n % (n : ℤ)) ≡ (a : ℤ) * Nat.gcdA a n [ZMOD n] :=
      hmod_inv.mul_left (a : ℤ)
    have hstep : (a : ℤ) * Nat.gcdA a n ≡ 1 [ZMOD n] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB a n, ?_⟩
      linarith
    exact hmul.trans hstep

/-- The `i`-th partial product `M_i = ∏_{j ≠ i} m_j`. -/
def crtPartialProd {k : ℕ} (m : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ Finset.univ.erase i, m j

/-- Explicit Lagrange/CRT reconstruction formula `x = ∑_i a_i * M_i * y_i`. -/
def crtReconstruct {k : ℕ} (m a : Fin k → ℕ) : ℕ :=
  ∑ i : Fin k, a i * crtPartialProd m i * crtInv (crtPartialProd m i) (m i)

/-- Under pairwise coprimality, `M_i` is coprime to `m i`. -/
theorem crtPartialProd_coprime {k : ℕ} {m : Fin k → ℕ}
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j)) (i : Fin k) :
    Nat.Coprime (crtPartialProd m i) (m i) := by
  unfold crtPartialProd
  exact Nat.Coprime.prod_left fun j hj => hcop (Finset.ne_of_mem_erase hj)

/-- For `j ≠ i`, `m i` divides the partial product `M_j`. -/
theorem dvd_crtPartialProd_of_ne {k : ℕ} (m : Fin k → ℕ) {i j : Fin k} (hij : i ≠ j) :
    m i ∣ crtPartialProd m j := by
  unfold crtPartialProd
  exact Finset.dvd_prod_of_mem m (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)

/-- **Constructive Chinese Remainder Theorem (Existence & Formula Verification):**
For pairwise coprime moduli `m : Fin k → ℕ` and arbitrary residues `a : Fin k → ℕ`,
the explicit reconstruction `crtReconstruct m a` satisfies
`∀ i, crtReconstruct m a ≡ a i [MOD m i]`. -/
theorem crtReconstruct_modEq {k : ℕ} {m : Fin k → ℕ}
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j)) (a : Fin k → ℕ) (i : Fin k) :
    crtReconstruct m a ≡ a i [MOD m i] := by
  unfold crtReconstruct
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hterm : a i * crtPartialProd m i * crtInv (crtPartialProd m i) (m i) ≡ a i [MOD m i] := by
    rw [mul_assoc]
    have hinv := mul_crtInv_modEq_one (crtPartialProd_coprime hcop i)
    simpa using hinv.mul_left (a i)
  have hrest_dvd : m i ∣ ∑ j ∈ Finset.univ.erase i,
      a j * crtPartialProd m j * crtInv (crtPartialProd m j) (m j) := by
    apply Finset.dvd_sum
    intro j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_crtPartialProd_of_ne m hij) _) _
  have hrest : ∑ j ∈ Finset.univ.erase i,
      a j * crtPartialProd m j * crtInv (crtPartialProd m j) (m j) ≡ 0 [MOD m i] :=
    Nat.modEq_zero_iff_dvd.mpr hrest_dvd
  simpa using hterm.add hrest

/-- Helper: if a family `m` is pairwise coprime on a finset `s` and `m i ∣ d` for all `i ∈ s`,
then `∏ i ∈ s, m i ∣ d`. -/
private theorem prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {m : ι → ℕ} {d : ℕ} (hcop : (s : Set ι).Pairwise fun i j => Nat.Coprime (m i) (m j))
    (hdvd : ∀ i ∈ s, m i ∣ d) : (∏ i ∈ s, m i) ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd : m a ∣ d := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ i ∈ t, m i) ∣ d := by
      apply ih
      · intro i hi j hj hij
        exact hcop (Finset.mem_insert_of_mem hi) (Finset.mem_insert_of_mem hj) hij
      · intro i hi
        exact hdvd i (Finset.mem_insert_of_mem hi)
    have hcop_at : Nat.Coprime (m a) (∏ i ∈ t, m i) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop (Finset.mem_insert_self a t) (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
    exact hcop_at.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

/-- **Chinese Remainder Theorem (Uniqueness Modulo `∏ i, m i`):**
If `m : Fin k → ℕ` is pairwise coprime and `∀ i, x ≡ y [MOD m i]`, then
`x ≡ y [MOD ∏ i : Fin k, m i]`. -/
theorem crt_unique {k : ℕ} {m : Fin k → ℕ}
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j)) {x y : ℕ}
    (hxy : ∀ i : Fin k, x ≡ y [MOD m i]) :
    x ≡ y [MOD ∏ i : Fin k, m i] := by
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hdvd_nat : (∏ i : Fin k, m i) ∣ Int.natAbs ((y : ℤ) - (x : ℤ)) := by
    apply prod_dvd_of_pairwise_coprime
    · intro i _ j _ hij; exact hcop hij
    · intro i _
      have hi : (m i : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hxy i))
      exact Int.natCast_dvd.mp hi
  have hdvd_int : ((∏ i : Fin k, m i : ℕ) : ℤ) ∣ (y : ℤ) - (x : ℤ) :=
    Int.natCast_dvd.mpr hdvd_nat
  simpa using hdvd_int

/-- **Canonical Reduced CRT Solution:**
Reducing `crtReconstruct m a` modulo `∏ i, m i` gives a solution in
`[0, ∏ i, m i)` when all moduli are positive; uniqueness follows from `crt_unique`. -/
theorem crtReconstruct_mod_prod {k : ℕ} {m : Fin k → ℕ}
    (hcop : Pairwise fun i j => Nat.Coprime (m i) (m j))
    (hpos : ∀ i : Fin k, 0 < m i) (a : Fin k → ℕ) :
    let M := ∏ i : Fin k, m i
    crtReconstruct m a % M < M ∧ ∀ i : Fin k, crtReconstruct m a % M ≡ a i [MOD m i] := by
  intro M
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => hpos i
  refine ⟨Nat.mod_lt _ hM_pos, fun i => ?_⟩
  have hmi_dvd : m i ∣ M := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  have hred : crtReconstruct m a % M ≡ crtReconstruct m a [MOD m i] :=
    (Nat.mod_modEq (crtReconstruct m a) M).of_dvd hmi_dvd
  exact hred.trans (crtReconstruct_modEq hcop a i)

end ConstructiveCRT

/-!
## Part 4: Lucas's Theorem (1878), Units-Digit Borrow Divisibility & Sierpiński Parity
-/

section LucasTheorem

/-- **Freshman's Dream in `(ZMod p)[X]`:**
For prime `p`, `(1 + X) ^ p = 1 + X ^ p` in `Polynomial (ZMod p)`. -/
theorem one_add_X_pow_prime {p : ℕ} [Fact p.Prime] :
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p) = 1 + Polynomial.X ^ p := by
  rw [add_pow_char (1 : Polynomial (ZMod p)) Polynomial.X p, one_pow]

/-- Coefficient of `X ^ n` in `(1 + X) ^ m` over any commutative semiring is `Nat.choose m n`. -/
theorem coeff_one_add_X_pow {R : Type*} [CommSemiring R] (m n : ℕ) :
    ((1 + Polynomial.X : Polynomial R) ^ m).coeff n = (Nat.choose m n : R) := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, finsetSum_coeff]
  have hterm : ∀ b : ℕ,
      (Polynomial.X ^ b * (Nat.choose m b : Polynomial R)).coeff n =
        if b = n then (Nat.choose m b : R) else 0 := by
    intro b
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    by_cases h : b = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  by_cases hn : n ∈ Finset.range (m + 1)
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn; simp [hbn]
    · intro hnot; exact absurd hn hnot
  · rw [Finset.sum_eq_zero]
    · simp only [Finset.mem_range] at hn
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · intro b hb
      have hbn : b ≠ n := fun h => hn (h ▸ hb)
      simp [hbn]

/-- Coefficient of `X ^ k` in `(1 + X ^ p) ^ q` over `R`:
equals `(Nat.choose q (k / p) : R)` when `p ∣ k`, and `0` otherwise. -/
theorem coeff_one_add_X_pow_p_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : 0 < p) (q k : ℕ) :
    ((1 + Polynomial.X ^ p : Polynomial R) ^ q).coeff k =
      if p ∣ k then (Nat.choose q (k / p) : R) else 0 := by
  rw [add_comm, add_pow]
  simp only [one_pow, mul_one, ← pow_mul, finsetSum_coeff]
  have hterm : ∀ b : ℕ,
      ((Polynomial.X ^ (p * b) * (Nat.choose q b : Polynomial R)).coeff k) =
        if p * b = k then (Nat.choose q b : R) else 0 := by
    intro b
    rw [mul_comm, ← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul_X_pow]
    by_cases h : p * b = k
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨r, rfl⟩ := hdvd
    rw [Nat.mul_div_cancel_left r hp]
    by_cases hr : r ∈ Finset.range (q + 1)
    · rw [Finset.sum_eq_single r]
      · simp
      · intro b _ hbr
        have hne : p * b ≠ p * r := fun h => hbr (Nat.eq_of_mul_eq_mul_left hp h)
        simp [hne]
      · intro hnot; exact absurd hr hnot
    · rw [Finset.sum_eq_zero]
      · simp only [Finset.mem_range] at hr
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
      · intro b hb
        have hne : p * b ≠ p * r := by
          intro h
          have hbr : b = r := Nat.eq_of_mul_eq_mul_left hp h
          exact hr (hbr ▸ hb)
        simp [hne]
  · apply Finset.sum_eq_zero
    intro b _
    have hne : p * b ≠ k := fun h => hdvd ⟨b, h.symm⟩
    simp [hne]

/-- Polynomial factorization in `(ZMod p)[X]`:
`(1 + X) ^ m = (1 + X ^ p) ^ (m / p) * (1 + X) ^ (m % p)`. -/
theorem one_add_X_pow_div_mod {p : ℕ} [Fact p.Prime] (m : ℕ) :
    ((1 + Polynomial.X : Polynomial (ZMod p)) ^ m) =
      (1 + Polynomial.X ^ p) ^ (m / p) * (1 + Polynomial.X) ^ (m % p) := by
  conv_lhs => rw [← Nat.div_add_mod m p]
  rw [pow_add, pow_mul, one_add_X_pow_prime]

/-- **Lucas's Theorem (1878, `ZMod p` Form):**
For prime `p` and any `m n : ℕ`,
`(Nat.choose m n : ZMod p) = (Nat.choose (m / p) (n / p) : ZMod p) * (Nat.choose (m % p) (n % p) : ZMod p)`. -/
theorem lucas_theorem_zmod {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    (Nat.choose m n : ZMod p) =
      (Nat.choose (m / p) (n / p) : ZMod p) * (Nat.choose (m % p) (n % p) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hpoly := congrArg (fun f : Polynomial (ZMod p) => f.coeff n) (one_add_X_pow_div_mod (p := p) m)
  rw [coeff_one_add_X_pow, Polynomial.coeff_mul] at hpoly
  rw [hpoly]
  have hmem : (p * (n / p), n % p) ∈ Finset.antidiagonal n := by
    rw [Finset.mem_antidiagonal]
    exact Nat.div_add_mod n p
  rw [Finset.sum_eq_single (p * (n / p), n % p)]
  · rw [coeff_one_add_X_pow_p_pow hp.pos, coeff_one_add_X_pow]
    simp [Nat.mul_div_cancel_left _ hp.pos]
  · intro x hx hne
    rw [Finset.mem_antidiagonal] at hx
    rw [coeff_one_add_X_pow_p_pow hp.pos, coeff_one_add_X_pow]
    split_ifs with hdvd
    · by_cases hlt : m % p < x.2
      · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      · exfalso
        have hx2_lt : x.2 < p := lt_of_le_of_lt (Nat.le_of_not_lt hlt) (Nat.mod_lt m hp.pos)
        obtain ⟨q, hq⟩ := hdvd
        have hsum : x.2 + p * q = n := by omega
        have hdiv : n / p = q := by
          rw [← hsum, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hx2_lt, zero_add]
        have hmod : n % p = x.2 := by
          rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2_lt]
        apply hne
        ext
        · simp [hq, hdiv]
        · simp [hmod]
    · simp
  · intro hnot; exact absurd hmem hnot

/-- **Lucas's Theorem (1878, `Nat.ModEq` Form):**
For prime `p` and any `m n : ℕ`,
`Nat.choose m n ≡ Nat.choose (m / p) (n / p) * Nat.choose (m % p) (n % p) [MOD p]`. -/
theorem lucas_theorem_modEq {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    Nat.choose m n ≡ Nat.choose (m / p) (n / p) * Nat.choose (m % p) (n % p) [MOD p] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact lucas_theorem_zmod hp m n

/-- **Units-Digit Borrow Divisibility (special case of Kummer's theorem):**
For prime `p`, if `m % p < n % p` (equivalently, a borrow occurs in the units digit),
then `p ∣ Nat.choose m n`. -/
theorem kummer_dvd_of_mod_lt {p : ℕ} (hp : p.Prime) {m n : ℕ} (hlt : m % p < n % p) :
    p ∣ Nat.choose m n := by
  rw [← ZMod.natCast_eq_zero_iff]
  rw [lucas_theorem_zmod hp m n, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- **Base-`p` Digit Domination Characterization (Full Lucas Non-Divisibility Criterion):**
For prime `p` and any `m n : ℕ`, `p` does not divide `Nat.choose m n` if and only if
every base-`p` digit of `n` is at most the corresponding base-`p` digit of `m`. -/
theorem not_dvd_choose_iff_digits_le {p : ℕ} (hp : p.Prime) (m n : ℕ) :
    ¬ (p ∣ Nat.choose m n) ↔ ∀ k : ℕ, (n / p ^ k) % p ≤ (m / p ^ k) % p := by
  have : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on generalizing n with
  | h m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hn0 : n = 0
      · subst hn0
        simp [hp.not_dvd_one]
      · constructor
        · intro hndvd
          exfalso
          have hchoose : Nat.choose 0 n = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hn0)
          exact hndvd (by simp [hchoose])
        · intro hall
          exfalso
          have hex : ∀ r : ℕ, r ≠ 0 → ∃ k : ℕ, 0 < (r / p ^ k) % p := by
            intro r
            induction r using Nat.strong_induction_on with
            | h r ihr =>
              intro hr0
              by_cases hmod : r % p = 0
              · have hdiv_pos : 0 < r / p := by
                  by_contra h0
                  have hz : r / p = 0 := Nat.eq_zero_of_not_pos h0
                  have h := Nat.div_add_mod r p
                  rw [hz, hmod] at h
                  omega
                have hdiv_lt : r / p < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr0) hp.one_lt
                obtain ⟨k, hk⟩ := ihr (r / p) hdiv_lt (Nat.ne_of_gt hdiv_pos)
                refine ⟨k + 1, ?_⟩
                rw [pow_succ', ← Nat.div_div_eq_div_mul]
                exact hk
              · exact ⟨0, by simp; omega⟩
          obtain ⟨k, hk⟩ := hex n hn0
          have hle := hall k
          simp at hle
          omega
    · have hm_div_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hih : ¬ (p ∣ Nat.choose (m / p) (n / p)) ↔
          ∀ k : ℕ, ((n / p) / p ^ k) % p ≤ ((m / p) / p ^ k) % p := ih (m / p) hm_div_lt (n / p)
      have hne_zero_iff : ¬ (p ∣ Nat.choose m n) ↔ (Nat.choose m n : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
      have hne_div_iff : ¬ (p ∣ Nat.choose (m / p) (n / p)) ↔
          (Nat.choose (m / p) (n / p) : ZMod p) ≠ 0 := by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
      have hrem_iff : (Nat.choose (m % p) (n % p) : ZMod p) ≠ 0 ↔ n % p ≤ m % p := by
        constructor
        · intro hne
          by_contra hgt
          have hlt : m % p < n % p := Nat.lt_of_not_ge hgt
          exact hne (by rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero])
        · intro hle
          rw [ne_eq, ZMod.natCast_eq_zero_iff]
          intro hdvd
          have hlt_p : m % p < p := Nat.mod_lt m hp.pos
          have hmul : Nat.choose (m % p) (n % p) * ((n % p).factorial * (m % p - n % p).factorial) =
              (m % p).factorial := by
            have := Nat.choose_mul_factorial_mul_factorial hle
            linarith
          have hp_dvd_fac : p ∣ (m % p).factorial := by
            rw [← hmul]
            exact dvd_mul_of_dvd_left hdvd _
          have hp_le : p ≤ m % p := by
            by_contra hlt
            have hgt : m % p < p := Nat.lt_of_not_ge hlt
            have hndvd : ¬ p ∣ (m % p).factorial := by
              clear hmul hp_dvd_fac hle hlt_p hlt
              generalize m % p = r at hgt
              induction r with
              | zero => simpa using hp.not_dvd_one
              | succ r ih =>
                rw [Nat.factorial_succ]
                intro hd
                rcases hp.dvd_mul.mp hd with h1 | h2
                · exact absurd (Nat.le_of_dvd (Nat.succ_pos r) h1) (by omega)
                · exact ih (by omega) h2
            exact hndvd hp_dvd_fac
          omega
      rw [hne_zero_iff, lucas_theorem_zmod hp m n, mul_ne_zero_iff, ← hne_div_iff, hrem_iff]
      rw [hih]
      constructor
      · rintro ⟨hdiv, h0⟩ k
        cases k with
        | zero => simpa using h0
        | succ k' =>
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          exact hdiv k'
      · intro hall
        refine ⟨fun k' => ?_, ?_⟩
        · have hk := hall (k' + 1)
          rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hk
          exact hk
        · simpa using hall 0

/-- **Sierpiński Parity Corollary (Base-2 Digit Form):**
`Nat.choose m n` is odd if and only if every binary digit of `n` is at most
the corresponding binary digit of `m`. -/
theorem odd_choose_iff_binary_digits_le (m n : ℕ) :
    Odd (Nat.choose m n) ↔ ∀ k : ℕ, (n / 2 ^ k) % 2 ≤ (m / 2 ^ k) % 2 := by
  rw [← not_dvd_choose_iff_digits_le Nat.prime_two m n]
  rw [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- **Sierpiński Parity Corollary (Bitwise AND Form):**
`Odd (Nat.choose m n) ↔ (n &&& m) = n`. -/
theorem odd_choose_iff_and_eq (m n : ℕ) :
    Odd (Nat.choose m n) ↔ (n &&& m) = n := by
  rw [odd_choose_iff_binary_digits_le]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    have hk := hall k
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hn_lt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm_lt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (n / 2 ^ k) % 2 = 1
    · have h2 : (m / 2 ^ k) % 2 = 1 := by omega
      simp [h1, h2]
    · simp [h1]
  · intro hand k
    have htb : (n &&& m).testBit k = n.testBit k := congrArg (fun x => x.testBit k) hand
    rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at htb
    have hn_lt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hm_lt : (m / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (n / 2 ^ k) % 2 = 1
    · simp only [h1, decide_true, Bool.true_and, decide_eq_true_eq] at htb
      omega
    · omega

end LucasTheorem

end ModularNumberTheoryClassicsCore
