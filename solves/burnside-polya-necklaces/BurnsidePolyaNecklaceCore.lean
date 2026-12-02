import Mathlib

/-!
# Orbit counting, colorings, and necklaces

A coloring fixed by a permutation descends to its set of cycles. For a rotation of
a cyclic domain, all cycles have the same length, namely the order of the rotation.
Grouping rotations by this order gives the divisor sum for necklaces.

Headline results: Burnside's lemma (`burnside`), unweighted Pólya color counting
(`polya`), the cyclic necklace divisor sum (`necklace_formula`), the prime-length
specialization and Fermat's little theorem (`prime_necklace_formula`, `fermat_modEq`,
`fermat_dvd`), and exact binary necklace counts for lengths 4, 5, and 6 (`6, 8, 14`).
-/

namespace BurnsidePolyaNecklaceCore

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

open scoped Classical

/-- Burnside's lemma. Mathlib's double count identifies the pairs `(g, x)` satisfying
`g • x = x` first with the fixed-point fibers, then with one copy of the group per
orbit via orbit-stabilizer. -/
theorem burnside (G X : Type*) [Group G] [Fintype G] [Fintype X] [MulAction G X] :
    Fintype.card G * Fintype.card (Quotient (MulAction.orbitRel G X)) =
      ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
  rw [Nat.mul_comm, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group]

/-- A coloring with a specified domain, on which a group can act by moving positions. -/
@[ext] structure Coloring (D : Type*) (k : ℕ) where
  toFun : D → Fin k

namespace Coloring

variable {G D : Type*} {k : ℕ}

noncomputable instance [Fintype D] : Fintype (Coloring D k) :=
  Fintype.ofEquiv (D → Fin k) ⟨Coloring.mk, Coloring.toFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance [Group G] [MulAction G D] : MulAction G (Coloring D k) where
  smul g f := ⟨fun d ↦ f.toFun (g⁻¹ • d)⟩
  one_smul f := by
    apply Coloring.ext
    funext d
    change f.toFun ((1 : G)⁻¹ • d) = f.toFun d
    simp
  mul_smul g h f := by
    apply Coloring.ext
    funext d
    change f.toFun ((g * h)⁻¹ • d) = f.toFun (h⁻¹ • (g⁻¹ • d))
    simp [mul_smul]

@[simp] theorem smul_toFun [Group G] [MulAction G D] (g : G) (f : Coloring D k) (d : D) :
    (g • f).toFun d = f.toFun (g⁻¹ • d) := rfl

end Coloring

/-- The cycles of an element are the orbits of the subgroup it generates. -/
noncomputable def numCycles {G D : Type*} [Group G] [Fintype D] [MulAction G D] (g : G) : ℕ :=
  Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers g) D))

section Polya

variable {G D : Type*} [Group G] [MulAction G D] {k : ℕ}

/-- Being fixed by a generator is equivalent to assigning equal colors to any two
positions related by an integral power of that generator. -/
theorem fixed_iff_constant_on_orbits (g : G) (f : Coloring D k) :
    f ∈ MulAction.fixedBy (Coloring D k) g ↔
      ∀ a b : D, MulAction.orbitRel (Subgroup.zpowers g) D a b → f.toFun a = f.toFun b := by
  constructor
  · intro hf a b ⟨⟨h, hh⟩, hab⟩
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
    subst a
    have hj := MulAction.mem_fixedBy_zpow hf j
    have heq := congrArg (fun c : Coloring D k ↦ c.toFun ((g ^ j) • b)) hj
    simpa using heq.symm
  · intro h
    apply Coloring.ext
    funext d
    exact h _ d ⟨⟨g⁻¹, (Subgroup.zpowers g).inv_mem (Subgroup.mem_zpowers g)⟩, rfl⟩

/-- Descent to cycles and pullback along the quotient map are inverse operations. -/
def fixedColoringEquiv (g : G) (k : ℕ) :
    MulAction.fixedBy (Coloring D k) g ≃
      (Quotient (MulAction.orbitRel (Subgroup.zpowers g) D) → Fin k) where
  toFun f := Quotient.lift f.val.toFun ((fixed_iff_constant_on_orbits g f.val).mp f.property)
  invFun c := ⟨⟨fun d ↦ c (Quotient.mk _ d)⟩,
    (fixed_iff_constant_on_orbits g _).mpr (fun _ _ h ↦ congrArg c (Quotient.sound h))⟩
  left_inv _ := rfl
  right_inv c := by
    funext q
    exact Quotient.inductionOn q (fun _ ↦ rfl)

/-- Each cycle independently receives one of the `k` colors. -/
theorem card_fixedColoring [Fintype D] (g : G) (k : ℕ) :
    Fintype.card (MulAction.fixedBy (Coloring D k) g) = k ^ numCycles (D := D) g := by
  rw [Fintype.card_congr (fixedColoringEquiv (D := D) g k), Fintype.card_fun, Fintype.card_fin]
  rfl

/-- Pólya's unweighted color-counting theorem (all color weights equal to `1`),
in a form without division. -/
theorem polya (G D : Type*) [Group G] [Fintype G] [Fintype D] [MulAction G D] (k : ℕ) :
    Fintype.card G * Fintype.card (Quotient (MulAction.orbitRel G (Coloring D k))) =
      ∑ g : G, k ^ numCycles (D := D) g := by
  simp only [burnside, card_fixedColoring]

end Polya

section Necklaces

open Multiplicative

/-- The standard action obtained from the additive action on itself is translation. -/
theorem rotation_smul {n : ℕ} (r x : ZMod n) : ofAdd r • x = r + x := rfl

/-- Colorings of the cyclic domain of length `n > 0`, up to rotation only (no reflections). -/
noncomputable def numNecklaces (n k : ℕ) [NeZero n] : ℕ :=
  Fintype.card (Quotient (MulAction.orbitRel (Multiplicative (ZMod n)) (Coloring (ZMod n) k)))

private theorem rotation_order {n : ℕ} [NeZero n] (r : ZMod n) :
    addOrderOf r = n / Nat.gcd n r.val := by
  simpa only [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe r.val (NeZero.ne n)

/-- A translation subgroup acts freely. Burnside applied to this subgroup therefore
counts each orbit with multiplicity equal to the subgroup order. -/
theorem numCycles_rotation {n : ℕ} [NeZero n] (r : ZMod n) :
    numCycles (D := ZMod n) (ofAdd r) = Nat.gcd n r.val := by
  let H := Subgroup.zpowers (ofAdd r)
  have hcount : Fintype.card H * numCycles (D := ZMod n) (ofAdd r) = n := calc
    _ = ∑ h : H, Fintype.card (MulAction.fixedBy (ZMod n) h) := by
      simpa only [numCycles, Fintype.card_eq_nat_card] using burnside H (ZMod n)
    _ = Fintype.card (MulAction.fixedBy (ZMod n) (1 : H)) := by
      apply Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _)
      intro h _ hh
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun ⟨x, hx⟩ ↦ hh (Subtype.ext ?_)⟩
      change (h.val.toAdd : ZMod n) + x = x at hx
      change h.val.toAdd = (0 : ZMod n)
      exact add_right_cancel (hx.trans (zero_add x).symm)
    _ = n := by simp [MulAction.fixedBy_one_eq_univ]
  have horder : Fintype.card H = n / Nat.gcd n r.val := by
    rw [Fintype.card_eq_nat_card, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf, rotation_order]
  rw [← Nat.div_div_self (Nat.gcd_dvd_left n r.val) (NeZero.ne n), ← horder]
  exact Nat.eq_div_of_mul_eq_right Fintype.card_ne_zero hcount

/-- The fiber of the rotation-order map above a divisor has totient cardinality. -/
theorem card_rotation_order {n d : ℕ} [NeZero n] (hd : d ∈ n.divisors) :
    (Finset.univ.filter (fun r : ZMod n ↦ n / Nat.gcd n r.val = d)).card = Nat.totient d := by
  simp_rw [← rotation_order]
  apply IsAddCyclic.card_addOrderOf_eq_totient
  simpa only [ZMod.card] using (Nat.mem_divisors.mp hd).1

/-- Group the rotations in Pólya's sum by their order `d`. Each of those rotations
has `n / d` cycles. -/
theorem necklace_formula (n k : ℕ) [NeZero n] :
    n * numNecklaces n k = ∑ d ∈ n.divisors, Nat.totient d * k ^ (n / d) := by
  let ord (r : ZMod n) := n / Nat.gcd n r.val
  have hdiv (r : ZMod n) : ord r ∈ n.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n r.val), NeZero.ne n⟩
  calc
    n * numNecklaces n k = ∑ g : Multiplicative (ZMod n), k ^ numCycles (D := ZMod n) g := by
      simpa only [Fintype.card_multiplicative, ZMod.card, numNecklaces] using
        polya (Multiplicative (ZMod n)) (ZMod n) k
    _ = ∑ r : ZMod n, k ^ numCycles (D := ZMod n) (ofAdd r) :=
      (ofAdd.sum_comp _).symm
    _ = ∑ r : ZMod n, k ^ (n / ord r) := by
      simp only [numCycles_rotation, ord, Nat.div_div_self (Nat.gcd_dvd_left _ _) (NeZero.ne n)]
    _ = ∑ d ∈ n.divisors, ∑ r : ZMod n with ord r = d, k ^ (n / d) :=
      (Finset.sum_fiberwise_of_maps_to' (fun r _ ↦ hdiv r) (fun d ↦ k ^ (n / d))).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.sum_const, smul_eq_mul, ord, card_rotation_order hd]

/-- For a prime length only the identity rotation has more than one cycle. -/
theorem prime_necklace_formula {p : ℕ} (hp : p.Prime) (k : ℕ) :
    letI : NeZero p := ⟨hp.ne_zero⟩
    p * numNecklaces p k = k ^ p + (p - 1) * k := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  simpa [hp.divisors, hp.ne_one.symm, Nat.totient_prime hp, hp.pos] using necklace_formula p k

/-- Fermat's congruence follows by reducing the prime necklace count modulo `p`. -/
theorem fermat_modEq {p : ℕ} (hp : p.Prime) (k : ℕ) : k ^ p ≡ k [MOD p] := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have h : k ^ p + p * k = k + p * numNecklaces p k := by
    rw [prime_necklace_formula hp, Nat.sub_mul]
    have hk : k ≤ p * k := by simpa using Nat.mul_le_mul_right k hp.one_le
    omega
  simpa [Nat.ModEq] using congrArg (· % p) h

/-- Natural-number divisibility form of the same congruence. -/
theorem fermat_dvd {p : ℕ} (hp : p.Prime) (k : ℕ) : p ∣ k ^ p - k :=
  (fermat_modEq hp k).symm.dvd'

/-- Exact binary necklace count for length `4`: `N(4, 2) = 6`. -/
theorem numNecklaces_four_two : numNecklaces 4 2 = 6 := by
  have h := necklace_formula 4 2
  have hsum : (∑ d ∈ Nat.divisors 4, Nat.totient d * 2 ^ (4 / d)) = 24 := by decide
  omega

/-- Exact binary necklace count for length `5`: `N(5, 2) = 8`. -/
theorem numNecklaces_five_two : numNecklaces 5 2 = 8 := by
  have h := prime_necklace_formula (p := 5) (by decide) 2
  omega

/-- Exact binary necklace count for length `6`: `N(6, 2) = 14`. -/
theorem numNecklaces_six_two : numNecklaces 6 2 = 14 := by
  have h := necklace_formula 6 2
  have hsum : (∑ d ∈ Nat.divisors 6, Nat.totient d * 2 ^ (6 / d)) = 84 := by decide
  omega

end Necklaces

end BurnsidePolyaNecklaceCore
