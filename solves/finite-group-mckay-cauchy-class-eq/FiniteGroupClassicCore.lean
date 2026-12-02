import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.ClassEquation

/-! # Classical theorems on finite groups

This module formalizes several foundational results on finite groups:

* **McKay's proof of Cauchy's theorem** (J. H. McKay, "Another proof of Cauchy's group theorem",
  *Amer. Math. Monthly* 66 (1959), 119): cyclic rotation on ordered product-one `p`-tuples,
  with all products taken in list order even when the ambient group is nonabelian.
* **The class equation and finite `p`-groups**: splitting conjugacy classes into central
  singletons and noncentral orbits, yielding `p ∣ |Z(G)|` and a nontrivial center.
* **Small-group structure**: groups with cyclic central quotient, exponent-2 groups, prime-order
  groups, commutativity of groups of order `p²`, and the exhaustive isomorphism dichotomy
  `G ≃* ℤ/p²` or `G ≃* ℤ/p × ℤ/p` for `|G| = p²`.
-/

set_option relaxedAutoImplicit false

namespace FiniteGroupClassicCore

open MulAction Subgroup
open scoped Classical

section McKay

variable (G : Type*) [Group G]

/-- Product-one tuples, with factors in increasing index order. -/
def McKayTuple (p : ℕ) := { f : Fin p → G // (List.ofFn f).prod = 1 }

noncomputable instance (p : ℕ) [Fintype G] : Fintype (McKayTuple G p) :=
  inferInstanceAs (Fintype { f : Fin p → G // (List.ofFn f).prod = 1 })

/-- Deleting the first entry is reversible: it is the inverse of the tail product. -/
def tailEquiv (n : ℕ) : McKayTuple G (n + 1) ≃ (Fin n → G) where
  toFun t i := t.1 i.succ
  invFun f := ⟨Fin.cons (List.ofFn f).prod⁻¹ f, by simp [List.ofFn_succ]⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    have h := t.2
    rw [List.ofFn_succ, List.prod_cons] at h
    exact (eq_inv_of_mul_eq_one_left h).symm
  right_inv _ := rfl

/-- A finite group `G` has `|G|^(p - 1)` ordered product-one `p`-tuples for any `p > 0`. -/
theorem card_mckayTuple [Fintype G] {p : ℕ} (hp : 0 < p) :
    Fintype.card (McKayTuple G p) = Fintype.card G ^ (p - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  simpa using Fintype.card_congr (tailEquiv G n)

variable {G} {p : ℕ}

omit [Group G] in
private theorem ofFn_shift (f : Fin p → G) (k : Fin p) :
    List.ofFn (fun i => f (i + k)) = (List.ofFn f).rotate k.val := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp [List.getElem_rotate, Fin.add_def]

section Rotation

variable [NeZero p]

/-- Cyclic shift action of `Multiplicative (ZMod p)` on product-one `p`-tuples.
Translation of the indices cuts the list into two blocks and exchanges them;
the rotated product is one because the two block products are mutual inverses. -/
instance shiftAction : MulAction (Multiplicative (ZMod p)) (McKayTuple G p) where
  smul a t := ⟨fun i => t.1 (i + (ZMod.finEquiv p).symm a.toAdd), by
    rw [ofFn_shift, List.rotate_eq_drop_append_take_mod, List.prod_append, mul_eq_one_comm,
      ← List.prod_append, List.take_append_drop]
    exact t.2⟩
  one_smul t := Subtype.ext (funext fun i => by
    change t.1 (i + (ZMod.finEquiv p).symm 0) = _
    simp)
  mul_smul a b t := Subtype.ext (funext fun i => by
    change t.1 (i + (ZMod.finEquiv p).symm (a.toAdd + b.toAdd)) = _
    simp only [map_add, ← add_assoc]
    rfl)

/-- A product-one tuple is fixed by the cyclic shift action iff all its entries are equal. -/
theorem fixed_iff_constant (t : McKayTuple G p) :
    t ∈ fixedPoints (Multiplicative (ZMod p)) (McKayTuple G p) ↔
      ∃ g : G, ∀ i, t.1 i = g := by
  constructor
  · intro h
    refine ⟨t.1 0, fun i => ?_⟩
    have e := congrArg (fun s : McKayTuple G p => s.1 0)
      (h (Multiplicative.ofAdd (ZMod.finEquiv p i)))
    change t.1 (0 + (ZMod.finEquiv p).symm (ZMod.finEquiv p i)) = t.1 0 at e
    simpa using e
  · rintro ⟨g, hg⟩ a
    exact Subtype.ext (funext fun i => (hg _).trans (hg i).symm)

/-- Evaluation at zero identifies the fixed tuples with the roots of the power equation. -/
def fixedEquivRoots :
    fixedPoints (Multiplicative (ZMod p)) (McKayTuple G p) ≃ { g : G // g ^ p = 1 } where
  toFun t := ⟨t.1.1 0, by
    obtain ⟨g, hg⟩ := (fixed_iff_constant t.1).mp t.2
    have h := t.1.2
    rw [funext hg, List.ofFn_const, List.prod_replicate] at h
    rwa [hg]⟩
  invFun g := ⟨⟨fun _ => g.1, by simpa [List.ofFn_const] using g.2⟩,
    (fixed_iff_constant _).mpr ⟨g.1, fun _ => rfl⟩⟩
  left_inv t := by
    obtain ⟨g, hg⟩ := (fixed_iff_constant t.1).mp t.2
    exact Subtype.ext (Subtype.ext (funext fun i => (hg 0).trans (hg i).symm))
  right_inv _ := rfl

/-- For prime `p`, every non-fixed product-one tuple has an orbit of size `p`. -/
theorem card_orbit_of_not_fixed [Fintype G] (hp : p.Prime) (t : McKayTuple G p)
    (ht : t ∉ fixedPoints (Multiplicative (ZMod p)) (McKayTuple G p)) :
    Fintype.card (orbit (Multiplicative (ZMod p)) t) = p := by
  have h := card_orbit_mul_card_stabilizer_eq_card_group (Multiplicative (ZMod p)) t
  have hc : Fintype.card (Multiplicative (ZMod p)) = p := by simp
  rw [hc] at h
  exact (hp.eq_one_or_self_of_dvd _ (Dvd.intro _ h)).resolve_left
    (fun e => ht (mem_fixedPoints_iff_card_orbit_eq_one.mpr e))

/-- For prime `p`, every non-fixed product-one tuple has trivial stabilizer. -/
theorem stabilizer_of_not_fixed [Fintype G] (hp : p.Prime) (t : McKayTuple G p)
    (ht : t ∉ fixedPoints (Multiplicative (ZMod p)) (McKayTuple G p)) :
    stabilizer (Multiplicative (ZMod p)) t = ⊥ := by
  apply Subgroup.card_eq_one.mp
  rw [Nat.card_eq_fintype_card]
  apply Nat.eq_of_mul_eq_mul_left hp.pos
  simpa [card_orbit_of_not_fixed hp t ht] using
    card_orbit_mul_card_stabilizer_eq_card_group (Multiplicative (ZMod p)) t

end Rotation

/-- McKay's divisibility lemma: if a prime `p` divides `|G|`, then `p` divides the number of
solutions to `g ^ p = 1` in `G`. -/
theorem mckay_divisibility [Fintype G] (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    p ∣ Fintype.card { g : G // g ^ p = 1 } := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let A := Multiplicative (ZMod p)
  let F : SubMulAction A (McKayTuple G p) :=
    { carrier := fixedPoints A (McKayTuple G p)
      smul_mem' := fun a _ ht => (ht a).symm ▸ ht }
  -- The complement is a free A-set: its cardinality is the number of orbits times p.
  have free (t : ↥Fᶜ) : stabilizer A t = ⊥ :=
    (SubMulAction.stabilizer_of_subMul t).trans (stabilizer_of_not_fixed hp t.1 t.2)
  have e := selfEquivOrbitsQuotientProd free
  have hc : Nat.card A = p := by simp [A, Nat.card_eq_fintype_card]
  have hmove : p ∣ Nat.card ↥Fᶜ := by
    rw [Nat.card_congr e, Nat.card_prod, hc]
    exact dvd_mul_left _ _
  have split := Nat.card_congr (Equiv.sumCompl (· ∈ F))
  change Nat.card (↥F ⊕ ↥Fᶜ) = Nat.card (McKayTuple G p) at split
  rw [Nat.card_sum] at split
  have htotal : p ∣ Nat.card (McKayTuple G p) := by
    rw [Nat.card_eq_fintype_card, card_mckayTuple G hp.pos]
    exact hd.trans (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp.one_lt))
  have hfixed := (Nat.dvd_add_iff_left hmove).mpr (split ▸ htotal)
  change p ∣ Nat.card (fixedPoints (Multiplicative (ZMod p)) (McKayTuple G p)) at hfixed
  rwa [Nat.card_congr fixedEquivRoots, Nat.card_eq_fintype_card] at hfixed

/-- If a prime `p` divides `|G|`, then `G` has at least `p - 1` elements of exact order `p`. -/
theorem exact_order_lower_bound [Fintype G] (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    p - 1 ≤ Fintype.card { g : G // orderOf g = p } := by
  have splitRoots (g : G) : g ^ p = 1 ↔ g = 1 ∨ orderOf g = p := by
    rw [← orderOf_dvd_iff_pow_eq_one, Nat.dvd_prime hp, orderOf_eq_one_iff]
  have h := mckay_divisibility hp hd
  rw [Fintype.card_congr (Equiv.subtypeEquivRight splitRoots),
    Fintype.card_subtype_or_disjoint, Fintype.card_subtype_eq] at h
  · have := Nat.le_of_dvd (by omega) h
    omega
  · intro f hf hg g hfg
    have e := hf g hfg
    have o := hg g hfg
    exact hp.ne_one (by simpa [show g = 1 from e] using o.symm)

/-- Cauchy's theorem: if a prime `p` divides `|G|`, then `G` contains an element of order `p`. -/
theorem cauchy [Fintype G] (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    ∃ g : G, orderOf g = p := by
  have h := exact_order_lower_bound hp hd
  have hp' := hp.one_lt
  obtain ⟨g⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card {g : G // orderOf g = p} by omega)
  exact ⟨g.1, g.2⟩

end McKay

section Conjugacy

variable (G : Type*) [Group G] [Fintype G]

/-- Split the conjugacy classes into central singletons and the remaining classes. -/
theorem class_equation :
    Fintype.card G = Fintype.card (center G) +
      ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.ncard := by
  simpa [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
    (Group.card_center_add_sum_card_noncenter_eq_card G).symm

variable {G}

omit [Fintype G] in
/-- The size of a conjugacy class equals the index of the centralizer of any representative. -/
theorem class_size_eq_index (x : G) :
    (ConjClasses.mk x).carrier.ncard = (centralizer {x}).index := by
  rw [← ConjAct.orbit_eq_carrier_conjClasses, ← index_stabilizer, ConjAct.stabilizer_eq_centralizer]
  rfl

/-- Every noncentral conjugacy class has size strictly greater than `1` and dividing `|G|`. -/
theorem noncentral_class_size (c : ConjClasses G) (hc : c ∈ ConjClasses.noncenter G) :
    c.carrier.ncard ∣ Fintype.card G ∧ 1 < c.carrier.ncard := by
  refine ⟨?_, Set.one_lt_ncard_iff_nontrivial.mpr ((ConjClasses.mem_noncenter c).mp hc)⟩
  obtain ⟨x⟩ := c
  change (ConjClasses.mk x).carrier.ncard ∣ _
  rw [class_size_eq_index, ← Nat.card_eq_fintype_card]
  exact (centralizer {x}).index_dvd_card

/-- In a finite `p`-group of order `p ^ k` (`k > 0`), `p` divides the order of the center. -/
theorem prime_dvd_center {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hG : Fintype.card G = p ^ k) : p ∣ Fintype.card (center G) := by
  have hsum : p ∣ ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.ncard := by
    apply Finset.dvd_sum
    intro c hc
    obtain ⟨hd, hlt⟩ := noncentral_class_size c (Set.mem_toFinset.mp hc)
    rw [hG] at hd
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hd
    rw [hj] at hlt ⊢
    exact dvd_pow_self p (fun e => by simp [e] at hlt)
  apply (Nat.dvd_add_iff_left hsum).mpr
  rw [← class_equation, hG]
  exact dvd_pow_self p hk.ne'

/-- Every nontrivial finite `p`-group has a nonidentity central element. -/
theorem exists_nonidentity_central {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hG : Fintype.card G = p ^ k) : ∃ z ∈ center G, z ≠ 1 := by
  have h := Nat.le_of_dvd Fintype.card_pos (prime_dvd_center hp hk hG)
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (hp.one_lt.trans_le h) 1
  exact ⟨z.1, z.2, fun e => hz (Subtype.ext e)⟩

end Conjugacy

section SmallGroups

variable {G : Type*} [Group G]

/-- If the central quotient `G ⧸ center G` is cyclic, then `G` is abelian. -/
theorem abelian_of_cyclic_central_quotient (h : IsCyclic (G ⧸ center G)) :
    ∀ a b : G, a * b = b * a :=
  (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm

/-- Every group of exponent dividing `2` is abelian. -/
theorem exponent_two_abelian (h : ∀ g : G, g ^ 2 = 1) : ∀ a b : G, a * b = b * a := by
  have selfInv (g : G) : g = g⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [sq] using h g)
  intro a b
  calc
    a * b = (a * b)⁻¹ := selfInv _
    _ = b * a := by rw [mul_inv_rev, ← selfInv b, ← selfInv a]

variable [Fintype G] {p : ℕ}

/-- Every finite group of prime order `p` is cyclic. -/
theorem prime_order_cyclic (hp : p.Prime) (hG : Fintype.card G = p) : IsCyclic G := by
  obtain ⟨g, hg⟩ := cauchy (G := G) hp (by rw [hG])
  exact isCyclic_of_orderOf_eq_card g (by rwa [Nat.card_eq_fintype_card, hG])

/-- Every finite group of order `p²` (for prime `p`) is abelian. -/
theorem prime_square_abelian (hp : p.Prime) (hG : Fintype.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a := by
  apply abelian_of_cyclic_central_quotient
  let : Fact p.Prime := ⟨hp⟩
  apply isCyclic_of_card_dvd_prime (p := p)
  apply (Nat.mul_dvd_mul_iff_left hp.pos).mp
  rw [← sq, ← hG, ← Nat.card_eq_fintype_card, ← (center G).card_mul_index, ← index_eq_card]
  exact mul_dvd_mul_right (by simpa using prime_dvd_center hp (by decide : 0 < 2) hG) _

/-- In the noncyclic case, Lagrange leaves only order `p` for a nonidentity element. -/
private theorem order_in_noncyclic_square (hp : p.Prime) (hG : Nat.card G = p ^ 2)
    (hn : ¬ IsCyclic G) {b : G} (hb : b ≠ 1) : orderOf b = p := by
  have hd := orderOf_dvd_natCard b
  rw [hG] at hd
  obtain ⟨k, hk, h⟩ := (Nat.dvd_prime_pow hp).mp hd
  have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases cases with rfl | rfl | rfl
  · exact (hb (orderOf_eq_one_iff.mp (by simpa using h))).elim
  · simpa using h
  · exact (hn (isCyclic_of_orderOf_eq_card b (h.trans hG.symm))).elim

/-- Distinct subgroups of the same prime order intersect trivially. -/
private theorem disjoint_prime_subgroups (hp : p.Prime) {H K : Subgroup G}
    (hH : Nat.card H = p) (hK : Nat.card K = p) (hne : H ≠ K) : Disjoint H K := by
  rw [disjoint_iff, ← Subgroup.card_eq_one]
  have hd : Nat.card ↥(H ⊓ K) ∣ p := hH ▸ card_dvd_of_le inf_le_left
  apply (hp.eq_one_or_self_of_dvd _ hd).resolve_right
  intro e
  have h₁ : H ⊓ K = H := eq_of_le_of_card_ge inf_le_left (by rw [e, hH])
  have h₂ : H ⊓ K = K := eq_of_le_of_card_ge inf_le_right (by rw [e, hK])
  exact hne (h₁.symm.trans h₂)

-- In the noncyclic case, choose a second generator outside the first cyclic subgroup;
-- multiplication embeds the product of the two subgroups, and their sizes exhaust the group.
/-- Exhaustive dichotomy for groups of order `p²`: every finite group of order `p²` is
isomorphic either to `Multiplicative (ZMod (p ^ 2))` or to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`. -/
theorem classify_prime_square (hp : p.Prime) (hG : Fintype.card G = p ^ 2) :
    Nonempty (G ≃* Multiplicative (ZMod (p ^ 2))) ∨
      Nonempty (G ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  have hc : Nat.card G = p ^ 2 := by rwa [Nat.card_eq_fintype_card]
  by_cases cyclic : IsCyclic G
  · exact Or.inl ⟨hc ▸ (zmodCyclicMulEquiv cyclic).symm⟩
  right
  let : CommGroup G := { ‹Group G› with mul_comm := prime_square_abelian hp hG }
  obtain ⟨a, ha⟩ := cauchy (G := G) hp (by rw [hG]; exact dvd_pow_self _ (by decide))
  let H := zpowers a
  have hH : Nat.card H = p := (Nat.card_zpowers a).trans ha
  have proper : ¬ ∀ b, b ∈ H := fun h =>
    cyclic (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, H.eq_top_iff'.mpr h⟩)
  obtain ⟨b, hb⟩ := Classical.not_forall.mp proper
  let K := zpowers b
  have hK : Nat.card K = p := (Nat.card_zpowers b).trans
    (order_in_noncyclic_square hp hc cyclic (fun e => hb (e ▸ H.one_mem)))
  have disj : Disjoint H K := disjoint_prime_subgroups hp hH hK
    (fun e => hb (e ▸ mem_zpowers b))
  let m : H × K →* G := H.subtype.coprod K.subtype
  have bij : Function.Bijective m := (Nat.bijective_iff_injective_and_card m).mpr
    ⟨mul_injective_of_disjoint disj, by rw [Nat.card_prod, hH, hK, hc, sq]⟩
  let eH : H ≃* Multiplicative (ZMod p) := hH ▸ (zmodCyclicMulEquiv (G := H) inferInstance).symm
  let eK : K ≃* Multiplicative (ZMod p) := hK ▸ (zmodCyclicMulEquiv (G := K) inferInstance).symm
  exact ⟨(MulEquiv.ofBijective m bij).symm.trans (eH.prodCongr eK)⟩

end SmallGroups

end FiniteGroupClassicCore
