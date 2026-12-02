import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

/- Sylow counts for groups of semiprime order and the simple group of order sixty. -/

namespace SylowSimplicityA5Core

set_option relaxedAutoImplicit false

variable {G : Type*} [Group G] {p q k : ℕ}

theorem cauchy [Finite G] (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ g : G, orderOf g = p := by
  let : Fact p.Prime := ⟨hp⟩
  exact exists_prime_orderOf_dvd_card' p hd

theorem nilpotent_of_prime_power [Finite G] (hp : p.Prime) (h : Nat.card G = p ^ k) :
    Group.IsNilpotent G := by
  let : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.of_card h).isNilpotent

theorem prime_dvd_card_center [Finite G] (hp : p.Prime) (hk : 1 ≤ k)
    (h : Nat.card G = p ^ k) : p ∣ Nat.card (Subgroup.center G) := by
  let : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p G := IsPGroup.of_card h
  have : Nontrivial G := hG.nontrivial_iff_card.mpr ⟨k, hk, h⟩
  exact (hG.to_subgroup (Subgroup.center G)).card_eq_or_dvd.resolve_left
    (fun he => hG.bot_lt_center.ne' (Subgroup.card_eq_one.mp he))

theorem one_lt_card_center [Finite G] (hp : p.Prime) (hk : 1 ≤ k)
    (h : Nat.card G = p ^ k) : 1 < Nat.card (Subgroup.center G) :=
  hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos (prime_dvd_card_center hp hk h))

theorem center_ne_bot [Finite G] (hp : p.Prime) (hk : 1 ≤ k)
    (h : Nat.card G = p ^ k) : Subgroup.center G ≠ ⊥ := by
  intro he
  exact (one_lt_card_center hp hk h).ne' (Subgroup.card_eq_one.mpr he)

theorem abelian_of_cyclic_central_quotient [IsCyclic (G ⧸ Subgroup.center G)] :
    ∀ a b : G, a * b = b * a :=
  (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm

theorem prime_square_abelian (hp : p.Prime) (h : Nat.card G = p ^ 2) :
    ∀ a b : G, a * b = b * a := by
  let : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq h).is_comm.comm

theorem normal_of_unique (P : Sylow p G) (h : Subsingleton (Sylow p G)) :
    (P : Subgroup G).Normal := P.normal_of_subsingleton

theorem normal_iff_unique [Finite G] [Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G).Normal ↔ Subsingleton (Sylow p G) := by
  refine ⟨fun h => ?_, normal_of_unique P⟩
  let := P.unique_of_normal h
  infer_instance

section Semiprime

variable [Finite G]

/- Cancel the prime from Lagrange's formula before applying the Sylow count. -/
private theorem count_dvd_cofactor [Fact p.Prime] (h : Nat.card G = p * q) :
    Nat.card (Sylow p G) ∣ q := by
  let P : Sylow p G := Classical.choice inferInstance
  obtain ⟨m, hm⟩ := P.dvd_card_of_dvd_card (h.symm ▸ dvd_mul_right p q)
  have e := P.toSubgroup.card_mul_index
  rw [hm, h, Nat.mul_assoc] at e
  have eq := Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos e
  exact eq ▸ P.card_dvd_index.trans (dvd_mul_left _ m)

theorem unique_larger_sylow (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : Nat.card G = p * q) : Subsingleton (Sylow q G) := by
  let : Fact q.Prime := ⟨hq⟩
  refine (Nat.card_eq_one_iff_unique.mp ?_).1
  have hd := count_dvd_cofactor (p := q) (G := G) (h.trans (Nat.mul_comm p q))
  apply (hp.eq_one_or_self_of_dvd _ hd).resolve_right
  intro he
  have hm := card_sylow_modEq_one q G
  rw [he] at hm
  change p % q = 1 % q at hm
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq.one_lt] at hm
  exact hp.ne_one hm

theorem normal_larger_sylow (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : Nat.card G = p * q) (Q : Sylow q G) : (Q : Subgroup G).Normal :=
  normal_of_unique Q (unique_larger_sylow hp hq hlt h)

theorem unique_smaller_sylow (hp : p.Prime) (hq : q.Prime)
    (h : Nat.card G = p * q) (hn : ¬ p ∣ q - 1) : Subsingleton (Sylow p G) := by
  let : Fact p.Prime := ⟨hp⟩
  refine (Nat.card_eq_one_iff_unique.mp ?_).1
  apply (hq.eq_one_or_self_of_dvd _ (count_dvd_cofactor h)).resolve_right
  intro he
  have hm := (card_sylow_modEq_one p G).symm
  rw [he] at hm
  exact hn ((Nat.modEq_iff_dvd' hq.one_lt.le).mp hm)

theorem normal_smaller_sylow (hp : p.Prime) (hq : q.Prime)
    (h : Nat.card G = p * q) (hn : ¬ p ∣ q - 1) (P : Sylow p G) :
    (P : Subgroup G).Normal := normal_of_unique P (unique_smaller_sylow hp hq h hn)

theorem cyclic_of_order_pq (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : Nat.card G = p * q) (hn : ¬ p ∣ q - 1) : IsCyclic G := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let P : Sylow p G := Classical.choice inferInstance
  let Q : Sylow q G := Classical.choice inferInstance
  have dp : p ∣ Nat.card G := h.symm ▸ dvd_mul_right p q
  have dq : q ∣ Nat.card G := h.symm ▸ dvd_mul_left q p
  obtain ⟨x, hx⟩ := cauchy (G := P.toSubgroup) hp (P.dvd_card_of_dvd_card dp)
  obtain ⟨y, hy⟩ := cauchy (G := Q.toSubgroup) hq (Q.dvd_card_of_dvd_card dq)
  have ex : orderOf (x : G) = p := (Subgroup.orderOf_coe x).trans hx
  have ey : orderOf (y : G) = q := (Subgroup.orderOf_coe y).trans hy
  have cop : (orderOf (x : G)).Coprime (orderOf (y : G)) := by
    rw [ex, ey]
    exact (Nat.coprime_primes hp hq).mpr hlt.ne
  have disj := IsPGroup.disjoint_of_ne p q hlt.ne _ _ P.isPGroup' Q.isPGroup'
  have comm := Subgroup.commute_of_normal_of_disjoint _ _
    (normal_smaller_sylow hp hq h hn P) (normal_larger_sylow hp hq hlt h Q)
    disj (x : G) (y : G) x.property y.property
  exact isCyclic_of_orderOf_eq_card ((x : G) * (y : G))
    ((comm.orderOf_mul_eq_mul_orderOf_of_coprime cop).trans (by rw [ex, ey, h]))

theorem abelian_of_order_pq (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : Nat.card G = p * q) (hn : ¬ p ∣ q - 1) : ∀ a b : G, a * b = b * a := by
  have := cyclic_of_order_pq hp hq hlt h hn
  exact (inferInstance : IsMulCommutative G).is_comm.comm

end Semiprime

theorem order_four_abelian (h : Nat.card G = 4) : ∀ a b : G, a * b = b * a :=
  prime_square_abelian (p := 2) (by decide) h

theorem order_nine_abelian (h : Nat.card G = 9) : ∀ a b : G, a * b = b * a :=
  prime_square_abelian (p := 3) (by decide) h

theorem order_twenty_five_abelian (h : Nat.card G = 25) : ∀ a b : G, a * b = b * a :=
  prime_square_abelian (p := 5) (by decide) h

theorem order_fifteen_cyclic (h : Nat.card G = 15) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by omega)
  exact cyclic_of_order_pq (p := 3) (q := 5) (by decide) (by decide) (by decide) h (by decide)

theorem order_fifteen_abelian (h : Nat.card G = 15) : ∀ a b : G, a * b = b * a := by
  have := order_fifteen_cyclic h
  exact (inferInstance : IsMulCommutative G).is_comm.comm

abbrev A5 := alternatingGroup (Fin 5)

theorem fintype_card_A5 : Fintype.card A5 = 60 := by
  calc
    Fintype.card A5 = (Fintype.card (Fin 5)).factorial / 2 := card_alternatingGroup
    _ = 60 := by rw [Fintype.card_fin]; decide

theorem nat_card_A5 : Nat.card A5 = 60 := Nat.card_eq_fintype_card.trans fintype_card_A5

-- `class_size_obstruction` proves the standalone conjugacy-class arithmetic obstruction,
-- while `simple_A5` invokes Mathlib's `alternatingGroup.isSimpleGroup`.
theorem class_size_sum : (1 + 15 + 20 + 12 + 12 : ℕ) = 60 := by decide

theorem class_size_obstruction (a b c d : Bool) :
    (1 + (if a then 15 else 0) + (if b then 20 else 0) +
      (if c then 12 else 0) + (if d then 12 else 0) : ℕ) ∣ 60 →
    (a = false ∧ b = false ∧ c = false ∧ d = false) ∨
    (a = true ∧ b = true ∧ c = true ∧ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem simple_A5 : IsSimpleGroup A5 :=
  alternatingGroup.isSimpleGroup (by simp)

theorem normal_subgroup_dichotomy (N : Subgroup A5) (hn : N.Normal) : N = ⊥ ∨ N = ⊤ := by
  have := simple_A5
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal N

theorem normal_subgroup_order (N : Subgroup A5) (hn : N.Normal) :
    Nat.card N = 1 ∨ Nat.card N = 60 := by
  rcases normal_subgroup_dichotomy N hn with h | h
  · exact Or.inl (Subgroup.card_eq_one.mpr h)
  · right
    rw [h, Subgroup.card_top, nat_card_A5]

theorem nonabelian_A5 : ∃ x y : A5, x * y ≠ y * x := by
  let s (i j : Fin 5) := Equiv.swap i j
  let x : A5 := ⟨s 0 1 * s 1 2, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 1, by decide, rfl⟩ ⟨1, 2, by decide, rfl⟩⟩
  let y : A5 := ⟨s 0 1 * s 1 3, Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
    ⟨0, 1, by decide, rfl⟩ ⟨1, 3, by decide, rfl⟩⟩
  refine ⟨x, y, fun he => ?_⟩
  have e := congrArg (fun z : A5 => z.val 0) he
  exact (by decide : (2 : Fin 5) ≠ 3) e

theorem perfect_A5 : commutator A5 = ⊤ := by
  apply (normal_subgroup_dichotomy (commutator A5) inferInstance).resolve_left
  intro hb
  obtain ⟨x, y, hxy⟩ := nonabelian_A5
  exact hxy (((commutator_eq_bot_iff A5).mp hb).is_comm.comm x y)

theorem nonsolvable_A5 : ¬ Group.IsSolvable A5 := by
  intro hs
  have := simple_A5
  obtain ⟨x, y, hxy⟩ := nonabelian_A5
  exact hxy (IsSimpleGroup.comm_iff_isSolvable.mpr hs x y)

theorem nonsolvable_S5 : ¬ Group.IsSolvable (Equiv.Perm (Fin 5)) := by
  intro hs
  exact nonsolvable_A5 (inferInstance : Group.IsSolvable A5)

end SylowSimplicityA5Core
