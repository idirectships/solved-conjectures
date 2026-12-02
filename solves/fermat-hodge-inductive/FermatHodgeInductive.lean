import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation

/-!
# Combinatorial Shioda–Aoki Hodge Characters on Fermat Varieties

This file formalizes the finite combinatorial Shioda–Aoki weight criterion for primitive
Hodge-type characters on Fermat varieties `X_m^n` (`IsFermatChar`, `shiodaWeight`,
`IsHodgeChar`), together with pair-cancellation reduction, concatenation (`charJoin`),
the `m = 3` multiplicity theorem, and kernel-checked exact cardinalities for small `(m, n)`.

## Scope & Terminology Notes

- **Ordered primitive characters only (P3):** Every predicate and cardinality in this file
  concerns *ordered* primitive character tuples `a : Fin (n + 2) → ZMod m` with all entries
  nonzero and `∑ i, a i = 0`. Tuples are not quotiented by `S_{n+2}`, and the non-primitive
  hyperplane class `h^{n/2}` is not counted. No claim regarding the Hodge conjecture or
  algebraicity of cohomology classes is made here.
- **Combinatorial join only (P3):** `charJoin` is purely combinatorial tuple concatenation
  and makes no geometric claim about the Shioda–Katsura correspondence.
- **Odd `n` coverage (P1):** `IsHodgeChar` uses natural-number floor division `(n + 2) / 2`,
  which matches the classical criterion for even `n`. For odd `n`, `IsHodgeChar m n a` is
  vacuously false for every `m ≥ 1` (by `shiodaWeight_add_neg`: `2 * ((n + 2) / 2) * m =
  (n + 1) * m ≠ (n + 2) * m`). The theorem `odd_obstruction` specifically records the parity
  obstruction `2 * shiodaWeight m a t ≠ (n + 2) * m` when both `m` and `n` are odd.
- **"Decomposable" terminology (P2):** In this file, `IsDecomposableSurfaceChar` and
  `IsIndecomposableHodgeChar` mean specifically *having* or *lacking* a canceling pair
  (`a i + a j = 0` with `i ≠ j`). The Aoki–Shioda literature uses "decomposable" more broadly;
  in particular, the `m = 6` pair-free witnesses `![1, 3, 4, 4]` and `![5, 3, 2, 2]` contain
  the half-period entry `3 = m / 2` and should be read strictly as *pair-free*, not as
  non-algebraic or indecomposable in the full Aoki–Shioda classification.
- **Kernel verification (P4):** All finite counts and witnesses are proved by `decide +kernel`
  (kernel reduction, zero `sorry`/`axiom`/`native_decide`, standard Lean axioms only).
-/

set_option relaxedAutoImplicit false
set_option warningAsError true

namespace FermatHodgeInductive

open scoped BigOperators

def IsFermatChar (m n : Nat) (a : Fin (n + 2) → ZMod m) : Prop :=
  (∀ i, a i ≠ 0) ∧ ∑ i, a i = 0

def shiodaWeight (m : Nat) [NeZero m] {r : Nat} (a : Fin r → ZMod m)
    (t : (ZMod m)ˣ) : Nat :=
  ∑ i, ((t : ZMod m) * a i).val

def IsHodgeChar (m n : Nat) [NeZero m] (a : Fin (n + 2) → ZMod m) : Prop :=
  IsFermatChar m n a ∧ ∀ t, shiodaWeight m a t = ((n + 2) / 2) * m

variable {m n : Nat}

theorem val_pos_of_ne_zero {x : ZMod m} (hx : x ≠ 0) : 1 ≤ x.val :=
  ZMod.val_pos.mpr hx

theorem val_lt_of_ne_zero [NeZero m] {x : ZMod m} (_hx : x ≠ 0) : x.val < m :=
  ZMod.val_lt x

theorem val_add_val_neg [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    x.val + (-x).val = m := by
  let : NeZero x := ⟨hx⟩
  rw [ZMod.val_neg_of_ne_zero]
  have := ZMod.val_lt x
  omega

theorem unit_mul_ne_zero (t : (ZMod m)ˣ) {x : ZMod m} (hx : x ≠ 0) :
    (t : ZMod m) * x ≠ 0 := by
  intro h
  exact hx (t.mul_right_inj.mp (h.trans (mul_zero _).symm))

variable {a : Fin (n + 2) → ZMod m}

theorem shiodaWeight_add_neg [NeZero m] (ha : IsFermatChar m n a) (t : (ZMod m)ˣ) :
    shiodaWeight m a t + shiodaWeight m a (-t) = (n + 2) * m := by
  unfold shiodaWeight
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin (n + 2), m := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Units.val_neg, neg_mul]
      exact val_add_val_neg (unit_mul_ne_zero t (ha.1 i))
    _ = _ := by simp

theorem isHodgeChar_iff_two_mul [NeZero m] (hn : Even n) :
    IsHodgeChar m n a ↔ IsFermatChar m n a ∧
      ∀ t, 2 * shiodaWeight m a t = (n + 2) * m := by
  obtain ⟨k, hk⟩ := hn
  have he : n + 2 = 2 * ((n + 2) / 2) := by omega
  have hm := congrArg (· * m) he
  change (n + 2) * m = (2 * ((n + 2) / 2)) * m at hm
  rw [Nat.mul_assoc] at hm
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun t => (congrArg (2 * ·) (h t)).trans hm.symm⟩
  · rintro ⟨ha, h⟩
    exact ⟨ha, fun t => by have := (h t).trans hm; omega⟩

theorem isHodgeChar_unit_smul [NeZero m] (ha : IsHodgeChar m n a) (u : (ZMod m)ˣ) :
    IsHodgeChar m n (fun i => (u : ZMod m) * a i) := by
  refine ⟨⟨fun i => unit_mul_ne_zero u (ha.1.1 i), ?_⟩, fun t => ?_⟩
  · rw [← Finset.mul_sum, ha.1.2, mul_zero]
  · simpa [shiodaWeight, mul_assoc] using ha.2 (t * u)

theorem isHodgeChar_neg [NeZero m] (ha : IsHodgeChar m n a) : IsHodgeChar m n (-a) := by
  simpa [Pi.neg_def] using isHodgeChar_unit_smul ha (-1)

theorem isFermatChar_comp_equiv (ha : IsFermatChar m n a) (σ : Equiv.Perm (Fin (n + 2))) :
    IsFermatChar m n (a ∘ σ) :=
  ⟨fun i => ha.1 (σ i), (Equiv.sum_comp σ a).trans ha.2⟩

theorem isHodgeChar_comp_equiv [NeZero m] (ha : IsHodgeChar m n a)
    (σ : Equiv.Perm (Fin (n + 2))) : IsHodgeChar m n (a ∘ σ) :=
  ⟨isFermatChar_comp_equiv ha.1 σ, fun t =>
    (Equiv.sum_comp σ (fun i => ((t : ZMod m) * a i).val)).trans (ha.2 t)⟩

private theorem pairWeight [NeZero m] {x y : ZMod m} (hx : x ≠ 0) (hp : x + y = 0)
    (t : (ZMod m)ˣ) : ((t : ZMod m) * x).val + ((t : ZMod m) * y).val = m := by
  have hy : y = -x := eq_neg_of_add_eq_zero_left (by rw [add_comm, hp])
  rw [hy, mul_neg]
  exact val_add_val_neg (unit_mul_ne_zero t hx)

theorem isHodgeChar_zero [NeZero m] {b : Fin 2 → ZMod m} (hb : IsFermatChar m 0 b) :
    IsHodgeChar m 0 b := by
  refine ⟨hb, fun t => ?_⟩
  have hp : b 0 + b 1 = 0 := by simpa [Fin.sum_univ_two] using hb.2
  simpa [shiodaWeight, Fin.sum_univ_two] using pairWeight (hb.1 0) hp t

/-- Parity obstruction for odd `m` and odd `n`: `(n + 2) * m` is odd, so
`2 * shiodaWeight m a t = (n + 2) * m` cannot hold for all units `t`.
(For even `m` and odd `n`, `IsHodgeChar m n a` is likewise empty via `shiodaWeight_add_neg`
since `2 * ((n + 2) / 2) * m = (n + 1) * m ≠ (n + 2) * m`.) -/
theorem odd_obstruction [NeZero m] (hm : Odd m) (hn : Odd n) :
    ¬ ∀ t, 2 * shiodaWeight m a t = (n + 2) * m := by
  intro h
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn
  have hp : (n + 2) * m = 2 * ((2 * v + 3) * u + v + 1) + 1 := by
    rw [hu, hv]
    ring
  have := h 1
  omega

def HasPairCancelingInvolution {m k : Nat} (a : Fin (2 * k + 2) → ZMod m) : Prop :=
  ∃ τ : Equiv.Perm (Fin (2 * k + 2)), (∀ i, τ i ≠ i) ∧ (∀ i, τ (τ i) = i) ∧
    (∀ i, a (τ i) = -a i) ∧ ∀ i, a i ≠ 0

theorem isHodgeChar_of_pairCanceling [NeZero m] {k : Nat} {b : Fin (2 * k + 2) → ZMod m}
    (hb : HasPairCancelingInvolution b) : IsHodgeChar m (2 * k) b := by
  obtain ⟨τ, hf, hi, hc, hz⟩ := hb
  apply (isHodgeChar_iff_two_mul (show Even (2 * k) from ⟨k, by omega⟩)).2
  refine ⟨⟨hz, ?_⟩, fun t => ?_⟩
  · exact Finset.sum_ninvolution (fun i => τ i) (fun i => by simp [hc])
      (fun i _ => hf i) (fun _ => Finset.mem_univ _) hi
  · let f := fun i => ((t : ZMod m) * b i).val
    change 2 * (∑ i, f i) = _
    rw [two_mul]
    calc
      _ = (∑ i, f i) + ∑ i, f (τ i) := congrArg ((∑ i, f i) + ·) (Equiv.sum_comp τ f).symm
      _ = ∑ i, (f i + f (τ i)) := Finset.sum_add_distrib.symm
      _ = ∑ _ : Fin (2 * k + 2), m :=
        Finset.sum_congr rfl fun i _ => pairWeight (y := b (τ i)) (hz i) (by simp [hc]) t
      _ = _ := by simp

private def joinIndex (p q : Nat) :
    Fin (p + q + 2 + 2) ≃ Fin ((p + 2) + (q + 2)) := finCongr (by omega)

/-- Purely combinatorial concatenation of a `(p + 2)`-tuple and a `(q + 2)`-tuple into a
`(p + q + 4)`-tuple (no claim is made about the geometric Shioda–Katsura correspondence). -/
def charJoin {m p q : Nat} (a : Fin (p + 2) → ZMod m) (b : Fin (q + 2) → ZMod m) :
    Fin (p + q + 2 + 2) → ZMod m := Fin.append a b ∘ joinIndex p q

private theorem sum_join {p q : Nat} {R : Type*} [AddCommMonoid R]
    (a : Fin (p + 2) → ZMod m) (b : Fin (q + 2) → ZMod m) (f : ZMod m → R) :
    (∑ i, f (charJoin a b i)) = (∑ i, f (a i)) + ∑ i, f (b i) := by
  calc
    _ = ∑ i, f (Fin.append a b i) := (joinIndex p q).sum_comp (fun i => f (Fin.append a b i))
    _ = _ := by rw [Fin.sum_univ_add]; simp

theorem isFermatChar_charJoin {p q : Nat} {a : Fin (p + 2) → ZMod m}
    {b : Fin (q + 2) → ZMod m} (ha : IsFermatChar m p a) (hb : IsFermatChar m q b) :
    IsFermatChar m (p + q + 2) (charJoin a b) := by
  constructor
  · intro i
    exact @Fin.addCases (p + 2) (q + 2) (fun j => Fin.append a b j ≠ 0)
      (fun j => by simpa using ha.1 j) (fun j => by simpa using hb.1 j) (joinIndex p q i)
  · simpa [ha.2, hb.2] using sum_join a b id

theorem shiodaWeight_charJoin [NeZero m] {p q : Nat} (a : Fin (p + 2) → ZMod m)
    (b : Fin (q + 2) → ZMod m) (t : (ZMod m)ˣ) :
    shiodaWeight m (charJoin a b) t = shiodaWeight m a t + shiodaWeight m b t :=
  sum_join a b (fun x => ((t : ZMod m) * x).val)

theorem isHodgeChar_charJoin [NeZero m] {p q : Nat} {a : Fin (p + 2) → ZMod m}
    {b : Fin (q + 2) → ZMod m} (hp : Even p) (hq : Even q)
    (ha : IsHodgeChar m p a) (hb : IsHodgeChar m q b) :
    IsHodgeChar m (p + q + 2) (charJoin a b) := by
  obtain ⟨u, hu⟩ := hp
  obtain ⟨v, hv⟩ := hq
  refine ⟨isFermatChar_charJoin ha.1 hb.1, fun t => ?_⟩
  rw [shiodaWeight_charJoin, ha.2, hb.2, ← Nat.add_mul]
  exact congrArg (· * m) (by omega : (p + 2) / 2 + (q + 2) / 2 = (p + q + 2 + 2) / 2)

def HasCancelingPair {m n : Nat} (a : Fin (n + 2) → ZMod m) : Prop :=
  ∃ i j, i ≠ j ∧ a i + a j = 0

/-- A surface Hodge character that admits a canceling pair (`a i + a j = 0`, `i ≠ j`).
Note: "decomposable" here means strictly pair-canceling, narrower than broader notions in
the Aoki–Shioda literature. -/
def IsDecomposableSurfaceChar (m : Nat) [NeZero m] (a : Fin 4 → ZMod m) : Prop :=
  IsHodgeChar m 2 a ∧ HasCancelingPair a

/-- A Hodge character with no canceling pair (`¬ HasCancelingPair a`).
Note: this means strictly *pair-free* (not non-algebraic or indecomposable in the full
Aoki–Shioda classification; e.g., the `m = 6` witnesses contain `3 = m / 2`). -/
def IsIndecomposableHodgeChar (m n : Nat) [NeZero m] (a : Fin (n + 2) → ZMod m) : Prop :=
  IsHodgeChar m n a ∧ ¬ HasCancelingPair a

private theorem sum_split_pair {R : Type*} [AddCommMonoid R] {r : Nat}
    (f : Fin (r + 2) → R) :
    (∑ i, f i) = (f 0 + f 1) + ∑ i : Fin r, f i.succ.succ := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.succ_zero_eq_one, add_assoc]

private theorem fermatTail {a : Fin (n + 2 + 2) → ZMod m}
    (ha : IsFermatChar m (n + 2) a) (hp : a 0 + a 1 = 0) :
    IsFermatChar m n (fun i => a i.succ.succ) := by
  refine ⟨fun i => ha.1 _, ?_⟩
  simpa only [sum_split_pair a, hp, zero_add] using ha.2

theorem isHodgeChar_pair_reduction [NeZero m] {a : Fin (n + 2 + 2) → ZMod m}
    (ha : IsFermatChar m (n + 2) a) (hp : a 0 + a 1 = 0) :
    IsHodgeChar m (n + 2) a ↔ IsHodgeChar m n (fun i => a i.succ.succ) := by
  have hw (t : (ZMod m)ˣ) : shiodaWeight m a t =
      m + shiodaWeight m (fun i : Fin (n + 2) => a i.succ.succ) t := by
    unfold shiodaWeight
    rw [sum_split_pair, pairWeight (ha.1 0) hp]
  have hh : ((n + 2 + 2) / 2) * m = m + ((n + 2) / 2) * m := by
    rw [show (n + 2 + 2) / 2 = (n + 2) / 2 + 1 by omega, Nat.add_mul, one_mul, add_comm]
  constructor
  · intro h
    refine ⟨fermatTail ha hp, fun t => ?_⟩
    exact Nat.add_left_cancel ((hw t).symm.trans ((h.2 t).trans hh))
  · intro h
    exact ⟨ha, fun t => by rw [hw, h.2, hh]⟩

private theorem placePair {r : Nat} (i j : Fin (r + 2)) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (r + 2)), σ 0 = i ∧ σ 1 = j := by
  let s := Equiv.swap (0 : Fin (r + 2)) i
  have hs : s 0 = i := Equiv.swap_apply_left ..
  have hj : (0 : Fin (r + 2)) ≠ s.symm j := by
    intro h
    apply hij
    rw [← hs, h, s.apply_symm_apply]
  have h01 : (0 : Fin (r + 2)) ≠ 1 := Fin.zero_ne_one
  refine ⟨(Equiv.swap 1 (s.symm j)).trans s, ?_, ?_⟩
  · simpa only [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h01 hj] using hs
  · simp

theorem isHodgeChar_pair_reduction_at [NeZero m] {a : Fin (n + 2 + 2) → ZMod m}
    (ha : IsFermatChar m (n + 2) a) {i j : Fin (n + 2 + 2)} (hij : i ≠ j)
    (hp : a i + a j = 0) :
    ∃ σ : Equiv.Perm (Fin (n + 2 + 2)), σ 0 = i ∧ σ 1 = j ∧
      (IsHodgeChar m (n + 2) a ↔ IsHodgeChar m n (fun l => a (σ l.succ.succ))) := by
  obtain ⟨σ, hi, hj⟩ := placePair i j hij
  have h := isHodgeChar_pair_reduction (isFermatChar_comp_equiv ha σ)
    (by simpa only [Function.comp_apply, hi, hj] using hp)
  refine ⟨σ, hi, hj, fun H => h.mp (isHodgeChar_comp_equiv H σ), fun H => ?_⟩
  simpa [Function.comp_def] using isHodgeChar_comp_equiv (h.mpr H) σ.symm

theorem surface_charJoin_of_hasCancelingPair [NeZero m] {a : Fin 4 → ZMod m}
    (ha : IsFermatChar m 2 a) (h : HasCancelingPair a) :
    ∃ (σ : Equiv.Perm (Fin 4)) (b c : Fin 2 → ZMod m),
      IsHodgeChar m 0 b ∧ IsHodgeChar m 0 c ∧ a ∘ σ = charJoin b c := by
  obtain ⟨i, j, hij, hp⟩ := h
  obtain ⟨σ, hi, hj⟩ := placePair i j hij
  let v := a ∘ σ
  have hv : IsFermatChar m 2 v := isFermatChar_comp_equiv ha σ
  have hpair : v 0 + v 1 = 0 := by simpa [v, hi, hj] using hp
  let b := fun l : Fin 2 => v (Fin.castAdd 2 l)
  let c := fun l : Fin 2 => v l.succ.succ
  refine ⟨σ, b, c, isHodgeChar_zero ⟨fun l => hv.1 _, ?_⟩,
    isHodgeChar_zero (fermatTail (n := 0) hv hpair), ?_⟩
  · rw [Fin.sum_univ_two]
    exact hpair
  · funext l
    fin_cases l <;> rfl

theorem isHodgeChar_surface_of_hasCancelingPair [NeZero m] {a : Fin 4 → ZMod m}
    (ha : IsFermatChar m 2 a) (hp : HasCancelingPair a) : IsHodgeChar m 2 a := by
  obtain ⟨σ, b, c, hb, hc, he⟩ := surface_charJoin_of_hasCancelingPair ha hp
  have hj := isHodgeChar_charJoin (p := 0) (q := 0) (by decide) (by decide) hb hc
  rw [← he] at hj
  simpa [Function.comp_def] using isHodgeChar_comp_equiv hj σ.symm

theorem mod_three_multiplicities {k : Nat} {b : Fin (2 * k + 2) → ZMod 3}
    (h : IsHodgeChar 3 (2 * k) b) :
    (Finset.univ.filter fun i => b i = 1).card = k + 1 ∧
    (Finset.univ.filter fun i => b i = 2).card = k + 1 := by
  let u := fun i => if b i = 1 then 1 else 0
  let v := fun i => if b i = 2 then 1 else 0
  have digit : ∀ x : ZMod 3, x ≠ 0 →
      (if x = 1 then 1 else 0 : Nat) + (if x = 2 then 1 else 0) = 1 ∧
      x.val = 1 + (if x = 2 then 1 else 0) := by decide
  have hc : (∑ i, u i) + ∑ i, v i = 2 * k + 2 := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ : Fin (2 * k + 2), 1 :=
        Finset.sum_congr rfl fun i _ => (digit (b i) (h.1.1 i)).1
      _ = _ := by simp
  have hw := h.2 1
  simp only [shiodaWeight, Units.val_one, one_mul] at hw
  have hs : (∑ i, (b i).val) = (2 * k + 2) + ∑ i, v i := by
    calc
      _ = ∑ i, (1 + v i) := Finset.sum_congr rfl fun i _ => (digit (b i) (h.1.1 i)).2
      _ = _ := by simp [Finset.sum_add_distrib]
  simp only [u, v, ← Finset.card_filter] at hc
  simp only [v, ← Finset.card_filter] at hs
  constructor <;> omega

theorem mod_three_hasCancelingPair {k : Nat} {b : Fin (2 * k + 2) → ZMod 3}
    (h : IsHodgeChar 3 (2 * k) b) : HasCancelingPair b := by
  obtain ⟨hu, hv⟩ := mod_three_multiplicities h
  have h₁ : 0 < (Finset.univ.filter fun i => b i = 1).card := by omega
  have h₂ : 0 < (Finset.univ.filter fun i => b i = 2).card := by omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp h₁
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h₂
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  refine ⟨i, j, ?_, ?_⟩
  · rintro rfl
    exact (by decide : (1 : ZMod 3) ≠ 2) (hi'.symm.trans hj')
  · exact (congrArg₂ (· + ·) hi' hj').trans (by decide : (1 : ZMod 3) + 2 = 0)

instance instDecidableFermatChar (a : Fin (n + 2) → ZMod m) :
    Decidable (IsFermatChar m n a) := by unfold IsFermatChar; infer_instance

instance instDecidableHodgeChar [NeZero m] (a : Fin (n + 2) → ZMod m) :
    Decidable (IsHodgeChar m n a) := by unfold IsHodgeChar; infer_instance

instance instDecidableCancelingPair (a : Fin (n + 2) → ZMod m) :
    Decidable (HasCancelingPair a) := by unfold HasCancelingPair; infer_instance

instance instDecidableDecomposable [NeZero m] (a : Fin 4 → ZMod m) :
    Decidable (IsDecomposableSurfaceChar m a) := by unfold IsDecomposableSurfaceChar; infer_instance

instance instDecidableIndecomposable [NeZero m] (a : Fin (n + 2) → ZMod m) :
    Decidable (IsIndecomposableHodgeChar m n a) := by unfold IsIndecomposableHodgeChar; infer_instance

/-- Sum a test over residue tuples, constructing one coordinate at a time. -/
def tupleSum (m : Nat) [NeZero m] : (r : Nat) → ((Fin r → ZMod m) → Nat) → Nat
  | 0, f => f Fin.elim0
  | r + 1, f => ∑ x : ZMod m, tupleSum m r (fun a => f (Fin.cons x a))

theorem tupleSum_eq_sum [NeZero m] (r : Nat) (f : (Fin r → ZMod m) → Nat) :
    tupleSum m r f = ∑ a, f a := by
  induction r with
  | zero =>
    change f Fin.elim0 = _
    exact (Fintype.sum_subsingleton f Fin.elim0).symm
  | succ r ih =>
    rw [tupleSum]
    let e := Fin.consEquiv (fun _ : Fin (r + 1) => ZMod m)
    calc
      _ = ∑ x : ZMod m, ∑ a : Fin r → ZMod m, f (Fin.cons x a) :=
        Finset.sum_congr rfl fun x _ => ih _
      _ = ∑ p, f (e p) := (Fintype.sum_prod_type (fun p => f (e p))).symm
      _ = _ := e.sum_comp f

def countTuples (m r : Nat) [NeZero m] (P : (Fin r → ZMod m) → Prop) [DecidablePred P] : Nat :=
  tupleSum m r (fun a => if P a then 1 else 0)

theorem countTuples_eq_card [NeZero m] {r : Nat} (P : (Fin r → ZMod m) → Prop)
    [DecidablePred P] :
    countTuples m r P = Fintype.card {a // P a} := by
  rw [countTuples, tupleSum_eq_sum, Fintype.card_subtype]
  exact (Finset.card_filter _ _).symm

def countHodgeSurface (m : Nat) [NeZero m] := countTuples m 4 (IsHodgeChar m 2)
def countDecompSurface (m : Nat) [NeZero m] := countTuples m 4 (IsDecomposableSurfaceChar m)
def countIndecompSurface (m : Nat) [NeZero m] := countTuples m 4 (IsIndecomposableHodgeChar m 2)
def countHodgeFourfold (m : Nat) [NeZero m] := countTuples m 6 (IsHodgeChar m 4)
def countIndecompFourfold (m : Nat) [NeZero m] := countTuples m 6 (IsIndecomposableHodgeChar m 4)

def SurfaceCardinalities (m h d u : Nat) [NeZero m] : Prop :=
  Fintype.card {a // IsHodgeChar m 2 a} = h ∧
  Fintype.card {a // IsDecomposableSurfaceChar m a} = d ∧
  Fintype.card {a // IsIndecomposableHodgeChar m 2 a} = u

def FourfoldCardinalities (m h u : Nat) [NeZero m] : Prop :=
  Fintype.card {a // IsHodgeChar m 4 a} = h ∧
  Fintype.card {a // IsIndecomposableHodgeChar m 4 a} = u

private theorem surface_counts [NeZero m] {h d u : Nat}
    (hc : countHodgeSurface m = h ∧ countDecompSurface m = d ∧ countIndecompSurface m = u) :
    SurfaceCardinalities m h d u := by
  simpa only [SurfaceCardinalities, countHodgeSurface, countDecompSurface,
    countIndecompSurface, countTuples_eq_card] using hc

private theorem fourfold_counts [NeZero m] {h u : Nat}
    (hc : countHodgeFourfold m = h ∧ countIndecompFourfold m = u) :
    FourfoldCardinalities m h u := by
  simpa only [FourfoldCardinalities, countHodgeFourfold, countIndecompFourfold,
    countTuples_eq_card] using hc

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem surface_two : SurfaceCardinalities 2 1 1 0 := surface_counts (by decide +kernel)
theorem surface_three : SurfaceCardinalities 3 6 6 0 := surface_counts (by decide +kernel)
theorem surface_four : SurfaceCardinalities 4 19 19 0 := surface_counts (by decide +kernel)
theorem surface_five : SurfaceCardinalities 5 36 36 0 := surface_counts (by decide +kernel)
theorem surface_six : SurfaceCardinalities 6 85 61 24 := surface_counts (by decide +kernel)

theorem indecomposable_1344 : IsIndecomposableHodgeChar 6 2 ![1, 3, 4, 4] := by decide +kernel
theorem indecomposable_5322 : IsIndecomposableHodgeChar 6 2 ![5, 3, 2, 2] := by decide +kernel

theorem fourfold_two : FourfoldCardinalities 2 1 0 := fourfold_counts (by decide +kernel)
theorem fourfold_three : FourfoldCardinalities 3 20 0 := fourfold_counts (by decide +kernel)

end FermatHodgeInductive
