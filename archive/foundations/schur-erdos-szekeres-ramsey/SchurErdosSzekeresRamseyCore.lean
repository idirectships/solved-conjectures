import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Fin.InsertNth
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

/-- The recursive vertex bound for a monochromatic triangle in an r-coloring. -/
def ramsey3Bound : ℕ → ℕ
  | 0 => 2
  | r + 1 => (r + 1) * (ramsey3Bound r - 1) + 2

theorem ramsey3Bound_one : ramsey3Bound 1 = 3 := rfl
theorem ramsey3Bound_two : ramsey3Bound 2 = 6 := rfl
theorem ramsey3Bound_three : ramsey3Bound 3 = 17 := rfl

theorem ramsey3Bound_le_three_mul_factorial (r : ℕ) (hr : 1 ≤ r) :
    ramsey3Bound r ≤ 3 * r.factorial := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hpos : 0 < ramsey3Bound r := by cases r <;> simp [ramsey3Bound]
    have low : r + 1 ≤ (r + 1) * ramsey3Bound r := by
      simpa using Nat.mul_le_mul_left (r + 1) hpos
    have h := Nat.mul_le_mul_left (r + 1) ih
    rw [ramsey3Bound, Nat.factorial_succ, Nat.mul_left_comm,
      Nat.mul_sub, Nat.mul_one]
    omega

/-- Only edges oriented from the smaller to the larger vertex are used. -/
theorem multicolorRamsey3 (r : ℕ)
    (χ : Fin (ramsey3Bound r) → Fin (ramsey3Bound r) → Fin r) :
    ∃ (a b d : Fin (ramsey3Bound r)) (k : Fin r),
      a < b ∧ b < d ∧ χ a b = k ∧ χ b d = k ∧ χ a d = k := by
  classical
  induction r with
  | zero => exact Fin.elim0 (χ (0 : Fin 2) (0 : Fin 2))
  | succ r ih =>
    let v : Fin (ramsey3Bound (r + 1)) := ⟨0, by simp [ramsey3Bound]⟩
    let others := univ.erase v
    have count : others.card = ramsey3Bound (r + 1) - 1 := by
      rw [show others.card = univ.card - 1 from card_erase_of_mem (mem_univ v)]
      simp
    have hc : (univ : Finset (Fin (r + 1))).card * (ramsey3Bound r - 1) < others.card := by
      rw [count, card_univ, Fintype.card_fin]
      rw [ramsey3Bound]
      omega
    obtain ⟨k, _, hk⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (f := χ v) (fun _ _ => mem_univ _) hc
    let A := others.filter (fun u => χ v u = k)
    have hA : ramsey3Bound r ≤ A.card := by
      change ramsey3Bound r - 1 < A.card at hk
      omega
    let e := A.orderEmbOfCardLe hA
    have spoke (i : Fin (ramsey3Bound r)) : v < e i ∧ χ v (e i) = k := by
      obtain ⟨hu, he⟩ := mem_filter.mp (A.orderEmbOfCardLe_mem hA i)
      have hn := ne_of_mem_erase hu
      exact ⟨lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hn), he⟩
    by_cases hit : ∃ i j, i < j ∧ χ (e i) (e j) = k
    · obtain ⟨i, j, hij, he⟩ := hit
      exact ⟨v, e i, e j, k, (spoke i).1, e.strictMono hij, (spoke i).2, he, (spoke j).2⟩
    · have hr : 0 < r := by
        by_contra hz
        obtain rfl : r = 0 := by omega
        exact hit ⟨(0 : Fin 2), (1 : Fin 2), by decide,
          show (_ : Fin 1) = _ from Subsingleton.elim ..⟩
      let colors := finSuccAboveEquiv k
      let drop (j : Fin (r + 1)) : Fin r :=
        if h : j ≠ k then colors.symm ⟨j, h⟩ else ⟨0, hr⟩
      have recover {i j} (hij : i < j) :
          (colors (drop (χ (e i) (e j)))).val = χ (e i) (e j) := by
        have hn : χ (e i) (e j) ≠ k := fun he => hit ⟨i, j, hij, he⟩
        simp [drop, hn]
      obtain ⟨a, b, d, l, hab, hbd, h₁, h₂, h₃⟩ := ih (fun i j => drop (χ (e i) (e j)))
      refine ⟨e a, e b, e d, (colors l).val, e.strictMono hab, e.strictMono hbd, ?_, ?_, ?_⟩
      · rw [← recover hab, h₁]
      · rw [← recover hbd, h₂]
      · rw [← recover (hab.trans hbd), h₃]

theorem schur_theorem (r : ℕ) (_hr : 1 ≤ r) (χ : ℕ → Fin r) :
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ x ≤ ramsey3Bound r - 1 ∧
      y ≤ ramsey3Bound r - 1 ∧ z ≤ ramsey3Bound r - 1 ∧
      x + y = z ∧ χ x = χ y ∧ χ y = χ z := by
  obtain ⟨a, b, d, _, hab, hbd, h₁, h₂, h₃⟩ :=
    multicolorRamsey3 r (fun i j => χ (j.val - i.val))
  change a.val < b.val at hab
  change b.val < d.val at hbd
  refine ⟨b.val - a.val, d.val - b.val, d.val - a.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h₁.trans h₂.symm, h₂.trans h₃.symm⟩ <;> omega

/-- A monochromatic Schur triple in the positive interval up to N. -/
def SchurTriple {r : ℕ} (χ : ℕ → Fin r) (N x y z : ℕ) : Prop :=
  (1 ≤ x ∧ x ≤ N) ∧ (1 ≤ y ∧ y ≤ N) ∧ (1 ≤ z ∧ z ≤ N) ∧
    x + y = z ∧ χ x = χ y ∧ χ y = χ z

theorem schur_one_upper (χ : ℕ → Fin 1) : ∃ x y z, SchurTriple χ 2 x y z :=
  ⟨1, 1, 2, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
    rfl, rfl, Subsingleton.elim ..⟩

theorem schur_one_lower : ∃ χ : ℕ → Fin 1, ¬ ∃ x y z, SchurTriple χ 1 x y z := by
  refine ⟨fun _ => 0, ?_⟩
  rintro ⟨x, y, z, hx, hy, hz, he, _⟩
  omega

theorem schur_two_upper (χ : ℕ → Fin 2) : ∃ x y z, SchurTriple χ 5 x y z := by
  obtain ⟨x, y, z, hx, hy, hz, hx', hy', hz', he⟩ := schur_theorem 2 (by decide) χ
  exact ⟨x, y, z, ⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨hz, hz'⟩, he⟩

theorem schur_two_lower : ∃ χ : ℕ → Fin 2, ¬ ∃ x y z, SchurTriple χ 4 x y z := by
  refine ⟨fun x => if x = 1 ∨ x = 4 then 0 else 1, ?_⟩
  rintro ⟨x, y, z, ⟨hx, hx'⟩, ⟨hy, hy'⟩, ⟨_, hz⟩, rfl, hxy, hyz⟩
  interval_cases x <;> interval_cases y <;> revert hz hxy hyz <;> decide

section Subsequences

namespace ErdosSzekeres

/-- A chain with k steps and prescribed final index. -/
def EndsAt {N : ℕ} (R : Fin N → Fin N → Prop) (i : Fin N) (k : ℕ) : Prop :=
  ∃ g : Fin (k + 1) → Fin N, StrictMono g ∧ g (Fin.last k) = i ∧
    ∀ p : Fin k, R (g p.castSucc) (g p.succ)

theorem EndsAt.extend {N k : ℕ} {R : Fin N → Fin N → Prop} {i j : Fin N}
    (h : EndsAt R i k) (hij : i < j) (hr : R i j) : EndsAt R j (k + 1) := by
  obtain ⟨g, hg, rfl, hR⟩ := h
  let g' := Fin.snoc (α := fun _ => Fin N) g j
  refine ⟨g', ?_, Fin.snoc_last .., ?_⟩
  · simpa only [g', Fin.insertNth_last'] using Fin.strictMono_insertNth_last hg j hij
  · intro p
    obtain ⟨p, rfl⟩ | rfl := p.eq_castSucc_or_eq_last
    · simpa only [g', Fin.snoc_castSucc, Fin.succ_castSucc] using hR p
    · simpa [g'] using hr

/-- The rank is the maximum number of steps of a chain ending at the given index. -/
theorem chainRanks {N L : ℕ} (R : Fin N → Fin N → Prop) (hL : 0 < L)
    (short : ∀ i, ¬ EndsAt R i L) :
    ∃ rank : Fin N → Fin L, ∀ i j, i < j → R i j → rank i < rank j := by
  classical
  let lengths (i : Fin N) := (range L).filter (EndsAt R i)
  have nonempty (i) : (lengths i).Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr hL, fun _ => i, ?_, rfl, ?_⟩⟩
    · intro p q hpq
      exact False.elim (hpq.ne (Fin.ext (by omega)))
    · exact fun p => p.elim0
  let k (i) := (lengths i).max' (nonempty i)
  have mem (i) : k i ∈ lengths i := max'_mem ..
  have bound (i) : k i < L := mem_range.mp (mem_filter.mp (mem i)).1
  refine ⟨fun i => ⟨k i, bound i⟩, ?_⟩
  intro i j hij hR
  have ext := ((mem_filter.mp (mem i)).2).extend hij hR
  have ne : k i + 1 ≠ L := fun he => short j (he ▸ ext)
  have hi := bound i
  exact (lengths j).le_max' _ (mem_filter.mpr ⟨mem_range.mpr (by omega), ext⟩)

end ErdosSzekeres

open ErdosSzekeres

variable {α : Type*} [LinearOrder α]

theorem erdos_szekeres_monotone (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : Fin (a * b + 1) → α) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ Monotone (f ∘ g)) ∨
    (∃ h : Fin (b + 1) → Fin (a * b + 1), StrictMono h ∧ StrictAnti (f ∘ h)) := by
  by_contra neither
  obtain ⟨inc, hinc⟩ := chainRanks (fun i j => f i ≤ f j) ha (by
    rintro i ⟨g, hg, _, adj⟩
    exact neither (.inl ⟨g, hg, Fin.monotone_iff_le_succ.mpr adj⟩))
  obtain ⟨dec, hdec⟩ := chainRanks (fun i j => f j < f i) hb (by
    rintro i ⟨g, hg, _, adj⟩
    exact neither (.inr ⟨g, hg, Fin.strictAnti_iff_succ_lt.mpr adj⟩))
  let pair (i) := (inc i, dec i)
  have separated {i j} (hij : i < j) : pair i ≠ pair j := by
    intro he
    rcases le_or_gt (f i) (f j) with h | h
    · exact (hinc i j hij h).ne (congrArg Prod.fst he)
    · exact (hdec i j hij h).ne (congrArg Prod.snd he)
  have inj : Function.Injective pair := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => separated h he.symm)
      (le_of_not_gt fun h => separated h he)
  have := Fintype.card_le_of_injective pair inj
  simp at this

theorem erdos_szekeres_weak (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : Fin (a * b + 1) → α) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ Monotone (f ∘ g)) ∨
    (∃ h : Fin (b + 1) → Fin (a * b + 1), StrictMono h ∧ Antitone (f ∘ h)) := by
  rcases erdos_szekeres_monotone a b ha hb f with h | ⟨g, hg, hd⟩
  · exact .inl h
  · exact .inr ⟨g, hg, hd.antitone⟩

theorem erdos_szekeres_strict_of_injective (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (f : Fin (a * b + 1) → α) (hf : Function.Injective f) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
    (∃ h : Fin (b + 1) → Fin (a * b + 1), StrictMono h ∧ StrictAnti (f ∘ h)) := by
  rcases erdos_szekeres_monotone a b ha hb f with ⟨g, hg, hm⟩ | h
  · exact .inl ⟨g, hg, fun _ _ hij =>
      (hm hij.le).lt_of_ne ((hf.comp hg.injective).ne hij.ne)⟩
  · exact .inr h

end Subsequences

/-- Consecutive blocks increase in value, and each block is listed in reverse order. -/
def esSharpWitness (a b : ℕ) : Fin (a * b) → ℕ :=
  fun i => (i.val / b) * b + (b - 1 - i.val % b)

namespace esSharpWitness

theorem witness_lt_of_block_lt {a b : ℕ} (hb : 0 < b) {i j : Fin (a * b)}
    (h : i.val / b < j.val / b) : esSharpWitness a b i < esSharpWitness a b j := by
  have blocks := Nat.mul_le_mul_right b h
  change (i.val / b + 1) * b ≤ _ at blocks
  rw [Nat.add_mul, Nat.one_mul] at blocks
  unfold esSharpWitness
  omega

theorem witness_lt_in_block {a b : ℕ} (hb : 0 < b) {i j : Fin (a * b)}
    (hij : i < j) (same : i.val / b = j.val / b) :
    i.val % b < j.val % b ∧ esSharpWitness a b j < esSharpWitness a b i := by
  have hi := Nat.mod_add_div i.val b
  have hj := Nat.mod_add_div j.val b
  rw [same] at hi
  have hmod := Nat.mod_lt j.val hb
  change i.val < j.val at hij
  simp only [esSharpWitness, same]
  omega

end esSharpWitness

open esSharpWitness

theorem esSharpWitness_injective (a b : ℕ) : Function.Injective (esSharpWitness a b) := by
  intro i j he
  have hb : 0 < b := by
    by_contra hz
    have hi := i.isLt
    simp [show b = 0 by omega] at hi
  have distinct {u v : Fin (a * b)} (huv : u < v) : esSharpWitness a b u ≠ esSharpWitness a b v := by
    rcases (Nat.div_le_div_right (show u.val ≤ v.val from huv.le)).lt_or_eq with h | h
    · exact (witness_lt_of_block_lt hb h).ne
    · exact (witness_lt_in_block hb huv h).2.ne'
  exact le_antisymm (le_of_not_gt fun h => distinct h he.symm) (le_of_not_gt fun h => distinct h he)

theorem esSharpWitness_no_inc (a b : ℕ) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ∃ g : Fin (a + 1) → Fin (a * b), StrictMono g ∧ Monotone (esSharpWitness a b ∘ g) := by
  rintro ⟨g, hg, hm⟩
  let block (i) : Fin a := ⟨(g i).val / b, (Nat.div_lt_iff_lt_mul hb).mpr (g i).isLt⟩
  have strict : StrictMono block := by
    intro i j hij
    have le := Nat.div_le_div_right (show (g i).val ≤ (g j).val from (hg hij).le) (c := b)
    exact le.lt_of_ne fun he => (witness_lt_in_block hb (hg hij) he).2.not_ge (hm hij.le)
  have := Fintype.card_le_of_injective block strict.injective
  simp at this

theorem esSharpWitness_no_dec (a b : ℕ) (_ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ ∃ g : Fin (b + 1) → Fin (a * b), StrictMono g ∧ Antitone (esSharpWitness a b ∘ g) := by
  rintro ⟨g, hg, hm⟩
  let offset (i) : Fin b := ⟨(g i).val % b, Nat.mod_lt _ hb⟩
  have strict : StrictMono offset := by
    intro i j hij
    have le := Nat.div_le_div_right (show (g i).val ≤ (g j).val from (hg hij).le) (c := b)
    have same := le.eq_of_not_lt fun h => (witness_lt_of_block_lt hb h).not_ge (hm hij.le)
    exact (witness_lt_in_block hb (hg hij) same).1
  have := Fintype.card_le_of_injective offset strict.injective
  simp at this

/-- Every graph on n vertices has a red s-clique or a blue t-clique. -/
def RamseyBound (s t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), (∃ S, G.IsNClique s S) ∨ (∃ T, Gᶜ.IsNClique t T)

theorem ramseyBound_symm {s t n : ℕ} (h : RamseyBound s t n) : RamseyBound t s n := by
  intro G
  simpa only [compl_compl] using (h Gᶜ).symm

theorem ramseyBound_two_left (t : ℕ) (_ht : 1 ≤ t) : RamseyBound 2 t t := by
  intro G
  by_cases h : ∃ S, G.IsNClique 2 S
  · exact .inl h
  · have empty := SimpleGraph.cliqueFree_two.mp (show G.CliqueFree 2 from fun S hS => h ⟨S, hS⟩)
    subst G
    refine .inr ⟨univ, ⟨?_, by simp⟩⟩
    intro i hi j hj hne
    exact ⟨hne, id⟩

theorem ramseyBound_two_right (s : ℕ) (hs : 1 ≤ s) : RamseyBound s 2 s :=
  ramseyBound_symm (ramseyBound_two_left s hs)

namespace RamseyBound

theorem ramseyBound_pos {s t n : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : RamseyBound s t n) : 0 < n := by
  rcases h ⊥ with ⟨S, hS⟩ | ⟨S, hS⟩ <;>
    have hc := S.card_le_univ <;> rw [Fintype.card_fin, hS.card_eq] at hc <;> omega

theorem ramseyNeighbors {s t m N : ℕ} (hs : 1 ≤ s) (h : RamseyBound (s - 1) t m)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v : Fin N) (hd : m ≤ G.degree v) :
    (∃ S, G.IsNClique s S) ∨ (∃ T, Gᶜ.IsNClique t T) := by
  let A := G.neighborFinset v
  have hA : m ≤ A.card := hd
  let e := (A.orderEmbOfCardLe hA).toEmbedding
  rcases h (G.comap e) with ⟨S, hS⟩ | ⟨T, hT⟩
  · have clique := hS.map.mono (SimpleGraph.map_comap_le e G)
    have extended := clique.insert (a := v) (by
      intro u hu
      obtain ⟨i, _, rfl⟩ := mem_map.mp hu
      exact (G.mem_neighborFinset v _).mp (A.orderEmbOfCardLe_mem hA i))
    exact .inl ⟨_, (show s - 1 + 1 = s by omega) ▸ extended⟩
  · have liftBlue : ((G.comap e)ᶜ).map e ≤ Gᶜ := by
      apply SimpleGraph.map_le_iff_le_comap.mpr
      intro i j hij
      exact ⟨e.injective.ne hij.1, hij.2⟩
    exact .inr ⟨_, hT.map.mono liftBlue⟩

theorem ramseyDegreeCases {s t m n N : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hm : RamseyBound (s - 1) t m) (hn : RamseyBound s (t - 1) n)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (v : Fin N)
    (h : m ≤ G.degree v ∨ n ≤ Gᶜ.degree v) :
    (∃ S, G.IsNClique s S) ∨ (∃ T, Gᶜ.IsNClique t T) := by
  rcases h with h | h
  · exact ramseyNeighbors (by omega) hm G v h
  · simpa only [compl_compl] using
      (ramseyNeighbors (by omega) (ramseyBound_symm hn) Gᶜ v h).symm

end RamseyBound

open RamseyBound

theorem ramseyBound_step {s t m n : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hm : RamseyBound (s - 1) t m) (hn : RamseyBound s (t - 1) n) :
    RamseyBound s t (m + n) := by
  classical
  intro G
  have pos := ramseyBound_pos (by omega) (by omega) hm
  let v : Fin (m + n) := ⟨0, by omega⟩
  apply ramseyDegreeCases hs ht hm hn G v
  rw [G.degree_compl, Fintype.card_fin]
  omega

/-- The only way both neighborhood bounds could fail everywhere is odd regularity
on an odd number of vertices. The degree sum rules this out. -/
theorem ramseyBound_step_even {s t m n : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hmpos : 1 ≤ m) (hnpos : 1 ≤ n) (em : Even m) (en : Even n)
    (hm : RamseyBound (s - 1) t m) (hn : RamseyBound s (t - 1) n) :
    RamseyBound s t (m + n - 1) := by
  classical
  intro G
  suffices hv : ∃ v, m ≤ G.degree v ∨ n ≤ Gᶜ.degree v by
    obtain ⟨v, h⟩ := hv
    exact ramseyDegreeCases hs ht hm hn G v h
  by_contra none
  have regular (v) : G.degree v = m - 1 := by
    have h := not_or.mp (fun h => none ⟨v, h⟩)
    rw [G.degree_compl, Fintype.card_fin] at h
    omega
  have sum := G.sum_degrees_eq_twice_card_edges
  simp only [regular, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at sum
  have h₁ := Nat.even_iff.mp em
  have h₂ := Nat.even_iff.mp en
  have oddN : (m + n - 1) % 2 = 1 := by omega
  have oddD : (m - 1) % 2 = 1 := by omega
  have parity := congrArg (· % 2) sum
  change ((m + n - 1) * (m - 1)) % 2 = (2 * G.edgeFinset.card) % 2 at parity
  rw [Nat.mul_mod _ (m - 1), oddN, oddD] at parity
  omega

theorem ramsey_3_3_upper : RamseyBound 3 3 6 :=
  ramseyBound_step (s := 3) (t := 3) (by decide) (by decide) (ramseyBound_two_left 3 (by decide))
    (ramseyBound_two_right 3 (by decide))

theorem ramsey_3_3_lower : ¬ RamseyBound 3 3 5 := by
  intro h
  exact (by decide : ¬ ((∃ S, (SimpleGraph.cycleGraph 5).IsNClique 3 S) ∨
    (∃ T, (SimpleGraph.cycleGraph 5)ᶜ.IsNClique 3 T))) (h _)

theorem ramsey_3_4_upper : RamseyBound 3 4 9 :=
  ramseyBound_step_even (by decide) (by decide) (by decide) (by decide)
    (by decide : Even 4) (by decide : Even 6) (ramseyBound_two_left 4 (by decide)) ramsey_3_3_upper

/-- On the eight vertices in cyclic order, add a chord between each opposite pair. -/
def circulantEight : SimpleGraph (Fin 8) where
  Adj i j := Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = 7 ∨ Nat.dist i.val j.val = 4
  symm := ⟨by intro i j h; rwa [Nat.dist_comm j.val i.val]⟩
  loopless := ⟨by simp⟩

instance circulantEightDecidableAdj : DecidableRel circulantEight.Adj := fun i j =>
  inferInstanceAs (Decidable (Nat.dist i.val j.val = 1 ∨ Nat.dist i.val j.val = 7 ∨
    Nat.dist i.val j.val = 4))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem ramsey_3_4_lower : ¬ RamseyBound 3 4 8 := by
  intro h
  exact (by decide : ¬ ((∃ S, circulantEight.IsNClique 3 S) ∨
    (∃ T, circulantEightᶜ.IsNClique 4 T))) (h _)

theorem ramsey_4_4_upper : RamseyBound 4 4 18 :=
  ramseyBound_step (s := 4) (t := 4) (by decide) (by decide)
    ramsey_3_4_upper (ramseyBound_symm ramsey_3_4_upper)
