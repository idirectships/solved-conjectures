import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace CatalanBallotReflectionCore

/-!
# Catalan Numbers, Bertrand's Ballot Theorem, and André's Reflection Principle

Main results:
- `andreReflectionEquiv`, `badLatticePathEquivPositions`, `card_badLatticePath`:
  André's reflection bijection for bad lattice paths.
- `card_weakBallotPaths_sub`, `weak_ballot_theorem`:
  weak ballot enumeration (`q ≤ p`).
- `strictBallotEquivWeak`, `bertrand_ballot_nat`, `bertrand_ballot_rat`, `bertrand_ballot_real`:
  Bertrand's strict ballot theorem (`q < p`) over `ℕ`, `ℚ`, and `ℝ`.
- `card_dyckPaths_mul_succ`, `succ_dvd_centralBinom`, `card_dyckPaths_eq_catalan`,
  `dyckWordEquiv`: Dyck paths counted by Mathlib's `catalan` and identified with Mathlib's
  `DyckWord`.
- `dyckFirstReturnEquiv`, `card_dyckPaths_segner`: first-return decomposition and Segner's
  recurrence.
- `fullBinaryTreeEquivDyck`, `card_fullBinaryTree_eq_catalan`: bijection between ordered full
  binary trees with `n` internal nodes and Dyck paths of semilength `n`.

Paths are represented as words in Mathlib's two-letter `DyckStep` alphabet; indexing prefixes by
their length makes the empty prefix have index `0`.
-/

open DyckStep

/-- A word of length `p + q` containing exactly `p` up-steps. -/
@[ext] structure LatticePath (p q : ℕ) where
  steps : List DyckStep
  length_eq : steps.length = p + q
  ups_eq : steps.count U = p
  deriving DecidableEq

private theorem counts_add (w : List DyckStep) :
    w.count U + w.count D = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => cases a <;> simp_all <;> omega

/-- The remaining `q` letters are down-steps. -/
theorem LatticePath.downs_eq {p q : ℕ} (x : LatticePath p q) : x.steps.count D = q := by
  have := counts_add x.steps
  rw [x.ups_eq, x.length_eq] at this
  omega

private def setWord {n : ℕ} (s : Finset (Fin n)) : List DyckStep :=
  List.ofFn fun i ↦ if i ∈ s then U else D

private theorem count_ofFn {n : ℕ} (f : Fin n → DyckStep) :
    (List.ofFn f).count U = ∑ i, if f i = U then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ, List.count_cons, ih]
    cases f 0 <;> simp [Nat.add_comm]

private theorem count_setWord {n : ℕ} (s : Finset (Fin n)) :
    (setWord s).count U = s.card := by
  simp [setWord, count_ofFn]

private def upPositions {p q : ℕ} (x : LatticePath p q) : Finset (Fin (p + q)) :=
  Finset.univ.filter fun i ↦ x.steps[i.val]'(by simpa only [x.length_eq] using i.isLt) = U

private theorem setWord_upPositions {p q : ℕ} (x : LatticePath p q) :
    setWord (upPositions x) = x.steps := by
  apply List.ext_getElem
  · simp [setWord, x.length_eq]
  · intro i hi hj
    simp only [setWord, List.getElem_ofFn, upPositions, Finset.mem_filter, Finset.mem_univ,
      true_and]
    cases x.steps[i] <;> rfl

/-- Record the positions occupied by up-steps. -/
def latticePathEquivPositions (p q : ℕ) :
    LatticePath p q ≃ {s : Finset (Fin (p + q)) // s.card = p} where
  toFun x := ⟨upPositions x, by rw [← count_setWord, setWord_upPositions, x.ups_eq]⟩
  invFun s := ⟨setWord s.val, by simp [setWord], (count_setWord _).trans s.property⟩
  left_inv x := LatticePath.ext (setWord_upPositions x)
  right_inv s := by
    apply Subtype.ext
    ext i
    simp [upPositions, setWord]

instance (p q : ℕ) : Fintype (LatticePath p q) :=
  Fintype.ofEquiv _ (latticePathEquivPositions p q).symm

/-- Choosing a path amounts to choosing its `p` up-step positions. -/
theorem card_latticePath (p q : ℕ) :
    Fintype.card (LatticePath p q) = Nat.choose (p + q) p := by
  rw [Fintype.card_congr (latticePathEquivPositions p q), Fintype.card_finset_len, Fintype.card_fin]

/-- Net height gained by a word. -/
def height (w : List DyckStep) : ℤ := (w.count U : ℤ) - w.count D

/-- Height reached after the first `k` steps. -/
def prefixSum {p q : ℕ} (x : LatticePath p q) (k : ℕ) : ℤ := height (x.steps.take k)

/-- Paths that dip below their starting height. -/
abbrev BadLatticePath (p q : ℕ) :=
  {x : LatticePath p q // ∃ k ≤ p + q, prefixSum x k < 0}

/-- Paths that stay weakly above their starting height. -/
abbrev WeakBallotPaths (p q : ℕ) :=
  {x : LatticePath p q // ∀ k ≤ p + q, 0 ≤ prefixSum x k}

/-- Paths whose nonempty prefixes all have positive height. -/
abbrev StrictBallotPaths (p q : ℕ) :=
  {x : LatticePath p q // ∀ k, 1 ≤ k → k ≤ p + q → 0 < prefixSum x k}

noncomputable instance (p q : ℕ) : Fintype (BadLatticePath p q) := Fintype.ofFinite _
noncomputable instance (p q : ℕ) : Fintype (WeakBallotPaths p q) := Fintype.ofFinite _
noncomputable instance (p q : ℕ) : Fintype (StrictBallotPaths p q) := Fintype.ofFinite _

private def increment : DyckStep → ℤ
  | U => 1
  | D => -1

private def flipStep : DyckStep → DyckStep
  | U => D
  | D => U

private theorem flip_twice (a : DyckStep) : flipStep (flipStep a) = a := by cases a <;> rfl

private theorem increment_flip (a : DyckStep) : increment (flipStep a) = -increment a := by
  cases a <;> rfl

private theorem height_cons (a : DyckStep) (w : List DyckStep) :
    height (a :: w) = increment a + height w := by
  cases a <;> simp [height, increment] <;> omega

private theorem height_nil : height [] = 0 := rfl

/-- Flip successive letters, stopping as soon as the original walk has gained
height `t`. The target for the tail is measured from its own starting point. -/
def reflectTo (t : ℤ) : List DyckStep → List DyckStep
  | [] => []
  | a :: w => if t = 0 then a :: w else flipStep a :: reflectTo (t - increment a) w

private theorem reflect_zero (w : List DyckStep) : reflectTo 0 w = w := by
  cases w <;> simp [reflectTo]

private theorem reflect_length (t : ℤ) (w : List DyckStep) :
    (reflectTo t w).length = w.length := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => by_cases h : t = 0 <;> simp [reflectTo, h, ih]

private theorem reflect_twice (t : ℤ) (w : List DyckStep) :
    reflectTo (-t) (reflectTo t w) = w := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    by_cases h : t = 0
    · simp [h, reflect_zero]
    · simp only [reflectTo, h, neg_eq_zero, ite_false, flip_twice, increment_flip]
      rw [show -t - -increment a = -(t - increment a) by omega, ih]

/-- A witness that some prefix, possibly empty, gains exactly `t`. -/
private inductive Hits : ℤ → List DyckStep → Prop
  | here (w) : Hits 0 w
  | later {t a w} : Hits (t - increment a) w → Hits t (a :: w)

private theorem Hits.prefix {t : ℤ} {w : List DyckStep} (h : Hits t w) :
    ∃ k ≤ w.length, height (w.take k) = t := by
  induction h with
  | here => exact ⟨0, Nat.zero_le _, rfl⟩
  | later h ih =>
    obtain ⟨k, hk, he⟩ := ih
    exact ⟨k + 1, Nat.succ_le_succ hk, by rw [List.take_succ_cons, height_cons, he]; omega⟩

/-- A walk with unit steps visits each integer between zero and any prefix height. -/
private theorem hits_between (w : List DyckStep) (k : ℕ) (t : ℤ)
    (h : (height (w.take k) ≤ t ∧ t ≤ 0) ∨ (0 ≤ t ∧ t ≤ height (w.take k))) :
    Hits t w := by
  induction w generalizing t k with
  | nil =>
    simp only [List.take_nil, height_nil] at h
    obtain rfl : t = 0 := by omega
    exact .here _
  | cons a w ih =>
    by_cases ht : t = 0
    · subst t; exact .here _
    · cases k with
      | zero => simp only [List.take_zero, height_nil] at h; omega
      | succ k =>
        rw [List.take_succ_cons, height_cons] at h
        apply Hits.later (ih k _ ?_)
        cases a <;> simp only [increment] at * <;> omega

private theorem Hits.reflect {t : ℤ} {w : List DyckStep} (h : Hits t w) :
    Hits (-t) (reflectTo t w) := by
  induction h with
  | here => simpa only [neg_zero, reflect_zero] using Hits.here _
  | @later t a w _ ih =>
    by_cases ht : t = 0
    · subst t; simp only [neg_zero, reflect_zero]; exact .here _
    · simp only [reflectTo, ht, ite_false]
      apply Hits.later
      simpa only [increment_flip, neg_sub_neg, neg_sub] using ih

private theorem Hits.height_reflect {t : ℤ} {w : List DyckStep} (h : Hits t w) :
    height (reflectTo t w) = height w - 2 * t := by
  induction h with
  | here => simp [reflect_zero]
  | @later t a w _ ih =>
    by_cases ht : t = 0
    · simp [ht, reflect_zero]
    · simp only [reflectTo, ht, ite_false, height_cons, increment_flip, ih]
      ring

private theorem bad_hits {p q : ℕ} (x : BadLatticePath p q) : Hits (-1) x.val.steps := by
  obtain ⟨k, _, hk⟩ := x.property
  exact hits_between _ k _ (Or.inl ⟨by change height (x.val.steps.take k) < 0 at hk; omega, by decide⟩)

private theorem endpoint {p q : ℕ} (x : LatticePath p q) :
    height x.steps = (p : ℤ) - q := by rw [height, x.ups_eq, x.downs_eq]

private theorem ups_of_length_height {w : List DyckStep} {p q : ℕ}
    (hl : w.length = p + q) (hh : height w = (p : ℤ) - q) : w.count U = p := by
  have := counts_add w
  unfold height at hh
  omega

private def reflectBad {p q : ℕ} (x : BadLatticePath p (q + 1)) : LatticePath (p + 1) q := by
  let w := reflectTo (-1) x.val.steps
  have hl : w.length = p + 1 + q := by rw [reflect_length, x.val.length_eq]; omega
  refine ⟨w, hl, ups_of_length_height hl ?_⟩
  rw [(bad_hits x).height_reflect, endpoint]
  push_cast
  ring

private def unreflect {p q : ℕ} (hpq : q ≤ p) (x : LatticePath (p + 1) q) :
    BadLatticePath p (q + 1) := by
  have hit : Hits 1 x.steps := by
    apply hits_between x.steps x.steps.length 1 (Or.inr ⟨by decide, ?_⟩)
    rw [List.take_length, endpoint]
    omega
  let w := reflectTo 1 x.steps
  have hl : w.length = p + (q + 1) := by rw [reflect_length, x.length_eq]; omega
  refine ⟨⟨w, hl, ups_of_length_height hl ?_⟩, ?_⟩
  · rw [hit.height_reflect, endpoint]
    push_cast
    ring
  · obtain ⟨k, hk, he⟩ := hit.reflect.prefix
    exact ⟨k, hl ▸ hk, by change height ((reflectTo 1 x.steps).take k) < 0; rw [he]; decide⟩

/-- André's reflection bijection. With `q > 0`, the negative first hit becomes
a positive first hit, which the inverse uses to recover the original prefix. -/
def andreReflectionEquiv {p q : ℕ} (hpq : q ≤ p) (hq : 0 < q) :
    BadLatticePath p q ≃ LatticePath (p + 1) (q - 1) := by
  cases q with
  | zero => omega
  | succ q =>
    exact {
      toFun := reflectBad
      invFun := unreflect (p := p) (q := q) (by omega)
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply LatticePath.ext
        change reflectTo 1 (reflectTo (-1) x.val.steps) = x.val.steps
        simpa only [neg_neg] using reflect_twice (-1) x.val.steps
      right_inv := fun x ↦ LatticePath.ext (reflect_twice 1 x.steps) }

private theorem no_bad_zero (p : ℕ) : IsEmpty (BadLatticePath p 0) := by
  constructor
  intro x
  have hd := x.val.downs_eq
  obtain ⟨k, _, hk⟩ := x.property
  have hle : (x.val.steps.take k).count D ≤ x.val.steps.count D :=
    (List.take_sublist k x.val.steps).count_le _
  simp only [prefixSum, height] at hk
  omega

/-- Reflection followed by recording up-step positions. This form also covers
`q = 0`, when a set of `p` positions cannot accommodate `p + 1` up-steps. -/
def badLatticePathEquivPositions {p q : ℕ} (hpq : q ≤ p) :
    BadLatticePath p q ≃ {s : Finset (Fin (p + q)) // s.card = p + 1} := by
  cases q with
  | zero =>
    let := no_bad_zero p
    let : IsEmpty {s : Finset (Fin (p + 0)) // s.card = p + 1} := ⟨fun s ↦ by
      have h := Finset.card_le_univ s.val
      rw [s.property, Fintype.card_fin] at h
      omega⟩
    exact Equiv.equivOfIsEmpty _ _
  | succ q =>
    rw [show p + (q + 1) = p + 1 + q by omega]
    exact (andreReflectionEquiv hpq (by omega)).trans (latticePathEquivPositions (p + 1) q)

/-- The reflected paths have one additional up-step. -/
theorem card_badLatticePath {p q : ℕ} (hpq : q ≤ p) :
    Fintype.card (BadLatticePath p q) = Nat.choose (p + q) (p + 1) := by
  rw [Fintype.card_congr (badLatticePathEquivPositions hpq), Fintype.card_finset_len, Fintype.card_fin]

/-- Subtract the paths that cross the barrier from the set of all paths.
The `ℕ`-subtraction is exact since `q ≤ p`. -/
theorem card_weakBallotPaths_sub {p q : ℕ} (hpq : q ≤ p) :
    Fintype.card (WeakBallotPaths p q) = Nat.choose (p + q) p - Nat.choose (p + q) (p + 1) := by
  classical
  let B (x : LatticePath p q) := ∃ k ≤ p + q, prefixSum x k < 0
  let e : WeakBallotPaths p q ≃ {x : LatticePath p q // ¬ B x} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp [B]
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, card_latticePath]
  exact congrArg (Nat.choose (p + q) p - ·) (card_badLatticePath hpq)

/-- The weak ballot formula, with its denominator cleared. -/
theorem weak_ballot_theorem {p q : ℕ} (hpq : q ≤ p) :
    (p + 1) * Fintype.card (WeakBallotPaths p q) = (p - q + 1) * Nat.choose (p + q) p := by
  have h := Nat.choose_succ_right_eq (p + q) p
  rw [Nat.add_sub_cancel_left] at h
  rw [card_weakBallotPaths_sub hpq, Nat.mul_sub, Nat.mul_comm (p + 1) ((p + q).choose (p + 1)), h,
    Nat.mul_comm ((p + q).choose p), ← Nat.sub_mul]
  congr 1; omega

private theorem up_tail {p q : ℕ} (x : StrictBallotPaths (p + 1) q) :
    U :: x.val.steps.tail = x.val.steps := by
  have hl := x.val.length_eq
  have hh := x.property 1 (by decide) (by omega)
  unfold prefixSum at hh
  cases he : x.val.steps with
  | nil =>
    simp [he] at hl
    omega
  | cons a w =>
    cases a with
    | U => rfl
    | D => simp [he, height] at hh

private def dropUp {p q : ℕ} (x : StrictBallotPaths (p + 1) q) : WeakBallotPaths p q := by
  have hl := x.val.length_eq
  have hc := x.val.ups_eq
  rw [← up_tail x, List.length_cons] at hl
  rw [← up_tail x, List.count_cons_self] at hc
  refine ⟨⟨x.val.steps.tail, by omega, by omega⟩, ?_⟩
  intro k hk
  have hh := x.property (k + 1) (by omega) (by omega)
  unfold prefixSum at hh
  rw [← up_tail x, List.take_succ_cons, height_cons] at hh
  change 0 ≤ height (x.val.steps.tail.take k)
  change 0 < 1 + height (x.val.steps.tail.take k) at hh
  omega

private def prependUp {p q : ℕ} (x : WeakBallotPaths p q) : StrictBallotPaths (p + 1) q := by
  refine ⟨⟨U :: x.val.steps, by rw [List.length_cons, x.val.length_eq]; omega,
    by rw [List.count_cons_self, x.val.ups_eq]⟩, ?_⟩
  intro k hk hlen
  cases k with
  | zero => omega
  | succ k =>
    have hh := x.property k (by omega)
    change 0 < height ((U :: x.val.steps).take (k + 1))
    rw [List.take_succ_cons, height_cons]
    change 0 < 1 + prefixSum x.val k
    omega

/-- Delete the forced first up-step. Inserting it raises all tail heights by one. -/
def strictBallotEquivWeak {p q : ℕ} (hp : 1 ≤ p) :
    StrictBallotPaths p q ≃ WeakBallotPaths (p - 1) q := by
  cases p with
  | zero => omega
  | succ p =>
    exact {
      toFun := dropUp
      invFun := prependUp
      left_inv := fun x ↦ Subtype.ext (LatticePath.ext (up_tail x))
      right_inv := fun _ ↦ rfl }

/-- Bertrand's strict ballot theorem in natural-number arithmetic. -/
theorem bertrand_ballot_nat {p q : ℕ} (hpq : q < p) :
    (p + q) * Fintype.card (StrictBallotPaths p q) = (p - q) * Nat.choose (p + q) p := by
  cases p with
  | zero => omega
  | succ a =>
    rw [Fintype.card_congr (strictBallotEquivWeak (by omega))]
    change (a + 1 + q) * Fintype.card (WeakBallotPaths a q) =
      (a + 1 - q) * (a + 1 + q).choose (a + 1)
    have hw := weak_ballot_theorem (p := a) (q := q) (by omega)
    have hc := Nat.add_one_mul_choose_eq (a + q) a
    rw [show a + 1 + q = a + q + 1 by omega, show a + 1 - q = a - q + 1 by omega]
    apply Nat.eq_of_mul_eq_mul_left (show 0 < a + 1 by omega)
    calc
      _ = (a + q + 1) * ((a + 1) * Fintype.card (WeakBallotPaths a q)) := by ac_rfl
      _ = (a - q + 1) * ((a + q + 1) * (a + q).choose a) := by rw [hw]; ac_rfl
      _ = _ := by rw [hc]; ac_rfl

private theorem ballot_ratio (K : Type*) [Field K] [CharZero K] {p q : ℕ} (hpq : q < p) :
    (Fintype.card (StrictBallotPaths p q) : K) / (Fintype.card (LatticePath p q) : K) =
      ((p : K) - q) / (p + q) := by
  rw [card_latticePath]
  have hc : (0 : ℕ) < (p + q).choose p := Nat.choose_pos (by omega)
  have hn : p + q ≠ 0 := by omega
  have h := bertrand_ballot_nat hpq
  apply (div_eq_div_iff (Nat.cast_ne_zero.mpr hc.ne') (by exact_mod_cast hn)).mpr
  rw [← Nat.cast_sub hpq.le, ← Nat.cast_add, mul_comm]
  exact_mod_cast h

/-- The probability of a strict ballot among uniformly chosen paths, over ℚ. -/
theorem bertrand_ballot_rat {p q : ℕ} (hpq : q < p) :
    (Fintype.card (StrictBallotPaths p q) : ℚ) / (Fintype.card (LatticePath p q) : ℚ) =
      ((p : ℚ) - q) / (p + q) := ballot_ratio ℚ hpq

/-- The real-valued form of Bertrand's ballot probability. -/
theorem bertrand_ballot_real {p q : ℕ} (hpq : q < p) :
    (Fintype.card (StrictBallotPaths p q) : ℝ) / (Fintype.card (LatticePath p q) : ℝ) =
      ((p : ℝ) - q) / (p + q) := ballot_ratio ℝ hpq

/-- A Dyck path of semilength `n` is a weak ballot with equal step counts. -/
abbrev DyckPaths (n : ℕ) := WeakBallotPaths n n

/-- Clearing the denominator in the Catalan closed form. -/
theorem card_dyckPaths_mul_succ (n : ℕ) :
    (n + 1) * Fintype.card (DyckPaths n) = Nat.choose (2 * n) n := by
  simpa [two_mul] using weak_ballot_theorem (p := n) (le_refl n)

/-- Divisibility of the central binomial coefficient, witnessed by the path count. -/
theorem succ_dvd_centralBinom (n : ℕ) : (n + 1) ∣ Nat.choose (2 * n) n :=
  ⟨_, (card_dyckPaths_mul_succ n).symm⟩

/-- The ballot formula on the diagonal gives the Catalan numbers. -/
theorem card_dyckPaths_eq_catalan (n : ℕ) : Fintype.card (DyckPaths n) = catalan n := by
  rw [catalan_eq_centralBinom_div, Nat.centralBinom_eq_two_mul_choose, ← card_dyckPaths_mul_succ]
  simp

/-- Identify a balanced ballot with the very same word in Mathlib's Dyck alphabet. -/
def dyckWordEquiv (n : ℕ) : DyckPaths n ≃ {w : DyckWord // w.semilength = n} where
  toFun x := ⟨{
    toList := x.val.steps
    count_U_eq_count_D := x.val.ups_eq.trans x.val.downs_eq.symm
    count_D_le_count_U := fun k ↦ by
      by_cases hk : k ≤ n + n
      · have h := x.property k hk
        unfold prefixSum height at h
        omega
      · rw [List.take_of_length_le (by rw [x.val.length_eq]; omega), x.val.downs_eq, x.val.ups_eq]
        }, x.val.ups_eq⟩
  invFun w := ⟨⟨w.val.toList, by rw [← w.val.two_mul_semilength_eq_length, w.property, two_mul],
    w.property⟩, fun k _ ↦ by
      have h := w.val.count_D_le_count_U k
      change 0 ≤ ((w.val.toList.take k).count U : ℤ) - (w.val.toList.take k).count D
      omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private abbrev Words (n : ℕ) := {w : DyckWord // w.semilength = n}

private abbrev WordParts (n : ℕ) :=
  Σ k : Fin (n + 1), Words k.val × Words (n - k.val)

/-- Split immediately after the down-step matching the initial up-step. -/
private def splitWord {n : ℕ} (w : Words (n + 1)) : WordParts n := by
  have hn : w.val ≠ 0 := by
    intro h
    have := w.property
    simp [h] at this
  have hs := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hn
  rw [w.property] at hs
  exact ⟨⟨w.val.insidePart.semilength, by omega⟩, ⟨w.val.insidePart, rfl⟩,
    ⟨w.val.outsidePart, by dsimp; omega⟩⟩

private def joinWords {n : ℕ} (s : WordParts n) : Words (n + 1) :=
  ⟨s.2.1.val.nest + s.2.2.val, by
    rw [DyckWord.semilength_add, DyckWord.semilength_nest, s.2.1.property, s.2.2.property]
    have := s.1.isLt
    omega⟩

private theorem wordParts_ext {n : ℕ} {s t : WordParts n}
    (hl : s.2.1.val = t.2.1.val) (hr : s.2.2.val = t.2.2.val) : s = t := by
  rcases s with ⟨⟨i, hi⟩, ⟨l, hli⟩, ⟨r, hri⟩⟩
  rcases t with ⟨⟨j, hj⟩, ⟨l', hlj⟩, ⟨r', hrj⟩⟩
  change l = l' at hl
  change r = r' at hr
  subst l' r'
  have hij : i = j := hli.symm.trans hlj
  subst j
  rfl

private def wordFirstReturnEquiv (n : ℕ) : Words (n + 1) ≃ WordParts n where
  toFun := splitWord
  invFun := joinWords
  left_inv w := by
    apply Subtype.ext
    apply DyckWord.nest_insidePart_add_outsidePart
    intro h
    have := w.property
    simp [h] at this
  right_inv s := by
    apply wordParts_ext
    · change (s.2.1.val.nest + s.2.2.val).insidePart = _
      simp
    · change (s.2.1.val.nest + s.2.2.val).outsidePart = _
      simp

/-- First-return decomposition into the path inside the first matching pair
and the path following it. The index is the semilength of the inside path. -/
def dyckFirstReturnEquiv (n : ℕ) :
    DyckPaths (n + 1) ≃ Σ k : Fin (n + 1), DyckPaths k.val × DyckPaths (n - k.val) :=
  (dyckWordEquiv _).trans <| (wordFirstReturnEquiv n).trans <|
    Equiv.sigmaCongrRight fun k ↦ (dyckWordEquiv k.val).symm.prodCongr (dyckWordEquiv _).symm

/-- Segner's recurrence, obtained by counting the two first-return pieces. -/
theorem card_dyckPaths_segner (n : ℕ) :
    Fintype.card (DyckPaths (n + 1)) =
      ∑ k : Fin (n + 1), Fintype.card (DyckPaths k.val) * Fintype.card (DyckPaths (n - k.val)) := by
  simp only [Fintype.card_congr (dyckFirstReturnEquiv n), Fintype.card_sigma, Fintype.card_prod]

/-- Ordered full binary trees, with a leaf at each empty subtree. -/
inductive BinTree
  | leaf
  | node (left right : BinTree)
  deriving DecidableEq

/-- Count each branching node once. -/
def BinTree.internalNodes : BinTree → ℕ
  | .leaf => 0
  | .node l r => l.internalNodes + r.internalNodes + 1

/-- Full binary trees with exactly `n` branching nodes. -/
abbrev FullBinaryTree (n : ℕ) := {t : BinTree // t.internalNodes = n}

/-- Encode a node by enclosing its left word in one matching pair and then
appending its right word. -/
private def encodeTree : BinTree → DyckWord
  | .leaf => 0
  | .node l r => (encodeTree l).nest + encodeTree r

/-- Decode a nonempty word by recursing on the two pieces at its first return. -/
private def decodeTree (w : DyckWord) : BinTree :=
  if w = 0 then .leaf else .node (decodeTree w.insidePart) (decodeTree w.outsidePart)
termination_by w.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt ‹_›, DyckWord.semilength_outsidePart_lt ‹_›]

private theorem encode_decode (w : DyckWord) : encodeTree (decodeTree w) = w := by
  rw [decodeTree]
  split_ifs with h
  · simp [h, encodeTree]
  · rw [encodeTree, encode_decode w.insidePart, encode_decode w.outsidePart,
      DyckWord.nest_insidePart_add_outsidePart h]
termination_by w.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt h, DyckWord.semilength_outsidePart_lt h]

private theorem decode_encode (t : BinTree) : decodeTree (encodeTree t) = t := by
  induction t with
  | leaf => rw [encodeTree, decodeTree]; simp
  | node l r hl hr => rw [encodeTree, decodeTree]; simp [hl, hr]

private theorem semilength_encode (t : BinTree) : (encodeTree t).semilength = t.internalNodes := by
  induction t with
  | leaf => rfl
  | node l r hl hr => simp [encodeTree, BinTree.internalNodes, hl, hr, Nat.add_right_comm]

/-- Trees of size `n` correspond to Dyck paths of semilength `n`. The inverse
recursively assigns the inside and outside first-return pieces to the children. -/
def fullBinaryTreeEquivDyck (n : ℕ) : FullBinaryTree n ≃ DyckPaths n :=
  let e : BinTree ≃ DyckWord := ⟨encodeTree, decodeTree, decode_encode, encode_decode⟩
  (e.subtypeEquiv (p := fun t ↦ t.internalNodes = n) (q := fun w ↦ w.semilength = n)
    (fun t ↦ by change _ ↔ (encodeTree t).semilength = n; rw [semilength_encode])).trans
    (dyckWordEquiv n).symm

noncomputable instance (n : ℕ) : Fintype (FullBinaryTree n) :=
  Fintype.ofEquiv _ (fullBinaryTreeEquivDyck n).symm

/-- The number of ordered full binary trees with `n` internal nodes is Catalan. -/
theorem card_fullBinaryTree_eq_catalan (n : ℕ) :
    Fintype.card (FullBinaryTree n) = catalan n :=
  (Fintype.card_congr (fullBinaryTreeEquivDyck n)).trans (card_dyckPaths_eq_catalan n)

end CatalanBallotReflectionCore
