import Mathlib

/-!
# Schwartz–Zippel on a finite grid

Standing assumptions: `R` is a commutative integral domain with decidable equality
(`[CommRing R] [IsDomain R] [DecidableEq R]`).

We count zeros using subtype tuples `Fin n → S` valued in the finite grid alphabet `S`.
Comparing with Mathlib's `MvPolynomial.schwartz_zippel_totalDegree` on `Fintype.piFinset`
yields uniform-grid probability bounds over `ℚ` and `ℝ` (using totalized division when `S = ∅`),
natural-number zero-count bounds, grid interpolation uniqueness, and Polynomial Identity
Testing (PIT) soundness lower bounds. Products of linear factors in coordinate zero witness
exact sharpness of both the count and probability bounds.
-/

namespace SchwartzZippelCore

open MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]
variable {n d : ℕ}

/-- A nonzero univariate polynomial has at most its degree many distinct roots in a finset. -/
theorem univariate_root_card_le (p : Polynomial R) (hp : p ≠ 0) (S : Finset R) :
    (S.filter (fun x => p.eval x = 0)).card ≤ p.natDegree := by
  apply Polynomial.card_le_degree_of_subset_roots
  intro x hx
  exact (Polynomial.mem_roots hp).2 (Finset.mem_filter.mp hx).2

/-- The number of tuples in the grid at which the polynomial vanishes. -/
noncomputable def zeroCount (P : MvPolynomial (Fin n) R) (S : Finset R) : ℕ :=
  (Finset.univ.filter (fun a : Fin n → S => eval (fun i => (a i : R)) P = 0)).card

omit [IsDomain R] in
/-- Forgetting the membership proofs identifies the two ways of counting grid zeros. -/
theorem zeroCount_eq_piFinset_card (P : MvPolynomial (Fin n) R) (S : Finset R) :
    zeroCount P S = ((Fintype.piFinset (fun _ : Fin n => S)).filter
      (fun a => eval a P = 0)).card := by
  unfold zeroCount
  apply Finset.card_bij (fun a _ i => (a i : R))
  · intro a ha
    exact Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun i => (a i).property), (Finset.mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact funext fun i => Subtype.ext (congrFun h i)
  · intro b hb
    obtain ⟨hbS, hbP⟩ := Finset.mem_filter.mp hb
    exact ⟨fun i => ⟨b i, Fintype.mem_piFinset.mp hbS i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbP⟩, rfl⟩

omit [IsDomain R] in
/-- A nonzero polynomial in zero variables is a nonzero constant, even on the empty alphabet. -/
theorem zeroCount_zero_vars (P : MvPolynomial (Fin 0) R) (hP : P ≠ 0) (S : Finset R) :
    zeroCount P S = 0 := by
  rw [P.eq_C_of_isEmpty] at hP ⊢
  simp [zeroCount, C_ne_zero.mp hP]

/-- Rational Schwartz–Zippel probability bound, with totalized division. -/
theorem schwartzZippel_prob_rat (P : MvPolynomial (Fin n) R) (hP : P ≠ 0) (S : Finset R) :
    (zeroCount P S : ℚ) / (S.card : ℚ) ^ n ≤ (P.totalDegree : ℚ) / (S.card : ℚ) := by
  rw [zeroCount_eq_piFinset_card]
  exact_mod_cast (schwartz_zippel_totalDegree hP S)

/-- Real Schwartz–Zippel probability bound, with totalized division. -/
theorem schwartzZippel_prob_real (P : MvPolynomial (Fin n) R) (hP : P ≠ 0) (S : Finset R) :
    (zeroCount P S : ℝ) / (S.card : ℝ) ^ n ≤ (P.totalDegree : ℝ) / (S.card : ℝ) := by
  simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using
    (Rat.cast_le (K := ℝ)).mpr (schwartzZippel_prob_rat P hP S)

/-- The natural-number bound in positive dimension, including grids with empty alphabet. -/
theorem schwartzZippel_card (hn : 1 ≤ n) (P : MvPolynomial (Fin n) R) (hP : P ≠ 0)
    (S : Finset R) : zeroCount P S ≤ P.totalDegree * S.card ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain rfl | hS := S.eq_empty_or_nonempty
  · exact le_trans (Finset.card_le_univ _) (by simp)
  · have hpos : (0 : ℚ) < S.card := by exact_mod_cast hS.card_pos
    have h := (div_le_iff₀ (pow_pos hpos (k + 1))).mp (schwartzZippel_prob_rat P hP S)
    rw [pow_succ, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ hpos.ne'] at h
    exact_mod_cast h

/-- A polynomial of degree below the alphabet size is determined to be zero by grid vanishing. -/
theorem grid_vanishing_eq_zero (P : MvPolynomial (Fin n) R) (S : Finset R)
    (hdeg : P.totalDegree < S.card)
    (hvan : ∀ a : Fin n → S, eval (fun i => (a i : R)) P = 0) : P = 0 := by
  by_contra hP
  have hall : zeroCount P S = S.card ^ n := by simp [zeroCount, hvan]
  have h := schwartzZippel_prob_rat P hP S
  have hpos : (0 : ℚ) < S.card := by exact_mod_cast (Nat.zero_lt_of_lt hdeg)
  rw [hall, Nat.cast_pow, div_self (pow_pos hpos n).ne'] at h
  have := (le_div_iff₀ hpos).mp h
  rw [one_mul] at this
  exact (not_le_of_gt hdeg) (by exact_mod_cast this)

/-- Polynomials of degree at most `d` agreeing on a grid with more than `d` values are equal. -/
theorem grid_interpolation_unique (P Q : MvPolynomial (Fin n) R) (d : ℕ) (S : Finset R)
    (hP : P.totalDegree ≤ d) (hQ : Q.totalDegree ≤ d) (hd : d < S.card)
    (heq : ∀ a : Fin n → S, eval (fun i => (a i : R)) P = eval (fun i => (a i : R)) Q) :
    P = Q := by
  apply sub_eq_zero.mp
  apply grid_vanishing_eq_zero (P - Q) S
  · exact ((totalDegree_sub P Q).trans (max_le hP hQ)).trans_lt hd
  · intro a
    simpa only [map_sub, sub_eq_zero] using heq a

/-- The number of tuples on which two polynomials have different evaluations. -/
noncomputable def disagreementCount (P Q : MvPolynomial (Fin n) R) (S : Finset R) : ℕ :=
  (Finset.univ.filter (fun a : Fin n → S =>
    eval (fun i => (a i : R)) P ≠ eval (fun i => (a i : R)) Q)).card

omit [IsDomain R] in
/-- Disagreements and zeros of the difference partition the grid. -/
theorem disagreementCount_add_zeroCount_sub (P Q : MvPolynomial (Fin n) R) (S : Finset R) :
    disagreementCount P Q S + zeroCount (P - Q) S = S.card ^ n := by
  simpa [disagreementCount, zeroCount, sub_eq_zero] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun a : Fin n → S => eval (fun i => (a i : R)) P ≠ eval (fun i => (a i : R)) Q)

/-- A lower bound on the number of grid points detecting a polynomial inequality
(natural-number subtraction truncates at `0`). -/
theorem pit_disagreement_card (P Q : MvPolynomial (Fin n) R) (S : Finset R) (d : ℕ)
    (hPQ : P ≠ Q) (hdeg : max P.totalDegree Q.totalDegree ≤ d) (hn : 1 ≤ n) :
    S.card ^ n - d * S.card ^ (n - 1) ≤ disagreementCount P Q S := by
  have h := (schwartzZippel_card hn (P - Q) (sub_ne_zero.mpr hPQ) S).trans
    (Nat.mul_le_mul_right _ ((totalDegree_sub P Q).trans hdeg))
  have := disagreementCount_add_zeroCount_sub P Q S
  omega

/-- Rational lower bound on the detection probability for a uniformly chosen grid point. -/
theorem pit_soundness_rat (P Q : MvPolynomial (Fin n) R) (S : Finset R) (d : ℕ)
    (hPQ : P ≠ Q) (hdeg : max P.totalDegree Q.totalDegree ≤ d) (hS : S.Nonempty) :
    1 - (d : ℚ) / (S.card : ℚ) ≤ (disagreementCount P Q S : ℚ) / (S.card : ℚ) ^ n := by
  have hpos : (0 : ℚ) < S.card := by exact_mod_cast hS.card_pos
  have hsum : (disagreementCount P Q S : ℚ) + zeroCount (P - Q) S = (S.card : ℚ) ^ n := by
    exact_mod_cast disagreementCount_add_zeroCount_sub P Q S
  have hdegree : ((P - Q).totalDegree : ℚ) ≤ d := by
    exact_mod_cast (totalDegree_sub P Q).trans hdeg
  have h := (schwartzZippel_prob_rat (P - Q) (sub_ne_zero.mpr hPQ) S).trans
    (div_le_div_of_nonneg_right hdegree hpos.le)
  have hone := congrArg (· / (S.card : ℚ) ^ n) hsum
  rw [add_div, div_self (pow_pos hpos n).ne'] at hone
  linarith

/-- Real lower bound on the detection probability for a uniformly chosen grid point. -/
theorem pit_soundness_real (P Q : MvPolynomial (Fin n) R) (S : Finset R) (d : ℕ)
    (hPQ : P ≠ Q) (hdeg : max P.totalDegree Q.totalDegree ≤ d) (hS : S.Nonempty) :
    1 - (d : ℝ) / (S.card : ℝ) ≤ (disagreementCount P Q S : ℝ) / (S.card : ℝ) ^ n := by
  simpa only [Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using
    (Rat.cast_le (K := ℝ)).mpr (pit_soundness_rat P Q S d hPQ hdeg hS)

section SharpnessPolynomial

omit [DecidableEq R]

/-- The product of `d` linear factors in coordinate zero, with prescribed roots `s j`. -/
noncomputable def sharpnessPoly (hn : 0 < n) (s : Fin d → R) : MvPolynomial (Fin n) R :=
  ∏ j : Fin d, (X ⟨0, hn⟩ - C (s j))

private theorem linearFactor_degree (i : Fin n) (r : R) :
    ((X i - C r : MvPolynomial (Fin n) R)).totalDegree = 1 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_left_of_totalDegree_lt (by simp), totalDegree_X]

private theorem linearFactor_ne_zero (i : Fin n) (r : R) :
    (X i - C r : MvPolynomial (Fin n) R) ≠ 0 := by
  intro h
  simpa [h] using linearFactor_degree i r

/-- The sharpness polynomial is nonzero, even for a list with repeated roots. -/
theorem sharpnessPoly_ne_zero (hn : 0 < n) (s : Fin d → R) : sharpnessPoly hn s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => linearFactor_ne_zero _ (s j)

/-- Each factor contributes exactly one to the total degree of the sharpness polynomial. -/
theorem sharpnessPoly_totalDegree (hn : 0 < n) (s : Fin d → R) :
    (sharpnessPoly hn s).totalDegree = d := by
  have degree_prod (t : Finset (Fin d)) :
      (∏ j ∈ t, (X ⟨0, hn⟩ - C (s j) : MvPolynomial (Fin n) R)).totalDegree = t.card := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj, totalDegree_mul_of_isDomain (linearFactor_ne_zero _ _)
        (Finset.prod_ne_zero_iff.mpr fun k _ => linearFactor_ne_zero _ (s k)),
        linearFactor_degree, ih, Finset.card_insert_of_notMem hj, Nat.add_comm]
  simpa [sharpnessPoly] using degree_prod Finset.univ

end SharpnessPolynomial

/-- For an injective list of `d` grid values `s : Fin d ↪ S`, `sharpnessPoly` has
exactly `d * S.card ^ (n - 1)` zeros on `Sⁿ`. -/
theorem sharpnessPoly_zeroCount (hn : 0 < n) (S : Finset R) (s : Fin d ↪ S) :
    zeroCount (sharpnessPoly hn (fun j => (s j : R))) S = d * S.card ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let P := sharpnessPoly hn (fun j => (s j : R))
  have root_iff (a : Fin (k + 1) → S) :
      eval (fun i => (a i : R)) P = 0 ↔ ∃ j, a 0 = s j := by
    simp [P, sharpnessPoly, Finset.prod_eq_zero_iff, sub_eq_zero]
  calc
    zeroCount P S = (Finset.univ : Finset (Fin d × (Fin k → S))).card := by
      symm
      apply Finset.card_bij (fun p _ => Fin.cons (s p.1) p.2)
      · intro ⟨j, t⟩ _
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (root_iff _).mpr ⟨j, rfl⟩⟩
      · intro ⟨j, t⟩ _ ⟨l, u⟩ _ h
        exact Prod.ext (s.injective (congrFun h 0)) (funext fun i => congrFun h i.succ)
      · intro a ha
        obtain ⟨j, hj⟩ := (root_iff a).mp (Finset.mem_filter.mp ha).2
        exact ⟨(j, Fin.tail a), Finset.mem_univ _, hj ▸ Fin.cons_self_tail a⟩
    _ = d * S.card ^ (k + 1 - 1) := by simp

/-- For every feasible positive degree `1 ≤ d ≤ S.card`, some nonzero polynomial of total
degree `d` attains both the count bound `d * S.card ^ (n - 1)` and the real probability
bound `d / S.card` with equality. -/
theorem schwartzZippel_sharp (hn : 1 ≤ n) (S : Finset R) (d : ℕ) (hd1 : 1 ≤ d)
    (hdS : d ≤ S.card) : ∃ P : MvPolynomial (Fin n) R,
      P ≠ 0 ∧ P.totalDegree = d ∧ zeroCount P S = d * S.card ^ (n - 1) ∧
      (zeroCount P S : ℝ) / (S.card : ℝ) ^ n = (P.totalDegree : ℝ) / (S.card : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨s⟩ : Nonempty (Fin d ↪ S) :=
    Function.Embedding.nonempty_iff_card_le.mpr (by simpa using hdS)
  let roots (j : Fin d) : R := s j
  refine ⟨sharpnessPoly hn roots, sharpnessPoly_ne_zero hn roots,
    sharpnessPoly_totalDegree hn roots, sharpnessPoly_zeroCount hn S s, ?_⟩
  rw [sharpnessPoly_zeroCount hn S s, sharpnessPoly_totalDegree, Nat.succ_sub_one,
    Nat.cast_mul, Nat.cast_pow, pow_succ]
  have hpos : (0 : ℝ) < S.card := by exact_mod_cast hd1.trans hdS
  field_simp

end SchwartzZippelCore
