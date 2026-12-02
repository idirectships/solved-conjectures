import Mathlib

/-!
# The combinatorial Nullstellensatz and its finite-field applications

This file packages Alon's combinatorial Nullstellensatz (1999, Theorem 1.2) —
wrapping Mathlib's `MvPolynomial.combinatorial_nullstellensatz_exists_eval_nonzero`
with a convenient `≤` total-degree hypothesis — and derives four classical
finite-field applications:

* Cauchy–Davenport (`cauchyDavenport`),
* Alon–Nathanson–Ruzsa (`alonNathansonRuzsa`),
* Erdős–Heilbronn (`erdosHeilbronn`, `erdosHeilbronn_self`), and
* Chevalley's non-uniqueness theorem (`chevalleyNonUniqueness`).
-/

namespace CombinatorialNullstellensatzCore

open MvPolynomial
open scoped BigOperators

variable {F : Type*} [Field F]

private theorem degree_exponent {n : ℕ} (t : Fin n → ℕ) :
    (Finsupp.equivFunOnFinite.symm t).degree = ∑ i, t i := by
  exact Finsupp.sum_fintype _ (fun _ e ↦ e) (fun _ ↦ rfl)

/-- Alon's non-vanishing theorem (1999, Theorem 1.2) for a Cartesian product of finite sets.
Wraps Mathlib's `combinatorial_nullstellensatz_exists_eval_nonzero`; the degree bound is
stated as `≤` rather than `=`, with equality recovered internally from `hcoeff`. -/
theorem combinatorialNullstellensatz {n : ℕ} (P : MvPolynomial (Fin n) F)
    (t : Fin n → ℕ) (S : Fin n → Finset F)
    (hdeg : P.totalDegree ≤ ∑ i, t i)
    (hcoeff : P.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0)
    (hS : ∀ i, t i < (S i).card) :
    ∃ s : Fin n → F, (∀ i, s i ∈ S i) ∧ eval s P ≠ 0 := by
  apply combinatorial_nullstellensatz_exists_eval_nonzero P _ hcoeff _ S hS
  exact le_antisymm (hdeg.trans_eq (degree_exponent t).symm)
    (le_totalDegree (mem_support_iff.mpr hcoeff))

private noncomputable def bidegree (k m : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k, m]

private theorem bidegree_zero : bidegree 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

private theorem bidegree_succ_left (k m : ℕ) :
    bidegree (k+1) m = Finsupp.single 0 1 + bidegree k m := by
  ext i
  fin_cases i <;> simp [bidegree, Nat.add_comm]

private theorem bidegree_succ_right (k m : ℕ) :
    bidegree k (m+1) = Finsupp.single 1 1 + bidegree k m := by
  ext i
  fin_cases i <;> simp [bidegree, Nat.add_comm]

private theorem coeff_left_zero (P : MvPolynomial (Fin 2) F) (m : ℕ) :
    (X 0 * P).coeff (bidegree 0 m) = 0 := by
  simp [coeff_X_mul', bidegree]

private theorem coeff_right_zero (P : MvPolynomial (Fin 2) F) (k : ℕ) :
    (X 1 * P).coeff (bidegree k 0) = 0 := by
  simp [coeff_X_mul', bidegree]

private noncomputable def sumPolynomial (D : Finset F) : MvPolynomial (Fin 2) F :=
  ∏ d ∈ D, (X 0 + X 1 - C d)

private theorem degree_sumPolynomial (D : Finset F) :
    (sumPolynomial D).totalDegree ≤ D.card := by
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _d ∈ D, 1 := Finset.sum_le_sum fun d _ ↦
      (totalDegree_sub_C_le _ d).trans ((totalDegree_add _ _).trans (by simp))
    _ = _ := by simp

/-- The coefficients of highest total degree satisfy Pascal's recurrence. -/
private theorem coeff_sumPolynomial (D : Finset F) (k m : ℕ) (h : D.card = k + m) :
    (sumPolynomial D).coeff (bidegree k m) = (Nat.choose D.card k : F) := by
  classical
  induction D using Finset.induction_on generalizing k m with
  | empty =>
    simp only [Finset.card_empty] at h
    obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp [sumPolynomial, bidegree_zero]
  | @insert d D hd ih =>
    rw [Finset.card_insert_of_notMem hd] at h ⊢
    have hz : (sumPolynomial D).coeff (bidegree k m) = 0 := by
      apply coeff_eq_zero_of_totalDegree_lt
      change (sumPolynomial D).totalDegree < (bidegree k m).degree
      rw [bidegree, degree_exponent, Fin.sum_univ_two]
      simpa using (degree_sumPolynomial D).trans_lt (show D.card < k + m by omega)
    rw [show sumPolynomial (insert d D) = (X 0 + X 1 - C d) * sumPolynomial D by
      simp [sumPolynomial, hd], sub_mul, add_mul, coeff_sub, AddMonoidAlgebra.coeff_add, coeff_C_mul, hz]
    simp only [Finsupp.add_apply, mul_zero, sub_zero]
    cases k with
    | zero =>
      cases m with
      | zero => omega
      | succ m =>
        rw [coeff_left_zero, bidegree_succ_right, coeff_X_mul, ih 0 m (by omega)]
        simp
    | succ k =>
      rw [bidegree_succ_left, coeff_X_mul, ih k m (by omega), ← bidegree_succ_left]
      cases m with
      | zero =>
        rw [coeff_right_zero, add_zero, show D.card = k by omega]
        simp
      | succ m =>
        rw [bidegree_succ_right, coeff_X_mul, ih (k+1) m (by omega),
          Nat.choose_succ_succ, Nat.cast_add]


private theorem nonzero_on_rectangle {A B : Finset F} {k m : ℕ}
    {P : MvPolynomial (Fin 2) F} (hdeg : P.totalDegree ≤ k + m)
    (hcoeff : P.coeff (bidegree k m) ≠ 0) (hk : k < A.card) (hm : m < B.card) :
    ∃ s : Fin 2 → F, s 0 ∈ A ∧ s 1 ∈ B ∧ eval s P ≠ 0 := by
  obtain ⟨s, hs, hP⟩ := combinatorialNullstellensatz P ![k, m] ![A, B]
    (by simpa [Fin.sum_univ_two] using hdeg) hcoeff
    (by intro i; fin_cases i <;> assumption)
  exact ⟨s, hs 0, hs 1, hP⟩

private theorem eval_sumPolynomial_eq_zero {D : Finset F} (s : Fin 2 → F)
    (hs : s 0 + s 1 ∈ D) : eval s (sumPolynomial D) = 0 := by
  classical
  simp only [sumPolynomial, map_prod, map_sub, map_add, eval_X, eval_C]
  exact Finset.prod_eq_zero hs (sub_self _)

variable {p : ℕ} [Fact p.Prime]

private theorem choose_ne_zero {n k : ℕ} (hk : k ≤ n) (hn : n < p) :
    (n.choose k : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
  have hf : p ∣ n.factorial := (hd.trans (by
    rw [← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  exact (Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp hf |>.not_gt hn

private theorem exists_padding {T : Finset (ZMod p)} {d : ℕ}
    (hT : T.card ≤ d) (hd : d ≤ p) : ∃ D, T ⊆ D ∧ D.card = d := by
  obtain ⟨D, hTD, _, hD⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T)
    hT (by simpa using hd)
  exact ⟨D, hTD, hD⟩

/-- If the two cardinalities sum to more than the field size, every element has a
representation. The intersection counts the possible first summands. -/
private theorem exists_sum_of_card_lt (A B : Finset (ZMod p))
    (h : p < A.card + B.card) (c : ZMod p) :
    ∃ a ∈ A, ∃ b ∈ B, a + b = c := by
  let T := B.image (fun b ↦ c - b)
  have hT : T.card = B.card := Finset.card_image_of_injective _ sub_right_injective
  have hu := Finset.card_le_univ (A ∪ T)
  rw [ZMod.card] at hu
  have hi := Finset.card_inter_add_card_union A T
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < (A ∩ T).card by omega)
  obtain ⟨haA, haT⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp haT
  exact ⟨_, haA, b, hb, sub_add_cancel _ _⟩

/-- Cauchy–Davenport over a prime field. -/
theorem cauchyDavenport (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (Finset.image₂ (· + ·) A B).card := by
  by_cases h : p < A.card + B.card
  · have hall : Finset.image₂ (· + ·) A B = Finset.univ :=
      Finset.eq_univ_of_forall fun c ↦ Finset.mem_image₂.mpr (exists_sum_of_card_lt A B h c)
    simp [hall]
  have ha := hA.card_pos
  have hb := hB.card_pos
  let k := A.card - 1
  let m := B.card - 1
  have hk : k + 1 = A.card := by dsimp [k]; omega
  have hm : m + 1 = B.card := by dsimp [m]; omega
  by_contra! hsmall
  obtain ⟨D, hD, hd⟩ := exists_padding (T := Finset.image₂ (· + ·) A B)
    (d := k + m) (by omega) (by omega)
  obtain ⟨s, hs, ht, hP⟩ := nonzero_on_rectangle (A := A) (B := B)
    ((degree_sumPolynomial D).trans hd.le)
    (by rw [coeff_sumPolynomial D k m hd]; exact choose_ne_zero (by omega) (by omega))
    (by omega) (by omega)
  exact hP (eval_sumPolynomial_eq_zero s (hD (Finset.mem_image₂_of_mem hs ht)))


/-- Sums with different summands, the first from `A` and the second from `B`. -/
def restrictedSumset (A B : Finset (ZMod p)) : Finset (ZMod p) :=
  ((A ×ˢ B).filter (fun xy ↦ xy.1 ≠ xy.2)).image (fun xy ↦ xy.1 + xy.2)

private theorem mem_restrictedSumset {A B : Finset (ZMod p)} {c : ZMod p} :
    c ∈ restrictedSumset A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ≠ b ∧ a + b = c := by
  simp [restrictedSumset, and_assoc]

private theorem restricted_coeff_ne_zero (D : Finset (ZMod p)) (k m : ℕ)
    (hd : D.card + 1 = k + m) (hp : k + m < p) (hne : k ≠ m) :
    ((X 0 - X 1) * sumPolynomial D).coeff (bidegree k m) ≠ 0 := by
  rw [sub_mul, coeff_sub]
  cases k with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      rw [coeff_left_zero, bidegree_succ_right, coeff_X_mul, coeff_sumPolynomial _ 0 m (by omega)]
      simp
  | succ k =>
    rw [bidegree_succ_left, coeff_X_mul, coeff_sumPolynomial _ k m (by omega),
      ← bidegree_succ_left]
    cases m with
    | zero =>
      rw [coeff_right_zero, sub_zero, show D.card = k by omega]
      simp
    | succ m =>
      rw [bidegree_succ_right, coeff_X_mul, coeff_sumPolynomial D (k+1) m (by omega)]
      -- Multiply both adjacent binomial coefficients by the same row index.
      have h₁ := Nat.add_one_mul_choose_eq D.card k
      have h₂ := Nat.choose_mul_succ_eq D.card (k+1)
      rw [show D.card + 1 - (k+1) = m+1 by omega] at h₂
      have hkm : (k+1 : ℕ) ≠ m+1 := hne
      have hcast : ((k+1 : ℕ) : ZMod p) ≠ ((m+1 : ℕ) : ZMod p) := by
        intro he
        apply hkm
        simpa only [ZMod.val_natCast_of_lt (show k+1 < p by omega),
          ZMod.val_natCast_of_lt (show m+1 < p by omega)] using congrArg ZMod.val he
      have htop := choose_ne_zero (p := p) (n := D.card+1) (k := k+1) (by omega) (by omega)
      intro he
      have heq := sub_eq_zero.mp he
      apply hcast
      apply mul_left_cancel₀ htop
      calc
        _ = ((D.card+1 : ℕ) : ZMod p) * (D.card.choose k : ZMod p) := by
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) h₁.symm
        _ = (D.card.choose (k+1) : ZMod p) * ((D.card+1 : ℕ) : ZMod p) := by rw [heq, mul_comm]
        _ = _ := by
          simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) h₂

private theorem restrictedSumset_eq_univ (A B : Finset (ZMod p))
    (hne : A.card ≠ B.card) (h : p + 2 ≤ A.card + B.card) :
    restrictedSumset A B = Finset.univ := by
  have ha := Finset.card_le_univ A
  have hb := Finset.card_le_univ B
  rw [ZMod.card] at ha hb
  have hp : 2 < p := by have := (Fact.out : p.Prime).two_le; omega
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp he
    exact hp.not_ge (Nat.le_of_dvd (by decide) hd)
  apply Finset.eq_univ_of_forall
  intro c
  -- Erasing the only possible diagonal summand leaves enough elements for an intersection.
  have hc : p < (A.erase (c / 2)).card + B.card := by
    have := Finset.pred_card_le_card_erase (a := c / 2) (s := A)
    omega
  obtain ⟨a, ha', b, hb', hab⟩ := exists_sum_of_card_lt _ _ hc c
  obtain ⟨hdiag, haA⟩ := Finset.mem_erase.mp ha'
  refine mem_restrictedSumset.mpr ⟨a, haA, b, hb', ?_, hab⟩
  rintro rfl
  exact hdiag ((eq_div_iff htwo).mpr (by linear_combination hab))

/-- The asymmetric restricted sumset theorem of Alon, Nathanson and Ruzsa. -/
theorem alonNathansonRuzsa (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A.card ≠ B.card) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  by_cases h : p + 2 ≤ A.card + B.card
  · simp [restrictedSumset_eq_univ A B hne h]
  let k := A.card - 1
  let m := B.card - 1
  have hk : k + 1 = A.card := by have := hA.card_pos; dsimp [k]; omega
  have hm : m + 1 = B.card := by have := hB.card_pos; dsimp [m]; omega
  by_contra! hsmall
  obtain ⟨D, hD, hd⟩ := exists_padding (T := restrictedSumset A B)
    (d := k + m - 1) (by omega) (by omega)
  have hd' : D.card + 1 = k + m := by omega
  have hdeg : ((X 0 - X 1) * sumPolynomial D).totalDegree ≤ k + m := by
    apply (totalDegree_mul _ _).trans
    have hlin : (X 0 - X 1 : MvPolynomial (Fin 2) (ZMod p)).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (by simp)
    have := degree_sumPolynomial D
    omega
  obtain ⟨s, hs, ht, hP⟩ := nonzero_on_rectangle (A := A) (B := B) hdeg
    (restricted_coeff_ne_zero D k m hd' (by omega) (by omega)) (by omega) (by omega)
  apply hP
  rw [map_mul, map_sub, eval_X, eval_X]
  by_cases he : s 0 = s 1
  · simp [he]
  · exact mul_eq_zero_of_right _ (eval_sumPolynomial_eq_zero s
      (hD (mem_restrictedSumset.mpr ⟨_, hs, _, ht, he, rfl⟩)))

/-- The two-set Erdős–Heilbronn bound for nonempty summand sets. -/
theorem erdosHeilbronn (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 3) ≤ (restrictedSumset A B).card := by
  by_cases he : A.card = B.card
  · by_cases h : A.card ≤ 1
    · simp [show A.card + B.card - 3 = 0 by omega]
    obtain ⟨a, ha⟩ := hA
    have hcard := Finset.card_erase_of_mem ha
    have hpos : (A.erase a).Nonempty := Finset.card_pos.mp (by omega)
    have hsub : restrictedSumset (A.erase a) B ⊆ restrictedSumset A B := by
      intro c hc
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_restrictedSumset.mp hc
      exact mem_restrictedSumset.mpr ⟨_, Finset.mem_of_mem_erase hx, _, hy, hxy, rfl⟩
    have hl := (alonNathansonRuzsa _ _ hpos hB (by omega)).trans (Finset.card_le_card hsub)
    rwa [show (A.erase a).card + B.card - 2 = A.card + B.card - 3 by omega] at hl
  · exact (min_le_min_left _ (by omega)).trans (alonNathansonRuzsa A B hA hB he)

/-- The Erdős–Heilbronn bound for sums of two distinct elements of one set. -/
theorem erdosHeilbronn_self (A : Finset (ZMod p)) :
    min p (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  · simpa [two_mul] using erdosHeilbronn A A h h


section FiniteField

variable {n m : ℕ}

/-- The product of the coordinate factors has coefficient one at the corner of
the box of exponents. Its degree there is the sum of the coordinate degrees. -/
private theorem gridProduct_bounds (S : Fin n → Finset F) :
    let G : MvPolynomial (Fin n) F := ∏ i, ∏ a ∈ S i, (X i - C a)
    G.totalDegree ≤ ∑ i, (S i).card ∧
      G.coeff (Finsupp.equivFunOnFinite.symm (fun i ↦ (S i).card)) = 1 := by
  classical
  let L : MonomialOrder (Fin n) := MonomialOrder.lex
  let g (i : Fin n) : MvPolynomial (Fin n) F := ∏ a ∈ S i, (X i - C a)
  have hmonic (i) : L.Monic (g i) :=
    MonomialOrder.Monic.prod (fun a _ ↦ L.monic_X_sub_C i a)
  have hlead (i) : L.degree (g i) = Finsupp.single i (S i).card := by
    dsimp only [g]
    rw [L.degree_prod (fun a _ ↦ (L.monic_X_sub_C i a).ne_zero)]
    ext j
    by_cases hj : j = i
    · subst j
      simp [L.degree_X_sub_C]
    · simp [L.degree_X_sub_C, Finsupp.single_eq_of_ne hj]
  constructor
  · apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    apply (totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _a ∈ S i, 1 := Finset.sum_le_sum fun a _ ↦
        (totalDegree_sub_C_le _ a).trans (by simp)
      _ = _ := by simp
  · have hdeg : L.degree (∏ i, g i) =
        Finsupp.equivFunOnFinite.symm (fun i ↦ (S i).card) := by
      rw [L.degree_prod (fun i _ ↦ (hmonic i).ne_zero), Finsupp.equivFunOnFinite_symm_eq_sum]
      simp_rw [hlead]
    change (∏ i, g i).coeff _ = 1
    rw [← hdeg]
    exact MonomialOrder.Monic.prod (fun i _ ↦ hmonic i)

/-- Chevalley's non-uniqueness theorem. A system of total degree sum less than
the number of variables cannot have exactly one common zero over a finite field. -/
theorem chevalleyNonUniqueness [Fintype F] (f : Fin m → MvPolynomial (Fin n) F)
    (hdeg : ∑ j, (f j).totalDegree < n) (c : Fin n → F)
    (hc : ∀ j, eval c (f j) = 0) :
    ∃ x : Fin n → F, x ≠ c ∧ ∀ j, eval x (f j) = 0 := by
  classical
  let r := Fintype.card F - 1
  have hr : 0 < r := by dsimp [r]; have := Fintype.one_lt_card (α := F); omega
  let S (i : Fin n) := Finset.univ.erase (c i)
  have hS (i) : (S i).card = r := by simp [S, r]
  let G : MvPolynomial (Fin n) F := ∏ i, ∏ a ∈ S i, (X i - C a)
  let H : MvPolynomial (Fin n) F := ∏ j, (1 - (f j) ^ r)
  let t : Fin n → ℕ := fun _ ↦ r
  obtain ⟨hGdeg, hGcoeff⟩ := gridProduct_bounds S
  change G.totalDegree ≤ _ at hGdeg
  change G.coeff _ = 1 at hGcoeff
  simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hGdeg
  simp only [hS] at hGcoeff
  have hHdeg : H.totalDegree < n * r := by
    calc
      _ ≤ ∑ j, (1 - (f j) ^ r).totalDegree := totalDegree_finsetProd _ _
      _ ≤ ∑ j, r * (f j).totalDegree := Finset.sum_le_sum fun j _ ↦
        (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_pow _ _))
      _ = r * ∑ j, (f j).totalDegree := (Finset.mul_sum ..).symm
      _ < n * r := by simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hdeg hr
  have hHcoeff : H.coeff (Finsupp.equivFunOnFinite.symm t) = 0 := by
    apply coeff_eq_zero_of_totalDegree_lt
    change H.totalDegree < (Finsupp.equivFunOnFinite.symm t).degree
    simpa [degree_exponent, t] using hHdeg
  have hGc : eval c G ≠ 0 := by
    simp only [G, map_prod, map_sub, eval_X, eval_C, Finset.prod_ne_zero_iff]
    intro i _ a ha
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
  let δ := (eval c G)⁻¹
  let Q := H - C δ * G
  have hQdeg : Q.totalDegree ≤ ∑ i, t i := by
    simp only [t, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    apply (totalDegree_sub _ _).trans (max_le hHdeg.le _)
    exact (totalDegree_mul _ _).trans (by simpa using hGdeg)
  have hQcoeff : Q.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0 := by
    change (H - C δ * G).coeff _ ≠ 0
    rw [coeff_sub, hHcoeff, coeff_C_mul, hGcoeff]
    simpa [δ] using hGc
  obtain ⟨x, _, hx⟩ := combinatorialNullstellensatz Q t (fun _ ↦ Finset.univ) hQdeg hQcoeff
    (by intro i; simp [t, r]; omega)
  have hxc : x ≠ c := by
    rintro rfl
    apply hx
    simp [Q, H, δ, hc, hr.ne', hGc]
  refine ⟨x, hxc, ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxc
  have hGx : eval x G = 0 := by
    simp only [G, map_prod, map_sub, eval_X, eval_C]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (show x i ∈ S i from Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    exact sub_self _
  intro j
  by_contra hj
  apply hx
  have hHx : eval x H = 0 := by
    simp only [H, map_prod, map_sub, map_one, map_pow]
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (sub_eq_zero.mpr (FiniteField.pow_card_sub_one_eq_one _ hj).symm)
  simp [Q, hHx, hGx]

end FiniteField

end CombinatorialNullstellensatzCore
