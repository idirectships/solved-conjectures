import Mathlib

/-!
# Dvir's 2009 Proof of the Finite-Field Kakeya Conjecture

This file formalizes Zeev Dvir's polynomial-method proof of the finite-field Kakeya
conjecture: every Kakeya set `K ⊆ F^n` over a finite field `F` of cardinality `q`
(containing a line `{a + t • v | t ∈ F}` in every nonzero direction `v ∈ F^n \ {0}`)
satisfies

  `Nat.choose (q + n - 1) n ≤ K.card`

and consequently

  `q ^ n ≤ n.factorial * K.card`.

The formalization is organized into four self-contained sections:

1. **Dimension Counting for Bounded-Degree Multivariate Polynomials:**
   We count exponent vectors `e : Fin n → ℕ` with `∑ i, e i ≤ d`, construct an explicit
   `F`-linear equivalence between `MvPolynomial.restrictTotalDegree (Fin n) F d` and
   functions on that finite set, prove
   `Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F d) = (d + n).choose n`,
   and deduce the vanishing polynomial lemma: if `K.card < (d + n).choose n`, there exists
   a nonzero polynomial `P` of total degree `≤ d` vanishing on `K`.

2. **Line Restriction and Leading Homogeneous Part:**
   For `P ∈ MvPolynomial (Fin n) F` and `a, v : Fin n → F`, we define the univariate
   restriction `lineRestrict P a v : Polynomial F` representing `g(T) = P(a + T • v)`.
   We prove `g.eval t = MvPolynomial.eval (a + t • v) P`, `g.natDegree ≤ P.totalDegree`,
   and `g.coeff d = MvPolynomial.eval v (P.homogeneousComponent d)` for `P.totalDegree ≤ d`.
   When `P.totalDegree < q` and `P` vanishes on the line `{a + t • v | t ∈ F}`, the
   univariate restriction vanishes identically, forcing the top homogeneous part
   `P.homogeneousComponent P.totalDegree` to vanish at `v`.

3. **Multivariate Vanishing Lemma (Full Grid `F^n`):**
   By induction on `n` via `MvPolynomial.finSuccEquiv`, any multivariate polynomial
   `Q ∈ MvPolynomial (Fin n) F` with `Q.totalDegree < Fintype.card F` that vanishes at
   every point of `F^n` must be identically zero.

4. **Dvir's Finite-Field Kakeya Theorem:**
   Combining Sections 1–3 yields `Nat.choose (Fintype.card F + n - 1) n ≤ K.card` for
   every Kakeya set `K ⊆ F^n` (`0 < n`), together with the explicit factorial bound
   `(Fintype.card F) ^ n ≤ n.factorial * K.card` and its real-valued form.
-/

open scoped BigOperators

namespace FiniteFieldKakeyaCore

/-! ## Section 1: Monomial Counting and Dimension of Bounded-Degree Polynomials -/

/-- Finite set of exponent vectors `e : Fin n → ℕ` with total degree `∑ i, e i ≤ d`. -/
def monomialsLeDeg (n d : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun (_ : Fin n) => Finset.range (d + 1)).filter
    (fun e => ∑ i : Fin n, e i ≤ d)

lemma mem_monomialsLeDeg {n d : ℕ} {e : Fin n → ℕ} :
    e ∈ monomialsLeDeg n d ↔ ∑ i : Fin n, e i ≤ d := by
  simp only [monomialsLeDeg, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h i
  have hle : e i ≤ ∑ j : Fin n, e j :=
    Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  omega

/-- Hockey-stick identity: `∑ j ≤ d, C(j + n, n) = C(d + n + 1, n + 1)`. -/
lemma sum_range_add_choose (n d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), (j + n).choose n = (d + n + 1).choose (n + 1) := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : d + 1 + n = d + n + 1 := by omega
    rw [h1, Nat.choose_succ_succ (d + n + 1) n, add_comm]

/-- The number of `n`-variable monomials of total degree at most `d` is `C(d + n, n)`. -/
theorem card_monomialsLeDeg (n d : ℕ) :
    (monomialsLeDeg n d).card = (d + n).choose n := by
  induction n generalizing d with
  | zero =>
    have huniv : monomialsLeDeg 0 d = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr (fun e => mem_monomialsLeDeg.mpr (by simp))
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ n ih =>
    have hbij :
        (monomialsLeDeg (n + 1) d).card =
          ((Finset.range (d + 1)).sigma fun k => monomialsLeDeg n (d - k)).card := by
      refine Finset.card_bij (fun e _ => ⟨e 0, Fin.tail e⟩) ?_ ?_ ?_
      · intro e he
        rw [mem_monomialsLeDeg, Fin.sum_univ_succ] at he
        rw [Finset.mem_sigma, Finset.mem_range, mem_monomialsLeDeg]
        dsimp [Fin.tail]
        omega
      · intro e₁ _ e₂ _ h
        have h0 : e₁ 0 = e₂ 0 := congrArg Sigma.fst h
        have ht : Fin.tail e₁ = Fin.tail e₂ := by
          have := (Sigma.mk.inj_iff.mp h).2
          exact eq_of_heq this
        funext i
        refine Fin.cases h0 (fun j => ?_) i
        exact congrFun ht j
      · intro ⟨k, f⟩ hkf
        rw [Finset.mem_sigma, Finset.mem_range, mem_monomialsLeDeg] at hkf
        dsimp at hkf
        refine ⟨Fin.cons k f, ?_, ?_⟩
        · rw [mem_monomialsLeDeg, Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · ext
          · simp
          · simp
    rw [hbij, Finset.card_sigma]
    simp_rw [ih]
    have hrev :
        ∑ k ∈ Finset.range (d + 1), (d - k + n).choose n =
          ∑ j ∈ Finset.range (d + 1), (j + n).choose n := by
      refine Finset.sum_bij (fun k _ => d - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_range] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        rw [Finset.mem_range] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨d - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro k _
        rfl
    rw [hrev, sum_range_add_choose, add_assoc]

/-- Convert a finite-domain exponent tuple `Fin n → ℕ` to a finitely supported function. -/
noncomputable def toFinsupp {n : ℕ} (e : Fin n → ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm e

lemma toFinsupp_apply {n : ℕ} (e : Fin n → ℕ) (i : Fin n) :
    toFinsupp e i = e i := by
  simp [toFinsupp]

lemma toFinsupp_sum {n : ℕ} (e : Fin n → ℕ) :
    (toFinsupp e).sum (fun _ k => k) = ∑ i : Fin n, e i := by
  rw [Finsupp.sum_fintype]
  · simp [toFinsupp]
  · intro _
    rfl

lemma toFinsupp_injective {n : ℕ} : Function.Injective (@toFinsupp n) :=
  Finsupp.equivFunOnFinite.symm.injective

lemma toFinsupp_coe {n : ℕ} (s : Fin n →₀ ℕ) :
    toFinsupp (fun i => s i) = s := by
  ext i
  simp [toFinsupp]

/-- Explicit `F`-linear equivalence between polynomials of total degree `≤ d` and
coefficient vectors indexed by `monomialsLeDeg n d`. -/
noncomputable def restrictTotalDegreeEquiv (n d : ℕ) (F : Type*) [Field F] :
    MvPolynomial.restrictTotalDegree (Fin n) F d ≃ₗ[F] (monomialsLeDeg n d → F) where
  toFun p e := p.1.coeff (toFinsupp e.1)
  map_add' p q := by
    ext e
    simp
  map_smul' c p := by
    ext e
    simp
  invFun c :=
    ⟨∑ e ∈ (monomialsLeDeg n d).attach, MvPolynomial.monomial (toFinsupp e.1) (c e), by
      rw [MvPolynomial.mem_restrictTotalDegree]
      refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
      refine Finset.sup_le ?_
      intro e _
      refine le_trans (MvPolynomial.totalDegree_monomial_le (toFinsupp e.1) (c e)) ?_
      have hsum : (toFinsupp e.1).sum (fun _ => id) = ∑ i : Fin n, e.1 i := toFinsupp_sum e.1
      rw [hsum]
      exact mem_monomialsLeDeg.mp e.2⟩
  left_inv p := by
    apply Subtype.ext
    ext s
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    by_cases hs : s.sum (fun _ k => k) ≤ d
    · have hmem : (fun i => s i) ∈ monomialsLeDeg n d := by
        rw [mem_monomialsLeDeg]
        have hsum : s.sum (fun _ k => k) = ∑ i : Fin n, s i := by
          rw [Finsupp.sum_fintype]
          intro _
          rfl
        omega
      let e0 : {e // e ∈ monomialsLeDeg n d} := ⟨fun i => s i, hmem⟩
      rw [Finset.sum_eq_single e0]
      · simp [e0, toFinsupp_coe]
      · intro e _ hne
        split_ifs with heq
        · exfalso
          apply hne
          apply Subtype.ext
          funext i
          have := congrArg (fun f => f i) heq
          simpa [e0, toFinsupp] using this
        · rfl
      · intro habs
        exact False.elim (habs (Finset.mem_attach _ _))
    · have hzero : p.1.coeff s = 0 := by
        by_contra hne
        have hsupp : s ∈ p.1.support := MvPolynomial.mem_support_iff.mpr hne
        have hle : s.sum (fun _ k => k) ≤ p.1.totalDegree :=
          MvPolynomial.le_totalDegree hsupp
        have hp : p.1.totalDegree ≤ d := by
          have hmem := p.2
          rwa [MvPolynomial.mem_restrictTotalDegree] at hmem
        omega
      rw [hzero]
      refine Finset.sum_eq_zero ?_
      intro e _
      split_ifs with heq
      · exfalso
        apply hs
        rw [← heq, toFinsupp_sum]
        exact mem_monomialsLeDeg.mp e.2
      · rfl
  right_inv c := by
    funext e
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single e]
    · simp
    · intro e' _ hne
      split_ifs with heq
      · exact False.elim (hne (Subtype.ext (toFinsupp_injective heq)))
      · rfl
    · intro habs
      exact False.elim (habs (Finset.mem_attach _ _))

/-- The `F`-vector space of `n`-variable polynomials of total degree `≤ d` has
dimension `C(d + n, n)`. -/
theorem finrank_restrictTotalDegree (n d : ℕ) (F : Type*) [Field F] :
    Module.finrank F (MvPolynomial.restrictTotalDegree (Fin n) F d) = (d + n).choose n := by
  rw [(restrictTotalDegreeEquiv n d F).finrank_eq, Module.finrank_pi_fintype]
  simp [card_monomialsLeDeg]

/-- **Vanishing Polynomial Lemma:** If `K ⊆ F^n` has cardinality strictly smaller than
`C(d + n, n)`, then there exists a nonzero polynomial `P ∈ F[X₁, ..., Xₙ]` of total
degree at most `d` vanishing at every point of `K`. -/
theorem exists_nonzero_poly_vanishing_on {n d : ℕ} {F : Type*} [Field F]
    (K : Finset (Fin n → F)) (hK : K.card < (d + n).choose n) :
    ∃ P : MvPolynomial (Fin n) F,
      P ≠ 0 ∧ P.totalDegree ≤ d ∧ ∀ x ∈ K, MvPolynomial.eval x P = 0 := by
  have : Module.Finite F (MvPolynomial.restrictTotalDegree (Fin n) F d) :=
    Module.Finite.equiv (restrictTotalDegreeEquiv n d F).symm
  let evalMap : MvPolynomial.restrictTotalDegree (Fin n) F d →ₗ[F] (K → F) :=
    { toFun := fun p x => MvPolynomial.eval x.1 p.1
      map_add' := fun p q => by
        ext x
        simp
      map_smul' := fun c p => by
        ext x
        simp }
  have hnotinj : ¬ Function.Injective evalMap := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_restrictTotalDegree, Module.finrank_pi_fintype] at hle
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      smul_eq_mul, mul_one] at hle
    omega
  have hker : LinearMap.ker evalMap ≠ ⊥ := by
    intro hbot
    exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨p, hpker, hpne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨p.1, ?_, ?_, ?_⟩
  · intro hzero
    exact hpne (Subtype.ext hzero)
  · have hmem := p.2
    rwa [MvPolynomial.mem_restrictTotalDegree] at hmem
  · intro x hx
    have hfun : evalMap p = 0 := LinearMap.mem_ker.mp hpker
    exact congrFun hfun ⟨x, hx⟩

/-! ## Section 2: Line Restriction and Leading Homogeneous Part -/

/-- Univariate polynomial `g(T) = P(a + T • v)` obtained by restricting `P` to the line
`t ↦ a + t • v`. -/
noncomputable def lineRestrict {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F) : Polynomial F :=
  MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) P

lemma eval_lineRestrict {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F) (t : F) :
    (lineRestrict P a v).eval t = MvPolynomial.eval (a + t • v) P := by
  unfold lineRestrict
  have h :
      (Polynomial.evalRingHom t).comp
          ((MvPolynomial.aeval (fun i => Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) :
            MvPolynomial (Fin n) F →ₐ[F] Polynomial F).toRingHom) =
        (MvPolynomial.eval (a + t • v) : MvPolynomial (Fin n) F →+* F) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  exact RingHom.congr_fun h P

lemma coeff_mul_of_natDegree_le {F : Type*} [CommRing F] {p q : Polynomial F} {m k : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ k) :
    (p * q).coeff (m + k) = p.coeff m * q.coeff k := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (m, k)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : m < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
    · have h2 : k < x.2 := by
        rcases x with ⟨x1, x2⟩
        simp only at hx h1 hne ⊢
        by_cases heq : x1 = m
        · subst heq
          have : x2 = k := by omega
          subst this
          exact False.elim (hne rfl)
        · omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
  · intro habs
    exact False.elim (habs (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl))

lemma natDegree_linear_le {F : Type*} [CommRing F] (c d : F) :
    (Polynomial.C c + Polynomial.X * Polynomial.C d).natDegree ≤ 1 := by
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  simp only [Polynomial.natDegree_C, zero_le, sup_of_le_right]
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  simp [Polynomial.natDegree_X_le]

lemma coeff_linear_one {F : Type*} [CommRing F] (c d : F) :
    (Polynomial.C c + Polynomial.X * Polynomial.C d).coeff 1 = d := by
  simp

lemma natDegree_linear_pow_le {F : Type*} [CommRing F] (c d : F) (k : ℕ) :
    ((Polynomial.C c + Polynomial.X * Polynomial.C d) ^ k).natDegree ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h1 := natDegree_linear_le c d
    omega

lemma coeff_linear_pow_top {F : Type*} [CommRing F] (c d : F) (k : ℕ) :
    ((Polynomial.C c + Polynomial.X * Polynomial.C d) ^ k).coeff k = d ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul_of_natDegree_le (natDegree_linear_pow_le c d k) (natDegree_linear_le c d),
      ih, coeff_linear_one, pow_succ]

lemma natDegree_prod_linear_le {n : ℕ} {F : Type*} [CommRing F]
    (s : Finset (Fin n)) (a v : Fin n → F) (e : Fin n → ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i)).natDegree ≤
      ∑ i ∈ s, e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine le_trans Polynomial.natDegree_mul_le ?_
    exact add_le_add (natDegree_linear_pow_le (a i) (v i) (e i)) ih

lemma coeff_prod_linear_top {n : ℕ} {F : Type*} [CommRing F]
    (s : Finset (Fin n)) (a v : Fin n → F) (e : Fin n → ℕ) :
    (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i)).coeff
        (∑ i ∈ s, e i) =
      ∏ i ∈ s, (v i) ^ (e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    rw [coeff_mul_of_natDegree_le (natDegree_linear_pow_le (a i) (v i) (e i))
      (natDegree_prod_linear_le s a v e), coeff_linear_pow_top, ih]

lemma lineRestrict_monomial {n : ℕ} {F : Type*} [CommRing F]
    (e : Fin n →₀ ℕ) (c : F) (a v : Fin n → F) :
    lineRestrict (MvPolynomial.monomial e c) a v =
      Polynomial.C c *
        ∏ i : Fin n, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (v i)) ^ (e i) := by
  unfold lineRestrict
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Polynomial.smul_eq_C_mul,
    mul_one, Finsupp.prod_fintype]
  intro _
  simp

lemma natDegree_lineRestrict_monomial_le {n : ℕ} {F : Type*} [CommRing F]
    (e : Fin n →₀ ℕ) (c : F) (a v : Fin n → F) :
    (lineRestrict (MvPolynomial.monomial e c) a v).natDegree ≤ e.sum (fun _ k => k) := by
  rw [lineRestrict_monomial]
  refine le_trans (Polynomial.natDegree_C_mul_le c _) ?_
  have hsum : e.sum (fun _ k => k) = ∑ i : Fin n, e i := by
    rw [Finsupp.sum_fintype]
    intro _
    rfl
  rw [hsum]
  exact natDegree_prod_linear_le Finset.univ a v (fun i => e i)

lemma coeff_lineRestrict_monomial_top {n : ℕ} {F : Type*} [CommRing F]
    (e : Fin n →₀ ℕ) (c : F) (a v : Fin n → F) {d : ℕ}
    (hle : e.sum (fun _ k => k) ≤ d) :
    (lineRestrict (MvPolynomial.monomial e c) a v).coeff d =
      if e.degree = d then c * ∏ i : Fin n, (v i) ^ (e i) else 0 := by
  have hdeg_eq : e.degree = e.sum (fun _ k => k) := rfl
  split_ifs with heq
  · rw [lineRestrict_monomial, Polynomial.coeff_C_mul]
    have hsum : ∑ i : Fin n, e i = d := by
      rw [← heq, hdeg_eq, Finsupp.sum_fintype]
      intro _
      rfl
    rw [← hsum, coeff_prod_linear_top]
  · refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    exact lt_of_le_of_lt (natDegree_lineRestrict_monomial_le e c a v)
      (lt_of_le_of_ne hle (by rwa [← hdeg_eq]))

/-- Restricting a multivariate polynomial to a line does not increase its degree. -/
theorem natDegree_lineRestrict_le {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F) :
    (lineRestrict P a v).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  unfold lineRestrict
  rw [map_sum]
  refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
  refine Finset.sup_le ?_
  intro e he
  exact le_trans (natDegree_lineRestrict_monomial_le e (P.coeff e) a v)
    (MvPolynomial.le_totalDegree he)

/-- The degree-`d` coefficient of `P(a + T • v)` (for `P.totalDegree ≤ d`) equals
the evaluation of the degree-`d` homogeneous component of `P` at the direction `v`. -/
theorem coeff_lineRestrict_top {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F) {d : ℕ} (hd : P.totalDegree ≤ d) :
    (lineRestrict P a v).coeff d = MvPolynomial.eval v (P.homogeneousComponent d) := by
  have h1 :
      (lineRestrict P a v).coeff d =
        ∑ e ∈ P.support,
          if e.degree = d then P.coeff e * ∏ i : Fin n, (v i) ^ (e i) else 0 := by
    conv_lhs => rw [P.as_sum]
    unfold lineRestrict
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl ?_
    intro e he
    have hle : e.sum (fun _ k => k) ≤ d :=
      le_trans (MvPolynomial.le_totalDegree he) hd
    exact coeff_lineRestrict_monomial_top e (P.coeff e) a v hle
  rw [h1, MvPolynomial.eval_eq']
  rw [Finset.sum_subset (s₁ := (P.homogeneousComponent d).support) (s₂ := P.support)]
  · refine Finset.sum_congr rfl ?_
    intro e _
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with h
    · rfl
    · simp
  · intro e he
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at he
    split_ifs at he with h
    · exact MvPolynomial.mem_support_iff.mpr he
    · exact False.elim (he rfl)
  · intro e _ hnot
    simp only [MvPolynomial.mem_support_iff, not_not] at hnot
    rw [hnot, zero_mul]

/-- A univariate polynomial over a finite field `F` of degree strictly less than `|F|`
that vanishes on all of `F` must be zero. -/
theorem univariate_eq_zero_of_eval_eq_zero {F : Type*} [Field F] [Fintype F]
    (g : Polynomial F) (hdeg : g.natDegree < Fintype.card F)
    (hzero : ∀ t : F, g.eval t = 0) : g = 0 := by
  by_contra hne
  have hsub : (Finset.univ : Finset F).val ⊆ g.roots := by
    intro t _
    exact (Polynomial.mem_roots hne).mpr (hzero t)
  have hnodup : (Finset.univ : Finset F).val.Nodup := (Finset.univ : Finset F).nodup
  have hle1 : Fintype.card F ≤ g.roots.card := by
    have hcard := Multiset.card_le_card ((Multiset.le_iff_subset hnodup).mpr hsub)
    exact hcard
  have hle2 : g.roots.card ≤ g.natDegree := Polynomial.card_roots' g
  omega

/-- If `P` has total degree `< |F|` and vanishes on the entire line `{a + t • v | t ∈ F}`,
then its univariate restriction `g(T) = P(a + T • v)` is identically zero. -/
theorem lineRestrict_eq_zero_of_vanishes {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F)
    (hdeg : P.totalDegree < Fintype.card F)
    (hvan : ∀ t : F, MvPolynomial.eval (a + t • v) P = 0) :
    lineRestrict P a v = 0 := by
  refine univariate_eq_zero_of_eval_eq_zero (lineRestrict P a v) ?_ ?_
  · exact lt_of_le_of_lt (natDegree_lineRestrict_le P a v) hdeg
  · intro t
    rw [eval_lineRestrict]
    exact hvan t

/-- **Line-Vanishing Leading-Term Lemma:** If `P` has total degree `< |F|` and vanishes on
the line `{a + t • v | t ∈ F}`, then the top homogeneous part of `P` vanishes at `v`. -/
theorem eval_homogeneousComponent_eq_zero_of_line {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (P : MvPolynomial (Fin n) F) (a v : Fin n → F)
    (hdeg : P.totalDegree < Fintype.card F)
    (hvan : ∀ t : F, MvPolynomial.eval (a + t • v) P = 0) :
    MvPolynomial.eval v (P.homogeneousComponent P.totalDegree) = 0 := by
  rw [← coeff_lineRestrict_top P a v le_rfl,
    lineRestrict_eq_zero_of_vanishes P a v hdeg hvan, Polynomial.coeff_zero]

/-! ## Section 3: Multivariate Vanishing Lemma on `F^n` -/

lemma totalDegree_finSuccEquiv_coeff_le {n : ℕ} {F : Type*} [CommSemiring F]
    (Q : MvPolynomial (Fin (n + 1)) F) (k : ℕ) :
    ((MvPolynomial.finSuccEquiv F n Q).coeff k).totalDegree ≤ Q.totalDegree := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.finSuccEquiv_coeff_coeff] at hs
  have hmem : Finsupp.cons k s ∈ Q.support := MvPolynomial.mem_support_iff.mpr hs
  have hle : (Finsupp.cons k s).sum (fun _ m => m) ≤ Q.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hcons : s.sum (fun _ m => m) ≤ (Finsupp.cons k s).sum (fun _ m => m) := by
    rw [Finsupp.sum_fintype, Finsupp.sum_fintype, Fin.sum_univ_succ]
    · simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      omega
    · intro _; rfl
    · intro _; rfl
  exact le_trans hcons hle

/-- **Multivariate Vanishing Lemma:** A polynomial `Q ∈ F[X₁, ..., Xₙ]` of total degree
strictly less than `|F|` that vanishes on all of `F^n` must be identically zero. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero {F : Type*} [Field F] [Fintype F] :
    ∀ {n : ℕ} (Q : MvPolynomial (Fin n) F),
      Q.totalDegree < Fintype.card F →
      (∀ x : Fin n → F, MvPolynomial.eval x Q = 0) →
      Q = 0
  | 0, Q, _, hzero => by
    have h0 : MvPolynomial.eval Fin.elim0 Q = 0 := hzero Fin.elim0
    ext s
    have hs : s = 0 := Subsingleton.elim s 0
    subst hs
    have hcoeff0 : (0 : MvPolynomial (Fin 0) F).coeff 0 = 0 := rfl
    rw [hcoeff0, ← h0, MvPolynomial.eval_eq']
    rw [Finset.sum_subset (s₁ := Q.support) (s₂ := {0})]
    · rw [Finset.sum_singleton]
      simp
    · intro e _
      exact Finset.mem_singleton.mpr (Subsingleton.elim e 0)
    · intro e _ hnot
      simp only [MvPolynomial.mem_support_iff, not_not] at hnot
      rw [hnot, zero_mul]
  | n + 1, Q, hdeg, hzero => by
    let R : Polynomial (MvPolynomial (Fin n) F) := MvPolynomial.finSuccEquiv F n Q
    have hRzero : ∀ k : ℕ, R.coeff k = 0 := by
      intro k
      refine mvPolynomial_eq_zero_of_eval_eq_zero (R.coeff k) ?_ ?_
      · exact lt_of_le_of_lt (totalDegree_finSuccEquiv_coeff_le Q k) hdeg
      · intro y
        let Ry : Polynomial F := R.map (MvPolynomial.eval y)
        have hRy_zero : Ry = 0 := by
          refine univariate_eq_zero_of_eval_eq_zero Ry ?_ ?_
          · have h1 : Ry.natDegree ≤ R.natDegree := Polynomial.natDegree_map_le
            have h2 : R.natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
            have h3 : Q.degreeOf 0 ≤ Q.totalDegree := MvPolynomial.degreeOf_le_totalDegree Q 0
            omega
          · intro t
            have heval : Ry.eval t = MvPolynomial.eval (Fin.cons t y) Q := by
              simp only [Ry, R, Polynomial.eval_map, MvPolynomial.eval_eq_eval_mv_eval']
            rw [heval]
            exact hzero (Fin.cons t y)
        have hcoeff : Ry.coeff k = 0 := by rw [hRy_zero, Polynomial.coeff_zero]
        simpa [Ry] using hcoeff
    have hR : R = 0 := by
      ext k
      simp [hRzero k]
    exact (MvPolynomial.finSuccEquiv F n).injective (by simpa [R] using hR)

/-! ## Section 4: Dvir's 2009 Finite-Field Kakeya Theorem -/

/-- A subset `K ⊆ F^n` is a **Kakeya set** if it contains a full affine line
`{a + t • v | t ∈ F}` in every nonzero direction `v ∈ F^n \ {0}`. -/
def IsKakeyaSet {n : ℕ} {F : Type*} [Field F] (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ a : Fin n → F, ∀ t : F, a + t • v ∈ K

lemma homogeneousComponent_totalDegree_ne_zero {n : ℕ} {F : Type*} [Field F]
    {P : MvPolynomial (Fin n) F} (hP : P ≠ 0) :
    P.homogeneousComponent P.totalDegree ≠ 0 := by
  have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup P.support hsupp (fun e => e.sum (fun _ k => k))
  intro hzero
  have hcoeff : (P.homogeneousComponent P.totalDegree).coeff s = 0 := by
    rw [hzero]
    rfl
  have hdeg : s.degree = P.totalDegree := hmax.symm
  rw [MvPolynomial.coeff_homogeneousComponent] at hcoeff
  simp [hdeg] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hs hcoeff

lemma totalDegree_homogeneousComponent_le {n : ℕ} {F : Type*} [CommSemiring F]
    (P : MvPolynomial (Fin n) F) (d : ℕ) :
    (P.homogeneousComponent d).totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le ?_
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hs
  split_ifs at hs with h
  · exact le_of_eq h
  · exact False.elim (hs rfl)

lemma eval_zero_homogeneousComponent {n : ℕ} {F : Type*} [CommRing F]
    (P : MvPolynomial (Fin n) F) {d : ℕ} (hd : 0 < d) :
    MvPolynomial.eval (0 : Fin n → F) (P.homogeneousComponent d) = 0 := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_eq_zero ?_
  intro s hs
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hs
  split_ifs at hs with hdeg
  · have hex : ∃ i : Fin n, 0 < s i := by
      by_contra hall
      push Not at hall
      have hsum : s.degree = 0 := by
        change s.sum (fun _ k => k) = 0
        rw [Finsupp.sum_fintype]
        · exact Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_le_zero (hall i))
        · intro _; rfl
      omega
    obtain ⟨i, hi⟩ := hex
    have hprod : ∏ j : Fin n, ((0 : Fin n → F) j) ^ (s j) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [zero_pow (Nat.ne_of_gt hi)]
    rw [hprod, mul_zero]
  · exact False.elim (hs rfl)

lemma totalDegree_pos_of_vanishes_nonempty {n : ℕ} {F : Type*} [Field F]
    {P : MvPolynomial (Fin n) F} {K : Finset (Fin n → F)}
    (hP : P ≠ 0) (hK : K.Nonempty) (hvan : ∀ x ∈ K, MvPolynomial.eval x P = 0) :
    0 < P.totalDegree := by
  by_contra hle
  have hzero : P.totalDegree = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.mp hle)
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hzero
  obtain ⟨x, hx⟩ := hK
  have hval := hvan x hx
  rw [hzero, MvPolynomial.eval_C] at hval
  rw [hval, map_zero] at hzero
  exact hP hzero

/-- **Dvir's 2009 Finite-Field Kakeya Theorem (Binomial Form):**
Every Kakeya set `K ⊆ F^n` (`0 < n`) over a finite field `F` of size `q` satisfies
`C(q + n - 1, n) ≤ |K|`. -/
theorem dvir_kakeya_binomial_bound {n : ℕ} (hn : 0 < n)
    {F : Type*} [Field F] [Fintype F]
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    (Fintype.card F + n - 1).choose n ≤ K.card := by
  by_contra hlt
  push Not at hlt
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcard : K.card < (Fintype.card F - 1 + n).choose n := by
    have : Fintype.card F - 1 + n = Fintype.card F + n - 1 := by omega
    rw [this]
    exact hlt
  obtain ⟨P, hPne, hPdeg, hPvan⟩ := exists_nonzero_poly_vanishing_on K hcard
  have hKne : K.Nonempty := by
    let v0 : Fin n → F := Pi.single ⟨0, hn⟩ 1
    have hv0 : v0 ≠ 0 := by
      intro h
      have := congrFun h ⟨0, hn⟩
      simp [v0] at this
    obtain ⟨a, ha⟩ := hK v0 hv0
    exact ⟨a + (0 : F) • v0, ha 0⟩
  have hdeg_pos : 0 < P.totalDegree := totalDegree_pos_of_vanishes_nonempty hPne hKne hPvan
  have hdeg_lt : P.totalDegree < Fintype.card F := by omega
  let Q : MvPolynomial (Fin n) F := P.homogeneousComponent P.totalDegree
  have hQne : Q ≠ 0 := homogeneousComponent_totalDegree_ne_zero hPne
  have hQdeg : Q.totalDegree < Fintype.card F :=
    lt_of_le_of_lt (totalDegree_homogeneousComponent_le P P.totalDegree) hdeg_lt
  have hQvan : ∀ v : Fin n → F, MvPolynomial.eval v Q = 0 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      exact eval_zero_homogeneousComponent P hdeg_pos
    · obtain ⟨a, ha⟩ := hK v hv
      exact eval_homogeneousComponent_eq_zero_of_line P a v hdeg_lt (fun t => hPvan _ (ha t))
  exact hQne (mvPolynomial_eq_zero_of_eval_eq_zero Q hQdeg hQvan)

/-- Elementary falling-factorial inequality: `q^n ≤ n! * C(q + n - 1, n)` for `1 ≤ q`. -/
lemma pow_le_factorial_mul_choose (q n : ℕ) (hq : 1 ≤ q) :
    q ^ n ≤ n.factorial * (q + n - 1).choose n := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (q + (n + 1) - 1).descFactorial (n + 1) =
        (q + n) * (q + n - 1).descFactorial n := by
      have h1 : q + (n + 1) - 1 = (q + n - 1) + 1 := by omega
      rw [h1, Nat.succ_descFactorial_succ]
      congr 1
      omega
    rw [hstep, pow_succ, mul_comm (q ^ n) q]
    exact Nat.mul_le_mul (Nat.le_add_right q n) ih

/-- **Dvir's 2009 Finite-Field Kakeya Theorem (Explicit Factorial Form):**
Every Kakeya set `K ⊆ F^n` (`0 < n`) over a finite field `F` of size `q` satisfies
`q^n ≤ n! * |K|`. -/
theorem dvir_kakeya_factorial_bound {n : ℕ} (hn : 0 < n)
    {F : Type*} [Field F] [Fintype F]
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    (Fintype.card F) ^ n ≤ n.factorial * K.card := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  exact le_trans (pow_le_factorial_mul_choose (Fintype.card F) n hq)
    (Nat.mul_le_mul_left n.factorial (dvir_kakeya_binomial_bound hn hK))

/-- Real-valued form of Dvir's lower bound: `|F|^n / n! ≤ |K|`. -/
theorem dvir_kakeya_real_bound {n : ℕ} (hn : 0 < n)
    {F : Type*} [Field F] [Fintype F]
    {K : Finset (Fin n → F)} (hK : IsKakeyaSet K) :
    ((Fintype.card F : ℝ) ^ n) / (n.factorial : ℝ) ≤ (K.card : ℝ) := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfac]
  have hnat : ((Fintype.card F) ^ n : ℝ) ≤ (n.factorial * K.card : ℕ) := by
    exact_mod_cast dvir_kakeya_factorial_bound hn hK
  simpa [mul_comm] using hnat

end FiniteFieldKakeyaCore
