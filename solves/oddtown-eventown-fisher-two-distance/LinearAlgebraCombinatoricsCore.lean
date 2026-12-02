import Mathlib
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true
namespace LinearAlgebraCombinatoricsCore

open scoped BigOperators Matrix
open Module

/-! ## Incidence vectors and parity -/

/-- The incidence vector of a set, with coefficients in the chosen semiring. -/
private def incidence (R : Type*) [Semiring R] {n : ℕ} (A : Finset (Fin n)) :
    Fin n → R := fun i ↦ if i ∈ A then 1 else 0

/-- The dot product counts the elements that occur in both sets. -/
private theorem incidence_dot (R : Type*) [CommSemiring R] {n : ℕ} (A B : Finset (Fin n)) :
    incidence R A ⬝ᵥ incidence R B = ((A ∩ B).card : R) := by
  classical
  unfold dotProduct
  calc
    _ = ∑ i : Fin n, (if i ∈ A ∩ B then (1 : R) else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [incidence, ha, hb]
    _ = _ := by rw [Finset.sum_boole]; congr 2; ext i; simp

/-- Oddtown families (as `Finset`s of distinct subsets) have odd set sizes and even intersections
of distinct sets. -/
def IsOddtown {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ ℱ, Odd A.card) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even (A ∩ B).card)

/-- The mod-two incidence vectors of an Oddtown family have identity Gram matrix. -/
theorem oddtown_card_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) (h : IsOddtown ℱ) :
    ℱ.card ≤ n := by
  classical
  let v (A : ℱ) := incidence (ZMod 2) A.val
  have gram (A B : ℱ) : v A ⬝ᵥ v B = if A = B then 1 else 0 := by
    rw [show v A ⬝ᵥ v B = _ from incidence_dot _ A.val B.val]
    split_ifs with hab
    · subst B
      simpa using (h.1 A.val A.property).natCast_zmod_two
    · exact (h.2 _ A.property _ B.property (fun e ↦ hab (Subtype.ext e))).natCast_zmod_two
  have li : LinearIndependent (ZMod 2) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc B
    have eqn := congrArg (fun u ↦ u ⬝ᵥ v B) hc
    simpa [sum_dotProduct, smul_dotProduct, gram] using eqn
  simpa using li.fintype_card_le_finrank

/-- All singleton subsets of the ground set. -/
def oddtownSingletons (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.map ⟨singleton, Finset.singleton_injective⟩

/-- Distinct singletons are disjoint, and each singleton has odd size. -/
theorem oddtownSingletons_isOddtown (n : ℕ) : IsOddtown (oddtownSingletons n) := by
  constructor
  · intro A hA
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    simp
  · intro A hA B hB hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hB
    have hij : i ≠ j := fun e ↦ hne (e ▸ rfl)
    change Even (({i} : Finset _) ∩ {j}).card
    simp [Finset.singleton_inter_of_notMem, hij]

/-- The singleton construction attains the Oddtown bound. -/
theorem oddtownSingletons_card (n : ℕ) : (oddtownSingletons n).card = n := by
  simp [oddtownSingletons]

/-- Eventown families (as `Finset`s of distinct subsets; the empty set is permitted) have even set
sizes and even intersections of distinct sets. -/
def IsEventown {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ ℱ, Even A.card) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → Even (A ∩ B).card)

/-- An Eventown family on `n` points has at most `2 ^ (n / 2)` members (natural-number floor
division). Restricting the dot product to the incidence span gives a surjection onto its dual;
the span lies in the kernel, so rank-nullity bounds its dimension by `⌊n / 2⌋`. -/
theorem eventown_card_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) (h : IsEventown ℱ) :
    ℱ.card ≤ 2 ^ (n / 2) := by
  classical
  let v (A : ℱ) := incidence (ZMod 2) A.val
  let V := Submodule.span (ZMod 2) (Set.range v)
  let D := dotProductEquiv (ZMod 2) (Fin n)
  let T := V.dualRestrict.comp D.toLinearMap
  have gram (A B : ℱ) : v A ⬝ᵥ v B = 0 := by
    change incidence _ _ ⬝ᵥ incidence _ _ = _
    rw [incidence_dot]
    by_cases he : A.val = B.val
    · simpa [he] using (h.1 B.val B.property).natCast_zmod_two
    · exact (h.2 _ A.property _ B.property he).natCast_zmod_two
  have orth : V ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, rfl⟩
    apply LinearMap.ext
    intro w
    change D (v A) w.val = 0
    have incl : V ≤ LinearMap.ker (D (v A)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨B, rfl⟩
      exact gram A B
    exact incl w.property
  have onto : Function.Surjective T := (Subspace.dualRestrict_surjective (W := V)).comp D.surjective
  have rank := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Subspace.dual_finrank_eq] at rank
  have hk := Submodule.finrank_mono orth
  have dim : 2 * finrank (ZMod 2) V ≤ n := by
    simpa using (show 2 * finrank (ZMod 2) V ≤ finrank (ZMod 2) (Fin n → ZMod 2) by omega)
  let enc (A : ℱ) : V := ⟨v A, Submodule.subset_span ⟨A, rfl⟩⟩
  have inj : Function.Injective enc := by
    intro A B he
    apply Subtype.ext
    ext i
    have hi := congrFun (congrArg Subtype.val he) i
    change incidence (ZMod 2) A.val i = incidence (ZMod 2) B.val i at hi
    by_cases ha : i ∈ A.val <;> by_cases hb : i ∈ B.val <;> simp_all [incidence]
  let _ := Fintype.ofFinite V
  calc
    ℱ.card = Fintype.card ℱ := (Fintype.card_coe _).symm
    _ ≤ Fintype.card V := Fintype.card_le_of_injective enc inj
    _ = 2 ^ finrank (ZMod 2) V := by rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

/-- Coordinate `(k,t)` selects point `t` in the consecutive pair starting at `2*k`. -/
private def pairPoint (n : ℕ) : Fin (n / 2) × Fin 2 ↪ Fin n where
  toFun p := ⟨2 * p.1.val + p.2.val, by have := p.1.isLt; have := p.2.isLt; omega⟩
  inj' := by
    intro p q he
    have eqn := congrArg Fin.val he
    change 2 * p.1.val + p.2.val = 2 * q.1.val + q.2.val at eqn
    have := p.2.isLt
    have := q.2.isLt
    apply Prod.ext <;> apply Fin.ext <;> omega

/-- Select both points of each chosen pair. The point with second coordinate zero
recovers the choice of pairs. -/
private def pairUnion (n : ℕ) : Finset (Fin (n / 2)) ↪ Finset (Fin n) where
  toFun S := (S ×ˢ (Finset.univ : Finset (Fin 2))).map (pairPoint n)
  inj' := by
    intro S T he
    have eqn := Finset.map_injective (pairPoint n) he
    ext k
    simpa using (Finset.ext_iff.mp eqn (k, (0 : Fin 2)))

/-- All unions of the disjoint pairs `{2*k, 2*k+1}`. -/
def eventownPairsFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.map (pairUnion n)

/-- Every intersection in the pair construction is again a union of complete pairs. -/
theorem eventownPairsFamily_isEventown (n : ℕ) : IsEventown (eventownPairsFamily n) := by
  have size (S : Finset (Fin (n / 2))) : Even ((pairUnion n) S).card := by
    change Even ((S ×ˢ (Finset.univ : Finset (Fin 2))).map _).card
    simp [parity_simps]
  constructor
  · intro A hA
    obtain ⟨S, _, rfl⟩ := Finset.mem_map.mp hA
    exact size S
  · intro A hA B hB _
    obtain ⟨S, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨T, _, rfl⟩ := Finset.mem_map.mp hB
    have same : pairUnion n (S ∩ T) = pairUnion n S ∩ pairUnion n T := by
      change ((S ∩ T) ×ˢ (Finset.univ : Finset (Fin 2))).map _ = _
      rw [Finset.inter_product, Finset.map_inter]
      rfl
    exact same ▸ size (S ∩ T)

/-- Independent choices of the pairs attain the Eventown bound for every `n`. -/
theorem eventownPairsFamily_card (n : ℕ) : (eventownPairsFamily n).card = 2 ^ (n / 2) := by
  simp [eventownPairsFamily]

/-! ## Non-uniform Fisher inequality -/

/-- Distinct members intersect in exactly `lam` points, and every member has more than `lam`
points. -/
def IsLambdaIntersecting {n : ℕ} (lam : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ ℱ, lam < A.card) ∧ (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ≠ B → (A ∩ B).card = lam)

/-- Non-uniform Fisher inequality: a `lam`-intersecting family on `n` points has at most `n`
members. The hypothesis `1 ≤ lam` matches the classical Majumdar/Fisher statement (the Gram-form
proof also holds for `lam = 0`). The Gram form is the sum of a positive diagonal form and a
nonnegative square, so the real incidence vectors are linearly independent. -/
theorem nonuniform_fisher_card_le {n lam : ℕ} (hlam : 1 ≤ lam)
    (ℱ : Finset (Finset (Fin n))) (h : IsLambdaIntersecting lam ℱ) : ℱ.card ≤ n := by
  classical
  let v (A : ℱ) := incidence ℝ A.val
  let δ (A : ℱ) := (A.val.card : ℝ) - lam
  have pos (A : ℱ) : 0 < δ A := sub_pos.mpr (by exact_mod_cast h.1 _ A.property)
  have gram (A B : ℱ) : v A ⬝ᵥ v B = (if B = A then δ A else 0) + lam := by
    change incidence ℝ _ ⬝ᵥ incidence ℝ _ = _
    rw [incidence_dot]
    split_ifs with he
    · subst B
      simp [δ]
    · rw [h.2 _ A.property _ B.property (fun e ↦ he (Subtype.ext e.symm)), zero_add]
  have li : LinearIndependent ℝ v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc A
    let u := ∑ B, c B • v B
    have row (B : ℱ) : v B ⬝ᵥ u = c B * δ B + (∑ C, c C) * lam := by
      simp [u, dotProduct_sum, dotProduct_smul, gram, mul_add, Finset.sum_add_distrib,
        Finset.sum_mul]
    have energy : (∑ i, u i ^ 2) = (∑ B, c B ^ 2 * δ B) + lam * (∑ B, c B) ^ 2 := by
      calc
        _ = u ⬝ᵥ u := by simp only [dotProduct, pow_two]
        _ = ∑ B, c B * (v B ⬝ᵥ u) := sum_dotProduct _ _ _ |>.trans (by simp [smul_dotProduct])
        _ = ∑ B, (c B ^ 2 * δ B + c B * ((∑ C, c C) * lam)) := by
          apply Finset.sum_congr rfl
          intro B _
          rw [row]
          ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
    have hu : u = 0 := hc
    simp only [hu, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero] at energy
    have hlam_nonneg : (0 : ℝ) ≤ lam := by exact_mod_cast (Nat.zero_le 1).trans hlam
    have nonneg (B : ℱ) : 0 ≤ c B ^ 2 * δ B := mul_nonneg (sq_nonneg _) (pos B).le
    have hz : ∑ B, c B ^ 2 * δ B = 0 := by
      have := Finset.sum_nonneg (s := Finset.univ) (fun B _ ↦ nonneg B)
      nlinarith [mul_nonneg hlam_nonneg (sq_nonneg (∑ B, c B))]
    have hA : c A ^ 2 * δ A = 0 :=
      congrFun ((Fintype.sum_eq_zero_iff_of_nonneg nonneg).mp hz) A
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
      ((mul_eq_zero.mp hA).resolve_right (pos A).ne')
  simpa using li.fintype_card_le_finrank

/-! ## The polynomial bound for two-distance sets -/

/-- Every distance between distinct points belongs to the given pair of values. -/
def IsTwoDistanceSet {d : ℕ} (a b : ℝ) (X : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = a ∨ dist x y = b

private abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The squared radius in standard coordinates. -/
private def radiusSq {d : ℕ} (y : Point d) : ℝ := ∑ i, y i ^ 2

/-- One coordinate function for each axis. -/
private def coord {d : ℕ} (i : Fin d) (y : Point d) : ℝ := y i

/-- Unordered pairs, including repetitions, index the distinct quadratic monomials. -/
private abbrev GenIndex (d : ℕ) := Unit ⊕ Fin d ⊕ Sym2 (Fin d) ⊕ Fin d ⊕ Unit

/-- Generators of degrees zero through four for the distance polynomials. -/
private def basisFuncs (d : ℕ) : GenIndex d → Point d → ℝ
  | .inl _ => 1
  | .inr (.inl i) => coord i
  | .inr (.inr (.inl p)) =>
    Sym2.lift ⟨fun i j ↦ coord i * coord j, fun i j ↦ mul_comm (coord i) (coord j)⟩ p
  | .inr (.inr (.inr (.inl i))) => radiusSq * coord i
  | .inr (.inr (.inr (.inr _))) => radiusSq ^ 2

/-- Counting the five classes of generators gives the desired dimension bound. -/
private theorem card_genIndex (d : ℕ) :
    Fintype.card (GenIndex d) = (d + 1) * (d + 4) / 2 := by
  simp only [GenIndex, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Sym2.card,
    Nat.choose_two_right, Nat.add_sub_cancel]
  rw [show (d + 1) * (d + 4) = (d + 1) * d + 2 * (2 * d + 2) by ring]
  omega

/-- The polynomial centered at `x` vanishes on the two allowed distance spheres. -/
private noncomputable def distancePoly {d : ℕ} (a b : ℝ) (x y : Point d) : ℝ :=
  (dist y x ^ 2 - a ^ 2) * (dist y x ^ 2 - b ^ 2)

/-- Expanding the squared distance into radial, linear, and constant parts. -/
private theorem dist_sq_expand {d : ℕ} (x y : Point d) :
    dist y x ^ 2 = radiusSq y - 2 * (∑ i, x i * y i) + radiusSq x := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs, radiusSq, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The only cubic terms in the expansion are the squared radius times a coordinate.
Its only quartic term is the squared radius squared. -/
private theorem distancePoly_mem {d : ℕ} (a b : ℝ) (x : Point d) :
    distancePoly a b x ∈ Submodule.span ℝ (Set.range (basisFuncs d)) := by
  classical
  let P := Submodule.span ℝ (Set.range (basisFuncs d))
  have gen (k : GenIndex d) : basisFuncs d k ∈ P := Submodule.subset_span ⟨k, rfl⟩
  have quad (i j : Fin d) : coord i * coord j ∈ P :=
    gen (.inr (.inr (.inl s(i, j))))
  let Q : Point d → ℝ := radiusSq
  let L : Point d → ℝ := ∑ i, x i • coord i
  let s := radiusSq x
  have hQ : Q ∈ P := by
    have eqn : Q = ∑ i : Fin d, coord i * coord i := by
      ext y
      simp [Q, radiusSq, coord, Finset.sum_apply, pow_two]
    rw [eqn]
    exact P.sum_mem fun i _ ↦ quad i i
  have hL : L ∈ P := P.sum_mem fun i _ ↦ P.smul_mem _ (gen (.inr (.inl i)))
  have hQL : Q * L ∈ P := by
    change Q * (∑ i, x i • coord i) ∈ P
    rw [Finset.mul_sum]
    apply P.sum_mem
    intro i _
    rw [mul_smul_comm]
    exact P.smul_mem _ (gen (.inr (.inr (.inr (.inl i)))))
  have hLL : L ^ 2 ∈ P := by
    simp only [pow_two, L, Fintype.sum_mul_sum]
    apply P.sum_mem
    intro i _
    apply P.sum_mem
    intro j _
    rw [smul_mul_assoc, mul_smul_comm]
    exact P.smul_mem _ (P.smul_mem _ (quad i j))
  have hQQ : Q ^ 2 ∈ P := gen (.inr (.inr (.inr (.inr ()))))
  have hOne : (1 : Point d → ℝ) ∈ P := gen (.inl ())
  have expansion : distancePoly a b x =
      Q ^ 2 + (-4 : ℝ) • (Q * L) + (2 * s - a ^ 2 - b ^ 2) • Q + (4 : ℝ) • L ^ 2
        + (2 * a ^ 2 + 2 * b ^ 2 - 4 * s) • L + ((s - a ^ 2) * (s - b ^ 2)) • 1 := by
    ext y
    simp [distancePoly, dist_sq_expand, Q, L, s, coord, Finset.sum_apply]
    ring
  rw [expansion]
  exact P.add_mem (P.add_mem (P.add_mem (P.add_mem (P.add_mem hQQ (P.smul_mem _ hQL))
    (P.smul_mem _ hQ)) (P.smul_mem _ hLL)) (P.smul_mem _ hL)) (P.smul_mem _ hOne)

/-- Evaluation at each center isolates its coefficient in a linear relation. -/
private theorem distancePoly_independent {d : ℕ} {a b : ℝ} (X : Finset (Point d))
    (h : IsTwoDistanceSet a b X) (ha : a ≠ 0) (hb : b ≠ 0) :
    LinearIndependent ℝ (fun x : X ↦ distancePoly a b x.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc y
  have eval (x : X) :
      distancePoly a b x.val y.val = if x = y then a ^ 2 * b ^ 2 else 0 := by
    split_ifs with he
    · subst x
      simp [distancePoly]
    · have ne : y.val ≠ x.val := fun e ↦ he (Subtype.ext e.symm)
      rcases h _ y.property _ x.property ne with eqn | eqn <;> simp [distancePoly, eqn]
  have eqn := congrFun hc y.val
  simpa [Finset.sum_apply, eval, ha, hb] using eqn

/-- A two-distance set in `d`-dimensional real Euclidean space has at most `(d + 1) * (d + 4) / 2`
points, bounded by the number of generators needed for its independent distance polynomials. -/
theorem two_distance_set_card_le {d : ℕ} {a b : ℝ} (X : Finset (EuclideanSpace ℝ (Fin d)))
    (h : IsTwoDistanceSet a b X) : X.card ≤ (d + 1) * (d + 4) / 2 := by
  classical
  by_cases hz : a = 0 ∧ b = 0
  · have small : X.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra ne
      rcases h x hx y hy ne with hd | hd <;> simp_all
    have : 4 ≤ (d + 1) * (d + 4) := by nlinarith
    omega
  -- Replacing a zero distance by one preserves every off-diagonal vanishing condition.
  let nz (r : ℝ) := if r = 0 then 1 else r
  have nz_ne (r : ℝ) : nz r ≠ 0 := by by_cases hr : r = 0 <;> simp [nz, hr]
  have hn : IsTwoDistanceSet (nz a) (nz b) X := by
    intro x hx y hy ne
    have hd := dist_ne_zero.mpr ne
    rcases h x hx y hy ne with he | he
    · exact Or.inl (by simp [nz, ← he, hd])
    · exact Or.inr (by simp [nz, ← he, hd])
  let P := Submodule.span ℝ (Set.range (basisFuncs d))
  let f (x : X) : P := ⟨_, distancePoly_mem (nz a) (nz b) x.val⟩
  have independent : LinearIndependent ℝ f :=
    LinearIndependent.of_comp P.subtype (distancePoly_independent X hn (nz_ne a) (nz_ne b))
  let _ : FiniteDimensional ℝ P :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range (basisFuncs d))
  calc
    X.card = Fintype.card X := (Fintype.card_coe _).symm
    _ ≤ finrank ℝ P := independent.fintype_card_le_finrank
    _ ≤ (Set.range (basisFuncs d)).toFinset.card := finrank_span_le_card _
    _ ≤ Fintype.card (GenIndex d) := by
      rw [Set.toFinset_card]
      exact Fintype.card_range_le _
    _ = _ := card_genIndex d

end LinearAlgebraCombinatoricsCore
