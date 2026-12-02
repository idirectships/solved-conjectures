import Mathlib

/-!
# Radon, Carathéodory, Helly, centerpoint, and simplex sharpness in `ℝ^d`

Self-contained Lean 4 proofs for finite configurations in `Fin d → ℝ`:
Radon's theorem (1921), Carathéodory's theorem, Helly's theorem (1923),
Rado's discrete centerpoint theorem (1946, for finite sets of distinct points),
and sharpness of the Radon/Helly threshold `d + 1` via the standard `d`-simplex.
-/

noncomputable section

namespace ConvexGeometryTrioCore

open scoped BigOperators
open Finset Set

/-- Radon's partition, with every index assigned to exactly one side. -/
theorem radon_theorem {d : ℕ} (x : Fin (d + 2) → (Fin d → ℝ)) :
    ∃ I J : Finset (Fin (d + 2)), I.Nonempty ∧ J.Nonempty ∧ Disjoint I J ∧
      I ∪ J = Finset.univ ∧ ∃ p : Fin d → ℝ,
        p ∈ convexHull ℝ (x '' (I : Set (Fin (d + 2)))) ∧
        p ∈ convexHull ℝ (x '' (J : Set (Fin (d + 2)))) := by
  classical
  let lift (i : Fin (d + 2)) : Fin (d + 1) → ℝ := Fin.snoc (x i) 1
  have hdep : ¬ LinearIndependent ℝ lift := by
    intro h
    have hc := h.fintype_card_le_finrank
    simp at hc
  obtain ⟨w, hw, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have mass : ∑ i, w i = 0 := by
    simpa [lift, Finset.sum_apply] using congrFun hw (Fin.last d)
  have moment : ∑ i, w i • x i = 0 := by
    funext j
    simpa [lift, Finset.sum_apply] using congrFun hw j.castSucc
  -- Zero coefficients can go on the nonnegative side without changing its center of mass.
  let I := Finset.univ.filter fun i => w i < 0
  let J := Finset.univ.filter fun i => ¬ w i < 0
  have splitMass : ∑ i ∈ I, w i + ∑ i ∈ J, w i = 0 :=
    (sum_filter_add_sum_filter_not _ _ _).trans mass
  have splitMoment : ∑ i ∈ I, w i • x i + ∑ i ∈ J, w i • x i = 0 :=
    (sum_filter_add_sum_filter_not _ _ _).trans moment
  obtain ⟨j, _, hj⟩ := exists_pos_of_sum_zero_of_exists_nonzero w mass ⟨k, mem_univ _, hk⟩
  have hjJ : j ∈ J := mem_filter.mpr ⟨mem_univ _, hj.le.not_gt⟩
  have pos : 0 < ∑ i ∈ J, w i :=
    sum_pos' (fun i hi => le_of_not_gt (mem_filter.mp hi).2) ⟨j, hjJ, hj⟩
  have neg : ∑ i ∈ I, w i < 0 := by linarith only [splitMass, pos]
  have hiI : I.Nonempty := by
    by_contra! he
    simp [he] at neg
  refine ⟨I, J, hiI, ⟨j, hjJ⟩, ?_, ?_, J.centerMass w x, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_filter.mp hi).2
  · ext i
    simp [I, J, lt_or_ge]
  · rw [← centerMass_of_sum_add_sum_eq_zero splitMass splitMoment]
    exact centerMass_mem_convexHull_of_nonpos _ (fun _ hi => (mem_filter.mp hi).2.le)
      neg (fun _ hi => Set.mem_image_of_mem x hi)
  · exact centerMass_mem_convexHull _ (fun _ hi => le_of_not_gt (mem_filter.mp hi).2)
      pos (fun _ hi => Set.mem_image_of_mem x hi)

/-- Cancel a zero-mass, zero-moment relation up to the first vanishing weight. -/
private theorem erase_weight {d : ℕ} {t : Finset (Fin d → ℝ)} {w : (Fin d → ℝ) → ℝ}
    (hcard : d + 1 < t.card) (hw : ∀ y ∈ t, 0 ≤ w y) (hm : ∑ y ∈ t, w y = 1) :
    ∃ z ∈ t, ∃ v : (Fin d → ℝ) → ℝ,
      (∀ y ∈ t.erase z, 0 ≤ v y) ∧ ∑ y ∈ t.erase z, v y = 1 ∧
      ∑ y ∈ t.erase z, v y • y = ∑ y ∈ t, w y • y := by
  classical
  have hdep : ¬ AffineIndependent ℝ ((↑) : t → (Fin d → ℝ)) := by
    intro h
    apply hcard.not_ge
    simpa using h.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  obtain ⟨a, ha, ha₀, hne⟩ := exists_nontrivial_relation_sum_zero_of_not_affine_ind hdep
  obtain ⟨y, hyt, hy⟩ := exists_pos_of_sum_zero_of_exists_nonzero a ha₀ hne
  let pos := t.filter fun z => 0 < a z
  obtain ⟨z, hz, hmin⟩ := pos.exists_min_image (fun z => w z / a z)
    ⟨y, mem_filter.mpr ⟨hyt, hy⟩⟩
  obtain ⟨hzt, haz⟩ := mem_filter.mp hz
  let α := w z / a z
  let v (y : Fin d → ℝ) := w y - α * a y
  have hα : 0 ≤ α := div_nonneg (hw z hzt) haz.le
  have hvz : v z = 0 := by simp [v, α, haz.ne']
  refine ⟨z, hzt, v, ?_, ?_, ?_⟩
  · intro u hu
    have hut := mem_of_mem_erase hu
    apply sub_nonneg.mpr
    by_cases hau : 0 < a u
    · exact (le_div_iff₀ hau).mp (hmin u (mem_filter.mpr ⟨hut, hau⟩))
    · exact (mul_nonpos_of_nonneg_of_nonpos hα (le_of_not_gt hau)).trans (hw u hut)
  · rw [sum_erase t hvz]
    simp [v, sum_sub_distrib, ← mul_sum, hm, ha₀]
  · rw [sum_erase (f := fun y => v y • y) t (show v z • z = 0 by rw [hvz, zero_smul])]
    simp only [v, sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, ha, smul_zero, sub_zero]

/-- Carathéodory's theorem with explicit normalized weights on at most `d + 1` points. -/
theorem caratheodory_theorem {d : ℕ} {S : Set (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ S) :
    ∃ (t : Finset (Fin d → ℝ)) (w : (Fin d → ℝ) → ℝ),
      (↑t : Set (Fin d → ℝ)) ⊆ S ∧ t.card ≤ d + 1 ∧
      (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ ∑ y ∈ t, w y • y = p := by
  classical
  rw [convexHull_eq_union_convexHull_finite_subsets] at hp
  obtain ⟨t, ht, hp⟩ : ∃ t : Finset (Fin d → ℝ), ↑t ⊆ S ∧ p ∈ convexHull ℝ (t : Set _) := by
    simpa only [Set.mem_iUnion, exists_prop] using hp
  rw [Finset.convexHull_eq] at hp
  obtain ⟨w, hw, hm, hbar⟩ := hp
  have hv : ∑ y ∈ t, w y • y = p := by
    simpa only [centerMass_eq_of_sum_1 _ _ hm, id_eq] using hbar
  clear hbar
  induction hn : t.card using Nat.strong_induction_on generalizing t w with
  | h n ih =>
    by_cases hc : t.card ≤ d + 1
    · exact ⟨t, w, ht, hc, hw, hm, hv⟩
    obtain ⟨z, hz, v, hv₀, hv₁, hv₂⟩ := erase_weight (lt_of_not_ge hc) hw hm
    exact ih _ (by simpa only [hn] using card_erase_lt_of_mem hz) (t.erase z)
      (fun _ hu => ht (mem_of_mem_erase hu)) v hv₀ hv₁ (hv₂.trans hv) rfl

/-- The support form of Carathéodory's theorem. -/
theorem caratheodory_convexHull {d : ℕ} {S : Set (Fin d → ℝ)} {p : Fin d → ℝ}
    (hp : p ∈ convexHull ℝ S) :
    ∃ t : Finset (Fin d → ℝ), (↑t : Set (Fin d → ℝ)) ⊆ S ∧ t.card ≤ d + 1 ∧
      p ∈ convexHull ℝ (t : Set (Fin d → ℝ)) := by
  obtain ⟨t, w, ht, hc, hw, hm, hv⟩ := caratheodory_theorem hp
  refine ⟨t, ht, hc, ?_⟩
  rw [Finset.convexHull_eq]
  exact ⟨w, hw, hm, (centerMass_eq_of_sum_1 _ id hm).trans hv⟩

/-- Finite Helly's theorem (1923) for a finite family of at least `d + 1` convex sets
in `ℝ^d`, proved by deleting one set at a time and applying Radon's theorem. -/
theorem helly_theorem_finset {d : ℕ} {ι : Type*} [DecidableEq ι]
    (C : ι → Set (Fin d → ℝ)) (s : Finset ι) (hs : d + 1 ≤ s.card)
    (hconv : ∀ i ∈ s, Convex ℝ (C i))
    (hsub : ∀ t ⊆ s, t.card = d + 1 → (⋂ i ∈ t, C i).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases heq : s.card = d + 1
    · exact hsub s (by rfl) heq
    obtain ⟨u, hus, hu⟩ := s.exists_subset_card_eq (n := d + 2) (by omega)
    let e : Fin (d + 2) ≃ u := (Finset.equivFinOfCardEq hu).symm
    have deleted (j : Fin (d + 2)) : (⋂ k ∈ s.erase (e j).val, C k).Nonempty := by
      have hj := hus (e j).property
      have hsize := card_erase_of_mem hj
      apply ih (s.erase (e j).val).card (by omega) _ (by omega)
      · exact fun k hk => hconv k (mem_of_mem_erase hk)
      · exact fun t ht => hsub t (ht.trans (erase_subset _ _))
      · rfl
    choose x hx using deleted
    obtain ⟨I, J, _, _, hdisj, _, p, hpI, hpJ⟩ := radon_theorem x
    refine ⟨p, Set.mem_iInter₂.mpr fun k hk => ?_⟩
    -- For each k, at least one side uses only points constructed with k still present.
    have side (T : Finset (Fin (d + 2))) (hT : ∀ j ∈ T, k ≠ (e j).val) :
        convexHull ℝ (x '' (T : Set _)) ⊆ C k := by
      apply convexHull_min _ (hconv k hk)
      rintro _ ⟨j, hj, rfl⟩
      exact Set.mem_iInter₂.mp (hx j) k (mem_erase.mpr ⟨hT j hj, hk⟩)
    by_cases h : ∃ i ∈ I, k = (e i).val
    · obtain ⟨i, hi, rfl⟩ := h
      apply side J _ hpJ
      intro j hj he
      have hij := e.injective (Subtype.ext he)
      exact (Finset.disjoint_left.mp hdisj hi) (hij ▸ hj)
    · exact side I (fun j hj he => h ⟨j, hj, he⟩) hpI

/-- Helly's theorem for a family indexed by `Fin n`. -/
theorem helly_theorem {d n : ℕ} (hn : d + 1 ≤ n) (C : Fin n → Set (Fin d → ℝ))
    (hconv : ∀ i, Convex ℝ (C i))
    (hsub : ∀ t : Finset (Fin n), t.card = d + 1 → (⋂ i ∈ t, C i).Nonempty) :
    (⋂ i : Fin n, C i).Nonempty := by
  simpa using helly_theorem_finset C univ (by simpa using hn)
    (fun i _ => hconv i) (fun t _ => hsub t)

/-- Complementary forms of the strict size threshold. -/
private theorem large_iff_small {d n k m : ℕ} (hsum : k + m = n) :
    d * n < (d + 1) * k ↔ (d + 1) * m < n := by
  subst n
  simp only [Nat.mul_add, Nat.add_mul, one_mul]
  omega

/-- At most `d + 1` small complements cannot cover the point set. -/
private theorem common_point {d : ℕ} {P : Finset (Fin d → ℝ)} (hP : P.Nonempty)
    (T : Finset (Finset (Fin d → ℝ))) (ht : T.card ≤ d + 1)
    (hsmall : ∀ A ∈ T, (d + 1) * (P \ A).card < P.card) :
    ∃ x ∈ P, ∀ A ∈ T, x ∈ A := by
  classical
  obtain rfl | hT := T.eq_empty_or_nonempty
  · obtain ⟨x, hx⟩ := hP
    exact ⟨x, hx, by simp⟩
  let U := T.biUnion fun A => P \ A
  have hU : (d + 1) * U.card < (d + 1) * P.card := calc
    (d + 1) * U.card ≤ (d + 1) * ∑ A ∈ T, (P \ A).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ A ∈ T, (d + 1) * (P \ A).card := mul_sum ..
    _ < ∑ _A ∈ T, P.card := sum_lt_sum_of_nonempty hT hsmall
    _ = T.card * P.card := by simp
    _ ≤ (d + 1) * P.card := Nat.mul_le_mul_right _ ht
  obtain ⟨x, hx, hxU⟩ := exists_mem_notMem_of_card_lt_card (Nat.lt_of_mul_lt_mul_left hU)
  refine ⟨x, hx, fun A hA => ?_⟩
  by_contra h
  exact hxU (mem_biUnion.mpr ⟨A, hA, mem_sdiff.mpr ⟨hx, h⟩⟩)

/-- Rado's discrete centerpoint theorem (1946) for a finite point set `P` in `ℝ^d`:
every closed half-space containing `c` holds at least `|P| / (d + 1)` points of `P`,
stated in multiplication form without rounding or division. -/
theorem centerpoint_theorem {d : ℕ} (P : Finset (Fin d → ℝ)) (hP : P.Nonempty) :
    ∃ c : Fin d → ℝ, ∀ (a : Fin d → ℝ) (b : ℝ),
      (∑ j : Fin d, a j * c j ≤ b) →
      P.card ≤ (d + 1) * (P.filter (fun x => ∑ j : Fin d, a j * x j ≤ b)).card := by
  classical
  let F := P.powerset.filter fun A => d * P.card < (d + 1) * A.card
  let C (A : Finset (Fin d → ℝ)) := convexHull ℝ (A : Set (Fin d → ℝ))
  have small (T : Finset _) (hTF : T ⊆ F) (ht : T.card ≤ d + 1) :
      (⋂ A ∈ T, C A).Nonempty := by
    obtain ⟨x, _, hx⟩ := common_point hP T ht fun A hA => by
      obtain ⟨hAP, hlarge⟩ := mem_filter.mp (hTF hA)
      have hc := card_sdiff_add_card_eq_card (mem_powerset.mp hAP)
      exact (large_iff_small ((Nat.add_comm _ _).trans hc)).mp hlarge
    exact ⟨x, Set.mem_iInter₂.mpr fun A hA => subset_convexHull ℝ _ (hx A hA)⟩
  have hinter : (⋂ A ∈ F, C A).Nonempty := by
    by_cases hsize : d + 1 ≤ F.card
    · exact helly_theorem_finset C F hsize (fun _ _ => convex_convexHull ..)
        (fun T hT ht => small T hT ht.le)
    · exact small F (by rfl) (le_of_not_ge hsize)
  obtain ⟨c, hc⟩ := hinter
  refine ⟨c, fun a b hcb => ?_⟩
  -- If H contains too few points, its complement belongs to F and lies strictly beyond H.
  let H := P.filter fun x => ∑ j, a j * x j ≤ b
  change P.card ≤ (d + 1) * H.card
  by_contra! hfew
  have hHP : H ⊆ P := filter_subset _ _
  have hF : P \ H ∈ F := mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,
    (large_iff_small (card_sdiff_add_card_eq_card hHP)).mpr hfew⟩
  have hopen : Convex ℝ {x : Fin d → ℝ | b < dotProduct a x} :=
    convex_halfSpace_gt ⟨dotProduct_add a, fun r x => dotProduct_smul r a x⟩ b
  have hside : C (P \ H) ⊆ {x | b < dotProduct a x} := by
    apply convexHull_min _ hopen
    intro x hx
    obtain ⟨hxP, hxH⟩ := mem_sdiff.mp hx
    exact lt_of_not_ge fun h => hxH (mem_filter.mpr ⟨hxP, h⟩)
  exact (hside (Set.mem_iInter₂.mp hc _ hF)).not_ge hcb

/-- Vertex zero is the origin. The successor vertices are the coordinate unit vectors. -/
def simplexVertex (d : ℕ) : Fin (d + 1) → (Fin d → ℝ) :=
  Fin.cons 0 (fun j => Pi.single j 1)

/-- Affine coordinates relative to the origin and the coordinate unit vectors. -/
def simplexBary (d : ℕ) (p : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  Fin.cons (1 - ∑ j, p j) p

private theorem bary_sum {d : ℕ} (p : Fin d → ℝ) : ∑ i, simplexBary d p i = 1 := by
  simp [simplexBary, Fin.sum_univ_succ]

private theorem bary_vertex_of_ne {d : ℕ} {i j : Fin (d + 1)} (hne : i ≠ j) :
    simplexBary d (simplexVertex d j) i = 0 := by
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp_all [simplexVertex, simplexBary, Pi.single_apply]

private theorem bary_zero_convex (d : ℕ) (i : Fin (d + 1)) :
    Convex ℝ {p | simplexBary d p i = 0} := by
  intro x hx y hy a b _ _ hab
  cases i using Fin.cases with
  | zero =>
    simp only [Set.mem_ofPred_eq, simplexBary, Fin.cons_zero] at hx hy ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
    rw [show ∑ j, x j = 1 by linarith, show ∑ j, y j = 1 by linarith]
    simp [hab]
  | succ j =>
    simp only [Set.mem_ofPred_eq, simplexBary, Fin.cons_succ] at hx hy ⊢
    simp [Pi.add_apply, Pi.smul_apply, hx, hy]

/-- On a face, every coordinate belonging to an omitted vertex vanishes. -/
private theorem bary_zero_on_face {d : ℕ} {T : Set (Fin (d + 1))} {i : Fin (d + 1)}
    (hi : i ∉ T) {p : Fin d → ℝ} (hp : p ∈ convexHull ℝ (simplexVertex d '' T)) :
    simplexBary d p i = 0 := by
  apply convexHull_min (t := {p | simplexBary d p i = 0}) _ (bary_zero_convex d i) hp
  rintro _ ⟨j, hj, rfl⟩
  exact bary_vertex_of_ne (fun he => hi (he ▸ hj))

private theorem bary_not_all_zero {d : ℕ} (p : Fin d → ℝ) :
    ¬ ∀ i, simplexBary d p i = 0 := by
  intro hz
  simpa [hz] using bary_sum p

/-- Disjoint nonempty collections of simplex vertices have disjoint convex hulls. -/
theorem simplex_no_radon_partition {d : ℕ} (I J : Finset (Fin (d + 1)))
    (hI : I.Nonempty) (hJ : J.Nonempty) (hdisj : Disjoint I J) :
    ¬ ∃ p : Fin d → ℝ,
      p ∈ convexHull ℝ (simplexVertex d '' (I : Set (Fin (d + 1)))) ∧
      p ∈ convexHull ℝ (simplexVertex d '' (J : Set (Fin (d + 1)))) := by
  obtain ⟨_, _⟩ := hI
  obtain ⟨_, _⟩ := hJ
  rintro ⟨p, hp, hq⟩
  apply bary_not_all_zero p
  intro i
  by_cases hi : i ∈ I
  · exact bary_zero_on_face (Finset.disjoint_left.mp hdisj hi) hq
  · exact bary_zero_on_face hi hp

/-- The facet opposite vertex `i` is the convex hull of the other vertices. -/
def simplexFacet (d : ℕ) (i : Fin (d + 1)) : Set (Fin d → ℝ) :=
  convexHull ℝ (simplexVertex d '' {j | j ≠ i})

/-- Each facet of the standard `d`-simplex is convex. -/
theorem simplexFacet_convex (d : ℕ) (i : Fin (d + 1)) :
    Convex ℝ (simplexFacet d i) :=
  convex_convexHull ..

/-- Any `d` facets share the omitted vertex, while all `d + 1` have empty intersection. -/
theorem simplex_facets_helly_sharp (d : ℕ) :
    (∀ s : Finset (Fin (d + 1)), s.card = d → (⋂ i ∈ s, simplexFacet d i).Nonempty) ∧
      (⋂ i : Fin (d + 1), simplexFacet d i) = ∅ := by
  constructor
  · intro s hs
    obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
      (show s.card < (univ : Finset (Fin (d + 1))).card by simp [hs])
    refine ⟨simplexVertex d j, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact subset_convexHull ℝ _ ⟨j, fun he => hj (he ▸ hi), rfl⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    apply bary_not_all_zero p
    exact fun i => bary_zero_on_face (T := {j | j ≠ i}) (by simp) (Set.mem_iInter.mp hp i)

end ConvexGeometryTrioCore

end
