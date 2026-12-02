import Mathlib

/-!
# Spherical designs of strengths one, two, and three

A finite set `C` of unit vectors in `ℝ^d` is a spherical `t`-design (Delsarte–Goethals–Seidel,
1977) when its averages of polynomials of degree at most `t` match the sphere averages. Here
strengths `1`, `2`, and `3` are formulated via coordinate moments (`∑ x a`, `∑ x a * x b`, and
`∑ x a * x b * x c`).

We prove:
- equivalence with directional moments for strengths `1` and `2`, and the forward implication for
  strength `3`;
- the Delsarte–Goethals–Seidel cardinality lower bounds `2 ≤ C.card`, `d + 1 ≤ C.card` (via the
  rank of the diagonal Gram matrix), and `2 * d ≤ C.card` (via the nonnegative cubic weight
  `(1 + t) * t ^ 2`), together with the tight inner-product characterization `dot x y ∈ {-1, 0}`
  when a spherical `3`-design has cardinality `2 * d`;
- sharpness via the `d`-dimensional cross-polytope (a tight spherical `3`-design for every `d ≥ 1`)
  and the regular tetrahedron in `ℝ³` (a tight spherical `2`-design that is not a `3`-design).

Conventions:
- Designs are represented as `Finset`s (distinct points, no multiplicities).
- Coordinates use `Vec d := Fin d → ℝ` with an explicit sum `dot` so moment identities stay
  elementary without `EuclideanSpace` coercions.
- For `d = 0`, `IsUnitVec` is unsatisfiable (`dot x x = 0 ≠ 1`), so `(C.card : ℝ) / d` is harmless
  under any design hypothesis; `1 ≤ d` is retained on lower-bound statements for uniform shape and
  is genuinely required when constructing `crossPolytope d`.
-/

namespace SphericalDesignsCore

noncomputable section

open Finset
open scoped Matrix

/-- Coordinate vectors in `ℝ^d`, kept as plain functions `Fin d → ℝ` for elementary moment sums. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- Standard Euclidean inner product on `Vec d`. -/
def dot (x y : Vec d) : ℝ := ∑ a : Fin d, x a * y a

/-- A vector lies on the unit sphere `S^{d-1}` when `dot x x = 1`. -/
def IsUnitVec (x : Vec d) : Prop := dot x x = 1

/-- A finite set of unit vectors with vanishing first coordinate moments. -/
def IsSpherical1Design (C : Finset (Vec d)) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, IsUnitVec x) ∧ (∀ a : Fin d, ∑ x ∈ C, x a = 0)

/-- A spherical 1-design whose second coordinate moments equal `(|C| / d) * δ_{ab}`. -/
def IsSpherical2Design (C : Finset (Vec d)) : Prop :=
  IsSpherical1Design C ∧ ∀ a b : Fin d,
    ∑ x ∈ C, x a * x b = if a = b then (C.card : ℝ) / d else 0

/-- A spherical 2-design whose third coordinate moments vanish. -/
def IsSpherical3Design (C : Finset (Vec d)) : Prop :=
  IsSpherical2Design C ∧ ∀ a b c : Fin d, ∑ x ∈ C, x a * x b * x c = 0

/-- A finite set closed under negation. -/
def IsAntipodal (C : Finset (Vec d)) : Prop := ∀ x ∈ C, -x ∈ C

/-- The coordinate unit vector indexed by `a`. -/
def axis (a : Fin d) : Vec d := fun b => if b = a then 1 else 0

theorem dot_comm (x y : Vec d) : dot x y = dot y x := by simp [dot, mul_comm]

@[simp] theorem dot_axis (x : Vec d) (a : Fin d) : dot x (axis a) = x a := by
  classical
  simp [dot, axis, mul_ite]

theorem dot_add_right (x y z : Vec d) : dot x (y + z) = dot x y + dot x z := by
  simp [dot, mul_add, sum_add_distrib]

private theorem weighted_dot (C : Finset (Vec d)) (w : Vec d → ℝ) (y : Vec d) :
    ∑ x ∈ C, w x * dot x y = ∑ a, (∑ x ∈ C, w x * x a) * y a := by
  simp only [dot, mul_sum, sum_mul, mul_assoc]
  exact sum_comm

variable {C : Finset (Vec d)}

theorem isSpherical1Design_iff_directional :
    IsSpherical1Design C ↔ C.Nonempty ∧ (∀ x ∈ C, IsUnitVec x) ∧
      ∀ y : Vec d, ∑ x ∈ C, dot x y = 0 := by
  constructor
  · rintro ⟨hne, hu, hm⟩
    refine ⟨hne, hu, fun y => ?_⟩
    simpa [hm] using weighted_dot C (fun _ => 1) y
  · rintro ⟨hne, hu, hm⟩
    exact ⟨hne, hu, fun a => by simpa using hm (axis a)⟩

theorem IsSpherical2Design.directional (h : IsSpherical2Design C) (y : Vec d) :
    ∑ x ∈ C, (dot x y) ^ 2 = ((C.card : ℝ) / d) * dot y y := by
  have mixed (a : Fin d) : ∑ x ∈ C, dot x y * x a = ((C.card : ℝ) / d) * y a := by
    simpa [mul_comm (dot _ _) _, h.2, ite_mul] using weighted_dot C (fun x => x a) y
  simp only [sq]
  rw [weighted_dot]
  simp only [mixed]
  simp only [dot, mul_sum, mul_assoc]

private theorem sum_sq_add {ι : Type*} (s : Finset ι) (f g : ι → ℝ) :
    ∑ i ∈ s, (f i + g i) ^ 2 =
      (∑ i ∈ s, (f i) ^ 2) + (∑ i ∈ s, (g i) ^ 2) + 2 * ∑ i ∈ s, f i * g i := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem isSpherical2Design_iff_directional :
    IsSpherical2Design C ↔ IsSpherical1Design C ∧ ∀ y : Vec d,
      ∑ x ∈ C, (dot x y) ^ 2 = ((C.card : ℝ) / d) * dot y y := by
  refine ⟨fun h => ⟨h.1, h.directional⟩, ?_⟩
  rintro ⟨h₁, h⟩
  refine ⟨h₁, fun a b => ?_⟩
  have diag (i : Fin d) : ∑ x ∈ C, (x i) ^ 2 = (C.card : ℝ) / d := by
    have hi := h (axis i)
    simp only [dot_axis] at hi
    simpa [axis] using hi
  by_cases hab : a = b
  · subst b
    simpa [sq] using diag a
  · have hp := h (axis a + axis b)
    simp only [dot_add_right, dot_axis, Pi.add_apply, sum_sq_add, diag] at hp
    simp [axis, hab, Ne.symm hab] at hp
    simp only [ite_eq_right hab]
    linarith

theorem IsSpherical2Design.pairwise_sq (h : IsSpherical2Design C) :
    ∑ x ∈ C, ∑ y ∈ C, (dot x y) ^ 2 = (C.card : ℝ) ^ 2 / d := by
  rw [sum_comm]
  simp only [h.directional]
  calc
    _ = ∑ _y ∈ C, ((C.card : ℝ) / d) :=
      sum_congr rfl fun y hy => by rw [h.1.2.1 y hy, mul_one]
    _ = _ := by simp [sq]; ring

/-- Forward directional characterization for spherical 3-designs (one direction only; the converse
also holds by polarization of cubic forms, but is not formalized here). -/
theorem IsSpherical3Design.directional (h : IsSpherical3Design C) (y : Vec d) :
    ∑ x ∈ C, (dot x y) ^ 3 = 0 := by
  have linear (a b : Fin d) : ∑ x ∈ C, (x a * x b) * dot x y = 0 := by
    simp only [weighted_dot, h.2, zero_mul, sum_const_zero]
  have quadratic (a : Fin d) : ∑ x ∈ C, (x a * dot x y) * dot x y = 0 := by
    rw [weighted_dot]
    have reorder (x : Vec d) (b : Fin d) :
        x a * dot x y * x b = x a * x b * dot x y := by ring
    simp only [reorder, linear, zero_mul, sum_const_zero]
  calc
    _ = ∑ x ∈ C, (dot x y * dot x y) * dot x y := sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [weighted_dot]
      have reorder (x : Vec d) (a : Fin d) :
          dot x y * dot x y * x a = x a * dot x y * dot x y := by ring
      simp only [reorder, quadratic, zero_mul, sum_const_zero]

theorem IsSpherical3Design.pairwise_cube (h : IsSpherical3Design C) :
    ∑ x ∈ C, ∑ y ∈ C, (dot x y) ^ 3 = 0 := by
  rw [sum_comm]
  simp [h.directional]

/-- Negation pairs the values of an odd function into cancelling summands. -/
theorem IsAntipodal.sum_odd (h : IsAntipodal C) (f : Vec d → ℝ)
    (hf : ∀ x, f (-x) = -f x) : ∑ x ∈ C, f x = 0 := by
  have he : (∑ x ∈ C, f x) = ∑ x ∈ C, -f x := by
    apply sum_nbij' (fun x => -x) (fun x => -x) h h <;> simp [hf]
  rw [sum_neg_distrib] at he
  linarith

theorem IsAntipodal.isSpherical1Design (h : IsAntipodal C) (hne : C.Nonempty)
    (hu : ∀ x ∈ C, IsUnitVec x) : IsSpherical1Design C :=
  ⟨hne, hu, fun a => h.sum_odd (fun x => x a) (fun _ => rfl)⟩

theorem IsAntipodal.isSpherical3Design (h : IsAntipodal C) (h₂ : IsSpherical2Design C) :
    IsSpherical3Design C := by
  refine ⟨h₂, fun a b c => h.sum_odd (fun x => x a * x b * x c) ?_⟩
  intro x
  simp

/-- Every spherical 1-design has at least `2` points. -/
theorem IsSpherical1Design.card_bound (h : IsSpherical1Design C) : 2 ≤ C.card := by
  by_contra! hs
  have hone : C.card = 1 := by have := h.1.card_pos; omega
  obtain ⟨x, rfl⟩ := card_eq_one.mp hone
  have hz : ∀ a, x a = 0 := by simpa using h.2.2
  have hu := h.2.1 x (mem_singleton_self x)
  simp [IsUnitVec, dot, hz] at hu


/-! ## The moment matrix and the bound for strength two -/

/-- The rows evaluate the constant function and the coordinate functions on the design. -/
def momentMatrix (C : Finset (Vec d)) : Matrix (Option (Fin d)) {x // x ∈ C} ℝ
  | none, _ => 1
  | some a, x => x.1 a

/-- Diagonal entries of the moment Gram matrix: `|C|` for the constant row and `|C| / d` for each
coordinate row. -/
def momentDiagonal (C : Finset (Vec d)) : Option (Fin d) → ℝ
  | none => C.card
  | some _ => (C.card : ℝ) / d

theorem IsSpherical2Design.momentMatrix_mul_transpose (h : IsSpherical2Design C) :
    momentMatrix C * (momentMatrix C)ᵀ = Matrix.diagonal (momentDiagonal C) := by
  ext i j
  have first (a : Fin d) := (sum_coe_sort C (fun x => x a)).trans (h.1.2.2 a)
  have second (a b : Fin d) := (sum_coe_sort C (fun x => x a * x b)).trans (h.2 a b)
  cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, momentMatrix, one_mul, mul_one] <;>
    simp only [first, second, Matrix.diagonal_apply, momentDiagonal] <;> simp

theorem IsSpherical2Design.isUnit_gram (h : IsSpherical2Design C) (hd : 1 ≤ d) :
    IsUnit (momentMatrix C * (momentMatrix C)ᵀ) := by
  rw [h.momentMatrix_mul_transpose, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  have hn : 0 < (C.card : ℝ) := by exact_mod_cast h.1.1.card_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  intro i
  cases i with
  | none => exact hn.ne'.isUnit
  | some a => exact (div_pos hn hd').ne'.isUnit

theorem IsSpherical2Design.gram_rank (h : IsSpherical2Design C) (hd : 1 ≤ d) :
    (momentMatrix C * (momentMatrix C)ᵀ).rank = d + 1 := by
  simpa using Matrix.rank_of_isUnit _ (h.isUnit_gram hd)

/-- Delsarte–Goethals–Seidel lower bound: every spherical 2-design in `ℝ^d` has at least `d + 1`
points. -/
theorem IsSpherical2Design.card_bound (h : IsSpherical2Design C) (hd : 1 ≤ d) :
    d + 1 ≤ C.card := by
  calc
    d + 1 = _ := (h.gram_rank hd).symm
    _ ≤ (momentMatrix C).rank := Matrix.rank_mul_le_left _ _
    _ ≤ C.card := by simpa using (momentMatrix C).rank_le_card_width

/-! ## The cubic bound and its equality case -/

theorem neg_one_le_dot {x y : Vec d} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    -1 ≤ dot x y := by
  have h : 0 ≤ ∑ a, (x a + y a) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [sum_sq_add] at h
  simp only [IsUnitVec, dot, ← sq] at hx hy
  change -1 ≤ ∑ a, x a * y a
  linarith

private def cubicWeight (x y : Vec d) : ℝ := (1 + dot x y) * (dot x y) ^ 2

private theorem cubicWeight_nonneg {x y : Vec d} (hx : IsUnitVec x) (hy : IsUnitVec y) :
    0 ≤ cubicWeight x y :=
  mul_nonneg (by linarith [neg_one_le_dot hx hy]) (sq_nonneg _)

/-- Removing the diagonal leaves precisely the excess above the cardinality bound. -/
private theorem offDiagonal_sum (h : IsSpherical3Design C) :
    ∑ x ∈ C, ∑ y ∈ C.erase x, cubicWeight x y = (C.card : ℝ) ^ 2 / d - 2 * C.card := by
  classical
  have total : ∑ x ∈ C, ∑ y ∈ C, cubicWeight x y = (C.card : ℝ) ^ 2 / d := by
    have expand (x y : Vec d) : cubicWeight x y = dot x y ^ 3 + dot x y ^ 2 := by
      unfold cubicWeight
      ring
    simp only [expand, sum_add_distrib, h.pairwise_cube, h.1.pairwise_sq, zero_add]
  have row (x : Vec d) (hx : x ∈ C) :
      ∑ y ∈ C.erase x, cubicWeight x y = (∑ y ∈ C, cubicWeight x y) - 2 := by
    have he := sum_erase_add C (cubicWeight x) hx
    have hu : dot x x = 1 := h.1.1.2.1 x hx
    simp [cubicWeight, hu] at he ⊢
    linarith
  rw [sum_congr rfl row, sum_sub_distrib, total]
  simp [mul_comm]

/-- Delsarte–Goethals–Seidel lower bound: every spherical 3-design in `ℝ^d` has at least `2 * d`
points. -/
theorem IsSpherical3Design.card_bound (h : IsSpherical3Design C) (hd : 1 ≤ d) :
    2 * d ≤ C.card := by
  have hu := h.1.1.2.1
  have hp := sum_nonneg (s := C) fun x hx => sum_nonneg (s := C.erase x) fun y hy =>
    cubicWeight_nonneg (hu x hx) (hu y (mem_of_mem_erase hy))
  rw [offDiagonal_sum h] at hp
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hn : 0 < (C.card : ℝ) := by exact_mod_cast h.1.1.1.card_pos
  have bound := (le_div_iff₀ hd').mp (sub_nonneg.mp hp)
  have hr : (2 : ℝ) * d ≤ C.card := by
    apply (mul_le_mul_iff_of_pos_right hn).mp
    nlinarith
  exact_mod_cast hr

/-- Distinct points of a tight spherical 3-design (`|C| = 2 * d`) are either antipodal or
orthogonal. -/
theorem IsSpherical3Design.dot_of_tight (h : IsSpherical3Design C) (hd : 1 ≤ d)
    (ht : C.card = 2 * d) {x y : Vec d} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    dot x y = -1 ∨ dot x y = 0 := by
  classical
  have hu := h.1.1.2.1
  have hp (u : Vec d) (hu' : u ∈ C) (v : Vec d) (hv : v ∈ C.erase u) :
      0 ≤ cubicWeight u v := cubicWeight_nonneg (hu u hu') (hu v (mem_of_mem_erase hv))
  have hz := offDiagonal_sum h
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [ht] at hz
  push_cast at hz
  have zero : ∑ u ∈ C, ∑ v ∈ C.erase u, cubicWeight u v = 0 := by
    rw [hz]
    field_simp
    ring
  have row := (sum_eq_zero_iff_of_nonneg fun u hu' => sum_nonneg (hp u hu')).mp zero x hx
  have entry := (sum_eq_zero_iff_of_nonneg (hp x hx)).mp row y (mem_erase.mpr ⟨hxy.symm, hy⟩)
  rcases mul_eq_zero.mp entry with hh | hh
  · exact Or.inl (by linarith)
  · exact Or.inr (sq_eq_zero_iff.mp hh)


/-! ## The cross-polytope -/

private def signedAxis (p : Fin d × Bool) : Vec d :=
  if p.2 then axis p.1 else -axis p.1

private theorem signedAxis_injective : Function.Injective (signedAxis (d := d)) := by
  rintro ⟨a, s⟩ ⟨b, t⟩ h
  have coord := congrFun h a
  have hab : a = b := by
    by_contra hn
    cases s <;> cases t <;> simp [signedAxis, axis, hn] at coord
  subst b
  cases s <;> cases t <;> first | rfl | norm_num [signedAxis, axis] at coord

private def signedAxisEmbedding (d : ℕ) : Fin d × Bool ↪ Vec d :=
  ⟨signedAxis, signedAxis_injective⟩

/-- The vertices on the positive and negative coordinate axes. -/
def crossPolytope (d : ℕ) : Finset (Vec d) := univ.map (signedAxisEmbedding d)

theorem crossPolytope_card (d : ℕ) : (crossPolytope d).card = 2 * d := by
  simp [crossPolytope, mul_comm]

theorem crossPolytope_antipodal (d : ℕ) : IsAntipodal (crossPolytope d) := by
  intro x hx
  obtain ⟨⟨a, s⟩, _, rfl⟩ := mem_map.mp hx
  refine mem_map.mpr ⟨(a, !s), mem_univ _, ?_⟩
  cases s <;> simp [signedAxisEmbedding, signedAxis]

theorem crossPolytope_isSpherical2Design (hd : 1 ≤ d) :
    IsSpherical2Design (crossPolytope d) := by
  have hne := card_pos.mp (show 0 < (crossPolytope d).card by rw [crossPolytope_card]; omega)
  have hu (x : Vec d) (hx : x ∈ crossPolytope d) : IsUnitVec x := by
    obtain ⟨⟨a, s⟩, _, rfl⟩ := mem_map.mp hx
    cases s <;> simp [IsUnitVec, signedAxisEmbedding, signedAxis, dot, axis]
  refine ⟨(crossPolytope_antipodal d).isSpherical1Design hne hu, fun a b => ?_⟩
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [crossPolytope_card, crossPolytope, sum_map, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, signedAxisEmbedding, Function.Embedding.coeFn_mk, signedAxis,
    Bool.false_eq_true, ↓reduceIte, Pi.neg_apply, neg_mul_neg]
  simp [axis, sum_add_distrib, hd']
  split <;> norm_num

theorem crossPolytope_isSpherical3Design (hd : 1 ≤ d) :
    IsSpherical3Design (crossPolytope d) :=
  (crossPolytope_antipodal d).isSpherical3Design (crossPolytope_isSpherical2Design hd)

/-- The `d`-dimensional cross-polytope is a tight spherical 3-design for every `d ≥ 1`. -/
theorem crossPolytope_tight (hd : 1 ≤ d) :
    IsSpherical3Design (crossPolytope d) ∧ (crossPolytope d).card = 2 * d :=
  ⟨crossPolytope_isSpherical3Design hd, crossPolytope_card d⟩

/-! ## The regular tetrahedron -/

private def tetraCoordinate : ℝ := 1 / Real.sqrt 3

private theorem tetraCoordinate_pos : 0 < tetraCoordinate := by
  unfold tetraCoordinate
  positivity

private theorem tetraCoordinate_sq : tetraCoordinate ^ 2 = 1 / 3 := by
  rw [tetraCoordinate, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private def tetraVertex : Fin 4 → Vec 3 :=
  let r := tetraCoordinate
  ![![r, r, r], ![r, -r, -r], ![-r, r, -r], ![-r, -r, r]]

private theorem tetraVertex_injective : Function.Injective tetraVertex := by
  intro i j h
  have hp := tetraCoordinate_pos
  fin_cases i <;> fin_cases j <;> first | rfl |
    (simp [tetraVertex, Matrix.vecCons_inj] at h; linarith)

/-- The four even-parity sign vectors in `ℝ³` normalized by `1 / √3` (a tight spherical 2-design
with `d + 1 = 4` points). -/
def regularTetrahedron : Finset (Vec 3) := univ.map ⟨tetraVertex, tetraVertex_injective⟩

theorem regularTetrahedron_card : regularTetrahedron.card = 4 := by simp [regularTetrahedron]

theorem regularTetrahedron_isSpherical2Design : IsSpherical2Design regularTetrahedron := by
  have hne : regularTetrahedron.Nonempty := card_pos.mp (by rw [regularTetrahedron_card]; decide)
  have hu (x : Vec 3) (hx : x ∈ regularTetrahedron) : IsUnitVec x := by
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    fin_cases i <;> norm_num [IsUnitVec, dot, Fin.sum_univ_three, tetraVertex] <;>
      nlinarith [tetraCoordinate_sq]
  refine ⟨⟨hne, hu, fun a => ?_⟩, fun a b => ?_⟩
  · fin_cases a <;> norm_num [regularTetrahedron, sum_map, Fin.sum_univ_four, tetraVertex]
  · rw [regularTetrahedron_card, regularTetrahedron, sum_map, Fin.sum_univ_four]
    fin_cases a <;> fin_cases b <;> norm_num [tetraVertex] <;> nlinarith [tetraCoordinate_sq]

/-- The regular tetrahedron is a tight spherical 2-design in `ℝ³`. -/
theorem regularTetrahedron_tight :
    IsSpherical2Design regularTetrahedron ∧ regularTetrahedron.card = 3 + 1 :=
  ⟨regularTetrahedron_isSpherical2Design, regularTetrahedron_card⟩

/-- By the `2 * d` cardinality bound, the regular tetrahedron is not a spherical 3-design. -/
theorem regularTetrahedron_not_isSpherical3Design : ¬IsSpherical3Design regularTetrahedron := by
  intro h
  have hb := h.card_bound (by decide)
  rw [regularTetrahedron_card] at hb
  omega

end

end SphericalDesignsCore
