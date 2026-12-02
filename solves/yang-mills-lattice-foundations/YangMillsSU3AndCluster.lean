import Mathlib

/-!
# SU(3) Casimir gaps and connected plaquette animals in four dimensions

## Scope

The highest-weight labels and their Weyl dimension and quadratic Casimir formulas are
the representation-theoretic inputs. We prove integrality and rigidity of the dimension,
and identify the lowest nonzero Casimir in the full and zero-triality sectors. Taking
the planar heat-kernel (Migdal–Witten) exponent `(g² / 2) * C₂(p, q)` as definitional
input, we verify the resulting two-dimensional SU(3) string-tension values,
Casimir-scaling ratio, and area-law exponent bounds.

On the infinite four-dimensional hypercubic lattice we construct the edge-adjacency
graph of unoriented plaquettes. A spanning-tree traversal bounds the number of rooted
connected plaquette sets. Its geometric majorant gives an explicit convergence radius,
exponential decay in base-site distance and a positive exponential decay rate for the
plaquette-animal majorant. Application to interacting gauge-field correlations requires
control of their expansion coefficients. The full interacting four-dimensional
continuum Yang–Mills construction and the Clay mass gap remain open.
-/

namespace YangMillsSU3AndCluster

/-! ## Highest-weight algebra -/

theorem su3Dim_dvd (p q : ℕ) : 2 ∣ (p + 1) * (q + 1) * (p + q + 2) := by
  by_cases hp : 2 ∣ p + 1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp _) _
  by_cases hq : 2 ∣ q + 1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq _) _
  exact dvd_mul_of_dvd_right (by omega : 2 ∣ p + q + 2) _

/-- Weyl dimension in Dynkin labels. -/
def su3Dim (p q : ℕ) : ℕ := (p + 1) * (q + 1) * (p + q + 2) / 2

theorem su3Dim_cast (p q : ℕ) :
    (su3Dim p q : ℝ) = ((p + 1 : ℝ) * (q + 1) * (p + q + 2)) / 2 := by
  rw [su3Dim, Nat.cast_div (su3Dim_dvd p q) (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast
  ring

private theorem numerator_lower (p q : ℕ) :
    p + q + 2 ≤ (p + 1) * (q + 1) * (p + q + 2) :=
  Nat.le_mul_of_pos_left _ (by positivity)

theorem su3Dim_pos (p q : ℕ) : 1 ≤ su3Dim p q := by
  unfold su3Dim
  exact (Nat.le_div_iff_mul_le (by decide)).2 (by have := numerator_lower p q; omega)

theorem su3Dim_strict_pos (p q : ℕ) : 0 < su3Dim p q := su3Dim_pos p q

theorem su3Dim_eq_one_iff (p q : ℕ) : su3Dim p q = 1 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have e := Nat.div_mul_cancel (su3Dim_dvd p q)
    change su3Dim p q * 2 = _ at e
    rw [h] at e
    have := numerator_lower p q
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

theorem su3Dim_conj (p q : ℕ) : su3Dim p q = su3Dim q p := by
  unfold su3Dim
  rw [mul_comm (p + 1), add_comm p q]

theorem su3Dim_trivial : su3Dim 0 0 = 1 := rfl
theorem su3Dim_fund : su3Dim 1 0 = 3 := rfl
theorem su3Dim_antifund : su3Dim 0 1 = 3 := rfl
theorem su3Dim_sextet : su3Dim 2 0 = 6 := rfl
theorem su3Dim_adj : su3Dim 1 1 = 8 := rfl
theorem su3Dim_decuplet : su3Dim 3 0 = 10 := rfl

/-- Quadratic Casimir with fundamental eigenvalue four thirds. -/
noncomputable def su3Casimir (p q : ℕ) : ℝ :=
  ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 + (p : ℝ) * q + 3 * p + 3 * q) / 3

theorem su3Casimir_nonneg (p q : ℕ) : 0 ≤ su3Casimir p q := by
  unfold su3Casimir
  positivity

theorem su3Casimir_conj (p q : ℕ) : su3Casimir p q = su3Casimir q p := by
  unfold su3Casimir
  ring

theorem su3Casimir_trivial : su3Casimir 0 0 = 0 := by norm_num [su3Casimir]
theorem su3Casimir_fund : su3Casimir 1 0 = 4 / 3 := by norm_num [su3Casimir]
theorem su3Casimir_antifund : su3Casimir 0 1 = 4 / 3 := by norm_num [su3Casimir]
theorem su3Casimir_adj : su3Casimir 1 1 = 3 := by norm_num [su3Casimir]
theorem su3Casimir_sextet : su3Casimir 2 0 = 10 / 3 := by norm_num [su3Casimir]
theorem su3Casimir_decuplet : su3Casimir 3 0 = 6 := by norm_num [su3Casimir]

private theorem casimir_mono {a b p q : ℕ} (hp : a ≤ p) (hq : b ≤ q) :
    su3Casimir a b ≤ su3Casimir p q := by
  unfold su3Casimir
  gcongr

theorem su3Casimir_gap {p q : ℕ} (h : (p, q) ≠ (0, 0)) : 4 / 3 ≤ su3Casimir p q := by
  by_cases hp : 1 ≤ p
  · exact su3Casimir_fund ▸ casimir_mono hp (Nat.zero_le q)
  · have hq : 1 ≤ q := by contrapose! h; ext <;> simp_all
    exact su3Casimir_antifund ▸ casimir_mono (Nat.zero_le p) hq

theorem su3Casimir_pos {p q : ℕ} (h : (p, q) ≠ (0, 0)) : 0 < su3Casimir p q :=
  lt_of_lt_of_le (by norm_num) (su3Casimir_gap h)

theorem su3Casimir_eq_zero_iff (p q : ℕ) : su3Casimir p q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    by_contra! hn
    exact (su3Casimir_pos (show (p, q) ≠ (0, 0) by simpa using hn)).ne' h
  · rintro ⟨rfl, rfl⟩
    exact su3Casimir_trivial

private theorem small_labels {p q : ℕ} (h : su3Casimir p q ≤ 3) : p ≤ 1 ∧ q ≤ 1 := by
  have bound {a b : ℕ} (hab : su3Casimir a b ≤ 3) : a ≤ 1 := by
    by_contra! ha
    have := casimir_mono (show 2 ≤ a by omega) (Nat.zero_le b)
    linarith [su3Casimir_sextet]
  exact ⟨bound h, bound ((su3Casimir_conj p q) ▸ h)⟩

theorem su3Casimir_eq_four_thirds_iff (p q : ℕ) :
    su3Casimir p q = 4 / 3 ↔ (p = 1 ∧ q = 0) ∨ (p = 0 ∧ q = 1) := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := small_labels (show su3Casimir p q ≤ 3 by linarith)
    interval_cases p <;> interval_cases q <;> norm_num [su3Casimir] at *
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [su3Casimir_fund, su3Casimir_antifund]

/-- Trivial action of the center in Dynkin-label coordinates. -/
def IsZeroTriality (p q : ℕ) : Prop := p % 3 = q % 3

theorem isZeroTriality_iff_modEq (p q : ℕ) : IsZeroTriality p q ↔ p ≡ q [MOD 3] := Iff.rfl

theorem su3Casimir_zeroTriality_gap {p q : ℕ} (h : (p, q) ≠ (0, 0))
    (ht : IsZeroTriality p q) : 3 ≤ su3Casimir p q := by
  by_contra! hc
  obtain ⟨hp, hq⟩ := small_labels hc.le
  interval_cases p <;> interval_cases q <;> norm_num [IsZeroTriality, su3Casimir] at *

theorem su3Casimir_zeroTriality_eq_three_iff {p q : ℕ} (_ht : IsZeroTriality p q) :
    su3Casimir p q = 3 ↔ p = 1 ∧ q = 1 := by
  constructor
  · intro h
    obtain ⟨hp, hq⟩ := small_labels h.le
    interval_cases p <;> interval_cases q <;> norm_num [su3Casimir] at *
  · rintro ⟨rfl, rfl⟩
    exact su3Casimir_adj

/-! ## Planar heat-kernel coefficients -/

noncomputable def su3StringTension (p q : ℕ) (gSq : ℝ) : ℝ := (gSq / 2) * su3Casimir p q

noncomputable def su3HeatKernelWeight (p q : ℕ) (gSq : ℝ) : ℝ :=
  Real.exp (-su3StringTension p q gSq)

theorem su3StringTension_fund (gSq : ℝ) : su3StringTension 1 0 gSq = (2 / 3) * gSq := by
  rw [su3StringTension, su3Casimir_fund]
  ring

theorem su3StringTension_adj (gSq : ℝ) : su3StringTension 1 1 gSq = (3 / 2) * gSq := by
  rw [su3StringTension, su3Casimir_adj]
  ring

theorem su3StringTension_fund_pos {gSq : ℝ} (hg : 0 < gSq) : 0 < su3StringTension 1 0 gSq := by
  rw [su3StringTension_fund]
  positivity

theorem su3StringTension_adj_pos {gSq : ℝ} (hg : 0 < gSq) : 0 < su3StringTension 1 1 gSq := by
  rw [su3StringTension_adj]
  positivity

theorem su3StringTension_adj_div_fund {gSq : ℝ} (hg : gSq ≠ 0) :
    su3StringTension 1 1 gSq / su3StringTension 1 0 gSq = 9 / 4 := by
  rw [su3StringTension_adj, su3StringTension_fund]
  field_simp
  norm_num

theorem su3HeatKernel_areaLaw (p q A : ℕ) (gSq : ℝ) :
    su3HeatKernelWeight p q gSq ^ A = Real.exp (-su3StringTension p q gSq * (A : ℝ)) := by
  rw [mul_comm, Real.exp_nat_mul, su3HeatKernelWeight]

theorem su3HeatKernel_le_fund {p q : ℕ} {gSq : ℝ} (hg : 0 < gSq) (h : (p, q) ≠ (0, 0)) :
    su3HeatKernelWeight p q gSq ≤ Real.exp (-(2 / 3) * gSq) := by
  apply Real.exp_le_exp.mpr
  unfold su3StringTension
  nlinarith [mul_le_mul_of_nonneg_left (su3Casimir_gap h) hg.le]

theorem su3HeatKernel_le_adj {p q : ℕ} {gSq : ℝ} (hg : 0 < gSq) (h : (p, q) ≠ (0, 0))
    (ht : IsZeroTriality p q) : su3HeatKernelWeight p q gSq ≤ Real.exp (-(3 / 2) * gSq) := by
  apply Real.exp_le_exp.mpr
  unfold su3StringTension
  nlinarith [mul_le_mul_of_nonneg_left (su3Casimir_zeroTriality_gap h ht) hg.le]

/-! ## Cubical incidence in four dimensions -/

abbrev LatticePoint4D := Fin 4 → ℤ

structure Edge4D where
  base : LatticePoint4D
  dir : Fin 4

instance : DecidableEq Edge4D
  | ⟨x, i⟩, ⟨y, j⟩ => decidable_of_iff (x = y ∧ i = j) (Edge4D.mk.injEq ..).symm.to_iff

/-- The six unordered pairs of coordinate axes, written in increasing order. -/
inductive CoordPlane
  | xy | xz | xt | yz | yt | zt
  deriving DecidableEq

instance : Fintype CoordPlane where
  elems := {.xy, .xz, .xt, .yz, .yt, .zt}
  complete := by intro a; cases a <;> simp

def CoordPlane.axes : CoordPlane → Fin 4 × Fin 4
  | .xy => (0, 1)
  | .xz => (0, 2)
  | .xt => (0, 3)
  | .yz => (1, 2)
  | .yt => (1, 3)
  | .zt => (2, 3)

theorem CoordPlane.axes_lt (a : CoordPlane) : a.axes.1 < a.axes.2 := by cases a <;> decide

theorem CoordPlane.axes_complete :
    ∀ i j : Fin 4, i < j → ∃! a : CoordPlane, a.axes = (i, j) := by
  unfold ExistsUnique
  decide

/-- An elementary square with the coordinatewise least corner as its base. -/
structure Plaquette4D where
  base : LatticePoint4D
  plane : CoordPlane

instance : DecidableEq Plaquette4D
  | ⟨x, i⟩, ⟨y, j⟩ => decidable_of_iff (x = y ∧ i = j) (Plaquette4D.mk.injEq ..).symm.to_iff

private def unitVec (i : Fin 4) : LatticePoint4D := fun j => if j = i then 1 else 0

private def edgeOffsets (a : CoordPlane) : Finset Edge4D :=
  {⟨0, a.axes.1⟩, ⟨unitVec a.axes.2, a.axes.1⟩, ⟨0, a.axes.2⟩, ⟨unitVec a.axes.1, a.axes.2⟩}

private def shiftEdge (x : LatticePoint4D) : Edge4D ↪ Edge4D where
  toFun e := ⟨x + e.base, e.dir⟩
  inj' := by rintro ⟨a, i⟩ ⟨b, j⟩; simp

private def shiftFace (x : LatticePoint4D) : Plaquette4D ↪ Plaquette4D where
  toFun p := ⟨x + p.base, p.plane⟩
  inj' := by rintro ⟨a, i⟩ ⟨b, j⟩; simp

def plaquetteEdges (p : Plaquette4D) : Finset Edge4D :=
  (edgeOffsets p.plane).map (shiftEdge p.base)

theorem plaquetteEdges_card (p : Plaquette4D) : (plaquetteEdges p).card = 4 := by
  rw [plaquetteEdges, Finset.card_map]
  cases p.plane <;> decide

def plaquetteAdj (p q : Plaquette4D) : Prop :=
  p ≠ q ∧ ¬ Disjoint (plaquetteEdges p) (plaquetteEdges q)

theorem plaquetteAdj_symm {p q : Plaquette4D} (h : plaquetteAdj p q) : plaquetteAdj q p :=
  ⟨h.1.symm, fun hd => h.2 hd.symm⟩

/-- The simple graph joining plaquettes that share a boundary edge. -/
def plaquetteGraph : SimpleGraph Plaquette4D where
  Adj := plaquetteAdj
  symm := ⟨fun _ _ => plaquetteAdj_symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Match two parallel boundary edges. Their offset difference specifies the
base of the second face relative to the first. Erasing the origin face removes
the unique self-incidence from the resulting set. -/
private def neighborOffsets (a : CoordPlane) : Finset Plaquette4D :=
  ((edgeOffsets a).biUnion fun e => Finset.univ.biUnion fun b : CoordPlane =>
    ((edgeOffsets b).filter fun f => e.dir = f.dir).image fun f =>
      (⟨e.base - f.base, b⟩ : Plaquette4D)).erase ⟨0, a⟩

def plaquetteNeighbors (p : Plaquette4D) : Finset Plaquette4D :=
  (neighborOffsets p.plane).map (shiftFace p.base)

private theorem mem_offsets (a : CoordPlane) (v : Plaquette4D) :
    v ∈ neighborOffsets a ↔ v ≠ ⟨0, a⟩ ∧
      ∃ e ∈ edgeOffsets a, ∃ f ∈ edgeOffsets v.plane,
        e.dir = f.dir ∧ e.base - f.base = v.base := by
  cases v with
  | mk x b =>
    simp only [neighborOffsets, Finset.mem_erase, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, Plaquette4D.mk.injEq]
    constructor
    · rintro ⟨hne, e, he, c, f, ⟨hf, hd⟩, hx, rfl⟩
      exact ⟨hne, e, he, f, hf, hd, hx⟩
    · rintro ⟨hne, e, he, f, hf, hd, hx⟩
      exact ⟨hne, e, he, b, f, ⟨hf, hd⟩, hx, rfl⟩

theorem mem_plaquetteNeighbors (p q : Plaquette4D) :
    q ∈ plaquetteNeighbors p ↔ plaquetteAdj p q := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 h
    obtain ⟨hne, e, he, f, hf, hd, hx⟩ := (mem_offsets p.plane v).1 hv
    refine ⟨?_, Finset.not_disjoint_iff.2 ⟨shiftEdge p.base e, Finset.mem_map.2 ⟨e, he, rfl⟩,
      Finset.mem_map.2 ⟨f, hf, ?_⟩⟩⟩
    · intro hsame
      have hb : p.base = p.base + v.base := congrArg Plaquette4D.base hsame
      have ha := congrArg Plaquette4D.plane hsame
      change p.plane = v.plane at ha
      apply hne
      have hz : v.base = 0 := by simpa only [left_eq_add] using hb
      cases v
      exact (Plaquette4D.mk.injEq ..).mpr ⟨hz, ha.symm⟩
    · change Edge4D.mk (p.base + v.base + f.base) f.dir = ⟨p.base + e.base, e.dir⟩
      rw [← hx, add_assoc, sub_add_cancel, hd]
  · rintro ⟨hne, hshare⟩
    obtain ⟨_, h₁, h₂⟩ := Finset.not_disjoint_iff.1 hshare
    obtain ⟨e, he, rfl⟩ := Finset.mem_map.1 h₁
    obtain ⟨f, hf, h⟩ := Finset.mem_map.1 h₂
    have heq : q.base + f.base = p.base + e.base := congrArg Edge4D.base h
    apply Finset.mem_map.2
    refine ⟨⟨q.base - p.base, q.plane⟩, (mem_offsets _ _).2 ⟨?_, e, he, f, hf, ?_, ?_⟩, ?_⟩
    · intro hzero
      have hb := sub_eq_zero.mp (congrArg Plaquette4D.base hzero)
      have ha := congrArg Plaquette4D.plane hzero
      cases p; cases q; simp_all
    · exact (congrArg Edge4D.dir h).symm
    · funext i
      have hi := congrFun heq i
      simp only [Pi.add_apply] at hi
      change e.base i - f.base i = q.base i - p.base i
      omega
    · change Plaquette4D.mk (p.base + (q.base - p.base)) q.plane = q
      rw [add_comm, sub_add_cancel]

set_option maxRecDepth 8192 in
/-- Translation leaves six finite offset sets to check, one per coordinate plane. -/
theorem plaquetteNeighbors_card (p : Plaquette4D) : (plaquetteNeighbors p).card = 20 := by
  rw [plaquetteNeighbors, Finset.card_map]
  cases p.plane <;> decide +kernel

def l1Dist4D (x y : LatticePoint4D) : ℕ := ∑ i, (x i - y i).natAbs

theorem l1Dist4D_triangle (x y z : LatticePoint4D) :
    l1Dist4D x z ≤ l1Dist4D x y + l1Dist4D y z := by
  unfold l1Dist4D
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sub_add_sub_cancel] using Int.natAbs_add_le (x i - y i) (y i - z i)

set_option maxRecDepth 8192 in
private theorem offset_distance (a : CoordPlane) :
    ∀ v ∈ neighborOffsets a, l1Dist4D 0 v.base ≤ 2 := by
  cases a <;> decide +kernel

theorem plaquetteAdj_step {p q : Plaquette4D} (h : plaquetteAdj p q) :
    l1Dist4D p.base q.base ≤ 2 := by
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 ((mem_plaquetteNeighbors p q).2 h)
  change l1Dist4D p.base (p.base + v.base) ≤ 2
  simpa [l1Dist4D] using offset_distance p.plane v hv

/-! ## Spanning-tree tours of connected plaquette sets -/

/-- Reachability starts at the root and each step lands inside the animal. -/
def IsPlaquetteAnimal (root : Plaquette4D) (A : ℕ) (S : Finset Plaquette4D) : Prop :=
  root ∈ S ∧ S.card = A ∧ ∀ q ∈ S,
    Relation.ReflTransGen (fun u v => plaquetteAdj u v ∧ v ∈ S) root q

private theorem exists_frontier {root A S} (h : IsPlaquetteAnimal root A S)
    {T : Finset Plaquette4D} (hr : root ∈ T) (hsub : T ⊆ S) (hne : T ≠ S) :
    ∃ e : Plaquette4D × Plaquette4D, e.1 ∈ T ∧ e.2 ∈ S ∧ e.2 ∉ T ∧ plaquetteAdj e.1 e.2 := by
  by_contra! hc
  apply hne
  apply Finset.Subset.antisymm hsub
  intro q hq
  have reach := h.2.2 q hq
  clear hq
  induction reach with
  | refl => exact hr
  | tail path edge ih =>
    by_contra hn
    exact hc (_, _) ih edge.2 hn edge.1

/-- Grow a spanning tree one frontier edge at a time. The accumulator can
carry either traversal data or an invariant of the growing tree. -/
private noncomputable def growAnimal {root A S} (h : IsPlaquetteAnimal root A S)
    {P : Finset Plaquette4D → Sort*} (start : P {root})
    (grow : ∀ T u v, root ∈ T → u ∈ T → v ∉ T → plaquetteAdj u v → P T → P (insert v T)) :
    P S := by
  classical
  let rec extend (T : Finset Plaquette4D) (hr : root ∈ T) (hsub : T ⊆ S) (ht : P T) : P S := by
    by_cases he : T = S
    · exact he ▸ ht
    let e := (exists_frontier h hr hsub he).choose
    obtain ⟨hu, hv, hf, ha⟩ := (exists_frontier h hr hsub he).choose_spec
    exact extend (insert e.2 T) (Finset.mem_insert_of_mem hr) (Finset.insert_subset hv hsub)
      (grow T e.1 e.2 hr hu hf ha ht)
  termination_by S.card - T.card
  decreasing_by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, he⟩)
    rw [Finset.card_insert_of_notMem hf]
    omega
  exact extend {root} (by simp) (Finset.singleton_subset_iff.2 h.1) start

/-- Number the twenty neighbors locally. The same numbering is used to encode
and decode every departure from a given plaquette. -/
private noncomputable def neighborIndex (p : Plaquette4D) : ↥(plaquetteNeighbors p) ≃ Fin 20 :=
  Fintype.equivFinOfCardEq (by simpa using plaquetteNeighbors_card p)

private noncomputable def nextFace (p : Plaquette4D) (i : Fin 20) : Plaquette4D :=
  ((neighborIndex p).symm i).val

private noncomputable def edgeLetter {p q : Plaquette4D} (h : plaquetteAdj p q) :
    {i // nextFace p i = q} := by
  refine ⟨neighborIndex p ⟨q, (mem_plaquetteNeighbors p q).2 h⟩, ?_⟩
  simp [nextFace]

/-- Replay a word of local edge labels, retaining its visited plaquettes. -/
noncomputable def tourSupport (p : Plaquette4D) : List (Fin 20) → Finset Plaquette4D
  | [] => {p}
  | i :: w => insert p (tourSupport (nextFace p i) w)

private theorem root_in_tour (p : Plaquette4D) (w : List (Fin 20)) : p ∈ tourSupport p w := by
  cases w <;> simp [tourSupport]

/-- Splice the two letters for a new leaf at the first visit to its parent.
The return letter restores the base point for the suffix of the old tour. -/
private noncomputable def spliceLeaf {u v : Plaquette4D} (ha : plaquetteAdj u v) (w : List (Fin 20))
    (p : Plaquette4D) (hu : u ∈ tourSupport p w) :
    {w' : List (Fin 20) // w'.length = w.length + 2 ∧ tourSupport p w' = insert v (tourSupport p w)} := by
  induction w generalizing p with
  | nil =>
    have he : u = p := by simpa [tourSupport] using hu
    subst p
    obtain ⟨i, hi⟩ := edgeLetter ha
    obtain ⟨j, hj⟩ := edgeLetter (plaquetteAdj_symm ha)
    exact ⟨[i, j], rfl, by simp [tourSupport, hi, hj]⟩
  | cons k w ih =>
    by_cases he : u = p
    · subst p
      obtain ⟨i, hi⟩ := edgeLetter ha
      obtain ⟨j, hj⟩ := edgeLetter (plaquetteAdj_symm ha)
      refine ⟨i :: j :: k :: w, by simp, ?_⟩
      change insert u (insert (nextFace u i) (tourSupport _ (k :: w))) = _
      rw [hi, hj, Finset.insert_comm u v, Finset.insert_eq_of_mem (root_in_tour u _)]
    · have hu' : u ∈ tourSupport (nextFace p k) w := (Finset.mem_insert.1 hu).resolve_left he
      obtain ⟨w', hl, hs⟩ := ih _ hu'
      exact ⟨k :: w', by simp [hl], by simp only [tourSupport, hs, Finset.insert_comm p v]⟩

private noncomputable def animalTour {root A S} (h : IsPlaquetteAnimal root A S) :
    {w : List (Fin 20) // w.length = 2 * (S.card - 1) ∧ tourSupport root w = S} := by
  apply growAnimal h (P := fun T => {w : List (Fin 20) //
    w.length = 2 * (T.card - 1) ∧ tourSupport root w = T})
  · exact ⟨[], by simp, rfl⟩
  · rintro T u v hr hu hf ha ⟨w, hl, rfl⟩
    obtain ⟨w', hl', hs⟩ := spliceLeaf ha w root hu
    have hp := Finset.card_pos.mpr ⟨root, hr⟩
    exact ⟨w', by rw [Finset.card_insert_of_notMem hf]; omega, hs⟩

theorem plaquetteAnimal_distance {root q A S} (h : IsPlaquetteAnimal root A S) (hq : q ∈ S) :
    l1Dist4D root.base q.base ≤ 2 * (S.card - 1) := by
  apply growAnimal h (P := fun T => ∀ x ∈ T, l1Dist4D root.base x.base ≤ 2 * (T.card - 1))
    _ _ q hq
  · simp [l1Dist4D]
  · intro T u v hr hu hf ha ih x hx
    rw [Finset.card_insert_of_notMem hf]
    have hp := Finset.card_pos.mpr ⟨root, hr⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := l1Dist4D_triangle root.base u.base x.base
      have := plaquetteAdj_step ha
      have := ih u hu
      omega
    · have := ih x hx
      omega

/-- Fixed-length tour words for area `A`. -/
abbrev TourWord (A : ℕ) := Fin (2 * (A - 1)) → Fin 20

private noncomputable def encodedTour {root A S} (h : IsPlaquetteAnimal root A S) :
    {f : TourWord A // tourSupport root (List.ofFn f) = S} := by
  obtain ⟨w, hl, hs⟩ := animalTour h
  rw [h.2.1] at hl
  refine ⟨fun i => w.get (Fin.cast hl.symm i), ?_⟩
  rwa [← List.ofFn_congr hl w.get, List.ofFn_get]

/-- Encode an animal by the Euler tour of its rooted spanning tree. Decoding recovers the
visited set for any choices of frontier edges and local neighbor numbering. -/
noncomputable def animalEncoding (root : Plaquette4D) (A : ℕ) :
    {S // IsPlaquetteAnimal root A S} ↪ TourWord A where
  toFun s := (encodedTour s.property).val
  inj' := by
    intro s t he
    apply Subtype.ext
    exact (encodedTour s.property).property.symm.trans
      ((congrArg (fun w : TourWord A => tourSupport root (List.ofFn w)) he).trans
        (encodedTour t.property).property)

theorem animalEncoding_support {p A} (s : {S // IsPlaquetteAnimal p A S}) :
    tourSupport p (List.ofFn (animalEncoding p A s)) = s.val := (encodedTour s.property).property

instance rootedAnimalsFinite (root : Plaquette4D) (A : ℕ) :
    Finite {S // IsPlaquetteAnimal root A S} := Finite.of_injective _ (animalEncoding root A).injective

/-- Number of distinct rooted plaquette sets of the specified area. -/
noncomputable def surfaceAnimalCount (root : Plaquette4D) (A : ℕ) : ℕ :=
  Nat.card {S // IsPlaquetteAnimal root A S}

/-- Rooted animals of the specified area which also contain the second face. -/
noncomputable def connectingAnimalCount (p q : Plaquette4D) (A : ℕ) : ℕ :=
  Nat.card {S : {S // IsPlaquetteAnimal p A S} // q ∈ S.val}

/-- Two neighbor labels per edge of the spanning tree. -/
def K₄ : ℕ := 20 ^ 2

theorem surfaceAnimalCount_le_tour (p : Plaquette4D) (A : ℕ) :
    surfaceAnimalCount p A ≤ K₄ ^ (A - 1) := by
  have h := Nat.card_le_card_of_injective _ (animalEncoding p A).injective
  simpa [surfaceAnimalCount, TourWord, Nat.card_eq_fintype_card, K₄, pow_mul] using h

theorem surfaceAnimalCount_le_pow (p : Plaquette4D) (A : ℕ) : surfaceAnimalCount p A ≤ K₄ ^ A :=
  (surfaceAnimalCount_le_tour p A).trans (Nat.pow_le_pow_right (by decide : 0 < K₄) (by omega))

theorem surfaceAnimalCount_zero (p : Plaquette4D) : surfaceAnimalCount p 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨S, hp, hcard, _⟩
  exact (Finset.card_pos.mpr ⟨p, hp⟩).ne' hcard

theorem surfaceAnimalCount_one (p : Plaquette4D) : surfaceAnimalCount p 1 = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨{p}, by simp [IsPlaquetteAnimal, Relation.ReflTransGen.refl]⟩, ?_⟩
  rintro ⟨S, hp, hcard, _⟩
  obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hcard
  obtain rfl := Finset.mem_singleton.mp hp
  rfl

theorem connectingAnimalCount_le (p q : Plaquette4D) (A : ℕ) :
    connectingAnimalCount p q A ≤ surfaceAnimalCount p A :=
  Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

theorem connectingAnimalCount_zero_of_lt {p q : Plaquette4D} {A : ℕ}
    (hd : 2 * A < l1Dist4D p.base q.base + 2) : connectingAnimalCount p q A = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨⟨S, hs⟩, hq⟩
  change q ∈ S at hq
  have hdist := plaquetteAnimal_distance hs hq
  have hpos := Finset.card_pos.mpr ⟨q, hq⟩
  have harea := hs.2.1
  omega

/-! ## Geometric series and the inverse correlation length -/

/-- Sufficient radius of convergence supplied by the traversal bound. -/
noncomputable def beta0_4D : ℝ := 1 / (K₄ : ℝ)

theorem beta0_4D_pos : 0 < beta0_4D := by norm_num [beta0_4D, K₄]

/-- Exponential rate per unit of base-site ℓ¹ distance for the geometric majorant. -/
noncomputable def animalDecayRate (β : ℝ) : ℝ := -Real.log ((K₄ : ℝ) * β) / 2

/-- Geometric-tail amplitude, including the obligatory root plaquette. -/
noncomputable def clusterPrefactor (β : ℝ) : ℝ := ((K₄ : ℝ) * β) / (1 - (K₄ : ℝ) * β)

private theorem activity_pos {β : ℝ} (hβ : 0 < β) : 0 < (K₄ : ℝ) * β :=
  mul_pos (by norm_num [K₄]) hβ

private theorem activity_lt_one {β : ℝ} (hb : β < beta0_4D) : (K₄ : ℝ) * β < 1 := by
  simpa only [mul_comm β] using (lt_div_iff₀ (by norm_num [K₄] : 0 < (K₄ : ℝ))).1 hb

theorem animalDecayRate_pos {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) : 0 < animalDecayRate β :=
  div_pos (neg_pos.mpr (Real.log_neg (activity_pos hβ) (activity_lt_one hb))) (by norm_num)

theorem clusterPrefactor_pos {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) : 0 < clusterPrefactor β :=
  div_pos (activity_pos hβ) (sub_pos.mpr (activity_lt_one hb))

private theorem weight_le_geometric {c A : ℕ} {β : ℝ} (hc : c ≤ K₄ ^ A) (hβ : 0 ≤ β) :
    (c : ℝ) * β ^ A ≤ ((K₄ : ℝ) * β) ^ A := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hβ A)
  exact_mod_cast hc

theorem surfaceAnimal_summable (p : Plaquette4D) {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) :
    Summable (fun A : ℕ => (surfaceAnimalCount p A : ℝ) * β ^ A) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun A => weight_le_geometric (surfaceAnimalCount_le_pow p A) hβ.le)
    (summable_geometric_of_lt_one (activity_pos hβ).le (activity_lt_one hb))

theorem connectingAnimal_summable (p q : Plaquette4D) {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) :
    Summable (fun A : ℕ => (connectingAnimalCount p q A : ℝ) * β ^ A) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun A => weight_le_geometric ((connectingAnimalCount_le p q A).trans
      (surfaceAnimalCount_le_pow p A)) hβ.le)
    (summable_geometric_of_lt_one (activity_pos hβ).le (activity_lt_one hb))

private theorem geometric_tail_bound {f : ℕ → ℝ} {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hs : Summable f) (hbound : ∀ A, f A ≤ r ^ A) (L : ℕ) (hz : ∀ A < L, f A = 0) :
    ∑' A, f A ≤ (1 - r)⁻¹ * r ^ L := by
  have hg := summable_geometric_of_lt_one hr hr'
  rw [← hs.sum_add_tsum_nat_add L, Finset.sum_eq_zero (fun A hA => hz A (Finset.mem_range.mp hA)),
    zero_add]
  calc
    _ ≤ ∑' n : ℕ, r ^ (n + L) := ((summable_nat_add_iff L).2 hs).tsum_le_tsum
      (fun n => hbound (n + L)) ((summable_nat_add_iff L).2 hg)
    _ = _ := by simp only [pow_add, tsum_mul_right, tsum_geometric_of_lt_one hr hr']

theorem surfaceAnimal_tsum_le (p : Plaquette4D) {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) :
    ∑' A : ℕ, (surfaceAnimalCount p A : ℝ) * β ^ A ≤ ((K₄ : ℝ) * β) / (1 - (K₄ : ℝ) * β) := by
  simpa only [pow_one, div_eq_inv_mul] using geometric_tail_bound (activity_pos hβ).le
    (activity_lt_one hb) (surfaceAnimal_summable p hβ hb)
    (fun A => weight_le_geometric (surfaceAnimalCount_le_pow p A) hβ.le) 1
    (fun A hA => by
      obtain rfl : A = 0 := by omega
      simp [surfaceAnimalCount_zero])

/-- At base-site distance `d` the first possible area is at least
`1 + ⌈d / 2⌉`. Summing from this threshold retains the full exponential rate. -/
theorem connectingAnimal_exp_decay (p q : Plaquette4D) {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) :
    ∑' A : ℕ, (connectingAnimalCount p q A : ℝ) * β ^ A ≤
      clusterPrefactor β * Real.exp (-animalDecayRate β * (l1Dist4D p.base q.base : ℝ)) := by
  let d := l1Dist4D p.base q.base
  let n := (d + 1) / 2
  let r := (K₄ : ℝ) * β
  have hr : 0 < r := activity_pos hβ
  have hr' : r < 1 := activity_lt_one hb
  have htail := geometric_tail_bound hr.le hr' (connectingAnimal_summable p q hβ hb)
    (fun A => weight_le_geometric ((connectingAnimalCount_le p q A).trans
      (surfaceAnimalCount_le_pow p A)) hβ.le) (n + 1) (by
        intro A hA
        have h : 2 * A < d + 2 := by dsimp [n] at hA; omega
        simp [connectingAnimalCount_zero_of_lt h])
  have hd : (d : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show d ≤ 2 * n by dsimp [n]; omega)
  have hpow : r ^ n ≤ Real.exp (-animalDecayRate β * (d : ℝ)) := by
    rw [← Real.exp_log hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    change (n : ℝ) * Real.log r ≤ -(-Real.log r / 2) * (d : ℝ)
    nlinarith [mul_le_mul_of_nonpos_right hd (Real.log_neg hr hr').le]
  calc
    _ ≤ (1 - r)⁻¹ * r ^ (n + 1) := htail
    _ = clusterPrefactor β * r ^ n := by
      change _ = (r / (1 - r)) * _
      rw [pow_succ, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (clusterPrefactor_pos hβ hb).le

/-! ## From the fundamental heat-kernel activity to the lattice majorant -/

theorem su3HeatKernel_lt_radius_iff (gSq : ℝ) :
    su3HeatKernelWeight 1 0 gSq < beta0_4D ↔ (3 / 2) * Real.log (K₄ : ℝ) < gSq := by
  have hk : 0 < (K₄ : ℝ) := by norm_num [K₄]
  rw [su3HeatKernelWeight, su3StringTension_fund, beta0_4D, one_div, ← Real.exp_log hk,
    ← Real.exp_neg, Real.log_exp, Real.exp_lt_exp]
  constructor <;> intro h <;> linarith

/-- Convergence and spatial decay for the two counting series at one activity. -/
structure ClusterEstimates (β : ℝ) : Prop where
  rate_pos : 0 < animalDecayRate β
  prefactor_pos : 0 < clusterPrefactor β
  rooted_summable : ∀ p, Summable (fun A : ℕ => (surfaceAnimalCount p A : ℝ) * β ^ A)
  rooted_bound : ∀ p, ∑' A : ℕ, (surfaceAnimalCount p A : ℝ) * β ^ A ≤ clusterPrefactor β
  connecting_summable : ∀ p q, Summable (fun A : ℕ => (connectingAnimalCount p q A : ℝ) * β ^ A)
  decay : ∀ p q, ∑' A : ℕ, (connectingAnimalCount p q A : ℝ) * β ^ A ≤
    clusterPrefactor β * Real.exp (-animalDecayRate β * (l1Dist4D p.base q.base : ℝ))

theorem clusterEstimates_of_lt_radius {β : ℝ} (hβ : 0 < β) (hb : β < beta0_4D) :
    ClusterEstimates β :=
  ⟨animalDecayRate_pos hβ hb, clusterPrefactor_pos hβ hb, fun p => surfaceAnimal_summable p hβ hb,
   fun p => surfaceAnimal_tsum_le p hβ hb, fun p q => connectingAnimal_summable p q hβ hb,
   fun p q => connectingAnimal_exp_decay p q hβ hb⟩

/-- Sharp Casimir thresholds and planar tension ratio, together with convergence
and positive exponential decay rate for a plaquette-animal majorant of activity `β`.
The last clause substitutes the two-dimensional planar heat-kernel weight as a scalar
activity parameter into the four-dimensional plaquette-animal majorant. -/
theorem su3_casimir_gaps_and_plaquette_animal_majorant {β gSq : ℝ} (hβ : 0 < β)
    (hb : β < beta0_4D) (hg : 0 < gSq) :
    (∀ p q : ℕ, (p, q) ≠ (0, 0) → 4 / 3 ≤ su3Casimir p q) ∧ su3Casimir 1 0 = 4 / 3 ∧
    (∀ p q : ℕ, (p, q) ≠ (0, 0) → IsZeroTriality p q → 3 ≤ su3Casimir p q) ∧
    su3Casimir 1 1 = 3 ∧ su3StringTension 1 1 gSq / su3StringTension 1 0 gSq = 9 / 4 ∧
    ClusterEstimates β ∧ ((3 / 2) * Real.log (K₄ : ℝ) < gSq →
      ClusterEstimates (su3HeatKernelWeight 1 0 gSq)) :=
  ⟨fun _ _ => su3Casimir_gap, su3Casimir_fund, fun _ _ => su3Casimir_zeroTriality_gap,
   su3Casimir_adj, su3StringTension_adj_div_fund hg.ne', clusterEstimates_of_lt_radius hβ hb,
   fun h => clusterEstimates_of_lt_radius (Real.exp_pos _) ((su3HeatKernel_lt_radius_iff gSq).2 h)⟩

end YangMillsSU3AndCluster
