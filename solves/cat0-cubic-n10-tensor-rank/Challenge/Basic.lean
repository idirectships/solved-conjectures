/-! Euler 4-point inequality, CAT(0) four-point step, and the Petersen graph P10 facts.
Core Lean only (no Mathlib). Planar points have integer coordinates; the identity is a polynomial
identity over any commutative ring, so the same proof pattern applies to any ordered field. -/
namespace Challenge

/-- Squared Euclidean distance in the plane (integer coordinates). -/
def d2 (p q : Int × Int) : Int := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Exact identity: RHS - LHS = ‖a - b + c - d‖². -/
theorem euler_identity (a b c d : Int × Int) :
    (d2 a b + d2 b c + d2 c d + d2 d a) - (d2 a c + d2 b d)
      = (a.1 - b.1 + c.1 - d.1) ^ 2 + (a.2 - b.2 + c.2 - d.2) ^ 2 := by
  unfold d2; grind

/-- Planar Euler 4-point inequality. -/
theorem euler_planar (a b c d : Int × Int) :
    d2 a c + d2 b d ≤ d2 a b + d2 b c + d2 c d + d2 d a := by
  have h := euler_identity a b c d
  have h1 : 0 ≤ (a.1 - b.1 + c.1 - d.1) ^ 2 := Int.sq_nonneg _
  have h2 : 0 ≤ (a.2 - b.2 + c.2 - d.2) ^ 2 := Int.sq_nonneg _
  grind

/-- Reshetnyak majorization step: if a 4-cycle in a metric space (squared distances `D`) is
majorized by a planar quadrilateral (same sides, planar diagonals at least as long), the
Euler 4-point inequality holds for the original distances. -/
theorem reshetnyak_euler (Dab Dbc Dcd Dda Dac Dbd : Int) (a b c d : Int × Int)
    (hab : Dab = d2 a b) (hbc : Dbc = d2 b c) (hcd : Dcd = d2 c d) (hda : Dda = d2 d a)
    (hac : Dac ≤ d2 a c) (hbd : Dbd ≤ d2 b d) :
    Dac + Dbd ≤ Dab + Dbc + Dcd + Dda := by
  have := euler_planar a b c d
  grind

/-- Intrinsic CAT(0) (Bruhat–Tits CN) 4-point inequality, in squared distances; no majorization.
`m` is the midpoint of `a c`, so `d(a,m)^2 = d(a,c)^2/4`. Hypotheses:
`hb`, `hd`: CN inequality at `b` and `d` against the geodesic `[a,c]`;
`hbd`: `d(b,d)^2 ≤ 2 d(b,m)^2 + 2 d(d,m)^2` (triangle inequality through `m` plus `(x+y)^2 ≤ 2x^2+2y^2`). -/
theorem cn_four_point (dab dbc dcd dda dac dbd dbm ddm : Rat)
    (hb : dbm ≤ dab / 2 + dbc / 2 - dac / 4)
    (hd : ddm ≤ dda / 2 + dcd / 2 - dac / 4)
    (hbd : dbd ≤ 2 * dbm + 2 * ddm) :
    dac + dbd ≤ dab + dbc + dcd + dda := by grind

/-- The triangle-inequality step feeding `hbd`: `z ≤ x + y`, `0 ≤ z` gives `z^2 ≤ 2x^2 + 2y^2`. -/
theorem sq_triangle_step (x y z : Rat) (hz : 0 ≤ z) (h : z ≤ x + y) :
    z ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h1 : 0 ≤ (x + y - z) * (x + y + z) :=
    Rat.mul_nonneg (by grind) (by grind)
  have h2 : 0 ≤ (x - y) * (x - y) := by
    rcases (Rat.le_total : 0 ≤ x - y ∨ x - y ≤ 0) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ -(x - y) by grind) (show 0 ≤ -(x - y) by grind)
      grind
  grind

/-! ### Petersen graph P10 on `Fin 10`
Outer 5-cycle `0-1-2-3-4-0`, spokes `i-(i+5)`, inner pentagram `5-7-9-6-8-5`. -/

/-- The 15 undirected edges. -/
def edges : List (Nat × Nat) :=
  [(0,1),(1,2),(2,3),(3,4),(4,0),
   (0,5),(1,6),(2,7),(3,8),(4,9),
   (5,7),(7,9),(9,6),(6,8),(8,5)]

def adj (a b : Fin 10) : Bool :=
  edges.any fun e => (e.1 == a.val && e.2 == b.val) || (e.1 == b.val && e.2 == a.val)

def degree (v : Fin 10) : Nat := (List.finRange 10).countP fun w => adj v w

theorem petersen_edge_count : edges.length = 15 := by decide
theorem petersen_edges_distinct : edges.Nodup := by decide
theorem petersen_edges_in_range : ∀ e ∈ edges, e.1 < 10 ∧ e.2 < 10 ∧ e.1 ≠ e.2 := by decide
theorem petersen_adj_edge_count :
    ((List.finRange 10).flatMap fun a => (List.finRange 10).filter fun b => adj a b).length = 30 := by
  decide
theorem petersen_three_regular : ∀ v : Fin 10, degree v = 3 := by decide
theorem petersen_triangle_free :
    ∀ a b c : Fin 10, ¬ (adj a b = true ∧ adj b c = true ∧ adj c a = true) := by decide
theorem petersen_c4_free :
    ∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      ¬ (adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) := by decide
/-- Girth exactly 5: there is a 5-cycle `0-1-2-3-4`. -/
theorem petersen_has_c5 :
    adj 0 1 = true ∧ adj 1 2 = true ∧ adj 2 3 = true ∧ adj 3 4 = true ∧ adj 4 0 = true := by decide

/-- Cut size of the 2-colouring given by the bits of `m`. -/
def cut (m : Nat) : Nat :=
  edges.countP fun e => m.testBit e.1 != m.testBit e.2

/-- Witness: `{0,2,8,9,...}`-style colouring found by search, cut = 12. -/
def witness : Nat := 116

theorem petersen_maxcut_witness : 12 ≤ cut witness := by decide
theorem petersen_maxcut_exact_le : ∀ m < 1024, cut m ≤ 12 := by decide +kernel
theorem petersen_maxcut_exact : (∃ m < 1024, cut m = 12) ∧ (∀ m < 1024, cut m ≤ 12) :=
  ⟨⟨witness, by decide, by decide⟩, petersen_maxcut_exact_le⟩

theorem petersen_bound_strict : (49 : Nat) * 2 < 25 * 4 := by decide
theorem petersen_gap_quarter : (25 : Nat) * 4 - 49 * 2 = 2 := by decide

end Challenge


#print axioms Challenge.euler_identity
#print axioms Challenge.euler_planar
#print axioms Challenge.reshetnyak_euler
#print axioms Challenge.petersen_edge_count
#print axioms Challenge.petersen_edges_distinct
#print axioms Challenge.petersen_edges_in_range
#print axioms Challenge.petersen_adj_edge_count
#print axioms Challenge.petersen_three_regular
#print axioms Challenge.petersen_triangle_free
#print axioms Challenge.petersen_c4_free
#print axioms Challenge.petersen_has_c5
#print axioms Challenge.petersen_maxcut_witness
#print axioms Challenge.petersen_maxcut_exact_le
#print axioms Challenge.petersen_maxcut_exact
#print axioms Challenge.petersen_bound_strict
#print axioms Challenge.petersen_gap_quarter
#print axioms Challenge.cn_four_point
#print axioms Challenge.sq_triangle_step
