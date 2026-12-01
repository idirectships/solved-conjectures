/-! Intrinsic CAT(0) lemmas, strict rational bounds, and strongly regular / circulant graph facts.
Core Lean only (no Mathlib). -/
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

/-! ### Strict rational improvements (cross-multiplied; `a/b < c/d` as `a*d < c*b`)
CN4 upper bound versus (i) the verified Zhou witness objective and (ii) the rational guess for Zhou. -/
theorem q7_1_bound_vs_witness : (51 : Nat) * 50000000000000 < 510415932584257 * 5 := by decide
theorem q7_1_bound_vs_guess : (51 : Nat) * 24 < 245 * 5 := by decide
theorem q9_15_bound_vs_witness : (2833 : Nat) * 12500000000000 < 177131530868517 * 200 := by decide
theorem q9_15_bound_vs_guess : (2833 : Nat) * 40 < 567 * 200 := by decide
theorem q9_1_bound_vs_witness : (707 : Nat) * 12500000000000 < 176830381169667 * 50 := by decide
theorem q9_1_bound_vs_guess : (707 : Nat) * 1000 < 14146 * 50 := by decide

/-! ### Quartic graphs on `Fin n` via explicit edge lists -/


/-- Number of ordered adjacent pairs (= 2 × edges). -/
def ordered (n : Nat) (adj : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap fun a => (List.finRange n).filter fun b => adj a b).length

def degree (n : Nat) (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP fun w => adj v w

/-- Common neighbours of `a` and `b`. -/
def common (n : Nat) (adj : Fin n → Fin n → Bool) (a b : Fin n) : Nat :=
  (List.finRange n).countP fun w => adj a w && adj w b

/-- Adjacency from an undirected edge list. -/
def ofEdges (n : Nat) (E : List (Nat × Nat)) (a b : Fin n) : Bool :=
  E.contains (a.val, b.val) || E.contains (b.val, a.val)

def q7_1_edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
def q7_1 : Fin 7 → Fin 7 → Bool := ofEdges 7 q7_1_edges
theorem q7_1_edge_list_count : q7_1_edges.length = 14 := by decide
theorem q7_1_edge_count : ordered 7 q7_1 = 2 * 14 := by decide
theorem q7_1_four_regular : ∀ v, degree 7 q7_1 v = 4 := by decide
theorem q7_1_symm : ∀ a b, q7_1 a b = q7_1 b a := by decide
theorem q7_1_irrefl : ∀ a, q7_1 a a = false := by decide

def q9_15_edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 5), (1, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (4, 5), (4, 7), (4, 8), (5, 8), (6, 7), (6, 8)]
def q9_15 : Fin 9 → Fin 9 → Bool := ofEdges 9 q9_15_edges
theorem q9_15_edge_list_count : q9_15_edges.length = 18 := by decide
theorem q9_15_edge_count : ordered 9 q9_15 = 2 * 18 := by decide
theorem q9_15_four_regular : ∀ v, degree 9 q9_15 v = 4 := by decide
theorem q9_15_symm : ∀ a b, q9_15 a b = q9_15 b a := by decide
theorem q9_15_irrefl : ∀ a, q9_15 a a = false := by decide

def q9_1_edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 5), (2, 6), (3, 5), (3, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
def q9_1 : Fin 9 → Fin 9 → Bool := ofEdges 9 q9_1_edges
theorem q9_1_edge_list_count : q9_1_edges.length = 18 := by decide
theorem q9_1_edge_count : ordered 9 q9_1 = 2 * 18 := by decide
theorem q9_1_four_regular : ∀ v, degree 9 q9_1 v = 4 := by decide
theorem q9_1_symm : ∀ a b, q9_1 a b = q9_1 b a := by decide
theorem q9_1_irrefl : ∀ a, q9_1 a a = false := by decide

end Challenge

#print axioms Challenge.euler_identity
#print axioms Challenge.euler_planar
#print axioms Challenge.reshetnyak_euler
#print axioms Challenge.cn_four_point
#print axioms Challenge.sq_triangle_step
#print axioms Challenge.q7_1_bound_vs_witness
#print axioms Challenge.q7_1_bound_vs_guess
#print axioms Challenge.q9_15_bound_vs_witness
#print axioms Challenge.q9_15_bound_vs_guess
#print axioms Challenge.q9_1_bound_vs_witness
#print axioms Challenge.q9_1_bound_vs_guess
#print axioms Challenge.q7_1_edge_list_count
#print axioms Challenge.q7_1_edge_count
#print axioms Challenge.q7_1_four_regular
#print axioms Challenge.q7_1_symm
#print axioms Challenge.q7_1_irrefl
#print axioms Challenge.q9_15_edge_list_count
#print axioms Challenge.q9_15_edge_count
#print axioms Challenge.q9_15_four_regular
#print axioms Challenge.q9_15_symm
#print axioms Challenge.q9_15_irrefl
#print axioms Challenge.q9_1_edge_list_count
#print axioms Challenge.q9_1_edge_count
#print axioms Challenge.q9_1_four_regular
#print axioms Challenge.q9_1_symm
#print axioms Challenge.q9_1_irrefl
