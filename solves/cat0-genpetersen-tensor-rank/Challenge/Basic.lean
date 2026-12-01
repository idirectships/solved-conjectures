/-! Intrinsic CAT(0) CN4 lemmas, generalized Petersen / Heawood cubic graphs, strict Zhou drops, conditional links.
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

/-! ### Cubic graphs on `Fin n` via explicit edge lists -/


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


/-! ### Four cubic graphs: GP(7,2), Heawood on `Fin 14`; GP(8,2), GP(8,3) on `Fin 16` -/

def gp72_edges : List (Nat × Nat) :=
  [(0, 1), (0, 6), (0, 7), (1, 2), (1, 8), (2, 3), (2, 9), (3, 4), (3, 10), (4, 5), (4, 11), (5, 6), (5, 12), (6, 13), (7, 9), (7, 12), (8, 10), (8, 13), (9, 11), (10, 12), (11, 13)]
def gp72 : Fin 14 → Fin 14 → Bool := ofEdges 14 gp72_edges
theorem gp72_edge_list_count : gp72_edges.length = 21 := by decide
theorem gp72_edge_count : ordered 14 gp72 = 2 * 21 := by decide
theorem gp72_three_regular : ∀ v, degree 14 gp72 v = 3 := by decide
theorem gp72_symm : ∀ a b, gp72 a b = gp72 b a := by decide
theorem gp72_irrefl : ∀ a, gp72 a a = false := by decide

def heawood_edges : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 13), (1, 2), (1, 10), (2, 3), (2, 7), (3, 4), (3, 12), (4, 5), (4, 9), (5, 6), (6, 7), (6, 11), (7, 8), (8, 9), (8, 13), (9, 10), (10, 11), (11, 12), (12, 13)]
def heawood : Fin 14 → Fin 14 → Bool := ofEdges 14 heawood_edges
theorem heawood_edge_list_count : heawood_edges.length = 21 := by decide
theorem heawood_edge_count : ordered 14 heawood = 2 * 21 := by decide
theorem heawood_three_regular : ∀ v, degree 14 heawood v = 3 := by decide
theorem heawood_symm : ∀ a b, heawood a b = heawood b a := by decide
theorem heawood_irrefl : ∀ a, heawood a a = false := by decide

def gp82_edges : List (Nat × Nat) :=
  [(0, 1), (0, 7), (0, 8), (1, 2), (1, 9), (2, 3), (2, 10), (3, 4), (3, 11), (4, 5), (4, 12), (5, 6), (5, 13), (6, 7), (6, 14), (7, 15), (8, 10), (8, 14), (9, 11), (9, 15), (10, 12), (11, 13), (12, 14), (13, 15)]
def gp82 : Fin 16 → Fin 16 → Bool := ofEdges 16 gp82_edges
theorem gp82_edge_list_count : gp82_edges.length = 24 := by decide
theorem gp82_edge_count : ordered 16 gp82 = 2 * 24 := by decide
theorem gp82_three_regular : ∀ v, degree 16 gp82 v = 3 := by decide
theorem gp82_symm : ∀ a b, gp82 a b = gp82 b a := by decide
theorem gp82_irrefl : ∀ a, gp82 a a = false := by decide

def gp83_edges : List (Nat × Nat) :=
  [(0, 1), (0, 7), (0, 8), (1, 2), (1, 9), (2, 3), (2, 10), (3, 4), (3, 11), (4, 5), (4, 12), (5, 6), (5, 13), (6, 7), (6, 14), (7, 15), (8, 11), (8, 13), (9, 12), (9, 14), (10, 13), (10, 15), (11, 14), (12, 15)]
def gp83 : Fin 16 → Fin 16 → Bool := ofEdges 16 gp83_edges
theorem gp83_edge_list_count : gp83_edges.length = 24 := by decide
theorem gp83_edge_count : ordered 16 gp83 = 2 * 24 := by decide
theorem gp83_three_regular : ∀ v, degree 16 gp83 v = 3 := by decide
theorem gp83_symm : ∀ a b, gp83 a b = gp83 b a := by decide
theorem gp83_irrefl : ∀ a, gp83 a a = false := by decide

/-! ### Strict drops against the exact proven witness lower bounds -/

/-- Exact witness `sum_E P` (verified strictly copositive in `GP72_witness_verification.txt`). -/
def W_gp72 : Rat := 546874568375541 / 31250000000000
def cn4_gp72 : Rat := 349 / 20
theorem gp72_drop : cn4_gp72 < W_gp72 := by unfold cn4_gp72 W_gp72; grind
theorem gp72_drop_nat : 349 * 31250000000000 < 546874568375541 * 20 := by decide

/-- Exact witness `sum_E P` (verified strictly copositive in `GP82_witness_verification.txt`). -/
def W_gp82 : Rat := 4056935974064769 / 200000000000000
def cn4_gp82 : Rat := 507 / 25
theorem gp82_drop : cn4_gp82 < W_gp82 := by unfold cn4_gp82 W_gp82; grind
theorem gp82_drop_nat : 507 * 200000000000000 < 4056935974064769 * 25 := by decide

/-! ### Conditional links (named external axioms) -/
/-- CN4 relaxation value (abstract). -/
axiom cn4Value : List (Nat × Nat) → Rat
/-- True Zhou copositive-relaxation value (abstract). -/
axiom zhouValue : List (Nat × Nat) → Rat
/-- External: exact-rational B&B certificates (`GP*_cert_data.txt.gz`). -/
axiom bb_gp72 : cn4Value gp72_edges ≤ 349 / 20
axiom bb_gp82 : cn4Value gp82_edges ≤ 507 / 25
/-- External: Zhou Thm 2.2 — the Zhou value is at least `sum_E P` of any strictly copositive triangle-feasible `P`. -/
axiom zhou_thm_2_2_gp72 : W_gp72 ≤ zhouValue gp72_edges
axiom zhou_thm_2_2_gp82 : W_gp82 ≤ zhouValue gp82_edges
/-- External: CAT(0) Thm 2.3 (declared; not needed by the two proofs below). -/
axiom cat0_thm_2_3 : ∀ E, cn4Value E ≤ zhouValue E

theorem gp72_strict : cn4Value gp72_edges < zhouValue gp72_edges := by
  have := bb_gp72; have := zhou_thm_2_2_gp72; have := gp72_drop
  unfold cn4_gp72 W_gp72 at *; grind
theorem gp82_strict : cn4Value gp82_edges < zhouValue gp82_edges := by
  have := bb_gp82; have := zhou_thm_2_2_gp82; have := gp82_drop
  unfold cn4_gp82 W_gp82 at *; grind

end Challenge

#print axioms Challenge.euler_identity
#print axioms Challenge.euler_planar
#print axioms Challenge.reshetnyak_euler
#print axioms Challenge.cn_four_point
#print axioms Challenge.sq_triangle_step
#print axioms Challenge.gp72_edge_list_count
#print axioms Challenge.gp72_edge_count
#print axioms Challenge.gp72_three_regular
#print axioms Challenge.gp72_symm
#print axioms Challenge.gp72_irrefl
#print axioms Challenge.heawood_edge_list_count
#print axioms Challenge.heawood_edge_count
#print axioms Challenge.heawood_three_regular
#print axioms Challenge.heawood_symm
#print axioms Challenge.heawood_irrefl
#print axioms Challenge.gp82_edge_list_count
#print axioms Challenge.gp82_edge_count
#print axioms Challenge.gp82_three_regular
#print axioms Challenge.gp82_symm
#print axioms Challenge.gp82_irrefl
#print axioms Challenge.gp83_edge_list_count
#print axioms Challenge.gp83_edge_count
#print axioms Challenge.gp83_three_regular
#print axioms Challenge.gp83_symm
#print axioms Challenge.gp83_irrefl
#print axioms Challenge.gp72_drop
#print axioms Challenge.gp72_drop_nat
#print axioms Challenge.gp82_drop
#print axioms Challenge.gp82_drop_nat
#print axioms Challenge.gp72_strict
#print axioms Challenge.gp82_strict
