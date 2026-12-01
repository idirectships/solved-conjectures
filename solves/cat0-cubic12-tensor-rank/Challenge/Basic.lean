/-! Intrinsic CAT(0) CN4 lemmas, 12-vertex cubic graphs, strict Zhou drops, conditional links.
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

/-! ### Seven cubic graphs on `Fin 12` -/

def tietze_edges : List (Nat × Nat) :=
  [(0, 5), (0, 10), (0, 11), (1, 2), (1, 6), (1, 10), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9), (4, 11), (5, 7), (5, 8), (6, 8), (6, 9), (7, 9), (10, 11)]
def tietze : Fin 12 → Fin 12 → Bool := ofEdges 12 tietze_edges
theorem tietze_edge_list_count : tietze_edges.length = 18 := by decide
theorem tietze_edge_count : ordered 12 tietze = 2 * 18 := by decide
theorem tietze_three_regular : ∀ v, degree 12 tietze v = 3 := by decide
theorem tietze_symm : ∀ a b, tietze a b = tietze b a := by decide
theorem tietze_irrefl : ∀ a, tietze a a = false := by decide

def durer_edges : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 6), (1, 2), (1, 7), (2, 3), (2, 8), (3, 4), (3, 9), (4, 5), (4, 10), (5, 11), (6, 8), (6, 10), (7, 9), (7, 11), (8, 10), (9, 11)]
def durer : Fin 12 → Fin 12 → Bool := ofEdges 12 durer_edges
theorem durer_edge_list_count : durer_edges.length = 18 := by decide
theorem durer_edge_count : ordered 12 durer = 2 * 18 := by decide
theorem durer_three_regular : ∀ v, degree 12 durer v = 3 := by decide
theorem durer_symm : ∀ a b, durer a b = durer b a := by decide
theorem durer_irrefl : ∀ a, durer a a = false := by decide

def trunctet_edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 6), (2, 9), (3, 4), (3, 5), (4, 5), (4, 7), (5, 10), (6, 7), (6, 8), (7, 8), (8, 11), (9, 10), (9, 11), (10, 11)]
def trunctet : Fin 12 → Fin 12 → Bool := ofEdges 12 trunctet_edges
theorem trunctet_edge_list_count : trunctet_edges.length = 18 := by decide
theorem trunctet_edge_count : ordered 12 trunctet = 2 * 18 := by decide
theorem trunctet_three_regular : ∀ v, degree 12 trunctet v = 3 := by decide
theorem trunctet_symm : ∀ a b, trunctet a b = trunctet b a := by decide
theorem trunctet_irrefl : ∀ a, trunctet a a = false := by decide

def frucht_edges : List (Nat × Nat) :=
  [(0, 1), (0, 7), (0, 11), (1, 2), (1, 11), (2, 3), (2, 10), (3, 4), (3, 5), (4, 5), (4, 9), (5, 6), (6, 7), (6, 8), (7, 8), (8, 9), (9, 10), (10, 11)]
def frucht : Fin 12 → Fin 12 → Bool := ofEdges 12 frucht_edges
theorem frucht_edge_list_count : frucht_edges.length = 18 := by decide
theorem frucht_edge_count : ordered 12 frucht = 2 * 18 := by decide
theorem frucht_three_regular : ∀ v, degree 12 frucht v = 3 := by decide
theorem frucht_symm : ∀ a b, frucht a b = frucht b a := by decide
theorem frucht_irrefl : ∀ a, frucht a a = false := by decide

def franklin_edges : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 11), (1, 2), (1, 8), (2, 3), (2, 7), (3, 4), (3, 10), (4, 5), (4, 9), (5, 6), (6, 7), (6, 11), (7, 8), (8, 9), (9, 10), (10, 11)]
def franklin : Fin 12 → Fin 12 → Bool := ofEdges 12 franklin_edges
theorem franklin_edge_list_count : franklin_edges.length = 18 := by decide
theorem franklin_edge_count : ordered 12 franklin = 2 * 18 := by decide
theorem franklin_three_regular : ∀ v, degree 12 franklin v = 3 := by decide
theorem franklin_symm : ∀ a b, franklin a b = franklin b a := by decide
theorem franklin_irrefl : ∀ a, franklin a a = false := by decide

def prism6_edges : List (Nat × Nat) :=
  [(0, 1), (0, 5), (0, 6), (1, 2), (1, 7), (2, 3), (2, 8), (3, 4), (3, 9), (4, 5), (4, 10), (5, 11), (6, 7), (6, 11), (7, 8), (8, 9), (9, 10), (10, 11)]
def prism6 : Fin 12 → Fin 12 → Bool := ofEdges 12 prism6_edges
theorem prism6_edge_list_count : prism6_edges.length = 18 := by decide
theorem prism6_edge_count : ordered 12 prism6 = 2 * 18 := by decide
theorem prism6_three_regular : ∀ v, degree 12 prism6 v = 3 := by decide
theorem prism6_symm : ∀ a b, prism6 a b = prism6 b a := by decide
theorem prism6_irrefl : ∀ a, prism6 a a = false := by decide

def bidiakis_edges : List (Nat × Nat) :=
  [(0, 1), (0, 6), (0, 11), (1, 2), (1, 5), (2, 3), (2, 10), (3, 4), (3, 9), (4, 5), (4, 8), (5, 6), (6, 7), (7, 8), (7, 11), (8, 9), (9, 10), (10, 11)]
def bidiakis : Fin 12 → Fin 12 → Bool := ofEdges 12 bidiakis_edges
theorem bidiakis_edge_list_count : bidiakis_edges.length = 18 := by decide
theorem bidiakis_edge_count : ordered 12 bidiakis = 2 * 18 := by decide
theorem bidiakis_three_regular : ∀ v, degree 12 bidiakis v = 3 := by decide
theorem bidiakis_symm : ∀ a b, bidiakis a b = bidiakis b a := by decide
theorem bidiakis_irrefl : ∀ a, bidiakis a a = false := by decide

/-! ### Strict drops below Zhou (Zhou rationals are `Unverified` LP guesses; see summary) -/
def zhou_tietze : Rat := 5887 / 390
def zhou_durer : Rat := 28449 / 1976
def zhou_trunctet : Rat := 5955 / 419
theorem tietze_drop : (1509 / 100 : Rat) < zhou_tietze := by unfold zhou_tietze; grind
theorem durer_drop : (1439 / 100 : Rat) < zhou_durer := by unfold zhou_durer; grind
theorem trunctet_drop : (1421 / 100 : Rat) < zhou_trunctet := by unfold zhou_trunctet; grind
theorem tietze_drop_nat : (1509 : Nat) * 390 < 5887 * 100 := by decide
theorem durer_drop_nat : (1439 : Nat) * 1976 < 28449 * 100 := by decide
theorem trunctet_drop_nat : (1421 : Nat) * 419 < 5955 * 100 := by decide

/-! ### Conditional links (external axioms: B&B certificates, CAT(0) Thm 2.3, Zhou Thm 2.2) -/
/-- CN4 relaxation value of a graph (paper definition; abstract here). -/
axiom cn4Value : List (Nat × Nat) → Rat
/-- True Zhou copositive-relaxation value (abstract here). -/
axiom zhouValue : List (Nat × Nat) → Rat
/-- External: exact-rational B&B certificates. -/
axiom bb_tietze : cn4Value tietze_edges ≤ 1509 / 100
axiom bb_durer : cn4Value durer_edges ≤ 1439 / 100
axiom bb_trunctet : cn4Value trunctet_edges ≤ 1421 / 100
/-- External: Zhou Thm 2.2 values (LP-guess rationals, unverified). -/
axiom zhou_thm_2_2_tietze : zhouValue tietze_edges = zhou_tietze
axiom zhou_thm_2_2_durer : zhouValue durer_edges = zhou_durer
axiom zhou_thm_2_2_trunctet : zhouValue trunctet_edges = zhou_trunctet
/-- External: CAT(0) Thm 2.3 — the CN4 value upper-bounds the optimum, so a CN4 bound below Zhou is a strict improvement. -/
axiom cat0_thm_2_3 : ∀ E, cn4Value E ≤ zhouValue E

theorem tietze_strict : cn4Value tietze_edges < zhouValue tietze_edges := by
  rw [zhou_thm_2_2_tietze]; have := bb_tietze; have := tietze_drop; grind
theorem durer_strict : cn4Value durer_edges < zhouValue durer_edges := by
  rw [zhou_thm_2_2_durer]; have := bb_durer; have := durer_drop; grind
theorem trunctet_strict : cn4Value trunctet_edges < zhouValue trunctet_edges := by
  rw [zhou_thm_2_2_trunctet]; have := bb_trunctet; have := trunctet_drop; grind

end Challenge

#print axioms Challenge.euler_identity
#print axioms Challenge.euler_planar
#print axioms Challenge.reshetnyak_euler
#print axioms Challenge.cn_four_point
#print axioms Challenge.sq_triangle_step
#print axioms Challenge.tietze_edge_list_count
#print axioms Challenge.tietze_edge_count
#print axioms Challenge.tietze_three_regular
#print axioms Challenge.tietze_symm
#print axioms Challenge.tietze_irrefl
#print axioms Challenge.durer_edge_list_count
#print axioms Challenge.durer_edge_count
#print axioms Challenge.durer_three_regular
#print axioms Challenge.durer_symm
#print axioms Challenge.durer_irrefl
#print axioms Challenge.trunctet_edge_list_count
#print axioms Challenge.trunctet_edge_count
#print axioms Challenge.trunctet_three_regular
#print axioms Challenge.trunctet_symm
#print axioms Challenge.trunctet_irrefl
#print axioms Challenge.frucht_edge_list_count
#print axioms Challenge.frucht_edge_count
#print axioms Challenge.frucht_three_regular
#print axioms Challenge.frucht_symm
#print axioms Challenge.frucht_irrefl
#print axioms Challenge.franklin_edge_list_count
#print axioms Challenge.franklin_edge_count
#print axioms Challenge.franklin_three_regular
#print axioms Challenge.franklin_symm
#print axioms Challenge.franklin_irrefl
#print axioms Challenge.prism6_edge_list_count
#print axioms Challenge.prism6_edge_count
#print axioms Challenge.prism6_three_regular
#print axioms Challenge.prism6_symm
#print axioms Challenge.prism6_irrefl
#print axioms Challenge.bidiakis_edge_list_count
#print axioms Challenge.bidiakis_edge_count
#print axioms Challenge.bidiakis_three_regular
#print axioms Challenge.bidiakis_symm
#print axioms Challenge.bidiakis_irrefl
#print axioms Challenge.tietze_drop
#print axioms Challenge.durer_drop
#print axioms Challenge.trunctet_drop
#print axioms Challenge.tietze_drop_nat
#print axioms Challenge.durer_drop_nat
#print axioms Challenge.trunctet_drop_nat
#print axioms Challenge.tietze_strict
#print axioms Challenge.durer_strict
#print axioms Challenge.trunctet_strict
