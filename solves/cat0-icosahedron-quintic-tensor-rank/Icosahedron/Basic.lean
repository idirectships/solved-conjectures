/-! Intrinsic CAT(0) CN4 lemmas, the Platonic icosahedron (5-regular), strict Zhou drop, conditional links.
Core Lean only (no Mathlib). -/
namespace Icosahedron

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

/-! ### Graphs on `Fin n` via explicit edge lists -/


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


/-! ### Platonic icosahedron on `Fin 12` (edge list from `Icosahedron_cert.txt`) -/

def ico_edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 5), (1, 6), (1, 10), (2, 3), (2, 6), (2, 7), (3, 4), (3, 7), (3, 8), (4, 5), (4, 8), (4, 9), (5, 9), (5, 10), (6, 7), (6, 10), (7, 8), (8, 9), (9, 10), (6, 11), (7, 11), (8, 11), (9, 11), (10, 11)]
def ico : Fin 12 → Fin 12 → Bool := ofEdges 12 ico_edges
theorem ico_edge_list_count : ico_edges.length = 30 := by decide
theorem ico_edge_count : ordered 12 ico = 60 := by decide
theorem ico_five_regular : ∀ v, degree 12 ico v = 5 := by decide
theorem ico_symm : ∀ a b, ico a b = ico b a := by decide
theorem ico_irrefl : ∀ a, ico a a = false := by decide

/-! ### Strict drop against the exact proven witness `sum_E P` -/

/-- Exact witness `sum_E P` (verified strictly copositive on all 4095 supports in
`Icosahedron_witness_verification.txt`). -/
def W_ico : Rat := 1049897287 / 50000000
def cn4_ico : Rat := 2099 / 100
theorem ico_drop : cn4_ico < W_ico := by unfold cn4_ico W_ico; grind
theorem ico_drop_nat : 2099 * 50000000 < 1049897287 * 100 := by decide

/-! ### Conditional link (named external axioms) -/
/-- CN4 relaxation value (abstract). -/
axiom cn4Value : List (Nat × Nat) → Rat
/-- True Zhou copositive-relaxation value (abstract). -/
axiom zhouValue : List (Nat × Nat) → Rat
/-- External: exact-rational B&B certificate (`Icosahedron_cert.txt`). -/
axiom bb_ico : cn4Value ico_edges ≤ 2099 / 100
/-- External: Zhou Thm 2.2 — Zhou value ≥ `sum_E P` of any strictly copositive triangle-feasible `P`. -/
axiom zhou_thm_2_2_ico : W_ico ≤ zhouValue ico_edges
/-- External: CAT(0) Thm 2.3 (declared; not needed by the proof below). -/
axiom cat0_thm_2_3 : ∀ E, cn4Value E ≤ zhouValue E

theorem icosahedron_strict : cn4Value ico_edges < zhouValue ico_edges := by
  have := bb_ico; have := zhou_thm_2_2_ico; have := ico_drop
  unfold cn4_ico W_ico at *; grind

#print axioms Icosahedron.euler_identity
#print axioms Icosahedron.euler_planar
#print axioms Icosahedron.reshetnyak_euler
#print axioms Icosahedron.cn_four_point
#print axioms Icosahedron.sq_triangle_step
#print axioms Icosahedron.ico_edge_list_count
#print axioms Icosahedron.ico_edge_count
#print axioms Icosahedron.ico_five_regular
#print axioms Icosahedron.ico_symm
#print axioms Icosahedron.ico_irrefl
#print axioms Icosahedron.ico_drop
#print axioms Icosahedron.ico_drop_nat
#print axioms Icosahedron.icosahedron_strict

end Icosahedron
