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

/-! ### Strict rational improvements (cross-multiplied; `a/b < c/d` as `a*d < c*b`) -/
theorem c13_1_5_bound_strict : (83 : Nat) * 5 < 104 * 4 := by decide
theorem paley13_bound_strict : (55 : Nat) * 17 < 468 * 2 := by decide
theorem c11_1_3_bound_strict : (181 : Nat) * 20 < 363 * 10 := by decide
theorem shrikhande_bound_strict : (169 : Nat) * 17 < 576 * 5 := by decide

/-! ### Graphs as Boolean adjacency on `Fin n` -/

/-- Number of ordered adjacent pairs (= 2 × edges). -/
def ordered (n : Nat) (adj : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap fun a => (List.finRange n).filter fun b => adj a b).length

def degree (n : Nat) (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP fun w => adj v w

/-- Common neighbours of `a` and `b`. -/
def common (n : Nat) (adj : Fin n → Fin n → Bool) (a b : Fin n) : Nat :=
  (List.finRange n).countP fun w => adj a w && adj w b

/-- Circulant graph `C_n(S)`: `a ~ b` iff `(a - b) mod n ∈ S` (S symmetric, 0 ∉ S). -/
def circ (n : Nat) (S : List Nat) (a b : Fin n) : Bool :=
  S.contains ((a.val + n - b.val) % n)

/-- Paley(13): difference is a nonzero square mod 13. -/
def paley13 : Fin 13 → Fin 13 → Bool := circ 13 [1, 3, 4, 9, 10, 12]
def c13_1_5 : Fin 13 → Fin 13 → Bool := circ 13 [1, 5, 8, 12]
def c11_1_3 : Fin 11 → Fin 11 → Bool := circ 11 [1, 3, 8, 10]

/-- Shrikhande graph on `Z/4 × Z/4` (vertex `4x+y`), steps `±(1,0), ±(0,1), ±(1,1)`. -/
def shrikhande (a b : Fin 16) : Bool :=
  let dx := (a.val / 4 + 4 - b.val / 4) % 4
  let dy := (a.val % 4 + 4 - b.val % 4) % 4
  [(1,0),(3,0),(0,1),(0,3),(1,1),(3,3)].contains (dx, dy)

/-- Strongly regular `srg(n,k,l,m)`. -/
def IsSRG (n k l m : Nat) (adj : Fin n → Fin n → Bool) : Prop :=
  (∀ v, degree n adj v = k) ∧
  (∀ a b, a ≠ b → adj a b = true → common n adj a b = l) ∧
  (∀ a b, a ≠ b → adj a b = false → common n adj a b = m)

theorem paley13_edge_count : ordered 13 paley13 = 2 * 39 := by decide
theorem paley13_six_regular : ∀ v, degree 13 paley13 v = 6 := by decide
theorem paley13_srg : IsSRG 13 6 2 3 paley13 := by unfold IsSRG; decide +kernel

theorem c13_1_5_edge_count : ordered 13 c13_1_5 = 2 * 26 := by decide
theorem c13_1_5_four_regular : ∀ v, degree 13 c13_1_5 v = 4 := by decide
theorem c13_1_5_triangle_free :
    ∀ a b c : Fin 13, ¬ (c13_1_5 a b = true ∧ c13_1_5 b c = true ∧ c13_1_5 c a = true) := by
  decide +kernel

theorem c11_1_3_edge_count : ordered 11 c11_1_3 = 2 * 22 := by decide
theorem c11_1_3_four_regular : ∀ v, degree 11 c11_1_3 v = 4 := by decide

theorem shrikhande_edge_count : ordered 16 shrikhande = 2 * 48 := by decide
theorem shrikhande_six_regular : ∀ v, degree 16 shrikhande v = 6 := by decide
theorem shrikhande_srg : IsSRG 16 6 2 2 shrikhande := by unfold IsSRG; decide +kernel

end Challenge

#print axioms Challenge.euler_identity
#print axioms Challenge.euler_planar
#print axioms Challenge.reshetnyak_euler
#print axioms Challenge.cn_four_point
#print axioms Challenge.sq_triangle_step
#print axioms Challenge.c13_1_5_bound_strict
#print axioms Challenge.paley13_bound_strict
#print axioms Challenge.c11_1_3_bound_strict
#print axioms Challenge.shrikhande_bound_strict
#print axioms Challenge.paley13_edge_count
#print axioms Challenge.paley13_six_regular
#print axioms Challenge.paley13_srg
#print axioms Challenge.c13_1_5_edge_count
#print axioms Challenge.c13_1_5_four_regular
#print axioms Challenge.c13_1_5_triangle_free
#print axioms Challenge.c11_1_3_edge_count
#print axioms Challenge.c11_1_3_four_regular
#print axioms Challenge.shrikhande_edge_count
#print axioms Challenge.shrikhande_six_regular
#print axioms Challenge.shrikhande_srg

