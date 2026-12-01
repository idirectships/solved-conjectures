/-! Odd antiprisms A5 = C10(1,2), A7 = C14(1,2) and controls under CAT(0) CN4.
Core Lean only (no Mathlib). Link to CAT(0) Thm 2.3 / Zhou Thm 2.2 is by explicit hypotheses, no axioms. -/
namespace Antiprisms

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

/-! ### Circulant graphs on `Fin n` -/

def ordered (n : Nat) (adj : Fin n → Fin n → Bool) : Nat :=
  ((List.finRange n).flatMap fun a => (List.finRange n).filter fun b => adj a b).length

def degree (n : Nat) (adj : Fin n → Fin n → Bool) (v : Fin n) : Nat :=
  (List.finRange n).countP fun w => adj v w

/-- Circulant adjacency `C_n(steps)`. -/
def circ (n : Nat) (steps : List Nat) (a b : Fin n) : Bool :=
  steps.any fun s => (a.val + s) % n == b.val || (b.val + s) % n == a.val

/-- Edge list of `C_n(steps)` (each edge once, `a < b`). -/
def edges (n : Nat) (steps : List Nat) : List (Nat × Nat) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).filterMap fun b =>
    if a.val < b.val && circ n steps a b then some (a.val, b.val) else none)

def A5 : Fin 10 → Fin 10 → Bool := circ 10 [1, 2]
def C10_13 : Fin 10 → Fin 10 → Bool := circ 10 [1, 3]
def A6 : Fin 12 → Fin 12 → Bool := circ 12 [1, 2]
def A7 : Fin 14 → Fin 14 → Bool := circ 14 [1, 2]
def C14_13 : Fin 14 → Fin 14 → Bool := circ 14 [1, 3]

theorem A5_edges : (edges 10 [1, 2]).length = 20 := by decide
theorem A5_ordered : ordered 10 A5 = 40 := by decide
theorem A5_reg : ∀ v, degree 10 A5 v = 4 := by decide
theorem A5_symm : ∀ a b, A5 a b = A5 b a := by decide
theorem A5_irrefl : ∀ a, A5 a a = false := by decide
theorem C10_13_edges : (edges 10 [1, 3]).length = 20 := by decide
theorem C10_13_ordered : ordered 10 C10_13 = 40 := by decide
theorem C10_13_reg : ∀ v, degree 10 C10_13 v = 4 := by decide
theorem C10_13_symm : ∀ a b, C10_13 a b = C10_13 b a := by decide
theorem C10_13_irrefl : ∀ a, C10_13 a a = false := by decide
theorem A6_edges : (edges 12 [1, 2]).length = 24 := by decide
theorem A6_ordered : ordered 12 A6 = 48 := by decide
theorem A6_reg : ∀ v, degree 12 A6 v = 4 := by decide
theorem A6_symm : ∀ a b, A6 a b = A6 b a := by decide
theorem A6_irrefl : ∀ a, A6 a a = false := by decide
theorem A7_edges : (edges 14 [1, 2]).length = 28 := by decide
theorem A7_ordered : ordered 14 A7 = 56 := by decide
theorem A7_reg : ∀ v, degree 14 A7 v = 4 := by decide
theorem A7_symm : ∀ a b, A7 a b = A7 b a := by decide
theorem A7_irrefl : ∀ a, A7 a a = false := by decide
theorem C14_13_edges : (edges 14 [1, 3]).length = 28 := by decide
theorem C14_13_ordered : ordered 14 C14_13 = 56 := by decide
theorem C14_13_reg : ∀ v, degree 14 C14_13 v = 4 := by decide
theorem C14_13_symm : ∀ a b, C14_13 a b = C14_13 b a := by decide
theorem C14_13_irrefl : ∀ a, C14_13 a a = false := by decide

/-! ### Strict drop against exact witness sums `W_exact`
(`A5_witness_verification.txt`, `A7_witness_verification.txt`; targets `A5_verification.txt`, `A7_verification.txt`). -/

def W_a5 : Rat := 14875632637352507 / 1000000000000000
def W_a7 : Rat := 10499989911000989 / 500000000000000
def cn4_a5 : Rat := 74 / 5
def cn4_a7 : Rat := 209 / 10

theorem a5_drop : cn4_a5 < W_a5 := by unfold cn4_a5 W_a5; grind
theorem a7_drop : cn4_a7 < W_a7 := by unfold cn4_a7 W_a7; grind
theorem a5_drop_nat : 74 * 1000000000000000 < 14875632637352507 * 5 := by decide
theorem a7_drop_nat : 209 * 500000000000000 < 10499989911000989 * 10 := by decide

/-! ### Conditional theorems (hypotheses, not axioms) -/

/-- `cn4Value`, `zhouValue` abstract; hypotheses: B&B certificate (`cn4Value E ≤ 74/5`) and
Zhou Thm 2.2 (`W ≤ zhouValue E`). CAT(0) Thm 2.3 (`cn4 ≤ zhou`) is not needed. -/
theorem a5_strict (cn4Value zhouValue : List (Nat × Nat) → Rat)
    (bb : cn4Value (edges 10 [1, 2]) ≤ 74 / 5)
    (zhou : W_a5 ≤ zhouValue (edges 10 [1, 2])) :
    cn4Value (edges 10 [1, 2]) < zhouValue (edges 10 [1, 2]) := by
  have := a5_drop; unfold cn4_a5 at this; grind

theorem a7_strict (cn4Value zhouValue : List (Nat × Nat) → Rat)
    (bb : cn4Value (edges 14 [1, 2]) ≤ 209 / 10)
    (zhou : W_a7 ≤ zhouValue (edges 14 [1, 2])) :
    cn4Value (edges 14 [1, 2]) < zhouValue (edges 14 [1, 2]) := by
  have := a7_drop; unfold cn4_a7 at this; grind

#print axioms Antiprisms.euler_identity
#print axioms Antiprisms.euler_planar
#print axioms Antiprisms.reshetnyak_euler
#print axioms Antiprisms.cn_four_point
#print axioms Antiprisms.sq_triangle_step
#print axioms Antiprisms.A5_edges
#print axioms Antiprisms.A5_ordered
#print axioms Antiprisms.A5_reg
#print axioms Antiprisms.A5_symm
#print axioms Antiprisms.A5_irrefl
#print axioms Antiprisms.C10_13_edges
#print axioms Antiprisms.C10_13_ordered
#print axioms Antiprisms.C10_13_reg
#print axioms Antiprisms.C10_13_symm
#print axioms Antiprisms.C10_13_irrefl
#print axioms Antiprisms.A6_edges
#print axioms Antiprisms.A6_ordered
#print axioms Antiprisms.A6_reg
#print axioms Antiprisms.A6_symm
#print axioms Antiprisms.A6_irrefl
#print axioms Antiprisms.A7_edges
#print axioms Antiprisms.A7_ordered
#print axioms Antiprisms.A7_reg
#print axioms Antiprisms.A7_symm
#print axioms Antiprisms.A7_irrefl
#print axioms Antiprisms.C14_13_edges
#print axioms Antiprisms.C14_13_ordered
#print axioms Antiprisms.C14_13_reg
#print axioms Antiprisms.C14_13_symm
#print axioms Antiprisms.C14_13_irrefl
#print axioms Antiprisms.a5_drop
#print axioms Antiprisms.a7_drop
#print axioms Antiprisms.a5_drop_nat
#print axioms Antiprisms.a7_drop_nat
#print axioms Antiprisms.a5_strict
#print axioms Antiprisms.a7_strict

end Antiprisms
