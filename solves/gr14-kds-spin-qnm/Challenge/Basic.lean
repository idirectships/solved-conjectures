import Std

/-!
# GR #14 — arithmetic skeleton of the KdS spin-weight QNM certificate

This file formalizes only the *finite integer content* of the certificate produced by
`verify_gr14_kds_spin.py` (Std only; the kernel-checked proofs use only `decide`, `omega` and `simp`):

* the Nariai dispersion bookkeeping (`4c - 1` discriminants, ±s isospectrality, class table);
* the outward-rounded dyadic enclosures (numerators over `2^48`) reported by the verifier
  for the main box and the `--alt` box;
* the ordering / positivity / width statements derived from them, and the transfer lemma
  from "enclosure memberships" to strict inequalities between actual frequencies.

It does NOT formalize the analytic Rouché/Schur argument; see GR14_KDS_SPIN_REPORT.md.
-/

namespace Challenge

/-- Closed dyadic enclosure `[lo, hi] / 2^48` (integer numerators). -/
structure Enc where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

/-- `x` (a numerator over `2^48`) lies in the enclosure. -/
def Enc.mem (e : Enc) (x : Nat) : Prop := e.lo ≤ x ∧ x ≤ e.hi

/-- Strict separation of two enclosures. -/
def Enc.below (a b : Enc) : Prop := a.hi < b.lo

instance (a b : Enc) : Decidable (a.below b) := inferInstanceAs (Decidable (a.hi < b.lo))

/-- Transfer lemma: separated enclosures order every pair of members. -/
theorem Enc.below_lt {a b : Enc} (h : a.below b) {x y : Nat}
    (hx : a.mem x) (hy : b.mem y) : x < y := by
  unfold Enc.below at h
  unfold Enc.mem at hx hy
  omega

/-- Nariai constant `c(s,l)` (as a natural number): `l(l+1)` for `s ∈ {0,±1}`, `l(l+1)-2` for `|s|=2`. -/
def nariaiC (s : Int) (l : Nat) : Nat :=
  if s.natAbs = 2 then l * (l + 1) - 2 else l * (l + 1)

/-- Radial discriminant `4c - 1` of `v² + i v - c`. -/
def disc (c : Nat) : Nat := 4 * c - 1

/-- `v = (√D - i)/2` solves `v² + i v - c = 0` iff `D + 1 = 4c` (real part of the identity). -/
theorem disc_identity (s : Int) (l : Nat) (hl : 1 ≤ l) (hs : s.natAbs ≤ l) :
    disc (nariaiC s l) + 1 = 4 * nariaiC s l := by
  have h2 : 1 * 2 ≤ l * (l + 1) := Nat.mul_le_mul hl (by omega)
  unfold disc nariaiC
  by_cases h : s.natAbs = 2
  · have hl2 : 2 ≤ l := by omega
    have h6 : 2 * 3 ≤ l * (l + 1) := Nat.mul_le_mul hl2 (by omega)
    simp only [h, if_true]
    omega
  · simp only [h, if_false]
    omega

/-- ±s isospectrality at the Nariai level. -/
theorem iso_pm (s : Int) (l : Nat) : nariaiC s l = nariaiC (-s) l := by
  unfold nariaiC
  simp [Int.natAbs_neg]

/-- The three classes certified at `l = 2` (and `l = 1`). -/
theorem class_table :
    nariaiC 0 1 = 2 ∧ nariaiC 1 1 = 2 ∧ nariaiC (-1) 1 = 2 ∧
    nariaiC 0 2 = 6 ∧ nariaiC 1 2 = 6 ∧ nariaiC (-1) 2 = 6 ∧
    nariaiC 2 2 = 4 ∧ nariaiC (-2) 2 = 4 := by decide

theorem disc_table :
    disc 2 = 7 ∧ disc 4 = 15 ∧ disc 6 = 23 := by decide

/-- Squares of the real parts of `v0` are ordered by the discriminant: 7 < 15 < 23. -/
theorem disc_order : disc 2 < disc 4 ∧ disc 4 < disc 6 := by decide

/-- If `r₁² ≤ D₁ < D₂ < (r₂+1)²` then `r₁ ≤ r₂` (floor square roots inherit the order of `D`). -/
theorem sqrt_floor_order {D₁ D₂ r₁ r₂ : Nat}
    (h₁ : r₁ * r₁ ≤ D₁) (h₂' : D₂ < (r₂ + 1) * (r₂ + 1))
    (hD : D₁ < D₂) : r₁ ≤ r₂ := by
  rcases Nat.lt_or_ge r₂ r₁ with hlt | hge
  · have hlt' : r₂ + 1 ≤ r₁ := hlt
    have : (r₂ + 1) * (r₂ + 1) ≤ r₁ * r₁ := Nat.mul_le_mul hlt' hlt'
    omega
  · exact hge

/-! ### Enclosures from the verifier (main box) -/

namespace Main
def l1p : Enc := ⟨24291194, 24295184⟩   -- l=1, s ∈ {0,±1}, m=+1
def l1m : Enc := ⟨20095866, 20099856⟩   -- l=1, s ∈ {0,±1}, m=-1
def g2p : Enc := ⟨34585963, 34591210⟩   -- l=2, |s|=2,      m=+1
def g2m : Enc := ⟨30390635, 30395882⟩   -- l=2, |s|=2,      m=-1
def o2p : Enc := ⟨42327374, 42333566⟩   -- l=2, s ∈ {0,±1}, m=+1
def o2m : Enc := ⟨38132046, 38138238⟩   -- l=2, s ∈ {0,±1}, m=-1
def damp : Enc := ⟨8388479, 8389761⟩    -- -Im ω, every certified mode
def split : Enc := ⟨4194047, 4196609⟩   -- Re(ω₊ - ω₋), every certified (s,l)

theorem hier_p : l1p.below g2p ∧ g2p.below o2p := by decide
theorem hier_m : l1m.below g2m ∧ g2m.below o2m := by decide
theorem damping_positive : 0 < damp.lo := by decide
theorem split_positive : 0 < split.lo := by decide
theorem widths : l1p.hi - l1p.lo < 2 ^ 24 ∧ g2p.hi - g2p.lo < 2 ^ 24 ∧ o2p.hi - o2p.lo < 2 ^ 24 ∧
    damp.hi - damp.lo < 2 ^ 24 ∧ split.hi - split.lo < 2 ^ 24 := by decide
/-- Zeeman sign: every `m=+1` enclosure sits above its `m=-1` partner. -/
theorem zeeman_sign : l1m.below l1p ∧ g2m.below g2p ∧ o2m.below o2p := by decide
/-- Damping enclosure overlaps itself trivially, and the two sectors share it: order unresolved. -/
theorem damping_unresolved (x y : Nat) (hx : damp.mem x) (hy : damp.mem y) :
    x ≤ damp.hi ∧ y ≤ damp.hi := ⟨hx.2, hy.2⟩
/-- Spin-weight hierarchy as a statement about actual frequency numerators. -/
theorem hierarchy_p {a b c : Nat} (ha : l1p.mem a) (hb : g2p.mem b) (hc : o2p.mem c) :
    a < b ∧ b < c :=
  ⟨Enc.below_lt hier_p.1 ha hb, Enc.below_lt hier_p.2 hb hc⟩
theorem hierarchy_m {a b c : Nat} (ha : l1m.mem a) (hb : g2m.mem b) (hc : o2m.mem c) :
    a < b ∧ b < c :=
  ⟨Enc.below_lt hier_m.1 ha hb, Enc.below_lt hier_m.2 hb hc⟩
end Main

/-! ### Enclosures from `--alt` (independent box, radii, weights) -/

namespace Alt
def l1p : Enc := ⟨19266875, 19269127⟩
def l1m : Enc := ⟨14023483, 14025735⟩
def g2p : Enc := ⟨26987952, 26990832⟩
def g2m : Enc := ⟨21744560, 21747440⟩
def o2p : Enc := ⟨32794011, 32797363⟩
def o2m : Enc := ⟨27550619, 27553971⟩
def damp : Enc := ⟨6291263, 6292161⟩
def split : Enc := ⟨5242495, 5244289⟩

theorem hier_p : l1p.below g2p ∧ g2p.below o2p := by decide
theorem hier_m : l1m.below g2m ∧ g2m.below o2m := by decide
theorem positivity : 0 < damp.lo ∧ 0 < split.lo := by decide
theorem zeeman_sign : l1m.below l1p ∧ g2m.below g2p ∧ o2m.below o2p := by decide
end Alt

end Challenge

#print axioms Challenge.Enc.below_lt
#print axioms Challenge.disc_identity
#print axioms Challenge.iso_pm
#print axioms Challenge.class_table
#print axioms Challenge.sqrt_floor_order
#print axioms Challenge.Main.hierarchy_p
#print axioms Challenge.Main.hierarchy_m
#print axioms Challenge.Main.widths
#print axioms Challenge.Main.zeeman_sign
#print axioms Challenge.Alt.hier_p
#print axioms Challenge.Alt.positivity
