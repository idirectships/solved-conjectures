import Std

/-! GR15 exact algebra and integer skeleton.  All numbers are rationals or naturals.
The analytic eigenvalue, tail and transmission arguments are in GR15_REPORT.md; this file
is an algebraic bridge plus a transcription check of the printed beta enclosures only.
It does NOT formalise the Frobenius/tail certificate. -/
namespace GR15

/-! ### Carter quartic factorisation (the a = 0 instance of the Kerr-Newman-de Sitter quartic) -/
def delta (r a h mass chargeSq : Rat) : Rat :=
  (r^2 + a^2) * (1 - h*r^2) - 2*mass*r + chargeSq

theorem horizon_factorization (x y z r a h : Rat)
    (scale : h * ((x+y+z)^2 - (x*y+y*z+x*z) + a^2) = 1) :
    delta r a h (h*((x+y+z)*(x*y+y*z+x*z)-x*y*z)/2)
      (h*x*y*z*(x+y+z)-a^2) =
      -h*(r-x)*(r-y)*(r-z)*(r+(x+y+z)) := by
  unfold delta
  grind

/-! ### Chandrasekhar gravito-electromagnetic potentials, denominators cleared.
`V_i = f/r^2 * [ (mu2+2) - q_j (r mu2 + q_i)/(mu2 r^2) ]` with `q_i + q_j = 6M`,
`q_i q_j = -4 mu2 Q^2` equals `f/r^2 * [ (mu2+2) - q_j/r + 4 Q^2/r^2 ]`. -/
theorem q_partner (M Q2 mu2 q : Rat) (h : q^2 - 6*M*q - 4*mu2*Q2 = 0) :
    q * (6*M - q) = -4*mu2*Q2 := by
  grind

theorem potential_identity (mu2 Q2 qi qj r : Rat) (hprod : qi*qj = -4*mu2*Q2) :
    mu2*r^2*(mu2+2) - qj*(r*mu2+qi) = mu2*(r^2*(mu2+2) - qj*r + 4*Q2) := by
  grind

/-- Uncharged limit: the two branches are the electromagnetic (q = 0) and the
Regge-Wheeler (q = 6M) potentials. -/
theorem uncharged_branches (M q : Rat) (h : q^2 - 6*M*q = 0) : q = 0 ∨ q = 6*M := by
  have h2 : q * (q - 6*M) = 0 := by grind
  rcases Rat.mul_eq_zero.mp h2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by grind)

/-! ### Threshold arithmetic for beta = s / kappa_- against 1/2 -/
theorem below_half (s k : Rat) (hk : 0 < k) : s/k < 1/2 ↔ 2*s < k := by
  rw [Rat.div_lt_iff hk]
  grind

theorem above_half (s k : Rat) (hk : 0 < k) : 1/2 < s/k ↔ k < 2*s := by
  rw [Rat.lt_div_iff hk]
  grind

/-! ### Transcription of the certified beta enclosures (numerators over 10^6, outward rounded).
Rows are (first, second, third) = (scalar, Phi+, Phi-) for fundamentals and
(Phi+, scalar, Phi-) for the overtone window. -/
abbrev Enc := Nat × Nat

def chain (r : Enc × Enc × Enc) : Prop :=
  r.1.2 < r.2.1.1 ∧ r.2.1.2 < r.2.2.1

instance (r : Enc × Enc × Enc) : Decidable (chain r) := by unfold chain; infer_instance

def row_A2n0 : Enc × Enc × Enc := ((292544, 292545), (438818, 438820), (439165, 439166))
def row_A3n0 : Enc × Enc × Enc := ((438816, 438818), (585090, 585091), (585275, 585276))
def row_A4n0 : Enc × Enc × Enc := ((585089, 585090), (731362, 731363), (731486, 731487))
def row_A2w : Enc × Enc × Enc := ((585282, 585283), (585370, 585371), (586199, 586201))
def row_B2n0 : Enc × Enc × Enc := ((457487, 457488), (686232, 686234), (686814, 686816))
def row_B3n0 : Enc × Enc × Enc := ((686231, 686232), (914976, 914977), (915286, 915288))
def row_B4n0 : Enc × Enc × Enc := ((914975, 914976), (1143719, 1143721), (1143927, 1143929))
def row_B2w : Enc × Enc × Enc := ((915292, 915294), (915444, 915445), (916831, 916833))
def row_C2n0 : Enc × Enc × Enc := ((941615, 941617), (1412424, 1412425), (1413725, 1413727))
def row_C3n0 : Enc × Enc × Enc := ((1412423, 1412425), (1883231, 1883233), (1883927, 1883929))
def row_C4n0 : Enc × Enc × Enc := ((1883231, 1883233), (2354039, 2354041), (2354506, 2354507))
def row_C2w : Enc × Enc × Enc := ((1883930, 1883932), (1884275, 1884277), (1887372, 1887374))


def mono (a b c : Enc × Enc × Enc) : Prop :=
  a.1.2 < b.1.1 ∧ b.1.2 < c.1.1 ∧ a.2.1.2 < b.2.1.1 ∧ b.2.1.2 < c.2.1.1 ∧
  a.2.2.2 < b.2.2.1 ∧ b.2.2.2 < c.2.2.1

instance (a b c : Enc × Enc × Enc) : Decidable (mono a b c) := by unfold mono; infer_instance

def ladder (a b : Enc) : Prop := max a.2 b.2 - min a.1 b.1 < 10

instance (a b : Enc) : Decidable (ladder a b) := by unfold ladder; infer_instance

theorem fundamental_hierarchy :
    chain row_A2n0 ∧ chain row_A3n0 ∧ chain row_A4n0 ∧
    chain row_B2n0 ∧ chain row_B3n0 ∧ chain row_B4n0 ∧
    chain row_C2n0 ∧ chain row_C3n0 ∧ chain row_C4n0 := by
  decide +kernel

/-- Overtone window: the order of scalar and Phi+ is inverted. -/
theorem window_inversion : chain row_A2w ∧ chain row_B2w ∧ chain row_C2w := by
  decide +kernel

theorem slice_monotone :
    mono row_A2n0 row_B2n0 row_C2n0 ∧ mono row_A3n0 row_B3n0 row_C3n0 ∧
    mono row_A4n0 row_B4n0 row_C4n0 ∧ mono row_A2w row_B2w row_C2w := by
  decide +kernel

/-- Scalar l+1 and Phi+ l agree to 10^-5 on every slice. -/
theorem de_sitter_ladder :
    ladder row_A3n0.1 row_A2n0.2.1 ∧ ladder row_A4n0.1 row_A3n0.2.1 ∧
    ladder row_B3n0.1 row_B2n0.2.1 ∧ ladder row_B4n0.1 row_B3n0.2.1 ∧
    ladder row_C3n0.1 row_C2n0.2.1 ∧ ladder row_C4n0.1 row_C3n0.2.1 := by
  decide +kernel

/-- Position relative to beta = 1/2 for the l = 2 fundamentals on the three slices. -/
theorem scc_slices :
    (row_A2n0.2.2.2 < 500000) ∧                                   -- slice A: all below
    (row_B2n0.1.2 < 500000 ∧ 500000 < row_B2n0.2.1.1) ∧            -- slice B: the window
    (500000 < row_C2n0.1.1) := by                                   -- slice C: all above
  decide +kernel

end GR15
