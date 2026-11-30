import KerrGroundData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Kerr.Ground
open IPoly Set

/-- Outer powers are c, inner powers are x. -/
abbrev Bi := List Row

noncomputable def val (c x : ℝ) : Bi → ℝ
  | [] => 0
  | h::r => eval x h + c*val c x r

def plus : Bi → Bi → Bi
  | [], q => q
  | p, [] => p
  | a::p, b::q => add a b :: plus p q

def times (q : Row) (r : Bi) : Bi := r.map (mul q)

def conv : Bi → Bi → Bi
  | [], _ => []
  | a::p, q => plus (times a q) ([]::conv p q)

def derivative : Row → Row
  | [] => []
  | _::r => add r (0::derivative r)

@[simp] theorem val_plus (c x : ℝ) (p q : Bi) : val c x (plus p q) = val c x p + val c x q := by
  induction p generalizing q with
  | nil => simp [plus, val]
  | cons a p ih => cases q <;> simp [plus, val, ih]; ring

@[simp] theorem val_times (c x : ℝ) (q : Row) (p : Bi) : val c x (times q p) = eval x q*val c x p := by
  induction p with
  | nil => simp [times, val]
  | cons a p ih => simp [times, val] at ih ⊢; rw [ih]; ring

@[simp] theorem val_conv (c x : ℝ) (p q : Bi) : val c x (conv p q) = val c x p * val c x q := by
  induction p with
  | nil => simp [conv, val]
  | cons a p ih => simp [conv, val, eval, ih]; ring

theorem row_deriv (r : Row) (x : ℝ) :
    HasDerivAt (fun y => eval y r) (eval x (derivative r)) x := by
  induction r with
  | nil => simpa [eval, derivative] using (hasDerivAt_const x (0:ℝ))
  | cons h r ih =>
    apply ((hasDerivAt_const x (h:ℝ)).add ((hasDerivAt_id x).mul ih)).congr_deriv
    simp [eval, derivative]

theorem bi_deriv (r : Bi) (c x : ℝ) :
    HasDerivAt (fun y => val c y r) (val c x (r.map derivative)) x := by
  induction r with
  | nil => simpa [val] using (hasDerivAt_const x (0:ℝ))
  | cons h r ih =>
    exact (row_deriv h x).add (ih.const_mul c)

theorem val_push (c x : ℝ) (k : ℕ) (r : Bi) :
    val c x (List.replicate k [] ++ r) = c^k*val c x r := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, val, eval, ih, pow_succ]; ring

theorem val_scalar_rows (c x : ℝ) (r : Row) : val c x (r.map (fun a => [a])) = eval c r := by
  induction r with
  | nil => rfl
  | cons a r ih => simp [val, eval, ih]

def zeroBi (r : Bi) : Bool := r.all (fun q => q.all (· == 0))

theorem val_zero {c x : ℝ} (r : Bi) (h : zeroBi r = true) : val c x r = 0 := by
  have inner (q : Row) (hq : q.all (· == 0) = true) : eval x q = 0 := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp at hq
      simp [eval, hq.1, ih (by simpa using hq.2)]
  induction r with
  | nil => rfl
  | cons a r ih =>
    change (_ && zeroBi r) = true at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨ha,hr⟩ := h
    simp [val, inner a ha, ih hr]

def tail (T : Trial) : Bi := (conv T.D T.D).drop T.k

/-- Coefficients of d²*(localQuotient-P/d) + p*c^k*tail, avoiding division. -/
def cancellation (T : Trial) : Bi :=
  let d := T.den
  let density : Row := [1,0,-1]
  let potentialRows : Bi := [[4*d^2],[-2*T.m*d^2,4*d^2],scale (d^2) density]
  let v := plus potentialRows (times [-d] (T.P.map (fun a => [a])))
  let w := plus (times [2*T.m*d,6*d] T.D) (times (scale (-d) density) (T.D.map derivative))
  let square := plus (times (scale (-1) density) (conv T.D T.D))
    (times density (List.replicate T.k [] ++ tail T))
  plus (plus v w) square

theorem cancellation_spec (T : Trial) (h : zeroBi (cancellation T) = true) (c x : ℝ)
    (hd : T.den ≠ 0) :
    localQuotient c T.m x (val c x T.D / T.den) (val c x (T.D.map derivative) / T.den)
      - eval c T.P / T.den = -p x * c^T.k * val c x (tail T) / T.den^2 := by
  have hh := val_zero (c := c) (x := x) _ h
  simp [cancellation, val_push, val_scalar_rows, val, eval] at hh
  simp only [localQuotient, drift, potential, p]
  field_simp
  linarith only [hh]

def normRow (r : Row) := (r.map Int.natAbs).sum

theorem row_bound (r : Row) {x : ℝ} (hx : |x| ≤ 1) : |eval x r| ≤ normRow r := by
  induction r with
  | nil => simp [eval, normRow]
  | cons a r ih =>
    calc
      _ ≤ |(a:ℝ)| + |x * eval x r| := abs_add_le .. 
      _ ≤ |(a:ℝ)| + 1 * normRow r := by rw [abs_mul]; gcongr
      _ = _ := by simp [normRow]

theorem tail_bound (r : Bi) {c x : ℝ} (hc : 0 ≤ c) (hq : c ≤ 33/32) (hx : |x| ≤ 1) :
    |val c x r| ≤ eval (33/32) (r.map (fun q => (normRow q : ℤ))) := by
  induction r with
  | nil => simp [val, eval]
  | cons a r ih =>
    simp only [val, List.map_cons, eval, Int.cast_natCast]
    calc
      _ ≤ |eval x a| + |c*val c x r| := abs_add_le .. 
      _ ≤ _ := by rw [abs_mul, abs_of_nonneg hc]; gcongr; exact row_bound _ hx

def normCheck (T : Trial) : Bool :=
  let (n,d) := endpoint 33 32 ((tail T).map (fun q => (normRow q : ℤ)))
  T.B*n ≤ T.A*T.den^2*d

theorem residual (T : Trial) (hcanc : zeroBi (cancellation T) = true) (hnorm : normCheck T = true)
    (hd : 0 < T.den) (hB : 0 < T.B) {c x : ℝ} (hc : 0 ≤ c) (hq : c ≤ 33/32) (hx : |x| ≤ 1) :
    |localQuotient c T.m x (val c x T.D / T.den) (val c x (T.D.map derivative) / T.den)
      - eval c T.P / T.den| ≤ ((T.A:ℝ)/T.B)*c^T.k := by
  let norms := (tail T).map (fun q => (normRow q : ℤ))
  have hden : (0:ℝ) < T.den := by exact_mod_cast hd
  have hB' : (0:ℝ) < T.B := by exact_mod_cast hB
  have hb : (T.B:ℝ)*(endpoint 33 32 norms).1 ≤ T.A*(T.den:ℝ)^2*(endpoint 33 32 norms).2 := by
    exact_mod_cast (of_decide_eq_true hnorm : T.B*(endpoint 33 32 norms).1 ≤ _)
  obtain ⟨hn, hk⟩ := endpoint_spec 33 32 norms (33/32) (by norm_num)
  rw [hn, hk] at hb
  have hqbound : (T.B:ℝ)*eval (33/32) norms ≤ T.A*(T.den:ℝ)^2 := by
    apply le_of_mul_le_mul_right (a := ((32:ℤ):ℝ)^norms.length) _ (by positivity)
    linarith only [hb]
  have htail := tail_bound (tail T) hc hq hx
  have hpt : 0 ≤ p x := by
    have hh : x^2 ≤ (1:ℝ)^2 := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
    unfold p; linarith
  have hp1 : p x ≤ 1 := by unfold p; linarith [sq_nonneg x]
  rw [cancellation_spec _ hcanc _ _ hd.ne', abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg hpt,
    abs_of_nonneg (pow_nonneg hc _), abs_of_nonneg (sq_nonneg (T.den:ℝ))]
  have hpMul : p x * |val c x (tail T)| ≤ eval (33/32) norms :=
    (mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)).trans (by simpa [norms] using htail)
  have hb' : eval (33/32) norms ≤ (T.A/T.B) * (T.den:ℝ)^2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hB']
    linarith only [hqbound]
  apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
  have hh := mul_le_mul_of_nonneg_right (hpMul.trans hb') (pow_nonneg hc T.k)
  linarith only [hh]


/-- Given the positive regular solution of the transformed angular equation, the
integer identities alone enclose its eigenvalue. The test function is obtained
by taking the exponential of an actual primitive of the polynomial D/d. -/
theorem eigen_enclosure (T : Trial) (α β : ℕ) {c L : ℝ} (u du : ℝ → ℝ)
    (hsum : (α:ℝ)+β=4) (hdiff : (α:ℝ)-β=2*(T.m:ℝ))
    (huC : ContinuousOn u (Icc (-1) 1)) (hduC : ContinuousOn du (Icc (-1) 1))
    (hu : ∀ x ∈ Ioo (-1) 1, HasDerivAt u (du x) x)
    (hdu : ∀ x ∈ Ioo (-1) 1, DifferentiableAt ℝ du x)
    (hpos : ∀ x ∈ Ioo (-1) 1, 0 < u x)
    (hODE : ∀ x ∈ Ioo (-1) 1,
      -p x * deriv du x + drift T.m x * du x + potential c T.m x * u x = L * u x)
    (hcanc : zeroBi (cancellation T) = true) (hnorm : normCheck T = true)
    (hd : 0 < T.den) (hB : 0 < T.B) (hc : 0 ≤ c) (hq : c ≤ 33/32) :
    |L - eval c T.P / T.den| ≤ ((T.A:ℝ)/T.B)*c^T.k := by
  let D := fun x => val c x T.D / T.den
  have hD (x) : HasDerivAt D (val c x (T.D.map derivative) / T.den) x :=
    (bi_deriv T.D c x).div_const _
  have hC : Continuous D := continuous_iff_continuousAt.mpr (fun x => (hD x).continuousAt)
  let G := fun x : ℝ => ∫ t in (0:ℝ)..x, D t
  have hG (x) : HasDerivAt G (D x) x := (hC.integral_hasStrictDerivAt 0 x).hasDerivAt
  apply ground_enclosure α β c T.m L _ _ u du G D hsum hdiff huC hduC
    (continuous_iff_continuousAt.mpr (fun x => (hG x).continuousAt)).continuousOn hC.continuousOn
    hu hdu (fun x _ => hG x) (fun x _ => (hD x).differentiableAt) hpos hODE
  intro x hx
  rw [(hD x).deriv]
  exact residual T hcanc hnorm hd hB hc hq (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)

end Kerr.Ground
