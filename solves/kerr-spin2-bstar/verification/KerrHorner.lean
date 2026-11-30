import KerrGroundData

namespace Kerr.IPoly

/-- Once the sign of a Horner suffix is known, the smaller endpoint product is
a lower bound on its contribution. The positive denominator is shared. -/
def hornerLower (a b d : ℤ) : Row → ℤ × ℤ
  | [] => (0,1)
  | h::p =>
    let (n,k) := hornerLower a b d p
    (h*d*k + min (a*n) (b*n), d*k)

theorem horner_sound (p : Row) (a b d : ℤ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (ha : (a:ℝ) ≤ d*x) (hb : (d:ℝ)*x ≤ b) :
    let z := hornerLower a b d p
    (z.1:ℝ) ≤ eval x p * z.2 ∧ (0:ℝ) < z.2 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction p with
  | nil => simp [hornerLower, eval]
  | cons h p ih =>
    obtain ⟨hbound,hpos⟩ := ih
    simp only [hornerLower, Int.cast_add, Int.cast_min, Int.cast_mul, eval]
    constructor
    · let n : ℝ := (hornerLower a b d p).1
      have hmul : min ((a:ℝ)*n) (b*n) ≤ d*x*n := by
        rcases le_or_gt 0 n with hn | hn
        · exact (min_le_left ..).trans (mul_le_mul_of_nonneg_right ha hn)
        · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right hb hn.le)
      have hh := mul_le_mul_of_nonneg_left hbound (mul_nonneg hd'.le hx)
      dsimp [n] at hmul
      linarith only [hmul, hh]
    · exact mul_pos hd' hpos

def subdivide (p : Row) (a b d : ℤ) : ℕ → Bool
  | 0 => 0 < (hornerLower a b d p).1
  | n+1 => subdivide p (2*a) (a+b) (2*d) n && subdivide p (a+b) (2*b) (2*d) n

theorem subdivide_sound (p : Row) (a b d : ℤ) (n : ℕ) (hd : 0 < d) {x : ℝ} (hx : 0 ≤ x)
    (ha : (a:ℝ) ≤ d*x) (hb : (d:ℝ)*x ≤ b) (h : subdivide p a b d n = true) : 0 < eval x p := by
  induction n generalizing a b d with
  | zero =>
    have hp : (0:ℝ) < (hornerLower a b d p).1 := by exact_mod_cast (of_decide_eq_true h)
    obtain ⟨hl,hk⟩ := horner_sound p a b d hd hx ha hb
    exact (mul_pos_iff_of_pos_right hk).mp (hp.trans_le hl)
  | succ n ih =>
    simp only [subdivide, Bool.and_eq_true] at h
    rcases le_or_gt (2*d*x) ((a:ℝ)+b) with hs | hs
    · apply ih (2*a) (a+b) (2*d) (by omega) _ _ h.1 <;> push_cast <;> linarith
    · apply ih (a+b) (2*b) (2*d) (by omega) _ _ h.2 <;> push_cast <;> linarith

structure Division where
  quotient : Row
  constant : ℤ
  scale : ℤ

/-- Fraction-free synthetic division by d*x-a. -/
def divide (a d : ℤ) : Row → Division
  | [] => ⟨[],0,1⟩
  | h::p =>
    let r := divide a d p
    ⟨r.constant :: scale d r.quotient, h*d*r.scale+a*r.constant, d*r.scale⟩

theorem divide_spec (p : Row) (a d : ℤ) (x : ℝ) (hd : 0 < d) :
    let r := divide a d p
    (r.scale:ℝ)*eval x p = r.constant + (d*x-a)*eval x r.quotient ∧ (0:ℝ) < r.scale := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  induction p with
  | nil => simp [eval,divide]
  | cons h p ih =>
    obtain ⟨hv,hs⟩ := ih
    simp only [divide,eval,eval_scale,Int.cast_mul,Int.cast_add]
    constructor
    · linear_combination (d*x)*hv
    · exact mul_pos hd' hs

end Kerr.IPoly
