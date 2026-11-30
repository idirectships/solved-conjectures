import KerrCore

/-! Division-free univariate certificate checker. Coefficients are in ascending order. -/
namespace Kerr.IPoly
abbrev Row := List ℤ

noncomputable def eval (t : ℝ) : Row → ℝ
  | [] => 0
  | a :: tail => a + t * eval t tail

def add : Row → Row → Row
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::add as bs

def scale (a : ℤ) (b : Row) : Row := b.map (a*·)

def lin (a b : ℤ) (p : Row) : Row := add (scale a p) (0 :: scale b p)

def mul : Row → Row → Row
  | [], _ => []
  | a::as, b => add (scale a b) (0::mul as b)

def pow (p : Row) : ℕ → Row
  | 0 => [1]
  | n+1 => mul p (pow p n)

@[simp] theorem eval_add (x : ℝ) (p q : Row) : eval x (add p q) = eval x p + eval x q := by
  induction p generalizing q with
  | nil => simp [eval, add]
  | cons a p ih => cases q <;> simp [eval, add, ih]; ring

@[simp] theorem eval_scale (x : ℝ) (a : ℤ) (p : Row) : eval x (scale a p) = a * eval x p := by
  induction p with
  | nil => simp [eval, scale]
  | cons b p ih => simp [scale, eval] at ih ⊢; rw [ih]; ring

@[simp] theorem eval_lin (x : ℝ) (a b : ℤ) (p : Row) :
    eval x (lin a b p) = (a+b*x)*eval x p := by simp [lin, eval]; ring

@[simp] theorem eval_mul (x : ℝ) (p q : Row) : eval x (mul p q) = eval x p * eval x q := by
  induction p with
  | nil => simp [mul, eval]
  | cons a p ih => simp only [mul, eval_add, eval_scale, eval, Int.cast_zero, zero_add, ih]; ring

@[simp] theorem eval_pow (x : ℝ) (p : Row) (n : ℕ) : eval x (pow p n) = (eval x p)^n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih => simp [pow, pow_succ, ih, mul_comm]

/-- Rational change of variable x=(a+b*t)/(d+d*t). The second output is
(d+d*t)^length. The extra power keeps all operations polynomial. -/
def liftInterval (a b d : ℤ) : Row → Row × Row
  | [] => ([], [1])
  | h::p =>
    let (num, den) := liftInterval a b d p
    let nextDen := lin d d den
    (add (scale h nextDen) (lin a b num), nextDen)

theorem lift_spec (a b d : ℤ) (p : Row) (t x : ℝ)
    (hx : (d+d*t)*x = a+b*t) :
    let pair := liftInterval a b d p
    eval t pair.1 = eval x p * eval t pair.2 ∧ eval t pair.2 = (d+d*t)^p.length := by
  induction p with
  | nil => simp [liftInterval, eval]
  | cons h p ih =>
    obtain ⟨hn, hd⟩ := ih
    simp only [liftInterval, eval_add, eval_scale, eval_lin, eval, hn, hd, List.length_cons, pow_succ]
    rw [← hx]
    constructor <;> ring

/-- Integer Horner at the right endpoint, with the same positive rescaling. -/
def endpoint (b d : ℤ) : Row → ℤ × ℤ
  | [] => (0,1)
  | h::p =>
    let (n,k) := endpoint b d p
    (h*(d*k)+b*n,d*k)

theorem endpoint_spec (b d : ℤ) (p : Row) (x : ℝ) (hx : d*x=b) :
    let pair := endpoint b d p
    (pair.1:ℝ) = eval x p * pair.2 ∧ (pair.2:ℝ) = (d:ℝ)^p.length := by
  induction p with
  | nil => simp [eval, endpoint]
  | cons h p ih =>
    obtain ⟨hn,hd⟩ := ih
    simp only [endpoint, Int.cast_add, Int.cast_mul, eval, hn, hd, List.length_cons, pow_succ]
    rw [← hx]
    constructor <;> ring

def positiveCoeffs (r : Row) : Bool :=
  0 < r.headD 0 && r.all (fun v => 0 ≤ v)

theorem coeffs_sound (r : Row) (h : positiveCoeffs r = true) {t : ℝ} (ht : 0 ≤ t) :
    0 < eval t r := by
  have aux (s : Row) (hs : ∀ a ∈ s, (0:ℤ) ≤ a) : 0 ≤ eval t s := by
    induction s with
    | nil => simp [eval]
    | cons a s ih =>
      have ha : (0:ℝ) ≤ a := by exact_mod_cast hs a (by simp)
      exact add_nonneg ha (mul_nonneg ht (ih (fun b hb => hs b (by simp [hb]))))
  cases r with
  | nil => simp [positiveCoeffs] at h
  | cons a r =>
    simp [positiveCoeffs] at h
    have ha : (0:ℝ) < a := by exact_mod_cast h.1
    exact add_pos_of_pos_of_nonneg ha (mul_nonneg ht (aux r h.2.2))

def check (a b d : ℤ) (p : Row) : Bool :=
  positiveCoeffs (liftInterval a b d p).1 && 0 < (endpoint b d p).1

theorem check_sound (a b d : ℤ) (p : Row) (hd : 0 < d) (h : check a b d p = true)
    {x : ℝ} (hx : (a:ℝ) ≤ d*x) (hy : (d:ℝ)*x ≤ b) : 0 < eval x p := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rcases hy.eq_or_lt with hright | hright
  · have hp : (0:ℝ) < (endpoint b d p).1 := by exact_mod_cast h.2
    obtain ⟨hn, hk⟩ := endpoint_spec b d p x hright
    rw [hn,hk] at hp
    exact (mul_pos_iff_of_pos_right (pow_pos hd' _)).mp hp
  · let t := (d*x-a)/(b-d*x)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hright.le)
    have hx' : (d+d*t)*x = a+b*t := by
      dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hright)]; ring
    obtain ⟨hn,hk⟩ := lift_spec a b d p t x hx'
    have hp := coeffs_sound _ h.1 ht
    rw [hn,hk] at hp
    exact (mul_pos_iff_of_pos_right (pow_pos (by positivity) _)).mp hp

/-- Exact integer numerator of F(c,m,Pnum/d)-24000*(A/B)*c^k-r/s. -/
def lowerPoly (m d A B r s : ℤ) (k : ℕ) (P : Row) : Row :=
  let P2 := mul P P
  let shifted := add P [2*d]
  let main := mul P2 (mul shifted shifted)
  let cross₁ := scale (40*d^2) (0 :: mul P2 [m,-1])
  let cross₂ := scale (48*d^3) (0 :: mul P [m,1])
  let freq := scale (144*d^4) (0::0::add (mul [m,-1] [m,-1]) [1])
  let error := scale (-24000*A*s*d^4) (pow [0,1] k)
  add (scale (B*s) (add (add main cross₁) (add cross₂ freq))) (add error [-B*r*d^4])

theorem lowerPoly_spec (m d A B r s : ℤ) (k : ℕ) (P : Row) (x : ℝ)
    (hd : d ≠ 0) (hB : B ≠ 0) (hs : s ≠ 0) :
    eval x (lowerPoly m d A B r s k P) =
    (B*s*d^4 : ℝ) * (extremal x m (eval x P / d) - 24000*((A:ℝ)/B)*x^k - (r:ℝ)/s) := by
  simp [lowerPoly, eval, extremal, angular]
  field_simp
  ring


inductive Partition where
  | leaf
  | split (l r : Partition)

def checkTree (p : Row) (a b d : ℤ) : Partition → Bool
  | .leaf => check a b d p
  | .split l r => checkTree p (2*a) (a+b) (2*d) l && checkTree p (a+b) (2*b) (2*d) r

theorem tree_sound (p : Row) (a b d : ℤ) (tree : Partition) (hd : 0 < d)
    (h : checkTree p a b d tree = true) {x : ℝ} (hx : (a:ℝ) ≤ d*x) (hy : (d:ℝ)*x ≤ b) :
    0 < eval x p := by
  induction tree generalizing a b d with
  | leaf => exact check_sound a b d p hd h hx hy
  | split l r il ir =>
    simp only [checkTree, Bool.and_eq_true] at h
    rcases le_or_gt (2*d*x) ((a:ℝ)+b) with hm | hm
    · apply il _ _ _ (by omega) h.1 <;> push_cast <;> linarith
    · apply ir _ _ _ (by omega) h.2 <;> push_cast <;> linarith

theorem certified_lower (m d A B r s : ℤ) (k : ℕ) (P : Row)
    (a b freqDen : ℤ) (tree : Partition) (hd : 0 < d) (hB : 0 < B) (hs : 0 < s)
    (hf : 0 < freqDen) (h : checkTree (lowerPoly m d A B r s k P) a b freqDen tree = true)
    {x : ℝ} (hx : (a:ℝ) ≤ freqDen*x) (hy : (freqDen:ℝ)*x ≤ b) :
    (r:ℝ)/s < extremal x m (eval x P / d) - 24000*((A:ℝ)/B)*x^k := by
  have hp := tree_sound _ _ _ _ _ hf h hx hy
  rw [lowerPoly_spec _ _ _ _ _ _ _ _ _ hd.ne' hB.ne' hs.ne'] at hp
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (by positivity)).mp hp)

end Kerr.IPoly
