import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-! Comparison on the regular angular domain and real algebra for the spin-two certificate. -/
namespace Kerr
open Set

def angular (c m L : ℝ) : ℝ :=
  L^2*(L+2)^2 + 40*c*L^2*(m-c) + 48*c*L*(m+c) + 144*c^2*(m-c)^2

def extremal (c m L : ℝ) : ℝ := angular c m L + 144*c^2

theorem radial_product (c m L u : ℝ) :
    ((L+2)^2 + 4*c*(m-c))*(L^2 + 36*c*(m-c))
      + (2*L+3)*(96*c^2-48*m*c) + 144*(u^2-c^2) = angular c m L + 144*u^2 := by
  unfold angular
  ring

theorem extremal_le_radial {a M ω m L : ℝ} (ha : |a| < M) :
    extremal (a*ω) m L ≤ angular (a*ω) m L + 144*(M*ω)^2 := by
  have h := sq_le_sq' (abs_le.mp (ha.le.trans (le_abs_self M))).1
    (abs_le.mp (ha.le.trans (le_abs_self M))).2
  rw [sq_abs] at h
  unfold extremal
  nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg ω)]

theorem large_frequency {c m L : ℝ} (hc : 33/32 ≤ |c|) (hB : 0 ≤ angular c m L) :
    151 < extremal c m L := by
  have h : (33/32 : ℝ)^2 ≤ |c|^2 := by gcongr
  rw [sq_abs] at h
  unfold extremal
  linarith

/-- The smooth endpoint factors u,v of two angular functions obey a regularized
Lagrange identity. The vanishing flux at both ends forces one interior contact. -/
theorem sturm_contact {a b L : ℝ} {p weight drift V quotient u v du dv : ℝ → ℝ}
    (hab : a < b) (hleft : p a = 0) (hright : p b = 0)
    (hflux : ContinuousOn (fun x => p x * weight x * (u x * dv x - v x * du x)) (Icc a b))
    (hweight : ∀ x ∈ Ioo a b, HasDerivAt (fun t => p t * weight t) (-drift x * weight x) x)
    (hu : ∀ x ∈ Ioo a b, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ Ioo a b, HasDerivAt v (dv x) x)
    (hdu : ∀ x ∈ Ioo a b, DifferentiableAt ℝ du x)
    (hdv : ∀ x ∈ Ioo a b, DifferentiableAt ℝ dv x)
    (heigen : ∀ x ∈ Ioo a b, -p x * deriv du x + drift x * du x + V x * u x = L*u x)
    (htrial : ∀ x ∈ Ioo a b, -p x * deriv dv x + drift x * dv x + V x * v x = quotient x*v x)
    (hpos : ∀ x ∈ Ioo a b, 0 < weight x * u x * v x) :
    ∃ x ∈ Ioo a b, quotient x = L := by
  have hd (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun t => p t * weight t * (u t * dv t - v t * du t))
        (weight x * u x * v x * (L - quotient x)) x := by
    apply ((hweight x hx).mul (((hu x hx).mul (hdv x hx).hasDerivAt).sub
      ((hv x hx).mul (hdu x hx).hasDerivAt))).congr_deriv
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination (weight x * v x) * (heigen x hx) - (weight x * u x) * (htrial x hx)
  obtain ⟨x, hx, hz⟩ := exists_hasDerivAt_eq_zero hab hflux (by simp [hleft, hright]) hd
  exact ⟨x, hx, by rcases mul_eq_zero.mp hz with h | h
                   · exact ((hpos x hx).ne' h).elim
                   · linarith⟩

/-- For the five ground sectors these two natural exponents are 2+m and 2-m.
Both endpoint powers in the flux are strictly positive, even at m = ±2. -/
theorem jacobi_flux_deriv (α β : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => (1-t)^(α+1)*(1+t)^(β+1))
      ((-(α:ℝ) + β - (α+β+2)*x) * ((1-x)^α*(1+x)^β)) x := by
  have hl := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).pow (α+1)
  have hr := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).pow (β+1)
  apply (hl.mul hr).congr_deriv
  simp [pow_succ, Nat.cast_add_one]
  ring

def p (x : ℝ) := 1-x^2
def drift (m x : ℝ) := 2*m+6*x
def potential (c m x : ℝ) := 4+(4*x-2*m)*c+p x*c^2
def localQuotient (c m x D D' : ℝ) :=
  potential c m x + drift m x*D - p x*D' - p x*D^2

theorem trial_equation {G D : ℝ → ℝ} {x d' : ℝ}
    (hG : HasDerivAt G (D x) x) (hD : HasDerivAt D d' x) (c m : ℝ) :
    let v := fun t => Real.exp (G t)
    let dv := fun t => D t * v t
    HasDerivAt v (dv x) x ∧ DifferentiableAt ℝ dv x ∧
      -p x * deriv dv x + drift m x * dv x + potential c m x * v x =
        localQuotient c m x (D x) d' * v x := by
  dsimp only
  have he := (Real.hasDerivAt_exp (G x)).comp x hG
  have hd := hD.mul he
  refine ⟨?_, hd.differentiableAt, ?_⟩
  · simpa [Function.comp_def, mul_comm] using he
  · rw [show deriv (fun t => D t * Real.exp (G t)) x = _ from hd.deriv]
    simp only [Function.comp_apply, localQuotient]
    ring


/-- Application of the contact theorem to the five Kerr ground sectors. The
positive eigenfunction is w*u; u is its regular endpoint factor. -/
theorem ground_enclosure (α β : ℕ) (c m L P ε : ℝ) (u du G D : ℝ → ℝ)
    (hsum : (α:ℝ)+β=4) (hdiff : (α:ℝ)-β=2*m)
    (huC : ContinuousOn u (Icc (-1) 1)) (hduC : ContinuousOn du (Icc (-1) 1))
    (hGC : ContinuousOn G (Icc (-1) 1)) (hDC : ContinuousOn D (Icc (-1) 1))
    (hu : ∀ x ∈ Ioo (-1) 1, HasDerivAt u (du x) x)
    (hdu : ∀ x ∈ Ioo (-1) 1, DifferentiableAt ℝ du x)
    (hG : ∀ x ∈ Ioo (-1) 1, HasDerivAt G (D x) x)
    (hD : ∀ x ∈ Ioo (-1) 1, DifferentiableAt ℝ D x)
    (hpos : ∀ x ∈ Ioo (-1) 1, 0 < u x)
    (hODE : ∀ x ∈ Ioo (-1) 1,
      -p x * deriv du x + drift m x * du x + potential c m x * u x = L * u x)
    (hcert : ∀ x ∈ Ioo (-1) 1, |localQuotient c m x (D x) (deriv D x) - P| ≤ ε) :
    |L - P| ≤ ε := by
  let W := fun x : ℝ => (1-x)^α*(1+x)^β
  let v := fun x => Real.exp (G x)
  let dv := fun x => D x * v x
  have hW (x : ℝ) :
      HasDerivAt (fun t => p t * W t) (-(drift m x) * W x) x := by
    have hf : (fun t => p t * W t) = (fun t : ℝ => (1-t)^(α+1)*(1+t)^(β+1)) := by
      ext t
      simp only [p, W, pow_succ]
      ring
    rw [hf]
    apply (jacobi_flux_deriv α β x).congr_deriv
    congr 1
    unfold drift
    rw [hsum]
    linarith
  have htrial (x : ℝ) (hx : x ∈ Ioo (-1) 1) :=
    trial_equation (hG x hx) (hD x hx).hasDerivAt c m
  have hvC : ContinuousOn v (Icc (-1) 1) := hGC.rexp
  have hdvC : ContinuousOn dv (Icc (-1) 1) := hDC.mul hvC
  obtain ⟨x, hx, heq⟩ := sturm_contact (p := p) (weight := W) (drift := drift m)
    (V := potential c m) (u := u) (du := du) (v := v) (dv := dv)
    (by norm_num : (-1:ℝ) < 1) (by norm_num [p]) (by norm_num [p])
    (by apply ContinuousOn.mul _ ((huC.mul hdvC).sub (hvC.mul hduC))
        dsimp [p, W]
        fun_prop) (fun x _ => hW x) hu (fun x hx => (htrial x hx).1)
    hdu (fun x hx => (htrial x hx).2.1) hODE (fun x hx => (htrial x hx).2.2)
    (by intro x hx
        have hp := hpos x hx
        have h₁ : 0 < 1-x := sub_pos.mpr hx.2
        have h₂ : 0 < 1+x := by linarith [hx.1]
        dsimp [W, v]
        positivity)
  simpa [heq] using hcert x hx

/-- A de Casteljau evaluation uses n+1 entries starting at k. -/
def casteljau (t : ℝ) (b : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => b k
  | n+1, k => (1-t)*casteljau t b n k + t*casteljau t b n (k+1)

theorem casteljau_positive {t : ℝ} (ht : t ∈ Icc 0 1) (b : ℕ → ℝ)
    (n k : ℕ) (hb : ∀ i, k ≤ i → i ≤ k+n → 0 < b i) : 0 < casteljau t b n k := by
  induction n generalizing k with
  | zero => exact hb k le_rfl (by omega)
  | succ n ih =>
    have h₀ := ih k (fun i hi hj => hb i hi (by omega))
    have h₁ := ih (k+1) (fun i hi hj => hb i (by omega) (by omega))
    simp only [casteljau]
    rcases eq_or_lt_of_le ht.1 with heq | hpos
    · subst t; simpa using h₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) h₀.le) (mul_pos hpos h₁)

/-- The restriction to [0,s] has control points from the left edge of the triangle. -/
theorem casteljau_left (s t : ℝ) (b : ℕ → ℝ) (n k : ℕ) :
    casteljau t (fun j => casteljau s b j k) n 0 = casteljau (s*t) b n k := by
  -- Commutation with an affine combination lets us peel off one control level.
  have linear (a d : ℕ → ℝ) (A B : ℝ) (i j : ℕ) :
      casteljau t (fun h => A*a h + B*d h) i j =
      A*casteljau t a i j + B*casteljau t d i j := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih => simp only [casteljau, ih]; ring
  have shift (a : ℕ → ℝ) (i j : ℕ) :
      casteljau t a i (j+1) = casteljau t (fun h => a (h+1)) i j := by
    induction i generalizing j with
    | zero => rfl
    | succ i ih => simp only [casteljau, ih j, ih (j+1)]
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [casteljau, shift (fun j => casteljau s b j k) n 0, casteljau, linear, ih]
    ring


theorem casteljau_reverse (t : ℝ) (a b : ℕ → ℝ) (n k l : ℕ)
    (h : ∀ i ≤ n, a (k+i) = b (l+n-i)) :
    casteljau t a n k = casteljau (1-t) b n l := by
  induction n generalizing k l with
  | zero => simpa [casteljau] using h 0 (by omega)
  | succ n ih =>
    have h₀ := ih k (l+1) (by intro i hi; convert h i (by omega) using 2; omega)
    have h₁ := ih (k+1) l (by intro i hi; convert h (i+1) (by omega) using 2 <;> omega)
    simp only [casteljau, h₀, h₁]
    ring

theorem casteljau_right (s t : ℝ) (b : ℕ → ℝ) (n k : ℕ) :
    casteljau t (fun j => casteljau s b (n-j) (k+j)) n 0 =
      casteljau (s+(1-s)*t) b n k := by
  let rev := fun j => b (k+n-j)
  calc
    _ = casteljau (1-t) (fun j => casteljau (1-s) rev j 0) n 0 := by
      apply casteljau_reverse
      intro i hi
      simp only [Nat.zero_add]
      apply casteljau_reverse
      intro j hj
      dsimp [rev]
      congr 1
      omega
    _ = casteljau ((1-s)*(1-t)) rev n 0 := casteljau_left .. 
    _ = _ := by
      rw [show s+(1-s)*t = 1-((1-s)*(1-t)) by ring]
      apply casteljau_reverse
      intro i _
      simp [rev]

/-- Both children positive on the closed unit interval certify their parent. -/
theorem casteljau_bisect {b : ℕ → ℝ} {n k : ℕ}
    (hl : ∀ t ∈ Icc (0:ℝ) 1, 0 < casteljau t (fun j => casteljau (1/2) b j k) n 0)
    (hr : ∀ t ∈ Icc (0:ℝ) 1, 0 < casteljau t (fun j => casteljau (1/2) b (n-j) (k+j)) n 0)
    {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < casteljau t b n k := by
  rcases le_or_gt t (1/2) with h | h
  · have hx := hl (2*t) ⟨by linarith [ht.1], by linarith⟩
    rwa [casteljau_left, show (1/2:ℝ)*(2*t)=t by ring] at hx
  · have hx := hr (2*t-1) ⟨by linarith, by linarith [ht.2]⟩
    rwa [casteljau_right, show (1/2:ℝ)+(1-1/2)*(2*t-1)=t by ring] at hx

end Kerr
