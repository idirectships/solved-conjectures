import LewRemainingEndpoints

open LewScissorsAndBookCovers LewLab LewLab9 LewLab11 LewLab21
namespace LewLab30

/-- Uniform upper bound on the diagonal excess, obtained by balancing the
trimmed estimate against the complete simplex cap. -/
theorem diagonal_excess {n r c : ℕ} (F : Finset (KSub n (r+1)))
    (dim : n=r+1+c) (hc : 5 ≤ c) :
    sumTopEigs F c ≤ F.card + ((r:ℝ)*c + (c.choose 2 : ℕ) +
      c*(3*(c:ℝ)-1)/(2*(4*c+1))) := by
  have lo := weighted_diagonal_estimate F (fun _ => 1) (by simp) (by simp) dim hc
  have lap : weightedLap F (fun _ => 1) = lapSimp F := by
    ext i j
    simp [weightedLap_entry,lapSimp]
  rw [topSum_congr lap _ (lapSimp_posSemidef F).1,native_topSum] at lo
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at lo
  have cap := sum_support_cap F Finset.univ (fun _ => Finset.subset_univ _) c
  simp only [Finset.card_univ,Fintype.card_fin] at cap
  rw [show (n:ℝ)=r+1+c by exact_mod_cast dim] at cap
  have pos : 0 < 2*(4*(c:ℝ)+1) := by positivity
  have paid : (sumTopEigs F c - (F.card + r*(c:ℝ) + (c.choose 2 : ℕ))) * (2*(4*c+1)) ≤
      c*(3*(c:ℝ)-1) := by
    nlinarith only [lo,mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg (α := ℝ) c),
      congrArg (fun z : ℝ => (4*c+1)*z) (choose_two c)]
  linarith only [(le_div_iff₀ pos).mpr paid]

/-- Facet weights bounded by a common amplitude have an intercept reduced
by the same factor. The facet sum retains coefficient one. -/
private theorem amplitude_bound {n r k} (F : Finset (KSub n (r+1))) (w : KSub n (r+1) → ℝ)
    (lo : ∀ f ∈ F, 0 ≤ w f) {a b : ℝ} (pos : 0<a) (hi : ∀ f ∈ F, w f ≤ a)
    (unit : ∀ H ⊆ F, sumTopEigs H k ≤ H.card+b) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f)+a*b := by
  let v (f : KSub n (r+1)) := w f/a
  have nonneg (f) (hf : f ∈ F) : 0 ≤ v f := div_nonneg (lo f hf) pos.le
  have atMost (f) (hf : f ∈ F) : v f ≤ 1 := (div_le_one pos).mpr (hi f hf)
  have scale (f) : a*v f=w f := by dsimp [v]; field_simp
  have lap : weightedLap F w = a • weightedLap F v := by
    simp only [weightedLap,Finset.smul_sum,smul_smul,scale]
  have wt : a*(∑ f ∈ F, v f) = ∑ f ∈ F, w f := by simp only [Finset.mul_sum,scale]
  obtain ⟨P,hp,hc,rank,_,att⟩ := topSum_attained (weightedLap_psd F w lo).1 k
  have test := contraction_topSum (weightedLap_psd F v nonneg) k hp hc rank
  have bnd := weighted_affine_bound F v nonneg atMost (k := k) (a := 1) (b := b)
    (fun H sub => by simpa using unit H sub)
  simp only [one_mul] at bnd
  rw [← att,lap,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,← wt,← mul_add]
  exact mul_le_mul_of_nonneg_left (test.trans bnd) pos.le

/-- A dimension-dependent amplitude bound which closes the whole diagonal
weight window, without any assumption on the facet family. -/
theorem weighted_amplitude_tail {n r c k : ℕ} (F : Finset (KSub n (r+1))) (dim : n=r+1+c)
    (hc : 5 ≤ c) (w : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f)
    {a : ℝ} (pos : 0<a) (cap : a ≤ 1) (hi : ∀ f ∈ F, w f ≤ a) (rank : c ≤ k)
    (price : a*((r:ℝ)*c+(c.choose 2 : ℕ)+c*(3*(c:ℝ)-1)/(2*(4*c+1))) ≤ r*c+(c.choose 2 : ℕ)) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  rcases rank.eq_or_lt with rfl|lt
  · have h := amplitude_bound F w lo pos hi (fun H _ => diagonal_excess H dim hc)
    linarith only [h,price]
  · exact weighted_universal_cutoff F w lo (fun f hf => (hi f hf).trans cap)
      Finset.univ (fun _ _ => Finset.subset_univ _) (by simp; omega)

private theorem four_excess {n r} (F : Finset (KSub n (r+1))) (dim : n=r+5) :
    sumTopEigs F 4 ≤ F.card+(4*(r:ℝ)+9) := by
  by_cases ok : WithinBudget F 4
  · unfold WithinBudget at ok
    norm_num [Nat.choose] at ok
    linarith
  have residual := (four_rank_or_size F dim (k := 4)).resolve_left ok
  have ge : 11 ≤ F.card := by
    by_contra! tiny
    have : 8 ≤ F.card := by rcases residual with bad|good <;> omega
    rcases (show F.card=8 ∨ F.card=9 ∨ F.card=10 by omega) with h|h
    · exact ok (small_dense_ranks F (Or.inr ⟨rfl,h⟩))
    · exact ok (four_nine_ten_rank_four F dim h)
  have cap := sum_support_cap F Finset.univ (fun _ => Finset.subset_univ _) 4
  simp only [Finset.card_univ,Fintype.card_fin] at cap
  rw [show (n:ℝ)=r+5 by exact_mod_cast dim] at cap
  have m : (11:ℝ) ≤ F.card := by exact_mod_cast ge
  norm_num at cap
  linarith

/-- In every positive codimension the entire exact diagonal and its tail
hold on the cube with side length c/(c+1), uniformly in dimension r ≥ 2. -/
theorem weighted_capped_tail {n r c k : ℕ} (F : Finset (KSub n (r+1))) (dim : n=r+1+c)
    (hr : 2 ≤ r) (hc : 1 ≤ c) (w : KSub n (r+1) → ℝ) (lo : ∀ f ∈ F, 0 ≤ w f)
    (hi : ∀ f ∈ F, w f ≤ (c:ℝ)/(c+1)) (rank : c ≤ k) :
    topSum (weightedLap_psd F w lo).1 k ≤ (∑ f ∈ F, w f) + r*k + (k.choose 2 : ℕ) := by
  have cp : (0:ℝ)<c := by exact_mod_cast (show 0 < c by omega)
  have cap : (c:ℝ)/(c+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have one (f) (hf : f ∈ F) := (hi f hf).trans cap
  by_cases above : c<k
  · exact weighted_universal_cutoff F w lo one Finset.univ (fun _ _ => Finset.subset_univ _)
      (by simp; omega)
  have eq : k=c := by omega
  subst k
  by_cases small : c ≤ 3
  · have b := weighted_affine_bound F w lo one (k := c) (a := 1) (b := (r:ℝ)*c+(c.choose 2 : ℕ))
      (fun H _ => by simpa [WithinBudget,add_assoc] using codimension_le_three H (by omega : n ≤ r+4) c)
    simpa [add_assoc] using b
  by_cases four : c=4
  · subst c
    have h := amplitude_bound F w lo (a := (4:ℝ)/5) (by norm_num)
      (fun f hf => by simpa only [Nat.cast_ofNat,show (4:ℝ)+1=5 by norm_num] using hi f hf) (fun H _ => four_excess H (by omega))
    have dimR : (2:ℝ) ≤ r := by exact_mod_cast hr
    norm_num [Nat.choose] at h ⊢
    linarith
  apply weighted_amplitude_tail F dim (by omega) w lo (by positivity) cap hi le_rfl
  let R := (r:ℝ)*c+(c.choose 2 : ℕ)
  let g := (c:ℝ)*(3*c-1)/(2*(4*c+1))
  have delta : g ≤ ((c:ℝ)-1)/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*(4*c+1))).mpr
    nlinarith only [sq_nonneg ((c:ℝ)-3),show (5:ℝ) ≤ c by exact_mod_cast (show 5 ≤ c by omega)]
  have cash : (c:ℝ)*g ≤ R := by
    dsimp [R]
    nlinarith only [mul_le_mul_of_nonneg_left delta cp.le,choose_two c,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) r) cp.le]
  change ((c:ℝ)/(c+1))*(R+g) ≤ R
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<c+1)]
  linarith only [cash]

end LewLab30
