import LewBounds
import LewCone
import LewKyFan

open LewScissorsAndBookCovers LewLab9 LewLab
open Matrix hiding gram
namespace LewLab11

/-- Each facet in a vertex star has a distinct exterior ridge. The resulting
unit shift saves one trace unit for every star facet beyond the requested rank. -/
theorem star_trace_bound {n r} (F : Finset (KSub n (r+1))) (v : Fin n) (l : ℕ) :
    sumTopEigs F l ≤ ((r:ℝ)+1)*(F.card : ℝ) - (through F v).card + l := by
  let C := through F v
  have sub : C ⊆ F := Finset.filter_subset _ _
  have cone (i : C) : v ∈ i.val.val := (Finset.mem_filter.mp i.property).2
  obtain ⟨P,hp,hc,tr,_,eq⟩ := topSum_attained (gram_psd C).1 l
  have shift := cone_gram_split C v cone
  have pos : (gram C - 1).PosSemidef := by
    rw [shift,add_sub_cancel_left]
    exact posSemidef_conjTranspose_mul_self _
  have loss := psd_trace_product pos hc
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.trace_sub,
    Matrix.trace_sub,Matrix.trace_sub,Matrix.trace_one,Fintype.card_coe] at loss
  have total : (gram C).trace = ((r:ℝ)+1)*(C.card : ℝ) := by simp [Matrix.trace,gram_diag]; ring
  have att : ((gram C)*P).trace = sumTopEigs C l := by rw [eq,sum_gram]; rfl
  have rest := trace_bound (F \ C) l
  rw [Finset.card_sdiff_of_subset sub, Nat.cast_sub (Finset.card_le_card sub)] at rest
  have split := subfamily_sum_bound F C sub l
  change _ ≤ ((r:ℝ)+1)*(F.card : ℝ) - C.card + l
  nlinarith only [att, loss, total, rest, split, tr]

theorem triangle_star_bound {n} (F : Finset (KSub n 3)) (v : Fin n) (l : ℕ) :
    sumTopEigs F l ≤ 3*(F.card : ℝ) - (through F v).card + l := by
  have h := star_trace_bound F v l
  norm_num at h
  exact h

theorem facet_moment_bound {n r l t} (F : Finset (KSub n (r+1))) (fits : l ≤ F.card)
    (base : (r+1)*l ≤ t) (test : twiceRidgePairs F*l*(F.card-l) ≤ F.card*(t-(r+1)*l)^2) :
    sumTopEigs F l ≤ t := by
  by_cases zero : F.card = 0
  · have := trace_bound F l
    rw [zero] at this
    push_cast at this
    simpa using this.trans (show 0 * ((r:ℝ) + 1) ≤ t by simp)
  have p : (0:ℝ) < F.card := by exact_mod_cast Nat.pos_of_ne_zero zero
  have v := ridge_variance F l fits
  have b := (Nat.cast_le (α := ℝ)).mpr test
  push_cast [Nat.cast_sub fits,Nat.cast_sub base] at b
  by_contra! h
  have gap : (0:ℝ) ≤ t-(r+1)*l := by exact sub_nonneg.mpr (by exact_mod_cast base)
  have sqr : ((t:ℝ)-(r+1)*l)^2 < (sumTopEigs F l-(r+1)*l)^2 := by
    apply sq_lt_sq' <;> linarith
  nlinarith only [b,v,mul_lt_mul_of_pos_left sqr p]

theorem triangle_moment_bound {n l t} (F : Finset (KSub n 3)) (fits : l ≤ F.card)
    (base : 3*l ≤ t) (test : twiceRidgePairs F*l*(F.card-l) ≤ F.card*(t-3*l)^2) :
    sumTopEigs F l ≤ t := facet_moment_bound F fits base test

end LewLab11
