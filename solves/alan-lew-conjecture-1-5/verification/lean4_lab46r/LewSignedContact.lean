import LewCoface

open LewScissorsAndBookCovers
namespace LewLab30

/-- With each selected face oriented by its incidence in the same coface,
the boundary Gram quadratic form is a centered sum of squares. -/
theorem signed_coface_energy {n d : ℕ} (Q : KSub n (d+2))
    (S : Finset (KSub n (d+1))) (sub : ∀ f ∈ S, f.val ⊆ Q.val)
    (x : KSub n (d+1) → ℝ) :
    (∑ e : KSub n d, (∑ f ∈ S, x f * Bmat n (d+1) f Q * Bmat n d e f)^2) =
      ((d:ℝ)+2) * (∑ f ∈ S, (x f)^2) - (∑ f ∈ S, x f)^2 := by
  classical
  let b := Bmat n (d+1)
  have unit (f) (hf : f ∈ S) : b f Q * b f Q = 1 := by
    simp only [b,Bmat_sq_eq_Cmat,Cmat,if_pos (sub f hf)]
  have entry (f) (hf : f ∈ S) (g) (hg : g ∈ S) :
      (x f*b f Q)*(x g*b g Q)*kernel f g =
        (if f=g then ((d:ℝ)+2)*(x f)^2 else 0) - x f*x g := by
    by_cases h : f=g
    · subst g
      rw [if_pos rfl,kernel_diag]
      linear_combination ((x f)^2*((d:ℝ)+1)) * unit f hf
    · rw [if_neg h,kernel_upper h Q (sub f hf) (sub g hg)]
      change (x f*b f Q)*(x g*b g Q)*(-(b f Q*b g Q)) = _
      linear_combination -(x f*x g*(b g Q)^2) * unit f hf - (x f*x g) * unit g hg
  have expand (e : KSub n d) :
      (∑ f ∈ S, x f*b f Q*Bmat n d e f)^2 =
      ∑ f ∈ S, ∑ g ∈ S, (x f*b f Q)*(x g*b g Q)*(Bmat n d e f*Bmat n d e g) := by
    rw [sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by ring
  change (∑ e : KSub n d, (∑ f ∈ S, x f*b f Q*Bmat n d e f)^2) = _
  simp_rw [expand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ f ∈ S, ∑ g ∈ S, ((if f=g then ((d:ℝ)+2)*(x f)^2 else 0) - x f*x g) := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g hg => by
        rw [← Finset.mul_sum]
        exact entry f hf g hg
    _ = _ := by
      simp [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,sq]

/-- Exact signed contact for t selected ridges of an r-dimensional simplex. -/
theorem signed_contact {n d : ℕ} (Q : KSub n (d+2))
    (S : Finset (KSub n (d+1))) (sub : ∀ f ∈ S, f.val ⊆ Q.val) :
    (∑ e : KSub n d, (∑ f ∈ S, Bmat n (d+1) f Q * Bmat n d e f)^2) =
      (S.card:ℝ) * ((d:ℝ)+2-S.card) := by
  have h := signed_coface_energy Q S sub (fun _ => 1)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  linarith only [h]

/-- Select arbitrary intermediate ridge rows in the two successive boundary
matrices. Only the selected ridges contained in Q contribute to its column. -/
theorem masked_boundary_contact {n d : ℕ} (Q : KSub n (d+2)) (A : Finset (KSub n (d+1))) :
    let t := (A.filter fun f => f.val ⊆ Q.val).card
    let mask : Matrix (KSub n (d+1)) (KSub n (d+1)) ℝ := Matrix.diagonal (fun f => if f ∈ A then 1 else 0)
    (∑ e, ((Bmat n d * mask * Bmat n (d+1)) e Q)^2) = (t:ℝ)*((d:ℝ)+2-t) := by
  classical
  let S := A.filter fun f => f.val ⊆ Q.val
  apply Eq.trans _ (signed_contact Q S (fun _ hf => (Finset.mem_filter.mp hf).2))
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  change (∑ f, (Bmat n d * Matrix.diagonal (fun f => if f ∈ A then (1:ℝ) else 0)) e f *
      Bmat n (d+1) f Q) = _
  simp only [Matrix.mul_diagonal,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro f _
  by_cases h : f.val ⊆ Q.val
  · simp [h,mul_comm]
  · simp [h,Bmat_eq_zero_of_not_sub f Q h]

end LewLab30
