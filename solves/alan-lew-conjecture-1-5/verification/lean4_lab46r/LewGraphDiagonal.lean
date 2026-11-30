import LewUniversalCutoff

open LewScissorsAndBookCovers LewLab9 LewLab11
open Matrix hiding gram
namespace LewLab21

/-- An edge family and its missing edges have complementary spectra on the
(n-1)-dimensional cycle space of singleton faces. -/
theorem graph_complement_budget {n k j} (G : Finset (KSub n 2)) (sizes : k+j+1=n)
    (hj : 0<j) (missing : WithinBudget Gᶜ j) : WithinBudget G k := by
  have hn : n ≠ 0 := by omega
  have order : Fintype.card (KSub n 2) = n.choose 2 := by
    simp [KSub,Fintype.card_finset_len]
  have count : G.card + Gᶜ.card = n.choose 2 := (Finset.card_add_card_compl G).trans order
  have dim : (k:ℝ)+j+1=n := by exact_mod_cast sizes
  have card : (G.card:ℝ)+Gᶜ.card = (n.choose 2:ℝ) := by exact_mod_cast count
  have trace (H : Finset (KSub n 2)) : (lapSimp H).trace = 2*(H.card:ℝ) := by
    rw [lap_eq,Matrix.trace_mul_comm]
    change (gram H).trace = _
    simp [Matrix.trace,gram_diag,two_mul]
  have hh := congrArg Matrix.trace (missing_facets G hn)
  rw [Matrix.trace_add,trace,trace,Matrix.trace_smul,smul_eq_mul] at hh
  have space : (cycleProjector n 0).trace = (k:ℝ)+j := by
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0)
    nlinarith only [hh,card,choose_two n,congrArg (fun z : ℝ => n*z) dim]
  have est := cycle_transfer G k j hn hj space
  unfold WithinBudget at missing ⊢
  norm_num at est missing ⊢
  nlinarith only [est,missing,card,choose_two j,choose_two k,choose_two n,dim,
    congrArg (fun z : ℝ => z^2) dim,congrArg (fun z : ℝ => z*k) dim]

/-- At k=n-2 and k=n-3 the missing graph is tested only at rank one or two. -/
theorem graph_high_ranks {n k j} (G : Finset (KSub n 2)) (sizes : k+j+1=n)
    (hj : 1 ≤ j) (hj' : j ≤ 2) : WithinBudget G k :=
  graph_complement_budget G sizes hj (base_indices Gᶜ j hj')

/-- If the complementary facets fit in a (c+2)-set, reducing them to its
two missing vertices transfers ranks c and c-1 to a graph. -/
theorem graph_block_budget {n r s k} (h : (r+1)+(s+1)=n) (F : Finset (KSub n (r+1)))
    (V : Finset (Fin n)) (size : V.card = s+3)
    (sub : ∀ t : dualFamily h F, t.val.val ⊆ V)
    (ranks : k=s+1 ∨ k=s) : WithinBudget F k := by
  by_cases sat : F.card ≤ k
  · exact (saturated_bound F sat).2
  apply (dual_budget_iff h F (by omega : k ≤ F.card)).mpr
  obtain ⟨H,card,sums⟩ := on_support (dualFamily h F) V sub
  have eq : H.card = F.card := card.trans (Finset.card_map ..)
  have hg : (s+1)+(1+1)=V.card := by omega
  let G := dualFamily hg H
  have gcard : G.card = F.card := (Finset.card_map ..).trans eq
  have g : WithinBudget G k := by
    rcases ranks with e|e
    · exact graph_high_ranks G (j := 1) (by omega) (by decide) (by decide)
    · exact graph_high_ranks G (j := 2) (by omega) (by decide) (by decide)
  unfold WithinBudget at g
  rw [sums,dual_top_sum hg H (show F.card-k ≤ H.card by omega)]
  rw [eq,show F.card-(F.card-k)=k by omega]
  change _ + sumTopEigs G k ≤ _
  rw [gcard] at g
  rw (occs := .pos [1]) [size]
  rw [Nat.cast_sub (by omega : k ≤ F.card)]
  push_cast
  norm_num at g ⊢
  linarith

end LewLab21
