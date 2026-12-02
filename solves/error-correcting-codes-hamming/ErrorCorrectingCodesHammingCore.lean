import Mathlib

namespace ErrorCorrectingCodesHammingCore

open Finset

section Words

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

def hammingSphere (x : Fin n → α) (r : ℕ) : Finset (Fin n → α) :=
  univ.filter fun y => hammingDist x y = r

def hammingBall (x : Fin n → α) (r : ℕ) : Finset (Fin n → α) :=
  univ.filter fun y => hammingDist x y ≤ r

def hammingBallVol (n q r : ℕ) : ℕ :=
  ∑ i ∈ range (r + 1), Nat.choose n i * (q - 1) ^ i

private def differences (x y : Fin n → α) : Finset (Fin n) :=
  univ.filter fun i => x i ≠ y i

/-- Fixing the error positions leaves an independent choice at each such position. -/
private theorem card_fixed_support (x : Fin n → α) (s : Finset (Fin n)) :
    (univ.filter fun y => differences x y = s).card = (Fintype.card α - 1) ^ s.card := by
  let choices (i : Fin n) := if i ∈ s then univ.erase (x i) else {x i}
  have hf : (univ.filter fun y => differences x y = s) = Fintype.piFinset choices := by
    ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [Finset.ext_iff]
    apply forall_congr'
    intro i
    by_cases hi : i ∈ s <;> simp [differences, choices, hi, eq_comm]
  rw [hf, Fintype.card_piFinset]
  calc
    _ = ∏ i : Fin n, (if i ∈ s then Fintype.card α - 1 else 1) := by
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ s <;> simp [choices, hi, card_erase_of_mem]
    _ = _ := by simp [prod_ite_mem]

theorem card_hammingSphere (x : Fin n → α) (r : ℕ) :
    (hammingSphere x r).card = Nat.choose n r * (Fintype.card α - 1) ^ r := by
  let supports := (univ : Finset (Fin n)).powersetCard r
  have hf := sum_card_fiberwise_eq_card_filter univ supports (differences x)
  have hs : (univ.filter fun y => differences x y ∈ supports) = hammingSphere x r := by
    ext y
    simp [supports, hammingSphere, differences, hammingDist]
  rw [← hs, ← hf]
  calc
    _ = supports.card * (Fintype.card α - 1) ^ r := by
      apply sum_const_nat
      intro s hs'
      rw [card_fixed_support, (mem_powersetCard.mp hs').2]
    _ = _ := by simp [supports]

theorem card_hammingBall (x : Fin n → α) (r : ℕ) :
    (hammingBall x r).card = ∑ i ∈ range (r + 1), Nat.choose n i * (Fintype.card α - 1) ^ i := by
  simp_rw [← card_hammingSphere x]
  simpa [hammingSphere, hammingBall, Nat.lt_succ_iff] using
    (sum_card_fiberwise_eq_card_filter univ (range (r + 1)) (hammingDist x)).symm

def HasMinDist (C : Finset (Fin n → α)) (d : ℕ) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v

variable {C : Finset (Fin n → α)} {d t : ℕ} {u v c c' y : Fin n → α}

omit [Fintype α] in
theorem nearest_neighbor_strict_of_minDist (h : HasMinDist C (2 * t + 1))
    (hc : c ∈ C) (hc' : c' ∈ C) (hne : c' ≠ c) (hy : hammingDist c y ≤ t) :
    hammingDist c y < hammingDist c' y := by
  have := h c hc c' hc' hne.symm
  have := hammingDist_triangle_right c c' y
  omega

omit [Fintype α] in
theorem unique_decoding_of_minDist (h : HasMinDist C (2 * t + 1))
    (hc : c ∈ C) (hc' : c' ∈ C) (hy : hammingDist c y ≤ t) (hy' : hammingDist c' y ≤ t) :
    c' = c := by
  by_contra hn
  have := h c hc c' hc' (Ne.symm hn)
  have := hammingDist_triangle_right c c' y
  omega

theorem hammingBall_disjoint_of_minDist (h : HasMinDist C (2 * t + 1))
    (hu : u ∈ C) (hv : v ∈ C) (hne : u ≠ v) : Disjoint (hammingBall u t) (hammingBall v t) := by
  apply disjoint_left.mpr
  intro z hz hz'
  exact hne (unique_decoding_of_minDist h hv hu (mem_filter.mp hz').2 (mem_filter.mp hz).2)

private theorem card_packed_balls (h : HasMinDist C (2 * t + 1)) :
    (C.biUnion fun c => hammingBall c t).card = C.card * hammingBallVol n (Fintype.card α) t := by
  rw [card_biUnion (fun _ hu _ hv hne => hammingBall_disjoint_of_minDist h hu hv hne)]
  exact sum_const_nat fun x _ => card_hammingBall x t

theorem hamming_bound (h : HasMinDist C (2 * t + 1)) :
    C.card * (∑ i ∈ range (t + 1), Nat.choose n i * (Fintype.card α - 1) ^ i) ≤
      Fintype.card α ^ n := by
  simpa [card_packed_balls h, hammingBallVol] using
    card_le_univ (C.biUnion fun c => hammingBall c t)

theorem singleton_bound (hd : 1 ≤ d) (hdn : d ≤ n) (h : HasMinDist C d) :
    C.card ≤ Fintype.card α ^ (n - d + 1) := by
  let k := n - d + 1
  let e := Fin.castLEEmb (show k ≤ n by dsimp [k]; omega)
  let project (x : C) (i : Fin k) := x.val (e i)
  have hinj : Function.Injective project := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have hl := h _ x.property _ y.property hne
    have hsub : differences x.val y.val ⊆ (univ.map e)ᶜ := by
      intro i hi
      simp only [mem_compl, mem_map, mem_univ, true_and, not_exists]
      rintro j rfl
      exact (mem_filter.mp hi).2 (congrFun hxy j)
    have hu := card_le_card hsub
    simp only [card_compl, Fintype.card_fin, card_map, card_univ] at hu
    change d ≤ (differences x.val y.val).card at hl
    dsimp [k] at hu
    omega
  simpa using Fintype.card_le_of_injective project hinj

theorem gilbert_varshamov_bound (α : Type*) [Fintype α] [DecidableEq α] (n d : ℕ) (hd : 1 ≤ d) :
    ∃ C : Finset (Fin n → α), HasMinDist C d ∧
      Fintype.card α ^ n ≤ C.card * (∑ i ∈ range d, Nat.choose n i * (Fintype.card α - 1) ^ i) := by
  classical
  let codes := univ.filter fun C : Finset (Fin n → α) => HasMinDist C d
  have hmem (C : Finset (Fin n → α)) : C ∈ codes ↔ HasMinDist C d := by simp [codes]
  obtain ⟨C, hC, hmax⟩ := codes.exists_max_image card
    ⟨∅, (hmem _).2 (by simp [HasMinDist])⟩
  have h := (hmem C).1 hC
  refine ⟨C, h, ?_⟩
  have cover : (C.biUnion fun c => hammingBall c (d - 1)) = univ := by
    apply eq_univ_of_forall
    intro y
    by_contra hmiss
    have far (c) (hc : c ∈ C) : d ≤ hammingDist c y := by
      by_contra! hlt
      exact hmiss (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩)
    have hy : y ∉ C := by
      intro hy
      have := far y hy
      simp at this
      omega
    have hins : HasMinDist (insert y C) d := by
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | huC <;> rcases mem_insert.mp hv with rfl | hvC
      · exact (huv rfl).elim
      · rw [hammingDist_comm]; exact far v hvC
      · exact far u huC
      · exact h u huC v hvC huv
    have hm := hmax _ ((hmem _).2 hins)
    rw [card_insert_of_notMem hy] at hm
    omega
  have bound := @card_biUnion_le _ _ _ C (fun c => hammingBall c (d - 1))
  rw [cover] at bound
  simpa [card_hammingBall, Nat.sub_add_cancel hd] using bound

end Words

section Binary

variable {n d : ℕ} {C : Finset (Fin n → Bool)}

/-- Each pair of opposite bits occurs in both orders. -/
private theorem coordinate_disagreements (C : Finset (Fin n → Bool)) (i : Fin n) :
    2 * (∑ u ∈ C, ∑ v ∈ C, if u i ≠ v i then 1 else 0) ≤ C.card ^ 2 := by
  let a := (C.filter fun u => u i = true).card
  let b := (C.filter fun u => u i ≠ true).card
  have hab : a + b = C.card := card_filter_add_card_filter_not _
  have row (u : Fin n → Bool) :
      (∑ v ∈ C, if u i ≠ v i then 1 else 0) = if u i = true then b else a := by
    rw [sum_boole]
    cases u i
    · change (C.filter fun v => false ≠ v i).card = a
      congr 1
      apply filter_congr
      intro v _
      cases v i <;> decide
    · change (C.filter fun v => true ≠ v i).card = b
      congr 1
      apply filter_congr
      intro v _
      exact ne_comm
  simp_rw [row]
  rw [sum_ite]
  simp only [sum_const, nsmul_eq_mul]
  change 2 * (a * b + b * a) ≤ C.card ^ 2
  rw [← hab]
  nlinarith only [four_mul_le_sq_add a b]

theorem plotkin_bound (h : HasMinDist C d) (hn : n < 2 * d) :
    C.card * (2 * d - n) ≤ 2 * d := by
  by_cases hzero : C.card = 0
  · simp [hzero]
  let total := ∑ u ∈ C, ∑ v ∈ C, hammingDist u v
  have lower : C.card * (C.card - 1) * d ≤ total := by
    have row (u) (hu : u ∈ C) : (C.card - 1) * d ≤ ∑ v ∈ C, hammingDist u v := calc
      _ = ∑ _ ∈ C.erase u, d := by simp [card_erase_of_mem hu]
      _ ≤ ∑ v ∈ C.erase u, hammingDist u v := by
        exact sum_le_sum fun v hv => h u hu v (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm
      _ = _ := by simpa using C.sum_erase_add (hammingDist u) hu
    simpa [total, mul_assoc] using sum_le_sum row
  have upper : 2 * total ≤ n * C.card ^ 2 := by
    have dist (u v : Fin n → Bool) : hammingDist u v =
        ∑ i, if u i ≠ v i then 1 else 0 :=
      (sum_boole (R := ℕ) (fun i => u i ≠ v i) univ).symm
    dsimp [total]
    simp_rw [dist, sum_comm (s := C) (t := univ)]
    rw [mul_sum]
    simpa using sum_le_sum (s := univ) (fun i _ => coordinate_disagreements C i)
  have both := (Nat.mul_le_mul_left 2 lower).trans upper
  have reduced : (C.card - 1) * (2 * d) ≤ n * C.card := by
    apply Nat.le_of_mul_le_mul_left (c := C.card) _ (by omega)
    nlinarith only [both]
  have hM : C.card - 1 + 1 = C.card := by omega
  have hd : 2 * d - n + n = 2 * d := by omega
  nlinarith only [reduced, congrArg (· * (2 * d)) hM, congrArg (C.card * ·) hd]

end Binary

theorem linear_minDist_iff_minWeight {n : ℕ} (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (d : ℕ) :
    (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ hammingDist u v) ↔
      (∀ c ∈ C, c ≠ 0 → d ≤ hammingNorm c) := by
  constructor
  · intro h c hc hn
    exact h c hc 0 C.zero_mem hn
  · intro h u hu v hv hn
    rw [hammingDist_eq_hammingNorm]
    exact h _ (C.add_mem (C.neg_mem hu) hv) (fun hz => hn (neg_add_eq_zero.mp hz))

/-- Column j is the three-bit expansion of j + 1, least significant bit first. -/
def hamming74H : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  fun i j => (((j.val + 1) / 2 ^ i.val : ℕ) : ZMod 2)

def hamming74 : Submodule (ZMod 2) (Fin 7 → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin hamming74H)

instance (c : Fin 7 → ZMod 2) : Decidable (c ∈ hamming74) :=
  inferInstanceAs (Decidable (hamming74H.mulVec c = 0))

def hamming74Finset : Finset (Fin 7 → ZMod 2) :=
  univ.filter fun c => c ∈ hamming74

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem card_hamming74 : hamming74Finset.card = 16 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem hamming74_minWeight : ∀ c ∈ hamming74, c ≠ 0 → 3 ≤ hammingNorm c := by decide +kernel

theorem hamming74_hasMinDist : HasMinDist hamming74Finset 3 := by
  intro u hu v hv
  exact (linear_minDist_iff_minWeight hamming74 3).2 hamming74_minWeight
    u (mem_filter.mp hu).2 v (mem_filter.mp hv).2

theorem hamming74_exists_weight_three : ∃ c ∈ hamming74, hammingNorm c = 3 := by
  exact ⟨fun j => if j.val < 3 then 1 else 0, by decide +kernel, by decide +kernel⟩

theorem hamming74_perfect_equality :
    hamming74Finset.card * (∑ i ∈ range 2, Nat.choose 7 i * (Fintype.card (ZMod 2) - 1) ^ i) =
      Fintype.card (ZMod 2) ^ 7 := by
  rw [card_hamming74, ZMod.card]
  decide

theorem hamming74_perfect_covering :
    hamming74Finset.biUnion (fun c => hammingBall c 1) = univ := by
  apply eq_univ_of_card
  rw [card_packed_balls (t := 1) hamming74_hasMinDist]
  simpa [hammingBallVol] using hamming74_perfect_equality

def hamming74Syndrome (y : Fin 7 → ZMod 2) : Fin 3 → ZMod 2 := hamming74H.mulVec y

/-- Flip the coordinate whose parity-check column equals the received syndrome. -/
def decodeHamming74 (y : Fin 7 → ZMod 2) : Fin 7 → ZMod 2 :=
  fun j => if hamming74Syndrome y = hamming74H.col j then y j + 1 else y j

theorem hamming74Syndrome_codeword {c : Fin 7 → ZMod 2} (hc : c ∈ hamming74) :
    hamming74Syndrome c = 0 := hc

theorem hamming74Syndrome_single_error {c : Fin 7 → ZMod 2} (hc : c ∈ hamming74) (j : Fin 7) :
    hamming74Syndrome (c + Pi.single j 1) = fun i => hamming74H i j := by
  change hamming74H.mulVec c = 0 at hc
  rw [hamming74Syndrome, Matrix.mulVec_add, hc, zero_add, Matrix.mulVec_single_one]
  rfl

private theorem column_nonzero : ∀ j, hamming74H.col j ≠ 0 := by decide +kernel

private theorem column_injective : Function.Injective hamming74H.col := by
  change ∀ j k, hamming74H.col j = hamming74H.col k → j = k
  decide +kernel

theorem decodeHamming74_correct :
    ∀ c ∈ hamming74, ∀ y : Fin 7 → ZMod 2, hammingDist c y ≤ 1 → decodeHamming74 y = c := by
  intro c hc y hy
  by_cases heq : c = y
  · subst y
    funext k
    simp [decodeHamming74, hamming74Syndrome_codeword hc, (column_nonzero k).symm]
  have hpos := hammingDist_pos.mpr heq
  have hone : (differences c y).card = 1 := show hammingDist c y = 1 by omega
  obtain ⟨j, hj⟩ := card_eq_one.mp hone
  have at_bit (k : Fin 7) : c k ≠ y k ↔ k = j := by
    simpa [differences] using (show k ∈ differences c y ↔ k ∈ ({j} : Finset (Fin 7)) by rw [hj])
  have flip : ∀ a b : ZMod 2, a ≠ b → b = a + 1 := by decide
  have err : y = c + Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      simpa using flip _ _ ((at_bit j).2 rfl)
    · simpa [Pi.single_eq_of_ne hk] using (not_ne_iff.mp (mt (at_bit k).1 hk)).symm
  have syn : hamming74Syndrome y = hamming74H.col j := by
    rw [err]; exact hamming74Syndrome_single_error hc j
  funext k
  by_cases hk : k = j
  · subst k
    simp [decodeHamming74, syn, flip _ _ ((at_bit j).2 rfl), add_assoc, CharTwo.add_self_eq_zero]
  · have hcol : hamming74H.col j ≠ hamming74H.col k := fun h => hk (column_injective h).symm
    simpa [decodeHamming74, syn, hcol] using (not_ne_iff.mp (mt (at_bit k).1 hk)).symm

end ErrorCorrectingCodesHammingCore
