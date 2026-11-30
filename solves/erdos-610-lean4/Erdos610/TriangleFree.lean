import Erdos610.Basic

/-! # Counting independent sets by their trace outside a closed neighborhood -/

namespace Erdos610
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private lemma powerset_weight (U : Finset V) :
    2 * (∑ A ∈ U.powerset, A.card) = U.card * 2 ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert u U hu ih =>
    rw [sum_powerset_insert hu, card_insert_of_notMem hu]
    have h : ∀ A ∈ U.powerset, (insert u A).card = A.card + 1 := by
      intro A hA
      exact card_insert_of_notMem fun ha ↦ hu (mem_powerset.mp hA ha)
    simp_rw [sum_congr rfl h, sum_add_distrib, sum_const, smul_eq_mul, mul_one, card_powerset,
      pow_succ]
    nlinarith

/-- Summation over one exterior trace. If the center is absent, every subset of
the available neighbors is possible, since those neighbors form an independent set. -/
private lemma trace_sum (v : V) (X : Finset V) (hi : G.IsIndepSet (X : Set V))
    (hout : ∀ x ∈ X, x ≠ v ∧ ¬ G.Adj v x) (ht : G.CliqueFree 3)
    (f : Finset V → ℕ) :
    let N := G.neighborFinset v
    let U := N.filter (fun u ↦ ∀ x ∈ X, ¬G.Adj u x)
    ∑ I ∈ univ.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ I \ insert v N = X), f I =
      f (insert v X) + ∑ A ∈ U.powerset, f (X ∪ A) := by
  classical
  intro N U
  let P := U.powerset.image (fun A ↦ X ∪ A)
  have hN {u : V} : u ∈ N ↔ G.Adj v u := G.mem_neighborFinset v u
  have hU {u : V} : u ∈ U ↔ G.Adj v u ∧ ∀ x ∈ X, ¬G.Adj u x := by
    simp only [U, mem_filter, hN]
  have monoN := G.isIndepSet_neighborSet_of_triangleFree ht v
  have hparts (A : Finset V) (ha : A ⊆ U) : (X ∪ A) ∩ N = A := by
    ext u
    simp only [mem_inter, mem_union, hN]
    grind
  have hnmem : insert v X ∉ P := by
    intro hp
    obtain ⟨A, ha, he⟩ := mem_image.mp hp
    have hv : v ∈ X ∪ A := he ▸ mem_insert_self ..
    rcases mem_union.mp hv with hx | ha'
    · exact (hout v hx).1 rfl
    · exact (G.loopless.irrefl v) (hU.mp (mem_powerset.mp ha ha')).1
  have eqsets : univ.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V) ∧ I \ insert v N = X) =
      insert (insert v X) P := by
    ext I
    simp only [mem_filter, mem_univ, true_and, mem_insert, P, mem_image, mem_powerset]
    constructor
    · rintro ⟨hind, htrace⟩
      have hx {x} : x ∈ X ↔ x ∈ I ∧ x ≠ v ∧ ¬G.Adj v x := by
        rw [← htrace]
        simp [hN]
      by_cases hv : v ∈ I
      · left
        ext x
        simp only [mem_insert, hx]
        by_cases he : x = v
        · grind
        · have : x ∈ I → ¬G.Adj v x := fun h ↦ hind hv h (Ne.symm he)
          grind
      · right
        refine ⟨I ∩ N, ?_, ?_⟩
        · intro u hu
          obtain ⟨hui, hun⟩ := mem_inter.mp hu
          exact hU.mpr ⟨hN.mp hun, fun x hxx hadj ↦ hind hui (hx.mp hxx).1 hadj.ne hadj⟩
        · ext u
          simp only [mem_union, mem_inter, hx, hN]
          grind
    · rintro (rfl | ⟨A, ha, rfl⟩)
      · constructor
        · rw [coe_insert, ← SimpleGraph.isClique_compl]
          exact ((G.isClique_compl).mpr hi).insert fun x hx hne ↦ ⟨hne, (hout x hx).2⟩
        · ext u
          simp only [mem_sdiff, mem_insert, hN, not_or]
          grind
      · constructor
        · intro a ha' b hb' hab
          rcases mem_union.mp ha' with ax | aa <;> rcases mem_union.mp hb' with bx | ba
          · exact hi ax bx hab
          · exact fun h ↦ (hU.mp (ha ba)).2 a ax h.symm
          · exact (hU.mp (ha aa)).2 b bx
          · exact monoN (hU.mp (ha aa)).1 (hU.mp (ha ba)).1 hab
        · ext u
          simp only [mem_sdiff, mem_union, mem_insert, hN, not_or]
          grind
  rw [eqsets, sum_insert hnmem, sum_image]
  intro A hA B hB he
  simpa only [hparts _ (mem_powerset.mp hA), hparts _ (mem_powerset.mp hB)]
    using congrArg (· ∩ N) he

private def stableSets : Finset (Finset V) := univ.filter (fun I ↦ G.IsIndepSet (I : Set V))

/-- A vertex either has substantial occupancy or has many occupied neighbors,
on average over all independent sets. The threshold is measured in binary digits. -/
private lemma local_occupancy (v : V) (ht : G.CliqueFree 3) (k : ℕ) :
    ∑ _I ∈ stableSets G, k ≤ ∑ I ∈ stableSets G,
      ((if v ∈ I then k * (1 + 2^k) else 0) + 4 * (I ∩ G.neighborFinset v).card) := by
  classical
  let N := G.neighborFinset v
  let tr (I : Finset V) := I \ insert v N
  let F := stableSets G
  let score (I : Finset V) := (if v ∈ I then k * (1 + 2^k) else 0) + 4 * (I ∩ N).card
  change ∑ _I ∈ F, k ≤ ∑ I ∈ F, score I
  rw [← sum_fiberwise F tr (fun _ ↦ k), ← sum_fiberwise F tr score]
  apply sum_le_sum
  intro X _
  by_cases h : (F.filter (fun I ↦ tr I = X)).Nonempty
  · obtain ⟨I, hi⟩ := h
    obtain ⟨hI, htr⟩ := mem_filter.mp hi
    have hsub : X ⊆ I := htr ▸ sdiff_subset
    have hind := (mem_filter.mp hI).2.mono (show (X : Set V) ⊆ I from hsub)
    have hout (x : V) (hx : x ∈ X) : x ≠ v ∧ ¬G.Adj v x := by
      rw [← htr] at hx
      simpa [tr, N] using (mem_sdiff.mp hx).2
    have hh (f : Finset V → ℕ) := trace_sum G v X hind hout ht f
    simp only [F, stableSets, filter_filter, tr, N] at *
    rw [hh (fun _ ↦ k), hh score]
    let U := (G.neighborFinset v).filter (fun u ↦ ∀ x ∈ X, ¬G.Adj u x)
    have hs (A : Finset V) (hA : A ∈ U.powerset) : score (X ∪ A) = 4 * A.card := by
      have ha {a} (h : a ∈ A) : G.Adj v a :=
        (G.mem_neighborFinset _ _).mp (mem_filter.mp (mem_powerset.mp hA h)).1
      have he : (X ∪ A) ∩ N = A := by
        ext x
        simp only [mem_inter, mem_union, N, SimpleGraph.mem_neighborFinset]
        grind
      have hv : v ∉ X ∪ A := fun h ↦ (mem_union.mp h).elim
        (fun hx ↦ (hout v hx).1 rfl) (fun hx ↦ G.loopless.irrefl v (ha hx))
      simp [score, hv, he]
    have hcenter : k * (1 + 2 ^ k) ≤ score (insert v X) := by simp [score]
    change k + (∑ _A ∈ U.powerset, k) ≤ score (insert v X) + ∑ A ∈ U.powerset, score (X ∪ A)
    rw [sum_congr rfl hs, ← mul_sum]
    simp only [sum_const, smul_eq_mul, card_powerset]
    have hw := powerset_weight U
    by_cases hsmall : U.card ≤ k
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) hsmall
      calc
        _ ≤ k + 2 ^ k * k := Nat.add_le_add_left (Nat.mul_le_mul_right k this) _
        _ = k * (1 + 2 ^ k) := by ring
        _ ≤ _ := hcenter.trans (Nat.le_add_right ..)
    · have hpos : 1 ≤ 2 ^ U.card := Nat.one_le_two_pow
      nlinarith [Nat.mul_le_mul_right (2 ^ U.card) (show k ≤ U.card by omega),
        Nat.mul_le_mul_left k hpos]
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

/-- The uniform independent-set count yields a bound for every threshold. -/
theorem triangleFree_occupancy (ht : G.CliqueFree 3) (k : ℕ) :
    Fintype.card V * k ≤ G.indepNum * (k * (1 + 2^k) + 4 * G.maxDegree) := by
  classical
  let F := stableSets G
  let b := k * (1 + 2^k)
  have hh := sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ local_occupancy G v ht k)
  change ∑ _v : V, ∑ _I ∈ F, k ≤
      ∑ v : V, ∑ I ∈ F, ((if v ∈ I then b else 0) + 4 * (I ∩ G.neighborFinset v).card) at hh
  rw [sum_comm (s := univ) (t := F)] at hh
  rw [sum_comm (s := univ) (t := F)] at hh
  have hc (I : Finset V) : ∑ v : V, (I ∩ G.neighborFinset v).card ≤ I.card * G.maxDegree := by
    have h v : (I ∩ G.neighborFinset v).card = ∑ u ∈ I, if G.Adj u v then 1 else 0 := by
      rw [sum_boole]
      congr 1
      ext u
      simp [SimpleGraph.adj_comm]
    simp_rw [h]
    rw [sum_comm]
    calc
      _ ≤ ∑ _u ∈ I, G.maxDegree := by
        apply sum_le_sum
        intro u _
        rw [sum_boole]
        have he : univ.filter (G.Adj u) = G.neighborFinset u := by ext x; simp
        rw [he, G.card_neighborFinset_eq_degree]
        exact G.degree_le_maxDegree u
      _ = _ := by simp
  have hbound (I : Finset V) (hi : I ∈ F) :
      ∑ v : V, ((if v ∈ I then b else 0) + 4 * (I ∩ G.neighborFinset v).card) ≤
        G.indepNum * (b + 4 * G.maxDegree) := by
    have hα : I.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum (mem_filter.mp hi).2
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, smul_eq_mul, ← mul_sum]
    calc
      _ ≤ I.card * b + 4 * (I.card * G.maxDegree) := by gcongr; exact hc I
      _ = I.card * (b + 4 * G.maxDegree) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hα
  have := hh.trans (sum_le_sum hbound)
  simp only [sum_const, card_univ, smul_eq_mul] at this
  have hpos : F.Nonempty := ⟨∅, by simp [F, stableSets, SimpleGraph.isIndepSet_iff]⟩
  exact Nat.le_of_mul_le_mul_left this (card_pos.mpr hpos)

omit [DecidableEq V] in
/-- The maximum degree is at most the independence number in a triangle-free graph. -/
private theorem degree_le_alpha [Nonempty V] (ht : G.CliqueFree 3) :
    G.maxDegree ≤ G.indepNum := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv, ← G.card_neighborFinset_eq_degree]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  simpa using G.isIndepSet_neighborSet_of_triangleFree ht v

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- A large independent set in a triangle-free graph on any finite vertex type. -/
theorem exists_independent_triangleFree (ht : G.CliqueFree 3) (hn : 2 ≤ Fintype.card V) :
    ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧
      Real.sqrt (Fintype.card V * Real.log (Fintype.card V)) ≤ 8 * I.card := by
  classical
  let n := Fintype.card V
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let a := G.indepNum
  have hd : G.maxDegree ≤ a := degree_le_alpha G ht
  obtain ⟨S, hS, hcover⟩ := independent_cover_bound G
  have haa : n ≤ a * (a + 1) := hcover.trans
    (Nat.mul_le_mul hS.card_le_indepNum (Nat.add_le_add_right hd 1))
  have hap : a ≠ 0 := by
    intro he
    simp [he, n] at haa
  let j := Nat.log 2 a / 2
  let k := j + 1
  have hp : 2 ^ (2*j) ≤ a := (Nat.pow_le_pow_right (by decide) (by dsimp [j]; omega)).trans
    (Nat.pow_log_le_self 2 hap)
  have hu : a < 2 ^ (2*k) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).trans_le
    (Nat.pow_le_pow_right (by decide) (by dsimp [k,j]; omega))
  have hkk : k ≤ 2^k := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hfour : 2^k * 2^k ≤ 4*a := by
    dsimp [k]
    rw [pow_succ]
    rw [show 2*j = j+j by omega, pow_add] at hp
    nlinarith
  have hkbound : k * (1 + 2^k) ≤ 8*a := by
    nlinarith [Nat.mul_le_mul hkk (show 1 + 2^k ≤ 2*2^k by have := @Nat.one_le_two_pow k; omega)]
  have hncount := triangleFree_occupancy G ht k
  change n*k ≤ a * (k * (1 + 2^k) + 4*G.maxDegree) at hncount
  have hkα : n*k ≤ 12*(a*a) := by
    calc
      _ ≤ _ := hncount
      _ ≤ a * (12*a) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hnexp : n ≤ 2^(4*k) := by
    rw [show 4*k = 2*k + 2*k by omega, pow_add]
    exact haa.trans (Nat.mul_le_mul hu.le hu)
  have hlog : Real.log n ≤ 4*k := by
    have hh : (n : ℝ) ≤ 2^(4*k) := by exact_mod_cast hnexp
    have := Real.log_le_log (by positivity) hh
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at this
    have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    nlinarith [mul_le_mul_of_nonneg_left htwo (by positivity : 0 ≤ 4*(k : ℝ))]
  have hr : (n : ℝ) * k ≤ 12 * (a*a : ℝ) := by exact_mod_cast hkα
  have hs : Real.sqrt (n * Real.log n) ≤ 8 * a :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)]⟩
  obtain ⟨I, hi⟩ := G.exists_isNIndepSet_indepNum
  exact ⟨I, hi.isIndepSet, hi.card_eq.symm ▸ hs⟩

/-- The claimed logarithmic saving with an explicit constant on triangle-free graphs. -/
theorem exists_transversal_triangleFree {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) :
    ∃ T : Finset (Fin n), IsCliqueTransversal G T ∧
      (T.card : ℝ) ≤ n - (1 / 8) * Real.sqrt (n * Real.log n) := by
  classical
  obtain ⟨I, hi, hs⟩ := exists_independent_triangleFree G ht (by simpa using hn)
  rw [Fintype.card_fin] at hs
  refine ⟨Iᶜ, (compl_transversal_iff G I).mpr (independent_avoids G hi), ?_⟩
  have he : (Iᶜ.card : ℝ) + I.card = n := by
    exact_mod_cast (show Iᶜ.card + I.card = n by simp)
  linarith

end Erdos610
