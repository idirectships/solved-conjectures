import Mathlib

namespace IntegerPartitionsEulerCore

open Finset

private abbrev diagram {n : ℕ} (p : Nat.Partition n) := YoungDiagram.ofPartition p

private theorem rows_parts {n : ℕ} (p : Nat.Partition n) :
    (↑(diagram p).rowLens : Multiset ℕ) = p.parts := by simp

private theorem rowBound (μ : YoungDiagram) : μ.colLen 0 ≤ μ.card := by
  rw [YoungDiagram.colLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

private theorem colBound (μ : YoungDiagram) : μ.rowLen 0 ≤ μ.card := by
  simpa using rowBound μ.transpose

private theorem range_cut (b c : ℕ) (h : b ≤ c) :
    (range c).filter (· < b) = range b := by ext; simp; omega

private theorem colCount {n : ℕ} (p : Nat.Partition n) (j : ℕ) :
    (p.parts.filter (j + 1 ≤ ·)).card = (diagram p).colLen j := by
  let μ := diagram p
  have h : ∀ i, j + 1 ≤ μ.rowLen i ↔ i < μ.colLen j := fun i =>
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have he : (range (μ.colLen 0)).filter (fun i => j + 1 ≤ μ.rowLen i) =
      range (μ.colLen j) := by
    simp_rw [h]
    exact range_cut _ _ (μ.colLen_anti _ _ (Nat.zero_le j))
  rw [← rows_parts p]
  change ((Multiset.map μ.rowLen (range (μ.colLen 0)).val).filter _).card = _
  rw [Multiset.filter_map, Multiset.card_map]
  exact congrArg Finset.card he |>.trans (Finset.card_range _)

/- Each positive level contributes a column of height equal to its row count. -/
private def columns {n : ℕ} (p : Nat.Partition n) : Multiset ℕ :=
  ((Icc 1 n).val.map (fun k => (p.parts.filter (k ≤ ·)).card)).filter (· ≠ 0)

private theorem columns_eq {n : ℕ} (p : Nat.Partition n) :
    columns p = ↑(diagram p).transpose.rowLens := by
  let μ := diagram p
  have he : Icc 1 n = (range n).map (addRightEmbedding 1) := by
    ext k
    cases k <;> simp [addRightEmbedding]
  have hpos : ∀ i, μ.colLen i ≠ 0 ↔ i < μ.rowLen 0 := by
    intro i
    rw [← Nat.pos_iff_ne_zero, ← YoungDiagram.mem_iff_lt_colLen,
      YoungDiagram.mem_iff_lt_rowLen]
  have hh : (range n).filter (fun i => μ.colLen i ≠ 0) = range (μ.rowLen 0) := by
    simp_rw [hpos]
    exact range_cut _ _ (by simpa [μ] using colBound μ)
  unfold columns
  rw [he, Finset.map_val, Multiset.map_map]
  change ((Multiset.map (fun i => (p.parts.filter (i + 1 ≤ ·)).card) (range n).val).filter _) = _
  simp_rw [colCount]
  rw [Multiset.filter_map]
  change Multiset.map μ.colLen ((range n).filter (fun i => μ.colLen i ≠ 0)).val = _
  rw [hh]
  simp [YoungDiagram.rowLens, μ, Multiset.range, ← Multiset.map_coe,
    funext (YoungDiagram.rowLen_transpose (diagram p))]

def conjugate {n : ℕ} (p : Nat.Partition n) : Nat.Partition n where
  parts := columns p
  parts_pos := by intro i hi; exact (Multiset.mem_filter.mp hi).2.bot_lt
  parts_sum := by rw [columns_eq]; simp

private theorem conjugate_eq {n : ℕ} (p : Nat.Partition n) : conjugate p = p.conjugate :=
  Nat.Partition.ext (columns_eq p)

@[simp] private theorem diagram_conj {n : ℕ} (p : Nat.Partition n) :
    diagram (conjugate p) = (diagram p).transpose := by
  simp [conjugate_eq, Nat.Partition.conjugate]

theorem conjugate_conjugate {n : ℕ} (p : Nat.Partition n) : conjugate (conjugate p) = p := by
  simp [conjugate_eq]

def maxPart {n : ℕ} (p : Nat.Partition n) : ℕ := (diagram p).rowLen 0

private theorem height {n : ℕ} (p : Nat.Partition n) : p.parts.card = (diagram p).colLen 0 := by
  exact (congrArg Multiset.card (rows_parts p)).symm.trans YoungDiagram.length_rowLens

theorem card_conjugate_parts_eq_maxPart {n : ℕ} (hn : 1 ≤ n) (p : Nat.Partition n) :
    (conjugate p).parts.card = maxPart p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simp [height, maxPart]

def atMostParts (n k : ℕ) : Finset (Nat.Partition n) :=
  univ.filter fun p => p.parts.card ≤ k

def partsLe (n k : ℕ) : Finset (Nat.Partition n) := Nat.Partition.restricted n (· ≤ k)

private theorem memLe {n k : ℕ} (p : Nat.Partition n) :
    p ∈ partsLe n k ↔ maxPart p ≤ k := by
  simp only [partsLe, Nat.Partition.restricted, mem_filter, mem_univ, true_and]
  rw [← rows_parts p]
  simp only [Multiset.mem_coe, YoungDiagram.rowLens, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h
    by_cases hh : 0 < (diagram p).colLen 0
    · exact h 0 hh
    · have hz := @YoungDiagram.mem_iff_lt_colLen (diagram p) 0 0
      rw [YoungDiagram.mem_iff_lt_rowLen] at hz
      unfold maxPart
      omega
  · intro h i _
    exact ((diagram p).rowLen_anti 0 i (Nat.zero_le _)).trans h

def conjugateAtMostPartsEquiv (n k : ℕ) :
    {p : Nat.Partition n // p ∈ atMostParts n k} ≃ {p : Nat.Partition n // p ∈ partsLe n k} where
  toFun p := ⟨conjugate p, (memLe _).2 (by simpa [maxPart, atMostParts, height] using p.2)⟩
  invFun p := ⟨conjugate p, by simpa [atMostParts, height, maxPart] using (memLe _).1 p.2⟩
  left_inv p := Subtype.ext (conjugate_conjugate _)
  right_inv p := Subtype.ext (conjugate_conjugate _)

theorem card_atMostParts_eq_card_partsLe (n k : ℕ) :
    (atMostParts n k).card = (partsLe n k).card := by
  simpa using Fintype.card_congr (conjugateAtMostPartsEquiv n k)

def durfee {n : ℕ} (p : Nat.Partition n) : ℕ :=
  Nat.findGreatest (fun k => k ≤ (p.parts.filter (k ≤ ·)).card) n

private theorem diagTest {n : ℕ} (p : Nat.Partition n) (i : ℕ) :
    i + 1 ≤ (p.parts.filter (i + 1 ≤ ·)).card ↔ (i, i) ∈ diagram p := by
  rw [colCount]
  exact YoungDiagram.mem_iff_lt_colLen.symm

theorem durfee_conjugate {n : ℕ} (p : Nat.Partition n) : durfee (conjugate p) = durfee p := by
  have e : (fun k => k ≤ ((conjugate p).parts.filter (k ≤ ·)).card) =
      (fun k => k ≤ (p.parts.filter (k ≤ ·)).card) := by
    funext k
    cases k with
    | zero => simp
    | succ i =>
      apply propext
      rw [diagTest, diagTest, diagram_conj, YoungDiagram.mem_transpose]
      rfl
  unfold durfee
  congr

theorem durfee_sq_le {n : ℕ} (p : Nat.Partition n) : durfee p ^ 2 ≤ n := by
  have h : durfee p ≤ (p.parts.filter (durfee p ≤ ·)).card :=
    Nat.findGreatest_spec (P := fun k => k ≤ (p.parts.filter (k ≤ ·)).card)
      (m := 0) (Nat.zero_le _) (Nat.zero_le _)
  cases he : durfee p with
  | zero => simp
  | succ i =>
    rw [he, diagTest] at h
    have hs : range (i+1) ×ˢ range (i+1) ⊆ (diagram p).cells := by
      rintro ⟨a, b⟩ hab
      simp only [mem_product, mem_range] at hab
      exact (diagram p).up_left_mem (by omega) (by omega) h
    have hh := Finset.card_le_card hs
    rw [Finset.card_product, Finset.card_range] at hh
    exact (pow_two _).le.trans (hh.trans_eq (YoungDiagram.card_ofPartition p))

theorem one_le_card_partition (n : ℕ) : 1 ≤ Fintype.card (Nat.Partition n) := Fintype.card_pos

theorem card_partition_mono (n : ℕ) :
    Fintype.card (Nat.Partition n) ≤ Fintype.card (Nat.Partition (n+1)) := by
  let e := Nat.Partition.partitionWithPartEquiv (n := n+1) (a := 1) (by omega) (by omega)
  exact Fintype.card_le_of_injective (fun p => (e.symm p).val)
    (Subtype.val_injective.comp e.symm.injective)

theorem card_partition_le_two_pow (n : ℕ) : Fintype.card (Nat.Partition n) ≤ 2 ^ n := by
  calc
    _ ≤ Fintype.card (Composition n) :=
      Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = _ := composition_card n
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/- Enumerate positive parts within a remaining sum budget. Finset union removes
   duplicates resulting from different orders of the same summands. -/
private def small : ℕ → Finset (Multiset ℕ)
  | 0 => {0}
  | n+1 => insert 0 ((range (n+1)).biUnion fun i =>
      (small (n-i)).image (fun s => (i+1) ::ₘ s))

private theorem small_complete (s : Multiset ℕ) (hp : ∀ i ∈ s, 0 < i) :
    ∀ n, s.sum ≤ n → s ∈ small n := by
  induction s using Multiset.induction_on with
  | empty =>
    intro n _
    cases n <;> simp [small]
  | cons a s ih =>
    intro n hs
    have ha := hp a (by simp)
    have hb : a + s.sum ≤ n := by simpa using hs
    cases n with
    | zero => omega
    | succ n =>
      cases a with
      | zero => omega
      | succ i =>
        rw [small]
        apply Finset.mem_insert_of_mem
        apply Finset.mem_biUnion.mpr
        refine ⟨i, mem_range.mpr (by omega), Finset.mem_image.mpr ⟨s, ?_, rfl⟩⟩
        exact ih (fun j hj => hp j (by simp [hj])) _ (by omega)

private def sample (n : ℕ) (P : Multiset ℕ → Prop) [DecidablePred P] :=
  (small n).filter fun s => s.sum = n ∧ (∀ i ∈ s, 0 < i) ∧ P s

private theorem sample_card (n : ℕ) (P : Multiset ℕ → Prop) [DecidablePred P] :
    (univ.filter fun p : Nat.Partition n => P p.parts).card = (sample n P).card := by
  apply card_bij (fun p _ => p.parts)
  · intro p hp
    exact mem_filter.mpr ⟨small_complete _ (fun _ => p.parts_pos) _ p.parts_sum.le,
      p.parts_sum, fun _ => p.parts_pos, (mem_filter.mp hp).2⟩
  · intro a _ b _ h
    exact Nat.Partition.ext h
  · intro s hs
    obtain ⟨_, hsum, hpos, hP⟩ := mem_filter.mp hs
    exact ⟨⟨s, fun {i} => hpos i, hsum⟩, mem_filter.mpr ⟨mem_univ _, hP⟩, rfl⟩

private theorem partition_sample (n : ℕ) :
    Fintype.card (Nat.Partition n) = (sample n (fun _ => True)).card := by
  simpa using sample_card n (fun _ => True)

theorem card_partition_zero : Fintype.card (Nat.Partition 0) = 1 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_one : Fintype.card (Nat.Partition 1) = 1 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_two : Fintype.card (Nat.Partition 2) = 2 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_five : Fintype.card (Nat.Partition 5) = 7 := by
  rw [partition_sample]; decide +kernel

theorem card_partition_six : Fintype.card (Nat.Partition 6) = 11 := by
  rw [partition_sample]; decide +kernel

theorem card_odds_six : (Nat.Partition.odds 6).card = 4 := by
  unfold Nat.Partition.odds Nat.Partition.restricted
  rw [sample_card 6 (fun s => ∀ i ∈ s, ¬ Even i)]
  decide +kernel

theorem card_distincts_six : (Nat.Partition.distincts 6).card = 4 := by
  unfold Nat.Partition.distincts
  rw [sample_card]; decide +kernel

theorem card_oddDistincts_six : (Nat.Partition.oddDistincts 6).card = 1 := by
  have h : Nat.Partition.oddDistincts 6 =
      univ.filter (fun p : Nat.Partition 6 => (∀ i ∈ p.parts, ¬ Even i) ∧ p.parts.Nodup) := by
    ext
    simp [Nat.Partition.oddDistincts, Nat.Partition.odds, Nat.Partition.distincts,
      Nat.Partition.restricted]
  rw [h, sample_card 6 (fun s => (∀ i ∈ s, ¬ Even i) ∧ s.Nodup)]
  decide +kernel

def selfConjugates (n : ℕ) : Finset (Nat.Partition n) :=
  univ.filter fun p => conjugate p = p

private def across : ℕ ↪ ℕ × ℕ :=
  ⟨fun j => (0, j), fun _ _ h => congrArg Prod.snd h⟩

private def down : ℕ ↪ ℕ × ℕ :=
  ⟨fun i => (i+1, 0), fun _ _ h => Nat.succ.inj (congrArg Prod.fst h)⟩

private def shift : (ℕ × ℕ) ↪ ℕ × ℕ :=
  ⟨fun c => (c.1+1, c.2+1), fun _ _ h =>
    Prod.ext (Nat.succ.inj (congrArg Prod.fst h)) (Nat.succ.inj (congrArg Prod.snd h))⟩

private theorem across_apply (j : ℕ) : across j = (0, j) := rfl
private theorem down_apply (i : ℕ) : down i = (i+1, 0) := rfl
private theorem shift_apply (i j : ℕ) : shift (i, j) = (i+1, j+1) := rfl

/- A radius a contributes a horizontal strip of a+1 cells and a vertical strip of a cells.
   The next hook begins one row down and one column to the right. -/
private def frame (a : ℕ) := ((range (a+1)).map across) ∪ ((range a).map down)

private def draw : List ℕ → Finset (ℕ × ℕ)
  | [] => ∅
  | a :: l => frame a ∪ (draw l).map shift

private theorem frame_spec (a i j : ℕ) : (i, j) ∈ frame a ↔
    (i = 0 ∧ j ≤ a) ∨ (0 < i ∧ i ≤ a ∧ j = 0) := by
  cases i <;> simp [frame, across_apply, down_apply, eq_comm]

private theorem shift_spec (s : Finset (ℕ × ℕ)) (i j : ℕ) : (i, j) ∈ s.map shift ↔
    ∃ x y, (x, y) ∈ s ∧ x+1 = i ∧ y+1 = j := by
  simp [Prod.exists, shift_apply]

@[simp] private theorem draw_top (a j : ℕ) (l : List ℕ) :
    (0, j) ∈ draw (a :: l) ↔ j ≤ a := by
  simp only [draw, mem_union, frame_spec, shift_spec]
  simp

@[simp] private theorem draw_side (a i : ℕ) (l : List ℕ) :
    (i, 0) ∈ draw (a :: l) ↔ i ≤ a := by
  cases i <;> simp only [draw, mem_union, frame_spec, shift_spec] <;> simp

@[simp] private theorem draw_inner (a i j : ℕ) (l : List ℕ) :
    (i+1, j+1) ∈ draw (a :: l) ↔ (i, j) ∈ draw l := by
  simp only [draw, mem_union, frame_spec, shift_spec]
  simp

private def hook (a : ℕ) := 2*a+1

private theorem draw_size (l : List ℕ) : (draw l).card = (l.map hook).sum := by
  induction l with
  | nil => simp [draw]
  | cons a l ih =>
    have h₁ : Disjoint ((range (a+1)).map across) ((range a).map down) := by
      simp [Finset.disjoint_left, across_apply, down_apply]
    have h₂ : Disjoint (frame a) ((draw l).map shift) := by
      rw [Finset.disjoint_left]
      rintro ⟨i, j⟩ hi hj
      rw [frame_spec] at hi
      obtain ⟨x, y, _, rfl, rfl⟩ := (shift_spec _ _ _).1 hj
      omega
    rw [draw, card_union_of_disjoint h₂, frame, card_union_of_disjoint h₁]
    simp [ih, hook]
    omega

private theorem draw_symm (l : List ℕ) (i j : ℕ) :
    (i, j) ∈ draw l ↔ (j, i) ∈ draw l := by
  induction l generalizing i j with
  | nil => simp [draw]
  | cons a l ih => cases i <;> cases j <;> simp [ih]

private theorem draw_bound {l : List ℕ} (hs : l.Pairwise (· > ·)) {k : ℕ}
    (hk : ∀ a ∈ l, a < k) {i j : ℕ} (hc : (i, j) ∈ draw l) : i < k ∧ j < k := by
  induction l generalizing k i j with
  | nil => simp [draw] at hc
  | cons a l ih =>
    have ha := hk a (by simp)
    obtain ⟨ht, hp⟩ := List.pairwise_cons.mp hs
    cases i <;> cases j <;> simp only [draw_top, draw_side, draw_inner] at hc
    all_goals first | omega | obtain ⟨_, _⟩ := ih hp ht hc; omega

private theorem draw_lower {l : List ℕ} (hs : l.Pairwise (· > ·)) :
    IsLowerSet (↑(draw l) : Set (ℕ × ℕ)) := by
  induction l with
  | nil => intro a b _ hb; exact (Finset.notMem_empty _ hb).elim
  | cons a l ih =>
    obtain ⟨ht, hp⟩ := List.pairwise_cons.mp hs
    rintro ⟨u, v⟩ ⟨i, j⟩ hle hc
    change i ≤ u ∧ j ≤ v at hle
    change (u, v) ∈ draw (a :: l) at hc
    change (i, j) ∈ draw (a :: l)
    cases u <;> cases v <;> cases i <;> cases j <;>
      simp only [draw_top, draw_side, draw_inner] at hc ⊢
    all_goals first
      | omega
      | exact ih hp (show (_, _) ≤ (_, _) from
          ⟨Nat.le_of_succ_le_succ hle.1, Nat.le_of_succ_le_succ hle.2⟩) hc
      | obtain ⟨_, _⟩ := draw_bound hp ht hc; omega

private def drawn (l : List ℕ) (h : l.Pairwise (· > ·)) : YoungDiagram :=
  ⟨draw l, draw_lower h⟩

private theorem drawn_symm (l : List ℕ) (h : l.Pairwise (· > ·)) :
    (drawn l h).transpose = drawn l h := by
  ext ⟨i, j⟩
  exact YoungDiagram.mem_transpose.trans (draw_symm l j i)

private theorem draw_injective : Function.Injective draw := by
  intro l
  induction l with
  | nil =>
    intro s he
    cases s with
    | nil => rfl
    | cons a t =>
      have h : (0, 0) ∈ draw (a :: t) := draw_top .. |>.2 (Nat.zero_le _)
      rw [← he] at h
      exact (Finset.notMem_empty _ h).elim
  | cons a l ih =>
    intro s he
    cases s with
    | nil =>
      have h : (0, 0) ∈ draw (a :: l) := draw_top .. |>.2 (Nat.zero_le _)
      rw [he] at h
      exact (Finset.notMem_empty _ h).elim
    | cons b t =>
      have hs (i j : ℕ) : (i, j) ∈ draw (a :: l) ↔ (i, j) ∈ draw (b :: t) := he ▸ Iff.rfl
      have h₁ := (draw_top b a t).1 ((hs 0 a).1 ((draw_top a a l).2 le_rfl))
      have h₂ := (draw_top a b l).1 ((hs 0 b).2 ((draw_top b b t).2 le_rfl))
      congr 1
      · omega
      · apply ih
        ext ⟨i, j⟩
        simpa only [draw_inner] using hs (i+1) (j+1)

/- At diagonal cell (i,i), the arm has rowLen i - (i+1) cells beyond the diagonal.
   Its hook has twice that radius plus one cell. A missing diagonal cell ends the list. -/
private def scan (μ : YoungDiagram) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, k+1 => if (i, i) ∈ μ then (μ.rowLen i - (i+1)) :: scan μ (i+1) k else []

private theorem scan_bound (μ : YoungDiagram) (i k a : ℕ) (ha : a ∈ scan μ i k) :
    a+i < μ.rowLen i := by
  induction k generalizing i with
  | zero => simp [scan] at ha
  | succ k ih =>
    rw [scan] at ha
    split at ha
    next h =>
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp h
      rcases List.mem_cons.mp ha with rfl | ht
      · omega
      · have h₁ := ih (i+1) ht
        have h₂ := μ.rowLen_anti i (i+1) (by omega)
        omega
    next => simp at ha

private theorem scan_sorted (μ : YoungDiagram) (i k : ℕ) : (scan μ i k).Pairwise (· > ·) := by
  induction k generalizing i with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan]
    split
    · apply List.pairwise_cons.mpr
      refine ⟨?_, ih _⟩
      intro a ha
      have h₁ := scan_bound μ (i+1) k a ha
      have h₂ := μ.rowLen_anti i (i+1) (by omega)
      omega
    · simp

private theorem scan_draw (μ : YoungDiagram) (hμ : μ.transpose = μ) (i k : ℕ)
    (hk : μ.rowLen 0 ≤ i+k) (u v : ℕ) :
    (u, v) ∈ draw (scan μ i k) ↔ (i+u, i+v) ∈ μ := by
  have swap (x y : ℕ) : (x, y) ∈ μ ↔ (y, x) ∈ μ := by
    conv_lhs => rw [← hμ]
    exact YoungDiagram.mem_transpose
  induction k generalizing i u v with
  | zero =>
    have hb := μ.rowLen_anti 0 (i+u) (Nat.zero_le _)
    simp [scan, draw, YoungDiagram.mem_iff_lt_rowLen]
    omega
  | succ k ih =>
    rw [scan]
    split
    next h =>
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp h
      cases u with
      | zero => simp [YoungDiagram.mem_iff_lt_rowLen]; omega
      | succ u =>
        cases v with
        | zero =>
          simp only [draw_side, Nat.add_zero]
          rw [swap, YoungDiagram.mem_iff_lt_rowLen]
          omega
        | succ v =>
          rw [draw_inner]
          simpa only [Nat.add_right_comm i 1, Nat.add_assoc, Nat.add_comm 1] using
            ih (i+1) (by omega) u v
    next h =>
      have hn : (i+u, i+v) ∉ μ := fun hc => h (μ.up_left_mem (by omega) (by omega) hc)
      simp [draw, hn]

private def radii (μ : YoungDiagram) := scan μ 0 μ.card

private theorem draw_radii (μ : YoungDiagram) (h : μ.transpose = μ) :
    draw (radii μ) = μ.cells := by
  ext ⟨i, j⟩
  simpa only [radii, Nat.zero_add, YoungDiagram.mem_cells] using
    scan_draw μ h 0 μ.card (by simpa using colBound μ) i j

private theorem diagram_inj {n : ℕ} {p q : Nat.Partition n} (h : diagram p = diagram q) : p = q := by
  apply Nat.Partition.ext
  rw [← rows_parts p, ← rows_parts q, h]

private theorem self_iff {n : ℕ} (p : Nat.Partition n) :
    p ∈ selfConjugates n ↔ (diagram p).transpose = diagram p := by
  simp only [selfConjugates, mem_filter, mem_univ, true_and, ← diagram_conj]
  exact ⟨congrArg diagram, diagram_inj⟩

private theorem hook_mono : StrictMono hook := by intro a b h; unfold hook; omega

private def oddParts {n : ℕ} (p : Nat.Partition n) (hp : p ∈ selfConjugates n) :
    {q : Nat.Partition n // q ∈ Nat.Partition.oddDistincts n} := by
  let l := radii (diagram p)
  have hsum := draw_size l
  rw [show draw l = (diagram p).cells from draw_radii _ ((self_iff _).1 hp)] at hsum
  have hs : (l.map hook).Pairwise (· > ·) :=
    (scan_sorted _ _ _).map _ (fun _ _ h => hook_mono h)
  refine ⟨⟨↑(l.map hook), ?_, ?_⟩, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    mem_filter.mpr ⟨mem_univ _, ?_⟩⟩⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
    unfold hook
    omega
  · exact hsum.symm.trans (YoungDiagram.card_ofPartition p)
  · intro i hi
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hi)
    simp [hook, even_iff_two_dvd]
  · exact hs.imp (fun h => ne_of_gt h)

private def armList {n : ℕ} (q : Nat.Partition n) := (q.parts.sort (· ≥ ·)).map (· / 2)

private theorem odd_list {n : ℕ} {q : Nat.Partition n} (hq : q ∈ Nat.Partition.oddDistincts n) :
    (armList q).map hook = q.parts.sort (· ≥ ·) := by
  have ho : ∀ x ∈ q.parts, ¬ Even x := (mem_filter.mp (mem_inter.mp hq).1).2
  simp only [armList, List.map_map]
  conv_rhs => rw [← List.map_id (q.parts.sort (· ≥ ·))]
  apply List.map_congr_left
  intro x hx
  have hh := ho x ((Multiset.mem_sort _).mp hx)
  rw [even_iff_two_dvd] at hh
  change 2*(x/2)+1 = x
  omega

private theorem arm_sorted {n : ℕ} {q : Nat.Partition n} (hq : q ∈ Nat.Partition.oddDistincts n) :
    (armList q).Pairwise (· > ·) := by
  have hnd : q.parts.Nodup := (mem_filter.mp (mem_inter.mp hq).2).2
  have h₁ := Multiset.pairwise_sort q.parts (· ≥ ·)
  have h₂ : (q.parts.sort (· ≥ ·)).Nodup := by
    rw [← Multiset.coe_nodup, Multiset.sort_eq]
    exact hnd
  have h₃ : (q.parts.sort (· ≥ ·)).Pairwise (· > ·) :=
    (h₁.and h₂).imp (fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))
  rw [← odd_list hq, List.pairwise_map] at h₃
  exact h₃.imp (fun h => hook_mono.lt_iff_lt.mp h)

private def symmetricParts {n : ℕ} (q : Nat.Partition n) (hq : q ∈ Nat.Partition.oddDistincts n) :
    {p : Nat.Partition n // p ∈ selfConjugates n} := by
  let μ := drawn (armList q) (arm_sorted hq)
  have he : μ.card = n := by
    change (draw _).card = n
    rw [draw_size, odd_list hq, ← Multiset.sum_coe, Multiset.sort_eq, q.parts_sum]
  exact ⟨μ.toPartition he, (self_iff _).2 (by
    rw [show diagram (μ.toPartition he) = μ from YoungDiagram.ofPartition_toPartition he]
    exact drawn_symm _ _)⟩

private theorem diagram_symmetric {n : ℕ} (q : Nat.Partition n)
    (hq : q ∈ Nat.Partition.oddDistincts n) :
    diagram (symmetricParts q hq).val = drawn (armList q) (arm_sorted hq) := by
  simp [symmetricParts]

private theorem arm_odd {n : ℕ} (p : Nat.Partition n) (hp : p ∈ selfConjugates n) :
    armList (oddParts p hp).val = radii (diagram p) := by
  let l := radii (diagram p)
  have hs : (l.map hook).Pairwise (· ≥ ·) :=
    (scan_sorted _ _ _).map _ (fun _ _ h => (hook_mono h).le)
  change ((l.map hook).mergeSort _).map (· / 2) = l
  rw [List.mergeSort_eq_self (· ≥ ·) hs, List.map_map]
  have he : (fun x : ℕ => x / 2) ∘ hook = id := by
    funext a
    change (2*a+1)/2 = a
    omega
  simp [he]

def selfConjugateEquivOddDistincts (n : ℕ) :
    {p : Nat.Partition n // p ∈ selfConjugates n} ≃
    {q : Nat.Partition n // q ∈ Nat.Partition.oddDistincts n} where
  toFun p := oddParts p p.2
  invFun q := symmetricParts q q.2
  left_inv p := by
    apply Subtype.ext
    apply diagram_inj
    rw [diagram_symmetric]
    apply YoungDiagram.ext
    change draw (armList _) = (diagram p.val).cells
    rw [arm_odd, draw_radii _ ((self_iff _).1 p.2)]
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    let p := symmetricParts q.val q.2
    have he : radii (diagram p.val) = armList q.val := by
      apply draw_injective
      rw [draw_radii _ ((self_iff _).1 p.2)]
      exact congrArg YoungDiagram.cells (diagram_symmetric _ q.2)
    change (↑((radii (diagram p.val)).map hook) : Multiset ℕ) = q.val.parts
    rw [he, odd_list q.2, Multiset.sort_eq]

theorem card_selfConjugates_eq_card_oddDistincts (n : ℕ) :
    (selfConjugates n).card = (Nat.Partition.oddDistincts n).card := by
  simpa using Fintype.card_congr (selfConjugateEquivOddDistincts n)

theorem card_selfConjugates_six : (selfConjugates 6).card = 1 :=
  (card_selfConjugates_eq_card_oddDistincts 6).trans card_oddDistincts_six

private def emit {α : Type*} (S : Finset α) (w f : α → ℕ) : Multiset ℕ :=
  ∑ a ∈ S, Multiset.replicate (f a) (w a)

private theorem emit_mem {α : Type*} {S : Finset α} {w f : α → ℕ} {x : ℕ}
    (hx : x ∈ emit S w f) : ∃ a ∈ S, w a = x := by
  obtain ⟨a, ha, hm⟩ := Multiset.mem_sum.mp hx
  exact ⟨a, ha, (Multiset.eq_of_mem_replicate hm).symm⟩

private theorem emit_count {α : Type*} {S : Finset α} {w : α → ℕ} (f : α → ℕ)
    (hi : Set.InjOn w S) {a : α} (ha : a ∈ S) : (emit S w f).count (w a) = f a := by
  classical
  change Multiset.countAddMonoidHom (w a) (∑ i ∈ S, _) = _
  rw [map_sum]
  change (∑ i ∈ S, (Multiset.replicate (f i) (w i)).count (w a)) = _
  simp only [Multiset.count_replicate]
  rw [sum_eq_single a]
  · simp
  · intro b hb hba
    have he : w b ≠ w a := fun h => hba (hi hb ha h)
    simp [he]
  · simp [ha]

private theorem recover {α : Type*} {S : Finset α} {w : α → ℕ} (s : Multiset ℕ)
    (hi : Set.InjOn w S) (hs : ∀ x ∈ s, ∃ a ∈ S, w a = x) :
    emit S w (fun a => s.count (w a)) = s := by
  ext x
  by_cases h : ∃ a ∈ S, w a = x
  · obtain ⟨a, ha, rfl⟩ := h
    exact emit_count _ hi ha
  · rw [Multiset.count_eq_zero_of_notMem (fun hx => h (emit_mem hx)),
      Multiset.count_eq_zero_of_notMem (fun hx => h (hs _ hx))]

/- A digit position is indexed by a base part m and an exponent j. The weight
   d^j * m determines both indices, even when d is composite. -/
private def bases (n d : ℕ) := (Icc 1 n).filter fun m => ¬ d ∣ m
private def keys (n d : ℕ) := bases n d ×ˢ range (n+1)
private def weight (d : ℕ) (a : ℕ × ℕ) := d ^ a.2 * a.1

private theorem factor_key {n d : ℕ} (hd : 2 ≤ d) {a : ℕ × ℕ} (ha : a ∈ keys n d) :
    d.maxPowDvdDiv (weight d a) = (a.2, a.1) := by
  obtain ⟨⟨hpos, _⟩, hnd⟩ : (1 ≤ a.1 ∧ a.1 ≤ n) ∧ ¬ d ∣ a.1 := by
    exact (by simpa only [keys, bases, mem_product, mem_filter, mem_Icc] using ha :
      ((1 ≤ a.1 ∧ a.1 ≤ n) ∧ ¬ d ∣ a.1) ∧ a.2 ∈ range (n+1)).1
  exact Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    rfl hnd

private theorem weight_inj {n d : ℕ} (hd : 2 ≤ d) : Set.InjOn (weight d) (keys n d) := by
  intro a ha b hb h
  have e := congrArg (Nat.maxPowDvdDiv d) h
  rw [factor_key hd ha, factor_key hd hb] at e
  exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

private theorem hasKey {n d x : ℕ} (hd : 2 ≤ d) (hx : 0 < x) (hn : x ≤ n) :
    ∃ a ∈ keys n d, weight d a = x := by
  let m := x.divMaxPow d
  let j := padicValNat d x
  have he : d^j * m = x := Nat.pow_padicValNat_mul_divMaxPow _ _
  have hm : 0 < m := by by_contra! h; simp_all
  have hp : 0 < d^j := pow_pos (by omega) _
  have hm' : m ≤ x := he ▸ Nat.le_mul_of_pos_left _ hp
  have hj : j < d^j := Nat.lt_pow_self (by omega)
  have hj' : d^j ≤ x := he ▸ Nat.le_mul_of_pos_right _ hm
  exact ⟨(m, j), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, hm'.trans hn⟩,
    Nat.not_dvd_divMaxPow hd hx.ne'⟩, mem_range.mpr (by omega)⟩, he⟩

/- The two readings of a digit table give the same total mass. In the first,
   a whole row is one multiplicity. In the second, each digit is a multiplicity. -/
private def low (n d : ℕ) (f : ℕ → List ℕ) :=
  emit (bases n d) id fun m => Nat.ofDigits d (f m)

private def high (n d : ℕ) (f : ℕ → List ℕ) :=
  emit (keys n d) (weight d) fun a => (f a.1).getD a.2 0

private theorem digitSum (d : ℕ) (l : List ℕ) :
    Nat.ofDigits d l = ∑ j ∈ range l.length, l.getD j 0 * d^j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [Nat.ofDigits_cons, ih, List.length_cons, sum_range_succ', Finset.mul_sum]
    simp [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.add_comm]

private theorem mass {n d : ℕ} {f : ℕ → List ℕ}
    (hl : ∀ m ∈ bases n d, (f m).length = n+1) : (low n d f).sum = (high n d f).sum := by
  simp only [low, high, emit, Multiset.sum_sum, Multiset.sum_replicate, nsmul_eq_mul,
    keys, sum_product, weight, id_eq, Nat.cast_id]
  apply sum_congr rfl
  intro m hm
  rw [digitSum, hl m hm, sum_mul]
  simp [Nat.mul_assoc]

private def splitRows (n d : ℕ) (s : Multiset ℕ) (m : ℕ) :=
  Nat.digitsAppend d (n+1) (s.count m)

private def joinRows (n d : ℕ) (s : Multiset ℕ) (m : ℕ) :=
  List.ofFn fun j : Fin (n+1) => s.count (d^j.val*m)

private theorem split_ok {n d : ℕ} (hd : 2 ≤ d) (p : Nat.Partition n) (m : ℕ) :
    (splitRows n d p.parts m).length = n+1 ∧ ∀ x ∈ splitRows n d p.parts m, x < d := by
  have hc : p.parts.card ≤ n := (height p).le.trans (by simpa using rowBound (diagram p))
  have h := Multiset.count_le_card m p.parts
  exact ⟨Nat.length_digitsAppend hd _ ((show p.parts.count m ≤ n+1 by omega).trans_lt
    (Nat.lt_pow_self hd)), fun x => Nat.lt_of_mem_digitsAppend hd _ x⟩

private theorem join_len (n d : ℕ) (s : Multiset ℕ) (m : ℕ) :
    (joinRows n d s m).length = n+1 := by simp [joinRows]

private theorem getD_in {l : List ℕ} {j : ℕ} (h : j < l.length) :
    l.getD j 0 = l[j] := by simp [List.getD_eq_getElem?_getD, h]

private theorem join_high {n d : ℕ} (hd : 2 ≤ d) {f : ℕ → List ℕ} {m : ℕ}
    (hm : m ∈ bases n d) (hl : (f m).length = n+1) :
    joinRows n d (high n d f) m = f m := by
  apply List.ext_getElem (by simp [join_len, hl])
  intro j hj hj'
  have hk : (m, j) ∈ keys n d := mem_product.mpr ⟨hm, mem_range.mpr (hl ▸ hj')⟩
  simpa only [joinRows, List.getElem_ofFn, high, weight, getD_in hj'] using
    (emit_count (fun a : ℕ × ℕ => (f a.1).getD a.2 0) (weight_inj hd) hk)

private theorem split_low {n d : ℕ} (hd : 2 ≤ d) {f : ℕ → List ℕ} {m : ℕ}
    (hm : m ∈ bases n d) (h : (f m).length = n+1 ∧ ∀ x ∈ f m, x < d) :
    splitRows n d (low n d f) m = f m := by
  have hc := emit_count (w := id) (fun a => Nat.ofDigits d (f a)) (Set.injOn_id _) hm
  change Nat.digitsAppend d (n+1) _ = _
  rw [show (low n d f).count m = Nat.ofDigits d (f m) from hc]
  exact (Nat.setInvOn_digitsAppend_ofDigits hd (n+1)).1 h

private theorem low_split {n d : ℕ} (p : Nat.Partition n)
    (hp : ∀ m ∈ p.parts, ¬ d ∣ m) : low n d (splitRows n d p.parts) = p.parts := by
  have h (a : ℕ) : Nat.ofDigits d (splitRows n d p.parts a) = p.parts.count a := by
    simp [splitRows, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  simp only [low, h]
  apply recover _ (Set.injOn_id _)
  intro x hx
  exact ⟨x, mem_filter.mpr ⟨mem_Icc.mpr ⟨p.parts_pos hx, Nat.Partition.le_of_mem_parts hx⟩,
    hp _ hx⟩, rfl⟩

private theorem high_join {n d : ℕ} (hd : 2 ≤ d) (p : Nat.Partition n) :
    high n d (joinRows n d p.parts) = p.parts := by
  unfold high emit
  trans ∑ a ∈ keys n d, Multiset.replicate (p.parts.count (weight d a)) (weight d a)
  · apply sum_congr rfl
    intro a ha
    have hj := mem_range.mp (mem_product.mp ha).2
    congr 1
    exact (getD_in (l := joinRows n d p.parts a.1) (j := a.2) (by rwa [join_len])).trans
      (List.getElem_ofFn ..)
  · exact recover _ (weight_inj hd) (fun _ hx => hasKey hd (p.parts_pos hx)
      (Nat.Partition.le_of_mem_parts hx))

/- Split each part x at the largest power of d dividing x. -/
private def expand (d : ℕ) : Multiset ℕ →+ Multiset ℕ where
  toFun s := s.bind fun x =>
    Multiset.replicate (d ^ (d.maxPowDvdDiv x).1) (d.maxPowDvdDiv x).2
  map_zero' := rfl
  map_add' _ _ := Multiset.add_bind _ _ _

private theorem expand_high {n d : ℕ} (hd : 2 ≤ d) {f : ℕ → List ℕ}
    (hl : ∀ m ∈ bases n d, (f m).length = n+1) :
    expand d (high n d f) = low n d f := by
  unfold high low emit
  rw [map_sum]
  trans ∑ a ∈ keys n d, ((f a.1).getD a.2 0 * d ^ a.2) • ({a.1} : Multiset ℕ)
  · apply sum_congr rfl
    intro a ha
    rw [← Multiset.nsmul_singleton, map_nsmul]
    have he : expand d {weight d a} = Multiset.replicate (d^a.2) a.1 := by
      change Multiset.bind {weight d a} _ = _
      rw [Multiset.singleton_bind]
      simp only [factor_key hd ha]
    rw [he, ← Multiset.nsmul_singleton, mul_smul]
  · rw [keys, sum_product]
    apply sum_congr rfl
    intro m hm
    change (∑ j ∈ range (n+1), ((f m).getD j 0 * d^j) • ({m} : Multiset ℕ)) = _
    rw [← Finset.sum_smul, ← hl m hm, ← digitSum, Multiset.nsmul_singleton]
    rfl

private theorem expand_parts {n d : ℕ} (hd : 2 ≤ d) (q : Nat.Partition n) :
    expand d q.parts = low n d (joinRows n d q.parts) := by
  conv_lhs => rw [← high_join hd q]
  exact expand_high hd (fun m _ => join_len n d _ m)

private abbrev BaseP (n d : ℕ) :=
  {p : Nat.Partition n // p ∈ Nat.Partition.restricted n (fun i => ¬ d ∣ i)}

private abbrev CapP (n d : ℕ) :=
  {p : Nat.Partition n // p ∈ Nat.Partition.countRestricted n d}

private theorem base_ok {n d : ℕ} (p : BaseP n d) : ∀ m ∈ p.val.parts, ¬ d ∣ m :=
  (mem_filter.mp p.property).2

private theorem cap_ok {n d : ℕ} (hd : 2 ≤ d) (q : CapP n d) (x : ℕ) :
    q.val.parts.count x < d := by
  by_cases hx : x ∈ q.val.parts
  · exact (mem_filter.mp q.property).2 x hx
  · rw [Multiset.count_eq_zero_of_notMem hx]
    omega

private def pack {n d : ℕ} (hd : 2 ≤ d) (p : BaseP n d) : CapP n d := by
  let f := splitRows n d p.val.parts
  have hl (m : ℕ) := (split_ok hd p.val m).1
  refine ⟨⟨high n d f, ?_, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := emit_mem hx
    have hm := (mem_Icc.mp (mem_filter.mp (mem_product.mp ha).1).1).1
    exact Nat.mul_pos (pow_pos (by omega) _) hm
  · rw [← mass (fun m _ => hl m), low_split p.val (base_ok p), p.val.parts_sum]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := emit_mem hx
    change (high n d f).count (weight d a) < d
    rw [show (high n d f).count (weight d a) = (f a.1).getD a.2 0 from
      emit_count _ (weight_inj hd) ha]
    have hj : a.2 < (f a.1).length := by
      rw [hl]
      exact mem_range.mp (mem_product.mp ha).2
    rw [getD_in hj]
    exact (split_ok hd p.val a.1).2 _ (List.getElem_mem _)

private def unpack {n d : ℕ} (hd : 2 ≤ d) (q : CapP n d) : BaseP n d := by
  refine ⟨⟨expand d q.val.parts, ?_, ?_⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  · intro x hx
    rw [expand_parts hd] at hx
    obtain ⟨m, hm, rfl⟩ := emit_mem hx
    exact (mem_Icc.mp (mem_filter.mp hm).1).1
  · rw [expand_parts hd, mass (fun m _ => join_len n d _ m), high_join hd, q.val.parts_sum]
  · intro x hx
    change x ∈ expand d q.val.parts at hx
    rw [expand_parts hd] at hx
    obtain ⟨m, hm, rfl⟩ := emit_mem hx
    exact (mem_filter.mp hm).2

def glaisherEquiv (n d : ℕ) (hd : 2 ≤ d) :
    {p : Nat.Partition n // p ∈ Nat.Partition.restricted n (fun i => ¬ d ∣ i)} ≃
    {p : Nat.Partition n // p ∈ Nat.Partition.countRestricted n d} where
  toFun := pack hd
  invFun := unpack hd
  left_inv p := by
    apply Subtype.ext
    apply Nat.Partition.ext
    let f := splitRows n d p.val.parts
    change expand d (pack hd p).val.parts = p.val.parts
    rw [expand_parts hd]
    change low n d (joinRows n d (high n d f)) = p.val.parts
    rw [← low_split p.val (base_ok p)]
    unfold low emit
    apply sum_congr rfl
    intro a ha
    change Multiset.replicate (Nat.ofDigits d (joinRows n d (high n d f) a)) a = _
    rw [join_high hd ha (split_ok hd p.val a).1]
    rfl
  right_inv q := by
    apply Subtype.ext
    apply Nat.Partition.ext
    let f := joinRows n d q.val.parts
    change high n d (splitRows n d (expand d q.val.parts)) = q.val.parts
    rw [expand_parts hd]
    conv_rhs => rw [← high_join hd q.val]
    unfold high emit
    apply sum_congr rfl
    intro a ha
    have hf : ∀ x ∈ f a.1, x < d := by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact cap_ok hd q _
    change Multiset.replicate ((splitRows n d (low n d f) a.1).getD a.2 0) _ = _
    rw [split_low hd (mem_product.mp ha).1 ⟨join_len _ _ _ _, hf⟩]

theorem glaisher_theorem (n d : ℕ) (hd : 2 ≤ d) :
    (Nat.Partition.restricted n (fun i => ¬ d ∣ i)).card =
      (Nat.Partition.countRestricted n d).card := by
  simpa using Fintype.card_congr (glaisherEquiv n d hd)

def eulerEquiv (n : ℕ) :
    {p : Nat.Partition n // p ∈ Nat.Partition.odds n} ≃
    {p : Nat.Partition n // p ∈ Nat.Partition.distincts n} :=
  (Equiv.subtypeEquivRight (fun p => by simp [Nat.Partition.odds, even_iff_two_dvd])).trans
    ((glaisherEquiv n 2 (by omega)).trans
      (Equiv.subtypeEquivRight (fun p => by rw [Nat.Partition.countRestricted_two])))

theorem euler_odd_eq_distinct (n : ℕ) :
    (Nat.Partition.odds n).card = (Nat.Partition.distincts n).card := by
  simpa using Fintype.card_congr (eulerEquiv n)

theorem fintype_card_odds_eq_distincts (n : ℕ) :
    Fintype.card (Nat.Partition.odds n) = Fintype.card (Nat.Partition.distincts n) :=
  Fintype.card_congr (eulerEquiv n)

end IntegerPartitionsEulerCore