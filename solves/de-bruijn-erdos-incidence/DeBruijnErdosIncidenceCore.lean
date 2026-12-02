import Mathlib

/-!
# The de Bruijn–Erdős point-line incidence theorem

Formalizes the de Bruijn–Erdős theorem (1948) for non-trivial finite linear spaces:
1. **Method A (Gram matrix):** positive definiteness of `N * Nᵀ` yields `P.card ≤ L.card`.
2. **Method B (Conway's reciprocal weights):** nonincidence double-counting gives an
   independent proof of `P.card ≤ L.card` and forces `pointDegree L p = a.card` on every
   nonincident pair when `L.card = P.card`.
3. **Equality characterization:** `L.card = P.card ↔ IsNearPencil P L ∨ IsProjectivePlane P L`
   (under the convention that `IsProjectivePlane` includes the degenerate `k = 2` triangle,
   which also satisfies `IsNearPencil`).
4. **Sharpness witnesses:** near-pencils on `Fin n` for every `n ≥ 3` and the Fano plane
   `PG(2, 2)` with parameters `(7, 7, 3)`.
-/

noncomputable section

namespace DeBruijnErdosIncidenceCore

open scoped BigOperators
open Finset

variable {α : Type*} [DecidableEq α]

/-- A non-trivial finite linear space on point set `P` and line set `L`: every line is a
proper subset of `P` of size at least `2`, and any two distinct points lie on a unique line.
Note that the hypotheses together force `3 ≤ P.card`. -/
def IsLinearSpace {α : Type*} [DecidableEq α] (P : Finset α) (L : Finset (Finset α)) : Prop :=
  2 ≤ P.card ∧
  (∀ ℓ ∈ L, ℓ ⊆ P ∧ 2 ≤ ℓ.card ∧ ℓ.card < P.card) ∧
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! ℓ, ℓ ∈ L ∧ p ∈ ℓ ∧ q ∈ ℓ

def pointDegree (L : Finset (Finset α)) (p : α) : ℕ :=
  (L.filter (p ∈ ·)).card

def incidenceMatrix (P : Finset α) (L : Finset (Finset α)) : Matrix P L ℝ :=
  fun p ℓ => if (p : α) ∈ (ℓ : Finset α) then 1 else 0

/-- A near-pencil configuration (intended alongside `IsLinearSpace P L`): one line contains
`P.card - 1` points and every other line has size `2`. -/
def IsNearPencil {α : Type*} [DecidableEq α] (P : Finset α) (L : Finset (Finset α)) : Prop :=
  ∃ b ∈ L, b.card = P.card - 1 ∧ ∀ ℓ ∈ L, ℓ ≠ b → ℓ.card = 2

/-- A uniform projective plane configuration (intended alongside `IsLinearSpace P L`): every
line has `k ≥ 2` points, every point has degree `k`, `P.card = k² - k + 1`, and any two
distinct lines meet in a unique point. Note that `k = 2` (the 3-point triangle, which is
also a near-pencil) is included alongside classical projective planes of order `k - 1 ≥ 2`. -/
def IsProjectivePlane (P : Finset α) (L : Finset (Finset α)) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ (∀ ℓ ∈ L, ℓ.card = k) ∧ (∀ p ∈ P, pointDegree L p = k) ∧
    P.card = k * k - k + 1 ∧
    ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card = 1

variable {P : Finset α} {L : Finset (Finset α)}

private theorem outside_line (h : IsLinearSpace P L) {a} (ha : a ∈ L) :
    ∃ p ∈ P, p ∉ a :=
  not_subset.mp fun hs => (h.2.1 a ha).2.2.not_ge (card_le_card hs)

theorem card_inter_le_one (h : IsLinearSpace P L) {a b} (ha : a ∈ L) (hb : b ∈ L)
    (hab : a ≠ b) : (a ∩ b).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨hpa, hpb⟩ := mem_inter.mp hp
  obtain ⟨hqa, hqb⟩ := mem_inter.mp hq
  by_contra hpq
  exact hab ((h.2.2 p ((h.2.1 a ha).1 hpa) q ((h.2.1 a ha).1 hqa) hpq).unique
    ⟨ha, hpa, hqa⟩ ⟨hb, hpb, hqb⟩)

private theorem exists_line_through (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    ∃ a ∈ L, p ∈ a := by
  obtain ⟨q, hq, hqp⟩ := exists_mem_ne h.1 p
  obtain ⟨a, ha, hpa, _⟩ := (h.2.2 p hp q hq hqp.symm).exists
  exact ⟨a, ha, hpa⟩

theorem two_le_pointDegree (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    2 ≤ pointDegree L p := by
  obtain ⟨a, ha, hpa⟩ := exists_line_through h hp
  obtain ⟨q, hq, hqa⟩ := outside_line h ha
  obtain ⟨b, hb, hpb, hqb⟩ := (h.2.2 p hp q hq (fun e => hqa (e ▸ hpa))).exists
  exact one_lt_card_iff.mpr ⟨a, b, mem_filter.mpr ⟨ha, hpa⟩, mem_filter.mpr ⟨hb, hpb⟩,
    fun e => hqa (e ▸ hqb)⟩

theorem exists_line_not_mem (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    ∃ a ∈ L, p ∉ a := by
  obtain ⟨a, ha, hpa⟩ := exists_line_through h hp
  obtain ⟨q, hq, hqa⟩ := outside_line h ha
  obtain ⟨r, hra, hrp⟩ := exists_mem_ne (h.2.1 a ha).2.1 p
  have hr := (h.2.1 a ha).1 hra
  obtain ⟨b, hb, hrb, hqb⟩ := (h.2.2 r hr q hq (fun e => hqa (e ▸ hra))).exists
  refine ⟨b, hb, fun hpb => hqa ?_⟩
  have e : b = a := (h.2.2 r hr p hp hrp).unique ⟨hb, hrb, hpb⟩ ⟨ha, hra, hpa⟩
  exact e ▸ hqb

theorem pointDegree_lt_card (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    pointDegree L p < L.card := by
  obtain ⟨a, ha, hpa⟩ := exists_line_not_mem h hp
  exact card_lt_card (filter_ssubset.mpr ⟨a, ha, hpa⟩)

private theorem common_line_count (h : IsLinearSpace P L) {p q} (hp : p ∈ P)
    (hq : q ∈ P) (hpq : p ≠ q) : (L.filter (fun a => p ∈ a ∧ q ∈ a)).card = 1 := by
  obtain ⟨a, hmem, hu⟩ := h.2.2 p hp q hq hpq
  apply card_eq_one.mpr
  exact ⟨a, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr hmem,
    fun b hb => hu b (mem_filter.mp hb)⟩⟩

/-- Count the points of a set avoiding `p` by their unique joining lines to `p`. -/
private theorem pencil_count (h : IsLinearSpace P L) {p} (hp : p ∈ P)
    (s : Finset α) (hs : s ⊆ P) (hps : p ∉ s) :
    ∑ a ∈ L.filter (p ∈ ·), (s ∩ a).card = s.card := by
  calc
    _ = ∑ a ∈ L.filter (p ∈ ·), ∑ _q ∈ s ∩ a, 1 := by simp
    _ = ∑ q ∈ s, ∑ _a ∈ L.filter (fun a => p ∈ a ∧ q ∈ a), 1 := by
      apply sum_comm' (f := fun _ _ => 1)
      simp [and_comm, and_left_comm, and_assoc]
    _ = ∑ _q ∈ s, 1 := by
      apply sum_congr rfl
      intro q hq
      simp [common_line_count h hp (hs hq) (fun e => hps (e ▸ hq))]
    _ = _ := by simp

theorem sum_card_sub_one_through_point (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    ∑ a ∈ L.filter (p ∈ ·), (a.card - 1) = P.card - 1 := by
  rw [← card_erase_of_mem hp, ← pencil_count h hp (P.erase p) (erase_subset _ _) (notMem_erase _ _)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨haL, hpa⟩ := mem_filter.mp ha
  rw [erase_inter, inter_eq_right.mpr (h.2.1 a haL).1, card_erase_of_mem hpa]

private theorem sum_flags {R : Type*} [AddCommMonoid R] (h : IsLinearSpace P L)
    (f : α → Finset α → R) :
    ∑ p ∈ P, ∑ a ∈ L.filter (p ∈ ·), f p a = ∑ a ∈ L, ∑ p ∈ a, f p a := by
  apply sum_comm'
  intro p a
  simp only [mem_filter]
  exact ⟨fun t => ⟨t.2.2, t.2.1⟩, fun t => ⟨(h.2.1 a t.2).1 t.1, t.2, t.1⟩⟩

theorem double_count_pairs (h : IsLinearSpace P L) :
    P.card * (P.card - 1) = ∑ a ∈ L, a.card * (a.card - 1) := by
  calc
    _ = ∑ _p ∈ P, (P.card - 1) := by simp
    _ = ∑ p ∈ P, ∑ a ∈ L.filter (p ∈ ·), (a.card - 1) :=
      sum_congr rfl fun _ hp => (sum_card_sub_one_through_point h hp).symm
    _ = _ := by rw [sum_flags h (fun _ a => a.card - 1)]; simp

/-! ## The positive definite Gram matrix -/

open Matrix

theorem gram_apply_diag (p : P) :
    (incidenceMatrix P L * (incidenceMatrix P L)ᵀ) p p = (pointDegree L p : ℝ) := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ a : L, (if p.val ∈ a.val then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro a _
      by_cases hp : p.val ∈ a.val <;> simp [incidenceMatrix, hp]
    _ = _ := by
      rw [sum_coe_sort L (fun a => if p.val ∈ a then (1 : ℝ) else 0), sum_boole]
      rfl

theorem gram_apply_offdiag (h : IsLinearSpace P L) {p q : P} (hpq : p ≠ q) :
    (incidenceMatrix P L * (incidenceMatrix P L)ᵀ) p q = 1 := by
  rw [Matrix.mul_apply]
  calc
    _ = ∑ a : L, (if (p : α) ∈ a.val ∧ (q : α) ∈ a.val then (1 : ℝ) else 0) := by
      apply sum_congr rfl
      intro a _
      by_cases hp : p.val ∈ a.val <;> simp [incidenceMatrix, hp]
    _ = _ := by
      rw [sum_coe_sort L (fun a => if p.val ∈ a ∧ q.val ∈ a then (1 : ℝ) else 0), sum_boole,
        common_line_count h p.property q.property (Subtype.val_injective.ne hpq)]
      simp

theorem gram_quadratic_form (h : IsLinearSpace P L) (v : P → ℝ) :
    dotProduct v ((incidenceMatrix P L * (incidenceMatrix P L)ᵀ).mulVec v) =
      (∑ p : P, ((pointDegree L p : ℝ) - 1) * (v p) ^ 2) + (∑ p : P, v p) ^ 2 := by
  have row (p : P) : ((incidenceMatrix P L * (incidenceMatrix P L)ᵀ).mulVec v) p =
      ((pointDegree L p : ℝ) - 1) * v p + ∑ q, v q := by
    change (∑ q, _ * v q) = _
    calc
      _ = ∑ q, ((if q = p then ((pointDegree L p : ℝ) - 1) * v p else 0) + v q) := by
        apply sum_congr rfl
        intro q _
        by_cases he : q = p
        · subst q
          rw [gram_apply_diag]
          simp
          ring
        · simp [he, gram_apply_offdiag h (Ne.symm he)]
      _ = _ := by simp [sum_add_distrib]
  unfold dotProduct
  simp_rw [row, mul_add]
  rw [sum_add_distrib, ← sum_mul, pow_two (∑ p, v p)]
  congr 1
  exact sum_congr rfl fun p _ => by ring

theorem gram_quadratic_form_pos (h : IsLinearSpace P L) {v : P → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((incidenceMatrix P L * (incidenceMatrix P L)ᵀ).mulVec v) := by
  rw [gram_quadratic_form h]
  have hc (p : P) : 0 < (pointDegree L p : ℝ) - 1 := by
    have ht := two_le_pointDegree h p.property
    exact sub_pos.mpr (by exact_mod_cast (show 1 < pointDegree L p from ht))
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hv
  exact add_pos_of_pos_of_nonneg (sum_pos' (fun q _ => mul_nonneg (hc q).le (sq_nonneg _))
    ⟨p, mem_univ _, mul_pos (hc p) (sq_pos_of_ne_zero hp)⟩) (sq_nonneg _)

theorem transpose_mulVecLin_injective (h : IsLinearSpace P L) :
    Function.Injective (Matrix.mulVecLin (incidenceMatrix P L)ᵀ) := by
  apply LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
  intro v hv
  by_contra hn
  have hpos := gram_quadratic_form_pos h hn
  rw [Matrix.mulVecLin_apply] at hv
  simp [← Matrix.mulVec_mulVec, hv] at hpos

/-- **de Bruijn–Erdős inequality (Method A):** every non-trivial finite linear space has at
least as many lines as points, proved via injectivity of `Nᵀ` from positive definiteness
of the Gram matrix `N * Nᵀ`. -/
theorem de_bruijn_erdos (h : IsLinearSpace P L) : P.card ≤ L.card := by
  simpa only [Module.finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective (transpose_mulVecLin_injective h)

/-! ## Conway's nonincidence count -/

theorem card_le_pointDegree_of_not_mem (h : IsLinearSpace P L) {p a}
    (hp : p ∈ P) (ha : a ∈ L) (hpa : p ∉ a) : a.card ≤ pointDegree L p := by
  rw [← pencil_count h hp a (h.2.1 a ha).1 hpa]
  calc
    _ ≤ ∑ _b ∈ L.filter (p ∈ ·), 1 := by
      apply sum_le_sum
      intro b hb
      obtain ⟨hbL, hpb⟩ := mem_filter.mp hb
      exact card_inter_le_one h ha hbL (fun e => hpa (e ▸ hpb))
    _ = _ := by simp [pointDegree]

private theorem sum_nonflags {R : Type*} [AddCommMonoid R] (f : α → Finset α → R) :
    ∑ p ∈ P, ∑ a ∈ L.filter (p ∉ ·), f p a = ∑ a ∈ L, ∑ p ∈ P \ a, f p a := by
  apply sum_comm'
  simp [and_assoc, and_comm]

private def lineWeight (P a : Finset α) : ℝ := 1 / (P.card - (a.card : ℝ))

private def pointWeight (L : Finset (Finset α)) (p : α) : ℝ :=
  1 / (L.card - (pointDegree L p : ℝ))

private theorem lineWeight_sum (h : IsLinearSpace P L) {a} (ha : a ∈ L) :
    (∑ _p ∈ P \ a, lineWeight P a) = 1 := by
  have hlt := (h.2.1 a ha).2.2
  simp [lineWeight, card_sdiff_of_subset (h.2.1 a ha).1, Nat.cast_sub hlt.le,
    ne_of_gt (sub_pos.mpr (show (a.card : ℝ) < P.card by exact_mod_cast hlt))]

private theorem pointWeight_sum (h : IsLinearSpace P L) {p} (hp : p ∈ P) :
    (∑ _a ∈ L.filter (p ∉ ·), pointWeight L p) = 1 := by
  have hlt := pointDegree_lt_card h hp
  have hc := card_filter_add_card_filter_not (s := L) (p ∈ ·)
  change pointDegree L p + _ = _ at hc
  have hn : (L.filter (p ∉ ·)).card = L.card - pointDegree L p := by omega
  simp [pointWeight, hn, Nat.cast_sub hlt.le,
    ne_of_gt (sub_pos.mpr (show (pointDegree L p : ℝ) < L.card by exact_mod_cast hlt))]

/-- Conway's count also gives an independent proof of the inequality. If there were
fewer lines than points, the normalized line weight would be strictly smaller at
every nonincidence, although both total weights equal the product of the two counts. -/
theorem de_bruijn_erdos_conway (h : IsLinearSpace P L) : P.card ≤ L.card := by
  by_contra! hlt
  let f (_ : α) (a : Finset α) : ℝ := P.card * lineWeight P a
  let g (p : α) (_ : Finset α) : ℝ := L.card * pointWeight L p
  have strict (p) (hp : p ∈ P) (a) (ha : a ∈ L.filter (p ∉ ·)) : f p a < g p a := by
    obtain ⟨haL, hpa⟩ := mem_filter.mp ha
    have hd : (a.card : ℝ) ≤ pointDegree L p := by
      exact_mod_cast card_le_pointDegree_of_not_mem h hp haL hpa
    have hs : (0 : ℝ) < a.card := by
      exact_mod_cast (show 0 < a.card by have := (h.2.1 a haL).2.1; omega)
    have cross := calc
      (L.card : ℝ) * a.card < P.card * (a.card : ℝ) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hs
      _ ≤ P.card * (pointDegree L p : ℝ) := mul_le_mul_of_nonneg_left hd (by positivity)
    simp only [f, g, lineWeight, pointWeight, mul_one_div]
    apply (div_lt_div_iff₀ (sub_pos.mpr (by exact_mod_cast (h.2.1 a haL).2.2))
      (sub_pos.mpr (by exact_mod_cast pointDegree_lt_card h hp))).mpr
    linarith only [cross]
  have byRow (p) (hp : p ∈ P) :
      (∑ a ∈ L.filter (p ∉ ·), f p a) < ∑ a ∈ L.filter (p ∉ ·), g p a := by
    obtain ⟨a, ha, hpa⟩ := exists_line_not_mem h hp
    exact sum_lt_sum (fun b hb => (strict p hp b hb).le)
      ⟨a, mem_filter.mpr ⟨ha, hpa⟩, strict p hp a (mem_filter.mpr ⟨ha, hpa⟩)⟩
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by have := h.1; omega)
  have total := sum_lt_sum (fun q hq => (byRow q hq).le) ⟨p, hp, byRow p hp⟩
  rw [sum_nonflags f] at total
  have col (a) (ha : a ∈ L) : (∑ q ∈ P \ a, f q a) = P.card := by
    simp only [f, ← mul_sum, lineWeight_sum h ha, mul_one]
  have row (q) (hq : q ∈ P) : (∑ a ∈ L.filter (q ∉ ·), g q a) = L.card := by
    simp only [g, ← mul_sum, pointWeight_sum h hq, mul_one]
  rw [sum_eq_card_nsmul col, sum_eq_card_nsmul row] at total
  simp [nsmul_eq_mul, mul_comm] at total

/-- Each line distributes one unit among the points outside it. Dually, each point
distributes one unit among the lines missing it. Equality of the totals forces every
individual comparison of reciprocal weights to be an equality. -/
theorem conway_equality_degree_eq_card (h : IsLinearSpace P L) (he : L.card = P.card)
    {p a} (hp : p ∈ P) (ha : a ∈ L) (hpa : p ∉ a) : pointDegree L p = a.card := by
  let u := lineWeight P
  let w := pointWeight L
  have hcomp (q) (hq : q ∈ P) (b) (hb : b ∈ L.filter (q ∉ ·)) : u b ≤ w q := by
    obtain ⟨hbL, hqb⟩ := mem_filter.mp hb
    apply one_div_le_one_div_of_le
    · exact sub_pos.mpr (by exact_mod_cast pointDegree_lt_card h hq)
    · rw [he]
      exact sub_le_sub_left (by exact_mod_cast card_le_pointDegree_of_not_mem h hq hbL hqb) _
  have col (b) (hb : b ∈ L) : (∑ _q ∈ P \ b, u b) = 1 := lineWeight_sum h hb
  have row (q) (hq : q ∈ P) : (∑ _b ∈ L.filter (q ∉ ·), w q) = 1 := pointWeight_sum h hq
  have totals : (∑ q ∈ P, ∑ b ∈ L.filter (q ∉ ·), u b) =
      ∑ q ∈ P, ∑ _b ∈ L.filter (q ∉ ·), w q := by
    rw [sum_nonflags (fun _ b => u b), sum_eq_card_nsmul col, sum_eq_card_nsmul row, he]
  have rows := (sum_eq_sum_iff_of_le fun q hq => sum_le_sum (hcomp q hq)).mp totals p hp
  have weight := (sum_eq_sum_iff_of_le (hcomp p hp)).mp rows a (mem_filter.mpr ⟨ha, hpa⟩)
  simp only [u, w, lineWeight, pointWeight, one_div, _root_.inv_inj, he, sub_right_inj] at weight
  exact_mod_cast weight.symm

/-! ## Classification when the counts agree -/

private theorem near_of_long_line (h : IsLinearSpace P L) {a} (ha : a ∈ L)
    (hout : (P \ a).card ≤ 1) : IsNearPencil P L := by
  have hd := card_sdiff_of_subset (h.2.1 a ha).1
  have hlt := (h.2.1 a ha).2.2
  refine ⟨a, ha, by omega, ?_⟩
  intro b hb hba
  have hsplit := card_sdiff_add_card_inter b a
  have hi := card_inter_le_one h hb ha hba
  have hs := card_le_card (sdiff_subset_sdiff_left (u := a) (h.2.1 b hb).1)
  have hlo := (h.2.1 b hb).2.1
  omega

/-- If two line sizes differ, every point lies on one of the two lines. A line joining
their exclusive parts then has only two points, forcing the longer line to miss one point. -/
private theorem near_of_unequal_sizes (h : IsLinearSpace P L) (he : L.card = P.card)
    {a b} (ha : a ∈ L) (hb : b ∈ L) (hlt : b.card < a.card) : IsNearPencil P L := by
  have cover : P ⊆ a ∪ b := by
    intro p hp
    by_contra hn
    have hn' := not_or.mp (fun t => hn (mem_union.mpr t))
    have h₁ := conway_equality_degree_eq_card h he hp ha hn'.1
    have h₂ := conway_equality_degree_eq_card h he hp hb hn'.2
    omega
  apply near_of_long_line h ha
  by_contra! hmany
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_card_iff.mp hmany
  obtain ⟨hxP, hxa⟩ := mem_sdiff.mp hx
  obtain ⟨hyP, hya⟩ := mem_sdiff.mp hy
  have hxb := (mem_union.mp (cover hxP)).resolve_left hxa
  have hyb := (mem_union.mp (cover hyP)).resolve_left hya
  obtain ⟨s, hsa, hsb⟩ := not_subset.mp (fun hs : a ⊆ b => hlt.not_ge (card_le_card hs))
  obtain ⟨c, hc, hsc, hxc⟩ :=
    (h.2.2 s ((h.2.1 a ha).1 hsa) x hxP (fun e => hxa (e ▸ hsa))).exists
  have hca : c ≠ a := fun e => hxa (e ▸ hxc)
  have hcb : c ≠ b := fun e => hsb (e ▸ hsc)
  have hci := card_inter_le_one h hc hb hcb
  have hyc : y ∉ c := fun hyc => hxy (card_le_one_iff.mp hci
    (mem_inter.mpr ⟨hxc, hxb⟩) (mem_inter.mpr ⟨hyc, hyb⟩))
  have hcsub : c ⊆ a ∪ b := fun _ ht => cover ((h.2.1 c hc).1 ht)
  have bound := card_union_le (c ∩ a) (c ∩ b)
  rw [← inter_union_distrib_left, inter_eq_left.mpr hcsub] at bound
  have hi := card_inter_le_one h hc ha hca
  have h₁ := conway_equality_degree_eq_card h he hyP ha hya
  have h₂ := conway_equality_degree_eq_card h he hyP hc hyc
  have hlo := (h.2.1 b hb).2.1
  omega

private theorem plane_of_uniform_sizes (h : IsLinearSpace P L) (he : L.card = P.card)
    (k : ℕ) (hk : 2 ≤ k) (sizes : ∀ a ∈ L, a.card = k) : IsProjectivePlane P L := by
  have deg (p) (hp : p ∈ P) : pointDegree L p = k := by
    obtain ⟨a, ha, hpa⟩ := exists_line_not_mem h hp
    exact (conway_equality_degree_eq_card h he hp ha hpa).trans (sizes a ha)
  refine ⟨k, hk, sizes, deg, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by have := h.1; omega)
    have count := sum_card_sub_one_through_point h hp
    have hs : (∑ a ∈ L.filter (p ∈ ·), (a.card - 1)) = pointDegree L p * (k - 1) :=
      sum_eq_card_nsmul fun a ha => congrArg (· - 1) (sizes a (mem_filter.mp ha).1)
    rw [hs, deg p hp, Nat.mul_sub, Nat.mul_one] at count
    have := h.1
    omega
  · intro a ha b hb hab
    have hnot : ¬ b ⊆ a := by
      intro hs
      exact hab (eq_of_subset_of_card_le hs (by rw [sizes a ha, sizes b hb])).symm
    obtain ⟨p, hpb, hpa⟩ := not_subset.mp hnot
    have hp := (h.2.1 b hb).1 hpb
    have count := pencil_count h hp a (h.2.1 a ha).1 hpa
    have upper (c) (hc : c ∈ L.filter (p ∈ ·)) : (a ∩ c).card ≤ 1 :=
      card_inter_le_one h ha (mem_filter.mp hc).1 (fun e => hpa (e ▸ (mem_filter.mp hc).2))
    apply (sum_eq_sum_iff_of_le upper).mp _ b (mem_filter.mpr ⟨hb, hpb⟩)
    rw [count, sizes a ha, sum_const, smul_eq_mul, mul_one]
    exact (deg p hp).symm

private theorem near_card_eq (h : IsLinearSpace P L) (hn : IsNearPencil P L) :
    L.card = P.card := by
  obtain ⟨a, ha, hlen, htwo⟩ := hn
  have count := double_count_pairs h
  have small : (∑ b ∈ L.erase a, b.card * (b.card - 1)) = (L.card - 1) * 2 := by
    calc
      _ = ∑ _b ∈ L.erase a, 2 := by
        apply sum_congr rfl
        intro b hb
        rw [htwo b (mem_of_mem_erase hb) (ne_of_mem_erase hb)]
      _ = _ := by simp [card_erase_of_mem ha]
  rw [← sum_erase_add _ _ ha, small] at count
  have hp := h.1
  have hl := (h.2.1 a ha).2.1
  have hm := card_pos.mpr (show L.Nonempty from ⟨a, ha⟩)
  zify [show 1 ≤ P.card by omega, show 1 ≤ a.card by omega, show 1 ≤ L.card by omega]
    at count hlen ⊢
  nlinarith [congrArg (fun z : ℤ => z * (a.card : ℤ)) hlen]

private theorem plane_card_eq (h : IsLinearSpace P L) (hπ : IsProjectivePlane P L) :
    L.card = P.card := by
  obtain ⟨k, hk, sizes, deg, _⟩ := hπ
  have flags := sum_flags h (fun _ _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at flags
  change (∑ p ∈ P, pointDegree L p) = _ at flags
  rw [sum_eq_card_nsmul deg, sum_eq_card_nsmul sizes] at flags
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) flags.symm

/-- **de Bruijn–Erdős equality characterization:** a non-trivial finite linear space has
`L.card = P.card` if and only if it is a near-pencil or a projective plane. -/
theorem de_bruijn_erdos_equality_iff (h : IsLinearSpace P L) :
    L.card = P.card ↔ IsNearPencil P L ∨ IsProjectivePlane P L := by
  constructor
  · intro he
    by_cases hu : ∀ a ∈ L, ∀ b ∈ L, a.card = b.card
    · obtain ⟨p, hp⟩ := card_pos.mp (show 0 < P.card by have := h.1; omega)
      obtain ⟨a, ha, _⟩ := exists_line_through h hp
      exact Or.inr (plane_of_uniform_sizes h he a.card (h.2.1 a ha).2.1 (fun b hb => hu b hb a ha))
    · push Not at hu
      obtain ⟨a, ha, b, hb, hab⟩ := hu
      exact Or.inl ((lt_or_gt_of_ne hab).elim (near_of_unequal_sizes h he hb ha)
        (near_of_unequal_sizes h he ha hb))
  · exact fun hc => hc.elim (near_card_eq h) (plane_card_eq h)

/-! ## Sharpness witnesses -/

def nearPencilPoints (n : ℕ) : Finset (Fin n) := univ

private def pencilLines (v : α) (s : Finset α) : Finset (Finset α) :=
  insert s (s.image (fun x => {v, x}))

def nearPencilLines : (n : ℕ) → Finset (Finset (Fin n))
  | 0 => ∅
  | m + 1 => pencilLines (0 : Fin (m + 1)) (univ.erase 0)

private theorem pencil_pair {v : α} {s : Finset α} (hv : v ∉ s)
    {p q : α} (hp : p = v ∨ p ∈ s) (hq : q = v ∨ q ∈ s) (hpq : p ≠ q) :
    ∃! a, a ∈ pencilLines v s ∧ p ∈ a ∧ q ∈ a := by
  have lines (a : Finset α) : a ∈ pencilLines v s ↔
      a = s ∨ ∃ x ∈ s, ({v, x} : Finset α) = a := by simp [pencilLines]
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact (hpq rfl).elim
  · refine ⟨{p, q}, ⟨(lines _).mpr (Or.inr ⟨q, hq, rfl⟩), by simp, by simp⟩, ?_⟩
    rintro a ⟨ha, hpa, hqa⟩
    rcases (lines a).mp ha with rfl | ⟨x, _, rfl⟩
    · exact (hv hpa).elim
    · have hqx : q = x := mem_singleton.mp ((mem_insert.mp hqa).resolve_left (Ne.symm hpq))
      rw [hqx]
  · refine ⟨{q, p}, ⟨(lines _).mpr (Or.inr ⟨p, hp, rfl⟩), by simp, by simp⟩, ?_⟩
    rintro a ⟨ha, hpa, hqa⟩
    rcases (lines a).mp ha with rfl | ⟨x, _, rfl⟩
    · exact (hv hqa).elim
    · have hpx : p = x := mem_singleton.mp ((mem_insert.mp hpa).resolve_left hpq)
      rw [hpx]
  · refine ⟨s, ⟨(lines _).mpr (Or.inl rfl), hp, hq⟩, ?_⟩
    rintro a ⟨ha, hpa, hqa⟩
    rcases (lines a).mp ha with rfl | ⟨x, _, rfl⟩
    · rfl
    · simp only [mem_insert, mem_singleton] at hpa hqa
      grind

theorem nearPencil_isLinearSpace (n : ℕ) (hn : 3 ≤ n) :
    IsLinearSpace (nearPencilPoints n) (nearPencilLines n) := by
  cases n with
  | zero => omega
  | succ m =>
    let v : Fin (m + 1) := 0
    let s : Finset (Fin (m + 1)) := univ.erase v
    have hs : s.card = m := by simp [s]
    have hv : v ∉ s := notMem_erase _ _
    have hP : (nearPencilPoints (m + 1)).card = m + 1 := by simp [nearPencilPoints]
    refine ⟨by omega, ?_, ?_⟩
    · intro a ha
      refine ⟨subset_univ _, ?_⟩
      change a ∈ insert s (s.image (fun x => {v, x})) at ha
      rcases mem_insert.mp ha with rfl | ha
      · omega
      · obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        have hvx : v ≠ x := fun e => hv (e ▸ hx)
        rw [card_pair hvx]
        omega
    · intro p _ q _ hpq
      have part (x : Fin (m + 1)) : x = v ∨ x ∈ s := by
        by_cases hx : x = v <;> simp [s, hx]
      exact pencil_pair hv (part p) (part q) hpq

theorem nearPencil_isNearPencil (n : ℕ) (hn : 3 ≤ n) :
    IsNearPencil (nearPencilPoints n) (nearPencilLines n) := by
  cases n with
  | zero => omega
  | succ m =>
    let v : Fin (m + 1) := 0
    let s : Finset (Fin (m + 1)) := univ.erase v
    refine ⟨s, mem_insert_self _ _, by simp [s, nearPencilPoints], ?_⟩
    intro a ha hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ((mem_insert.mp ha).resolve_left hne)
    exact card_pair (Ne.symm (ne_of_mem_erase hx))

theorem nearPencil_card_eq (n : ℕ) (hn : 3 ≤ n) :
    (nearPencilLines n).card = (nearPencilPoints n).card :=
  near_card_eq (nearPencil_isLinearSpace n hn) (nearPencil_isNearPencil n hn)

theorem nearPencil_card_eq_n (n : ℕ) (hn : 3 ≤ n) : (nearPencilLines n).card = n := by
  rw [nearPencil_card_eq n hn]
  simp [nearPencilPoints]

/-- The seven translates of the difference set `{0, 1, 3}` modulo seven. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  univ.image (fun i : Fin 7 => {i, i + 1, i + 3})

def fanoPoints : Finset (Fin 7) := univ

theorem fano_isLinearSpace : IsLinearSpace fanoPoints fanoLines := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have counts : ∀ p ∈ fanoPoints, ∀ q ∈ fanoPoints, p ≠ q →
      (fanoLines.filter (fun a => p ∈ a ∧ q ∈ a)).card = 1 := by decide +kernel
  intro p hp q hq hpq
  obtain ⟨a, ha⟩ := card_eq_one.mp (counts p hp q hq hpq)
  obtain ⟨hm, hu⟩ := eq_singleton_iff_unique_mem.mp ha
  exact ⟨a, mem_filter.mp hm, fun b hb => hu b (mem_filter.mpr hb)⟩

theorem fano_parameters : fanoPoints.card = 7 ∧ fanoLines.card = 7 ∧
    (∀ a ∈ fanoLines, a.card = 3) ∧ (∀ p ∈ fanoPoints, pointDegree fanoLines p = 3) := by
  decide +kernel

theorem fano_isProjectivePlane : IsProjectivePlane fanoPoints fanoLines := by
  refine ⟨3, by decide, fano_parameters.2.2.1, fano_parameters.2.2.2, fano_parameters.1, ?_⟩
  decide +kernel

theorem fano_card_eq : fanoLines.card = fanoPoints.card :=
  fano_parameters.2.1.trans fano_parameters.1.symm

end DeBruijnErdosIncidenceCore

