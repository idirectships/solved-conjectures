import Mathlib

/-!
# Machine-Verified Proof of Lew's Higher-Dimensional Brouwer Conjecture for Triangles (`k ≥ n - 2`)

This file formalizes in Lean 4 + Mathlib (zero `sorry`, zero custom axioms) the main universal
theorems of `LEW_HIGH_INDICES.md` settling Lew's Conjecture 1.5 (`arXiv:2508.04209v1`) for
all triangle complexes (`r = 2`) on `n ≥ 3` vertices at every index `k ≥ n - 2`:

1. `lew_moment_bound`: For every `n ≥ 3`, every triangle family `F` on `Fin n`, and every
   `1 ≤ k ≤ R = (n - 1) * (n - 2) / 2`,
     `S_k(L_F) - |F| ≤ n * k * (R + k) / (2 * R + k)`.
2. `lew_high_indices`: For every `n ≥ 3`, every triangle family `F` on `Fin n`, and every
   `k ≥ n - 2`,
     `S_k(L_F) ≤ |F| + k * (k - 1) / 2 + 2 * k`.
3. `lew_high_indices_strict`: The inequality is strict for every `k > n - 2`.

All matrices live over `ℝ` indexed by canonical ordered pairs `Edge n` and triples `Triple n`.
-/

namespace LewHighIndices

open Matrix

/-! ## Canonical Ordered Edges and Triples on `Fin n` -/

/-- Canonical increasing pairs `(a, b)` with `a < b` on `Fin n`. -/
abbrev Edge (n : ℕ) := { e : Fin n × Fin n // e.1 < e.2 }

/-- Canonical increasing triples `(a, b, c)` with `a < b < c` on `Fin n`. -/
abbrev Triple (n : ℕ) := { t : Fin n × Fin n × Fin n // t.1 < t.2.1 ∧ t.2.1 < t.2.2 }

/-- The 3 boundary edges of a triple `(a, b, c)`: `e0 = (b, c)`, `e1 = (a, c)`, `e2 = (a, b)`. -/
def triE0 {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.2.1, t.1.2.2), t.2.2⟩
def triE1 {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.1, t.1.2.2), lt_trans t.2.1 t.2.2⟩
def triE2 {n : ℕ} (t : Triple n) : Edge n := ⟨(t.1.1, t.1.2.1), t.2.1⟩

private lemma triE0_ne_triE1 {n : ℕ} (t : Triple n) : triE0 t ≠ triE1 t := by
  intro h; have := congrArg (fun e => e.1.1) h; exact ne_of_gt t.2.1 this

private lemma triE0_ne_triE2 {n : ℕ} (t : Triple n) : triE0 t ≠ triE2 t := by
  intro h; have := congrArg (fun e => e.1.1) h; exact ne_of_gt t.2.1 this

private lemma triE1_ne_triE2 {n : ℕ} (t : Triple n) : triE1 t ≠ triE2 t := by
  intro h; have := congrArg (fun e => e.1.2) h; exact ne_of_gt t.2.2 this

/-- Oriented vertex-edge incidence matrix `D : Matrix (Fin n) (Edge n) ℝ`:
    `D v (a, b) = +1` if `v = b`, `-1` if `v = a`, `0` otherwise. -/
def Dmat (n : ℕ) : Matrix (Fin n) (Edge n) ℝ :=
  fun v e => (if v = e.1.2 then 1 else 0) - (if v = e.1.1 then 1 else 0)

/-- Oriented edge-triangle boundary matrix `B : Matrix (Edge n) (Triple n) ℝ`:
    `B e (a, b, c) = +1` if `e = (b,c)`, `-1` if `e = (a,c)`, `+1` if `e = (a,b)`, `0` otherwise. -/
def Bmat (n : ℕ) : Matrix (Edge n) (Triple n) ℝ :=
  fun e t =>
    (if e = triE0 t then 1 else 0) - (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0)

/-- Unsigned vertex-edge incidence matrix `|D| : Matrix (Fin n) (Edge n) ℝ`. -/
def Dabs (n : ℕ) : Matrix (Fin n) (Edge n) ℝ :=
  fun v e => (if v = e.1.2 then 1 else 0) + (if v = e.1.1 then 1 else 0)

/-- Unsigned edge-triangle incidence matrix `J_ET : Matrix (Edge n) (Triple n) ℝ`. -/
def Babs (n : ℕ) : Matrix (Edge n) (Triple n) ℝ :=
  fun e t =>
    (if e = triE0 t then 1 else 0) + (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0)

/-- Upper 1-Laplacian `L_F = B_F * B_Fᵀ` of a triangle family `F : Finset (Triple n)`. -/
def lapTri {n : ℕ} (F : Finset (Triple n)) : Matrix (Edge n) (Edge n) ℝ :=
  fun e1 e2 => ∑ t ∈ F, Bmat n e1 t * Bmat n e2 t

private lemma lapTri_isHermitian {n : ℕ} (F : Finset (Triple n)) : (lapTri F).IsHermitian := by
  ext e1 e2
  simp [Matrix.conjTranspose_apply, lapTri, mul_comm]

private lemma lapTri_posSemidef {n : ℕ} (F : Finset (Triple n)) : (lapTri F).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨lapTri_isHermitian F, fun x => ?_⟩
  simp only [star_trivial, dotProduct, mulVec, lapTri, Finset.sum_mul, Finset.mul_sum]
  have h1 : ∀ e1 : Edge n, ∑ t ∈ F, ∑ e2 : Edge n, x e1 * (Bmat n e1 t * Bmat n e2 t * x e2) =
      ∑ t ∈ F, (x e1 * Bmat n e1 t) * (∑ e2 : Edge n, Bmat n e2 t * x e2) := by
    intro e1; apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _; ring
  calc 0 ≤ ∑ t ∈ F, (∑ e : Edge n, Bmat n e t * x e) ^ 2 :=
        Finset.sum_nonneg fun t _ => sq_nonneg _
    _ = ∑ t ∈ F, ∑ e1 : Edge n, (x e1 * Bmat n e1 t) * (∑ e2 : Edge n, Bmat n e2 t * x e2) := by
        apply Finset.sum_congr rfl; intro t _
        rw [sq, Finset.sum_mul]; apply Finset.sum_congr rfl; intro e1 _; ring
    _ = ∑ e1 : Edge n, ∑ t ∈ F, (x e1 * Bmat n e1 t) * (∑ e2 : Edge n, Bmat n e2 t * x e2) :=
        Finset.sum_comm
    _ = ∑ e1 : Edge n, ∑ e2 : Edge n, ∑ t ∈ F, x e1 * (Bmat n e1 t * Bmat n e2 t * x e2) := by
        apply Finset.sum_congr rfl; intro e1 _
        rw [← h1 e1, Finset.sum_comm]

/-- Sum of the `k` largest eigenvalues of `L_F`, extended by zeros for `k > |Edge n|`. -/
noncomputable def sumTopEigs {n : ℕ} (F : Finset (Triple n)) (k : ℕ) : ℝ :=
  ∑ i : Fin k,
    if h : i.val < Fintype.card (Edge n) then
      (lapTri_isHermitian F).eigenvalues₀ ⟨i.val, h⟩
    else 0

/-! ## Section 1: Complete Boundary Identities (`DB = 0`, `BBᵀ + DᵀD = nI`, `W = BBᵀ/n`) -/

private lemma D_mul_B_eq_zero (n : ℕ) : Dmat n * Bmat n = 0 := by
  ext v t
  simp only [Matrix.mul_apply, Dmat, Bmat, Matrix.zero_apply]
  have hterm : ∀ e : Edge n,
      ((if v = e.1.2 then (1 : ℝ) else 0) - (if v = e.1.1 then 1 else 0)) *
      ((if e = triE0 t then 1 else 0) - (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0)) =
      (if e = triE0 t then (if v = (triE0 t).1.2 then 1 else 0) - (if v = (triE0 t).1.1 then 1 else 0) else 0) -
      (if e = triE1 t then (if v = (triE1 t).1.2 then 1 else 0) - (if v = (triE1 t).1.1 then 1 else 0) else 0) +
      (if e = triE2 t then (if v = (triE2 t).1.2 then 1 else 0) - (if v = (triE2 t).1.1 then 1 else 0) else 0) := by
    intro e
    by_cases h0 : e = triE0 t
    · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
    · by_cases h1 : e = triE1 t
      · subst h1; simp [h0, triE1_ne_triE2 t]
      · by_cases h2 : e = triE2 t
        · subst h2; simp [h0, h1]
        · simp [h0, h1, h2]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  dsimp only [triE0, triE1, triE2]
  by_cases h1 : v = t.1.1 <;> by_cases h2 : v = t.1.2.1 <;> by_cases h3 : v = t.1.2.2 <;>
    simp [h1, h2, h3]

private lemma Bmat_sq_diag {n : ℕ} (e : Edge n) :
    ∑ t : Triple n, Bmat n e t * Bmat n e t = (n : ℝ) - 2 := by
  -- Every triple containing e contributes 1, others contribute 0; there are n - 2 third vertices.
  have hterm : ∀ t : Triple n, Bmat n e t * Bmat n e t =
      if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then 1 else 0 := by
    intro t
    unfold Bmat
    by_cases h0 : e = triE0 t
    · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
    · by_cases h1 : e = triE1 t
      · subst h1; simp [h0, triE1_ne_triE2 t]
      · by_cases h2 : e = triE2 t
        · subst h2; simp [h0, h1]
        · simp [h0, h1, h2]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- Bijection between triples containing e and vertices v ∉ {e.1.1, e.1.2}
  let Vrem : Finset (Fin n) := (Finset.univ.erase e.1.1).erase e.1.2
  have hbij : (Finset.univ.filter (fun t : Triple n => e = triE0 t ∨ e = triE1 t ∨ e = triE2 t)).card =
      Vrem.card := by
    refine Finset.card_bij
      (fun t _ => if e = triE0 t then t.1.1 else if e = triE1 t then t.1.2.1 else t.1.2.2)
      ?_ ?_ ?_
    · intro t ht
      have h := (Finset.mem_filter.1 ht).2
      simp only [Vrem, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases h0 : e = triE0 t
      · rw [if_pos h0]; subst h0; exact ⟨ne_of_lt (lt_trans t.2.1 t.2.2), ne_of_lt t.2.1⟩
      · by_cases h1 : e = triE1 t
        · rw [if_neg h0, if_pos h1]; subst h1; exact ⟨ne_of_lt t.2.2, ne_of_gt t.2.1⟩
        · have h2 : e = triE2 t := by tauto
          rw [if_neg h0, if_neg h1]; subst h2; exact ⟨ne_of_gt t.2.2, ne_of_gt (lt_trans t.2.1 t.2.2)⟩
    · intro t1 ht1 t2 ht2 heq
      have h1 := (Finset.mem_filter.1 ht1).2
      have h2 := (Finset.mem_filter.1 ht2).2
      -- Both t1 and t2 are ordered triples consisting of {e.1.1, e.1.2, w} where w is the image
      apply Subtype.ext
      rcases h1 with h10 | h11 | h12 <;> rcases h2 with h20 | h21 | h22
      · rw [if_pos h10, if_pos h20] at heq
        have hb : t1.1.2.1 = t2.1.2.1 := by
          have := h10.symm.trans h20; exact congrArg (fun x => x.1.1) this
        have hc : t1.1.2.2 = t2.1.2.2 := by
          have := h10.symm.trans h20; exact congrArg (fun x => x.1.2) this
        exact Prod.ext heq (Prod.ext hb hc)
      · rw [if_pos h10, if_neg (fun h => triE0_ne_triE1 t2 (h.symm.trans h21)), if_pos h21] at heq
        exfalso
        have hlt1 : t1.1.1 < e.1.1 := by rw [h10]; exact t1.2.1
        have hgt2 : e.1.1 < t2.1.2.1 := by rw [h21]; exact t2.2.1
        exact lt_asymm (heq ▸ hlt1) hgt2
      · rw [if_pos h10, if_neg (fun h => triE0_ne_triE2 t2 (h.symm.trans h22)),
            if_neg (fun h => triE1_ne_triE2 t2 (h.symm.trans h22))] at heq
        exfalso
        have hlt1 : t1.1.1 < e.1.1 := by rw [h10]; exact t1.2.1
        have hgt2 : e.1.1 < t2.1.2.2 := by rw [h22]; exact lt_trans t2.2.1 t2.2.2
        exact lt_asymm (heq ▸ hlt1) hgt2
      · rw [if_neg (fun h => triE0_ne_triE1 t1 (h.symm.trans h11)), if_pos h11, if_pos h20] at heq
        exfalso
        have hgt1 : e.1.1 < t1.1.2.1 := by rw [h11]; exact t1.2.1
        have hlt2 : t2.1.1 < e.1.1 := by rw [h20]; exact t2.2.1
        exact lt_asymm (heq ▸ hgt1) hlt2
      · rw [if_neg (fun h => triE0_ne_triE1 t1 (h.symm.trans h11)), if_pos h11,
            if_neg (fun h => triE0_ne_triE1 t2 (h.symm.trans h21)), if_pos h21] at heq
        have ha : t1.1.1 = t2.1.1 := congrArg (fun x => x.1.1) (h11.symm.trans h21)
        have hc : t1.1.2.2 = t2.1.2.2 := congrArg (fun x => x.1.2) (h11.symm.trans h21)
        exact Prod.ext ha (Prod.ext heq hc)
      · rw [if_neg (fun h => triE0_ne_triE1 t1 (h.symm.trans h11)), if_pos h11,
            if_neg (fun h => triE0_ne_triE2 t2 (h.symm.trans h22)),
            if_neg (fun h => triE1_ne_triE2 t2 (h.symm.trans h22))] at heq
        exfalso
        have hlt1 : t1.1.2.1 < e.1.2 := by rw [h11]; exact t1.2.2
        have hgt2 : e.1.2 < t2.1.2.2 := by rw [h22]; exact t2.2.2
        exact lt_asymm (heq ▸ hlt1) hgt2
      · rw [if_neg (fun h => triE0_ne_triE2 t1 (h.symm.trans h12)),
            if_neg (fun h => triE1_ne_triE2 t1 (h.symm.trans h12)), if_pos h20] at heq
        exfalso
        have hgt1 : e.1.1 < t1.1.2.2 := by rw [h12]; exact lt_trans t1.2.1 t1.2.2
        have hlt2 : t2.1.1 < e.1.1 := by rw [h20]; exact t2.2.1
        exact lt_asymm (heq ▸ hgt1) hlt2
      · rw [if_neg (fun h => triE0_ne_triE2 t1 (h.symm.trans h12)),
            if_neg (fun h => triE1_ne_triE2 t1 (h.symm.trans h12)),
            if_neg (fun h => triE0_ne_triE1 t2 (h.symm.trans h21)), if_pos h21] at heq
        exfalso
        have hgt1 : e.1.2 < t1.1.2.2 := by rw [h12]; exact t1.2.2
        have hlt2 : t2.1.2.1 < e.1.2 := by rw [h21]; exact t2.2.2
        exact lt_asymm (heq ▸ hgt1) hlt2
      · rw [if_neg (fun h => triE0_ne_triE2 t1 (h.symm.trans h12)),
            if_neg (fun h => triE1_ne_triE2 t1 (h.symm.trans h12)),
            if_neg (fun h => triE0_ne_triE2 t2 (h.symm.trans h22)),
            if_neg (fun h => triE1_ne_triE2 t2 (h.symm.trans h22))] at heq
        have ha : t1.1.1 = t2.1.1 := congrArg (fun x => x.1.1) (h12.symm.trans h22)
        have hb : t1.1.2.1 = t2.1.2.1 := congrArg (fun x => x.1.2) (h12.symm.trans h22)
        exact Prod.ext ha (Prod.ext hb heq)
    · intro w hw
      simp only [Vrem, Finset.mem_erase, Finset.mem_univ, and_true] at hw
      obtain ⟨hw2, hw1⟩ := hw
      rcases lt_or_gt_of_ne hw1 with hlt1 | hgt1
      · let t : Triple n := ⟨(w, e.1.1, e.1.2), hlt1, e.2⟩
        refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
        simp [t, triE0]
      · rcases lt_or_gt_of_ne hw2 with hlt2 | hgt2
        · let t : Triple n := ⟨(e.1.1, w, e.1.2), hgt1, hlt2⟩
          refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inl rfl)⟩, ?_⟩
          have hne0 : e ≠ triE0 t := fun h => ne_of_lt hgt1 (congrArg (fun x => x.1.1) h)
          simp [t, hne0, triE1]
        · let t : Triple n := ⟨(e.1.1, e.1.2, w), e.2, hgt2⟩
          refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr (Or.inr rfl)⟩, ?_⟩
          have hne0 : e ≠ triE0 t := fun h => ne_of_lt e.2 (congrArg (fun x => x.1.1) h)
          have hne1 : e ≠ triE1 t := fun h => ne_of_lt hgt2 (congrArg (fun x => x.1.2) h)
          simp [t, hne0, hne1]
  rw [hbij]
  have hcard : Vrem.card + 2 = n := by
    have h1 : e.1.2 ∈ Finset.univ.erase e.1.1 :=
      Finset.mem_erase.2 ⟨ne_of_gt e.2, Finset.mem_univ _⟩
    have h2 : Vrem.card + 1 = (Finset.univ.erase e.1.1).card := by
      have := Finset.card_erase_add_one h1; exact this
    have h3 : (Finset.univ.erase e.1.1).card + 1 = n := by
      simpa [Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ e.1.1)
    omega
  have hcast : (Vrem.card : ℝ) + 2 = (n : ℝ) := by exact_mod_cast hcard
  linarith

/-- Complete triangle boundary identity: `B * Bᵀ + Dᵀ * D = n • I`. -/
private lemma BBt_add_DtD (n : ℕ) :
    Bmat n * (Bmat n)ᵀ + (Dmat n)ᵀ * Dmat n = (n : ℝ) • (1 : Matrix (Edge n) (Edge n) ℝ) := by
  ext e1 e2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases heq : e1 = e2
  · subst heq
    rw [if_pos rfl, mul_one, Bmat_sq_diag e1]
    have hD : ∑ v : Fin n, Dmat n v e1 * Dmat n v e1 = 2 := by
      have hterm : ∀ v : Fin n, Dmat n v e1 * Dmat n v e1 =
          (if v = e1.1.2 then 1 else 0) + (if v = e1.1.1 then 1 else 0) := by
        intro v; unfold Dmat
        by_cases h1 : v = e1.1.2
        · subst h1; simp [ne_of_gt e1.2]
        · by_cases h2 : v = e1.1.1
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    rw [hD]; ring
  · rw [if_neg heq, mul_zero]
    -- Helper: for any triple t containing both e1 and e2 (e1 ≠ e2), B e1 t * B e2 t = - (DᵀD) e1 e2
    -- First compute (DᵀD) e1 e2 explicitly:
    have hDtD : ∑ v : Fin n, Dmat n v e1 * Dmat n v e2 =
        (if e1.1.2 = e2.1.2 then 1 else 0) - (if e1.1.2 = e2.1.1 then 1 else 0) -
        (if e1.1.1 = e2.1.2 then 1 else 0) + (if e1.1.1 = e2.1.1 then 1 else 0) := by
      have hterm : ∀ v : Fin n, Dmat n v e1 * Dmat n v e2 =
          (if v = e1.1.2 then if v = e2.1.2 then 1 else 0 else 0) -
          (if v = e1.1.2 then if v = e2.1.1 then 1 else 0 else 0) -
          (if v = e1.1.1 then if v = e2.1.2 then 1 else 0 else 0) +
          (if v = e1.1.1 then if v = e2.1.1 then 1 else 0 else 0) := by
        intro v; unfold Dmat; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    -- Case split on which endpoints e1 and e2 share (at most one, since e1 ≠ e2):
    have hcase : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t ≠ 0 →
        (e1 = triE0 t ∨ e1 = triE1 t ∨ e1 = triE2 t) ∧ (e2 = triE0 t ∨ e2 = triE1 t ∨ e2 = triE2 t) := by
      intro t hne
      constructor <;> (by_contra hc; push Not at hc; apply hne; simp [Bmat, hc.1, hc.2.1, hc.2.2])
    -- Case 1: e1.1.1 = e2.1.1 (so e1.1.2 ≠ e2.1.2)
    by_cases h11 : e1.1.1 = e2.1.1
    · have h22 : e1.1.2 ≠ e2.1.2 := fun h => heq (Subtype.ext (Prod.ext h11 h))
      have h12 : e1.1.1 ≠ e2.1.2 := fun h => ne_of_lt e2.2 (h11.symm.trans h)
      have h21 : e1.1.2 ≠ e2.1.1 := fun h => ne_of_gt e1.2 (h.trans h11.symm)
      rw [hDtD, if_neg h22, if_neg h21, if_neg h12, if_pos h11]
      rcases lt_or_gt_of_ne h22 with hlt | hgt
      · let t0 : Triple n := ⟨(e1.1.1, e1.1.2, e2.1.2), e1.2, hlt⟩
        have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then -1 else 0 := by
          intro t
          by_cases ht : t = t0
          · subst ht
            have he1 : e1 = triE2 t0 := rfl
            have he2 : e2 = triE1 t0 := Subtype.ext (Prod.ext h11.symm rfl)
            rw [if_pos rfl, he1, he2]
            simp [Bmat, (triE0_ne_triE2 t0).symm, (triE1_ne_triE2 t0).symm, (triE0_ne_triE1 t0).symm, triE1_ne_triE2 t0]
          · rw [if_neg ht]
            by_contra hne
            obtain ⟨c1, c2⟩ := hcase t hne
            apply ht; apply Subtype.ext
            rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
            · exact absurd h2.symm heq
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.1 (h11.trans this)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.1 (h11.trans this)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_lt t.2.1 (h11.trans this)
            · exact absurd h2.symm heq
            · exfalso; have hb := congrArg (fun x => x.1.2) h2; exact lt_asymm hlt (hb ▸ t.2.2)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_lt t.2.1 (h11.trans this)
            · have hc := congrArg (fun x => x.1.2) h2; exact Prod.ext rfl (Prod.ext rfl hc.symm)
            · exact absurd h2.symm heq
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      · let t0 : Triple n := ⟨(e1.1.1, e2.1.2, e1.1.2), h11 ▸ e2.2, hgt⟩
        have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then -1 else 0 := by
          intro t
          by_cases ht : t = t0
          · subst ht
            have he1 : e1 = triE1 t0 := rfl
            have he2 : e2 = triE2 t0 := Subtype.ext (Prod.ext h11.symm rfl)
            rw [if_pos rfl, he1, he2]
            simp [Bmat, (triE0_ne_triE1 t0).symm, triE1_ne_triE2 t0, (triE0_ne_triE2 t0).symm, (triE1_ne_triE2 t0).symm]
          · rw [if_neg ht]
            by_contra hne
            obtain ⟨c1, c2⟩ := hcase t hne
            apply ht; apply Subtype.ext
            rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
            · exact absurd h2.symm heq
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.1 (h11.trans this)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.1 (h11.trans this)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_lt t.2.1 (h11.trans this)
            · exact absurd h2.symm heq
            · have hb := congrArg (fun x => x.1.2) h2; exact Prod.ext rfl (Prod.ext hb.symm rfl)
            · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_lt t.2.1 (h11.trans this)
            · exfalso; have hc := congrArg (fun x => x.1.2) h2; exact lt_asymm hgt (hc ▸ t.2.2)
            · exact absurd h2.symm heq
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    -- Case 2: e1.1.2 = e2.1.2 (so e1.1.1 ≠ e2.1.1)
    by_cases h22 : e1.1.2 = e2.1.2
    · have h12 : e1.1.1 ≠ e2.1.2 := fun h => ne_of_lt e1.2 (h.trans h22.symm)
      have h21 : e1.1.2 ≠ e2.1.1 := fun h => ne_of_gt e2.2 (h22.symm.trans h)
      rw [hDtD, if_pos h22, if_neg h21, if_neg h12, if_neg h11]
      rcases lt_or_gt_of_ne h11 with hlt | hgt
      · let t0 : Triple n := ⟨(e1.1.1, e2.1.1, e1.1.2), hlt, h22 ▸ e2.2⟩
        have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then -1 else 0 := by
          intro t
          by_cases ht : t = t0
          · subst ht
            have he1 : e1 = triE1 t0 := rfl
            have he2 : e2 = triE0 t0 := Subtype.ext (Prod.ext rfl h22.symm)
            rw [if_pos rfl, he1, he2]
            simp [Bmat, (triE0_ne_triE1 t0).symm, triE1_ne_triE2 t0, triE0_ne_triE1 t0, triE0_ne_triE2 t0]
          · rw [if_neg ht]
            by_contra hne
            obtain ⟨c1, c2⟩ := hcase t hne
            apply ht; apply Subtype.ext
            rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
            · exact absurd h2.symm heq
            · exfalso; have ha := congrArg (fun x => x.1.1) h2; exact lt_asymm hlt (ha ▸ t.2.1)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_gt t.2.2 (h22.trans this)
            · have hb := congrArg (fun x => x.1.1) h2; exact Prod.ext rfl (Prod.ext hb.symm rfl)
            · exact absurd h2.symm heq
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_gt t.2.2 (h22.trans this)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.2 (h22.trans this)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.2 (h22.trans this)
            · exact absurd h2.symm heq
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      · let t0 : Triple n := ⟨(e2.1.1, e1.1.1, e1.1.2), hgt, e1.2⟩
        have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then -1 else 0 := by
          intro t
          by_cases ht : t = t0
          · subst ht
            have he1 : e1 = triE0 t0 := rfl
            have he2 : e2 = triE1 t0 := Subtype.ext (Prod.ext rfl h22.symm)
            rw [if_pos rfl, he1, he2]
            simp [Bmat, triE0_ne_triE1 t0, triE0_ne_triE2 t0, (triE0_ne_triE1 t0).symm, triE1_ne_triE2 t0]
          · rw [if_neg ht]
            by_contra hne
            obtain ⟨c1, c2⟩ := hcase t hne
            apply ht; apply Subtype.ext
            rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
            · exact absurd h2.symm heq
            · have ha := congrArg (fun x => x.1.1) h2; exact Prod.ext ha.symm (Prod.ext rfl rfl)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_gt t.2.2 (h22.trans this)
            · exfalso; have hb := congrArg (fun x => x.1.1) h2; exact lt_asymm hgt (hb ▸ t.2.1)
            · exact absurd h2.symm heq
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_gt t.2.2 (h22.trans this)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.2 (h22.trans this)
            · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.2 (h22.trans this)
            · exact absurd h2.symm heq
        simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    -- Case 3: e1.1.2 = e2.1.1 (so e1.1.1 < e1.1.2 = e2.1.1 < e2.1.2)
    by_cases h21 : e1.1.2 = e2.1.1
    · have h12 : e1.1.1 ≠ e2.1.2 := ne_of_lt (lt_trans e1.2 (h21 ▸ e2.2))
      rw [hDtD, if_neg h22, if_pos h21, if_neg h12, if_neg h11]
      let t0 : Triple n := ⟨(e1.1.1, e1.1.2, e2.1.2), e1.2, h21 ▸ e2.2⟩
      have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then 1 else 0 := by
        intro t
        by_cases ht : t = t0
        · subst ht
          have he1 : e1 = triE2 t0 := rfl
          have he2 : e2 = triE0 t0 := Subtype.ext (Prod.ext h21.symm rfl)
          rw [if_pos rfl, he1, he2]
          simp [Bmat, (triE0_ne_triE2 t0).symm, (triE1_ne_triE2 t0).symm, triE0_ne_triE1 t0, triE0_ne_triE2 t0]
        · rw [if_neg ht]
          by_contra hne
          obtain ⟨c1, c2⟩ := hcase t hne
          apply ht; apply Subtype.ext
          rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
          · exact absurd h2.symm heq
          · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt (lt_trans t.2.1 t.2.2) (h21.trans this)
          · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt (lt_trans t.2.1 t.2.2) (h21.trans this)
          · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.2 (h21.trans this)
          · exact absurd h2.symm heq
          · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt (lt_trans t.2.1 t.2.2) (h21.trans this)
          · have hc := congrArg (fun x => x.1.2) h2; exact Prod.ext rfl (Prod.ext rfl hc.symm)
          · exfalso; have := congrArg (fun x => x.1.1) h2; exact ne_of_gt t.2.1 (h21.trans this)
          · exact absurd h2.symm heq
      simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    -- Case 4: e1.1.1 = e2.1.2 (so e2.1.1 < e2.1.2 = e1.1.1 < e1.1.2)
    by_cases h12 : e1.1.1 = e2.1.2
    · rw [hDtD, if_neg h22, if_neg h21, if_pos h12, if_neg h11]
      let t0 : Triple n := ⟨(e2.1.1, e1.1.1, e1.1.2), h12 ▸ e2.2, e1.2⟩
      have huniq : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = if t = t0 then 1 else 0 := by
        intro t
        by_cases ht : t = t0
        · subst ht
          have he1 : e1 = triE0 t0 := rfl
          have he2 : e2 = triE2 t0 := Subtype.ext (Prod.ext rfl h12.symm)
          rw [if_pos rfl, he1, he2]
          simp [Bmat, triE0_ne_triE1 t0, triE0_ne_triE2 t0, (triE0_ne_triE2 t0).symm, (triE1_ne_triE2 t0).symm]
        · rw [if_neg ht]
          by_contra hne
          obtain ⟨c1, c2⟩ := hcase t hne
          apply ht; apply Subtype.ext
          rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
          · exact absurd h2.symm heq
          · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.2 (h12.trans this)
          · have ha := congrArg (fun x => x.1.1) h2; exact Prod.ext ha.symm (Prod.ext rfl rfl)
          · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt (lt_trans t.2.1 t.2.2) (h12.trans this)
          · exact absurd h2.symm heq
          · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt t.2.1 (h12.trans this)
          · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt (lt_trans t.2.1 t.2.2) (h12.trans this)
          · exfalso; have := congrArg (fun x => x.1.2) h2; exact ne_of_lt (lt_trans t.2.1 t.2.2) (h12.trans this)
          · exact absurd h2.symm heq
      simp_rw [huniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
    -- Case 5: e1 and e2 are disjoint -> both terms are 0!
    rw [hDtD, if_neg h22, if_neg h21, if_neg h12, if_neg h11]
    have hzero : ∀ t : Triple n, Bmat n e1 t * Bmat n e2 t = 0 := by
      intro t
      by_contra hne
      obtain ⟨c1, c2⟩ := hcase t hne
      rcases c1 with rfl | rfl | rfl <;> rcases c2 with h2 | h2 | h2
      · exact heq h2.symm
      · exact h22 (congrArg (fun x => x.1.2) h2).symm
      · exact h12 (congrArg (fun x => x.1.2) h2).symm
      · exact h22 (congrArg (fun x => x.1.2) h2).symm
      · exact heq h2.symm
      · exact h11 (congrArg (fun x => x.1.1) h2).symm
      · exact h21 (congrArg (fun x => x.1.1) h2).symm
      · exact h11 (congrArg (fun x => x.1.1) h2).symm
      · exact heq h2.symm
    simp [hzero]

/-- Orthogonal projector `W = (1 / n) • B * Bᵀ` onto `im B`. -/
noncomputable def Wmat (n : ℕ) : Matrix (Edge n) (Edge n) ℝ :=
  (1 / (n : ℝ)) • (Bmat n * (Bmat n)ᵀ)

private lemma Wmat_transpose (n : ℕ) : (Wmat n)ᵀ = Wmat n := by
  simp [Wmat, Matrix.transpose_mul]

private lemma Wmat_mul_Bmat {n : ℕ} (hn : 3 ≤ n) : Wmat n * Bmat n = Bmat n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have h1 : Bmat n * (Bmat n)ᵀ * Bmat n = (n : ℝ) • Bmat n := by
    have h := congrArg (fun M => M * Bmat n) (BBt_add_DtD n)
    simp only [Matrix.add_mul, Matrix.mul_assoc, D_mul_B_eq_zero, Matrix.mul_zero, add_zero,
      Matrix.smul_mul, Matrix.one_mul] at h
    simpa only [Matrix.mul_assoc] using h
  simp only [Wmat, Matrix.smul_mul, h1, smul_smul]
  rw [one_div_mul_cancel hn0, one_smul]

private lemma Wmat_mul_Wmat {n : ℕ} (hn : 3 ≤ n) : Wmat n * Wmat n = Wmat n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  calc Wmat n * Wmat n = (1 / (n : ℝ)) • ((Wmat n * Bmat n) * (Bmat n)ᵀ) := by
        simp only [Wmat, Matrix.mul_smul, Matrix.mul_assoc]
    _ = Wmat n := by rw [Wmat_mul_Bmat hn]; rfl

private lemma card_Edge (n : ℕ) : 2 * Fintype.card (Edge n) = n * (n - 1) := by
  have hcard : Fintype.card (Edge n) = (Finset.univ.powersetCard 2 : Finset (Finset (Fin n))).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun e _ => ({e.1.1, e.1.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro e _; exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt e.2)⟩
    · intro e1 _ e2 _ hset
      have h1 : e1.1.1 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) := hset ▸ Finset.mem_insert_self _ _
      have h2 : e1.1.2 ∈ ({e2.1.1, e2.1.2} : Finset (Fin n)) := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      apply Subtype.ext
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) (ne_of_lt e1.2)
      · exact Prod.ext h1 h2
      · exact absurd (h1 ▸ h2 ▸ e1.2) (lt_asymm e2.2)
      · exact absurd (h1.trans h2.symm) (ne_of_lt e1.2)
    · intro s hs
      obtain ⟨_, hcard2⟩ := Finset.mem_powersetCard.1 hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩; simp only [Nat.add_sub_cancel]; ring
  exact Nat.mul_div_cancel' heven

private lemma card_Triple_three_mul (n : ℕ) :
    3 * Fintype.card (Triple n) = (n - 2) * Fintype.card (Edge n) := by
  -- Double count pairs (e, t) with e a boundary edge of t
  have h1 : ∑ t : Triple n, ∑ e : Edge n, (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) =
      3 * (Fintype.card (Triple n) : ℝ) := by
    have ht : ∀ t : Triple n,
        ∑ e : Edge n, (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) = 3 := by
      intro t
      have hsplit : ∀ e : Edge n,
          (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) =
          (if e = triE0 t then 1 else 0) + (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0) := by
        intro e
        by_cases h0 : e = triE0 t
        · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
        · by_cases h1 : e = triE1 t
          · subst h1; simp [h0, triE1_ne_triE2 t]
          · by_cases h2 : e = triE2 t
            · subst h2; simp [h0, h1]
            · simp [h0, h1, h2]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      norm_num
    simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have h2 : ∑ e : Edge n, ∑ t : Triple n, (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) =
      ((n : ℝ) - 2) * (Fintype.card (Edge n) : ℝ) := by
    have he : ∀ e : Edge n,
        ∑ t : Triple n, (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) = (n : ℝ) - 2 := by
      intro e
      have hterm : ∀ t : Triple n, (if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then (1 : ℝ) else 0) =
          Bmat n e t * Bmat n e t := by
        intro t; unfold Bmat
        by_cases h0 : e = triE0 t
        · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
        · by_cases h1 : e = triE1 t
          · subst h1; simp [h0, triE1_ne_triE2 t]
          · by_cases h2 : e = triE2 t
            · subst h2; simp [h0, h1]
            · simp [h0, h1, h2]
      simp_rw [hterm]
      exact Bmat_sq_diag e
    simp_rw [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_comm] at h1
  have heq : (3 : ℝ) * (Fintype.card (Triple n) : ℝ) = ((n : ℝ) - 2) * (Fintype.card (Edge n) : ℝ) :=
    h1.symm.trans h2
  by_cases hn2 : 2 ≤ n
  · have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub hn2
    rw [← hcast] at heq
    exact_mod_cast heq
  · have hE0 : Fintype.card (Edge n) = 0 ∨ n = 1 ∨ n = 0 := by omega
    have hT0 : Fintype.card (Triple n) = 0 := by
      rw [Fintype.card_eq_zero_iff]; exact ⟨fun t => by have := t.2.1; have := t.2.2; omega⟩
    rw [hT0]; simp; omega

/-- Rank `R = (n - 1) * (n - 2) / 2` of the complete triangle boundary. -/
def Rdim (n : ℕ) : ℕ := (n - 1) * (n - 2) / 2

private lemma two_mul_Rdim (n : ℕ) : 2 * Rdim n = (n - 1) * (n - 2) := by
  unfold Rdim
  have heven : 2 ∣ (n - 1) * (n - 2) := by
    rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (n - 2), by rw [hk]; ring⟩
    · have : n - 2 = 2 * k := by omega
      exact ⟨(n - 1) * k, by rw [this]; ring⟩
  exact Nat.mul_div_cancel' heven

private lemma Wmat_trace {n : ℕ} (hn : 3 ≤ n) : (Wmat n).trace = (Rdim n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have htr : (Bmat n * (Bmat n)ᵀ).trace = ((n : ℝ) - 2) * (Fintype.card (Edge n) : ℝ) := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Bmat_sq_diag, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  rw [Wmat, Matrix.trace_smul, smul_eq_mul, htr]
  have hE : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := card_Edge n
    have hcast : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; exact hcast
  have hR : (2 : ℝ) * (Rdim n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h := two_mul_Rdim n
    have hcast : (2 : ℝ) * (Rdim n : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at hcast; exact hcast
  field_simp [hn0]
  nlinarith

private lemma three_card_Triple_eq_n_R {n : ℕ} (hn : 3 ≤ n) :
    3 * (Fintype.card (Triple n) : ℝ) = (n : ℝ) * (Rdim n : ℝ) := by
  have h1 : (3 : ℝ) * (Fintype.card (Triple n) : ℝ) = ((n : ℝ) - 2) * (Fintype.card (Edge n) : ℝ) := by
    have h := card_Triple_three_mul n
    have hcast : (3 : ℝ) * (Fintype.card (Triple n) : ℝ) = ((n - 2 : ℕ) : ℝ) * (Fintype.card (Edge n) : ℝ) := by
      exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat] at hcast; exact hcast
  have hE : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have h := card_Edge n
    have hcast : (2 : ℝ) * (Fintype.card (Edge n) : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hcast; exact hcast
  have hR : (2 : ℝ) * (Rdim n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have h := two_mul_Rdim n
    have hcast : (2 : ℝ) * (Rdim n : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at hcast; exact hcast
  nlinarith

/-! ## Section 2: Second-Moment Inequality via `K = 6I + Babsᵀ Babs` -/

/-- Exact kernel `K_{ts} = ⟨b_t, b_s⟩² = (6I + Babsᵀ Babs)_{ts}`. -/
private lemma kernel_eq_six_add_Babs (n : ℕ) (t s : Triple n) :
    (∑ e : Edge n, Bmat n e t * Bmat n e s) ^ 2 =
      (if t = s then 6 else 0) + ∑ e : Edge n, Babs n e t * Babs n e s := by
  have hB : ∀ e : Edge n, Babs n e t = if e = triE0 t ∨ e = triE1 t ∨ e = triE2 t then 1 else 0 := by
    intro e; unfold Babs
    by_cases h0 : e = triE0 t
    · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
    · by_cases h1 : e = triE1 t
      · subst h1; simp [h0, triE1_ne_triE2 t]
      · by_cases h2 : e = triE2 t
        · subst h2; simp [h0, h1]
        · simp [h0, h1, h2]
  by_cases hts : t = s
  · subst hts
    rw [if_pos rfl]
    have hsum1 : ∑ e : Edge n, Bmat n e t * Bmat n e t = 3 := by
      have ht : ∀ e : Edge n, Bmat n e t * Bmat n e t =
          (if e = triE0 t then 1 else 0) + (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0) := by
        intro e; unfold Bmat
        by_cases h0 : e = triE0 t
        · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
        · by_cases h1 : e = triE1 t
          · subst h1; simp [h0, triE1_ne_triE2 t]
          · by_cases h2 : e = triE2 t
            · subst h2; simp [h0, h1]
            · simp [h0, h1, h2]
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
    have hsum2 : ∑ e : Edge n, Babs n e t * Babs n e t = 3 := by
      have ht : ∀ e : Edge n, Babs n e t * Babs n e t =
          (if e = triE0 t then 1 else 0) + (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0) := by
        intro e; unfold Babs
        by_cases h0 : e = triE0 t
        · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
        · by_cases h1 : e = triE1 t
          · subst h1; simp [h0, triE1_ne_triE2 t]
          · by_cases h2 : e = triE2 t
            · subst h2; simp [h0, h1]
            · simp [h0, h1, h2]
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
    rw [hsum1, hsum2]; norm_num
  · rw [if_neg hts, zero_add]
    -- Two distinct triples share AT MOST ONE edge!
    have huniq_edge : ∀ e1 e2 : Edge n,
        (e1 = triE0 t ∨ e1 = triE1 t ∨ e1 = triE2 t) →
        (e1 = triE0 s ∨ e1 = triE1 s ∨ e1 = triE2 s) →
        (e2 = triE0 t ∨ e2 = triE1 t ∨ e2 = triE2 t) →
        (e2 = triE0 s ∨ e2 = triE1 s ∨ e2 = triE2 s) → e1 = e2 := by
      intro e1 e2 h1t h1s h2t h2s
      by_contra hne
      -- Two distinct edges of a triple determine all 3 vertices of that triple, forcing t = s!
      have mem_of_edge : ∀ (u : Triple n) (e : Edge n),
          (e = triE0 u ∨ e = triE1 u ∨ e = triE2 u) →
          e.1.1 ∈ ({u.1.1, u.1.2.1, u.1.2.2} : Finset (Fin n)) ∧
          e.1.2 ∈ ({u.1.1, u.1.2.1, u.1.2.2} : Finset (Fin n)) := by
        intro u e he; rcases he with rfl | rfl | rfl <;> simp [triE0, triE1, triE2]
      have hsub : ({e1.1.1, e1.1.2, e2.1.1, e2.1.2} : Finset (Fin n)) ⊆ {t.1.1, t.1.2.1, t.1.2.2} := by
        have a1 := mem_of_edge t e1 h1t; have a2 := mem_of_edge t e2 h2t
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl; exact a1.1; exact a1.2; exact a2.1; exact a2.2
      have hsub_s : ({e1.1.1, e1.1.2, e2.1.1, e2.1.2} : Finset (Fin n)) ⊆ {s.1.1, s.1.2.1, s.1.2.2} := by
        have a1 := mem_of_edge s e1 h1s; have a2 := mem_of_edge s e2 h2s
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl; exact a1.1; exact a1.2; exact a2.1; exact a2.2
      have hcard_ge3 : 3 ≤ ({e1.1.1, e1.1.2, e2.1.1, e2.1.2} : Finset (Fin n)).card := by
        have hnot : ¬(e2.1.1 ∈ ({e1.1.1, e1.1.2} : Finset (Fin n)) ∧ e2.1.2 ∈ ({e1.1.1, e1.1.2} : Finset (Fin n))) := by
          rintro ⟨m1, m2⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
          apply hne; apply Subtype.ext
          rcases m1 with h1 | h1 <;> rcases m2 with h2 | h2
          · exact absurd (h1.trans h2.symm) (ne_of_lt e2.2)
          · exact Prod.ext h1.symm h2.symm
          · exact absurd (h1 ▸ h2 ▸ e2.2) (lt_asymm e1.2)
          · exact absurd (h1.trans h2.symm) (ne_of_lt e2.2)
        have hpair : ({e1.1.1, e1.1.2} : Finset (Fin n)).card = 2 := Finset.card_pair (ne_of_lt e1.2)
        by_cases m1 : e2.1.1 ∈ ({e1.1.1, e1.1.2} : Finset (Fin n))
        · have m2 : e2.1.2 ∉ ({e1.1.1, e1.1.2} : Finset (Fin n)) := fun h => hnot ⟨m1, h⟩
          have hsub3 : insert e2.1.2 {e1.1.1, e1.1.2} ⊆ ({e1.1.1, e1.1.2, e2.1.1, e2.1.2} : Finset (Fin n)) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl
            · right; right; right; rfl
            · left; rfl
            · right; left; rfl
          calc 3 = (insert e2.1.2 ({e1.1.1, e1.1.2} : Finset (Fin n))).card := by
                rw [Finset.card_insert_of_notMem m2, hpair]
            _ ≤ _ := Finset.card_le_card hsub3
        · have hsub3 : insert e2.1.1 {e1.1.1, e1.1.2} ⊆ ({e1.1.1, e1.1.2, e2.1.1, e2.1.2} : Finset (Fin n)) := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl | rfl
            · right; right; left; rfl
            · left; rfl
            · right; left; rfl
          calc 3 = (insert e2.1.1 ({e1.1.1, e1.1.2} : Finset (Fin n))).card := by
                rw [Finset.card_insert_of_notMem m1, hpair]
            _ ≤ _ := Finset.card_le_card hsub3
      have hcard_t : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt t.2.1, ne_of_lt (lt_trans t.2.1 t.2.2)]),
            Finset.card_pair (ne_of_lt t.2.2)]
      have hcard_s : ({s.1.1, s.1.2.1, s.1.2.2} : Finset (Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [ne_of_lt s.2.1, ne_of_lt (lt_trans s.2.1 s.2.2)]),
            Finset.card_pair (ne_of_lt s.2.2)]
      have heq_ts : ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) = {s.1.1, s.1.2.1, s.1.2.2} := by
        have h1 := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h2 := Finset.eq_of_subset_of_card_le hsub_s (by omega)
        exact h1.symm.trans h2
      apply hts; apply Subtype.ext
      have hmin : t.1.1 = s.1.1 := by
        have ht_in : t.1.1 ∈ ({s.1.1, s.1.2.1, s.1.2.2} : Finset (Fin n)) := heq_ts ▸ by simp
        have hs_in : s.1.1 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := heq_ts.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in hs_in
        have hle1 : s.1.1 ≤ t.1.1 := by
          rcases ht_in with h | h | h
          · exact le_of_eq h.symm
          · exact le_of_lt (h ▸ s.2.1)
          · exact le_of_lt (h ▸ lt_trans s.2.1 s.2.2)
        have hle2 : t.1.1 ≤ s.1.1 := by
          rcases hs_in with h | h | h
          · exact le_of_eq h.symm
          · exact le_of_lt (h ▸ t.2.1)
          · exact le_of_lt (h ▸ lt_trans t.2.1 t.2.2)
        exact le_antisymm hle2 hle1
      have hmax : t.1.2.2 = s.1.2.2 := by
        have ht_in : t.1.2.2 ∈ ({s.1.1, s.1.2.1, s.1.2.2} : Finset (Fin n)) := heq_ts ▸ by simp
        have hs_in : s.1.2.2 ∈ ({t.1.1, t.1.2.1, t.1.2.2} : Finset (Fin n)) := heq_ts.symm ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in hs_in
        have hle1 : t.1.2.2 ≤ s.1.2.2 := by
          rcases ht_in with h | h | h
          · exact le_of_lt (h ▸ lt_trans s.2.1 s.2.2)
          · exact le_of_lt (h ▸ s.2.2)
          · exact le_of_eq h
        have hle2 : s.1.2.2 ≤ t.1.2.2 := by
          rcases hs_in with h | h | h
          · exact le_of_lt (h ▸ lt_trans t.2.1 t.2.2)
          · exact le_of_lt (h ▸ t.2.2)
          · exact le_of_eq h
        exact le_antisymm hle1 hle2
      have hmid : t.1.2.1 = s.1.2.1 := by
        have ht_in : t.1.2.1 ∈ ({s.1.1, s.1.2.1, s.1.2.2} : Finset (Fin n)) := heq_ts ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht_in
        rcases ht_in with h | h | h
        · exact absurd (h.trans hmin.symm) (ne_of_gt t.2.1)
        · exact h
        · exact absurd (h.trans hmax.symm) (ne_of_lt t.2.2)
      exact Prod.ext hmin (Prod.ext hmid hmax)
    by_cases hex : ∃ e0 : Edge n, (e0 = triE0 t ∨ e0 = triE1 t ∨ e0 = triE2 t) ∧
        (e0 = triE0 s ∨ e0 = triE1 s ∨ e0 = triE2 s)
    · obtain ⟨e0, h0t, h0s⟩ := hex
      have h1 : ∀ e : Edge n, Bmat n e t * Bmat n e s = if e = e0 then Bmat n e0 t * Bmat n e0 s else 0 := by
        intro e; by_cases he : e = e0
        · subst he; simp
        · rw [if_neg he]; by_contra hne
          have ht : e = triE0 t ∨ e = triE1 t ∨ e = triE2 t := by
            by_contra hc; push Not at hc; apply hne; simp [Bmat, hc.1, hc.2.1, hc.2.2]
          have hs : e = triE0 s ∨ e = triE1 s ∨ e = triE2 s := by
            by_contra hc; push Not at hc; apply hne; simp [Bmat, hc.1, hc.2.1, hc.2.2]
          exact he (huniq_edge e e0 ht hs h0t h0s)
      have h2 : ∀ e : Edge n, Babs n e t * Babs n e s = if e = e0 then 1 else 0 := by
        intro e; rw [hB e]
        by_cases he : e = e0
        · subst he; simp [h0t]
          unfold Babs
          rcases h0s with rfl | rfl | rfl
          · simp [triE0_ne_triE1 s, triE0_ne_triE2 s]
          · simp [(triE0_ne_triE1 s).symm, triE1_ne_triE2 s]
          · simp [(triE0_ne_triE2 s).symm, (triE1_ne_triE2 s).symm]
        · rw [if_neg he]
          by_cases ht : e = triE0 t ∨ e = triE1 t ∨ e = triE2 t
          · simp only [ht, ite_true, one_mul]
            have hns : ¬(e = triE0 s ∨ e = triE1 s ∨ e = triE2 s) := fun hs => he (huniq_edge e e0 ht hs h0t h0s)
            push Not at hns; simp [Babs, hns.1, hns.2.1, hns.2.2]
          · simp [ht]
      rw [Finset.sum_congr rfl fun e _ => h1 e, Finset.sum_congr rfl fun e _ => h2 e]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hpm : ∀ (u : Triple n), (e0 = triE0 u ∨ e0 = triE1 u ∨ e0 = triE2 u) →
          Bmat n e0 u * Bmat n e0 u = 1 := by
        intro u hu; unfold Bmat; rcases hu with rfl | rfl | rfl
        · simp [triE0_ne_triE1 u, triE0_ne_triE2 u]
        · simp [(triE0_ne_triE1 u).symm, triE1_ne_triE2 u]
        · simp [(triE0_ne_triE2 u).symm, (triE1_ne_triE2 u).symm]
      calc (Bmat n e0 t * Bmat n e0 s) ^ 2
          = (Bmat n e0 t * Bmat n e0 t) * (Bmat n e0 s * Bmat n e0 s) := by ring
        _ = 1 * 1 := by rw [hpm t h0t, hpm s h0s]
        _ = 1 := by ring
    · push Not at hex
      have h1 : ∀ e : Edge n, Bmat n e t * Bmat n e s = 0 := by
        intro e; by_contra hne
        have ht : e = triE0 t ∨ e = triE1 t ∨ e = triE2 t := by
          by_contra hc; push Not at hc; apply hne; simp [Bmat, hc.1, hc.2.1, hc.2.2]
        have hs : e = triE0 s ∨ e = triE1 s ∨ e = triE2 s := by
          by_contra hc; push Not at hc; apply hne; simp [Bmat, hc.1, hc.2.1, hc.2.2]
        have hns := hex e ht
        rcases hs with h | h | h
        · exact hns.1 h
        · exact hns.2.1 h
        · exact hns.2.2 h
      have h2 : ∀ e : Edge n, Babs n e t * Babs n e s = 0 := by
        intro e; rw [hB e]
        by_cases ht : e = triE0 t ∨ e = triE1 t ∨ e = triE2 t
        · have hns := hex e ht; simp [Babs, hns.1, hns.2.1, hns.2.2]
        · simp [ht]
      simp [h1, h2]

/-- `Babs * Babsᵀ = (n - 4) • I + Dabsᵀ * Dabs` (for `n ≥ 3`). -/
private lemma Babs_mul_BabsT (n : ℕ) :
    Babs n * (Babs n)ᵀ = ((n : ℝ) - 4) • (1 : Matrix (Edge n) (Edge n) ℝ) + (Dabs n)ᵀ * Dabs n := by
  ext e1 e2
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  have hDabs : ∑ v : Fin n, Dabs n v e1 * Dabs n v e2 =
      (if e1.1.2 = e2.1.2 then 1 else 0) + (if e1.1.2 = e2.1.1 then 1 else 0) +
      (if e1.1.1 = e2.1.2 then 1 else 0) + (if e1.1.1 = e2.1.1 then 1 else 0) := by
    have hterm : ∀ v : Fin n, Dabs n v e1 * Dabs n v e2 =
        (if v = e1.1.2 then if v = e2.1.2 then 1 else 0 else 0) +
        (if v = e1.1.2 then if v = e2.1.1 then 1 else 0 else 0) +
        (if v = e1.1.1 then if v = e2.1.2 then 1 else 0 else 0) +
        (if v = e1.1.1 then if v = e2.1.1 then 1 else 0 else 0) := by
      intro v; unfold Dabs; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases heq : e1 = e2
  · subst heq
    rw [if_pos rfl, mul_one, hDabs, if_pos rfl, if_pos rfl, if_neg (ne_of_gt e1.2), if_neg (ne_of_lt e1.2)]
    have hB : ∑ t : Triple n, Babs n e1 t * Babs n e1 t = ∑ t : Triple n, Bmat n e1 t * Bmat n e1 t := by
      apply Finset.sum_congr rfl; intro t _
      unfold Babs Bmat
      by_cases h0 : e1 = triE0 t
      · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
      · by_cases h1 : e1 = triE1 t
        · subst h1; simp [h0, triE1_ne_triE2 t]
        · by_cases h2 : e1 = triE2 t
          · subst h2; simp [h0, h1]
          · simp [h0, h1, h2]
    rw [hB, Bmat_sq_diag e1]; ring
  · rw [if_neg heq, mul_zero, zero_add, hDabs]
    -- Use BBt_add_DtD to see how many triples contain both e1 and e2:
    -- Since Bmat e1 t * Bmat e2 t is ±1 on the unique common triple (if |e1∩e2|=1) and 0 otherwise,
    -- Babs e1 t * Babs e2 t is +1 on that same unique triple!
    have hBBt := congrFun (congrFun (BBt_add_DtD n) e1) e2
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, if_neg heq, smul_eq_mul, mul_zero] at hBBt
    have hDtD : ∑ v : Fin n, Dmat n v e1 * Dmat n v e2 =
        (if e1.1.2 = e2.1.2 then 1 else 0) - (if e1.1.2 = e2.1.1 then 1 else 0) -
        (if e1.1.1 = e2.1.2 then 1 else 0) + (if e1.1.1 = e2.1.1 then 1 else 0) := by
      have hterm : ∀ v : Fin n, Dmat n v e1 * Dmat n v e2 =
          (if v = e1.1.2 then if v = e2.1.2 then 1 else 0 else 0) -
          (if v = e1.1.2 then if v = e2.1.1 then 1 else 0 else 0) -
          (if v = e1.1.1 then if v = e2.1.2 then 1 else 0 else 0) +
          (if v = e1.1.1 then if v = e2.1.1 then 1 else 0 else 0) := by
        intro v; unfold Dmat; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    have hsign : ∀ t : Triple n, Babs n e1 t * Babs n e2 t =
        if e1.1.1 = e2.1.1 ∨ e1.1.2 = e2.1.2 then -(Bmat n e1 t * Bmat n e2 t)
        else Bmat n e1 t * Bmat n e2 t := by
      intro t
      by_cases h1t : e1 = triE0 t ∨ e1 = triE1 t ∨ e1 = triE2 t
      · by_cases h2t : e2 = triE0 t ∨ e2 = triE1 t ∨ e2 = triE2 t
        · rcases h1t with rfl | rfl | rfl <;> rcases h2t with rfl | rfl | rfl
          · exact absurd rfl heq
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01, h02, h01.symm, h12]; dsimp [triE0, triE1]; norm_num
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01, h02, h02.symm, h12.symm]; dsimp [triE0, triE2]
            simp [ne_of_gt t.2.1, ne_of_gt t.2.2]
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01, h02, h01.symm, h12]; dsimp [triE0, triE1]; norm_num
          · exact absurd rfl heq
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01.symm, h12, h02.symm, h12.symm]; dsimp [triE1, triE2]; norm_num
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01, h02, h02.symm, h12.symm]; dsimp [triE0, triE2]
            simp [ne_of_lt t.2.1, ne_of_lt t.2.2]
          · have h01 := triE0_ne_triE1 t; have h02 := triE0_ne_triE2 t; have h12 := triE1_ne_triE2 t
            simp [Babs, Bmat, h01.symm, h12, h02.symm, h12.symm]; dsimp [triE1, triE2]; norm_num
          · exact absurd rfl heq
        · push Not at h2t; simp [Babs, Bmat, h2t.1, h2t.2.1, h2t.2.2]
      · push Not at h1t; simp [Babs, Bmat, h1t.1, h1t.2.1, h1t.2.2]
    simp_rw [hsign]
    by_cases hsame : e1.1.1 = e2.1.1 ∨ e1.1.2 = e2.1.2
    · simp only [hsame, ite_true, Finset.sum_neg_distrib]
      have h12 : e1.1.1 ≠ e2.1.2 := by
        rcases hsame with h11 | h22
        · intro h; exact ne_of_lt e2.2 (h11.symm.trans h)
        · intro h; exact ne_of_lt e1.2 (h.trans h22.symm)
      have h21 : e1.1.2 ≠ e2.1.1 := by
        rcases hsame with h11 | h22
        · intro h; exact ne_of_gt e1.2 (h.trans h11.symm)
        · intro h; exact ne_of_gt e2.2 (h22.symm.trans h)
      rw [hDtD, if_neg h21, if_neg h12] at hBBt
      rw [if_neg h21, if_neg h12]
      linarith
    · simp only [hsame, ite_false]
      push Not at hsame
      rw [hDtD, if_neg hsame.2, if_neg hsame.1] at hBBt
      rw [if_neg hsame.2, if_neg hsame.1]
      linarith

/-- `Dabs * Dabsᵀ = (n - 2) • I + J` on `Fin n`. -/
private lemma Dabs_mul_DabsT (n : ℕ) :
    Dabs n * (Dabs n)ᵀ = ((n : ℝ) - 2) • (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun _ _ => (1 : ℝ)) := by
  ext u v
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    rw [if_pos rfl, mul_one]
    have hterm : ∀ e : Edge n, Dabs n u e * Dabs n u e = if u = e.1.1 ∨ u = e.1.2 then 1 else 0 := by
      intro e; unfold Dabs
      by_cases h1 : u = e.1.2
      · subst h1; simp [ne_of_gt e.2]
      · by_cases h2 : u = e.1.1
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter (fun e : Edge n => u = e.1.1 ∨ u = e.1.2)).card = (Finset.univ.erase u).card := by
      refine Finset.card_bij (fun e _ => if u = e.1.1 then e.1.2 else e.1.1) ?_ ?_ ?_
      · intro e he; have h := (Finset.mem_filter.1 he).2
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        by_cases h1 : u = e.1.1
        · rw [if_pos h1]; exact ne_of_gt (h1 ▸ e.2)
        · rw [if_neg h1]; exact Ne.symm h1
      · intro e1 h1 e2 h2 heq
        have m1 := (Finset.mem_filter.1 h1).2; have m2 := (Finset.mem_filter.1 h2).2
        apply Subtype.ext
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
        · rw [if_pos m1, if_pos m2] at heq; exact Prod.ext (m1.symm.trans m2) heq
        · rw [if_pos m1, if_neg (fun h => ne_of_lt e2.2 (h.symm.trans m2))] at heq
          exact absurd (heq ▸ (m1 ▸ e1.2)) (lt_asymm (m2 ▸ e2.2))
        · rw [if_neg (fun h => ne_of_lt e1.2 (h.symm.trans m1)), if_pos m2] at heq
          exact absurd (heq ▸ (m1 ▸ e1.2)) (lt_asymm (m2 ▸ e2.2))
        · rw [if_neg (fun h => ne_of_lt e1.2 (h.symm.trans m1)),
              if_neg (fun h => ne_of_lt e2.2 (h.symm.trans m2))] at heq
          exact Prod.ext heq (m1.symm.trans m2)
      · intro w hw
        have hwu : w ≠ u := (Finset.mem_erase.1 hw).1
        rcases lt_or_gt_of_ne hwu with hlt | hgt
        · refine ⟨⟨(w, u), hlt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr rfl⟩, ?_⟩
          simp [ne_of_gt hlt]
        · refine ⟨⟨(u, w), hgt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl rfl⟩, ?_⟩
          simp
    rw [hcard]
    have h1 : (Finset.univ.erase u).card + 1 = n := by
      simpa [Fintype.card_fin] using Finset.card_erase_add_one (Finset.mem_univ u)
    have hcast : ((Finset.univ.erase u).card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
    linarith
  · rw [if_neg huv, mul_zero, zero_add]
    rcases lt_or_gt_of_ne huv with hlt | hgt
    · let e0 : Edge n := ⟨(u, v), hlt⟩
      have hterm : ∀ e : Edge n, Dabs n u e * Dabs n v e = if e = e0 then 1 else 0 := by
        intro e; unfold Dabs
        by_cases he : e = e0
        · subst he; simp [e0, ne_of_lt hlt, ne_of_gt hlt]
        · rw [if_neg he]
          by_cases h1 : u = e.1.2
          · by_cases h2 : v = e.1.1
            · exfalso; exact lt_asymm hlt (h2 ▸ h1 ▸ e.2)
            · have hv2 : v ≠ e.1.2 := fun h => huv (h1.trans h.symm)
              simp [h1, h2, hv2]
          · by_cases h2 : u = e.1.1
            · have hv2 : v ≠ e.1.2 := fun h => he (Subtype.ext (Prod.ext h2.symm h.symm))
              have hv1 : v ≠ e.1.1 := fun h => huv (h2.trans h.symm)
              simp [h2, hv2, hv1]
            · simp [h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · let e0 : Edge n := ⟨(v, u), hgt⟩
      have hterm : ∀ e : Edge n, Dabs n u e * Dabs n v e = if e = e0 then 1 else 0 := by
        intro e; unfold Dabs
        by_cases he : e = e0
        · subst he; simp [e0, ne_of_lt hgt, ne_of_gt hgt]
        · rw [if_neg he]
          by_cases h1 : u = e.1.2
          · have hv1 : v ≠ e.1.1 := fun h => he (Subtype.ext (Prod.ext h.symm h1.symm))
            have hv2 : v ≠ e.1.2 := fun h => huv (h1.trans h.symm)
            simp [h1, hv1, hv2]
          · by_cases h2 : u = e.1.1
            · by_cases h3 : v = e.1.2
              · exfalso; exact lt_asymm hgt (h2 ▸ h3 ▸ e.2)
              · have hv1 : v ≠ e.1.1 := fun h => huv (h2.trans h.symm)
                simp [h2, h3, hv1]
            · simp [h1, h2]
      simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Centered Kernel Bound (3):** For any `y : Triple n → ℝ` with `∑ t, y t = 0`,
    `yᵀ K y ≤ 2 * n * (y ⬝ᵥ y)`. -/
private lemma kernel_centered_bound {n : ℕ} (hn : 3 ≤ n) (y : Triple n → ℝ)
    (hsum : ∑ t : Triple n, y t = 0) :
    ∑ t : Triple n, ∑ s : Triple n, y t * ((∑ e : Edge n, Bmat n e t * Bmat n e s) ^ 2) * y s ≤
      2 * (n : ℝ) * (y ⬝ᵥ y) := by
  let z : Edge n → ℝ := Babs n *ᵥ y
  let w : Fin n → ℝ := Dabs n *ᵥ z
  -- Step 1: yᵀ K y = 6 * (y ⬝ᵥ y) + (z ⬝ᵥ z)
  have hK : ∑ t : Triple n, ∑ s : Triple n, y t * ((∑ e : Edge n, Bmat n e t * Bmat n e s) ^ 2) * y s =
      6 * (y ⬝ᵥ y) + (z ⬝ᵥ z) := by
    simp_rw [kernel_eq_six_add_Babs]
    have hsplit : ∀ t s : Triple n,
        y t * ((if t = s then (6 : ℝ) else 0) + ∑ e : Edge n, Babs n e t * Babs n e s) * y s =
        (if t = s then 6 * (y t * y s) else 0) + ∑ e : Edge n, (y t * Babs n e t) * (Babs n e s * y s) := by
      intro t s
      rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · split_ifs <;> ring
      · apply Finset.sum_congr rfl; intro e _; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    congr 1
    · rw [dotProduct, Finset.mul_sum]
    · simp only [z, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
      calc ∑ t : Triple n, ∑ s : Triple n, ∑ e : Edge n, (y t * Babs n e t) * (Babs n e s * y s)
          = ∑ t : Triple n, ∑ e : Edge n, ∑ s : Triple n, (y t * Babs n e t) * (Babs n e s * y s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e : Edge n, ∑ t : Triple n, ∑ s : Triple n, (y t * Babs n e t) * (Babs n e s * y s) :=
            Finset.sum_comm
        _ = ∑ e : Edge n, ∑ t : Triple n, ∑ s : Triple n, Babs n e t * y t * (Babs n e s * y s) := by
            apply Finset.sum_congr rfl; intro e _
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro s _; ring
        _ = ∑ e : Edge n, ∑ s : Triple n, ∑ t : Triple n, Babs n e t * y t * (Babs n e s * y s) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  -- Step 2: ∑ v, w v = 6 * ∑ t, y t = 0
  have hw_sum : ∑ v : Fin n, w v = 0 := by
    have hz_sum : ∑ e : Edge n, z e = 0 := by
      simp only [z, mulVec, dotProduct]
      rw [Finset.sum_comm]
      have hcol : ∀ t : Triple n, ∑ e : Edge n, Babs n e t * y t = 3 * y t := by
        intro t; rw [← Finset.sum_mul]
        have h3 : ∑ e : Edge n, Babs n e t = 3 := by
          unfold Babs
          simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          norm_num
        rw [h3]
      simp_rw [hcol, ← Finset.mul_sum, hsum, mul_zero]
    simp only [w, mulVec, dotProduct]
    rw [Finset.sum_comm]
    have hcol : ∀ e : Edge n, ∑ v : Fin n, Dabs n v e * z e = 2 * z e := by
      intro e; rw [← Finset.sum_mul]
      have h2 : ∑ v : Fin n, Dabs n v e = 2 := by
        unfold Dabs
        simp_rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num
      rw [h2]
    simp_rw [hcol, ← Finset.mul_sum, hz_sum, mul_zero]
  -- Step 3: w ⬝ᵥ w ≤ (n - 2) * (z ⬝ᵥ z) via Dabs * Dabsᵀ = (n - 2)I + J and Cauchy-Schwarz
  have hw_le : w ⬝ᵥ w ≤ ((n : ℝ) - 2) * (z ⬝ᵥ z) := by
    have hcs : (w ⬝ᵥ w) ^ 2 ≤ (z ⬝ᵥ z) * (((Dabs n)ᵀ *ᵥ w) ⬝ᵥ ((Dabs n)ᵀ *ᵥ w)) := by
      have h1 : w ⬝ᵥ w = z ⬝ᵥ ((Dabs n)ᵀ *ᵥ w) := by
        simp only [w, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [h1]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ z ((Dabs n)ᵀ *ᵥ w)
    have hquad : ((Dabs n)ᵀ *ᵥ w) ⬝ᵥ ((Dabs n)ᵀ *ᵥ w) = ((n : ℝ) - 2) * (w ⬝ᵥ w) := by
      have h1 : ((Dabs n)ᵀ *ᵥ w) ⬝ᵥ ((Dabs n)ᵀ *ᵥ w) = w ⬝ᵥ ((Dabs n * (Dabs n)ᵀ) *ᵥ w) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dotProduct_comm]
      rw [h1, Dabs_mul_DabsT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hJ : w ⬝ᵥ (Matrix.of (fun _ _ => (1 : ℝ)) *ᵥ w) = 0 := by
        simp only [dotProduct, mulVec, Matrix.of_apply, one_mul, hw_sum, mul_zero, Finset.sum_const_zero]
      rw [hJ, add_zero]
    rw [hquad] at hcs
    by_cases hw0 : w ⬝ᵥ w = 0
    · rw [hw0]
      have hz_nn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun e _ => mul_self_nonneg _
      have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact mul_nonneg hn2 hz_nn
    · have hw_pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => mul_self_nonneg _) (Ne.symm hw0)
      nlinarith
  -- Step 4: z ⬝ᵥ z ≤ (2n - 6) * (y ⬝ᵥ y) via Babs * Babsᵀ = (n - 4)I + Dabsᵀ Dabs and Cauchy-Schwarz
  have hz_le : z ⬝ᵥ z ≤ (2 * (n : ℝ) - 6) * (y ⬝ᵥ y) := by
    have hcs : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * (((Babs n)ᵀ *ᵥ z) ⬝ᵥ ((Babs n)ᵀ *ᵥ z)) := by
      have h1 : z ⬝ᵥ z = y ⬝ᵥ ((Babs n)ᵀ *ᵥ z) := by
        simp only [z, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [h1]
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y ((Babs n)ᵀ *ᵥ z)
    have hquad : ((Babs n)ᵀ *ᵥ z) ⬝ᵥ ((Babs n)ᵀ *ᵥ z) = ((n : ℝ) - 4) * (z ⬝ᵥ z) + (w ⬝ᵥ w) := by
      have h1 : ((Babs n)ᵀ *ᵥ z) ⬝ᵥ ((Babs n)ᵀ *ᵥ z) = z ⬝ᵥ ((Babs n * (Babs n)ᵀ) *ᵥ z) := by
        rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, dotProduct_comm]
      rw [h1, Babs_mul_BabsT, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      congr 1
      have hw_eq : z ⬝ᵥ (((Dabs n)ᵀ * Dabs n) *ᵥ z) = w ⬝ᵥ w := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      exact hw_eq
    rw [hquad] at hcs
    have hG_le : ((n : ℝ) - 4) * (z ⬝ᵥ z) + (w ⬝ᵥ w) ≤ (2 * (n : ℝ) - 6) * (z ⬝ᵥ z) := by linarith
    have hy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun t _ => mul_self_nonneg _
    have hcs2 : (z ⬝ᵥ z) ^ 2 ≤ (y ⬝ᵥ y) * ((2 * (n : ℝ) - 6) * (z ⬝ᵥ z)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hG_le hy_nn)
    by_cases hz0 : z ⬝ᵥ z = 0
    · rw [hz0]
      have hn3 : (0 : ℝ) ≤ 2 * (n : ℝ) - 6 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      exact mul_nonneg hn3 hy_nn
    · have hz_pos : 0 < z ⬝ᵥ z := lt_of_le_of_ne (Finset.sum_nonneg fun e _ => mul_self_nonneg _) (Ne.symm hz0)
      nlinarith
  rw [hK]; linarith

/-! ## Section 3: Projector Moment Bound & Quadratic Majorant -/

private lemma frobenius_sq_adjoint (n : ℕ) (y : Triple n → ℝ) :
    ∑ e1 : Edge n, ∑ e2 : Edge n,
        (∑ t : Triple n, y t * (Bmat n e1 t * Bmat n e2 t)) *
        (∑ s : Triple n, y s * (Bmat n e1 s * Bmat n e2 s)) =
      ∑ t : Triple n, ∑ s : Triple n, y t * ((∑ e : Edge n, Bmat n e t * Bmat n e s) ^ 2) * y s := by
  have h1 : ∀ e1 e2 : Edge n,
      (∑ t : Triple n, y t * (Bmat n e1 t * Bmat n e2 t)) *
      (∑ s : Triple n, y s * (Bmat n e1 s * Bmat n e2 s)) =
      ∑ t : Triple n, ∑ s : Triple n,
        y t * ((Bmat n e1 t * Bmat n e1 s) * (Bmat n e2 t * Bmat n e2 s)) * y s := by
    intro e1 e2
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro s _; ring
  simp_rw [h1]
  have hswap1 : ∀ e1 : Edge n,
      ∑ e2 : Edge n, ∑ t : Triple n, ∑ s : Triple n,
        y t * ((Bmat n e1 t * Bmat n e1 s) * (Bmat n e2 t * Bmat n e2 s)) * y s =
      ∑ t : Triple n, ∑ s : Triple n, ∑ e2 : Edge n,
        y t * ((Bmat n e1 t * Bmat n e1 s) * (Bmat n e2 t * Bmat n e2 s)) * y s := by
    intro e1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro s _
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma sum_prod_mul_sq_le {α β : Type*} [Fintype α] [Fintype β]
    (f g : α → β → ℝ) :
    (∑ a : α, ∑ b : β, f a b * g a b) ^ 2 ≤
      (∑ a : α, ∑ b : β, f a b * f a b) * (∑ a : α, ∑ b : β, g a b * g a b) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
    (fun p => f p.1 p.2) (fun p => g p.1 p.2)
  simpa only [Fintype.sum_prod_type, sq] using h

/-- **Projector Moment & Partial-Sum Bound (Equation 1):**
    For any symmetric idempotent `P` on `Edge n` with `W * P = P` and `tr(P) = k` (`1 ≤ k ≤ R`),
    `tr(P * L_F) - |F| ≤ n * k * (R + k) / (2 * R + k)`. -/
private lemma projector_bound {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n))
    (k : ℕ) (hk1 : 1 ≤ k) (_hkR : k ≤ Rdim n)
    (P : Matrix (Edge n) (Edge n) ℝ)
    (hPT : Pᵀ = P) (hP2 : P * P = P) (hWP : Wmat n * P = P) (hPtr : P.trace = (k : ℝ)) :
    (P * lapTri F).trace - (F.card : ℝ) ≤
      (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ)) / (2 * (Rdim n : ℝ) + (k : ℝ)) := by
  have hR_pos : (0 : ℝ) < (Rdim n : ℝ) := by
    have h2R := two_mul_Rdim n
    have : 2 ≤ (n - 1) * (n - 2) := by
      have h1 : 2 ≤ n - 1 := by omega
      have h2 : 1 ≤ n - 2 := by omega
      exact Nat.mul_le_mul h1 h2
    have : 1 ≤ Rdim n := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  let R : ℝ := (Rdim n : ℝ)
  -- Define x_t = b_tᵀ P b_t ≥ 0
  let x : Triple n → ℝ := fun t => ∑ e1 : Edge n, ∑ e2 : Edge n, Bmat n e1 t * P e1 e2 * Bmat n e2 t
  -- 1. x_t ≥ 0 for all t (since P = Pᵀ P)
  have hx_nn : ∀ t : Triple n, 0 ≤ x t := by
    intro t
    have hPsq : P = Pᵀ * P := by rw [hPT, hP2]
    have h1 : x t = ∑ e : Edge n, (∑ e1 : Edge n, P e e1 * Bmat n e1 t) ^ 2 := by
      have hterm : ∀ e1 e2 : Edge n, P e1 e2 = ∑ e : Edge n, P e e1 * P e e2 := by
        intro e1 e2
        have h := congrFun (congrFun hPsq e1) e2
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using h
      calc x t = ∑ e1 : Edge n, ∑ e2 : Edge n, ∑ e : Edge n, Bmat n e1 t * (P e e1 * P e e2) * Bmat n e2 t := by
            apply Finset.sum_congr rfl; intro e1 _
            apply Finset.sum_congr rfl; intro e2 _
            rw [hterm e1 e2, Finset.mul_sum, Finset.sum_mul]
        _ = ∑ e1 : Edge n, ∑ e : Edge n, ∑ e2 : Edge n, Bmat n e1 t * (P e e1 * P e e2) * Bmat n e2 t :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ e : Edge n, ∑ e1 : Edge n, ∑ e2 : Edge n, Bmat n e1 t * (P e e1 * P e e2) * Bmat n e2 t :=
            Finset.sum_comm
        _ = ∑ e : Edge n, (∑ e1 : Edge n, P e e1 * Bmat n e1 t) ^ 2 := by
            apply Finset.sum_congr rfl; intro e _
            rw [sq, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro e1 _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro e2 _; ring
    rw [h1]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  -- 2. tr(P * L_F) = ∑_{t ∈ F} x_t
  have htr_PL : (P * lapTri F).trace = ∑ t ∈ F, x t := by
    unfold Matrix.trace Matrix.diag
    calc ∑ e1 : Edge n, (P * lapTri F) e1 e1
        = ∑ e1 : Edge n, ∑ e2 : Edge n, ∑ t ∈ F, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) := by
          apply Finset.sum_congr rfl; intro e1 _
          rw [Matrix.mul_apply]; apply Finset.sum_congr rfl; intro e2 _
          rw [lapTri, Finset.mul_sum]
      _ = ∑ e1 : Edge n, ∑ t ∈ F, ∑ e2 : Edge n, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t ∈ F, ∑ e1 : Edge n, ∑ e2 : Edge n, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) :=
          Finset.sum_comm
      _ = ∑ t ∈ F, x t := by
          apply Finset.sum_congr rfl; intro t _; dsimp only [x]
          apply Finset.sum_congr rfl; intro e1 _
          apply Finset.sum_congr rfl; intro e2 _; ring
  -- 3. ∑_{t ∈ T} x_t = n * k
  have hx_sum : ∑ t : Triple n, x t = (n : ℝ) * (k : ℝ) := by
    have h1 : ∑ t : Triple n, x t = (P * (Bmat n * (Bmat n)ᵀ)).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      calc ∑ t : Triple n, x t
          = ∑ t : Triple n, ∑ e1 : Edge n, ∑ e2 : Edge n, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) := by
            apply Finset.sum_congr rfl; intro t _
            apply Finset.sum_congr rfl; intro e1 _
            apply Finset.sum_congr rfl; intro e2 _; ring
        _ = ∑ e1 : Edge n, ∑ t : Triple n, ∑ e2 : Edge n, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) :=
            Finset.sum_comm
        _ = ∑ e1 : Edge n, ∑ e2 : Edge n, ∑ t : Triple n, P e1 e2 * (Bmat n e2 t * Bmat n e1 t) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1]
    have hBBt : Bmat n * (Bmat n)ᵀ = (n : ℝ) • Wmat n := by
      simp only [Wmat, smul_smul, mul_one_div_cancel (ne_of_gt hn_pos), one_smul]
    have hPW : P * Wmat n = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    rw [hBBt, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPW, hPtr]
  -- 4. Centered operator Z = P - (k/R) * W, y = A Z = x - (3k/R) * 1
  let Z : Matrix (Edge n) (Edge n) ℝ := P - ((k : ℝ) / R) • Wmat n
  let y : Triple n → ℝ := fun t => x t - (3 * (k : ℝ) / R)
  have hy_sum : ∑ t : Triple n, y t = 0 := by
    simp only [y, Finset.sum_sub_distrib, hx_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h3N := three_card_Triple_eq_n_R hn
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    field_simp [hR0]
    nlinarith
  have hZ_norm : ∑ e1 : Edge n, ∑ e2 : Edge n, Z e1 e2 * Z e1 e2 = (k : ℝ) - (k : ℝ) ^ 2 / R := by
    have hZT : Zᵀ = Z := by simp [Z, hPT, Wmat_transpose]
    have htr : ∑ e1 : Edge n, ∑ e2 : Edge n, Z e1 e2 * Z e1 e2 = (Z * Z).trace := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      apply Finset.sum_congr rfl; intro e1 _
      apply Finset.sum_congr rfl; intro e2 _
      have := congrFun (congrFun hZT e2) e1
      simp only [Matrix.transpose_apply] at this
      rw [this]
    rw [htr]
    have hPW : P * Wmat n = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    have hZ2 : Z * Z = (1 - 2 * ((k : ℝ) / R)) • P + ((k : ℝ) / R) ^ 2 • Wmat n := by
      simp only [Z, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP2, hPW, hWP,
        Wmat_mul_Wmat hn]
      ext e1 e2; simp; ring
    rw [hZ2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
      hPtr, Wmat_trace hn]
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    field_simp [hR0]; ring
  -- 5. ⟨Z, A* y⟩ = y ⬝ᵥ y, where (A* y)_{e1,e2} = ∑ t, y t * B e1 t * B e2 t
  let Asy : Matrix (Edge n) (Edge n) ℝ := fun e1 e2 => ∑ t : Triple n, y t * (Bmat n e1 t * Bmat n e2 t)
  have hZ_Asy : ∑ e1 : Edge n, ∑ e2 : Edge n, Z e1 e2 * Asy e1 e2 = y ⬝ᵥ y := by
    have hZt : ∀ t : Triple n, ∑ e1 : Edge n, ∑ e2 : Edge n, Z e1 e2 * (Bmat n e1 t * Bmat n e2 t) = y t := by
      intro t
      have hWb : ∑ e1 : Edge n, ∑ e2 : Edge n, Wmat n e1 e2 * (Bmat n e1 t * Bmat n e2 t) = 3 := by
        have h1 : ∀ e2 : Edge n, ∑ e1 : Edge n, Wmat n e1 e2 * Bmat n e1 t = Bmat n e2 t := by
          intro e2
          have := congrFun (congrFun (Wmat_mul_Bmat hn) e2) t
          simp only [Matrix.mul_apply] at this
          rw [← this]
          apply Finset.sum_congr rfl; intro e1 _
          have hwt := congrFun (congrFun (Wmat_transpose n) e1) e2
          simp only [Matrix.transpose_apply] at hwt
          rw [hwt]
        calc ∑ e1 : Edge n, ∑ e2 : Edge n, Wmat n e1 e2 * (Bmat n e1 t * Bmat n e2 t)
            = ∑ e2 : Edge n, ∑ e1 : Edge n, (Wmat n e1 e2 * Bmat n e1 t) * Bmat n e2 t := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
              apply Finset.sum_congr rfl; intro e1 _; ring
          _ = ∑ e2 : Edge n, Bmat n e2 t * Bmat n e2 t := by
              apply Finset.sum_congr rfl; intro e2 _; rw [← Finset.sum_mul, h1 e2]
          _ = 3 := by
              have ht : ∀ e : Edge n, Bmat n e t * Bmat n e t =
                  (if e = triE0 t then 1 else 0) + (if e = triE1 t then 1 else 0) + (if e = triE2 t then 1 else 0) := by
                intro e; unfold Bmat
                by_cases h0 : e = triE0 t
                · subst h0; simp [triE0_ne_triE1 t, triE0_ne_triE2 t]
                · by_cases h1 : e = triE1 t
                  · subst h1; simp [h0, triE1_ne_triE2 t]
                  · by_cases h2 : e = triE2 t
                    · subst h2; simp [h0, h1]
                    · simp [h0, h1, h2]
              simp_rw [ht, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; norm_num
      have hPb : ∑ e1 : Edge n, ∑ e2 : Edge n, P e1 e2 * (Bmat n e1 t * Bmat n e2 t) = x t := by
        dsimp only [x]; apply Finset.sum_congr rfl; intro e1 _
        apply Finset.sum_congr rfl; intro e2 _; ring
      simp only [Z, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum, hPb, hWb, y]
      ring
    simp only [Asy, Finset.mul_sum]
    calc ∑ e1 : Edge n, ∑ e2 : Edge n, ∑ t : Triple n, Z e1 e2 * (y t * (Bmat n e1 t * Bmat n e2 t))
        = ∑ e1 : Edge n, ∑ t : Triple n, ∑ e2 : Edge n, Z e1 e2 * (y t * (Bmat n e1 t * Bmat n e2 t)) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ t : Triple n, ∑ e1 : Edge n, ∑ e2 : Edge n, y t * (Z e1 e2 * (Bmat n e1 t * Bmat n e2 t)) := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro t _
          apply Finset.sum_congr rfl; intro e1 _; apply Finset.sum_congr rfl; intro e2 _; ring
      _ = ∑ t : Triple n, y t * y t := by
          apply Finset.sum_congr rfl; intro t _
          have hpull : ∑ e1 : Edge n, ∑ e2 : Edge n, y t * (Z e1 e2 * (Bmat n e1 t * Bmat n e2 t)) =
              y t * ∑ e1 : Edge n, ∑ e2 : Edge n, Z e1 e2 * (Bmat n e1 t * Bmat n e2 t) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e1 _; rw [Finset.mul_sum]
          rw [hpull, hZt t]
  -- 6. ‖A* y‖_F^2 = yᵀ K y
  have hAsy_norm : ∑ e1 : Edge n, ∑ e2 : Edge n, Asy e1 e2 * Asy e1 e2 =
      ∑ t : Triple n, ∑ s : Triple n, y t * ((∑ e : Edge n, Bmat n e t * Bmat n e s) ^ 2) * y s :=
    frobenius_sq_adjoint n y
  -- 7. Cauchy-Schwarz on Edge n × Edge n + kernel_centered_bound -> y ⬝ᵥ y ≤ 2n (k - k²/R)
  have hy_norm_le : y ⬝ᵥ y ≤ 2 * (n : ℝ) * ((k : ℝ) - (k : ℝ) ^ 2 / R) := by
    have hcs : (y ⬝ᵥ y) ^ 2 ≤ ((k : ℝ) - (k : ℝ) ^ 2 / R) *
        (∑ e1 : Edge n, ∑ e2 : Edge n, Asy e1 e2 * Asy e1 e2) := by
      have h := sum_prod_mul_sq_le Z Asy
      rwa [hZ_Asy, hZ_norm] at h
    have hR2 : ∑ e1 : Edge n, ∑ e2 : Edge n, Asy e1 e2 * Asy e1 e2 ≤ 2 * (n : ℝ) * (y ⬝ᵥ y) := by
      rw [hAsy_norm]; exact kernel_centered_bound hn y hy_sum
    have hZ_nn : 0 ≤ (k : ℝ) - (k : ℝ) ^ 2 / R := by
      rw [← hZ_norm]; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hcs2 : (y ⬝ᵥ y) ^ 2 ≤ ((k : ℝ) - (k : ℝ) ^ 2 / R) * (2 * (n : ℝ) * (y ⬝ᵥ y)) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hR2 hZ_nn)
    by_cases hy0 : y ⬝ᵥ y = 0
    · rw [hy0]; exact mul_nonneg (by linarith) hZ_nn
    · have hy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne (Finset.sum_nonneg fun t _ => mul_self_nonneg _) (Ne.symm hy0)
      nlinarith
  -- 8. Second moment bound (5): ∑ t, x t ^ 2 ≤ n * k * (2 + k / R)
  let c : ℝ := 2 + (k : ℝ) / R
  have hc_gt2 : 2 < c := by
    dsimp only [c]
    have hdiv : (0 : ℝ) < (k : ℝ) / R := div_pos hk_pos hR_pos
    linarith
  have hx_sq_le : ∑ t : Triple n, x t ^ 2 ≤ (n : ℝ) * (k : ℝ) * c := by
    have hpyth : ∑ t : Triple n, x t ^ 2 = (y ⬝ᵥ y) + (Fintype.card (Triple n) : ℝ) * (3 * (k : ℝ) / R) ^ 2 := by
      have h1 : y ⬝ᵥ y = ∑ t : Triple n, (x t ^ 2 - 2 * (3 * (k : ℝ) / R) * x t + (3 * (k : ℝ) / R) ^ 2) := by
        unfold dotProduct; apply Finset.sum_congr rfl; intro t _; dsimp only [y]; ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have h3N := three_card_Triple_eq_n_R hn
      have hR0 : R ≠ 0 := ne_of_gt hR_pos
      field_simp [hR0]; nlinarith
    rw [hpyth]
    have h3N := three_card_Triple_eq_n_R hn
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    have hconst : (Fintype.card (Triple n) : ℝ) * (3 * (k : ℝ) / R) ^ 2 = 3 * (n : ℝ) * (k : ℝ) ^ 2 / R := by
      field_simp [hR0]; nlinarith
    rw [hconst]
    have htarget : 2 * (n : ℝ) * ((k : ℝ) - (k : ℝ) ^ 2 / R) + 3 * (n : ℝ) * (k : ℝ) ^ 2 / R =
        (n : ℝ) * (k : ℝ) * c := by
      dsimp only [c]; field_simp [hR0]; ring
    linarith
  -- 9. Scalar quadratic majorant h_c(u) = u^2 / c^2 + (1 - 2/c) * u
  let hc : ℝ → ℝ := fun u => u ^ 2 / c ^ 2 + (1 - 2 / c) * u
  have hge0 : ∀ t : Triple n, 0 ≤ hc (x t) := by
    intro t
    have h1 : 0 ≤ 1 - 2 / c := by
      have hc0 : 0 < c := by linarith
      rw [sub_nonneg, div_le_one hc0]; linarith
    dsimp only [hc]
    exact add_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg h1 (hx_nn t))
  have hge_sub : ∀ t : Triple n, x t - 1 ≤ hc (x t) := by
    intro t
    have hc0 : c ≠ 0 := by linarith
    have hdiff : hc (x t) - (x t - 1) = (x t - c) ^ 2 / c ^ 2 := by
      dsimp only [hc]; field_simp [hc0]; ring
    have hnn : 0 ≤ (x t - c) ^ 2 / c ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hsum_F : ∑ t ∈ F, (x t - 1) ≤ ∑ t : Triple n, hc (x t) := by
    calc ∑ t ∈ F, (x t - 1) ≤ ∑ t ∈ F, hc (x t) := Finset.sum_le_sum fun t _ => hge_sub t
      _ ≤ ∑ t : Triple n, hc (x t) := Finset.sum_le_univ_sum_of_nonneg hge0
  have hsum_hc : ∑ t : Triple n, hc (x t) ≤ (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
    have h1 : ∑ t : Triple n, hc (x t) =
        (∑ t : Triple n, x t ^ 2) / c ^ 2 + (1 - 2 / c) * (∑ t : Triple n, x t) := by
      simp only [hc, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [h1, hx_sum]
    have hc0 : 0 < c := by linarith
    have hdiv : (∑ t : Triple n, x t ^ 2) / c ^ 2 ≤ ((n : ℝ) * (k : ℝ) * c) / c ^ 2 :=
      div_le_div_of_nonneg_right hx_sq_le (sq_nonneg c)
    have hsimp : ((n : ℝ) * (k : ℝ) * c) / c ^ 2 + (1 - 2 / c) * ((n : ℝ) * (k : ℝ)) =
        (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
      field_simp [ne_of_gt hc0]; ring
    linarith
  have hmain : (P * lapTri F).trace - (F.card : ℝ) ≤ (n : ℝ) * (k : ℝ) * (1 - 1 / c) := by
    rw [htr_PL]
    have hF : ∑ t ∈ F, (x t - 1) = (∑ t ∈ F, x t) - (F.card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hident : (n : ℝ) * (k : ℝ) * (1 - 1 / c) = (n : ℝ) * (k : ℝ) * (R + (k : ℝ)) / (2 * R + (k : ℝ)) := by
    dsimp only [c]
    have hR0 : R ≠ 0 := ne_of_gt hR_pos
    have hden : 2 * R + (k : ℝ) ≠ 0 := by linarith
    have hc0 : 2 + (k : ℝ) / R ≠ 0 := by linarith
    field_simp [hR0, hden, hc0]; ring
  rwa [← hident]

/-! ## Section 4: Spectral Bridge (`S_k(L_F)`) & High-Index Theorems (`k ≥ n - 2`) -/

private lemma Wmat_mul_lapTri {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n)) :
    Wmat n * lapTri F = lapTri F := by
  ext e1 e2
  simp only [Matrix.mul_apply, lapTri, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro t _
  have hcol : ∑ e : Edge n, Wmat n e1 e * (Bmat n e t * Bmat n e2 t) =
      (∑ e : Edge n, Wmat n e1 e * Bmat n e t) * Bmat n e2 t := by
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro e _; ring
  rw [hcol]
  have hWB := congrFun (congrFun (Wmat_mul_Bmat hn) e1) t
  simp only [Matrix.mul_apply] at hWB
  rw [hWB]

/-- Spectral bridge: for ANY `k : ℕ`, there exists `r ≤ min k (Rdim n)` such that
    `S_k(L_F) = 0` (when `r = 0`) OR `S_k(L_F) - |F| ≤ n * r * (R + r) / (2 * R + r)`. -/
private lemma spectral_reduction {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n)) (k : ℕ) :
    ∃ r : ℕ, r ≤ k ∧ r ≤ Rdim n ∧
      (r = 0 ∧ sumTopEigs F k = 0 ∨
       1 ≤ r ∧ sumTopEigs F k - (F.card : ℝ) ≤
         (n : ℝ) * (r : ℝ) * ((Rdim n : ℝ) + (r : ℝ)) / (2 * (Rdim n : ℝ) + (r : ℝ))) := by
  let hL := lapTri_isHermitian F
  let M : ℕ := Fintype.card (Edge n)
  let eqvE : Fin M ≃ Edge n := Fintype.equivOfCardEq (Fintype.card_fin M)
  let ev : Fin M → (Edge n → ℝ) := fun i => ⇑(hL.eigenvectorBasis (eqvE i))
  have hev_eig : ∀ i : Fin M, lapTri F *ᵥ ev i = hL.eigenvalues₀ i • ev i := by
    intro i; unfold ev; rw [hL.mulVec_eigenvectorBasis]
    unfold Matrix.IsHermitian.eigenvalues; simp [eqvE]
  have hev_dot : ∀ i j : Fin M, ev i ⬝ᵥ ev j = if i = j then 1 else 0 := by
    intro i j
    have h := (hL.eigenvectorBasis).orthonormal
    rw [orthonormal_iff_ite] at h
    have := h (eqvE j) (eqvE i)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
    unfold ev; convert this using 1; simp [eq_comm]
  have heig_nn : ∀ i : Fin M, 0 ≤ hL.eigenvalues₀ i := by
    intro i
    have h := (lapTri_posSemidef F).eigenvalues_nonneg (eqvE i)
    unfold Matrix.IsHermitian.eigenvalues at h; simpa [eqvE] using h
  -- Active indices among Fin k: those with i.val < M and eigenvalues₀ i > 0
  let Act : Finset (Fin M) := Finset.univ.filter (fun i : Fin M => i.val < k ∧ 0 < hL.eigenvalues₀ i)
  let r : ℕ := Act.card
  have hr_le_k : r ≤ k := by
    calc r = Act.card := rfl
      _ ≤ (Finset.univ.filter (fun i : Fin M => i.val < k)).card :=
        Finset.card_le_card (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩)
      _ ≤ (Finset.range k).card := by
        refine le_of_eq_of_le ?_ (Finset.card_le_card (s := (Finset.univ.filter (fun i : Fin M => i.val < k)).image Fin.val)
          (t := Finset.range k) (fun x hx => by
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
            exact Finset.mem_range.2 (Finset.mem_filter.1 hi).2))
        exact (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ = k := Finset.card_range k
  -- Sum of top k eigenvalues equals ∑ i ∈ Act, eigenvalues₀ i
  have hsum_eq : sumTopEigs F k = ∑ i ∈ Act, hL.eigenvalues₀ i := by
    unfold sumTopEigs
    have h1 : ∑ i : Fin k, (if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), hL.eigenvalues₀ i := by
      have hfilt : ∑ i : Fin k, (if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < M),
            if h : i.val < M then hL.eigenvalues₀ ⟨i.val, h⟩ else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _
        by_cases h : i.val < M <;> simp [h]
      rw [hfilt]
      refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.1 hi).2⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, i.isLt⟩
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)
      · intro j hj
        have hjk : j.val < k := (Finset.mem_filter.1 hj).2
        exact ⟨⟨j.val, hjk⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩
      · intro i hi
        have him : i.val < M := (Finset.mem_filter.1 hi).2
        simp [him]
    rw [h1]
    symm
    refine Finset.sum_subset (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.1⟩) ?_
    intro i hi hnot
    have hik : i.val < k := (Finset.mem_filter.1 hi).2
    have hle0 : ¬(0 < hL.eigenvalues₀ i) := fun hpos =>
      hnot (Finset.mem_filter.2 ⟨Finset.mem_univ _, hik, hpos⟩)
    linarith [heig_nn i]
  -- Define projector P = ∑ i ∈ Act, ev i * (ev i)ᵀ
  let P : Matrix (Edge n) (Edge n) ℝ := fun e1 e2 => ∑ i ∈ Act, ev i e1 * ev i e2
  have hPT : Pᵀ = P := by
    ext e1 e2; rw [Matrix.transpose_apply]; dsimp only [P]
    apply Finset.sum_congr rfl; intro i _; ring
  have hP2 : P * P = P := by
    ext e1 e2
    rw [Matrix.mul_apply]; dsimp only [P]
    have hexp : ∀ e : Edge n,
        (∑ i ∈ Act, ev i e1 * ev i e) * (∑ j ∈ Act, ev j e * ev j e2) =
        ∑ i ∈ Act, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2) := by
      intro e; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    simp_rw [hexp]
    calc ∑ e : Edge n, ∑ i ∈ Act, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2)
        = ∑ i ∈ Act, ∑ j ∈ Act, (ev i ⬝ᵥ ev j) * (ev i e1 * ev j e2) := by
          rw [Finset.sum_comm]
          have hsw : ∀ i ∈ Act, ∑ e : Edge n, ∑ j ∈ Act, ev i e1 * ev i e * (ev j e * ev j e2) =
              ∑ j ∈ Act, ∑ e : Edge n, ev i e1 * ev i e * (ev j e * ev j e2) := fun _ _ => Finset.sum_comm
          rw [Finset.sum_congr rfl hsw]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          rw [dotProduct, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro e _; ring
      _ = ∑ i ∈ Act, ev i e1 * ev i e2 := by
          apply Finset.sum_congr rfl; intro i hi
          simp_rw [hev_dot, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, hi, ite_true]
  have hWP : Wmat n * P = P := by
    have hWev : ∀ i ∈ Act, Wmat n *ᵥ ev i = ev i := by
      intro i hi
      have hpos : 0 < hL.eigenvalues₀ i := (Finset.mem_filter.1 hi).2.2
      have h1 : hL.eigenvalues₀ i • (Wmat n *ᵥ ev i) = hL.eigenvalues₀ i • ev i := by
        rw [← Matrix.mulVec_smul, ← hev_eig i, Matrix.mulVec_mulVec, Wmat_mul_lapTri hn F, hev_eig i]
      exact smul_right_injective _ (ne_of_gt hpos) h1
    ext e1 e2
    rw [Matrix.mul_apply]; dsimp only [P]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i hi
    have h1 : ∑ e : Edge n, Wmat n e1 e * (ev i e * ev i e2) = (Wmat n *ᵥ ev i) e1 * ev i e2 := by
      simp only [mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro e _; ring
    rw [h1, hWev i hi]
  have hPtr : P.trace = (r : ℝ) := by
    unfold Matrix.trace Matrix.diag
    simp only [P]
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Act, ∑ e : Edge n, ev i e * ev i e = 1 := fun i _ => by
      simpa [dotProduct] using hev_dot i i
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- r ≤ Rdim n because (W - P) is symmetric idempotent, hence PSD, so tr(W - P) ≥ 0!
  have hr_le_R : r ≤ Rdim n := by
    have hPW : P * Wmat n = P := by
      have := congrArg Matrix.transpose hWP
      rwa [Matrix.transpose_mul, hPT, Wmat_transpose] at this
    have hWP_sq : (Wmat n - P) * (Wmat n - P) = Wmat n - P := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Wmat_mul_Wmat hn, hWP, hPW, hP2]
    have hWP_T : (Wmat n - P)ᵀ = Wmat n - P := by simp [Wmat_transpose, hPT]
    have htr_nn : 0 ≤ (Wmat n - P).trace := by
      rw [← hWP_sq]
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply]
      apply Finset.sum_nonneg; intro e1 _
      apply Finset.sum_nonneg; intro e2 _
      have := congrFun (congrFun hWP_T e2) e1
      simp only [Matrix.transpose_apply] at this
      rw [this]; exact mul_self_nonneg _
    rw [Matrix.trace_sub, Wmat_trace hn, hPtr] at htr_nn
    have : (r : ℝ) ≤ (Rdim n : ℝ) := by linarith
    exact_mod_cast this
  -- tr(P * lapTri F) = ∑ i ∈ Act, eigenvalues₀ i
  have htr_PL : (P * lapTri F).trace = ∑ i ∈ Act, hL.eigenvalues₀ i := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply]; dsimp only [P]
    simp only [Finset.sum_mul]
    have hsw : ∀ e1 : Edge n, ∑ e2 : Edge n, ∑ i ∈ Act, ev i e1 * ev i e2 * lapTri F e2 e1 =
        ∑ i ∈ Act, ∑ e2 : Edge n, ev i e1 * ev i e2 * lapTri F e2 e1 := fun _ => Finset.sum_comm
    simp_rw [hsw]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    have hsym : ∀ e1 e2 : Edge n, lapTri F e2 e1 = lapTri F e1 e2 := fun e1 e2 => by
      have := congrFun (congrFun (lapTri_isHermitian F) e1) e2
      simpa [Matrix.conjTranspose_apply] using this
    calc ∑ e1 : Edge n, ∑ e2 : Edge n, ev i e1 * ev i e2 * lapTri F e2 e1
        = ev i ⬝ᵥ (lapTri F *ᵥ ev i) := by
          simp only [dotProduct, mulVec, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro e1 _
          apply Finset.sum_congr rfl; intro e2 _; rw [hsym e1 e2]; ring
      _ = hL.eigenvalues₀ i := by
          rw [hev_eig i, dotProduct_smul, smul_eq_mul, hev_dot i i, if_pos rfl, mul_one]
  refine ⟨r, hr_le_k, hr_le_R, ?_⟩
  by_cases hr0 : r = 0
  · left
    have hAct_empty : Act = ∅ := Finset.card_eq_zero.1 hr0
    rw [hsum_eq, hAct_empty, Finset.sum_empty]
    exact ⟨hr0, rfl⟩
  · right
    have hr1 : 1 ≤ r := by omega
    refine ⟨hr1, ?_⟩
    rw [hsum_eq, ← htr_PL]
    exact projector_bound hn F r hr1 hr_le_R P hPT hP2 hWP hPtr

/-- Monotonicity of `k ↦ n * k * (R + k) / (2 * R + k)` on `0 ≤ r ≤ k`. -/
private lemma moment_rhs_mono {n R r k : ℝ} (hn : 0 ≤ n) (hR : 0 < R) (hr : 0 ≤ r) (hrk : r ≤ k) :
    n * r * (R + r) / (2 * R + r) ≤ n * k * (R + k) / (2 * R + k) := by
  have hd1 : 0 < 2 * R + r := by linarith
  have hd2 : 0 < 2 * R + k := by linarith
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : n * k * (R + k) * (2 * R + r) - n * r * (R + r) * (2 * R + k) =
      n * (k - r) * (2 * R ^ 2 + 2 * R * (k + r) + k * r) := by ring
  have hnn : 0 ≤ n * (k - r) * (2 * R ^ 2 + 2 * R * (k + r) + k * r) := by
    have hk : 0 ≤ k := by linarith
    have hkr : 0 ≤ k - r := by linarith
    have h2 : 0 ≤ 2 * R ^ 2 + 2 * R * (k + r) + k * r := by positivity
    positivity
  linarith

private lemma Rdim_pos {n : ℕ} (hn : 3 ≤ n) : (0 : ℝ) < (Rdim n : ℝ) := by
  have h2R := two_mul_Rdim n
  have h1 : 2 ≤ (n - 1) * (n - 2) := Nat.mul_le_mul (show 2 ≤ n - 1 by omega) (show 1 ≤ n - 2 by omega)
  have h2 : 1 ≤ Rdim n := by omega
  exact_mod_cast h2

private lemma two_mul_Rdim_real {n : ℕ} (hn : 3 ≤ n) :
    2 * (Rdim n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  have h := two_mul_Rdim n
  have hcast : (2 : ℝ) * (Rdim n : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_ofNat] at hcast
  exact hcast

/-- **Theorem 1 (Universal Moment Bound, Equation 1):**
    For all `n ≥ 3`, every triangle family `F` on `Fin n`, and every `1 ≤ k ≤ R = (n-1)(n-2)/2`,
      `S_k(L_F) - |F| ≤ n * k * (R + k) / (2 * R + k)`. -/
theorem lew_moment_bound {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n))
    (k : ℕ) (_hk1 : 1 ≤ k) (_hkR : k ≤ Rdim n) :
    sumTopEigs F k - (F.card : ℝ) ≤
      (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ)) / (2 * (Rdim n : ℝ) + (k : ℝ)) := by
  have hR_pos := Rdim_pos hn
  obtain ⟨r, hrk, _, hcase⟩ := spectral_reduction hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ)) / (2 * (Rdim n : ℝ) + (k : ℝ)) := by
      positivity
    linarith
  · exact le_trans hbd (moment_rhs_mono (by positivity) hR_pos (by positivity) (Nat.cast_le.2 hrk))

/-- Core algebraic comparison (Equation 6):
    for `n ≥ 3` and `k ≥ n - 2`, `n * k * (R + k) / (2 * R + k) ≤ k * (k - 1) / 2 + 2 * k`,
    with strict inequality when `k > n - 2`. -/
private lemma moment_le_lew_rhs {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : n - 2 ≤ k) :
    (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ)) / (2 * (Rdim n : ℝ) + (k : ℝ)) ≤
      (k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  have hden : 0 < 2 * (Rdim n : ℝ) + (k : ℝ) := by positivity
  rw [div_le_iff₀ hden]
  have hR := two_mul_Rdim_real hn
  have hfactor :
      2 * (((k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ)) * (2 * (Rdim n : ℝ) + (k : ℝ)) -
           (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ))) =
      (k : ℝ) * ((k : ℝ) - (n : ℝ) + 2) * ((k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
    have : (Rdim n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by linarith
    rw [this]; ring
  have hk_ge : (n : ℝ) - 2 ≤ (k : ℝ) := by
    have : ((n - 2 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn : 0 ≤ (k : ℝ) * ((k : ℝ) - (n : ℝ) + 2) * ((k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
    have h1 : 0 ≤ (k : ℝ) := by positivity
    have h2 : 0 ≤ (k : ℝ) - (n : ℝ) + 2 := by linarith
    have h3 : 0 ≤ (k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3) := by nlinarith
    positivity
  linarith

private lemma moment_lt_lew_rhs {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (hk : n - 2 < k) :
    (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ)) / (2 * (Rdim n : ℝ) + (k : ℝ)) <
      (k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  have hden : 0 < 2 * (Rdim n : ℝ) + (k : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  have hR := two_mul_Rdim_real hn
  have hfactor :
      2 * (((k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ)) * (2 * (Rdim n : ℝ) + (k : ℝ)) -
           (n : ℝ) * (k : ℝ) * ((Rdim n : ℝ) + (k : ℝ))) =
      (k : ℝ) * ((k : ℝ) - (n : ℝ) + 2) * ((k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
    have : (Rdim n : ℝ) = ((n : ℝ) - 1) * ((n : ℝ) - 2) / 2 := by linarith
    rw [this]; ring
  have hk_gt : (n : ℝ) - 2 < (k : ℝ) := by
    have : ((n - 2 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_ofNat] at this
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpos : 0 < (k : ℝ) * ((k : ℝ) - (n : ℝ) + 2) * ((k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3)) := by
    have h1 : 0 < (k : ℝ) := by linarith
    have h2 : 0 < (k : ℝ) - (n : ℝ) + 2 := by linarith
    have h3 : 0 < (k : ℝ) + ((n : ℝ) - 1) * ((n : ℝ) - 3) := by nlinarith
    positivity
  linarith

/-- **Theorem 2 (Lew's Conjecture 1.5 for Triangles at All High Indices `k ≥ n - 2`):**
    For every `n ≥ 3`, every triangle family `F` on `Fin n`, and every `k ≥ n - 2`,
      `S_k(L_F) ≤ |F| + k * (k - 1) / 2 + 2 * k`. -/
theorem lew_high_indices {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n))
    (k : ℕ) (hk : n - 2 ≤ k) :
    sumTopEigs F k ≤ (F.card : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  obtain ⟨r, hrk, _, hcase⟩ := spectral_reduction hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have : 1 ≤ k := by omega
      exact_mod_cast this
    nlinarith
  · have h1 := le_trans hbd (moment_rhs_mono (by positivity) hR_pos (by positivity) (Nat.cast_le.2 hrk))
    have h2 := moment_le_lew_rhs hn k hk
    linarith

/-- **Theorem 3 (Strict Inequality for All `k > n - 2`):**
    For every `n ≥ 3`, every triangle family `F` on `Fin n`, and every `k > n - 2`,
      `S_k(L_F) < |F| + k * (k - 1) / 2 + 2 * k`. -/
theorem lew_high_indices_strict {n : ℕ} (hn : 3 ≤ n) (F : Finset (Triple n))
    (k : ℕ) (hk : n - 2 < k) :
    sumTopEigs F k < (F.card : ℝ) + (k : ℝ) * ((k : ℝ) - 1) / 2 + 2 * (k : ℝ) := by
  have hR_pos := Rdim_pos hn
  obtain ⟨r, hrk, _, hcase⟩ := spectral_reduction hn F k
  rcases hcase with ⟨_, h0⟩ | ⟨_, hbd⟩
  · rw [h0]
    have h1 : (0 : ℝ) ≤ (F.card : ℝ) := by positivity
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by
      have : 2 ≤ k := by omega
      exact_mod_cast this
    nlinarith
  · have h1 := le_trans hbd (moment_rhs_mono (by positivity) hR_pos (by positivity) (Nat.cast_le.2 hrk))
    have h2 := moment_lt_lew_rhs hn k hk
    linarith

end LewHighIndices

/-! ## Gate 3: Axiom Audit -/
#print axioms LewHighIndices.lew_moment_bound
#print axioms LewHighIndices.lew_high_indices
#print axioms LewHighIndices.lew_high_indices_strict
