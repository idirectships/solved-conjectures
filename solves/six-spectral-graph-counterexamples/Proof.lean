import Mathlib

/-!
# Mathlib-Verified Refutations of Six Open Duhamel–Cazenave Conjectures

All invariants (`adjEig`, `lapEig`, `Matrix.rank`, `rad`, `dia`, `Real.log`) match
`SpectralLean/Invariants.lean` (arXiv:2611.03879v1) verbatim.

- **Bundle 1 (13-vertex Windmill Graph `W(7,2)`):**
  - `refute_1053896`: `¬ (∀ connected G (n ≥ 2), λ₂ ≤ λ₁ * log(diam))`
  - `refute_2637105`: `¬ (∀ connected G (n ≥ 2), λ₂ ≤ log(diam) * μ₂)`
- **Bundle 2 (Parametric `P₄`-Blowup `B_t = P₄(2t, t, t, 2t)`):**
  - `refute_767395` (`t =  17`, `n =  102`): `¬ (∀ connected G (n ≥ 2), λ₂ ≤ rank(A) ^ rad)`
  - `refute_767400` (`t =  65`, `n =  390`): `¬ (∀ connected G (n ≥ 2), λ₂ ≤ rank(A) ^ diam)`
  - `refute_767422` (`t =  82`, `n =  492`): `¬ (∀ connected G (n ≥ 2), λ₂ ≤ diam ^ rank(A))`
  - `refute_3580`   (`t = 257`, `n = 1542`): `¬ (∀ connected G (n ≥ 2), λ₂ ≤ rank(A) ^ rank(A))`
-/

namespace SpectralRefutations

open Matrix SimpleGraph

/-! ## Canonical Invariants (matching `SpectralLean/Invariants.lean`) -/

section Invariants

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem adj_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, SimpleGraph.adjMatrix_apply, G.adj_comm]

theorem lap_isHermitian : (G.lapMatrix ℝ).IsHermitian :=
  (G.posSemidef_lapMatrix ℝ).isHermitian

noncomputable def adjEig (i : Fin (Fintype.card (Fin n))) : ℝ :=
  (adj_isHermitian G).eigenvalues₀ i

noncomputable def lapEig (i : Fin (Fintype.card (Fin n))) : ℝ :=
  (lap_isHermitian G).eigenvalues₀ i

noncomputable def ecc (v : Fin n) : ℕ := Finset.univ.sup fun w => G.dist v w

noncomputable def rad : ℕ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then Finset.univ.inf' h (ecc G) else 0

noncomputable def dia : ℕ := Finset.univ.sup (ecc G)

end Invariants

/-! ## Courant–Fischer & Rayleigh Spectral Helpers -/

section SpectralHelpers

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

private lemma herm_T (hA : A.IsHermitian) : Aᵀ = A := by
  have : Aᴴ = A := hA
  rwa [conjTranspose_eq_transpose_of_trivial] at this

private noncomputable abbrev eqv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private lemma eigenvalues_eq (i : Fin n) : hA.eigenvalues i = hA.eigenvalues₀ ((eqv n).symm i) := rfl

private noncomputable def ev (k : Fin (Fintype.card (Fin n))) : Fin n → ℝ :=
  ⇑(hA.eigenvectorBasis (eqv n k))

private lemma ev_eig (k : Fin (Fintype.card (Fin n))) :
    A *ᵥ ev hA k = hA.eigenvalues₀ k • ev hA k := by
  unfold ev; rw [hA.mulVec_eigenvectorBasis, eigenvalues_eq]; simp

private lemma ev_dot (k l : Fin (Fintype.card (Fin n))) :
    ev hA k ⬝ᵥ ev hA l = if k = l then 1 else 0 := by
  have h := (hA.eigenvectorBasis).orthonormal
  rw [orthonormal_iff_ite] at h
  have := h (eqv n l) (eqv n k)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  unfold ev
  convert this using 1
  simp [eq_comm]

private lemma ev_self (k : Fin (Fintype.card (Fin n))) : ev hA k ⬝ᵥ ev hA k = 1 := by
  simp [ev_dot]

private lemma ev_orth {k l : Fin (Fintype.card (Fin n))} (h : k ≠ l) :
    ev hA k ⬝ᵥ ev hA l = 0 := by
  simp [ev_dot, h]

private lemma parseval (y z : Fin n → ℝ) :
    ∑ i, (y ⬝ᵥ ⇑(hA.eigenvectorBasis i)) * (⇑(hA.eigenvectorBasis i) ⬝ᵥ z) = y ⬝ᵥ z := by
  have := (hA.eigenvectorBasis).sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 z)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at this
  simpa [dotProduct_comm] using this

private lemma rayleigh_second (h : 1 < n) (z : Fin n → ℝ)
    (hz : z ⬝ᵥ ev hA ⟨0, by simp; omega⟩ = 0) :
    z ⬝ᵥ (A *ᵥ z) ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ * (z ⬝ᵥ z) := by
  rw [← parseval hA z (A *ᵥ z), ← parseval hA z z, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have e : ⇑(hA.eigenvectorBasis i) ⬝ᵥ (A *ᵥ z) =
      hA.eigenvalues i * (⇑(hA.eigenvectorBasis i) ⬝ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, herm_T hA, hA.mulVec_eigenvectorBasis,
      smul_dotProduct, smul_eq_mul]
  rw [e, dotProduct_comm z]
  by_cases hi : (eqv n).symm i = ⟨0, by simp; omega⟩
  · have hi' : i = eqv n ⟨0, by simp; omega⟩ := by rw [← hi]; simp
    have : ⇑(hA.eigenvectorBasis i) ⬝ᵥ z = 0 := by
      rw [dotProduct_comm, hi']; exact hz
    rw [this]; simp
  · have hle : hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ := by
      rw [eigenvalues_eq]
      apply hA.eigenvalues₀_antitone
      have : ((eqv n).symm i).val ≠ 0 := fun h0 => hi (Fin.ext h0)
      rw [Fin.le_def]; simp only; omega
    have := mul_self_nonneg (⇑(hA.eigenvectorBasis i) ⬝ᵥ z)
    nlinarith

private lemma rayleigh_top_lt (h : 0 < n) (c : ℝ)
    (hub : ∀ z : Fin n → ℝ, z ≠ 0 → z ⬝ᵥ (A *ᵥ z) < c * (z ⬝ᵥ z)) :
    hA.eigenvalues₀ ⟨0, by simp; omega⟩ < c := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  have hne : ev hA k0 ≠ 0 := by
    intro h0; have := ev_self hA k0; rw [h0] at this; simp at this
  have h1 := hub (ev hA k0) hne
  rw [ev_eig, dotProduct_smul, smul_eq_mul, ev_self, mul_one, mul_one] at h1
  exact h1

private lemma cf2_lower (h : 1 < n) (c : ℝ) (f1 f2 : Fin n → ℝ)
    (hf1 : 0 < f1 ⬝ᵥ f1) (hf2 : 0 < f2 ⬝ᵥ f2) (horth : f1 ⬝ᵥ f2 = 0)
    (hlb : ∀ a b : ℝ,
      c * ((a • f1 + b • f2) ⬝ᵥ (a • f1 + b • f2)) ≤ (a • f1 + b • f2) ⬝ᵥ (A *ᵥ (a • f1 + b • f2))) :
    c ≤ hA.eigenvalues₀ ⟨1, by simp; omega⟩ := by
  let e0 := ev hA ⟨0, by simp; omega⟩
  by_cases h0 : f1 ⬝ᵥ e0 = 0
  · have h1 := hlb 1 0
    have h2 := rayleigh_second hA h f1 h0
    simp only [one_smul, zero_smul, add_zero] at h1
    nlinarith
  · let a : ℝ := f2 ⬝ᵥ e0
    let b : ℝ := -(f1 ⬝ᵥ e0)
    let z : Fin n → ℝ := a • f1 + b • f2
    have hze0 : z ⬝ᵥ e0 = 0 := by
      simp only [z, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
      ring
    have hzz : z ⬝ᵥ z = a ^ 2 * (f1 ⬝ᵥ f1) + b ^ 2 * (f2 ⬝ᵥ f2) := by
      have horth' : f2 ⬝ᵥ f1 = 0 := by rw [dotProduct_comm]; exact horth
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        horth, horth']
      ring
    have hzpos : 0 < z ⬝ᵥ z := by
      rw [hzz]
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.2 h0)
      nlinarith [sq_nonneg a]
    have h1 := hlb a b
    have h2 := rayleigh_second hA h z hze0
    nlinarith

private lemma cf2_upper (h : 1 < n) (c : ℝ) (w : Fin n → ℝ)
    (hub : ∀ z : Fin n → ℝ, z ⬝ᵥ w = 0 → z ⬝ᵥ (A *ᵥ z) ≤ c * (z ⬝ᵥ z)) :
    hA.eigenvalues₀ ⟨1, by simp; omega⟩ ≤ c := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let k1 : Fin (Fintype.card (Fin n)) := ⟨1, by simp; omega⟩
  have hk01 : k0 ≠ k1 := by intro heq; have := congrArg Fin.val heq; dsimp [k0, k1] at this; omega
  have hord : hA.eigenvalues₀ k1 ≤ hA.eigenvalues₀ k0 :=
    hA.eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
  let e0 := ev hA k0
  let e1 := ev hA k1
  have he00 : e0 ⬝ᵥ e0 = 1 := ev_self hA k0
  have he11 : e1 ⬝ᵥ e1 = 1 := ev_self hA k1
  have he01 : e0 ⬝ᵥ e1 = 0 := ev_orth hA hk01
  have he10 : e1 ⬝ᵥ e0 = 0 := ev_orth hA hk01.symm
  have hAe0 : A *ᵥ e0 = hA.eigenvalues₀ k0 • e0 := ev_eig hA k0
  have hAe1 : A *ᵥ e1 = hA.eigenvalues₀ k1 • e1 := ev_eig hA k1
  by_cases h0 : e0 ⬝ᵥ w = 0 ∧ e1 ⬝ᵥ w = 0
  · have := hub e1 h0.2
    rw [hAe1, dotProduct_smul, smul_eq_mul, he11, mul_one, mul_one] at this
    exact this
  · let a : ℝ := e1 ⬝ᵥ w
    let b : ℝ := -(e0 ⬝ᵥ w)
    let z : Fin n → ℝ := a • e0 + b • e1
    have hzw : z ⬝ᵥ w = 0 := by
      simp only [z, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]; ring
    have hzz : z ⬝ᵥ z = a ^ 2 + b ^ 2 := by
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he00, he11, he01, he10]; ring
    have hpos : 0 < a ^ 2 + b ^ 2 := by
      by_contra hle
      push Not at hle
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      exact h0 ⟨by linarith, ha⟩
    have hzAz : z ⬝ᵥ (A *ᵥ z) = hA.eigenvalues₀ k0 * a ^ 2 + hA.eigenvalues₀ k1 * b ^ 2 := by
      have hAz : A *ᵥ z = (a * hA.eigenvalues₀ k0) • e0 + (b * hA.eigenvalues₀ k1) • e1 := by
        simp only [z, mulVec_add, mulVec_smul, hAe0, hAe1, smul_smul]
      rw [hAz]
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he00, he11, he01, he10]; ring
    have hge : hA.eigenvalues₀ k1 * (a ^ 2 + b ^ 2) ≤ z ⬝ᵥ (A *ᵥ z) := by
      rw [hzAz]; nlinarith [sq_nonneg a]
    have hle := hub z hzw
    rw [hzz] at hle
    nlinarith

end SpectralHelpers

/-! ## BUNDLE 1: 13-Vertex Windmill Graph `W(7,2)` Refuting `#1053896` & `#2637105` -/

private def wAdjBool (u v : Fin 13) : Bool :=
  (u.val != v.val) &&
  (u.val == 0 || v.val == 0 ||
   (1 ≤ u.val && u.val ≤ 6 && 1 ≤ v.val && v.val ≤ 6) ||
   (7 ≤ u.val && u.val ≤ 12 && 7 ≤ v.val && v.val ≤ 12))

def W7_2 : SimpleGraph (Fin 13) where
  Adj u v := wAdjBool u v = true
  symm := ⟨fun u v h => by revert u v h; decide⟩
  loopless := ⟨fun u h => by revert u h; decide⟩

instance : DecidableRel W7_2.Adj := fun u v => inferInstanceAs (Decidable (wAdjBool u v = true))

private lemma sum_fin13 (f : Fin 13 → ℝ) :
    ∑ i : Fin 13, f i =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  have hu : (Finset.univ : Finset (Fin 13)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hu]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma W7_2_dist_le_2 (u v : Fin 13) : W7_2.dist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : W7_2.Adj u v
    · have : W7_2.dist u v = 1 := SimpleGraph.dist_eq_one_iff_adj.2 hadj
      omega
    · have hu0 : W7_2.Adj u 0 := by revert u v huv hadj; decide
      have h0v : W7_2.Adj 0 v := by revert u v huv hadj; decide
      exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons hu0 (.cons h0v .nil))) (by simp)

private lemma W7_2_connected : W7_2.Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro u v
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl u
  · by_cases hadj : W7_2.Adj u v
    · exact hadj.reachable
    · have hu0 : W7_2.Adj u 0 := by revert u v huv hadj; decide
      have h0v : W7_2.Adj 0 v := by revert u v huv hadj; decide
      exact hu0.reachable.trans h0v.reachable

private lemma W7_2_dia : dia W7_2 = 2 := by
  apply le_antisymm
  · exact Finset.sup_le fun u _ => Finset.sup_le fun v _ => W7_2_dist_le_2 u v
  · have hdist17 : 2 ≤ W7_2.dist (1 : Fin 13) (7 : Fin 13) := by
      have hne : (1 : Fin 13) ≠ 7 := by decide
      have hnotadj : ¬W7_2.Adj (1 : Fin 13) (7 : Fin 13) := by decide
      have hpos : 0 < W7_2.dist (1 : Fin 13) (7 : Fin 13) :=
        (W7_2_connected.preconnected 1 7).pos_dist_of_ne hne
      have hne1 : W7_2.dist (1 : Fin 13) (7 : Fin 13) ≠ 1 :=
        mt SimpleGraph.dist_eq_one_iff_adj.1 hnotadj
      omega
    have hecc : 2 ≤ ecc W7_2 (1 : Fin 13) :=
      le_trans hdist17 (Finset.le_sup (f := fun w => W7_2.dist 1 w) (Finset.mem_univ 7))
    exact le_trans hecc (Finset.le_sup (f := ecc W7_2) (Finset.mem_univ 1))

private lemma W7_2_deg : ∀ u : Fin 13, W7_2.degree u = if u.val = 0 then 12 else 6 := by
  decide

private lemma W7_2_mulVec (x : Fin 13 → ℝ) (i : Fin 13) :
    (W7_2.adjMatrix ℝ *ᵥ x) i =
      if i.val = 0 then (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) + (x 7 + x 8 + x 9 + x 10 + x 11 + x 12)
      else if i.val ≤ 6 then x 0 + (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) - x i
      else x 0 + (x 7 + x 8 + x 9 + x 10 + x 11 + x 12) - x i := by
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul, sum_fin13]
  fin_cases i <;> (simp [W7_2, wAdjBool]; ring)

private lemma W7_2_quad_adj (x : Fin 13 → ℝ) :
    let x0 := x 0
    let sA := x 1 + x 2 + x 3 + x 4 + x 5 + x 6
    let sB := x 7 + x 8 + x 9 + x 10 + x 11 + x 12
    let qA := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
    let qB := x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2
    x ⬝ᵥ (W7_2.adjMatrix ℝ *ᵥ x) = 2 * x0 * (sA + sB) + (sA ^ 2 - qA) + (sB ^ 2 - qB) := by
  unfold dotProduct
  rw [sum_fin13]
  simp only [W7_2_mulVec]
  norm_num
  ring

private lemma W7_2_adjEig_one_ge_5 : (5 : ℝ) ≤ adjEig W7_2 ⟨1, by simp⟩ := by
  let u1 : Fin 13 → ℝ := fun i => if i.val = 0 then 2 else 1
  let v2 : Fin 13 → ℝ := fun i => if i.val = 0 then 0 else if i.val ≤ 6 then 1 else -1
  have hu1 : u1 ⬝ᵥ u1 = 16 := by unfold dotProduct; rw [sum_fin13]; simp [u1]; norm_num
  have hv2 : v2 ⬝ᵥ v2 = 12 := by unfold dotProduct; rw [sum_fin13]; simp [v2]; norm_num
  have horth : u1 ⬝ᵥ v2 = 0 := by unfold dotProduct; rw [sum_fin13]; simp [u1, v2]
  apply cf2_lower (adj_isHermitian W7_2) (by decide) 5 u1 v2 (by linarith) (by linarith) horth
  intro a b
  let z : Fin 13 → ℝ := a • u1 + b • v2
  have hzz : z ⬝ᵥ z = 16 * a ^ 2 + 12 * b ^ 2 := by
    unfold dotProduct; rw [sum_fin13]; simp [z, u1, v2]; ring
  have hzAz : z ⬝ᵥ (W7_2.adjMatrix ℝ *ᵥ z) = 108 * a ^ 2 + 60 * b ^ 2 := by
    rw [W7_2_quad_adj z]; simp [z, u1, v2]; ring
  rw [hzz, hzAz]
  nlinarith [sq_nonneg a]

private lemma W7_2_adjEig_zero_lt_7 : adjEig W7_2 ⟨0, by simp⟩ < 7 := by
  apply rayleigh_top_lt (adj_isHermitian W7_2) (by decide) 7
  intro x hne
  have hq := W7_2_quad_adj x
  dsimp only at hq
  have hnorm : x ⬝ᵥ x = x 0 ^ 2 +
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) +
      (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2) := by
    unfold dotProduct; rw [sum_fin13]; ring
  rw [hq, hnorm]
  let sA := x 1 + x 2 + x 3 + x 4 + x 5 + x 6
  let sB := x 7 + x 8 + x 9 + x 10 + x 11 + x 12
  let qA := x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2
  let qB := x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2
  have hcsA : 0 ≤ 6 * qA - sA ^ 2 := by
    have : 6 * qA - sA ^ 2 =
        (x 1 - x 2)^2 + (x 1 - x 3)^2 + (x 1 - x 4)^2 + (x 1 - x 5)^2 + (x 1 - x 6)^2 +
        (x 2 - x 3)^2 + (x 2 - x 4)^2 + (x 2 - x 5)^2 + (x 2 - x 6)^2 +
        (x 3 - x 4)^2 + (x 3 - x 5)^2 + (x 3 - x 6)^2 +
        (x 4 - x 5)^2 + (x 4 - x 6)^2 + (x 5 - x 6)^2 := by dsimp [qA, sA]; ring
    rw [this]; positivity
  have hcsB : 0 ≤ 6 * qB - sB ^ 2 := by
    have : 6 * qB - sB ^ 2 =
        (x 7 - x 8)^2 + (x 7 - x 9)^2 + (x 7 - x 10)^2 + (x 7 - x 11)^2 + (x 7 - x 12)^2 +
        (x 8 - x 9)^2 + (x 8 - x 10)^2 + (x 8 - x 11)^2 + (x 8 - x 12)^2 +
        (x 9 - x 10)^2 + (x 9 - x 11)^2 + (x 9 - x 12)^2 +
        (x 10 - x 11)^2 + (x 10 - x 12)^2 + (x 11 - x 12)^2 := by dsimp [qB, sB]; ring
    rw [this]; positivity
  have hSOS :
      6 * (7 * (x 0 ^ 2 + qA + qB) - (2 * x 0 * (sA + sB) + (sA ^ 2 - qA) + (sB ^ 2 - qB))) =
      6 * x 0 ^ 2 + 2 * (sA - 3 * x 0) ^ 2 + 2 * (sB - 3 * x 0) ^ 2 +
      8 * (6 * qA - sA ^ 2) + 8 * (6 * qB - sB ^ 2) := by ring
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by
    have : x 0 ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (sA - 3 * x 0), sq_nonneg (sB - 3 * x 0)]
    exact sq_eq_zero_iff.1 this
  have hsA : sA = 0 := by
    have : (sA - 3 * x 0) ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (sA - 3 * x 0), sq_nonneg (sB - 3 * x 0)]
    have := sq_eq_zero_iff.1 this; linarith
  have hsB : sB = 0 := by
    have : (sB - 3 * x 0) ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (sA - 3 * x 0), sq_nonneg (sB - 3 * x 0)]
    have := sq_eq_zero_iff.1 this; linarith
  have hqA0 : qA = 0 := by
    have : 6 * qA - sA ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (sA - 3 * x 0), sq_nonneg (sB - 3 * x 0)]
    rw [hsA] at this; linarith
  have hqB0 : qB = 0 := by
    have : 6 * qB - sB ^ 2 = 0 := by linarith [sq_nonneg (x 0), sq_nonneg (sA - 3 * x 0), sq_nonneg (sB - 3 * x 0)]
    rw [hsB] at this; linarith
  have hsum6 : ∀ a b c d e f : ℝ, a^2 + b^2 + c^2 + d^2 + e^2 + f^2 = 0 →
      a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
    intro a b c d e f h
    have ha := sq_nonneg a; have hb := sq_nonneg b; have hc := sq_nonneg c
    have hd := sq_nonneg d; have he := sq_nonneg e; have hf := sq_nonneg f
    exact ⟨sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith),
           sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith),
           sq_eq_zero_iff.1 (by linarith), sq_eq_zero_iff.1 (by linarith)⟩
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6⟩ := hsum6 _ _ _ _ _ _ hqA0
  obtain ⟨hx7, hx8, hx9, hx10, hx11, hx12⟩ := hsum6 _ _ _ _ _ _ hqB0
  apply hne; ext i; fin_cases i
  · exact hx0
  · exact hx1
  · exact hx2
  · exact hx3
  · exact hx4
  · exact hx5
  · exact hx6
  · exact hx7
  · exact hx8
  · exact hx9
  · exact hx10
  · exact hx11
  · exact hx12

private lemma W7_2_lapEig_one_le_7 : lapEig W7_2 ⟨1, by simp⟩ ≤ 7 := by
  let w1 : Fin 13 → ℝ := fun i => if i.val = 0 then 12 else -1
  apply cf2_upper (lap_isHermitian W7_2) (by decide) 7 w1
  intro x horth
  have hL : x ⬝ᵥ (W7_2.lapMatrix ℝ *ᵥ x) =
      (12 * x 0 ^ 2 + 6 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 +
        (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2))) -
      x ⬝ᵥ (W7_2.adjMatrix ℝ *ᵥ x) := by
    have hsplit : x ⬝ᵥ (W7_2.lapMatrix ℝ *ᵥ x) =
        x ⬝ᵥ (W7_2.degMatrix ℝ *ᵥ x) - x ⬝ᵥ (W7_2.adjMatrix ℝ *ᵥ x) := by
      simp [SimpleGraph.lapMatrix, Matrix.sub_mulVec, dotProduct_sub]
    rw [hsplit]
    congr 1
    simp only [dotProduct, mulVec, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, W7_2_deg, sum_fin13]
    norm_num; ring
  have hnorm : x ⬝ᵥ x = x 0 ^ 2 +
      (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) +
      (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2) := by
    unfold dotProduct; rw [sum_fin13]; ring
  have hsum : 12 * x 0 = (x 1 + x 2 + x 3 + x 4 + x 5 + x 6) +
      (x 7 + x 8 + x 9 + x 10 + x 11 + x 12) := by
    unfold dotProduct at horth; rw [sum_fin13] at horth
    simp only [w1] at horth; norm_num at horth; linarith
  rw [hL, W7_2_quad_adj x, hnorm]
  let sA := x 1 + x 2 + x 3 + x 4 + x 5 + x 6
  let sB := x 7 + x 8 + x 9 + x 10 + x 11 + x 12
  have hdiff : 7 * (x 0 ^ 2 + (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2) +
      (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2)) -
      (12 * x 0 ^ 2 + 6 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 +
        (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2)) -
       (2 * x 0 * (sA + sB) + (sA ^ 2 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2)) +
        (sB ^ 2 - (x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 + x 10 ^ 2 + x 11 ^ 2 + x 12 ^ 2)))) =
      19 * x 0 ^ 2 + sA ^ 2 + sB ^ 2 := by
    have : sA + sB = 12 * x 0 := hsum.symm
    rw [this]; ring
  have hnn : 0 ≤ 19 * x 0 ^ 2 + sA ^ 2 + sB ^ 2 := by positivity
  linarith

/-- **Refutation of Open Conjecture #1053896**: `λ₂ ≤ λ₁ * log(diam)` is FALSE (via `W(7,2)`, `n = 13`). -/
theorem refute_1053896 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ adjEig G ⟨0, by simp; omega⟩ * Real.log (dia G)) := by
  refine ⟨13, W7_2, inferInstance, by decide, W7_2_connected, ?_⟩
  rw [W7_2_dia]
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hl1 : adjEig W7_2 ⟨0, by simp⟩ < 7 := W7_2_adjEig_zero_lt_7
  have hl2 : 5 ≤ adjEig W7_2 ⟨1, by simp⟩ := W7_2_adjEig_one_ge_5
  push Not
  have : adjEig W7_2 ⟨0, by simp⟩ * Real.log (2 : ℝ) < 7 * (7 / 10 : ℝ) := by nlinarith
  norm_num at this ⊢
  linarith

/-- **Refutation of Open Conjecture #2637105**: `λ₂ ≤ log(diam) * μ₂` is FALSE (via `W(7,2)`, `n = 13`). -/
theorem refute_2637105 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ Real.log (dia G) * lapEig G ⟨1, by simp; omega⟩) := by
  refine ⟨13, W7_2, inferInstance, by decide, W7_2_connected, ?_⟩
  rw [W7_2_dia]
  have hlog_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have hmu2 : lapEig W7_2 ⟨1, by simp⟩ ≤ 7 := W7_2_lapEig_one_le_7
  have hl2 : 5 ≤ adjEig W7_2 ⟨1, by simp⟩ := W7_2_adjEig_one_ge_5
  push Not
  have : Real.log (2 : ℝ) * lapEig W7_2 ⟨1, by simp⟩ < (7 / 10 : ℝ) * 7 := by nlinarith
  norm_num at this ⊢
  linarith


/-! ## BUNDLE 2: Parametric `P₄`-Blowup `B_t = P₄(2t, t, t, 2t)` Refuting `#767395`, `#767400`, `#767422`, `#3580` -/

def bBlk (t : ℕ) (u : Fin (6 * t)) : Fin 4 :=
  if u.val < 2 * t then ⟨0, by omega⟩
  else if u.val < 3 * t then ⟨1, by omega⟩
  else if u.val < 4 * t then ⟨2, by omega⟩
  else ⟨3, by omega⟩

def Bt (t : ℕ) : SimpleGraph (Fin (6 * t)) where
  Adj u v := (bBlk t u).val + 1 = (bBlk t v).val ∨ (bBlk t v).val + 1 = (bBlk t u).val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by omega⟩

instance (t : ℕ) : DecidableRel (Bt t).Adj := fun u v =>
  inferInstanceAs (Decidable ((bBlk t u).val + 1 = (bBlk t v).val ∨ (bBlk t v).val + 1 = (bBlk t u).val))

private def rep0 (t : ℕ) (ht : 1 ≤ t) : Fin (6 * t) := ⟨0, by omega⟩
private def rep1 (t : ℕ) (ht : 1 ≤ t) : Fin (6 * t) := ⟨2 * t, by omega⟩
private def rep2 (t : ℕ) (ht : 1 ≤ t) : Fin (6 * t) := ⟨3 * t, by omega⟩
private def rep3 (t : ℕ) (ht : 1 ≤ t) : Fin (6 * t) := ⟨4 * t, by omega⟩

private lemma bBlk_rep0 (t : ℕ) (ht : 1 ≤ t) : (bBlk t (rep0 t ht)).val = 0 := by
  unfold bBlk rep0; simp [show 0 < 2 * t by omega]

private lemma bBlk_rep1 (t : ℕ) (ht : 1 ≤ t) : (bBlk t (rep1 t ht)).val = 1 := by
  unfold bBlk rep1; simp [show 2 * t < 3 * t by omega]

private lemma bBlk_rep2 (t : ℕ) (ht : 1 ≤ t) : (bBlk t (rep2 t ht)).val = 2 := by
  unfold bBlk rep2
  simp [show ¬(3 * t < 2 * t) by omega, show 3 * t < 4 * t by omega]

private lemma bBlk_rep3 (t : ℕ) (ht : 1 ≤ t) : (bBlk t (rep3 t ht)).val = 3 := by
  unfold bBlk rep3
  simp [show ¬(4 * t < 2 * t) by omega, show ¬(4 * t < 3 * t) by omega]

private lemma Bt_dist_le_3 (t : ℕ) (ht : 1 ≤ t) (u v : Fin (6 * t)) : (Bt t).dist u v ≤ 3 := by
  have h0 := bBlk_rep0 t ht; have h1 := bBlk_rep1 t ht
  have h2 := bBlk_rep2 t ht; have h3 := bBlk_rep3 t ht
  have hbu := (bBlk t u).isLt; have hbv := (bBlk t v).isLt
  have mk2 : ∀ w : Fin (6 * t), (Bt t).Adj u w → (Bt t).Adj w v → (Bt t).dist u v ≤ 3 := fun w h1 h2 =>
    le_trans (SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))) (by simp)
  have mk3 : ∀ w1 w2 : Fin (6 * t), (Bt t).Adj u w1 → (Bt t).Adj w1 w2 → (Bt t).Adj w2 v → (Bt t).dist u v ≤ 3 :=
    fun w1 w2 h1 h2 h3 => le_trans (SimpleGraph.dist_le (.cons h1 (.cons h2 (.cons h3 .nil)))) (by simp)
  by_cases h1e : (Bt t).Adj u v
  · exact le_trans (SimpleGraph.dist_le (.cons h1e .nil)) (by simp)
  by_cases h00 : (bBlk t u).val = 0 ∧ (bBlk t v).val = 0
  · exact mk2 (rep1 t ht) (Or.inl (by omega)) (Or.inr (by omega))
  by_cases h11 : (bBlk t u).val = 1 ∧ (bBlk t v).val = 1
  · exact mk2 (rep0 t ht) (Or.inr (by omega)) (Or.inl (by omega))
  by_cases h22 : (bBlk t u).val = 2 ∧ (bBlk t v).val = 2
  · exact mk2 (rep1 t ht) (Or.inr (by omega)) (Or.inl (by omega))
  by_cases h33 : (bBlk t u).val = 3 ∧ (bBlk t v).val = 3
  · exact mk2 (rep2 t ht) (Or.inr (by omega)) (Or.inl (by omega))
  by_cases h02 : (bBlk t u).val = 0 ∧ (bBlk t v).val = 2
  · exact mk2 (rep1 t ht) (Or.inl (by omega)) (Or.inl (by omega))
  by_cases h20 : (bBlk t u).val = 2 ∧ (bBlk t v).val = 0
  · exact mk2 (rep1 t ht) (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h13 : (bBlk t u).val = 1 ∧ (bBlk t v).val = 3
  · exact mk2 (rep2 t ht) (Or.inl (by omega)) (Or.inl (by omega))
  by_cases h31 : (bBlk t u).val = 3 ∧ (bBlk t v).val = 1
  · exact mk2 (rep2 t ht) (Or.inr (by omega)) (Or.inr (by omega))
  by_cases h03 : (bBlk t u).val = 0 ∧ (bBlk t v).val = 3
  · exact mk3 (rep1 t ht) (rep2 t ht) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · have h30 : (bBlk t u).val = 3 ∧ (bBlk t v).val = 0 := by
      dsimp [Bt] at h1e; omega
    exact mk3 (rep2 t ht) (rep1 t ht) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private lemma Bt_connected (t : ℕ) (ht : 1 ≤ t) : (Bt t).Connected := by
  have hne : Nonempty (Fin (6 * t)) := ⟨rep0 t ht⟩
  refine @SimpleGraph.Connected.mk _ _ ?_ hne
  intro u v
  have h0 := bBlk_rep0 t ht; have h1 := bBlk_rep1 t ht
  have h2 := bBlk_rep2 t ht; have h3 := bBlk_rep3 t ht
  have h01 : (Bt t).Reachable (rep0 t ht) (rep1 t ht) :=
    SimpleGraph.Adj.reachable (show (Bt t).Adj (rep0 t ht) (rep1 t ht) from Or.inl (by omega))
  have h12 : (Bt t).Reachable (rep1 t ht) (rep2 t ht) :=
    SimpleGraph.Adj.reachable (show (Bt t).Adj (rep1 t ht) (rep2 t ht) from Or.inl (by omega))
  have to0 : ∀ w : Fin (6 * t), (Bt t).Reachable w (rep0 t ht) := fun w => by
    have hbw := (bBlk t w).isLt
    match hw : (bBlk t w).val with
    | 0 => exact (SimpleGraph.Adj.reachable (show (Bt t).Adj w (rep1 t ht) from Or.inl (by omega))).trans h01.symm
    | 1 => exact SimpleGraph.Adj.reachable (show (Bt t).Adj w (rep0 t ht) from Or.inr (by omega))
    | 2 => exact (SimpleGraph.Adj.reachable (show (Bt t).Adj w (rep1 t ht) from Or.inr (by omega))).trans h01.symm
    | 3 => exact (SimpleGraph.Adj.reachable (show (Bt t).Adj w (rep2 t ht) from Or.inr (by omega))).trans (h12.symm.trans h01.symm)
    | n + 4 => omega
  exact (to0 u).trans (to0 v).symm

private lemma Bt_dia (t : ℕ) (ht : 1 ≤ t) : dia (Bt t) = 3 := by
  apply le_antisymm
  · exact Finset.sup_le fun u _ => Finset.sup_le fun v _ => Bt_dist_le_3 t ht u v
  · have hge3 : 3 ≤ (Bt t).dist (rep0 t ht) (rep3 t ht) := by
      obtain ⟨p, hp_len⟩ := (Bt_connected t ht).exists_walk_length_eq_dist (rep0 t ht) (rep3 t ht)
      rw [← hp_len]
      have h0 := bBlk_rep0 t ht; have h3 := bBlk_rep3 t ht
      have hdiff : ∀ {a b : Fin (6 * t)} (q : (Bt t).Walk a b),
          (bBlk t b).val ≤ (bBlk t a).val + q.length := by
        intro a b q
        induction q with
        | nil => simp
        | @cons a b c hab q ih =>
          dsimp [Bt] at hab
          change (bBlk t c).val ≤ (bBlk t a).val + (q.length + 1)
          omega
      have := hdiff p
      omega
    have hecc : 3 ≤ ecc (Bt t) (rep0 t ht) :=
      le_trans hge3 (Finset.le_sup (f := fun w => (Bt t).dist (rep0 t ht) w) (Finset.mem_univ (rep3 t ht)))
    exact le_trans hecc (Finset.le_sup (f := ecc (Bt t)) (Finset.mem_univ (rep0 t ht)))

private lemma Bt_rad (t : ℕ) (ht : 1 ≤ t) : rad (Bt t) = 2 := by
  have hne : (Finset.univ : Finset (Fin (6 * t))).Nonempty := ⟨rep0 t ht, Finset.mem_univ _⟩
  simp only [rad, hne, dite_true]
  apply le_antisymm
  · refine le_trans (Finset.inf'_le (f := ecc (Bt t)) (Finset.mem_univ (rep1 t ht))) ?_
    apply Finset.sup_le; intro v _
    have h0 := bBlk_rep0 t ht; have h1 := bBlk_rep1 t ht; have h2 := bBlk_rep2 t ht
    have hbv := (bBlk t v).isLt
    match hv : (bBlk t v).val with
    | 0 => exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons (Or.inr (by omega)) .nil)) (by change 1 ≤ 2; omega)
    | 1 => exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons (show (Bt t).Adj (rep1 t ht) (rep0 t ht) from Or.inr (by omega))
        (.cons (Or.inl (by omega)) .nil))) (by change 2 ≤ 2; omega)
    | 2 => exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons (Or.inl (by omega)) .nil)) (by change 1 ≤ 2; omega)
    | 3 => exact le_trans (SimpleGraph.dist_le (SimpleGraph.Walk.cons (show (Bt t).Adj (rep1 t ht) (rep2 t ht) from Or.inl (by omega))
        (.cons (Or.inl (by omega)) .nil))) (by change 2 ≤ 2; omega)
    | n + 4 => omega
  · rw [Finset.le_inf'_iff]
    intro u _
    have h0 := bBlk_rep0 t ht; have h3 := bBlk_rep3 t ht
    have hbu := (bBlk t u).isLt
    by_cases hsmall : (bBlk t u).val ≤ 1
    · have hne' : u ≠ rep3 t ht := fun h => by rw [h] at hsmall; omega
      have hnotadj : ¬(Bt t).Adj u (rep3 t ht) := by dsimp [Bt]; omega
      have hpos := ((Bt_connected t ht).preconnected u (rep3 t ht)).pos_dist_of_ne hne'
      have hne1 : (Bt t).dist u (rep3 t ht) ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.1 hnotadj
      exact le_trans (by omega) (Finset.le_sup (f := fun w => (Bt t).dist u w) (Finset.mem_univ (rep3 t ht)))
    · have hne' : u ≠ rep0 t ht := fun h => by rw [h] at hsmall; omega
      have hnotadj : ¬(Bt t).Adj u (rep0 t ht) := by dsimp [Bt]; omega
      have hpos := ((Bt_connected t ht).preconnected u (rep0 t ht)).pos_dist_of_ne hne'
      have hne1 : (Bt t).dist u (rep0 t ht) ≠ 1 := mt SimpleGraph.dist_eq_one_iff_adj.1 hnotadj
      exact le_trans (by omega) (Finset.le_sup (f := fun w => (Bt t).dist u w) (Finset.mem_univ (rep0 t ht)))

private lemma Bt_rank (t : ℕ) (ht : 1 ≤ t) : ((Bt t).adjMatrix ℝ).rank = 4 := by
  apply le_antisymm
  · let P : Matrix (Fin (6 * t)) (Fin 4) ℝ := Matrix.of fun u k => if bBlk t u = k then 1 else 0
    let Q : Matrix (Fin 4) (Fin (6 * t)) ℝ := Matrix.of fun k v =>
      if k.val + 1 = (bBlk t v).val ∨ (bBlk t v).val + 1 = k.val then 1 else 0
    have hfac : (Bt t).adjMatrix ℝ = P * Q := by
      ext u v
      rw [SimpleGraph.adjMatrix_apply, Matrix.mul_apply]
      simp only [P, Q, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
      rfl
    rw [hfac]
    calc (P * Q).rank ≤ P.rank := Matrix.rank_mul_le_left P Q
      _ ≤ Fintype.card (Fin 4) := P.rank_le_width
      _ = 4 := Fintype.card_fin 4
  · let reps : Fin 4 → Fin (6 * t) := ![rep0 t ht, rep1 t ht, rep2 t ht, rep3 t ht]
    have hblk : ∀ k : Fin 4, (bBlk t (reps k)).val = k.val := by
      intro k; fin_cases k
      · exact bBlk_rep0 t ht
      · exact bBlk_rep1 t ht
      · exact bBlk_rep2 t ht
      · exact bBlk_rep3 t ht
    let P4 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 1, 0; 0, 1, 0, 1; 0, 0, 1, 0]
    have hsub : ((Bt t).adjMatrix ℝ).submatrix reps reps = P4 := by
      ext i j
      rw [Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
      have hadj : (Bt t).Adj (reps i) (reps j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
        dsimp [Bt]; rw [hblk i, hblk j]
      simp only [hadj]
      fin_cases i <;> fin_cases j <;> simp [P4]
    have hinv : P4 * !![0, 1, 0, -1; 1, 0, 0, 0; 0, 0, 0, 1; -1, 0, 1, 0] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P4, Matrix.mul_apply, Fin.sum_univ_four]
    have hunit : IsUnit P4 := by
      rw [Matrix.isUnit_iff_isUnit_det]
      have hdet := congrArg Matrix.det hinv
      rw [Matrix.det_mul, Matrix.det_one] at hdet
      exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet)
    have hle := Matrix.rank_submatrix_le ((Bt t).adjMatrix ℝ) reps reps
    rw [hsub, Matrix.rank_of_isUnit _ hunit, Fintype.card_fin] at hle
    exact hle

private def blkVecR (t : ℕ) (c0 c1 c2 c3 : ℝ) (u : Fin (6 * t)) : ℝ :=
  match (bBlk t u).val with
  | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3

private lemma card_blk (t : ℕ) :
    (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 0)).card = 2 * t ∧
    (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 1)).card = t ∧
    (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 2)).card = t ∧
    (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 3)).card = 2 * t := by
  have hc0 : (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 0)).card = 2 * t := by
    refine (Finset.card_bij (fun u _ => u.val) ?_ (fun _ _ _ _ h => Fin.ext h) ?_).trans (Finset.card_range (2 * t))
    · intro u hu; have h := (Finset.mem_filter.1 hu).2; unfold bBlk at h
      rw [Finset.mem_range]; split_ifs at h with hlt; exact hlt
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [bBlk, hk]⟩, rfl⟩
  have hc1 : (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 1)).card = t := by
    refine (Finset.card_bij (fun u _ => u.val - 2 * t) ?_ ?_ ?_).trans (Finset.card_range t)
    · intro u hu; have h := (Finset.mem_filter.1 hu).2; unfold bBlk at h
      rw [Finset.mem_range]; split_ifs at h <;> (try simp at h); omega
    · intro u1 hu1 u2 hu2 h; have h1 := (Finset.mem_filter.1 hu1).2; have h2 := (Finset.mem_filter.1 hu2).2
      unfold bBlk at h1 h2; apply Fin.ext; split_ifs at h1 h2 <;> (try simp at h1 h2); omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨⟨2 * t + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      simp [bBlk, show ¬(2 * t + k < 2 * t) by omega, show 2 * t + k < 3 * t by omega]
  have hc2 : (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 2)).card = t := by
    refine (Finset.card_bij (fun u _ => u.val - 3 * t) ?_ ?_ ?_).trans (Finset.card_range t)
    · intro u hu; have h := (Finset.mem_filter.1 hu).2; unfold bBlk at h
      rw [Finset.mem_range]; split_ifs at h <;> (try simp at h); omega
    · intro u1 hu1 u2 hu2 h; have h1 := (Finset.mem_filter.1 hu1).2; have h2 := (Finset.mem_filter.1 hu2).2
      unfold bBlk at h1 h2; apply Fin.ext; split_ifs at h1 h2 <;> (try simp at h1 h2); omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨⟨3 * t + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      simp [bBlk, show ¬(3 * t + k < 2 * t) by omega, show ¬(3 * t + k < 3 * t) by omega,
        show 3 * t + k < 4 * t by omega]
  have hc3 : (Finset.univ.filter (fun u : Fin (6 * t) => (bBlk t u).val = 3)).card = 2 * t := by
    refine (Finset.card_bij (fun u _ => u.val - 4 * t) ?_ ?_ ?_).trans (Finset.card_range (2 * t))
    · intro u hu; have h := (Finset.mem_filter.1 hu).2; unfold bBlk at h
      rw [Finset.mem_range]; split_ifs at h <;> (try simp at h); omega
    · intro u1 hu1 u2 hu2 h; have h1 := (Finset.mem_filter.1 hu1).2; have h2 := (Finset.mem_filter.1 hu2).2
      unfold bBlk at h1 h2; apply Fin.ext; split_ifs at h1 h2 <;> (try simp at h1 h2); omega
    · intro k hk; rw [Finset.mem_range] at hk
      refine ⟨⟨4 * t + k, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by dsimp; omega⟩
      simp [bBlk, show ¬(4 * t + k < 2 * t) by omega, show ¬(4 * t + k < 3 * t) by omega,
        show ¬(4 * t + k < 4 * t) by omega]
  exact ⟨hc0, hc1, hc2, hc3⟩

private lemma sum_blkVecR (t : ℕ) (c0 c1 c2 c3 : ℝ) :
    ∑ u : Fin (6 * t), blkVecR t c0 c1 c2 c3 u =
      (2 * (t : ℝ)) * c0 + (t : ℝ) * c1 + (t : ℝ) * c2 + (2 * (t : ℝ)) * c3 := by
  have hterm : ∀ u : Fin (6 * t), blkVecR t c0 c1 c2 c3 u =
      (if (bBlk t u).val = 0 then c0 else 0) + (if (bBlk t u).val = 1 then c1 else 0) +
      (if (bBlk t u).val = 2 then c2 else 0) + (if (bBlk t u).val = 3 then c3 else 0) := by
    intro u; unfold blkVecR; have := (bBlk t u).isLt
    match h : (bBlk t u).val with
    | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  obtain ⟨hc0, hc1, hc2, hc3⟩ := card_blk t
  rw [hc0, hc1, hc2, hc3]
  push_cast; ring

private lemma Bt_mulVec_blkVecR (t : ℕ) (c0 c1 c2 c3 : ℝ) :
    (Bt t).adjMatrix ℝ *ᵥ blkVecR t c0 c1 c2 c3 =
      blkVecR t ((t : ℝ) * c1) ((2 * (t : ℝ)) * c0 + (t : ℝ) * c2)
                ((t : ℝ) * c1 + (2 * (t : ℝ)) * c3) ((t : ℝ) * c2) := by
  ext u
  simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  have hbu := (bBlk t u).isLt
  match hu : (bBlk t u).val with
  | 0 =>
    have hf : ∀ v : Fin (6 * t),
        (if (Bt t).Adj u v then blkVecR t c0 c1 c2 c3 v else 0) = blkVecR t 0 c1 0 0 v := by
      intro v; have hadj : (Bt t).Adj u v ↔ (bBlk t v).val = 1 := by dsimp [Bt]; omega
      simp only [hadj]; unfold blkVecR; have := (bBlk t v).isLt
      match h : (bBlk t v).val with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
    simp_rw [hf, sum_blkVecR]; unfold blkVecR; rw [hu]; simp
  | 1 =>
    have hf : ∀ v : Fin (6 * t),
        (if (Bt t).Adj u v then blkVecR t c0 c1 c2 c3 v else 0) = blkVecR t c0 0 c2 0 v := by
      intro v; have hadj : (Bt t).Adj u v ↔ (bBlk t v).val = 0 ∨ (bBlk t v).val = 2 := by dsimp [Bt]; omega
      simp only [hadj]; unfold blkVecR; have := (bBlk t v).isLt
      match h : (bBlk t v).val with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
    simp_rw [hf, sum_blkVecR]; unfold blkVecR; rw [hu]; simp
  | 2 =>
    have hf : ∀ v : Fin (6 * t),
        (if (Bt t).Adj u v then blkVecR t c0 c1 c2 c3 v else 0) = blkVecR t 0 c1 0 c3 v := by
      intro v; have hadj : (Bt t).Adj u v ↔ (bBlk t v).val = 1 ∨ (bBlk t v).val = 3 := by dsimp [Bt]; omega
      simp only [hadj]; unfold blkVecR; have := (bBlk t v).isLt
      match h : (bBlk t v).val with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
    simp_rw [hf, sum_blkVecR]; unfold blkVecR; rw [hu]; simp
  | 3 =>
    have hf : ∀ v : Fin (6 * t),
        (if (Bt t).Adj u v then blkVecR t c0 c1 c2 c3 v else 0) = blkVecR t 0 0 c2 0 v := by
      intro v; have hadj : (Bt t).Adj u v ↔ (bBlk t v).val = 2 := by dsimp [Bt]; omega
      simp only [hadj]; unfold blkVecR; have := (bBlk t v).isLt
      match h : (bBlk t v).val with | 0 => simp | 1 => simp | 2 => simp | 3 => simp | n + 4 => omega
    simp_rw [hf, sum_blkVecR]; unfold blkVecR; rw [hu]; simp
  | n + 4 => omega

private lemma dot_blkVecR (t : ℕ) (p0 p1 p2 p3 q0 q1 q2 q3 : ℝ) :
    blkVecR t p0 p1 p2 p3 ⬝ᵥ blkVecR t q0 q1 q2 q3 =
      (2 * (t : ℝ)) * (p0 * q0) + (t : ℝ) * (p1 * q1) +
      (t : ℝ) * (p2 * q2) + (2 * (t : ℝ)) * (p3 * q3) := by
  unfold dotProduct
  have hf : ∀ u : Fin (6 * t), blkVecR t p0 p1 p2 p3 u * blkVecR t q0 q1 q2 q3 u =
      blkVecR t (p0 * q0) (p1 * q1) (p2 * q2) (p3 * q3) u := by
    intro u; unfold blkVecR; have := (bBlk t u).isLt
    match h : (bBlk t u).val with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | n + 4 => omega
  simp_rw [hf, sum_blkVecR]

private lemma Bt_adjEig_one_ge_t (t : ℕ) (ht : 1 ≤ t) :
    (t : ℝ) ≤ adjEig (Bt t) ⟨1, by simp; omega⟩ := by
  let f1 := blkVecR t 1 2 2 1
  let f2 := blkVecR t 1 1 (-1) (-1)
  have htpos : (0 : ℝ) < t := by exact_mod_cast ht
  have hf1 : 0 < f1 ⬝ᵥ f1 := by rw [dot_blkVecR]; linarith
  have hf2 : 0 < f2 ⬝ᵥ f2 := by rw [dot_blkVecR]; linarith
  have horth : f1 ⬝ᵥ f2 = 0 := by rw [dot_blkVecR]; ring
  apply cf2_lower (adj_isHermitian (Bt t)) (by omega) (t : ℝ) f1 f2 hf1 hf2 horth
  intro a b
  have hz : a • f1 + b • f2 = blkVecR t (a + b) (2 * a + b) (2 * a - b) (a - b) := by
    ext u; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, f1, f2, blkVecR]
    have := (bBlk t u).isLt
    match h : (bBlk t u).val with
    | 0 => simp | 1 => simp; ring | 2 => simp; ring | 3 => simp; ring | n + 4 => omega
  rw [hz, Bt_mulVec_blkVecR, dot_blkVecR, dot_blkVecR]
  have hdiff :
      (2 * (t : ℝ) * ((a + b) * ((t : ℝ) * (2 * a + b))) +
       (t : ℝ) * ((2 * a + b) * (2 * (t : ℝ) * (a + b) + (t : ℝ) * (2 * a - b))) +
       (t : ℝ) * ((2 * a - b) * ((t : ℝ) * (2 * a + b) + 2 * (t : ℝ) * (a - b))) +
       2 * (t : ℝ) * ((a - b) * ((t : ℝ) * (2 * a - b)))) -
      (t : ℝ) * (2 * (t : ℝ) * ((a + b) * (a + b)) +
                 (t : ℝ) * ((2 * a + b) * (2 * a + b)) +
                 (t : ℝ) * ((2 * a - b) * (2 * a - b)) +
                 2 * (t : ℝ) * ((a - b) * (a - b))) =
      12 * (t : ℝ) ^ 2 * a ^ 2 := by ring
  have hnn : 0 ≤ 12 * (t : ℝ) ^ 2 * a ^ 2 := by positivity
  linarith

/-- **Refutation of Open Conjecture #767395**: `λ₂ ≤ rank(A) ^ rad` is FALSE (`B_17`, `n = 102`). -/
theorem refute_767395 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ (((G.adjMatrix ℝ).rank : ℝ) ^ (rad G))) := by
  refine ⟨6 * 17, Bt 17, inferInstance, by decide, Bt_connected 17 (by decide), ?_⟩
  rw [Bt_rank 17 (by decide), Bt_rad 17 (by decide)]
  have h := Bt_adjEig_one_ge_t 17 (by decide)
  norm_num at h ⊢; linarith

/-- **Refutation of Open Conjecture #767400**: `λ₂ ≤ rank(A) ^ diam` is FALSE (`B_65`, `n = 390`). -/
theorem refute_767400 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ (((G.adjMatrix ℝ).rank : ℝ) ^ (dia G))) := by
  refine ⟨6 * 65, Bt 65, inferInstance, by decide, Bt_connected 65 (by decide), ?_⟩
  rw [Bt_rank 65 (by decide), Bt_dia 65 (by decide)]
  have h := Bt_adjEig_one_ge_t 65 (by decide)
  norm_num at h ⊢; linarith

/-- **Refutation of Open Conjecture #767422**: `λ₂ ≤ diam ^ rank(A)` is FALSE (`B_82`, `n = 492`). -/
theorem refute_767422 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ ((dia G : ℝ) ^ ((G.adjMatrix ℝ).rank))) := by
  refine ⟨6 * 82, Bt 82, inferInstance, by decide, Bt_connected 82 (by decide), ?_⟩
  rw [Bt_rank 82 (by decide), Bt_dia 82 (by decide)]
  have h := Bt_adjEig_one_ge_t 82 (by decide)
  norm_num at h ⊢; linarith

/-- **Refutation of Open Conjecture #3580**: `λ₂ ≤ rank(A) ^ rank(A)` is FALSE (`B_257`, `n = 1542`). -/
theorem refute_3580 :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (h2 : 2 ≤ n),
      G.Connected ∧ ¬(adjEig G ⟨1, by simp; omega⟩ ≤ (((G.adjMatrix ℝ).rank : ℝ) ^ ((G.adjMatrix ℝ).rank))) := by
  refine ⟨6 * 257, Bt 257, inferInstance, by decide, Bt_connected 257 (by decide), ?_⟩
  rw [Bt_rank 257 (by decide)]
  have h := Bt_adjEig_one_ge_t 257 (by decide)
  norm_num at h ⊢; linarith

end SpectralRefutations

/-! ## Gate 3: Axiom Audit -/
#print axioms SpectralRefutations.refute_1053896
#print axioms SpectralRefutations.refute_2637105
#print axioms SpectralRefutations.refute_767395
#print axioms SpectralRefutations.refute_767400
#print axioms SpectralRefutations.refute_767422
#print axioms SpectralRefutations.refute_3580
