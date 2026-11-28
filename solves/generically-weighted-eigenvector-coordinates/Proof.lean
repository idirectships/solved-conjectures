import Mathlib

/-!
# Machine-Verified Negative Resolution of All Three Parts of Question 7.5 (`arXiv:2611.21979v1`)

This file formalizes in Lean 4 + Mathlib (zero `sorry`, standard axioms only) the complete
negative resolution of all three operator analogues posed in Open Question 7.5 of
Pineda Montoya, Gallego González, Porras Barrera, and Rúa Muñoz (`arXiv:2611.21979v1`,
16 November 2026, *"Laplacian eigenvectors of generically weighted graphs have pairwise
distinct coordinates"*):

> **Question 7.5 (Other operators).** *Do the analogues of Theorem 1.2 hold for normalized
> Laplacians, for adjacency matrices with a fixed support, and for directed graphs with a
> spanning diverging tree, the setting in which simple spectrum is generic by [4, Theorem 6.6]?*

We formalize universal counterexamples over **all** positive edge-weight vectors `w ∈ (0, ∞)^E`
across every standard operator convention:

1. **Part (1) — Normalized Laplacians (Both Symmetric `normLapSym` and Random-Walk `normLapRW`):**
   - `bipartite_normLapRW_universal_failure`: On **every** connected bipartite graph (`n ≥ 3`),
     `normLapRW` has a nonconstant `2`-eigenvector with repeated coordinates for all `w > 0`.
   - `part1_K13_mul_eigenvalue`: On `K_{1,3}` (`n = 4`), `λ = 1` has multiplicity `≥ 2` for all `w > 0`.
   - `part1_P5_universal_failure`: On `P_5` (`n = 5`), `normLapSym` has simple spectrum for **all**
     `w > 0`, yet every `1`-eigenvector (for both `normLapSym` and `normLapRW`) is nonconstant,
     orthogonal to the trivial mode, and satisfies `v 1 = 0 ∧ v 3 = 0` identically.
   - `part1_K23_universal_failure` & `part1_K23PlusEdge_universal_failure`: Even on 2-connected
     bipartite `K_{2,3}` and 2-connected **non-bipartite** `K_{2,3} + e` (`n = 5`), **no** positive
     weight vector satisfies `(S1) ∧ (S3)` (or `(S1) ∧ (S2)`).
   - `refute_question_7_5_part1_sym` & `refute_question_7_5_part1_rw`.

2. **Part (2) — Weighted Adjacency Matrices (`adjW`) with Fixed Support:**
   - `part2_K13_mul_eigenvalue`: On `K_{1,3}`, `λ = 0` has multiplicity `≥ 2` for all `w > 0`.
   - `part2_P5_universal_failure`: On `P_5`, `adjW P5 w` has simple spectrum for **all** `w > 0`,
     yet `0` is an eigenvalue whose nonconstant eigenvectors satisfy `f 1 = 0 ∧ f 3 = 0` identically.
   - `part2_K23_universal_failure` & `part2_K23PlusEdge_universal_failure`: Universal failure for
     all `w > 0` on 2-connected bipartite `K_{2,3}` and 2-connected non-bipartite `K_{2,3} + e`.
   - `refute_question_7_5_part2_adj`.

3. **Part (3) — Directed Graphs with a Spanning Diverging Tree:**
   - `directed_sink_universal_failure`: Any digraph (`n ≥ 3`) with a sink of positive in-weight has
     a unit coordinate right eigenvector `e_s` of `dirLapIn` vanishing on `n - 1 ≥ 2` vertices.
   - `part3_S3Plus_inLap_universal_failure`: The diverging star `S_3^+` (`0 → {1,2,3}`) admits a
     spanning diverging tree and has simple spectrum `{0, a, b, c}` for all pairwise distinct
     `a, b, c > 0`, yet **every** nonconstant right eigenvector has 3 zero coordinates and **every**
     nonconstant left eigenvector (orthogonal to `1`) has 2 zero coordinates for all `a, b, c > 0`.
   - `part3_S3Plus_outLap_universal_failure` & `part3_S3Minus_outLap_universal_failure`: Convention
     audit for the out-degree directed Laplacian `dirLapOut`.
   - `refute_question_7_5_part3_directed`.
-/

namespace Q75WeightedEigenvectors

open Matrix SimpleGraph

/-! ## Section 1: Weighted Graph Operators and Separating-Weight Predicates -/

/-- Strict positivity of edge weights on the edge set of a `SimpleGraph (Fin n)`. -/
def PosWeights {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : Prop :=
  ∀ i j : Fin n, G.Adj i j → 0 < w s(i, j)

/-- Weighted adjacency matrix `A_G(w)` with support fixed to `G`. -/
def adjW {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if G.Adj i j then w s(i, j) else 0

/-- Weighted vertex degree `d_i(w) = ∑_j A_G(w)_{i,j}`. -/
def degW {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, adjW G w i j

/-- Symmetric normalized Laplacian `L_sym(w) = I - D_w^{-1/2} A_w D_w^{-1/2}`. -/
noncomputable def normLapSym {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.diagonal (fun i => (Real.sqrt (degW G w i))⁻¹) *
        adjW G w *
        Matrix.diagonal (fun i => (Real.sqrt (degW G w i))⁻¹)

/-- Random-walk normalized Laplacian `L_rw(w) = I - D_w^{-1} A_w`. -/
noncomputable def normLapRW {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.diagonal (fun i => (degW G w i)⁻¹) * adjW G w

/-- Right eigenvector predicate `v ≠ 0 ∧ M *ᵥ v = μ • v`. -/
def IsEigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ) (v : Fin n → ℝ) : Prop :=
  v ≠ 0 ∧ M *ᵥ v = μ • v

/-- Nonconstant vector predicate `∃ i j, v i ≠ v j`. -/
def IsNonconstant {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i j : Fin n, v i ≠ v j

/-- Nonvanishing coordinates predicate `(S2)`: `∀ i, v i ≠ 0`. -/
def HasNoZeroCoord {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, v i ≠ 0

/-- Orthogonality to the trivial `0`-eigenvector `D_w^{1/2} 1` of `normLapSym`. -/
noncomputable def OrthogonalToTrivialSym {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (u : Fin n → ℝ) : Prop :=
  (fun i => Real.sqrt (degW G w i)) ⬝ᵥ u = 0

/-- Simple real spectrum for general (not necessarily symmetric) `n × n` real matrices:
    there exists a linearly independent eigenbasis with `n` pairwise distinct real eigenvalues. -/
def HasSimpleRealSpectrum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (μ : Fin n → ℝ) (u : Fin n → Fin n → ℝ),
    Function.Injective μ ∧ LinearIndependent ℝ u ∧ ∀ k : Fin n, IsEigenvector M (μ k) (u k)

theorem adjW_symm {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    adjW G w i j = adjW G w j i := by
  simp only [adjW]
  by_cases h : G.Adj i j
  · rw [if_pos h, if_pos (G.adj_symm h), Sym2.eq_swap]
  · have h' : ¬ G.Adj j i := fun hji => h (G.adj_symm hji)
    rw [if_neg h, if_neg h']

theorem adjW_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : (adjW G w).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, adjW_symm]

lemma normLapSym_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) (i j : Fin n) :
    normLapSym G w i j =
      (if i = j then 1 else 0) -
        (Real.sqrt (degW G w i))⁻¹ * adjW G w i j * (Real.sqrt (degW G w j))⁻¹ := by
  simp [normLapSym, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem normLapSym_isHermitian {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (w : Sym2 (Fin n) → ℝ) : (normLapSym G w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, normLapSym_apply]
  congr 1
  · by_cases hij : i = j
    · subst hij; rfl
    · rw [if_neg (Ne.symm hij), if_neg hij]
  · rw [adjW_symm G w j i]
    ring

/-- Separating predicate `(S1) ∧ (S3)` (and full `(S1) ∧ (S2) ∧ (S3)`) for a Hermitian matrix `M`,
    mirroring Definition 1.1 of `arXiv:2611.21979v1`. -/
def IsSeparatingHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsHermitian) : Prop :=
  Function.Injective hM.eigenvalues₀ ∧
  (∀ μ v, IsEigenvector M μ v → HasNoZeroCoord v) ∧
  (∀ μ v, IsEigenvector M μ v → IsNonconstant v → Function.Injective v)

/-- Weakened separating predicate requiring only `(S1)` (simple spectrum) and `(S3)` (distinct
    coordinates on nonconstant eigenvectors), dropping `(S2)`. Refuting this stronger-to-refute
    form automatically refutes the full `(S1) ∧ (S2) ∧ (S3)` predicate. -/
def IsWeaklySeparatingHermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : M.IsHermitian) : Prop :=
  Function.Injective hM.eigenvalues₀ ∧
  (∀ μ v, IsEigenvector M μ v → IsNonconstant v → Function.Injective v)

theorem IsSeparatingHermitian.toWeak {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {hM : M.IsHermitian} (h : IsSeparatingHermitian M hM) :
    IsWeaklySeparatingHermitian M hM :=
  ⟨h.1, h.2.2⟩

/-- Weakened separating predicate `(S1) ∧ (S3)` for general real matrices (`normLapRW`, `dirLapIn`). -/
def IsWeaklySeparatingGeneral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  HasSimpleRealSpectrum M ∧
  (∀ μ v, IsEigenvector M μ v → IsNonconstant v → Function.Injective v)

/-! ## Section 2: Spectral Multiplicity Characterization & Universal Operator Bridges -/

lemma eigenvalues₀_injective_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Function.Injective hA.eigenvalues₀ ↔ Function.Injective hA.eigenvalues := by
  unfold Matrix.IsHermitian.eigenvalues
  exact ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.injective_comp hA.eigenvalues₀).symm

lemma symmetric_dotProduct_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  have hT : Aᵀ = A := by
    have : Aᴴ = A := hA
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

/-- A real symmetric `n × n` matrix has `n` pairwise distinct eigenvalues (`(S1)`) if and only if
    every eigenspace has dimension at most `1`. -/
theorem hermitian_injective_iff_eigenspace_le_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    Function.Injective hA.eigenvalues₀ ↔
      ∀ (μ : ℝ) (u v : Fin n → ℝ), u ≠ 0 → A *ᵥ u = μ • u → A *ᵥ v = μ • v →
        ∃ c : ℝ, v = c • u := by
  rw [eigenvalues₀_injective_iff hA]
  constructor
  · intro hinj μ u v hu hAu hAv
    let b := hA.eigenvectorBasis
    have coeff_eq : ∀ (x : Fin n → ℝ), A *ᵥ x = μ • x →
        ∀ j : Fin n, (μ - hA.eigenvalues j) * ((b j).ofLp ⬝ᵥ x) = 0 := by
      intro x hx j
      have h1 : (b j).ofLp ⬝ᵥ (A *ᵥ x) = μ * ((b j).ofLp ⬝ᵥ x) := by
        rw [hx, dotProduct_smul, smul_eq_mul]
      have h2 : (b j).ofLp ⬝ᵥ (A *ᵥ x) = hA.eigenvalues j * ((b j).ofLp ⬝ᵥ x) := by
        rw [symmetric_dotProduct_mulVec hA, hA.mulVec_eigenvectorBasis, smul_dotProduct, smul_eq_mul]
      linarith
    have expand_vec : ∀ (x : Fin n → ℝ),
        x = ∑ j : Fin n, ((b j).ofLp ⬝ᵥ x) • (b j).ofLp := by
      intro x
      let xLp : EuclideanSpace ℝ (Fin n) := (WithLp.equiv 2 (Fin n → ℝ)).symm x
      have hsum := b.sum_repr' xLp
      ext i
      have hi : (∑ j : Fin n, inner ℝ (b j) xLp • b j).ofLp i = x i :=
        congrArg (fun z : EuclideanSpace ℝ (Fin n) => z.ofLp i) hsum
      rw [← hi]
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    have ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, (b j₀).ofLp ⬝ᵥ u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hu
      rw [expand_vec u]
      simp [hall]
    have hμ : μ = hA.eigenvalues j₀ := by
      rcases mul_eq_zero.mp (coeff_eq u hAu j₀) with h | h
      · linarith
      · exact absurd h hj₀
    have single_eq : ∀ (x : Fin n → ℝ), A *ᵥ x = μ • x →
        x = ((b j₀).ofLp ⬝ᵥ x) • (b j₀).ofLp := by
      intro x hx
      have hsum := expand_vec x
      rw [Fintype.sum_eq_single j₀] at hsum
      · exact hsum
      · intro j hjne
        have hne : hA.eigenvalues j₀ ≠ hA.eigenvalues j := fun heq => hjne (hinj heq).symm
        rcases mul_eq_zero.mp (coeff_eq x hx j) with h | h
        · exfalso; apply hne; linarith
        · simp [h]
    have hu_eq := single_eq u hAu
    have hv_eq := single_eq v hAv
    refine ⟨((b j₀).ofLp ⬝ᵥ v) / ((b j₀).ofLp ⬝ᵥ u), ?_⟩
    ext i
    have hui := congrFun hu_eq i
    have hvi := congrFun hv_eq i
    simp only [Pi.smul_apply, smul_eq_mul] at hui hvi ⊢
    rw [hvi, hui, ← mul_assoc, div_mul_cancel₀ _ hj₀]
  · intro hone i j hij
    by_contra hne
    let b := hA.eigenvectorBasis
    have hbi_ne : (b i).ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      have : b i = 0 := by ext k; exact congrFun h0 k
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    obtain ⟨c, hc⟩ := hone (hA.eigenvalues i) (b i).ofLp (b j).ofLp hbi_ne
      (hA.mulVec_eigenvectorBasis i)
      (by rw [hA.mulVec_eigenvectorBasis j, ← hij])
    have horth : inner ℝ (b i) (b j) = 0 := b.orthonormal.2 hne
    have hbj_eq : b j = c • b i := by
      ext k; exact congrFun hc k
    rw [hbj_eq, inner_smul_right, real_inner_self_eq_norm_mul_norm, b.orthonormal.1 i] at horth
    have hc0 : c = 0 := by linarith
    have hnormj : ‖b j‖ = 1 := b.orthonormal.1 j
    rw [hbj_eq, hc0, zero_smul, norm_zero] at hnormj
    norm_num at hnormj

/-- If `M` has a simple real eigenbasis (`HasSimpleRealSpectrum M`), every eigenspace is `≤ 1`-dim. -/
theorem simpleRealSpectrum_eigenspace_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hS : HasSimpleRealSpectrum M) (ν : ℝ) (x y : Fin n → ℝ)
    (hx : IsEigenvector M ν x) (hy : IsEigenvector M ν y) :
    ∃ c : ℝ, y = c • x := by
  have : Nonempty (Fin n) := by
    refine ⟨⟨0, Nat.pos_of_ne_zero ?_⟩⟩
    intro hn0
    apply hx.1
    ext i
    exact Fin.elim0 (hn0 ▸ i)
  rcases hS with ⟨μ, u, hμ_inj, hu_indep, hu_eig⟩
  let B : Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hu_indep (by simp)
  have hB_apply : ∀ k : Fin n, B k = u k := by
    intro k; simp [B]
  have coeff_zero : ∀ (z : Fin n → ℝ), M *ᵥ z = ν • z →
      ∀ k : Fin n, (ν - μ k) * B.repr z k = 0 := by
    intro z hz k
    have hsum : z = ∑ j : Fin n, B.repr z j • u j := by
      have := (B.sum_repr z).symm
      simpa [hB_apply] using this
    have hMz : M *ᵥ z = ∑ j : Fin n, (B.repr z j * μ j) • u j := by
      nth_rw 1 [hsum]
      rw [mulVec_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mulVec_smul, (hu_eig j).2, smul_smul]
    have hνz : ν • z = ∑ j : Fin n, (ν * B.repr z j) • u j := by
      nth_rw 1 [hsum]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [smul_smul]
    have heq : ∑ j : Fin n, ((ν - μ j) * B.repr z j) • u j = 0 := by
      have hdiff : ν • z - M *ᵥ z = 0 := sub_eq_zero.mpr hz.symm
      rw [hνz, hMz, ← Finset.sum_sub_distrib] at hdiff
      refine Eq.trans ?_ hdiff
      apply Finset.sum_congr rfl
      intro j _
      rw [← sub_smul]
      congr 1
      ring
    exact Fintype.linearIndependent_iff.mp hu_indep (fun j => (ν - μ j) * B.repr z j) heq k
  have ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, B.repr x k₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx.1
    have hsum := (B.sum_repr x).symm
    rw [hsum]
    simp [hall]
  have hν : ν = μ k₀ := by
    rcases mul_eq_zero.mp (coeff_zero x hx.2 k₀) with h | h
    · linarith
    · exact absurd h hk₀
  have single_repr : ∀ (z : Fin n → ℝ), M *ᵥ z = ν • z → z = B.repr z k₀ • u k₀ := by
    intro z hz
    have hsum : z = ∑ j : Fin n, B.repr z j • u j := by
      simpa [hB_apply] using (B.sum_repr z).symm
    rw [Fintype.sum_eq_single k₀] at hsum
    · exact hsum
    · intro j hjne
      have hne : μ k₀ ≠ μ j := fun heq => hjne (hμ_inj heq).symm
      rcases mul_eq_zero.mp (coeff_zero z hz j) with h | h
      · exfalso; apply hne; linarith
      · simp [h]
  have hx_eq := single_repr x hx.2
  have hy_eq := single_repr y hy.2
  refine ⟨B.repr y k₀ / B.repr x k₀, ?_⟩
  ext i
  have hxi := congrFun hx_eq i
  have hyi := congrFun hy_eq i
  simp only [Pi.smul_apply, smul_eq_mul] at hxi hyi ⊢
  rw [hyi, hxi, ← mul_assoc, div_mul_cancel₀ _ hk₀]

/-- Every vertex in a connected graph on `n ≥ 2` vertices with positive edge weights has
    strictly positive weighted degree. -/
theorem degW_pos {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hconn : G.Connected) {w : Sym2 (Fin n) → ℝ} (hw : PosWeights G w) (i : Fin n) :
    0 < degW G w i := by
  have ⟨j, hij⟩ : ∃ j : Fin n, j ≠ i := by
    by_cases hi0 : i.val = 0
    · refine ⟨⟨1, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp at this; omega
    · refine ⟨⟨0, by omega⟩, ?_⟩
      intro h; have := congrArg Fin.val h; simp at this; omega
  obtain ⟨p⟩ := hconn i j
  have hne_nil : ¬ p.Nil := by
    intro hnil
    exact hij (SimpleGraph.Walk.Nil.eq hnil).symm
  have hadj : G.Adj i (p.snd) := p.adj_snd hne_nil
  have hnonneg : ∀ k : Fin n, 0 ≤ adjW G w i k := by
    intro k; simp only [adjW]
    split_ifs with h
    · exact le_of_lt (hw i k h)
    · exact le_rfl
  calc 0 < adjW G w i p.snd := by simp [adjW, hadj, hw i p.snd hadj]
    _ ≤ ∑ k : Fin n, adjW G w i k :=
        Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ p.snd)

/-- Universal correspondence between `ker (adjW G w)` and the `1`-eigenspace of `normLapRW G w`. -/
theorem eig_normLapRW_one_iff_ker_adjW {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {w : Sym2 (Fin n) → ℝ} (hw : PosWeights G w) (f : Fin n → ℝ) :
    (normLapRW G w) *ᵥ f = (1 : ℝ) • f ↔ (adjW G w) *ᵥ f = 0 := by
  have hdeg : ∀ i : Fin n, degW G w i ≠ 0 := fun i => ne_of_gt (degW_pos hn hconn hw i)
  constructor
  · intro hf
    ext i
    have hi := congrFun hf i
    simp only [normLapRW, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, one_smul] at hi
    rw [← mulVec_mulVec, mulVec_diagonal] at hi
    have hmul : (degW G w i)⁻¹ * ((adjW G w *ᵥ f) i) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hinv | hval
    · exact absurd (inv_eq_zero.mp hinv) (hdeg i)
    · exact hval
  · intro hf
    ext i
    have hi : (adjW G w *ᵥ f) i = 0 := congrFun hf i
    simp only [normLapRW, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, one_smul]
    rw [← mulVec_mulVec, mulVec_diagonal, hi, mul_zero, sub_zero]

/-- Every nonzero `0`-eigenvector of `adjW G w` on a connected graph (`n ≥ 2`, `w > 0`) is
    strictly nonconstant. -/
theorem ker_adjW_isNonconstant {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {w : Sym2 (Fin n) → ℝ} (hw : PosWeights G w) {f : Fin n → ℝ}
    (hf_ne : f ≠ 0) (hf_ker : (adjW G w) *ᵥ f = 0) :
    IsNonconstant f := by
  by_contra hconst
  unfold IsNonconstant at hconst
  push Not at hconst
  let i₀ : Fin n := ⟨0, by omega⟩
  have hall : ∀ j : Fin n, f j = f i₀ := fun j => hconst j i₀
  have hrow0 : (adjW G w *ᵥ f) i₀ = degW G w i₀ * f i₀ := by
    simp only [mulVec, dotProduct, degW]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [hall j]
  have hzero : (adjW G w *ᵥ f) i₀ = 0 := congrFun hf_ker i₀
  rw [hrow0] at hzero
  have hd_pos := degW_pos hn hconn hw i₀
  have hfi0 : f i₀ = 0 := by
    rcases mul_eq_zero.mp hzero with hd | hf0
    · linarith
    · exact hf0
  apply hf_ne
  ext j
  rw [hall j, hfi0]
  rfl

/-- Universal correspondence between `ker (adjW G w)` and the `1`-eigenspace of `normLapSym G w`:
    `u` is a `1`-eigenvector of `normLapSym G w` iff `D_w^{-1/2} u` lies in `ker (adjW G w) \ {0}`,
    preserving zero coordinates, nonconstancy, and orthogonality to `D_w^{1/2} 1`. -/
theorem normLapSym_one_eigenvector_of_ker_adjW {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    {w : Sym2 (Fin n) → ℝ} (hw : PosWeights G w) {f : Fin n → ℝ}
    (hf_ne : f ≠ 0) (hf_ker : (adjW G w) *ᵥ f = 0) :
    let u : Fin n → ℝ := fun i => Real.sqrt (degW G w i) * f i
    IsEigenvector (normLapSym G w) 1 u ∧
      IsNonconstant u ∧
      OrthogonalToTrivialSym G w u ∧
      (∀ i : Fin n, u i = 0 ↔ f i = 0) := by
  intro u
  have hsqrt_pos : ∀ i : Fin n, 0 < Real.sqrt (degW G w i) :=
    fun i => Real.sqrt_pos.mpr (degW_pos hn hconn hw i)
  have hsqrt_ne : ∀ i : Fin n, Real.sqrt (degW G w i) ≠ 0 :=
    fun i => ne_of_gt (hsqrt_pos i)
  have hzero_iff : ∀ i : Fin n, u i = 0 ↔ f i = 0 := by
    intro i
    simp only [u, mul_eq_zero]
    exact ⟨fun h => h.resolve_left (hsqrt_ne i), fun h => Or.inr h⟩
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hf_ne
    ext i
    exact (hzero_iff i).mp (congrFun hu0 i)
  have hscale : (Matrix.diagonal fun i => (Real.sqrt (degW G w i))⁻¹) *ᵥ u = f := by
    ext i
    rw [mulVec_diagonal]
    exact inv_mul_cancel_left₀ (hsqrt_ne i) (f i)
  have hu_eig : (normLapSym G w) *ᵥ u = (1 : ℝ) • u := by
    ext i
    simp only [normLapSym, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, one_smul]
    rw [← mulVec_mulVec, ← mulVec_mulVec, hscale, hf_ker, mulVec_zero, Pi.zero_apply, sub_zero]
  have hu_orth : OrthogonalToTrivialSym G w u := by
    unfold OrthogonalToTrivialSym
    simp only [dotProduct, u]
    have hsq : ∀ i : Fin n,
        Real.sqrt (degW G w i) * (Real.sqrt (degW G w i) * f i) = degW G w i * f i := by
      intro i
      rw [← mul_assoc, Real.mul_self_sqrt (le_of_lt (degW_pos hn hconn hw i))]
    simp_rw [hsq]
    unfold degW
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol : ∀ j : Fin n, ∑ i : Fin n, adjW G w i j * f i = (adjW G w *ᵥ f) j := by
      intro j
      simp only [mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      rw [adjW_symm G w i j]
    have hz : ∀ j : Fin n, (adjW G w *ᵥ f) j = 0 := congrFun hf_ker
    simp_rw [hcol, hz, Finset.sum_const_zero]
  have hu_nonconst : IsNonconstant u := by
    by_contra hconst
    unfold IsNonconstant at hconst
    push Not at hconst
    let i₀ : Fin n := ⟨0, by omega⟩
    have hall : ∀ i : Fin n, u i = u i₀ := fun i => hconst i i₀
    have hsum_pos : 0 < ∑ i : Fin n, Real.sqrt (degW G w i) :=
      Finset.sum_pos (fun i _ => hsqrt_pos i) ⟨i₀, Finset.mem_univ i₀⟩
    have horth := hu_orth
    unfold OrthogonalToTrivialSym at horth
    simp only [dotProduct] at horth
    have hfactor : (∑ i : Fin n, Real.sqrt (degW G w i) * u i) =
        (∑ i : Fin n, Real.sqrt (degW G w i)) * u i₀ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hall i]
    rw [hfactor] at horth
    have hui0 : u i₀ = 0 := by
      rcases mul_eq_zero.mp horth with hs | hu0
      · linarith
      · exact hu0
    apply hu_ne
    ext i
    rw [hall i, hui0]
    rfl
  exact ⟨⟨hu_ne, hu_eig⟩, hu_nonconst, hu_orth, hzero_iff⟩

/-- **Universal Bipartite Random-Walk Obstruction (All `n ≥ 3`, All `w > 0`):**
    For *every* connected bipartite graph `G` on `n ≥ 3` vertices and *every* positive edge-weight
    vector `w`, the bipartition sign vector `χ ∈ {+1, -1}^V` is a nonconstant `2`-eigenvector of
    `normLapRW G w` whose coordinates are not pairwise distinct (`¬ Function.Injective χ`). -/
theorem bipartite_normLapRW_universal_failure {n : ℕ} (hn : 3 ≤ n)
    {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] (hconn : G.Connected)
    (part : Fin n → Bool) (hbip : ∀ i j : Fin n, G.Adj i j → part i ≠ part j)
    {w : Sym2 (Fin n) → ℝ} (hw : PosWeights G w) :
    let χ : Fin n → ℝ := fun i => if part i then 1 else -1
    IsEigenvector (normLapRW G w) 2 χ ∧ IsNonconstant χ ∧ ¬ Function.Injective χ := by
  intro χ
  have hdeg_ne : ∀ i : Fin n, degW G w i ≠ 0 :=
    fun i => ne_of_gt (degW_pos (by omega) hconn hw i)
  have hχ_ne : χ ≠ 0 := by
    intro h0
    have h00 := congrFun h0 ⟨0, by omega⟩
    simp only [χ, Pi.zero_apply] at h00
    split_ifs at h00 <;> norm_num at h00
  have hAχ : ∀ i : Fin n, (adjW G w *ᵥ χ) i = -(degW G w i * χ i) := by
    intro i
    simp only [mulVec, dotProduct, degW]
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [adjW]
    split_ifs with hadj
    · have hne := hbip i j hadj
      cases hp : part i <;> cases hq : part j
      · exact absurd (hp.trans hq.symm) hne
      · simp [χ, hp, hq]
      · simp [χ, hp, hq]
      · exact absurd (hp.trans hq.symm) hne
    · simp
  have hχ_eig : (normLapRW G w) *ᵥ χ = (2 : ℝ) • χ := by
    ext i
    simp only [normLapRW, sub_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mulVec_mulVec, mulVec_diagonal, hAχ i, mul_neg, inv_mul_cancel_left₀ (hdeg_ne i)]
    ring
  have hχ_nonconst : IsNonconstant χ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    obtain ⟨p⟩ := hconn i₀ i₁
    have hne_nil : ¬ p.Nil := by
      intro hnil
      have heq := SimpleGraph.Walk.Nil.eq hnil
      have := congrArg Fin.val heq
      simp [i₀, i₁] at this
    have hadj : G.Adj i₀ p.snd := p.adj_snd hne_nil
    refine ⟨i₀, p.snd, ?_⟩
    have hne := hbip i₀ p.snd hadj
    cases hp : part i₀ <;> cases hq : part p.snd
    · exact absurd (hp.trans hq.symm) hne
    · simp [χ, hp, hq]; norm_num
    · simp [χ, hp, hq]; norm_num
    · exact absurd (hp.trans hq.symm) hne
  have hχ_not_inj : ¬ Function.Injective χ := by
    intro hinj
    have hpart_inj : Function.Injective part := by
      intro i j hij
      apply hinj
      simp [χ, hij]
    have hcard := Fintype.card_le_of_injective part hpart_inj
    simp only [Fintype.card_fin, Fintype.card_bool] at hcard
    omega
  exact ⟨⟨hχ_ne, hχ_eig⟩, hχ_nonconst, hχ_not_inj⟩

/-! ## Section 3: Concrete Graph Families (`K13`, `P5`, `K23`, `K23PlusEdge`) -/

/-! ### 3A. Claw Graph `K_{1,3}` on `Fin 4`: Universal Multiplicity `≥ 2` (`(S1)` Fails) -/

/-- The claw graph `K_{1,3}` on `Fin 4` with center `0` and leaves `1, 2, 3`. -/
def K13 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h0, hne⟩ | ⟨h0, hne⟩ <;> exact hne h0⟩

instance : DecidableRel K13.Adj := fun i j => by unfold K13; infer_instance

theorem K13_connected : K13.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv; exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, hv⟩)

/-- **Part (1) & (2) on `K_{1,3}`:** For *every* positive edge-weight vector `w` on `K_{1,3}`,
    simple spectrum `(S1)` fails simultaneously for `adjW K13 w`, `normLapSym K13 w`, and
    `normLapRW K13 w`. -/
theorem K13_universal_mul_eigenvalue {w : Sym2 (Fin 4) → ℝ} (hw : PosWeights K13 w) :
    ¬ Function.Injective (adjW_isHermitian K13 w).eigenvalues₀ ∧
    ¬ Function.Injective (normLapSym_isHermitian K13 w).eigenvalues₀ ∧
    ¬ HasSimpleRealSpectrum (normLapRW K13 w) := by
  have hw1 : 0 < w s(0, 1) := hw 0 1 (Or.inl ⟨rfl, by decide⟩)
  have hw2 : 0 < w s(0, 2) := hw 0 2 (Or.inl ⟨rfl, by decide⟩)
  have hw3 : 0 < w s(0, 3) := hw 0 3 (Or.inl ⟨rfl, by decide⟩)
  let f₁ : Fin 4 → ℝ := ![0, w s(0, 2), -w s(0, 1), 0]
  let f₂ : Fin 4 → ℝ := ![0, w s(0, 3), 0, -w s(0, 1)]
  have hf₁_ne : f₁ ≠ 0 := by
    intro h0; have := congrFun h0 2; simp [f₁] at this; linarith
  have hf₂_ne : f₂ ≠ 0 := by
    intro h0; have := congrFun h0 3; simp [f₂] at this; linarith
  have hf₁_ker : (adjW K13 w) *ᵥ f₁ = 0 := by
    ext i
    fin_cases i
    · simp [f₁, adjW, K13, mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [f₁, adjW, K13, mulVec, dotProduct]
    · simp [f₁, adjW, K13, mulVec, dotProduct]
    · simp [f₁, adjW, K13, mulVec, dotProduct]
  have hf₂_ker : (adjW K13 w) *ᵥ f₂ = 0 := by
    ext i
    fin_cases i
    · simp [f₂, adjW, K13, mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [f₂, adjW, K13, mulVec, dotProduct]
    · simp [f₂, adjW, K13, mulVec, dotProduct]
    · simp [f₂, adjW, K13, mulVec, dotProduct]
  have hindep : ∀ c : ℝ, f₂ ≠ c • f₁ := by
    intro c hc
    have h3 := congrFun hc 3
    simp [f₁, f₂] at h3
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hinj
    obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (adjW_isHermitian K13 w)).mp
      hinj 0 f₁ f₂ hf₁_ne (by simp [hf₁_ker]) (by simp [hf₂_ker])
    exact hindep c hc
  · intro hinj
    have ⟨he₁, _, _, hz₁⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K13_connected hw hf₁_ne hf₁_ker
    have ⟨he₂, _, _, hz₂⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K13_connected hw hf₂_ne hf₂_ker
    obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (normLapSym_isHermitian K13 w)).mp
      hinj 1 _ _ he₁.1 he₁.2 he₂.2
    have h3 := congrFun hc 3
    simp only [Pi.smul_apply, smul_eq_mul] at h3
    have hu1_3 : (Real.sqrt (degW K13 w 3) * f₁ 3) = 0 := (hz₁ 3).mpr rfl
    rw [hu1_3, mul_zero] at h3
    have hf2_3 : f₂ 3 = 0 := (hz₂ 3).mp h3
    simp [f₂] at hf2_3
    linarith
  · intro hS
    have hrw₁ : IsEigenvector (normLapRW K13 w) 1 f₁ :=
      ⟨hf₁_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K13_connected hw f₁).mpr hf₁_ker⟩
    have hrw₂ : IsEigenvector (normLapRW K13 w) 1 f₂ :=
      ⟨hf₂_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K13_connected hw f₂).mpr hf₂_ker⟩
    obtain ⟨c, hc⟩ := simpleRealSpectrum_eigenspace_le_one hS 1 f₁ f₂ hrw₁ hrw₂
    exact hindep c hc

/-! ### 3B. Path Graph `P_5` on `Fin 5`: Simple Spectrum Everywhere, Forced Zeros `1, 3` -/

/-- The 5-vertex path graph `0 - 1 - 2 - 3 - 4` on `Fin 5`. -/
def P5 : SimpleGraph (Fin 5) where
  Adj i j := i.val + 1 = j.val ∨ j.val + 1 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel P5.Adj := fun i j => by unfold P5; infer_instance

theorem P5_connected : P5.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h01 : P5.Reachable 0 1 := SimpleGraph.Adj.reachable (by decide)
  have h12 : P5.Reachable 1 2 := SimpleGraph.Adj.reachable (by decide)
  have h23 : P5.Reachable 2 3 := SimpleGraph.Adj.reachable (by decide)
  have h34 : P5.Reachable 3 4 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h01
  · exact h01.trans h12
  · exact (h01.trans h12).trans h23
  · exact ((h01.trans h12).trans h23).trans h34

/-- Any symmetric Jacobi tridiagonal matrix on `Fin 5` with nonzero off-diagonals `M i (i+1) ≠ 0`
    has simple spectrum (`Function.Injective hM.eigenvalues₀`), because `x 0 = 0` forces `x = 0`
    on every eigenspace. -/
lemma tridiag5_simple_spectrum {M : Matrix (Fin 5) (Fin 5) ℝ} (hM : M.IsHermitian)
    (h01 : M 0 1 ≠ 0) (h12 : M 1 2 ≠ 0) (h23 : M 2 3 ≠ 0) (h34 : M 3 4 ≠ 0)
    (hz02 : M 0 2 = 0) (hz03 : M 0 3 = 0) (hz04 : M 0 4 = 0)
    (hz13 : M 1 3 = 0) (hz14 : M 1 4 = 0) (hz24 : M 2 4 = 0) :
    Function.Injective hM.eigenvalues₀ := by
  rw [hermitian_injective_iff_eigenspace_le_one hM]
  have hT : Mᵀ = M := by
    have : Mᴴ = M := hM
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have hsym : ∀ i j, M i j = M j i := fun i j => by
    have := congrFun (congrFun hT j) i
    simpa [Matrix.transpose_apply] using this
  have zero_of_x0 : ∀ (μ : ℝ) (x : Fin 5 → ℝ), M *ᵥ x = μ • x → x 0 = 0 → x = 0 := by
    intro μ x hx hx0
    have r0 := congrFun hx 0
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
      hx0, hz02, hz03, hz04, zero_mul, mul_zero, add_zero, zero_add] at r0
    have hx1 : x 1 = 0 := (mul_eq_zero.mp r0).resolve_left h01
    have r1 := congrFun hx 1
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
      hx0, hx1, hz13, hz14, zero_mul, mul_zero, add_zero, zero_add] at r1
    have hx2 : x 2 = 0 := (mul_eq_zero.mp r1).resolve_left h12
    have r2 := congrFun hx 2
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
      hx0, hx1, hx2, hz24, zero_mul, mul_zero, add_zero, zero_add] at r2
    have hx3 : x 3 = 0 := (mul_eq_zero.mp r2).resolve_left h23
    have r3 := congrFun hx 3
    simp only [mulVec, dotProduct, Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul,
      hx0, hx1, hx2, hx3, mul_zero, add_zero, zero_add] at r3
    have hx4 : x 4 = 0 := (mul_eq_zero.mp r3).resolve_left h34
    have _ := hsym
    ext k; fin_cases k <;> assumption
  intro μ u v hu hMu hMv
  have hu0 : u 0 ≠ 0 := fun h0 => hu (zero_of_x0 μ u hMu h0)
  let c := v 0 / u 0
  refine ⟨c, ?_⟩
  have hdiff_eig : M *ᵥ (v - c • u) = μ • (v - c • u) := by
    rw [mulVec_sub, mulVec_smul, hMv, hMu, smul_sub, smul_comm]
  have hdiff0 : (v - c • u) 0 = 0 := by
    simp [c, div_mul_cancel₀ _ hu0]
  exact sub_eq_zero.mp (zero_of_x0 μ (v - c • u) hdiff_eig hdiff0)

/-- **Part (1) & (2) on `P_5` (`∀ w > 0`):**
    For *every* positive edge-weight vector `w` on `P_5`:
    1. Both `adjW P5 w` and `normLapSym P5 w` have strictly simple spectrum (`(S1)` holds everywhere!).
    2. `adjW P5 w` has a nonconstant `0`-eigenvector `f` with `f 1 = 0 ∧ f 3 = 0`.
    3. `normLapSym P5 w` has a nonconstant `1`-eigenvector `u` orthogonal to `D_w^{1/2} 1` with
       `u 1 = 0 ∧ u 3 = 0`.
    4. `normLapRW P5 w` has a nonconstant `1`-eigenvector `f` with `f 1 = 0 ∧ f 3 = 0`.
    Consequently, `(S2)` and `(S3)` BOTH fail identically for all `w ∈ (0, ∞)^4`. -/
theorem P5_universal_failure {w : Sym2 (Fin 5) → ℝ} (hw : PosWeights P5 w) :
    Function.Injective (adjW_isHermitian P5 w).eigenvalues₀ ∧
    Function.Injective (normLapSym_isHermitian P5 w).eigenvalues₀ ∧
    (∃ f, IsEigenvector (adjW P5 w) 0 f ∧ IsNonconstant f ∧ f 1 = 0 ∧ f 3 = 0) ∧
    (∃ u, IsEigenvector (normLapSym P5 w) 1 u ∧ IsNonconstant u ∧
          OrthogonalToTrivialSym P5 w u ∧ u 1 = 0 ∧ u 3 = 0) ∧
    (∃ f, IsEigenvector (normLapRW P5 w) 1 f ∧ IsNonconstant f ∧ f 1 = 0 ∧ f 3 = 0) := by
  have hw01 : 0 < w s(0, 1) := hw 0 1 (by decide)
  have hw12 : 0 < w s(1, 2) := hw 1 2 (by decide)
  have hw23 : 0 < w s(2, 3) := hw 2 3 (by decide)
  have hw34 : 0 < w s(3, 4) := hw 3 4 (by decide)
  have hsqrt_pos : ∀ i : Fin 5, 0 < Real.sqrt (degW P5 w i) :=
    fun i => Real.sqrt_pos.mpr (degW_pos (by decide) P5_connected hw i)
  have hadj_simp : Function.Injective (adjW_isHermitian P5 w).eigenvalues₀ := by
    apply tridiag5_simple_spectrum (adjW_isHermitian P5 w)
    · simp [adjW, P5]; linarith
    · simp [adjW, P5]; linarith
    · simp [adjW, P5]; linarith
    · simp [adjW, P5]; linarith
    all_goals simp [adjW, P5]
  have hsym_simp : Function.Injective (normLapSym_isHermitian P5 w).eigenvalues₀ := by
    have offdiag_entry : ∀ i j : Fin 5, i ≠ j →
        normLapSym P5 w i j =
          -((Real.sqrt (degW P5 w i))⁻¹ * adjW P5 w i j * (Real.sqrt (degW P5 w j))⁻¹) := by
      intro i j hij
      rw [normLapSym_apply, if_neg hij, zero_sub]
    apply tridiag5_simple_spectrum (normLapSym_isHermitian P5 w)
    · rw [offdiag_entry 0 1 (by decide)]
      have hpos : 0 < (Real.sqrt (degW P5 w 0))⁻¹ * adjW P5 w 0 1 * (Real.sqrt (degW P5 w 1))⁻¹ := by
        have ha : 0 < adjW P5 w 0 1 := by simp [adjW, P5]; exact hw01
        have h0 := hsqrt_pos 0
        have h1 := hsqrt_pos 1
        positivity
      linarith
    · rw [offdiag_entry 1 2 (by decide)]
      have hpos : 0 < (Real.sqrt (degW P5 w 1))⁻¹ * adjW P5 w 1 2 * (Real.sqrt (degW P5 w 2))⁻¹ := by
        have ha : 0 < adjW P5 w 1 2 := by simp [adjW, P5]; exact hw12
        have h1 := hsqrt_pos 1
        have h2 := hsqrt_pos 2
        positivity
      linarith
    · rw [offdiag_entry 2 3 (by decide)]
      have hpos : 0 < (Real.sqrt (degW P5 w 2))⁻¹ * adjW P5 w 2 3 * (Real.sqrt (degW P5 w 3))⁻¹ := by
        have ha : 0 < adjW P5 w 2 3 := by simp [adjW, P5]; exact hw23
        have h2 := hsqrt_pos 2
        have h3 := hsqrt_pos 3
        positivity
      linarith
    · rw [offdiag_entry 3 4 (by decide)]
      have hpos : 0 < (Real.sqrt (degW P5 w 3))⁻¹ * adjW P5 w 3 4 * (Real.sqrt (degW P5 w 4))⁻¹ := by
        have ha : 0 < adjW P5 w 3 4 := by simp [adjW, P5]; exact hw34
        have h3 := hsqrt_pos 3
        have h4 := hsqrt_pos 4
        positivity
      linarith
    · rw [offdiag_entry 0 2 (by decide)]; simp [adjW, P5]
    · rw [offdiag_entry 0 3 (by decide)]; simp [adjW, P5]
    · rw [offdiag_entry 0 4 (by decide)]; simp [adjW, P5]
    · rw [offdiag_entry 1 3 (by decide)]; simp [adjW, P5]
    · rw [offdiag_entry 1 4 (by decide)]; simp [adjW, P5]
    · rw [offdiag_entry 2 4 (by decide)]; simp [adjW, P5]
  let f : Fin 5 → ℝ := ![w s(1, 2) * w s(3, 4), 0, -w s(0, 1) * w s(3, 4), 0, w s(0, 1) * w s(2, 3)]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h00 := congrFun h0 0
    simp only [f, Matrix.cons_val_zero, Pi.zero_apply] at h00
    nlinarith
  have hf_ker : (adjW P5 w) *ᵥ f = 0 := by
    have hs10 : s((1 : Fin 5), 0) = s(0, 1) := Sym2.eq_swap
    have hs21 : s((2 : Fin 5), 1) = s(1, 2) := Sym2.eq_swap
    have hs32 : s((3 : Fin 5), 2) = s(2, 3) := Sym2.eq_swap
    have hs43 : s((4 : Fin 5), 3) = s(3, 4) := Sym2.eq_swap
    ext i
    fin_cases i <;>
      simp [f, adjW, P5, mulVec, dotProduct, Fin.sum_univ_five, hs10, hs21, hs32, hs43] <;> ring
  have hf_nc : IsNonconstant f := ker_adjW_isNonconstant (by decide) P5_connected hw hf_ne hf_ker
  have ⟨hu_eig, hu_nc, hu_orth, hu_zero⟩ :=
    normLapSym_one_eigenvector_of_ker_adjW (by decide) P5_connected hw hf_ne hf_ker
  have hfrw_eig : IsEigenvector (normLapRW P5 w) 1 f :=
    ⟨hf_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) P5_connected hw f).mpr hf_ker⟩
  refine ⟨hadj_simp, hsym_simp, ?_, ?_, ?_⟩
  · exact ⟨f, ⟨hf_ne, by simp [hf_ker]⟩, hf_nc, rfl, rfl⟩
  · exact ⟨_, hu_eig, hu_nc, hu_orth, (hu_zero 1).mpr rfl, (hu_zero 3).mpr rfl⟩
  · exact ⟨f, hfrw_eig, hf_nc, rfl, rfl⟩

/-! ### 3C. 2-Connected Bipartite `K_{2,3}` and 2-Connected Non-Bipartite `K_{2,3} + e` -/

/-- Complete bipartite graph `K_{2,3}` on `Fin 5` with parts `{0, 1}` and `{2, 3, 4}`. -/
def K23 : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel K23.Adj := fun i j => by unfold K23; infer_instance

/-- The 2-connected **non-bipartite** graph `K_{2,3} + e = K_2 ∨ K̄_3` obtained by adding edge `{0,1}`
    to `K_{2,3}`. -/
def K23PlusEdge : SimpleGraph (Fin 5) where
  Adj i j := K23.Adj i j ∨ (i.val < 2 ∧ j.val < 2 ∧ i ≠ j)
  symm := ⟨fun _ _ h => by
    rcases h with h1 | ⟨hi, hj, hne⟩
    · exact Or.inl (K23.adj_symm h1)
    · exact Or.inr ⟨hj, hi, hne.symm⟩⟩
  loopless := ⟨fun i h => by
    rcases h with h1 | ⟨_, _, hne⟩
    · exact K23.loopless.irrefl i h1
    · exact hne rfl⟩

instance : DecidableRel K23PlusEdge.Adj := fun i j => by unfold K23PlusEdge; infer_instance

theorem K23_connected : K23.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  have h02 : K23.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide)
  have h21 : K23.Reachable 2 1 := SimpleGraph.Adj.reachable (by decide)
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact h02.trans h21
  · exact h02
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)

theorem K23PlusEdge_connected : K23PlusEdge.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v => ?_⟩
  fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)
  · exact SimpleGraph.Adj.reachable (by decide)

/-- Vertex 2-connectivity: deleting any single vertex `k` leaves all remaining vertices reachable
    through vertices `≠ k`. -/
def IsTwoVertexConnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  3 ≤ n ∧ ∀ k : Fin n, (G.induce {v : Fin n | v ≠ k}).Connected

theorem K23_isTwoVertexConnected : IsTwoVertexConnected K23 := by
  refine ⟨by decide, fun k => ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  fin_cases k
  · refine ⟨⟨1, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact absurd rfl hv
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact absurd rfl hv
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    have h03 : (K23.induce {x : Fin 5 | x ≠ 2}).Reachable ⟨0, by decide⟩ ⟨3, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    have h31 : (K23.induce {x : Fin 5 | x ≠ 2}).Reachable ⟨3, by decide⟩ ⟨1, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h03.trans h31
    · exact absurd rfl hv
    · exact h03
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    have h02 : (K23.induce {x : Fin 5 | x ≠ 3}).Reachable ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    have h21 : (K23.induce {x : Fin 5 | x ≠ 3}).Reachable ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h02.trans h21
    · exact h02
    · exact absurd rfl hv
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    have h02 : (K23.induce {x : Fin 5 | x ≠ 4}).Reachable ⟨0, by decide⟩ ⟨2, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    have h21 : (K23.induce {x : Fin 5 | x ≠ 4}).Reachable ⟨2, by decide⟩ ⟨1, by decide⟩ :=
      SimpleGraph.Adj.reachable (by decide)
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact h02.trans h21
    · exact h02
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact absurd rfl hv

theorem K23PlusEdge_isTwoVertexConnected : IsTwoVertexConnected K23PlusEdge := by
  refine ⟨by decide, fun k => ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  fin_cases k
  · refine ⟨⟨1, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact absurd rfl hv
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact absurd rfl hv
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact absurd rfl hv
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact absurd rfl hv
    · exact SimpleGraph.Adj.reachable (by decide +revert)
  · refine ⟨⟨0, by decide⟩, fun ⟨v, hv⟩ => ?_⟩
    fin_cases v
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact SimpleGraph.Adj.reachable (by decide +revert)
    · exact absurd rfl hv

/-- `K_{2,3} + e` is genuinely **non-bipartite** (contains triangle `0 - 1 - 2 - 0`). -/
theorem K23PlusEdge_not_bipartite : ¬ K23PlusEdge.IsBipartite := by
  intro ⟨f⟩
  have h01 : f 0 ≠ f 1 := f.valid (by decide)
  have h12 : f 1 ≠ f 2 := f.valid (by decide)
  have h02 : f 0 ≠ f 2 := f.valid (by decide)
  have htwo : ∀ c : Fin 2, c = 0 ∨ c = 1 := fun c => by fin_cases c <;> simp
  rcases htwo (f 0) with e0 | e0 <;>
    rcases htwo (f 1) with e1 | e1 <;>
    rcases htwo (f 2) with e2 | e2 <;> simp_all

/-- Core algebraic kernel dichotomy shared by both `K_{2,3}` and `K_{2,3} + e`:
    for *any* graph `G` on `Fin 5` whose adjacency between `{0, 1}` and `{2, 3, 4}` equals `K_{2,3}`
    and which has no edges inside `{2, 3, 4}`, every positive weighting `w` satisfies:
    either `ker (adjW G w)` has two linearly independent vectors (`(S1)` fails),
    or `ker (adjW G w)` contains a nonzero vector `f` with `f 0 = 0 ∧ f 1 = 0` (`(S2)` & `(S3)` fail). -/
lemma k23_type_kernel_dichotomy {G : SimpleGraph (Fin 5)} [DecidableRel G.Adj]
    (hcross0 : ∀ j : Fin 5, 2 ≤ j.val → G.Adj 0 j)
    (hcross1 : ∀ j : Fin 5, 2 ≤ j.val → G.Adj 1 j)
    (hindep : ∀ i j : Fin 5, 2 ≤ i.val → 2 ≤ j.val → ¬ G.Adj i j)
    {w : Sym2 (Fin 5) → ℝ} (hw : PosWeights G w) :
    (∃ f₁ f₂ : Fin 5 → ℝ, f₁ ≠ 0 ∧ (adjW G w) *ᵥ f₁ = 0 ∧ (adjW G w) *ᵥ f₂ = 0 ∧
        ∀ c : ℝ, f₂ ≠ c • f₁) ∨
    (∃ f : Fin 5 → ℝ, f ≠ 0 ∧ (adjW G w) *ᵥ f = 0 ∧ f 0 = 0 ∧ f 1 = 0) := by
  let b02 := w s(0, 2); let b03 := w s(0, 3); let b04 := w s(0, 4)
  let b12 := w s(1, 2); let b13 := w s(1, 3); let b14 := w s(1, 4)
  have hb02 : 0 < b02 := hw 0 2 (hcross0 2 (by decide))
  let fCross : Fin 5 → ℝ :=
    ![0, 0, b03 * b14 - b04 * b13, b04 * b12 - b02 * b14, b02 * b13 - b03 * b12]
  have mulVec_vanish_01 : ∀ (g : Fin 5 → ℝ), g 0 = 0 → g 1 = 0 →
      b02 * g 2 + b03 * g 3 + b04 * g 4 = 0 →
      b12 * g 2 + b13 * g 3 + b14 * g 4 = 0 →
      (adjW G w) *ᵥ g = 0 := by
    intro g hg0 hg1 hr0 hr1
    have r0 : (adjW G w *ᵥ g) 0 = 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_five, hg0, hg1, mul_zero, zero_add, adjW,
        if_pos (hcross0 2 (by decide)), if_pos (hcross0 3 (by decide)),
        if_pos (hcross0 4 (by decide))]
      exact hr0
    have r1 : (adjW G w *ᵥ g) 1 = 0 := by
      simp only [mulVec, dotProduct, Fin.sum_univ_five, hg0, hg1, mul_zero, zero_add, adjW,
        if_pos (hcross1 2 (by decide)), if_pos (hcross1 3 (by decide)),
        if_pos (hcross1 4 (by decide))]
      exact hr1
    have r2 : (adjW G w *ᵥ g) 2 = 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_five, hg0, hg1, adjW,
        hindep 2 3 (by decide) (by decide), hindep 2 4 (by decide) (by decide)]
    have r3 : (adjW G w *ᵥ g) 3 = 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_five, hg0, hg1, adjW,
        hindep 3 2 (by decide) (by decide), hindep 3 4 (by decide) (by decide)]
    have r4 : (adjW G w *ᵥ g) 4 = 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_five, hg0, hg1, adjW,
        hindep 4 2 (by decide) (by decide), hindep 4 3 (by decide) (by decide)]
    ext i
    fin_cases i
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
  by_cases hne : fCross ≠ 0
  · right
    refine ⟨fCross, hne, ?_, rfl, rfl⟩
    apply mulVec_vanish_01 fCross rfl rfl
    · simp [fCross]; ring
    · simp [fCross]; ring
  · push Not at hne
    left
    have hm4 := congrFun hne 4
    have hm3 := congrFun hne 3
    simp [fCross] at hm4 hm3
    let f₁ : Fin 5 → ℝ := ![0, 0, b03, -b02, 0]
    let f₂ : Fin 5 → ℝ := ![0, 0, b04, 0, -b02]
    have hf₁_ne : f₁ ≠ 0 := by
      intro h0; have := congrFun h0 3; simp [f₁] at this; linarith
    have hf₁_ker : (adjW G w) *ᵥ f₁ = 0 := by
      apply mulVec_vanish_01 f₁ rfl rfl
      · simp [f₁]; ring
      · simp [f₁]; nlinarith
    have hf₂_ker : (adjW G w) *ᵥ f₂ = 0 := by
      apply mulVec_vanish_01 f₂ rfl rfl
      · simp [f₂]; ring
      · simp [f₂]; nlinarith
    have hindep_vec : ∀ c : ℝ, f₂ ≠ c • f₁ := by
      intro c hc
      have h4 := congrFun hc 4
      simp [f₁, f₂] at h4
      linarith
    exact ⟨f₁, f₂, hf₁_ne, hf₁_ker, hf₂_ker, hindep_vec⟩

/-- **Universal Failure on 2-Connected `K_{2,3}` (`∀ w > 0`):**
    No positive edge-weight vector on `K_{2,3}` satisfies even the weakened `(S1) ∧ (S3)`
    separating condition for `adjW`, `normLapSym`, or `normLapRW`. -/
theorem K23_universal_failure {w : Sym2 (Fin 5) → ℝ} (hw : PosWeights K23 w) :
    ¬ IsWeaklySeparatingHermitian (adjW K23 w) (adjW_isHermitian K23 w) ∧
    ¬ IsWeaklySeparatingHermitian (normLapSym K23 w) (normLapSym_isHermitian K23 w) ∧
    ¬ IsWeaklySeparatingGeneral (normLapRW K23 w) := by
  have hdich := k23_type_kernel_dichotomy
    (G := K23)
    (fun j hj => Or.inl ⟨by decide, hj⟩)
    (fun j hj => Or.inl ⟨by decide, hj⟩)
    (fun i j hi hj hadj => by rcases hadj with ⟨_, _⟩ | ⟨_, _⟩ <;> omega)
    hw
  rcases hdich with ⟨f₁, f₂, hf₁_ne, hf₁_ker, hf₂_ker, hindep⟩ | ⟨f, hf_ne, hf_ker, hf0, hf1⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hinj, _⟩
      obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (adjW_isHermitian K23 w)).mp
        hinj 0 f₁ f₂ hf₁_ne (by simp [hf₁_ker]) (by simp [hf₂_ker])
      exact hindep c hc
    · rintro ⟨hinj, _⟩
      have hf₂_ne : f₂ ≠ 0 := fun h0 => hindep 0 (by simp [h0])
      have ⟨he₁, _, _, hz₁⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K23_connected hw hf₁_ne hf₁_ker
      have ⟨he₂, _, _, hz₂⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K23_connected hw hf₂_ne hf₂_ker
      obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (normLapSym_isHermitian K23 w)).mp
        hinj 1 _ _ he₁.1 he₁.2 he₂.2
      apply hindep c
      ext i
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hsqrt_ne : Real.sqrt (degW K23 w i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (degW_pos (by decide) K23_connected hw i))
      apply mul_left_cancel₀ hsqrt_ne
      linarith
    · rintro ⟨hS, _⟩
      have hf₂_ne : f₂ ≠ 0 := fun h0 => hindep 0 (by simp [h0])
      have hrw₁ : IsEigenvector (normLapRW K23 w) 1 f₁ :=
        ⟨hf₁_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23_connected hw f₁).mpr hf₁_ker⟩
      have hrw₂ : IsEigenvector (normLapRW K23 w) 1 f₂ :=
        ⟨hf₂_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23_connected hw f₂).mpr hf₂_ker⟩
      obtain ⟨c, hc⟩ := simpleRealSpectrum_eigenspace_le_one hS 1 f₁ f₂ hrw₁ hrw₂
      exact hindep c hc
  · have hf_nc := ker_adjW_isNonconstant (by decide) K23_connected hw hf_ne hf_ker
    have ⟨hu_eig, hu_nc, _, hu_zero⟩ :=
      normLapSym_one_eigenvector_of_ker_adjW (by decide) K23_connected hw hf_ne hf_ker
    have hfrw_eig : IsEigenvector (normLapRW K23 w) 1 f :=
      ⟨hf_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23_connected hw f).mpr hf_ker⟩
    have hnot_inj_f : ¬ Function.Injective f := by
      intro hinj
      have : (0 : Fin 5) = 1 := hinj (hf0.trans hf1.symm)
      exact absurd this (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, hs3⟩
      exact hnot_inj_f (hs3 0 f ⟨hf_ne, by simp [hf_ker]⟩ hf_nc)
    · rintro ⟨_, hs3⟩
      have hu0 := (hu_zero 0).mpr hf0
      have hu1 := (hu_zero 1).mpr hf1
      have : (0 : Fin 5) = 1 := (hs3 1 _ hu_eig hu_nc) (hu0.trans hu1.symm)
      exact absurd this (by decide)
    · rintro ⟨_, hs3⟩
      exact hnot_inj_f (hs3 1 f hfrw_eig hf_nc)

/-- **Universal Failure on 2-Connected Non-Bipartite `K_{2,3} + e` (`∀ w > 0`):**
    Even on a 2-connected *non-bipartite* graph, no positive edge-weight vector satisfies
    `(S1) ∧ (S3)` for `adjW`, `normLapSym`, or `normLapRW`. -/
theorem K23PlusEdge_universal_failure {w : Sym2 (Fin 5) → ℝ} (hw : PosWeights K23PlusEdge w) :
    ¬ IsWeaklySeparatingHermitian (adjW K23PlusEdge w) (adjW_isHermitian K23PlusEdge w) ∧
    ¬ IsWeaklySeparatingHermitian (normLapSym K23PlusEdge w) (normLapSym_isHermitian K23PlusEdge w) ∧
    ¬ IsWeaklySeparatingGeneral (normLapRW K23PlusEdge w) := by
  have hdich := k23_type_kernel_dichotomy
    (G := K23PlusEdge)
    (fun j hj => Or.inl (Or.inl ⟨by decide, hj⟩))
    (fun j hj => Or.inl (Or.inl ⟨by decide, hj⟩))
    (fun i j hi hj hadj => by
      rcases hadj with (⟨_, _⟩ | ⟨_, _⟩) | ⟨_, _, _⟩ <;> omega)
    hw
  rcases hdich with ⟨f₁, f₂, hf₁_ne, hf₁_ker, hf₂_ker, hindep⟩ | ⟨f, hf_ne, hf_ker, hf0, hf1⟩
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨hinj, _⟩
      obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (adjW_isHermitian K23PlusEdge w)).mp
        hinj 0 f₁ f₂ hf₁_ne (by simp [hf₁_ker]) (by simp [hf₂_ker])
      exact hindep c hc
    · rintro ⟨hinj, _⟩
      have hf₂_ne : f₂ ≠ 0 := fun h0 => hindep 0 (by simp [h0])
      have ⟨he₁, _, _, _⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K23PlusEdge_connected hw hf₁_ne hf₁_ker
      have ⟨he₂, _, _, _⟩ := normLapSym_one_eigenvector_of_ker_adjW (by decide) K23PlusEdge_connected hw hf₂_ne hf₂_ker
      obtain ⟨c, hc⟩ := (hermitian_injective_iff_eigenspace_le_one (normLapSym_isHermitian K23PlusEdge w)).mp
        hinj 1 _ _ he₁.1 he₁.2 he₂.2
      apply hindep c
      ext i
      have hi := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hsqrt_ne : Real.sqrt (degW K23PlusEdge w i) ≠ 0 :=
        ne_of_gt (Real.sqrt_pos.mpr (degW_pos (by decide) K23PlusEdge_connected hw i))
      apply mul_left_cancel₀ hsqrt_ne
      linarith
    · rintro ⟨hS, _⟩
      have hf₂_ne : f₂ ≠ 0 := fun h0 => hindep 0 (by simp [h0])
      have hrw₁ : IsEigenvector (normLapRW K23PlusEdge w) 1 f₁ :=
        ⟨hf₁_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23PlusEdge_connected hw f₁).mpr hf₁_ker⟩
      have hrw₂ : IsEigenvector (normLapRW K23PlusEdge w) 1 f₂ :=
        ⟨hf₂_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23PlusEdge_connected hw f₂).mpr hf₂_ker⟩
      obtain ⟨c, hc⟩ := simpleRealSpectrum_eigenspace_le_one hS 1 f₁ f₂ hrw₁ hrw₂
      exact hindep c hc
  · have hf_nc := ker_adjW_isNonconstant (by decide) K23PlusEdge_connected hw hf_ne hf_ker
    have ⟨hu_eig, hu_nc, _, hu_zero⟩ :=
      normLapSym_one_eigenvector_of_ker_adjW (by decide) K23PlusEdge_connected hw hf_ne hf_ker
    have hfrw_eig : IsEigenvector (normLapRW K23PlusEdge w) 1 f :=
      ⟨hf_ne, (eig_normLapRW_one_iff_ker_adjW (by decide) K23PlusEdge_connected hw f).mpr hf_ker⟩
    have hnot_inj_f : ¬ Function.Injective f := by
      intro hinj
      have : (0 : Fin 5) = 1 := hinj (hf0.trans hf1.symm)
      exact absurd this (by decide)
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, hs3⟩
      exact hnot_inj_f (hs3 0 f ⟨hf_ne, by simp [hf_ker]⟩ hf_nc)
    · rintro ⟨_, hs3⟩
      have hu0 := (hu_zero 0).mpr hf0
      have hu1 := (hu_zero 1).mpr hf1
      have : (0 : Fin 5) = 1 := (hs3 1 _ hu_eig hu_nc) (hu0.trans hu1.symm)
      exact absurd this (by decide)
    · rintro ⟨_, hs3⟩
      exact hnot_inj_f (hs3 1 f hfrw_eig hf_nc)

/-! ## Section 4: Part (3) — Directed Graphs with a Spanning Diverging Tree -/

/-- A loopless finite directed graph on `Fin n`. -/
structure Digraph (n : ℕ) where
  Adj : Fin n → Fin n → Prop
  loopless : ∀ v : Fin n, ¬ Adj v v

/-- Directed reachability along directed arcs `u → v`. -/
inductive DirReachable {n : ℕ} (D : Digraph n) : Fin n → Fin n → Prop
  | refl (u : Fin n) : DirReachable D u u
  | step {u v w : Fin n} : D.Adj u v → DirReachable D v w → DirReachable D u w

/-- A directed graph `D` admits a *spanning diverging rooted tree* (arborescence / out-tree,
    matching Poignard–Pereira–Pade `arXiv:1704.01677` Section 6) if there exist a root `r`
    and a spanning sub-digraph `T ≤ D` in which `r` has in-degree `0`, every `v ≠ r` has
    unique parent in `T`, and every vertex is reachable from `r` in `T`. -/
def HasSpanningDivergingTree {n : ℕ} (D : Digraph n) : Prop :=
  ∃ (r : Fin n) (T : Digraph n),
    (∀ u v, T.Adj u v → D.Adj u v) ∧
    (∀ u, ¬ T.Adj u r) ∧
    (∀ v, v ≠ r → ∃! u, T.Adj u v) ∧
    (∀ v, DirReachable T r v)

/-- Strict positivity of directed arc weights on `D`. -/
def PosDirWeights {n : ℕ} (D : Digraph n) (w : Fin n → Fin n → ℝ) : Prop :=
  ∀ u v : Fin n, D.Adj u v → 0 < w u v

/-- Poignard–Pereira–Pade (`arXiv:1704.01677`, Section 6) zero-row-sum in-degree directed
    Laplacian `L_in(D, w)`: off-diagonal `(i, j)` is `-w(j → i)` for `j → i`, and diagonal `(i, i)`
    is the incoming weight `∑_{j : j → i} w(j → i)` so that `L_in *ᵥ 1 = 0`. -/
def dirLapIn {n : ℕ} (D : Digraph n) [DecidableRel D.Adj]
    (w : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then
      ∑ k : Fin n, if D.Adj k i then w k i else 0
    else
      if D.Adj j i then -w j i else 0

/-- Alternative zero-row-sum out-degree directed Laplacian `L_out(D, w)`:
    off-diagonal `(i, j)` is `-w(i → j)` for `i → j`, and diagonal `(i, i)` is `∑_{j : i → j} w(i → j)`. -/
def dirLapOut {n : ℕ} (D : Digraph n) [DecidableRel D.Adj]
    (w : Fin n → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if i = j then
      ∑ k : Fin n, if D.Adj i k then w i k else 0
    else
      if D.Adj i j then -w i j else 0

/-- **Universal Directed Sink Obstruction (`n ≥ 3`):**
    In *any* digraph `D` on `n ≥ 3` vertices with a sink vertex `s` (out-degree `0`) that has at
    least one incoming arc (e.g., *every* non-root leaf of *every* spanning diverging tree!),
    the unit basis vector `Pi.single s 1` is a nonconstant right eigenvector of `dirLapIn D w`
    vanishing on all `n - 1 ≥ 2` other vertices (`¬ Function.Injective` and `¬ HasNoZeroCoord`). -/
theorem directed_sink_universal_failure {n : ℕ} (hn : 3 ≤ n)
    (D : Digraph n) [DecidableRel D.Adj] {w : Fin n → Fin n → ℝ} (hw : PosDirWeights D w)
    (s : Fin n) (hsink : ∀ v : Fin n, ¬ D.Adj s v)
    (hin : ∃ u : Fin n, D.Adj u s) :
    let e_s : Fin n → ℝ := Pi.single s 1
    let d_in : ℝ := ∑ k : Fin n, if D.Adj k s then w k s else 0
    0 < d_in ∧
    IsEigenvector (dirLapIn D w) d_in e_s ∧
    IsNonconstant e_s ∧
    ¬ HasNoZeroCoord e_s ∧
    ¬ Function.Injective e_s := by
  intro e_s d_in
  rcases hin with ⟨u₀, hu₀⟩
  have hd_pos : 0 < d_in := by
    have hnonneg : ∀ k : Fin n, 0 ≤ (if D.Adj k s then w k s else 0) := by
      intro k; split_ifs with h
      · exact le_of_lt (hw k s h)
      · exact le_rfl
    calc 0 < (if D.Adj u₀ s then w u₀ s else 0) := by rw [if_pos hu₀]; exact hw u₀ s hu₀
      _ ≤ d_in := Finset.single_le_sum (fun k _ => hnonneg k) (Finset.mem_univ u₀)
  have hes_ne : e_s ≠ 0 := by
    intro h0
    have := congrFun h0 s
    simp [e_s] at this
  have hes_eig : (dirLapIn D w) *ᵥ e_s = d_in • e_s := by
    ext i
    simp only [mulVec, dotProduct, e_s]
    rw [Fintype.sum_eq_single s (fun j hjs => by simp [Pi.single_eq_of_ne hjs])]
    simp only [Pi.single_eq_same, mul_one, Pi.smul_apply, smul_eq_mul]
    by_cases his : i = s
    · subst his
      simp [dirLapIn, d_in]
    · rw [Pi.single_eq_of_ne his, mul_zero]
      simp [dirLapIn, his, hsink i]
  -- Pick two distinct vertices ≠ s using n ≥ 3
  have ⟨i₁, i₂, hi₁s, hi₂s, hi₁₂⟩ : ∃ i₁ i₂ : Fin n, i₁ ≠ s ∧ i₂ ≠ s ∧ i₁ ≠ i₂ := by
    by_cases hs0 : s.val = 0
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this
    · by_cases hs1 : s.val = 1
      · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this
      · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this
  have hes_nc : IsNonconstant e_s := by
    refine ⟨s, i₁, ?_⟩
    simp [e_s, Pi.single_eq_of_ne hi₁s]
  have hes_zero : ¬ HasNoZeroCoord e_s := by
    intro hnz
    exact hnz i₁ (by simp [e_s, Pi.single_eq_of_ne hi₁s])
  have hes_not_inj : ¬ Function.Injective e_s := by
    intro hinj
    apply hi₁₂
    apply hinj
    simp [e_s, Pi.single_eq_of_ne hi₁s, Pi.single_eq_of_ne hi₂s]
  exact ⟨hd_pos, ⟨hes_ne, hes_eig⟩, hes_nc, hes_zero, hes_not_inj⟩

/-- The diverging star `S_3^+` (`0 → 1, 0 → 2, 0 → 3`) on `Fin 4`. -/
def S3Plus : Digraph 4 where
  Adj u v := u = 0 ∧ v ≠ 0
  loopless _ h := h.2 h.1

instance : DecidableRel S3Plus.Adj := fun u v => by unfold S3Plus; infer_instance

/-- The converging star `S_3^-` (`1 → 0, 2 → 0, 3 → 0`) on `Fin 4`. -/
def S3Minus : Digraph 4 where
  Adj u v := u ≠ 0 ∧ v = 0
  loopless _ h := h.1 h.2

instance : DecidableRel S3Minus.Adj := fun u v => by unfold S3Minus; infer_instance

theorem S3Plus_hasSpanningDivergingTree : HasSpanningDivergingTree S3Plus := by
  refine ⟨0, S3Plus, fun _ _ h => h, ?_, ?_, ?_⟩
  · intro u h; exact h.2 rfl
  · intro v hv
    refine ⟨0, ⟨rfl, hv⟩, ?_⟩
    intro u hu; exact hu.1
  · intro v
    by_cases hv : v = 0
    · subst hv; exact DirReachable.refl 0
    · exact DirReachable.step ⟨rfl, hv⟩ (DirReachable.refl v)

/-- **Part (3) on `S_3^+` under `dirLapIn` (`∀ w > 0`):**
    1. For **all** positive weights `w`, `dirLapIn S3Plus w` fails `(S3)` (and `(S2)`): each leaf mode
       `e_k` (`k ∈ {1,2,3}`) is a nonconstant right eigenvector with 3 zero coordinates, so
       `¬ IsWeaklySeparatingGeneral (dirLapIn S3Plus w)` holds unconditionally for all `w > 0`.
    2. Whenever `w 0 1`, `w 0 2`, `w 0 3` are pairwise distinct (generic positive weights!),
       `dirLapIn S3Plus w` has strictly simple real spectrum `{0, w 0 1, w 0 2, w 0 3}`,
       **every** nonconstant right eigenvector has **3** equal zero coordinates, and **every**
       nonconstant left eigenvector (`(dirLapIn S3Plus w)ᵀ *ᵥ y = μ • y` with `μ ≠ 0` or `∑ y_i = 0`)
       satisfies `∑ i, y i = 0` and has **2** equal zero coordinates! -/
theorem S3Plus_inLap_universal_failure {w : Fin 4 → Fin 4 → ℝ} (hw : PosDirWeights S3Plus w) :
    ¬ IsWeaklySeparatingGeneral (dirLapIn S3Plus w) ∧
    ((w 0 1 ≠ w 0 2 ∧ w 0 1 ≠ w 0 3 ∧ w 0 2 ≠ w 0 3) →
      HasSimpleRealSpectrum (dirLapIn S3Plus w) ∧
      (∀ μ v, IsEigenvector (dirLapIn S3Plus w) μ v → IsNonconstant v →
        ∃ i j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ v i = 0 ∧ v j = 0 ∧ v k = 0) ∧
      (∀ μ y, IsEigenvector (dirLapIn S3Plus w)ᵀ μ y → (μ ≠ 0 ∨ ∑ i : Fin 4, y i = 0) →
        (∑ i : Fin 4, y i = 0) ∧ ∃ i j : Fin 4, i ≠ j ∧ y i = 0 ∧ y j = 0)) := by
  have ha : 0 < w 0 1 := hw 0 1 ⟨rfl, by decide⟩
  have hb : 0 < w 0 2 := hw 0 2 ⟨rfl, by decide⟩
  have hc : 0 < w 0 3 := hw 0 3 ⟨rfl, by decide⟩
  have mulVec_eq : ∀ x : Fin 4 → ℝ,
      (dirLapIn S3Plus w) *ᵥ x =
        ![0, w 0 1 * (x 1 - x 0), w 0 2 * (x 2 - x 0), w 0 3 * (x 3 - x 0)] := by
    intro x
    ext i
    fin_cases i <;>
      simp [dirLapIn, S3Plus, mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  have mulVec_tr_eq : ∀ y : Fin 4 → ℝ,
      (dirLapIn S3Plus w)ᵀ *ᵥ y =
        ![-(w 0 1 * y 1 + w 0 2 * y 2 + w 0 3 * y 3), w 0 1 * y 1, w 0 2 * y 2, w 0 3 * y 3] := by
    intro y
    ext i
    fin_cases i
    · simp [dirLapIn, S3Plus, Matrix.transpose_apply, mulVec, dotProduct, Fin.sum_univ_four]; ring
    · simp [dirLapIn, S3Plus, Matrix.transpose_apply, mulVec, dotProduct]
    · simp [dirLapIn, S3Plus, Matrix.transpose_apply, mulVec, dotProduct]
    · simp [dirLapIn, S3Plus, Matrix.transpose_apply, mulVec, dotProduct]
  refine ⟨?_, ?_⟩
  · -- (1) Unconditional failure of IsWeaklySeparatingGeneral across ALL w > 0
    rintro ⟨_, hs3⟩
    let e₁ : Fin 4 → ℝ := ![0, 1, 0, 0]
    have he₁_eig : IsEigenvector (dirLapIn S3Plus w) (w 0 1) e₁ := by
      refine ⟨?_, ?_⟩
      · intro h0; have := congrFun h0 1; simp [e₁] at this
      · rw [mulVec_eq]; ext i; fin_cases i <;> simp [e₁]
    have he₁_nc : IsNonconstant e₁ := ⟨0, 1, by simp [e₁]⟩
    have hinj := hs3 (w 0 1) e₁ he₁_eig he₁_nc
    have : (0 : Fin 4) = 2 := hinj (by simp [e₁])
    exact absurd this (by decide)
  · -- (2) Distinct positive weights a, b, c: simple spectrum + EVERY right & left nonconstant mode fails
    rintro ⟨hab, hac, hbc⟩
    refine ⟨?_, ?_, ?_⟩
    · let μ : Fin 4 → ℝ := ![0, w 0 1, w 0 2, w 0 3]
      let u : Fin 4 → Fin 4 → ℝ := ![![1, 1, 1, 1], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
      refine ⟨μ, u, ?_, ?_, ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [μ] at hij ⊢
        · linarith
        · linarith
        · linarith
        · linarith
        · exact absurd hij hab
        · exact absurd hij hac
        · linarith
        · exact absurd hij hab.symm
        · exact absurd hij hbc
        · linarith
        · exact absurd hij hac.symm
        · exact absurd hij hbc.symm
      · rw [Fintype.linearIndependent_iff]
        intro g hg k
        have h0 := congrFun hg 0
        have h1 := congrFun hg 1
        have h2 := congrFun hg 2
        have h3 := congrFun hg 3
        simp [u, Fin.sum_univ_four] at h0 h1 h2 h3
        fin_cases k
        · exact h0
        · change g 1 = 0; linarith
        · change g 2 = 0; linarith
        · change g 3 = 0; linarith
      · intro k
        fin_cases k
        · refine ⟨fun h0 => by have := congrFun h0 0; simp [u] at this, ?_⟩
          rw [mulVec_eq]; ext i; fin_cases i <;> simp [u, μ]
        · refine ⟨fun h0 => by have := congrFun h0 1; simp [u] at this, ?_⟩
          rw [mulVec_eq]; ext i; fin_cases i <;> simp [u, μ]
        · refine ⟨fun h0 => by have := congrFun h0 2; simp [u] at this, ?_⟩
          rw [mulVec_eq]; ext i; fin_cases i <;> simp [u, μ]
        · refine ⟨fun h0 => by have := congrFun h0 3; simp [u] at this, ?_⟩
          rw [mulVec_eq]; ext i; fin_cases i <;> simp [u, μ]
    · -- Every nonconstant right eigenvector has 3 zero coordinates
      intro μ v ⟨_, hv_eig⟩ hv_nc
      rw [mulVec_eq] at hv_eig
      have r0 : (0 : ℝ) = μ * v 0 := by simpa using congrFun hv_eig 0
      have r1 : w 0 1 * (v 1 - v 0) = μ * v 1 := by simpa using congrFun hv_eig 1
      have r2 : w 0 2 * (v 2 - v 0) = μ * v 2 := by simpa using congrFun hv_eig 2
      have r3 : w 0 3 * (v 3 - v 0) = μ * v 3 := by simpa using congrFun hv_eig 3
      by_cases hμ0 : μ = 0
      · exfalso
        rw [hμ0, zero_mul] at r1 r2 r3
        have hv1 : v 1 = v 0 := by nlinarith
        have hv2 : v 2 = v 0 := by nlinarith
        have hv3 : v 3 = v 0 := by nlinarith
        have hall : ∀ k : Fin 4, v k = v 0 := by
          intro k
          fin_cases k
          · rfl
          · exact hv1
          · exact hv2
          · exact hv3
        rcases hv_nc with ⟨i, j, hij_ne⟩
        exact hij_ne ((hall i).trans (hall j).symm)
      · have hv0 : v 0 = 0 := (mul_eq_zero.mp r0.symm).resolve_left hμ0
        rw [hv0, sub_zero] at r1 r2 r3
        by_cases hμa : μ = w 0 1
        · subst hμa
          have hv2 : v 2 = 0 := by
            have : (w 0 2 - w 0 1) * v 2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab.symm)
          have hv3 : v 3 = 0 := by
            have : (w 0 3 - w 0 1) * v 3 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hac.symm)
          exact ⟨0, 2, 3, by decide, by decide, by decide, hv0, hv2, hv3⟩
        · have hv1 : v 1 = 0 := by
            have : (w 0 1 - μ) * v 1 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hμa))
          by_cases hμb : μ = w 0 2
          · subst hμb
            have hv3 : v 3 = 0 := by
              have : (w 0 3 - w 0 2) * v 3 = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hbc.symm)
            exact ⟨0, 1, 3, by decide, by decide, by decide, hv0, hv1, hv3⟩
          · have hv2 : v 2 = 0 := by
              have : (w 0 2 - μ) * v 2 = 0 := by linarith
              exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hμb))
            exact ⟨0, 1, 2, by decide, by decide, by decide, hv0, hv1, hv2⟩
    · -- Every nonconstant/zero-sum left eigenvector has 2 zero coordinates
      intro μ y ⟨hy_ne, hy_eig⟩ hcond
      rw [mulVec_tr_eq] at hy_eig
      have r0 : -(w 0 1 * y 1 + w 0 2 * y 2 + w 0 3 * y 3) = μ * y 0 := by
        simpa using congrFun hy_eig 0
      have r1 : w 0 1 * y 1 = μ * y 1 := by simpa using congrFun hy_eig 1
      have r2 : w 0 2 * y 2 = μ * y 2 := by simpa using congrFun hy_eig 2
      have r3 : w 0 3 * y 3 = μ * y 3 := by simpa using congrFun hy_eig 3
      have hμ_sum : μ * (y 0 + y 1 + y 2 + y 3) = 0 := by linarith
      have hμ_ne : μ ≠ 0 := by
        rcases hcond with hne | hsum0
        · exact hne
        · intro h0
          rw [h0, zero_mul] at r1 r2 r3
          have hy1 : y 1 = 0 := by nlinarith
          have hy2 : y 2 = 0 := by nlinarith
          have hy3 : y 3 = 0 := by nlinarith
          simp only [Fin.sum_univ_four, hy1, hy2, hy3, add_zero] at hsum0
          apply hy_ne
          ext k; fin_cases k <;> assumption
      have hsum_zero : ∑ i : Fin 4, y i = 0 := by
        simp only [Fin.sum_univ_four]
        have := (mul_eq_zero.mp hμ_sum).resolve_left hμ_ne
        linarith
      refine ⟨hsum_zero, ?_⟩
      by_cases hμa : μ = w 0 1
      · subst hμa
        have hy2 : y 2 = 0 := by
          have : (w 0 2 - w 0 1) * y 2 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hab.symm)
        have hy3 : y 3 = 0 := by
          have : (w 0 3 - w 0 1) * y 3 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hac.symm)
        exact ⟨2, 3, by decide, hy2, hy3⟩
      · have hy1 : y 1 = 0 := by
          have : (w 0 1 - μ) * y 1 = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hμa))
        by_cases hμb : μ = w 0 2
        · subst hμb
          have hy3 : y 3 = 0 := by
            have : (w 0 3 - w 0 2) * y 3 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hbc.symm)
          exact ⟨1, 3, by decide, hy1, hy3⟩
        · have hy2 : y 2 = 0 := by
            have : (w 0 2 - μ) * y 2 = 0 := by linarith
            exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr (Ne.symm hμb))
          exact ⟨1, 2, by decide, hy1, hy2⟩

/-- **Out-Degree Directed Laplacian Audit (`dirLapOut` on `S_3^+` and `S_3^-`):**
    1. On `S_3^+`, `dirLapOut` fails simple spectrum `(S1)` for *every* positive weight vector `w`
       (`0` has a 3-dimensional kernel!).
    2. On the dual converging star `S_3^-` (`1 → 0, 2 → 0, 3 → 0`), `dirLapOut S3Minus w` coincides
       identically with `dirLapIn S3Plus (fun i j => w j i)`, so `¬ IsWeaklySeparatingGeneral` holds
       for *every* positive weight vector `w`! -/
theorem dirLapOut_convention_audit :
    (∀ w : Fin 4 → Fin 4 → ℝ, PosDirWeights S3Plus w →
      ¬ HasSimpleRealSpectrum (dirLapOut S3Plus w)) ∧
    (∀ w : Fin 4 → Fin 4 → ℝ, PosDirWeights S3Minus w →
      ¬ IsWeaklySeparatingGeneral (dirLapOut S3Minus w)) := by
  refine ⟨?_, ?_⟩
  · intro w hw hS
    have ha : 0 < w 0 1 := hw 0 1 ⟨rfl, by decide⟩
    have hb : 0 < w 0 2 := hw 0 2 ⟨rfl, by decide⟩
    let v₁ : Fin 4 → ℝ := ![0, w 0 2, -w 0 1, 0]
    let v₂ : Fin 4 → ℝ := ![0, w 0 3, 0, -w 0 1]
    have hv₁_eig : IsEigenvector (dirLapOut S3Plus w) 0 v₁ := by
      refine ⟨fun h0 => by have := congrFun h0 2; simp [v₁] at this; linarith, ?_⟩
      ext i
      fin_cases i
      · simp [dirLapOut, S3Plus, v₁, mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [dirLapOut, S3Plus, v₁, mulVec, dotProduct]
      · simp [dirLapOut, S3Plus, v₁, mulVec, dotProduct]
      · simp [dirLapOut, S3Plus, v₁, mulVec, dotProduct]
    have hv₂_eig : IsEigenvector (dirLapOut S3Plus w) 0 v₂ := by
      refine ⟨fun h0 => by have := congrFun h0 3; simp [v₂] at this; linarith, ?_⟩
      ext i
      fin_cases i
      · simp [dirLapOut, S3Plus, v₂, mulVec, dotProduct, Fin.sum_univ_four]; ring
      · simp [dirLapOut, S3Plus, v₂, mulVec, dotProduct]
      · simp [dirLapOut, S3Plus, v₂, mulVec, dotProduct]
      · simp [dirLapOut, S3Plus, v₂, mulVec, dotProduct]
    obtain ⟨c, hc⟩ := simpleRealSpectrum_eigenspace_le_one hS 0 v₁ v₂ hv₁_eig hv₂_eig
    have h3 := congrFun hc 3
    simp [v₁, v₂] at h3
    linarith
  · intro w hw
    let wRev : Fin 4 → Fin 4 → ℝ := fun i j => w j i
    have hwRev : PosDirWeights S3Plus wRev := fun u v huv => hw v u ⟨huv.2, huv.1⟩
    have hmat_eq : dirLapOut S3Minus w = dirLapIn S3Plus wRev := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [dirLapOut, dirLapIn, S3Minus, S3Plus, wRev]
    rw [hmat_eq]
    exact (S3Plus_inLap_universal_failure hwRev).1

/-! ## Section 5: Top-Level Negated Theorem 1.2 Analogues (Question 7.5 Parts 1, 2, 3) -/

/-- **Main Theorem 1A (Negative Resolution of Question 7.5 Part 1 — Symmetric Normalized Laplacian):**
    It is *false* that for every connected graph `G` on `n ≥ 2` vertices there exists a positive
    edge-weight vector `w` for which `normLapSym G w` is weakly separating (`(S1) ∧ (S3)`), even
    if `G` is restricted to 2-vertex-connected non-bipartite graphs or paths (`P_5`). -/
theorem refute_question_7_5_part1_sym :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → ∃ w : Sym2 (Fin n) → ℝ, PosWeights G w ∧
          IsWeaklySeparatingHermitian (normLapSym G w) (normLapSym_isHermitian G w)) := by
  intro hall
  obtain ⟨w, hw, hsep⟩ := hall 5 (by decide) P5 P5_connected
  obtain ⟨_, _, _, ⟨u, hu_eig, hu_nc, _, hu1, hu3⟩, _⟩ := P5_universal_failure hw
  have hinj := hsep.2 1 u hu_eig hu_nc
  have : (1 : Fin 5) = 3 := hinj (hu1.trans hu3.symm)
  exact absurd this (by decide)

/-- **Main Theorem 1B (Negative Resolution of Question 7.5 Part 1 — Random-Walk Normalized Laplacian):**
    It is *false* that for every connected graph `G` on `n ≥ 2` vertices there exists a positive
    edge-weight vector `w` for which `normLapRW G w` is weakly separating (`(S1) ∧ (S3)`). -/
theorem refute_question_7_5_part1_rw :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → ∃ w : Sym2 (Fin n) → ℝ, PosWeights G w ∧
          IsWeaklySeparatingGeneral (normLapRW G w)) := by
  intro hall
  obtain ⟨w, hw, hsep⟩ := hall 5 (by decide) K23PlusEdge K23PlusEdge_connected
  exact (K23PlusEdge_universal_failure hw).2.2 hsep

/-- **Main Theorem 2 (Negative Resolution of Question 7.5 Part 2 — Weighted Adjacency Matrix):**
    It is *false* that for every connected graph `G` on `n ≥ 2` vertices there exists a positive
    edge-weight vector `w` for which `adjW G w` is weakly separating (`(S1) ∧ (S3)`), even among
    2-vertex-connected non-bipartite graphs (`K_{2,3} + e`) or paths (`P_5`). -/
theorem refute_question_7_5_part2_adj :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.Connected → ∃ w : Sym2 (Fin n) → ℝ, PosWeights G w ∧
          IsWeaklySeparatingHermitian (adjW G w) (adjW_isHermitian G w)) := by
  intro hall
  obtain ⟨w, hw, hsep⟩ := hall 5 (by decide) K23PlusEdge K23PlusEdge_connected
  exact (K23PlusEdge_universal_failure hw).1 hsep

/-- **Main Theorem 3 (Negative Resolution of Question 7.5 Part 3 — Directed Graphs with a Spanning
    Diverging Tree):**
    It is *false* that for every directed graph `D` on `n ≥ 2` vertices admitting a spanning
    diverging rooted tree there exists a positive arc-weight vector `w` for which `dirLapIn D w`
    is weakly separating (`(S1) ∧ (S3)`). -/
theorem refute_question_7_5_part3_directed :
    ¬ (∀ (n : ℕ) (_ : 2 ≤ n) (D : Digraph n) [DecidableRel D.Adj],
        HasSpanningDivergingTree D → ∃ w : Fin n → Fin n → ℝ, PosDirWeights D w ∧
          IsWeaklySeparatingGeneral (dirLapIn D w)) := by
  intro hall
  obtain ⟨w, hw, hsep⟩ := hall 4 (by decide) S3Plus S3Plus_hasSpanningDivergingTree
  exact (S3Plus_inLap_universal_failure hw).1 hsep

end Q75WeightedEigenvectors

/-! ## Gate 3: Axiom Audit -/
#print axioms Q75WeightedEigenvectors.bipartite_normLapRW_universal_failure
#print axioms Q75WeightedEigenvectors.K13_universal_mul_eigenvalue
#print axioms Q75WeightedEigenvectors.P5_universal_failure
#print axioms Q75WeightedEigenvectors.K23_universal_failure
#print axioms Q75WeightedEigenvectors.K23PlusEdge_universal_failure
#print axioms Q75WeightedEigenvectors.K23PlusEdge_isTwoVertexConnected
#print axioms Q75WeightedEigenvectors.K23PlusEdge_not_bipartite
#print axioms Q75WeightedEigenvectors.directed_sink_universal_failure
#print axioms Q75WeightedEigenvectors.S3Plus_inLap_universal_failure
#print axioms Q75WeightedEigenvectors.dirLapOut_convention_audit
#print axioms Q75WeightedEigenvectors.refute_question_7_5_part1_sym
#print axioms Q75WeightedEigenvectors.refute_question_7_5_part1_rw
#print axioms Q75WeightedEigenvectors.refute_question_7_5_part2_adj
#print axioms Q75WeightedEigenvectors.refute_question_7_5_part3_directed

