import Mathlib

/-!
# Machine-Verified Proof of Duhamel–Cazenave Open Conjecture #239534

Statement (`index_conjectures.csv`, row 239534, `statut = ouverte`, featured in
Cazenave arXiv:2611.03879v1 Section 7):
  `rank(A) ≤ tr(L) - μ2`   i.e.,   `μ₂(G) + rank(A(G)) ≤ 2m`
for every finite simple connected graph `G` on `Fin n` with `n ≥ 2` vertices and `m` edges,
where `A` is the adjacency matrix over `ℝ`, `L = D - A` is the combinatorial Laplacian,
and `μ₂` is the second largest eigenvalue of `L` (`eigenvalues₀ 1`).
-/

namespace Conjecture239534

open Matrix SimpleGraph

section SpectralHelpers

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)

private noncomputable abbrev eqv (n : ℕ) : Fin (Fintype.card (Fin n)) ≃ Fin n :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private lemma eigenvalues_eq (i : Fin n) : hA.eigenvalues i = hA.eigenvalues₀ ((eqv n).symm i) := rfl

private noncomputable def ev (k : Fin (Fintype.card (Fin n))) : Fin n → ℝ :=
  ⇑(hA.eigenvectorBasis (eqv n k))

private lemma ev_eig (k : Fin (Fintype.card (Fin n))) :
    A *ᵥ ev hA k = hA.eigenvalues₀ k • ev hA k := by
  unfold ev
  rw [hA.mulVec_eigenvectorBasis, eigenvalues_eq]
  simp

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

/-- Rayleigh quotient upper bound for the top eigenvalue `eigenvalues₀ 0`. -/
private lemma rayleigh_top_ub (h : 0 < n) (c : ℝ)
    (hub : ∀ z : Fin n → ℝ, z ⬝ᵥ (A *ᵥ z) ≤ c * (z ⬝ᵥ z)) :
    hA.eigenvalues₀ ⟨0, by simp; omega⟩ ≤ c := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  have h1 := hub (ev hA k0)
  rw [ev_eig, dotProduct_smul, smul_eq_mul, ev_self, mul_one, mul_one] at h1
  exact h1

/-- Courant–Fischer upper bound for the second largest eigenvalue `eigenvalues₀ 1`:
    if `zᵀ A z ≤ c (zᵀ z)` on the hyperplane `z ⬝ᵥ w = 0`, then `eigenvalues₀ 1 ≤ c`. -/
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
      simp only [z, add_dotProduct, smul_dotProduct, smul_eq_mul, a, b]
      ring
    have hzz : z ⬝ᵥ z = a ^ 2 + b ^ 2 := by
      simp only [z, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        he00, he11, he01, he10]
      ring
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
        he00, he11, he01, he10]
      ring
    have hge : hA.eigenvalues₀ k1 * (a ^ 2 + b ^ 2) ≤ z ⬝ᵥ (A *ᵥ z) := by
      rw [hzAz]
      nlinarith [sq_nonneg a]
    have hle := hub z hzw
    rw [hzz] at hle
    nlinarith

end SpectralHelpers

/-! ## Laplacian Invariants and Identities -/

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem lap_isHermitian : (G.lapMatrix ℝ).IsHermitian :=
  (G.posSemidef_lapMatrix ℝ).isHermitian

/-- Second largest Laplacian eigenvalue `μ₂` (0-indexed `eigenvalues₀ 1`). -/
noncomputable def lapEig (i : Fin (Fintype.card (Fin n))) : ℝ :=
  (lap_isHermitian G).eigenvalues₀ i

private lemma lap_eig_nonneg (i : Fin (Fintype.card (Fin n))) : 0 ≤ lapEig G i := by
  have h := (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg (eqv n i)
  unfold Matrix.IsHermitian.eigenvalues at h
  simpa [lapEig, eqv] using h

private lemma lap_trace_eq_two_m :
    ∑ i : Fin (Fintype.card (Fin n)), lapEig G i = 2 * (G.edgeFinset.card : ℝ) := by
  have htr := (lap_isHermitian G).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at htr
  have hreindex : ∑ i : Fin n, (lap_isHermitian G).eigenvalues i =
      ∑ i : Fin (Fintype.card (Fin n)), lapEig G i := by
    rw [← Equiv.sum_comp (eqv n)]
    apply Finset.sum_congr rfl
    intro i _
    unfold lapEig
    rw [eigenvalues_eq]
    simp
  have hlap_tr : (G.lapMatrix ℝ).trace = 2 * (G.edgeFinset.card : ℝ) := by
    unfold Matrix.trace Matrix.diag
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, ite_true, SimpleGraph.irrefl,
      ite_false, sub_zero]
    have hs := G.sum_degrees_eq_twice_card_edges
    exact_mod_cast hs
  rw [← hreindex, ← htr, hlap_tr]

/-- For every simple graph on `n ≥ 2` vertices, `μ₂ ≤ m`. -/
private lemma lapEig_one_le_m (h2 : 2 ≤ n) :
    lapEig G ⟨1, by simp; omega⟩ ≤ (G.edgeFinset.card : ℝ) := by
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
  let k1 : Fin (Fintype.card (Fin n)) := ⟨1, by simp; omega⟩
  have hk01 : k0 ≠ k1 := by intro h; have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have hsum : lapEig G k0 + lapEig G k1 ≤ ∑ i : Fin (Fintype.card (Fin n)), lapEig G i := by
    have hpair : ∑ i ∈ ({k0, k1} : Finset _), lapEig G i = lapEig G k0 + lapEig G k1 := by
      rw [Finset.sum_pair hk01]
    rw [← hpair]
    exact Finset.sum_le_univ_sum_of_nonneg (fun i => lap_eig_nonneg G i)
  have hord : lapEig G k1 ≤ lapEig G k0 :=
    (lap_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
  rw [lap_trace_eq_two_m G] at hsum
  linarith

/-- Laplacian quadratic form: `2 * (xᵀ L x) = ∑_{u ~ v} (x u - x v)^2`. -/
private lemma two_mul_lap_quad (x : Fin n → ℝ) :
    2 * (x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) =
      ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
  have hL : x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      (∑ u : Fin n, (G.degree u : ℝ) * x u ^ 2) -
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) := by
    simp only [dotProduct, mulVec, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, ite_mul, zero_mul, one_mul,
      mul_ite, mul_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hdeg : ∀ u : Fin n,
      ∑ v : Fin n, (if G.Adj u v then x u ^ 2 else 0) = (G.degree u : ℝ) * x u ^ 2 := by
    intro u
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun v => G.Adj u v)).card = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    exact_mod_cast hcard
  have hsym : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x v ^ 2 else 0) =
      ∑ u : Fin n, (G.degree u : ℝ) * x u ^ 2 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    have : (fun u : Fin n => if G.Adj u v then x v ^ 2 else 0) =
           (fun u : Fin n => if G.Adj v u then x v ^ 2 else 0) := by
      funext u; simp [G.adj_comm]
    rw [this, hdeg v]
  have hexp : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u ^ 2 else 0) -
      2 * (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x u * x v else 0) +
      (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then x v ^ 2 else 0) := by
    have hterm : ∀ u v : Fin n,
        (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        (if G.Adj u v then x u ^ 2 else 0) - 2 * (if G.Adj u v then x u * x v else 0) +
        (if G.Adj u v then x v ^ 2 else 0) := by
      intro u v; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexp, hL, hsym]
  have hfirst : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 else 0) =
      ∑ u : Fin n, (G.degree u : ℝ) * x u ^ 2 :=
    Finset.sum_congr rfl fun u _ => hdeg u
  rw [hfirst]
  ring

/-- Anderson–Morley (1985): for any graph with `δ ≥ 1`, `μ₁ ≤ max_{u ~ v} (d(u) + d(v))`. -/
private lemma anderson_morley (hpos_n : 0 < n) (hdeg_pos : ∀ u : Fin n, 1 ≤ G.degree u) (B : ℝ)
    (hB : ∀ u v : Fin n, G.Adj u v → (G.degree u : ℝ) + (G.degree v : ℝ) ≤ B) :
    lapEig G ⟨0, by simp; omega⟩ ≤ B := by
  apply rayleigh_top_ub (lap_isHermitian G) hpos_n B
  intro x
  have hquad := two_mul_lap_quad G x
  have hineq : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then (x u - x v) ^ 2 else 0) ≤
      B * ∑ u : Fin n, ∑ v : Fin n,
        (if G.Adj u v then x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs with huv
    · have hdu : (0 : ℝ) < G.degree u := by exact_mod_cast hdeg_pos u
      have hdv : (0 : ℝ) < G.degree v := by exact_mod_cast hdeg_pos v
      have h1 : (x u - x v) ^ 2 ≤ ((G.degree u : ℝ) + (G.degree v : ℝ)) *
          (x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ)) := by
        have hdiff : ((G.degree u : ℝ) + (G.degree v : ℝ)) *
            (x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ)) - (x u - x v) ^ 2 =
            ((G.degree v : ℝ) * x u + (G.degree u : ℝ) * x v) ^ 2 /
              ((G.degree u : ℝ) * (G.degree v : ℝ)) := by
          field_simp
          ring
        have hnn : 0 ≤ ((G.degree v : ℝ) * x u + (G.degree u : ℝ) * x v) ^ 2 /
            ((G.degree u : ℝ) * (G.degree v : ℝ)) := by positivity
        linarith
      have hnonneg : 0 ≤ x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ) := by positivity
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hB u v huv) hnonneg)
    · simp
  have hsum_rhs : ∑ u : Fin n, ∑ v : Fin n,
      (if G.Adj u v then x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ) else 0) =
      2 * (x ⬝ᵥ x) := by
    have hsplit : ∀ u v : Fin n,
        (if G.Adj u v then x u ^ 2 / (G.degree u : ℝ) + x v ^ 2 / (G.degree v : ℝ) else 0) =
        (if G.Adj u v then x u ^ 2 / (G.degree u : ℝ) else 0) +
        (if G.Adj u v then x v ^ 2 / (G.degree v : ℝ) else 0) := by
      intro u v; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart : ∀ (f : Fin n → ℝ),
        ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then f u else 0) =
        ∑ u : Fin n, (G.degree u : ℝ) * f u := by
      intro f
      apply Finset.sum_congr rfl
      intro u _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (Finset.univ.filter (fun v => G.Adj u v)).card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      exact_mod_cast hcard
    have h1 : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x u ^ 2 / (G.degree u : ℝ) else 0) =
        x ⬝ᵥ x := by
      rw [hpart (fun u => x u ^ 2 / (G.degree u : ℝ))]
      unfold dotProduct
      apply Finset.sum_congr rfl
      intro u _
      have hdu : (G.degree u : ℝ) ≠ 0 := by
        have := hdeg_pos u; positivity
      field_simp [hdu]
    have h2 : ∑ u : Fin n, ∑ v : Fin n, (if G.Adj u v then x v ^ 2 / (G.degree v : ℝ) else 0) =
        x ⬝ᵥ x := by
      rw [Finset.sum_comm]
      have hsw : ∀ v : Fin n,
          ∑ u : Fin n, (if G.Adj u v then x v ^ 2 / (G.degree v : ℝ) else 0) =
          ∑ u : Fin n, (if G.Adj v u then x v ^ 2 / (G.degree v : ℝ) else 0) := by
        intro v; apply Finset.sum_congr rfl; intro u _; simp [G.adj_comm]
      simp_rw [hsw]
      exact h1
    rw [h1, h2]; ring
  rw [hsum_rhs] at hineq
  linarith

/-! ## Leaf-Pruning Lemma: Invertible Acyclic Graph Has a Perfect Matching -/

/-- If `F` is a finite acyclic graph with `ker(A(F)) = 0`, then `F` has a perfect matching
    (an adjacency-respecting involution `p : V → V`). -/
private lemma acyclic_ker_zero_has_perfectMatching :
    ∀ (k : ℕ) {V : Type} [Fintype V] [DecidableEq V] (F : SimpleGraph V) [DecidableRel F.Adj],
      Fintype.card V = k →
      F.IsAcyclic →
      (∀ x : V → ℝ, F.adjMatrix ℝ *ᵥ x = 0 → x = 0) →
      ∃ p : V → V, (∀ v, p (p v) = v) ∧ (∀ v, F.Adj v (p v)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V _ _ F _ hcard hacyc hker
    classical
    by_cases hempty : IsEmpty V
    · exact ⟨fun v => isEmptyElim v, fun v => isEmptyElim v, fun v => isEmptyElim v⟩
    · rw [not_isEmpty_iff] at hempty
      -- Every vertex has degree >= 1 (otherwise e_v is in ker A)
      have hdeg_pos : ∀ v : V, 1 ≤ F.degree v := by
        intro v
        by_contra h0
        have hd0 : F.degree v = 0 := by omega
        let e : V → ℝ := Pi.single v 1
        have he_ker : F.adjMatrix ℝ *ᵥ e = 0 := by
          ext w
          simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, e, Pi.single_apply,
            mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
            Pi.zero_apply]
          split_ifs with hwf
          · exfalso
            have hmem : w ∈ F.neighborFinset v := (F.mem_neighborFinset v w).2 hwf.symm
            have hpos : 0 < F.degree v := by
              rw [← F.card_neighborFinset_eq_degree]
              exact Finset.card_pos.2 ⟨w, hmem⟩
            omega
          · rfl
        have he0 := hker e he_ker
        have : e v = 0 := congrFun he0 v
        simp [e] at this
      -- Take the connected component of an arbitrary vertex v0: it is a tree, hence has a leaf u
      obtain ⟨v0⟩ := hempty
      let C : Set V := {w : V | F.Reachable v0 w}
      let T : SimpleGraph C := F.induce C
      have hCne : Nonempty C := ⟨⟨v0, SimpleGraph.Reachable.refl v0⟩⟩
      have hT_conn : T.Connected := by
        refine @SimpleGraph.Connected.mk _ _ ?_ hCne
        intro ⟨a, ha⟩ ⟨b, hb⟩
        have hab : F.Reachable a b := ha.symm.trans hb
        obtain ⟨w⟩ := hab
        have hlift : ∀ {x y : V} (p : F.Walk x y) (hx : x ∈ C),
            T.Reachable ⟨x, hx⟩ ⟨y, hx.trans p.reachable⟩ := by
          intro x y p
          induction p with
          | nil => intro hx; exact SimpleGraph.Reachable.refl _
          | @cons x y z hxy p ihp =>
            intro hx
            have hy : y ∈ C := hx.trans (SimpleGraph.Adj.reachable hxy)
            exact (SimpleGraph.Adj.reachable (show T.Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)).trans (ihp hy)
        exact hlift w ha
      have hT_acyc : T.IsAcyclic := by
        intro ⟨x, hx⟩ p hp
        let emb : T ↪g F := SimpleGraph.Embedding.induce C
        exact hacyc (p.map emb.toHom) (hp.map emb.injective)
      have hT_tree : T.IsTree := ⟨hT_conn, hT_acyc⟩
      have hT_edges := hT_tree.card_edgeFinset
      have hT_sum := T.sum_degrees_eq_twice_card_edges
      have hex_leaf_T : ∃ u : C, T.degree u ≤ 1 := by
        by_contra hall
        push Not at hall
        have hge : ∑ _u : C, 2 ≤ ∑ u : C, T.degree u :=
          Finset.sum_le_sum fun u _ => hall u
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hge
        have hCpos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.2 ⟨⟨v0, SimpleGraph.Reachable.refl v0⟩⟩
        omega
      obtain ⟨⟨u, huC⟩, hu_deg_T⟩ := hex_leaf_T
      have hu_deg_eq : F.degree u = T.degree ⟨u, huC⟩ := by
        rw [← F.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun w hw => ⟨w, huC.trans ((F.mem_neighborFinset u w).1 hw).reachable⟩)
          ?_ ?_ ?_
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw ⊢
          exact hw
        · intro w1 _ w2 _ h; exact congrArg Subtype.val h
        · intro ⟨w, hwC⟩ hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          exact ⟨w, (F.mem_neighborFinset u w).2 hw, rfl⟩
      have hu_deg1 : F.degree u = 1 := by have := hdeg_pos u; omega
      have hne_nb : (F.neighborFinset u).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he
        have : F.degree u = 0 := by rw [← F.card_neighborFinset_eq_degree, he]; rfl
        omega
      obtain ⟨v, hv_nb⟩ := hne_nb
      have huv : F.Adj u v := (F.mem_neighborFinset u v).1 hv_nb
      have hv_uniq : ∀ w : V, F.Adj u w → w = v := by
        intro w huw
        have hw_nb : w ∈ F.neighborFinset u := (F.mem_neighborFinset u w).2 huw
        have hcard1 : (F.neighborFinset u).card = 1 := by
          rw [F.card_neighborFinset_eq_degree]; exact hu_deg1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hcard1
        have h1 : w = z := Finset.mem_singleton.1 (hz ▸ hw_nb)
        have h2 : v = z := Finset.mem_singleton.1 (hz ▸ hv_nb)
        exact h1.trans h2.symm
      -- Delete {u, v} to form F' on V' = S
      let S : Set V := {w : V | w ≠ u ∧ w ≠ v}
      let F' : SimpleGraph S := F.induce S
      have hF'_acyc : F'.IsAcyclic := by
        intro x p hp
        let emb : F' ↪g F := SimpleGraph.Embedding.induce S
        exact hacyc (p.map emb.toHom) (hp.map emb.injective)
      have hcard' : Fintype.card S < k := by
        rw [← hcard]
        rw [Fintype.card_subtype]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hu_in : u ∈ Finset.univ.filter (· ∈ S) := by rw [heq]; exact Finset.mem_univ u
        simp [S] at hu_in
      have hker' : ∀ x' : S → ℝ, F'.adjMatrix ℝ *ᵥ x' = 0 → x' = 0 := by
        intro x' hx'
        let xu : ℝ := -(∑ w : S, if F.Adj v w.1 then x' w else 0)
        let x : V → ℝ := fun w =>
          if hwu : w = u then xu
          else if hwv : w = v then 0
          else x' ⟨w, hwu, hwv⟩
        have hx_ker : F.adjMatrix ℝ *ᵥ x = 0 := by
          ext w
          simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul, zero_mul,
            Pi.zero_apply]
          by_cases hwu : w = u
          · subst hwu
            have hterm : ∀ z : V, (if F.Adj w z then x z else 0) =
                if z = v then x v else 0 := by
              intro z
              by_cases hzv : z = v
              · subst hzv; simp [huv]
              · have hnot : ¬F.Adj w z := fun h => hzv (hv_uniq z h)
                simp [hzv, hnot]
            simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            simp [x, huv.ne.symm]
          · by_cases hwv : w = v
            · rw [hwv]
              have hsplit : ∑ z : V, (if F.Adj v z then x z else 0) =
                  x u + ∑ z : S, (if F.Adj v z.1 then x' z else 0) := by
                have hpart : ∑ z : V, (if F.Adj v z then x z else 0) =
                    (∑ z ∈ Finset.univ.filter (fun z => z = u ∨ z = v),
                      if F.Adj v z then x z else 0) +
                    (∑ z ∈ Finset.univ.filter (fun z => ¬(z = u ∨ z = v)),
                      if F.Adj v z then x z else 0) :=
                  (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                rw [hpart]
                congr 1
                · have hpair : Finset.univ.filter (fun z : V => z = u ∨ z = v) = {u, v} := by
                    ext z; simp
                  rw [hpair, Finset.sum_pair huv.ne]
                  simp [huv.symm]
                · refine Finset.sum_bij (fun z hz => ⟨z, by simpa [S, not_or] using (Finset.mem_filter.1 hz).2⟩)
                    (fun _ _ => Finset.mem_univ _)
                    (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun b _ => ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [b.2.1, b.2.2]⟩, rfl⟩)
                    (fun z hz => by
                      have hzS : z ≠ u ∧ z ≠ v := by simpa [not_or] using (Finset.mem_filter.1 hz).2
                      simp [x, hzS.1, hzS.2])
              rw [hsplit]
              simp [x, xu]
            · have hwS : w ∈ S := ⟨hwu, hwv⟩
              have hrow := congrFun hx' ⟨w, hwS⟩
              simp only [mulVec, dotProduct, SimpleGraph.adjMatrix_apply, ite_mul, one_mul,
                zero_mul, Pi.zero_apply] at hrow
              have hsplit : ∑ z : V, (if F.Adj w z then x z else 0) =
                  ∑ z : S, (if F.Adj w z.1 then x' z else 0) := by
                have hpart : ∑ z : V, (if F.Adj w z then x z else 0) =
                    (∑ z ∈ Finset.univ.filter (fun z => z = u ∨ z = v),
                      if F.Adj w z then x z else 0) +
                    (∑ z ∈ Finset.univ.filter (fun z => ¬(z = u ∨ z = v)),
                      if F.Adj w z then x z else 0) :=
                  (Finset.sum_filter_add_sum_filter_not _ _ _).symm
                rw [hpart]
                have hzero_uv : ∑ z ∈ Finset.univ.filter (fun z : V => z = u ∨ z = v),
                    (if F.Adj w z then x z else 0) = 0 := by
                  have hpair : Finset.univ.filter (fun z : V => z = u ∨ z = v) = {u, v} := by
                    ext z; simp
                  rw [hpair, Finset.sum_pair huv.ne]
                  have hnot_wu : ¬F.Adj w u := fun h => hwv (hv_uniq w h.symm)
                  simp [hnot_wu, x, huv.ne.symm]
                rw [hzero_uv, zero_add]
                refine Finset.sum_bij (fun z hz => ⟨z, by simpa [S, not_or] using (Finset.mem_filter.1 hz).2⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun b _ => ⟨b.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [b.2.1, b.2.2]⟩, rfl⟩)
                  (fun z hz => by
                    have hzS : z ≠ u ∧ z ≠ v := by simpa [not_or] using (Finset.mem_filter.1 hz).2
                    simp [x, hzS.1, hzS.2])
              rw [hsplit]
              exact hrow
        have hx0 := hker x hx_ker
        ext ⟨w, hwu, hwv⟩
        have := congrFun hx0 w
        simpa [x, hwu, hwv] using this
      obtain ⟨p', hp'_inv, hp'_adj⟩ := ih (Fintype.card S) hcard' F' rfl hF'_acyc hker'
      let p : V → V := fun w =>
        if hwu : w = u then v
        else if hwv : w = v then u
        else (p' ⟨w, hwu, hwv⟩).1
      refine ⟨p, ?_, ?_⟩
      · intro w
        by_cases hwu : w = u
        · subst hwu; simp [p, huv.ne.symm]
        · by_cases hwv : w = v
          · subst hwv; simp [p]
          · have hp_mem := (p' ⟨w, hwu, hwv⟩).2
            simp only [p, dif_neg hwu, dif_neg hwv, dif_neg hp_mem.1, dif_neg hp_mem.2]
            exact congrArg Subtype.val (hp'_inv ⟨w, hwu, hwv⟩)
      · intro w
        by_cases hwu : w = u
        · subst hwu; simp [p, huv]
        · by_cases hwv : w = v
          · subst hwv; simp [p, hwu, huv.symm]
          · simp only [p, dif_neg hwu, dif_neg hwv]
            exact hp'_adj ⟨w, hwu, hwv⟩

/-- Rank = n implies ker(A) = 0. -/
private lemma ker_eq_zero_of_rank_eq_card {V : Type} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hr : A.rank = Fintype.card V) :
    ∀ x : V → ℝ, A *ᵥ x = 0 → x = 0 := by
  intro x hx
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have h2 : Module.finrank ℝ (V → ℝ) = Fintype.card V := Module.finrank_pi ℝ
  have hr' : Module.finrank ℝ (LinearMap.range A.mulVecLin) = Fintype.card V := hr
  have hker0 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hbot : LinearMap.ker A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 hker0
  have hx_mem : x ∈ LinearMap.ker A.mulVecLin := hx
  rw [hbot, Submodule.mem_bot] at hx_mem
  exact hx_mem

/-! ## Tree Perfect-Matching Degree Bounds -/

/-- No triangle in an acyclic graph. -/
private lemma acyclic_no_triangle {V : Type} {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b c : V} (hab : F.Adj a b) (hbc : F.Adj b c) (hca : F.Adj c a) : False := by
  let w : F.Walk a a := .cons hab (.cons hbc (.cons hca .nil))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · simp [w, hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]
    · simp [w, hab.ne.symm, hbc.ne, hca.ne]
  exact hacyc w hcyc

/-- No 4-cycle in an acyclic graph. -/
private lemma acyclic_no_four_cycle {V : Type} {F : SimpleGraph V} (hacyc : F.IsAcyclic)
    {a b c d : V} (hab : F.Adj a b) (hbc : F.Adj b c) (hcd : F.Adj c d) (hda : F.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let w : F.Walk a a := .cons hab (.cons hbc (.cons hcd (.cons hda .nil)))
  have hcyc : w.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [w], ?_⟩
    · simp [w, hab.ne, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]
    · simp [w, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  exact hacyc w hcyc

/-- Fixed-point-free involution implies `Even n`. -/
private lemma even_of_perfectMatching {n : ℕ} (G : SimpleGraph (Fin n))
    (p : Fin n → Fin n) (hinv : ∀ v, p (p v) = v) (hadj : ∀ v, G.Adj v (p v)) :
    Even n := by
  have hne : ∀ v, p v ≠ v := fun v h => (hadj v).ne h.symm
  let A : Finset (Fin n) := Finset.univ.filter (fun v => v.val < (p v).val)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => (p v).val < v.val)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro v hvA hvB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hvA hvB
    omega
  have hunion : A ∪ B = Finset.univ := by
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have : p v ≠ v := hne v
    have : (p v).val ≠ v.val := fun h => this (Fin.ext h)
    omega
  have hcard_eq : A.card = B.card := by
    refine Finset.card_bij (fun v _ => p v) ?_ ?_ ?_
    · intro v hv
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [hinv v]
    · intro v1 _ v2 _ h
      have := congrArg p h
      rwa [hinv, hinv] at this
    · intro w hw
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨p w, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rwa [hinv w]⟩, hinv w⟩
  have htot : A.card + B.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  exact ⟨A.card, by omega⟩

/-- In an acyclic graph with a perfect matching, `2 * d(u) ≤ n` for every vertex `u`. -/
private lemma tree_pm_degree_le (hacyc : G.IsAcyclic)
    (p : Fin n → Fin n) (hinv : ∀ v, p (p v) = v) (hadj : ∀ v, G.Adj v (p v))
    (u : Fin n) : 2 * G.degree u ≤ n := by
  let S1 : Finset (Fin n) := insert u (G.neighborFinset u)
  let M : Finset (Fin n) := (G.neighborFinset u).erase (p u)
  let S2 : Finset (Fin n) := M.image p
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [S2, Finset.mem_image] at hz2
    obtain ⟨w, hwM, rfl⟩ := hz2
    simp only [M, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwM
    simp only [S1, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hz1
    rcases hz1 with hp_eq | hp_adj
    · have : w = p u := by rw [← hp_eq, hinv]
      exact hwM.1 this
    · exact acyclic_no_triangle hacyc hwM.2 (hadj w) hp_adj.symm
  have hcard1 : S1.card = G.degree u + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [SimpleGraph.mem_neighborFinset]),
      G.card_neighborFinset_eq_degree]
  have hcard2 : S2.card = G.degree u - 1 := by
    have hinj : Function.Injective p := Function.LeftInverse.injective hinv
    rw [Finset.card_image_of_injective _ hinj,
      Finset.card_erase_of_mem ((G.mem_neighborFinset u (p u)).2 (hadj u)),
      G.card_neighborFinset_eq_degree]
  have hpos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨p u, (G.mem_neighborFinset u (p u)).2 (hadj u)⟩
  have hle : (S1 ∪ S2).card ≤ n := by
    calc (S1 ∪ S2).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  rw [Finset.card_union_of_disjoint hdisj, hcard1, hcard2] at hle
  omega

/-- In an acyclic graph with a perfect matching, `2 * (d(u) + d(v)) ≤ n + 4` for every edge `u ~ v`. -/
private lemma tree_pm_edge_degree_sum_le (hacyc : G.IsAcyclic)
    (p : Fin n → Fin n) (hinv : ∀ v, p (p v) = v) (hadj : ∀ v, G.Adj v (p v))
    {u v : Fin n} (huv : G.Adj u v) : 2 * (G.degree u + G.degree v) ≤ n + 4 := by
  let Nu : Finset (Fin n) := (G.neighborFinset u).erase v
  let Nv : Finset (Fin n) := (G.neighborFinset v).erase u
  let Core : Finset (Fin n) := {u, v} ∪ Nu ∪ Nv
  let Mu : Finset (Fin n) := Nu.erase (p u)
  let Mv : Finset (Fin n) := Nv.erase (p v)
  let Mates : Finset (Fin n) := (Mu ∪ Mv).image p
  have hNu_Nv_disj : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Nu, Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h1 h2
    exact acyclic_no_triangle hacyc huv h2.2 h1.2.symm
  have huv_Nu_disj : Disjoint ({u, v} : Finset (Fin n)) Nu := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    simp only [Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h2
    rcases h1 with rfl | rfl
    · exact G.loopless.irrefl _ h2.2
    · exact h2.1 rfl
  have huv_Nv_disj : Disjoint ({u, v} : Finset (Fin n)) Nv := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    simp only [Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at h2
    rcases h1 with rfl | rfl
    · exact h2.1 rfl
    · exact G.loopless.irrefl _ h2.2
  have hCore_Mates_disj : Disjoint Core Mates := by
    rw [Finset.disjoint_left]
    intro z hzC hzM
    simp only [Mates, Finset.mem_image, Finset.mem_union] at hzM
    obtain ⟨w, hw, rfl⟩ := hzM
    simp only [Core, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hzC
    rcases hw with hwU | hwV
    · simp only [Mu, Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwU
      obtain ⟨hw_ne_pu, hw_ne_v, huw⟩ := hwU
      rcases hzC with ((hp_u | hp_v) | hp_Nu) | hp_Nv
      · exact hw_ne_pu (by rw [← hp_u, hinv])
      · have : G.Adj w v := by rw [← hp_v]; exact hadj w
        exact acyclic_no_triangle hacyc huv this.symm huw.symm
      · simp only [Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_Nu
        exact acyclic_no_triangle hacyc huw (hadj w) hp_Nu.2.symm
      · simp only [Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_Nv
        have hne_upw : u ≠ p w := fun h => hw_ne_pu (by rw [h, hinv])
        exact acyclic_no_four_cycle hacyc huw (hadj w) hp_Nv.2.symm huv.symm hne_upw hw_ne_v
    · simp only [Mv, Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hwV
      obtain ⟨hw_ne_pv, hw_ne_u, hvw⟩ := hwV
      rcases hzC with ((hp_u | hp_v) | hp_Nu) | hp_Nv
      · have : G.Adj w u := by rw [← hp_u]; exact hadj w
        exact acyclic_no_triangle hacyc huv.symm this.symm hvw.symm
      · exact hw_ne_pv (by rw [← hp_v, hinv])
      · simp only [Nu, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_Nu
        have hne_vpw : v ≠ p w := fun h => hw_ne_pv (by rw [h, hinv])
        exact acyclic_no_four_cycle hacyc hvw (hadj w) hp_Nu.2.symm huv hne_vpw hw_ne_u
      · simp only [Nv, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hp_Nv
        exact acyclic_no_triangle hacyc hvw (hadj w) hp_Nv.2.symm
  have hNu_card : Nu.card = G.degree u - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u v).2 huv), G.card_neighborFinset_eq_degree]
  have hNv_card : Nv.card = G.degree v - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v u).2 huv.symm), G.card_neighborFinset_eq_degree]
  have hCore_card : Core.card = 2 + (G.degree u - 1) + (G.degree v - 1) := by
    have hd1 : Disjoint ({u, v} ∪ Nu) Nv :=
      Finset.disjoint_union_left.2 ⟨huv_Nv_disj, hNu_Nv_disj⟩
    rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint huv_Nu_disj,
      Finset.card_pair huv.ne, hNu_card, hNv_card]
  have hMu_Mv_disj : Disjoint Mu Mv :=
    Disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _) hNu_Nv_disj
  have hMates_card : Mates.card = Mu.card + Mv.card := by
    have hinj : Function.Injective p := Function.LeftInverse.injective hinv
    rw [Finset.card_image_of_injective _ hinj, Finset.card_union_of_disjoint hMu_Mv_disj]
  have hMu_ge : G.degree u - 2 ≤ Mu.card := by
    have h1 : Nu.card - 1 ≤ Mu.card := Finset.pred_card_le_card_erase
    omega
  have hMv_ge : G.degree v - 2 ≤ Mv.card := by
    have h1 : Nv.card - 1 ≤ Mv.card := Finset.pred_card_le_card_erase
    omega
  have hdu_pos : 1 ≤ G.degree u := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨v, (G.mem_neighborFinset u v).2 huv⟩
  have hdv_pos : 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨u, (G.mem_neighborFinset v u).2 huv.symm⟩
  have hle : (Core ∪ Mates).card ≤ n := by
    calc (Core ∪ Mates).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  rw [Finset.card_union_of_disjoint hCore_Mates_disj, hCore_card, hMates_card] at hle
  omega

/-! ## Small Even Tree Cases (`n = 2`, `n = 4`, `n = 6`) -/

/-- For `n = 2`, `μ₂ = 0` because the all-ones vector is in `ker(L)` and `L ⪰ 0`. -/
private lemma lapEig_one_eq_zero_of_n_eq_two (hn : n = 2) :
    lapEig G ⟨1, by simp; omega⟩ = 0 := by
  subst hn
  have h1 : G.lapMatrix ℝ *ᵥ (fun _ : Fin 2 => (1 : ℝ)) = 0 := by
    ext u
    simp only [mulVec, dotProduct, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply,
      mul_one, Finset.sum_sub_distrib, Pi.zero_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    have hcard : (∑ v : Fin 2, if G.Adj u v then (1 : ℝ) else 0) = (G.degree u : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have : (Finset.univ.filter (fun v => G.Adj u v)).card = G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      exact_mod_cast this
    rw [hcard, sub_self]
  have hdet0 : (G.lapMatrix ℝ).det = 0 := by
    by_contra hne
    have h0 : (fun _ : Fin 2 => (1 : ℝ)) = 0 := by
      have := congrArg (fun v => (G.lapMatrix ℝ)⁻¹ *ᵥ v) h1
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hne),
        Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have : (1 : ℝ) = 0 := congrFun h0 0
    norm_num at this
  have hdet_prod : (G.lapMatrix ℝ).det = lapEig G ⟨0, by decide⟩ * lapEig G ⟨1, by decide⟩ := by
    rw [(lap_isHermitian G).det_eq_prod_eigenvalues]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    rw [← Equiv.prod_comp (eqv 2)]
    have hcard2 : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
    have hprod : ∀ (f : Fin (Fintype.card (Fin 2)) → ℝ),
        ∏ i : Fin (Fintype.card (Fin 2)), f i = f ⟨0, by decide⟩ * f ⟨1, by decide⟩ := by
      intro f
      have : (Finset.univ : Finset (Fin (Fintype.card (Fin 2)))) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
        ext ⟨i, hi⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq, true_iff]; omega
      rw [this, Finset.prod_pair (by decide)]
    rw [hprod]
    simp only [lapEig, eigenvalues_eq, Equiv.symm_apply_apply]
  rw [hdet_prod] at hdet0
  have hnn1 := lap_eig_nonneg G ⟨1, by decide⟩
  have hord : lapEig G ⟨1, by decide⟩ ≤ lapEig G ⟨0, by decide⟩ :=
    (lap_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.2 (by decide))
  rcases mul_eq_zero.1 hdet0 with h0 | h1
  · linarith
  · exact h1

/-- For a 4-vertex tree with a perfect matching, `μ₂ ≤ 2`. -/
private lemma lapEig_one_le_two_of_n_eq_four (hn : n = 4) (hacyc : G.IsAcyclic)
    (hm : G.edgeFinset.card = 3) (hdeg_ge1 : ∀ v : Fin n, 1 ≤ G.degree v)
    (hdeg_le : ∀ v : Fin n, G.degree v ≤ 2) :
    lapEig G ⟨1, by simp; omega⟩ ≤ 2 := by
  have hsum : ∑ v : Fin n, G.degree v = 6 := by
    rw [G.sum_degrees_eq_twice_card_edges, hm]
  let D2 : Finset (Fin n) := Finset.univ.filter (fun v => G.degree v = 2)
  have hD2_card : D2.card = 2 := by
    have hsplit : ∑ v : Fin n, G.degree v =
        (∑ v ∈ D2, G.degree v) + (∑ v ∈ Finset.univ.filter (fun v => ¬(G.degree v = 2)), G.degree v) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have h1 : ∑ v ∈ D2, G.degree v = 2 * D2.card := by
      calc ∑ v ∈ D2, G.degree v = ∑ _v ∈ D2, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
        _ = 2 * D2.card := by simp [mul_comm]
    have h2 : ∑ v ∈ Finset.univ.filter (fun v => ¬(G.degree v = 2)), G.degree v =
        (Finset.univ.filter (fun v => ¬(G.degree v = 2))).card := by
      calc ∑ v ∈ Finset.univ.filter (fun v => ¬(G.degree v = 2)), G.degree v
          = ∑ _v ∈ Finset.univ.filter (fun v => ¬(G.degree v = 2)), 1 := by
            apply Finset.sum_congr rfl; intro v hv
            have hne := (Finset.mem_filter.1 hv).2
            have := hdeg_le v; have := hdeg_ge1 v; omega
        _ = _ := by simp
    have htot : D2.card + (Finset.univ.filter (fun v => ¬(G.degree v = 2))).card = n := by
      rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨u, v, huv_ne, hD2_eq⟩ := Finset.card_eq_two.1 hD2_card
  have huD2 : u ∈ D2 := by rw [hD2_eq]; exact Finset.mem_insert_self u {v}
  have hvD2 : v ∈ D2 := by rw [hD2_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have hdu : G.degree u = 2 := (Finset.mem_filter.1 huD2).2
  have hdv : G.degree v = 2 := (Finset.mem_filter.1 hvD2).2
  have huv : G.Adj u v := by
    by_contra hnot
    let Rest : Finset (Fin n) := (Finset.univ.erase u).erase v
    have hRest_card : Rest.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨huv_ne.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    have hNu_sub : G.neighborFinset u ⊆ Rest := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hnot (h ▸ hw), hw.ne.symm⟩
    have hNv_sub : G.neighborFinset v ⊆ Rest := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hw.ne.symm, fun h => hnot (h ▸ hw.symm)⟩
    have hNu_eq : G.neighborFinset u = Rest :=
      Finset.eq_of_subset_of_card_le hNu_sub (by rw [hRest_card, G.card_neighborFinset_eq_degree, hdu])
    have hNv_eq : G.neighborFinset v = Rest :=
      Finset.eq_of_subset_of_card_le hNv_sub (by rw [hRest_card, G.card_neighborFinset_eq_degree, hdv])
    obtain ⟨a, b, hab_ne, hRest_eq⟩ := Finset.card_eq_two.1 hRest_card
    have hua : G.Adj u a := (G.mem_neighborFinset u a).1 (hNu_eq ▸ hRest_eq ▸ Finset.mem_insert_self a {b})
    have hub : G.Adj u b := (G.mem_neighborFinset u b).1 (hNu_eq ▸ hRest_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    have hva : G.Adj v a := (G.mem_neighborFinset v a).1 (hNv_eq ▸ hRest_eq ▸ Finset.mem_insert_self a {b})
    have hvb : G.Adj v b := (G.mem_neighborFinset v b).1 (hNv_eq ▸ hRest_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact acyclic_no_four_cycle hacyc hua hva.symm hvb hub.symm huv_ne hab_ne
  let w : Fin n → ℝ := fun i => if i = u then 1 else if i = v then -1 else 0
  apply cf2_upper (lap_isHermitian G) (by omega) 2 w
  intro x hxw
  have hxuv : x u = x v := by
    have hdot : x ⬝ᵥ w = x u - x v := by
      unfold dotProduct
      have hterm : ∀ i : Fin n, x i * w i = (if i = u then x i else 0) + (if i = v then -x i else 0) := by
        intro i; simp only [w]
        by_cases hiu : i = u
        · subst hiu; simp [huv_ne]
        · by_cases hiv : i = v
          · subst hiv; simp [hiu]
          · simp [hiu, hiv]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    linarith
  have hquad := two_mul_lap_quad G x
  have hbound : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b then (x a - x b) ^ 2 else 0) ≤
      ∑ a : Fin n, ∑ b : Fin n,
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * (x a ^ 2 + x b ^ 2) else 0) := by
    apply Finset.sum_le_sum; intro a _
    apply Finset.sum_le_sum; intro b _
    by_cases hab : G.Adj a b
    · by_cases huv_pair : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
      · rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp [hab, hxuv]
        · simp [hab, hxuv]
      · simp only [hab, huv_pair, not_false_eq_true, and_self, ite_true]
        nlinarith [sq_nonneg (x a + x b)]
    · simp [hab]
  have hnonuv_deg : ∀ a : Fin n,
      (Finset.univ.filter (fun b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)))).card ≤ 1 := by
    intro a
    by_cases hau : a = u
    · subst hau
      have hsub : Finset.univ.filter (fun b => G.Adj a b ∧ ¬((a = a ∧ b = v) ∨ (a = v ∧ b = a))) ⊆
          (G.neighborFinset a).erase v := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_erase.2 ⟨fun h => hb.2 (Or.inl h), (G.mem_neighborFinset a b).2 hb.1⟩
      calc _ ≤ ((G.neighborFinset a).erase v).card := Finset.card_le_card hsub
        _ = G.degree a - 1 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a v).2 huv), G.card_neighborFinset_eq_degree]
        _ = 1 := by omega
    · by_cases hav : a = v
      · subst hav
        have hsub : Finset.univ.filter (fun b => G.Adj a b ∧ ¬((a = u ∧ b = a) ∨ (a = a ∧ b = u))) ⊆
            (G.neighborFinset a).erase u := by
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact Finset.mem_erase.2 ⟨fun h => hb.2 (Or.inr h), (G.mem_neighborFinset a b).2 hb.1⟩
        calc _ ≤ ((G.neighborFinset a).erase u).card := Finset.card_le_card hsub
          _ = G.degree a - 1 := by
            rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a u).2 huv.symm), G.card_neighborFinset_eq_degree]
          _ = 1 := by omega
      · have ha_not_D2 : a ∉ D2 := by rw [hD2_eq]; simp [hau, hav]
        have hda_ne2 : G.degree a ≠ 2 := fun h => ha_not_D2 (Finset.mem_filter.2 ⟨Finset.mem_univ a, h⟩)
        have hda1 : G.degree a ≤ 1 := by have := hdeg_le a; omega
        have hsub : Finset.univ.filter (fun b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ⊆
            G.neighborFinset a := by
          intro b hb
          exact (G.mem_neighborFinset a b).2 (Finset.mem_filter.1 hb).2.1
        calc _ ≤ (G.neighborFinset a).card := Finset.card_le_card hsub
          _ = G.degree a := G.card_neighborFinset_eq_degree a
          _ ≤ 1 := hda1
  have hrhs_le : ∑ a : Fin n, ∑ b : Fin n,
      (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * (x a ^ 2 + x b ^ 2) else 0) ≤
      4 * (x ⬝ᵥ x) := by
    have hsplit : ∀ a b : Fin n,
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * (x a ^ 2 + x b ^ 2) else 0) =
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * x a ^ 2 else 0) +
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * x b ^ 2 else 0) := by
      intro a b; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin n, ∑ b : Fin n,
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * x a ^ 2 else 0) ≤
        2 * (x ⬝ᵥ x) := by
      rw [dotProduct, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc : ((Finset.univ.filter (fun b => G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)))).card : ℝ) ≤ 1 := by
        exact_mod_cast hnonuv_deg a
      nlinarith [sq_nonneg (x a)]
    have h2 : ∑ a : Fin n, ∑ b : Fin n,
        (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * x b ^ 2 else 0) ≤
        2 * (x ⬝ᵥ x) := by
      rw [Finset.sum_comm]
      have hsw : ∀ b : Fin n,
          ∑ a : Fin n, (if G.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u)) then 2 * x b ^ 2 else 0) =
          ∑ a : Fin n, (if G.Adj b a ∧ ¬((b = u ∧ a = v) ∨ (b = v ∧ a = u)) then 2 * x b ^ 2 else 0) := by
        intro b; apply Finset.sum_congr rfl; intro a _
        congr 1; exact propext ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim (fun ⟨r1, r2⟩ => Or.inr ⟨r2, r1⟩) (fun ⟨r1, r2⟩ => Or.inl ⟨r2, r1⟩))⟩,
          fun ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (h.elim (fun ⟨r1, r2⟩ => Or.inr ⟨r2, r1⟩) (fun ⟨r1, r2⟩ => Or.inl ⟨r2, r1⟩))⟩⟩
      simp_rw [hsw]
      exact h1
    linarith
  linarith

/-- For a 6-vertex tree with a perfect matching, `μ₂ ≤ 4`. -/
private lemma lapEig_one_le_four_of_n_eq_six (hn : n = 6)
    (hm : G.edgeFinset.card = 5)
    (hdeg_pos : ∀ v : Fin n, 1 ≤ G.degree v)
    (hdeg_le : ∀ v : Fin n, G.degree v ≤ 3)
    (hedge_le : ∀ u v : Fin n, G.Adj u v → G.degree u + G.degree v ≤ 5) :
    lapEig G ⟨1, by simp; omega⟩ ≤ 4 := by
  by_cases hall4 : ∀ u v : Fin n, G.Adj u v → G.degree u + G.degree v ≤ 4
  · have h1 := anderson_morley G (by omega) hdeg_pos 4 (fun u v huv => by exact_mod_cast hall4 u v huv)
    have hord : lapEig G ⟨1, by simp; omega⟩ ≤ lapEig G ⟨0, by simp; omega⟩ :=
      (lap_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
    linarith
  · push Not at hall4
    obtain ⟨u0, v0, hu0v0, hgt4⟩ := hall4
    have hu_exists : ∃ u : Fin n, G.degree u = 3 := by
      have := hdeg_le u0; have := hdeg_le v0
      by_cases h : G.degree u0 = 3
      · exact ⟨u0, h⟩
      · exact ⟨v0, by omega⟩
    obtain ⟨u, hdu⟩ := hu_exists
    let w : Fin n → ℝ := Pi.single u 1
    apply cf2_upper (lap_isHermitian G) (by omega) 4 w
    intro x hxw
    have hxu : x u = 0 := by
      have : x ⬝ᵥ w = x u := by simp [dotProduct, w, Pi.single_apply]
      linarith
    have hGu_edges : (∑ a ∈ Finset.univ.erase u,
        (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card) = 4 := by
      have htot := G.sum_degrees_eq_twice_card_edges
      rw [hm] at htot
      have hsplit : ∑ a : Fin n, G.degree a =
          G.degree u + ∑ a ∈ Finset.univ.erase u, G.degree a :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ u)).symm
      have hdeg_split : ∀ a ∈ Finset.univ.erase u,
          G.degree a = (if G.Adj a u then 1 else 0) +
            (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card := by
        intro a _
        rw [← G.card_neighborFinset_eq_degree]
        have hpart : (G.neighborFinset a).card =
            ((G.neighborFinset a).filter (· = u)).card +
            ((G.neighborFinset a).filter (fun b => ¬(b = u))).card :=
          (Finset.card_filter_add_card_filter_not _).symm
        rw [hpart]
        congr 1
        · by_cases hau : G.Adj a u
          · have : (G.neighborFinset a).filter (· = u) = {u} := by
              ext b
              simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨h ▸ hau, h⟩⟩
            rw [this]; simp [hau]
          · have : (G.neighborFinset a).filter (· = u) = ∅ := by
              ext b; simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
                iff_false, not_and]; intro hab hbu; subst hbu; exact hau hab
            rw [this]; simp [hau]
        · congr 1; ext b; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hsum_adj_u : ∑ a ∈ Finset.univ.erase u, (if G.Adj a u then 1 else 0) = 3 := by
        have : ∑ a ∈ Finset.univ.erase u, (if G.Adj a u then 1 else 0) =
            ∑ a : Fin n, (if G.Adj u a then 1 else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
          simp only [G.irrefl, ite_false, zero_add]
          apply Finset.sum_congr rfl; intro a _; simp [G.adj_comm]
        rw [this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        have : (Finset.univ.filter (fun a => G.Adj u a)).card = G.degree u := by
          rw [← G.card_neighborFinset_eq_degree]; congr 1; ext a; simp [SimpleGraph.mem_neighborFinset]
        omega
      have hsum_er : ∑ a ∈ Finset.univ.erase u, G.degree a =
          (∑ a ∈ Finset.univ.erase u, if G.Adj a u then 1 else 0) +
          ∑ a ∈ Finset.univ.erase u, (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl hdeg_split
      omega
    have hdeg_Gu_le2 : ∀ a : Fin n, a ≠ u →
        (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card ≤ 2 := by
      intro a hau
      by_contra hgt2
      let Na := Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)
      have hNa_ge3 : 3 ≤ Na.card := by dsimp only [Na]; omega
      have hNa_sub : Na ⊆ (Finset.univ.erase u).erase a := by
        intro b hb
        simp only [Na, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_erase.2 ⟨hb.2.ne.symm, Finset.mem_erase.2 ⟨hb.1, Finset.mem_univ b⟩⟩
      have hsum_Na : Na.card ≤ ∑ b ∈ Na, (Finset.univ.filter (fun c => c ≠ u ∧ G.Adj b c)).card := by
        calc Na.card = ∑ _b ∈ Na, 1 := by simp
          _ ≤ ∑ b ∈ Na, (Finset.univ.filter (fun c => c ≠ u ∧ G.Adj b c)).card :=
            Finset.sum_le_sum fun b hb => by
              have hba : G.Adj b a := (Finset.mem_filter.1 hb).2.2.symm
              exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, hau, hba⟩⟩
      have h1 : Na.card + ∑ c ∈ (Finset.univ.erase u).erase a,
          (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj c b)).card =
          ∑ c ∈ Finset.univ.erase u,
            (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj c b)).card :=
        Finset.add_sum_erase (Finset.univ.erase u)
          (fun c => (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj c b)).card)
          (Finset.mem_erase.2 ⟨hau, Finset.mem_univ a⟩)
      have h2 : ∑ b ∈ Na, (Finset.univ.filter (fun c => c ≠ u ∧ G.Adj b c)).card ≤
          ∑ c ∈ (Finset.univ.erase u).erase a,
            (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj c b)).card :=
        Finset.sum_le_sum_of_subset hNa_sub
      omega
    have hdeg_Gu_adj_le1 : ∀ a : Fin n, G.Adj a u →
        (Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card ≤ 1 := by
      intro a hau
      have hda : G.degree a ≤ 2 := by have := hedge_le a u hau; omega
      have hsub : Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b) ⊆ (G.neighborFinset a).erase u := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_erase.2 ⟨hb.1, (G.mem_neighborFinset a b).2 hb.2⟩
      calc _ ≤ ((G.neighborFinset a).erase u).card := Finset.card_le_card hsub
        _ = G.degree a - 1 := by
          rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a u).2 hau), G.card_neighborFinset_eq_degree]
        _ ≤ 1 := by omega
    have hquad := two_mul_lap_quad G x
    have hbound : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b then (x a - x b) ^ 2 else 0) ≤
        8 * (x ⬝ᵥ x) := by
      have hstep1 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b then (x a - x b) ^ 2 else 0) ≤
          ∑ a : Fin n, ∑ b : Fin n,
            (if G.Adj a b then
              (if a = u then x b ^ 2
               else if b = u then x a ^ 2
               else 2 * (x a ^ 2 + x b ^ 2)) else 0) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        split_ifs with hab hau hbu
        · subst hau; simp [hxu]
        · subst hbu; simp [hxu]
        · nlinarith [sq_nonneg (x a + x b)]
        · rfl
      have hstep2 : ∑ a : Fin n, ∑ b : Fin n,
          (if G.Adj a b then
            (if a = u then x b ^ 2
             else if b = u then x a ^ 2
             else 2 * (x a ^ 2 + x b ^ 2)) else 0) =
          (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ a = u then x b ^ 2 else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ b = u then x a ^ 2 else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x a ^ 2 else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x b ^ 2 else 0) := by
        have hterm : ∀ a b : Fin n,
            (if G.Adj a b then
              (if a = u then x b ^ 2 else if b = u then x a ^ 2 else 2 * (x a ^ 2 + x b ^ 2)) else 0) =
            (if G.Adj a b ∧ a = u then x b ^ 2 else 0) +
            (if G.Adj a b ∧ b = u then x a ^ 2 else 0) +
            (if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x a ^ 2 else 0) +
            (if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x b ^ 2 else 0) := by
          intro a b
          by_cases hab : G.Adj a b
          · by_cases hau : a = u
            · subst hau; have hbu : b ≠ a := hab.ne.symm; simp [hab, hbu]
            · by_cases hbu : b = u
              · subst hbu; simp [hab, hau]
              · simp [hab, hau, hbu]; ring
          · simp [hab]
        simp_rw [hterm, Finset.sum_add_distrib]
      have hp1 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b ∧ a = u then x b ^ 2 else 0) =
          ∑ a : Fin n, (if G.Adj a u then x a ^ 2 else 0) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have : ∀ a : Fin n, (if G.Adj a b ∧ a = u then x b ^ 2 else 0) =
            if a = u then (if G.Adj b u then x b ^ 2 else 0) else 0 := by
          intro a; by_cases hau : a = u
          · subst hau; simp [G.adj_comm]
          · simp [hau]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hp2 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b ∧ b = u then x a ^ 2 else 0) =
          ∑ a : Fin n, (if G.Adj a u then x a ^ 2 else 0) := by
        apply Finset.sum_congr rfl; intro a _
        have : ∀ b : Fin n, (if G.Adj a b ∧ b = u then x a ^ 2 else 0) =
            if b = u then (if G.Adj a u then x a ^ 2 else 0) else 0 := by
          intro b; by_cases hbu : b = u
          · subst hbu; simp
          · simp [hbu]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hp3 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x a ^ 2 else 0) =
          ∑ a : Fin n, (if a ≠ u then
            ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) * (2 * x a ^ 2) else 0) := by
        apply Finset.sum_congr rfl; intro a _
        by_cases hau : a = u
        · simp [hau]
        · simp only [hau, ne_eq, not_false_eq_true, ite_true, true_and]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          congr 1; congr 1; congr 1; ext b; simp [and_comm]
      have hp4 : ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x b ^ 2 else 0) =
          ∑ a : Fin n, (if a ≠ u then
            ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) * (2 * x a ^ 2) else 0) := by
        rw [Finset.sum_comm]
        have hsw : ∀ b : Fin n,
            ∑ a : Fin n, (if G.Adj a b ∧ a ≠ u ∧ b ≠ u then 2 * x b ^ 2 else 0) =
            ∑ a : Fin n, (if G.Adj b a ∧ b ≠ u ∧ a ≠ u then 2 * x b ^ 2 else 0) := by
          intro b; apply Finset.sum_congr rfl; intro a _
          congr 1; exact propext ⟨fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
        simp_rw [hsw]
        exact hp3
      rw [hstep2, hp1, hp2, hp3, hp4] at hstep1
      calc ∑ a : Fin n, ∑ b : Fin n, (if G.Adj a b then (x a - x b) ^ 2 else 0)
          ≤ ∑ a : Fin n,
              ((if G.Adj a u then x a ^ 2 else 0) + (if G.Adj a u then x a ^ 2 else 0) +
               (if a ≠ u then ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) * (2 * x a ^ 2) else 0) +
               (if a ≠ u then ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) * (2 * x a ^ 2) else 0)) := by
            simpa [Finset.sum_add_distrib] using hstep1
        _ ≤ ∑ a : Fin n, 8 * (x a * x a) := by
            apply Finset.sum_le_sum; intro a _
            by_cases hau : a = u
            · subst hau; simp [hxu]
            · by_cases hadj : G.Adj a u
              · simp only [hadj, hau, ne_eq, not_false_eq_true, ite_true]
                have hc : ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) ≤ 1 := by
                  exact_mod_cast hdeg_Gu_adj_le1 a hadj
                nlinarith [sq_nonneg (x a)]
              · simp only [hadj, hau, ne_eq, not_false_eq_true, ite_true, ite_false]
                have hc : ((Finset.univ.filter (fun b => b ≠ u ∧ G.Adj a b)).card : ℝ) ≤ 2 := by
                  exact_mod_cast hdeg_Gu_le2 a hau
                nlinarith [sq_nonneg (x a)]
        _ = 8 * (x ⬝ᵥ x) := by rw [dotProduct, Finset.mul_sum]
    linarith

/-! ## Main Theorem: Conjecture #239534 -/

/-- **Duhamel–Cazenave Open Conjecture #239534** (`arXiv:2611.03879v1`, Section 7):
    For every finite simple connected graph `G` on `n ≥ 2` vertices with `m` edges,
    `μ₂(G) + rank(A(G)) ≤ 2m`. -/
theorem conjecture_239534 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h2 : 2 ≤ n) (hc : G.Connected) :
    lapEig G ⟨1, by simp; omega⟩ + ((G.adjMatrix ℝ).rank : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
  have hmu2_le_m : lapEig G ⟨1, by simp; omega⟩ ≤ (G.edgeFinset.card : ℝ) := lapEig_one_le_m G h2
  have hrk_le_n : (G.adjMatrix ℝ).rank ≤ n := by
    simpa [Fintype.card_fin] using (G.adjMatrix ℝ).rank_le_width
  have hm_ge : n - 1 ≤ G.edgeFinset.card := by
    have h := hc.card_vert_le_card_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card,
      ← SimpleGraph.edgeFinset_card] at h
    omega
  by_cases hm_ge_n : n ≤ G.edgeFinset.card
  · have hrk_le_m : ((G.adjMatrix ℝ).rank : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast le_trans hrk_le_n hm_ge_n
    linarith
  have hm_eq : G.edgeFinset.card = n - 1 := by omega
  by_cases hrk_lt : (G.adjMatrix ℝ).rank ≤ n - 1
  · have hrk_le_m : ((G.adjMatrix ℝ).rank : ℝ) ≤ (G.edgeFinset.card : ℝ) := by
      exact_mod_cast le_trans hrk_lt (le_of_eq hm_eq.symm)
    linarith
  have hrk_eq : (G.adjMatrix ℝ).rank = n := by omega
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hc, ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← SimpleGraph.edgeFinset_card]
    omega
  have hacyc : G.IsAcyclic := htree.isAcyclic
  have hker : ∀ x : Fin n → ℝ, G.adjMatrix ℝ *ᵥ x = 0 → x = 0 :=
    ker_eq_zero_of_rank_eq_card (G.adjMatrix ℝ) (by simpa [Fintype.card_fin] using hrk_eq)
  obtain ⟨p, hp_inv, hp_adj⟩ :=
    acyclic_ker_zero_has_perfectMatching n G (Fintype.card_fin n) hacyc hker
  have heven : Even n := even_of_perfectMatching G p hp_inv hp_adj
  have hdeg_pos : ∀ v : Fin n, 1 ≤ G.degree v := fun v => by
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨p v, (G.mem_neighborFinset v (p v)).2 (hp_adj v)⟩
  have hdeg_le : ∀ v : Fin n, 2 * G.degree v ≤ n :=
    tree_pm_degree_le G hacyc p hp_inv hp_adj
  have hedge_le : ∀ u v : Fin n, G.Adj u v → 2 * (G.degree u + G.degree v) ≤ n + 4 :=
    fun u v huv => tree_pm_edge_degree_sum_le G hacyc p hp_inv hp_adj huv
  suffices hmu2_le : lapEig G ⟨1, by simp; omega⟩ ≤ (n : ℝ) - 2 by
    have hm_real : (G.edgeFinset.card : ℝ) = (n : ℝ) - 1 := by
      have : G.edgeFinset.card + 1 = n := by omega
      have hcast : (G.edgeFinset.card : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    have hrk_real : ((G.adjMatrix ℝ).rank : ℝ) = (n : ℝ) := by exact_mod_cast hrk_eq
    linarith
  obtain ⟨k, hk⟩ := heven
  by_cases hn2 : n = 2
  · rw [lapEig_one_eq_zero_of_n_eq_two G hn2]; subst hn2; norm_num
  by_cases hn4 : n = 4
  · have h := lapEig_one_le_two_of_n_eq_four G hn4 hacyc (by omega) hdeg_pos (fun v => by have := hdeg_le v; omega)
    have hn4r : (n : ℝ) = 4 := by exact_mod_cast hn4
    linarith
  by_cases hn6 : n = 6
  · have h := lapEig_one_le_four_of_n_eq_six G hn6 (by omega) hdeg_pos
      (fun v => by have := hdeg_le v; omega) (fun u v huv => by have := hedge_le u v huv; omega)
    have hn6r : (n : ℝ) = 6 := by exact_mod_cast hn6
    linarith
  have hn8 : 8 ≤ n := by omega
  have hAM := anderson_morley G (by omega) hdeg_pos ((n : ℝ) / 2 + 2) (fun u v huv => by
    have h := hedge_le u v huv
    have hcast : (2 : ℝ) * ((G.degree u : ℝ) + (G.degree v : ℝ)) ≤ (n : ℝ) + 4 := by exact_mod_cast h
    linarith)
  have hord : lapEig G ⟨1, by simp; omega⟩ ≤ lapEig G ⟨0, by simp; omega⟩ :=
    (lap_isHermitian G).eigenvalues₀_antitone (Fin.mk_le_mk.2 (by omega))
  have hn8r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  linarith

end Conjecture239534

#print axioms Conjecture239534.conjecture_239534
