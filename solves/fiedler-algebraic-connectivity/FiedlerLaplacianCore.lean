import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Matrix.PosDef

/-!
# The graph Laplacian and Fiedler's algebraic connectivity

Eigenvalues are indexed in increasing order, with multiplicity. The second entry
is the minimum of the Rayleigh quotient over nonzero functions of vertex sum zero.
The statements apply to disconnected graphs as well.
-/

open Finset Matrix

noncomputable section

namespace FiedlerLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The Dirichlet energy counts each undirected edge twice in the double sum. -/
theorem dirichlet_energy (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) = (1 / 2 : ℝ) *
      ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
  rw [← toLinearMap₂'_apply', G.lapMatrix_toLinearMap₂' ℝ x]
  ring

/-- The real Laplacian is positive semidefinite. -/
theorem lapMatrix_posSemidef : (G.lapMatrix ℝ).PosSemidef := G.posSemidef_lapMatrix ℝ

/-- Every real vertex function has nonnegative Dirichlet energy. -/
theorem dirichlet_energy_nonneg (x : V → ℝ) : 0 ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rw [dirichlet_energy]
  positivity

/-- Constant functions of value one have zero Laplacian. -/
theorem lapMatrix_mulVec_one : G.lapMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = 0 :=
  G.lapMatrix_mulVec_one_eq_zero ℝ

/-- Eigenvalues indexed by vertices are nonnegative. -/
theorem eigenvalues_nonneg (i : V) : 0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i :=
  (G.posSemidef_lapMatrix ℝ).eigenvalues_nonneg i

private abbrev indexEquiv (V : Type*) [Fintype V] : Fin (Fintype.card V) ≃ V :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

/-- Eigenvalues in Mathlib's decreasing order are nonnegative. -/
theorem eigenvalues₀_nonneg (k : Fin (Fintype.card V)) :
    0 ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues₀ k := by
  simpa [Matrix.IsHermitian.eigenvalues, indexEquiv] using eigenvalues_nonneg G (indexEquiv V k)

/-- Laplacian eigenvalues in increasing order, repeated according to multiplicity
(reversing Mathlib's `eigenvalues₀`). -/
def lapEigenvalue (k : Fin (Fintype.card V)) : ℝ := (G.isHermitian_lapMatrix ℝ).eigenvalues₀ k.rev

/-- Reversing Mathlib's spectral order gives a monotone enumeration. -/
theorem lapEigenvalue_monotone : Monotone (lapEigenvalue G) :=
  fun _ _ h => (G.isHermitian_lapMatrix ℝ).eigenvalues₀_antitone (Fin.rev_le_rev.mpr h)

/-- All entries of the increasing enumeration are nonnegative. -/
theorem lapEigenvalue_nonneg (k : Fin (Fintype.card V)) : 0 ≤ lapEigenvalue G k :=
  eigenvalues₀_nonneg G k.rev

private abbrev vertexIndex (V : Type*) [Fintype V] : Fin (Fintype.card V) ≃ V :=
  Fin.revPerm.trans (indexEquiv V)

private theorem eigenvalue_vertexIndex (k : Fin (Fintype.card V)) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues (vertexIndex V k) = lapEigenvalue G k := by
  simp [Matrix.IsHermitian.eigenvalues, vertexIndex, indexEquiv, lapEigenvalue, Fin.revPerm]

/-- On a nonempty vertex type, the least Laplacian eigenvalue is zero. -/
theorem lapEigenvalue_zero [Nonempty V] : lapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 := by
  have h := G.zero_mem_spectrum_lapMatrix ℝ
  rw [(G.isHermitian_lapMatrix ℝ).spectrum_real_eq_range_eigenvalues] at h
  obtain ⟨v, hv⟩ := h
  obtain ⟨k, rfl⟩ := (vertexIndex V).surjective v
  rw [eigenvalue_vertexIndex] at hv
  exact le_antisymm ((lapEigenvalue_monotone G (show (⟨0, _⟩ : Fin _) ≤ k from k.zero_le)).trans
    hv.le) (lapEigenvalue_nonneg G _)

/-- The kernel consists of functions equal at the endpoints of each edge. -/
theorem ker_iff_forall_adj (x : V → ℝ) :
    G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ u v, G.Adj u v → x u = x v :=
  G.lapMatrix_mulVec_eq_zero_iff_forall_adj

/-- Kernel functions are precisely the functions constant on each component. -/
theorem ker_iff_forall_reachable (x : V → ℝ) :
    G.lapMatrix ℝ *ᵥ x = 0 ↔ ∀ u v, G.Reachable u v → x u = x v :=
  G.lapMatrix_mulVec_eq_zero_iff_forall_reachable

/-- Descend a harmonic function to components, with inverse given by pullback. -/
def lapKernelEquivComponents :
    LinearMap.ker (G.lapMatrix ℝ).mulVecLin ≃ₗ[ℝ] (G.ConnectedComponent → ℝ) where
  toFun x := Quot.lift x.val ((ker_iff_forall_reachable G x.val).mp x.property)
  invFun f := ⟨fun u => f (G.connectedComponentMk u), (ker_iff_forall_reachable G _).mpr
    fun _ _ h => congrArg f (SimpleGraph.ConnectedComponent.sound h)⟩
  left_inv _ := rfl
  right_inv _ := funext fun c => Quot.inductionOn c fun _ => rfl
  map_add' _ _ := funext fun c => Quot.inductionOn c fun _ => rfl
  map_smul' _ _ := funext fun c => Quot.inductionOn c fun _ => rfl

/-- The Laplacian nullity equals the number of components. -/
theorem finrank_ker_lapMatrix_eq_card_components :
    Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) = Fintype.card G.ConnectedComponent := by
  rw [(lapKernelEquivComponents G).finrank_eq, Module.finrank_pi]

/-- On a nonempty vertex type, a graph is connected exactly when its Laplacian has nullity one. -/
theorem connected_iff_finrank_ker_lapMatrix_eq_one [Nonempty V] :
    G.Connected ↔ Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) = 1 := by
  rw [finrank_ker_lapMatrix_eq_card_components, Fintype.card_eq_one_iff]
  constructor
  · intro h
    let := h.preconnected.subsingleton_connectedComponent
    exact ⟨G.connectedComponentMk (Classical.arbitrary V), fun _ => Subsingleton.elim ..⟩
  · rintro ⟨_, h⟩
    exact ⟨fun u v => SimpleGraph.ConnectedComponent.exact ((h (G.connectedComponentMk u)).trans
      (h (G.connectedComponentMk v)).symm)⟩

/-- Fiedler's algebraic connectivity is the second-smallest Laplacian eigenvalue, counted with multiplicity. -/
def fiedlerVal (hn : 2 ≤ Fintype.card V) : ℝ := lapEigenvalue G ⟨1, by omega⟩

private theorem nullity_eq_zero_count :
    Module.finrank ℝ (G.lapMatrix ℝ).mulVecLin.ker =
      Fintype.card {k // lapEigenvalue G k = 0} := by
  classical
  let e := (vertexIndex V).subtypeEquiv (p := fun k => lapEigenvalue G k = 0)
    (q := fun i => (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0)
    fun k => by rw [eigenvalue_vertexIndex]
  rw [Fintype.card_congr e]
  have hr := (G.lapMatrix ℝ).mulVecLin.finrank_range_add_finrank_ker
  change (G.lapMatrix ℝ).rank + _ = _ at hr
  rw [(G.isHermitian_lapMatrix ℝ).rank_eq_card_non_zero_eigs, Module.finrank_pi,
    Fintype.card_subtype_compl] at hr
  have := Fintype.card_subtype_le (fun i => (G.isHermitian_lapMatrix ℝ).eigenvalues i = 0)
  omega

/-- The second eigenvalue is positive exactly for connected graphs. -/
theorem fiedlerVal_pos_iff_connected (hn : 2 ≤ Fintype.card V) :
    0 < fiedlerVal G hn ↔ G.Connected := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let z : Fin (Fintype.card V) := ⟨0, by omega⟩
  let s : Fin (Fintype.card V) := ⟨1, by omega⟩
  have hz : lapEigenvalue G z = 0 := lapEigenvalue_zero G
  rw [connected_iff_finrank_ker_lapMatrix_eq_one, nullity_eq_zero_count, Fintype.card_eq_one_iff]
  change 0 < lapEigenvalue G s ↔ _
  constructor
  · intro h
    refine ⟨⟨z, hz⟩, fun ⟨k, hk⟩ => Subtype.ext (Fin.ext ?_)⟩
    by_contra hne
    have hsk : s ≤ k := by change 1 ≤ k.val; change k.val ≠ 0 at hne; omega
    exact (h.trans_le (lapEigenvalue_monotone G hsk)).ne' hk
  · rintro ⟨a, ha⟩
    apply lt_of_le_of_ne (lapEigenvalue_nonneg G s)
    intro h
    have he := (ha ⟨z, hz⟩).trans (ha ⟨s, h.symm⟩).symm
    exact Nat.zero_ne_one (congrArg (fun k => k.val.val) he)

private abbrev eigenvector (i : V) : V → ℝ := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis i

private theorem lap_symmetric (x y : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ y) = (G.lapMatrix ℝ *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_comm (G.lapMatrix ℝ *ᵥ x)]
  simpa only [(G.isSymm_lapMatrix ℝ).eq] using dotProduct_transpose_mulVec (G.lapMatrix ℝ) x y

private theorem sum_lap (x : V → ℝ) : ∑ i, (G.lapMatrix ℝ *ᵥ x) i = 0 := by
  rw [← one_dotProduct, lap_symmetric, G.lapMatrix_mulVec_one_eq_zero ℝ, zero_dotProduct]

private theorem parseval (x y : V → ℝ) :
    x ⬝ᵥ y = ∑ i, (eigenvector G i ⬝ᵥ x) * (eigenvector G i ⬝ᵥ y) := by
  have h := (G.isHermitian_lapMatrix ℝ).eigenvectorBasis.sum_inner_mul_inner
    (WithLp.toLp 2 x) (WithLp.toLp 2 y)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [dotProduct_comm x y]
  exact h.symm.trans (Finset.sum_congr rfl fun i _ => by rw [dotProduct_comm y])

private theorem energy_expansion (x : V → ℝ) :
    x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) =
      ∑ i, (G.isHermitian_lapMatrix ℝ).eigenvalues i * (eigenvector G i ⬝ᵥ x) ^ 2 := by
  rw [parseval G x (G.lapMatrix ℝ *ᵥ x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lap_symmetric, (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis, smul_dotProduct,
    smul_eq_mul]
  ring

/-- On functions of vertex sum zero, the second eigenvalue bounds the energy from below. -/
theorem fiedlerVal_mul_sum_sq_le (hn : 2 ≤ Fintype.card V) (x : V → ℝ)
    (hx : ∑ i, x i = 0) :
    fiedlerVal G hn * (∑ i, (x i) ^ 2) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) := by
  rcases (lapEigenvalue_nonneg G ⟨1, by omega⟩).eq_or_lt with hz | hp
  · change 0 = fiedlerVal G hn at hz
    simpa [← hz] using dirichlet_energy_nonneg G x
  have hc := (fiedlerVal_pos_iff_connected G hn).mp hp
  have : Nonempty V := hc.nonempty
  have hnorm : ∑ i, (x i) ^ 2 = ∑ i, (eigenvector G i ⬝ᵥ x) ^ 2 := by
    simpa only [sq, dotProduct] using parseval G x x
  rw [hnorm, energy_expansion, mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨k, rfl⟩ := (vertexIndex V).surjective i
  rw [eigenvalue_vertexIndex]
  by_cases hk : k.val = 0
  · have hbottom : k = ⟨0, Fintype.card_pos⟩ := Fin.ext hk
    have he := (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis (vertexIndex V k)
    rw [eigenvalue_vertexIndex, hbottom, lapEigenvalue_zero, zero_smul] at he
    let b := eigenvector G (vertexIndex V ⟨0, Fintype.card_pos⟩)
    let u := Classical.arbitrary V
    have hb : b = b u • (1 : V → ℝ) := funext fun j => by
      simpa using (ker_iff_forall_reachable G b).mp he j u (hc.preconnected j u)
    rw [hbottom]
    change _ * (b ⬝ᵥ x) ^ 2 ≤ _ * (b ⬝ᵥ x) ^ 2
    have horth : b ⬝ᵥ x = 0 := by
      calc
        _ = (b u • (1 : V → ℝ)) ⬝ᵥ x := congrArg (· ⬝ᵥ x) hb
        _ = 0 := by rw [smul_dotProduct, one_dotProduct, hx, smul_zero]
    simp [horth]
  · exact mul_le_mul_of_nonneg_right (lapEigenvalue_monotone G
      (show (⟨1, by omega⟩ : Fin (Fintype.card V)) ≤ k by change 1 ≤ k.val; omega)) (sq_nonneg _)

omit [DecidableEq V] in
private theorem sum_sq_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < ∑ i, (x i) ^ 2 := by
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨v, mem_univ _, sq_pos_of_ne_zero hv⟩

/-- The Rayleigh quotient of any nonzero mean-zero function bounds algebraic connectivity. -/
theorem fiedlerVal_le_rayleigh (hn : 2 ≤ Fintype.card V) (x : V → ℝ)
    (hx : ∑ i, x i = 0) (hx' : x ≠ 0) :
    fiedlerVal G hn ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) / (∑ i, (x i) ^ 2) :=
  (le_div_iff₀ (sum_sq_pos hx')).mpr (fiedlerVal_mul_sum_sq_le G hn x hx)

private theorem sum_zero_of_eigenvector {x : V → ℝ} {t : ℝ}
    (ht : t ≠ 0) (he : G.lapMatrix ℝ *ᵥ x = t • x) : ∑ i, x i = 0 := by
  have h := sum_lap G x
  rw [he] at h
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left ht

/-- Centering a component indicator gives a nonzero harmonic function when disconnected. -/
private theorem exists_harmonic_sum_zero [Nonempty V] (hc : ¬ G.Connected) :
    ∃ x : V → ℝ, (∑ i, x i = 0) ∧ x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = 0 := by
  classical
  have h : ¬ ∀ u v, G.Reachable u v := fun h => hc ⟨h⟩
  push Not at h
  obtain ⟨a, b, hab⟩ := h
  let f (v : V) : ℝ := if G.Reachable a v then 1 else 0
  let m := (∑ v, f v) / (Fintype.card V : ℝ)
  refine ⟨fun v => f v - m, ?_, ?_, (ker_iff_forall_reachable G _).mpr ?_⟩
  · have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp [sum_sub_distrib, m]
    field_simp
    simp
  · intro hz
    have ha := congrFun hz a
    have hb := congrFun hz b
    simp [f, hab] at ha hb
    linarith
  · intro u v huv
    have huv' : G.Reachable a u ↔ G.Reachable a v :=
      ⟨fun hu => hu.trans huv, fun hv => hv.trans huv.symm⟩
    simp [f, huv']

/-- Some nonzero mean-zero function is an eigenvector for the Fiedler value, even when that value is zero. -/
theorem exists_fiedler_eigenvector (hn : 2 ≤ Fintype.card V) :
    ∃ x : V → ℝ, (∑ i, x i = 0) ∧ x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = fiedlerVal G hn • x := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hz : fiedlerVal G hn = 0
  · have hc : ¬ G.Connected := fun hc => ((fiedlerVal_pos_iff_connected G hn).mpr hc).ne' hz
    simpa [hz] using exists_harmonic_sum_zero G hc
  · let i := vertexIndex V ⟨1, by omega⟩
    have he : G.lapMatrix ℝ *ᵥ eigenvector G i = fiedlerVal G hn • eigenvector G i := by
      simpa only [i, eigenvalue_vertexIndex, fiedlerVal] using
        (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i
    exact ⟨_, sum_zero_of_eigenvector G hz he, (WithLp.ofLp_eq_zero 2).ne.2
      ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero i), he⟩

/-- Some nonzero mean-zero eigenvector attains the Fiedler value as its Rayleigh quotient. -/
theorem fiedler_rayleigh_attained (hn : 2 ≤ Fintype.card V) :
    ∃ x : V → ℝ, (∑ i, x i = 0) ∧ x ≠ 0 ∧ G.lapMatrix ℝ *ᵥ x = fiedlerVal G hn • x ∧
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) / (∑ i, (x i) ^ 2) = fiedlerVal G hn := by
  obtain ⟨x, hs, hx, he⟩ := exists_fiedler_eigenvector G hn
  refine ⟨x, hs, hx, he, (div_eq_iff (sum_sq_pos hx).ne').mpr ?_⟩
  rw [he, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, sq]

/-- The Courant–Fischer characterization of the second eigenvalue on the orthogonal complement of the constants. -/
theorem fiedlerVal_eq_sInf (hn : 2 ≤ Fintype.card V) :
    fiedlerVal G hn = sInf {r : ℝ | ∃ x : V → ℝ, (∑ i, x i = 0) ∧ x ≠ 0 ∧
      r = x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) / (∑ i, (x i) ^ 2)} := by
  obtain ⟨x, hs, hx, _, he⟩ := fiedler_rayleigh_attained G hn
  symm
  apply IsLeast.csInf_eq
  exact ⟨⟨x, hs, hx, he.symm⟩, fun _ ⟨y, hy, hy', h⟩ => h ▸ fiedlerVal_le_rayleigh G hn y hy hy'⟩

/-! ## Testing the Rayleigh bound at a vertex -/

/-- The centered point mass scaled to take value `card V - 1` at the chosen vertex. -/
def degreeTestVector (v : V) : V → ℝ := Pi.single v (Fintype.card V : ℝ) - 1

/-- Pointwise values of the degree test vector. -/
theorem degreeTestVector_apply (v u : V) :
    degreeTestVector v u = if u = v then (Fintype.card V : ℝ) - 1 else -1 := by
  by_cases h : u = v <;> simp [degreeTestVector, h]

/-- The test vector has vertex sum zero. -/
theorem degreeTestVector_sum (v : V) : ∑ i, degreeTestVector v i = 0 := by
  rw [← one_dotProduct, degreeTestVector, dotProduct_sub, dotProduct_single, one_dotProduct_one]
  simp

/-- Its squared Euclidean norm is `n * (n - 1)` where `n = card V`. -/
theorem degreeTestVector_sum_sq (v : V) :
    ∑ i, (degreeTestVector v i) ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  simp only [sq]
  change degreeTestVector v ⬝ᵥ degreeTestVector v = _
  rw [degreeTestVector, sub_dotProduct, dotProduct_sub, dotProduct_sub, single_dotProduct,
    single_dotProduct, dotProduct_single, one_dotProduct_one]
  simp
  ring

/-- With at least two vertices the test vector is nonzero. -/
theorem degreeTestVector_ne_zero (hn : 2 ≤ Fintype.card V) (v : V) : degreeTestVector v ≠ 0 := by
  intro h
  have hv := congrFun h v
  rw [degreeTestVector_apply, ite_eq_left rfl] at hv
  change (Fintype.card V : ℝ) - 1 = 0 at hv
  have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  linarith

/-- The test vector's energy equals `(card V) ^ 2` times the degree of the chosen vertex. -/
theorem degreeTestVector_energy (v : V) :
    degreeTestVector v ⬝ᵥ (G.lapMatrix ℝ *ᵥ degreeTestVector v) =
      (Fintype.card V : ℝ) ^ 2 * (G.degree v : ℝ) := by
  rw [degreeTestVector, mulVec_sub, G.lapMatrix_mulVec_one_eq_zero ℝ, sub_zero, sub_dotProduct,
    one_dotProduct, sum_lap, sub_zero, single_dotProduct, mulVec_single]
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]
  ring

/-- Fiedler's upper bound from testing the Rayleigh quotient at any single vertex. -/
theorem fiedlerVal_le_degree_bound (hn : 2 ≤ Fintype.card V) (v : V) :
    fiedlerVal G hn ≤ ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.degree v : ℝ) := by
  have h := fiedlerVal_le_rayleigh G hn _ (degreeTestVector_sum v) (degreeTestVector_ne_zero hn v)
  rw [degreeTestVector_sum_sq, degreeTestVector_energy] at h
  have hn' : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn₀ : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hn₁ : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  convert h using 1
  field_simp

/-- Minimizing the vertex-degree bound gives the minimum-degree bound. -/
theorem fiedlerVal_le_minDegree_bound (hn : 2 ≤ Fintype.card V) :
    fiedlerVal G hn ≤ ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * (G.minDegree : ℝ) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact fiedlerVal_le_degree_bound G hn v

/-! ## The complete graph -/

/-- On mean-zero functions the Laplacian of the complete graph acts by the vertex count. -/
theorem complete_mulVec_of_sum_zero {n : ℕ} (x : Fin n → ℝ) (hx : ∑ i, x i = 0) :
    (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ x = (n : ℝ) • x := by
  rw [SimpleGraph.lapMatrix_top, sub_mulVec, natCast_mulVec, Fintype.card_fin]
  ext i
  simp [mulVec, dotProduct, hx]

/-- The algebraic connectivity of the complete graph on at least two vertices is its order. -/
theorem fiedlerVal_complete (n : ℕ) (hn : 2 ≤ n) :
    fiedlerVal (⊤ : SimpleGraph (Fin n)) (by simpa using hn) = (n : ℝ) := by
  obtain ⟨x, hs, hx, he⟩ := exists_fiedler_eigenvector (⊤ : SimpleGraph (Fin n)) (by simpa using hn)
  exact smul_left_injective ℝ hx (he.symm.trans (complete_mulVec_of_sum_zero x hs))

/-- Every entry after the first in the complete graph spectrum equals its order. -/
theorem lapEigenvalue_complete (n : ℕ) (hn : 2 ≤ n) (k : Fin n) (hk : 1 ≤ k.val) :
    lapEigenvalue (⊤ : SimpleGraph (Fin n)) (by simpa using k) = (n : ℝ) := by
  let G : SimpleGraph (Fin n) := ⊤
  let j : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm k
  have hcast {m t : ℕ} (h : Fin m = Fin t) (e : m = t) (a : Fin t) :
      h.mpr a = Fin.cast e.symm a := by subst m; rfl
  rw [hcast _ (Fintype.card_fin n)]
  change lapEigenvalue G j = _
  have hs : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hle : fiedlerVal G hs ≤ lapEigenvalue G j :=
    lapEigenvalue_monotone G (show (⟨1, by omega⟩ : Fin _) ≤ j from hk)
  rw [show fiedlerVal G hs = (n : ℝ) from fiedlerVal_complete n hn] at hle
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let i := vertexIndex (Fin n) j
  let x := eigenvector G i
  have he : G.lapMatrix ℝ *ᵥ x = lapEigenvalue G j • x := by
    simpa only [i, eigenvalue_vertexIndex] using (G.isHermitian_lapMatrix ℝ).mulVec_eigenvectorBasis i
  have hx : x ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    ((G.isHermitian_lapMatrix ℝ).eigenvectorBasis.orthonormal.ne_zero i)
  exact smul_left_injective ℝ hx (he.symm.trans
    (complete_mulVec_of_sum_zero x (sum_zero_of_eigenvector G (hn'.trans_le hle).ne' he)))

end FiedlerLaplacian
