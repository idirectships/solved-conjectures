import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Shared estimates for Alan Lew's Conjecture 1.5

Alan Lew asks how large the sum of the leading eigenvalues of a simplicial
up-Laplacian can be (arXiv:2508.04209v1, Conjecture 1.5). The boundary matrix
has one column per facet. Taking inner products of its columns gives a Gram
matrix with the same nonzero spectrum as the up-Laplacian. Its diagonal is
constant. Removing that diagonal leaves a signed adjacency matrix with trace
zero. The trace of its square is twice the number of adjacent facet pairs.

**Tier A.** Split the eigenvalues into a leading block and its complement.
Their sums cancel, so Cauchy–Schwarz on both blocks bounds the leading sum
using the trace of the square. For denser families a clique of facets gives
another test vector. Its signs follow the facet orientations, so every pair in
the clique contributes with the same sign to the quadratic form.

**Tier B.** Remove a largest clique and use bounds for the smaller remaining
family to count pairs. Tighten the result with the wedge inequality. The case
files compare these integer caps with the spectral budget, try subtracting a
multiple of a clique projector, or enumerate row sizes for the finer cuts.
The case files supply the numerical data. The companion argument explains why
a simplicial family satisfies the hypotheses of the relevant case.
-/

namespace AlanLewEngine

open Finset
open scoped RealInnerProductSpace

/-! ## Tier A. Ordered spectral moments -/

/-- The trace of any power is the corresponding power sum of the ordered spectrum. -/
theorem matrix_moment {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (p : ℕ) :
    (A ^ p).trace = ∑ i : Fin n, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)) ^ p := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ p := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ p := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ p)
    _ = _ := ((finCongr (Fintype.card_fin n).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ p)).symm

/-- Split the trace moment after the leading `k` eigenvalues. -/
theorem split_matrix_moment {k l : ℕ} {A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ}
    (hA : A.IsHermitian) (p : ℕ) :
    let f (i : Fin (k + l)) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (k + l)).symm i)
    (A ^ p).trace = (∑ i : Fin k, f (i.castAdd l) ^ p) + ∑ i : Fin l, f (i.natAdd k) ^ p :=
  (matrix_moment hA p).trans (Fin.sum_univ_add (fun i : Fin (k + l) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (k + l)).symm i)) ^ p))

/-- The two block sums cancel for a trace-zero matrix. Applying Cauchy–Schwarz
to each block bounds the leading sum in terms of the trace of the square. -/
theorem global_variance_matrix {k l : ℕ} {A : Matrix (Fin (k + l)) (Fin (k + l)) ℝ}
    (hA : A.IsHermitian) (hn : 0 < k + l) {E D : ℝ} (hD : 0 ≤ D)
    (traceZero : A.trace = 0) (energy : (A ^ 2).trace ≤ E)
    (budget : (k : ℝ) * l * E ≤ ((k : ℝ) + l) * D ^ 2) :
    (∑ i : Fin k, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (k + l)).symm (i.castAdd l))) ≤ D := by
  let f (i : Fin (k + l)) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (k + l)).symm i)
  let x (i : Fin k) := f (i.castAdd l)
  let y (i : Fin l) := f (i.natAdd k)
  have trace : (∑ i, x i) + (∑ j, y j) = 0 := by
    simpa [x, y, f] using (split_matrix_moment hA 1).symm.trans (by simpa using traceZero)
  have minus : (∑ j, y j) = -(∑ i, x i) := by linarith only [trace]
  have squares : (∑ i, x i ^ 2) + (∑ j, y j ^ 2) ≤ E :=
    (split_matrix_moment hA 2).symm.le.trans energy
  have hx : (∑ i, x i) ^ 2 ≤ (k : ℝ) * ∑ i, x i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
  have hy : (∑ j, y j) ^ 2 ≤ (l : ℝ) * ∑ j, y j ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := y)
  rw [minus, neg_sq] at hy
  have bound : ((k : ℝ) + l) * (∑ i, x i) ^ 2 ≤ ((k : ℝ) + l) * D ^ 2 := by
    nlinarith only [budget, mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg l),
      mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left squares (mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg l))]
  have hn' : (0 : ℝ) < (k : ℝ) + l := by exact_mod_cast hn
  have sq := (mul_le_mul_iff_right₀ hn').mp bound
  change (∑ i, x i) ≤ D
  nlinarith only [sq, hD, sq_nonneg ((∑ i, x i) - D)]

/-! ## Tier A. Signed clique vectors -/

section SignedCliques

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def rawSignedVec (C : Finset ι) (s : ι → ℝ) : EuclideanSpace ℝ ι :=
  ∑ i ∈ C, s i • EuclideanSpace.basisFun ι ℝ i

/-- The normalized signed indicator of the facets in a clique. -/
noncomputable def unitSignedVec (C : Finset ι) (s : ι → ℝ) : EuclideanSpace ℝ ι :=
  ‖rawSignedVec C s‖⁻¹ • rawSignedVec C s

/-- The entries on a signed clique have zero diagonal and off-diagonal signs
determined by the block sign `σ` and the orientation `s` of each facet. -/
def SignedCliqueBlock (A : Matrix ι ι ℝ) (C : Finset ι) (σ : ℝ) (s : ι → ℝ) : Prop :=
  (∀ i ∈ C, s i ^ 2 = 1) ∧ ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else σ * s i * s j

private theorem rawSignedVec_sq (C : Finset ι) (s : ι → ℝ) (hs : ∀ i ∈ C, s i ^ 2 = 1) :
    ‖rawSignedVec C s‖ ^ 2 = C.card := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rawSignedVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  calc
    ∑ i ∈ C, ∑ j ∈ C, s i * (s j * if j = i then (1 : ℝ) else 0)
        = ∑ i ∈ C, s i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_eq_single i]
          · simp [pow_two]
          · intro j _ hji; simp [hji]
          · intro hi'; exact absurd hi hi'
    _ = ∑ _i ∈ C, (1 : ℝ) := Finset.sum_congr rfl (fun i hi => hs i hi)
    _ = C.card := by simp

/-- A nonempty block with signs of modulus one has a unit indicator. -/
theorem unitSignedVec_norm {C : Finset ι} {s : ι → ℝ}
    (h : 0 < C.card) (hs : ∀ i ∈ C, s i ^ 2 = 1) : ‖unitSignedVec C s‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawSignedVec C s‖ ≠ 0 := by nlinarith [rawSignedVec_sq C s hs]
  simp [unitSignedVec, norm_smul, hn]

/-- Disjoint blocks have orthogonal indicators, independent of the signs. -/
theorem unitSignedVec_orthogonal {C D : Finset ι} {s t : ι → ℝ} (h : Disjoint C D) :
    ⟪unitSignedVec C s, unitSignedVec D t⟫ = 0 := by
  suffices hh : ⟪rawSignedVec C s, rawSignedVec D t⟫ = 0 by
    simp [unitSignedVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawSignedVec, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => Finset.sum_eq_zero (fun j hj => by
    have hne : j ≠ i := fun heq => Finset.disjoint_left.mp h hj (heq ▸ hi)
    simp [hne]))

/-- The Rayleigh quotient of the signed indicator of a nonempty block is
its size minus one, multiplied by the sign of the block. -/
theorem unitSignedVec_ray {A : Matrix ι ι ℝ} {C : Finset ι} {σ : ℝ} {s : ι → ℝ}
    (h : 0 < C.card) (block : SignedCliqueBlock A C σ s) :
    ⟪unitSignedVec C s, A.toEuclideanLin (unitSignedVec C s)⟫ = (C.card - 1 : ℝ) * σ := by
  have entry (i j : ι) :
      ⟪EuclideanSpace.basisFun ι ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun ι ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : ι) (hi : i ∈ C) : ∑ j ∈ C, s i * (s j * A i j) = (C.card - 1 : ℝ) * σ := by
    calc
      _ = ∑ j ∈ C, (σ - if i = j then σ else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [block.2 i hi j hj]
        split
        · simp
        · have hsi : s i ^ 2 = 1 := block.1 i hi
          have hsj : s j ^ 2 = 1 := block.1 j hj
          have hid : s i * (s j * (σ * s i * s j)) = σ * (s i ^ 2) * (s j ^ 2) := by ring
          rw [hid, hsi, hsj]
          ring
      _ = _ := by simp [sum_sub_distrib, hi]; ring
  have rawVal : ⟪rawSignedVec C s, A.toEuclideanLin (rawSignedVec C s)⟫ = C.card * ((C.card - 1 : ℝ) * σ) := by
    simp only [rawSignedVec, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, entry]
    rw [Finset.sum_comm]
    have hswap : ∑ x ∈ C, ∑ x_1 ∈ C, s x_1 * (s x * A x x_1) =
        ∑ x ∈ C, ∑ x_1 ∈ C, s x * (s x_1 * A x x_1) :=
      Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun x_1 _ => by ring))
    rw [hswap, Finset.sum_congr rfl sumRow]
    simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawSignedVec C s‖ ≠ 0 := by nlinarith [rawSignedVec_sq C s block.1]
  simp only [unitSignedVec, map_smul, real_inner_smul_left, real_inner_smul_right, rawVal]
  field_simp
  rw [rawSignedVec_sq C s block.1]

end SignedCliques

/-! ## Tier B. Edge caps and finite certificate searches -/

/-- The wedge inequality on an `n`-facet family of clique number `h` and edge count `u`. -/
def wedgeOk (n h u : ℕ) : Bool :=
  decide (2 * u * u + 7 * n * u ≤ 2 * n * h * u + 2 * n * n * (n - 1))

/-- Largest edge count up to the supplied cap satisfying the wedge inequality. -/
def findWedgeCap (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | cap + 1 => if wedgeOk n h (cap + 1) then cap + 1 else findWedgeCap n h cap

/-- Tightening a cap preserves every admissible edge count, even when the cap is zero. -/
theorem le_findWedgeCap {n h e cap : ℕ} (he : e ≤ cap) (hw : wedgeOk n h e = true) :
    e ≤ findWedgeCap n h cap := by
  induction cap with
  | zero => exact he
  | succ cap ih =>
    rw [findWedgeCap]
    split
    · exact he
    · rename_i rejected
      apply ih
      have : e ≠ cap + 1 := fun eq => rejected (eq ▸ hw)
      omega

/-- Bound on the cross edges between the removed clique and a largest remaining clique. -/
def crossCliqueCap (h h2 : ℕ) : ℕ :=
  if h2 == h && h ≥ 3 then max h 6 else h2 * min 2 (h - 1)

/-- Compute the caps for every clique size at order `n` from the smaller rows. -/
def nextRow (rowsU : List (List ℕ)) (n : ℕ) : List ℕ :=
  let previous (m j : ℕ) := (rowsU.getD m []).getD j 0
  (List.range (n + 1)).map fun h =>
    if h == 0 then 0
    else
      let outside := n - h
      let cliqueEdges := h * (h - 1) / 2
      let cap :=
        if outside == 0 then cliqueEdges
        else
          let best := (List.range (min outside h)).foldl (fun acc idx =>
            let h2 := idx + 1
            let crossEdges := crossCliqueCap h h2 + (outside - h2) * min 2 (h - 1)
            max acc (crossEdges + previous outside h2)) 0
          cliqueEdges + best
      findWedgeCap n h cap

/-- Build all rows through the required order once, for reuse across certificates. -/
def buildTableU : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
    let rows := buildTableU n
    rows ++ [nextRow rows (n + 1)]

/-- Sharp edge cap for clique number exactly `h` in a precomputed table. -/
def U_sharp (table : List (List ℕ)) (n h : ℕ) : ℕ := (table.getD n []).getD h 0

/-- Edge cap for clique number at most `h` in the same table. -/
def W_sharp (table : List (List ℕ)) (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp table n j)) 0

/-- Search the twenty projector coefficients `j/10` used in the rank-one certificate.
The signed adjacency target for `k ≤ n` is `n - k + k*(k-1)/2`. -/
def testRankOne (n k h u : ℕ) : Bool :=
  let target := n - k + k * (k - 1) / 2
  let blockSize := max k (n - k)
  (List.range 20).any fun idx =>
    let j := idx + 1
    let budget := 10 * n * target
    let cost := j * h * blockSize
    if cost > budget then false
    else
      let remaining := budget - cost
      let pos := 200 * n * u + j * j * h * h * (n - 1)
      let neg := 20 * j * n * h * (h - 1)
      decide (k * (n - k) * (pos - neg) ≤ remaining * remaining)

/-- Generate nonincreasing row sizes. Each recursive call chooses the first part. -/
def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | fuel + 1, n + 1, k =>
      (List.range (min (n + 1) k)).flatMap fun i =>
        (partitionsFuel fuel (n - i) (i + 1)).map (fun xs => (i + 1) :: xs)

/-- All nonincreasing partitions of `n` into positive parts of size at most `k`. -/
def partitions (n k : ℕ) : List (List ℕ) := partitionsFuel n n k

end AlanLewEngine

#print axioms AlanLewEngine.matrix_moment
#print axioms AlanLewEngine.split_matrix_moment
#print axioms AlanLewEngine.global_variance_matrix
#print axioms AlanLewEngine.le_findWedgeCap
#print axioms AlanLewEngine.unitSignedVec_norm
#print axioms AlanLewEngine.unitSignedVec_orthogonal
#print axioms AlanLewEngine.unitSignedVec_ray
