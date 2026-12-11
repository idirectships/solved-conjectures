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

/-- Test the two extreme eigenvalues on a unit vector, and the sum of the
leading pair on an orthonormal pair, using the sorted spectral resolution. -/
theorem rayleigh_bounds_from_operator {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →ₗ[ℝ] V} (H : A.IsSymmetric) (dimV : Module.finrank ℝ V = n + 2) :
    let d := H.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d (Fin.last (n+1)) ≤ ⟪v, A v⟫ ∧
      ⟪v, A v⟫ ≤ d 0) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v →
      (∑ j, ⟪v j, A (v j)⟫) ≤ d 0 + d 1) := by
  let b := H.eigenvectorBasis dimV
  let d := H.eigenvalues dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫^2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply sum_congr rfl; intro i _
    have eig : A (b i) = d i • b i := H.apply_eigenvectorBasis dimV i
    rw [← H (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  have ordered : Antitone d := H.eigenvalues_antitone dimV
  constructor
  · intro v hv
    have extreme (i : Fin (n+2)) := mul_le_mul_of_nonneg_right (ordered (Fin.le_last i)) (sq_nonneg ⟪v,b i⟫)
    have extreme' (i : Fin (n+2)) := mul_le_mul_of_nonneg_right (ordered (Fin.zero_le i)) (sq_nonneg ⟪v,b i⟫)
    exact ⟨by simpa only [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] using
              sum_le_sum (s := univ) (fun i _ => extreme i),
           by simpa only [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] using
              sum_le_sum (s := univ) (fun i _ => extreme' i)⟩
  · intro v hv
    let w (i : Fin (n+2)) := ∑ j, ⟪v j, b i⟫^2
    have w0 : w 0 ≤ 1 := by simpa [w, b.orthonormal.1] using hv.sum_inner_products_le (s := univ) (b 0)
    have total : ∑ i, w i = 2 := by
      dsimp [w]; rw [sum_comm]; simp [b.sum_sq_inner_left, hv.1]
    have raySum : ∑ i, d i * w i = ∑ j, ⟪v j, A (v j)⟫ := by
      dsimp [w]; simp_rw [mul_sum]; rw [sum_comm]; simp_rw [ray]
    have bound (i : Fin (n+2)) : d i*w i ≤ d 1*w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases hz : i = 0
      · subst i; simp; linarith
      · simp only [hz, ite_false, add_zero]
        have one : (1 : Fin (n+2)) ≤ i := by
          change 1 ≤ i.val
          have nz : i.val ≠ 0 := fun h => hz (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (ordered one) (sum_nonneg (fun _ _ => sq_nonneg _))
    have sumBound := sum_le_sum (s := univ) (fun i _ => bound i)
    simp only [sum_add_distrib, ← mul_sum, sum_ite_eq', mem_univ, ite_true, raySum, total] at sumBound
    nlinarith only [sumBound, mul_le_mul_of_nonneg_left w0 (sub_nonneg.mpr (ordered (show (0 : Fin (n+2)) ≤ 1 from Fin.zero_le _)))]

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

private def fact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- Minimum sum of C(d_i, 2) over `n` nonnegative integers summing to `e`. -/
private def wedges (e n : ℕ) : ℕ :=
  if n == 0 then (if e == 0 then 0 else 1000000)
  else
    let d := e / n
    let r := e % n
    n * (d * (d - 1) / 2) + r * d

/-- Carathéodory 1D upper concave envelope check over weighted points `(n, w)`. -/
private def hullFeasiblePts (pts : List (ℕ × ℕ)) (k total target : ℕ) : Bool :=
  pts.any fun p =>
    (p.1 * k == total && p.2 * k ≥ target) ||
    pts.any fun q =>
      p.1 < q.1 && p.1 * k ≤ total && total ≤ q.1 * k &&
      p.2 * (q.1 * k - total) + q.2 * (total - p.1 * k) ≥ (q.1 - p.1) * target

/-- Wedge-refined coordinate-cut weight maximization at cut `(n, r = m - n)`:
    For connected `G`, every active cut has `i ≥ 1, j ≥ 1`, internal caps `L, R`,
    and edge-disjoint neighbor cliques forcing `R ≥ C(i, 2) + wedges(c - i, n - 1)`
    and `L ≥ C(j, 2) + wedges(c - j, r - 1)`. -/
private def cutWeightsAt (c : ℕ → ℕ) (m hStar qCof target n : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let r := m - n
  let maxI := min (hStar - 1) r
  let maxJ := min (qCof - 1) n
  let init : Option (ℕ × ℕ × ℕ) := none
  (List.range maxI).foldl (fun acc ii =>
    let i := ii + 1
    let right := min (c r) (i * (i - 1) / 2 + min i 2 * (r - i) + c (r - i))
    (List.range maxJ).foldl (fun acc2 jj =>
      let j := jj + 1
      let left := min (c n) (j * (j - 1) / 2 + min j 2 * (n - j) + c (n - j))
      let cMin := max (target - left - right) (max i j)
      if cMin ≤ min (n * i) (r * j) &&
         i * (i - 1) / 2 + wedges (cMin - i) (n - 1) ≤ right &&
         j * (j - 1) / 2 + wedges (cMin - j) (r - 1) ≤ left then
        match acc2 with
        | none => some (left, right, left + right)
        | some (ml, mr, ms) => some (max ml left, max mr right, max ms (left + right))
      else acc2) acc) init

/-- Generic wedge-refined strong-induction coordinate-cut test for `m`-facet connected
    subfamilies with star cap `hStar`, coface cap `qCof`, and dimension offsets `A, B`
    (`a ≥ m - A`, `b ≥ m - B`). -/
private def cutTestGen (baseBound : ℕ → ℕ → ℕ → Bool) (hStar qCof A B : ℕ) (caps : Array ℕ) (m : ℕ) : Bool :=
  let c := fun (i : ℕ) => caps[i]?.getD 0
  let ns := (List.range (m - 1)).map (· + 1)
  if !(ns.all fun n => c n + c (m - n) ≤ c m) then false
  else if baseBound m (max hStar qCof) (c m) then true
  else
    let t := c m + 1
    let ptsL := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.1)
    let ptsR := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.2.1)
    let ptsS := ns.filterMap fun n => (cutWeightsAt c m hStar qCof t n).map fun w => (n, w.2.2)
    ns.all fun a =>
      a + A < m ||
      ns.all fun b =>
        b + B < m ||
        fact (a + b) < m * fact a * fact b ||
        !(hullFeasiblePts ptsL (a + b) (m * a) ((a - 1) * t) &&
          hullFeasiblePts ptsR (a + b) (m * a) ((b - 1) * t) &&
          hullFeasiblePts ptsS (a + b) (m * a) ((a + b - 2) * t))

/-- Check all coordinate cuts through the stated order, using a case-supplied
    shortcut for edge caps already certified by the sharp recurrence. -/
def allCutsGen (baseBound : ℕ → ℕ → ℕ → Bool) (maxM hStar qCof A B : ℕ) (caps : Array ℕ) : Bool :=
  (List.range (maxM - 1)).all fun i => cutTestGen baseBound hStar qCof A B caps (i + 2)

section RidgeBudgets
variable {α : Type*} [DecidableEq α]

/-- Counting a finite incidence relation in the two orders. -/
theorem transpose_filter_cards {β γ : Type*} (T : Finset β) (G : Finset γ)
    (P : β → γ → Prop) [∀ x f, Decidable (P x f)] :
    (∑ x ∈ T, (G.filter (P x)).card) =
      ∑ f ∈ G, (T.filter (fun x => P x f)).card := by
  simp only [card_filter]
  exact sum_comm

theorem ridge_union_eq {r : ℕ} {x y f : Finset α} (hx : x.card = r)
    (hy : y.card = r) (hxy : x ≠ y) (hf : f.card = r + 1)
    (hxf : x ⊆ f) (hyf : y ⊆ f) : x ∪ y = f := by
  have hne : x ≠ x ∪ y := by
    intro e
    have sub : y ⊆ x := e.symm ▸ subset_union_right
    exact hxy (eq_of_subset_of_card_le sub (by omega)).symm
  have hl := card_lt_card (ssubset_of_subset_of_ne subset_union_left hne)
  exact eq_of_subset_of_card_le (union_subset hxf hyf) (by omega)


/-- A large incidence count forces two ridges to meet every other ridge
    in distinct facets. Their intersection survives throughout the occupied
    facets, contradicting connected growth and the empty common core. -/
theorem ridge_degree_sum_bound {r n bound : ℕ} {F : Finset (Finset α)}
    (params : (n = 5 ∧ bound = F.card + 9) ∨ (n = 6 ∧ bound = F.card + 14))
    (hr : 3 ≤ r)
    (uniform : ∀ f ∈ F, f.card = r + 1) (width : ∀ {G : Finset (Finset α)}, G ⊆ F → G.Nonempty →
      ∀ T : Finset α, (∀ f ∈ G, T ⊆ f) → T.card + G.card ≤ F.card)
    {T : Finset (Finset α)} (hT : T.card = n) (hridge : ∀ x ∈ T, x.card = r) :
    (∑ x ∈ T, (F.filter (x ⊆ ·)).card) < bound := by
  classical
  by_contra! hlarge
  let G := T.biUnion fun x => F.filter (x ⊆ ·)
  have hGF : G ⊆ F := by
    intro f hf
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hf
    exact (mem_filter.mp hx).1
  have hG : G.card ≤ F.card := card_le_card hGF
  let D (f : Finset α) := T.filter (· ⊆ f)
  have hinc (x) (hx : x ∈ T) : G.filter (x ⊆ ·) = F.filter (x ⊆ ·) := by
    ext f
    simp only [mem_filter]
    exact ⟨fun h => ⟨hGF h.1, h.2⟩,
      fun h => ⟨mem_biUnion.mpr ⟨x, hx, mem_filter.mpr h⟩, h.2⟩⟩

  have htot : bound ≤ ∑ f ∈ G, (D f).card := by
    change bound ≤ ∑ f ∈ G, (T.filter (· ⊆ f)).card
    rw [← transpose_filter_cards T G (fun x f => x ⊆ f)]
    exact hlarge.trans (sum_le_sum fun x hx => le_of_eq (congrArg Finset.card (hinc x hx)).symm)
  let B (x y : Finset α) := G.filter (fun f => x ⊆ f ∧ y ⊆ f)
  have hB (x y) (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≠ y) : (B x y).card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro f g hf hg
    obtain ⟨hf, hxf, hyf⟩ := mem_filter.mp hf
    obtain ⟨hg, hxg, hyg⟩ := mem_filter.mp hg
    have eqf := ridge_union_eq (hridge x hx) (hridge y hy) hxy (uniform f (hGF hf)) hxf hyf
    exact eqf.symm.trans (ridge_union_eq (hridge x hx) (hridge y hy) hxy
      (uniform g (hGF hg)) hxg hyg)
  have hpairs : (∑ f ∈ G, ((D f).offDiag).card) ≤ n * (n - 1) := by
    have heq (f) : (D f).offDiag =
        T.offDiag.filter (fun p => p.1 ⊆ f ∧ p.2 ⊆ f) := by
      ext ⟨x,y⟩
      simp [D, mem_offDiag, and_assoc, and_comm, and_left_comm]
    simp_rw [heq]
    rw [← transpose_filter_cards T.offDiag G (fun p f => p.1 ⊆ f ∧ p.2 ⊆ f)]
    calc
      _ ≤ ∑ _p ∈ T.offDiag, 1 := sum_le_sum fun p hp =>
        hB _ _ (mem_offDiag.mp hp).1 (mem_offDiag.mp hp).2.1 (mem_offDiag.mp hp).2.2
      _ = n * (n - 1) := by simp [offDiag_card, hT, Nat.mul_sub]
  let O (x : Finset α) := G.filter fun f => x ⊆ f ∧ 2 ≤ (D f).card
  have hOsum : (∑ x ∈ T, (O x).card) =
      ∑ f ∈ G, if 2 ≤ (D f).card then (D f).card else 0 := by
    rw [show (∑ x ∈ T, (O x).card) =
        ∑ f ∈ G, (T.filter fun x => x ⊆ f ∧ 2 ≤ (D f).card).card from
          transpose_filter_cards T G _]
    apply sum_congr rfl
    intro f _
    by_cases hf : 2 ≤ (D f).card <;> simp [hf, D]
  have hlocal (f : Finset α) :
      2 * (D f).card ≤ 2 + (D f).offDiag.card ∧
      6 * (D f).card ≤ 6 + 2 * (if 2 ≤ (D f).card then (D f).card else 0) +
        (D f).offDiag.card := by
    rw [offDiag_card]
    have hl : (D f).card ≤ 6 := (card_le_card (filter_subset ..)).trans (by omega)
    generalize (D f).card = d at hl ⊢
    interval_cases d <;> decide
  have hGlo : F.card ≤ G.card + 1 := by
    have h := sum_le_sum (s := G) (fun f _ => (hlocal f).1)
    simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
    rcases params with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hOlo : n * (n - 2) + 2 ≤ ∑ x ∈ T, (O x).card := by
    have h := sum_le_sum (s := G) (fun f _ => (hlocal f).2)
    simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← hOsum] at h
    rcases params with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hneighbor (x f) (hf : f ∈ O x) :
      ∃ y ∈ T.erase x, f ∈ B x y := by
    obtain ⟨hfg, hxf, hdeg⟩ := mem_filter.mp hf
    have hnot : ¬ D f ⊆ {x} := by
      intro hs
      have := card_le_card hs
      simp at this
      omega
    obtain ⟨y, hy, hyx⟩ := not_subset.mp hnot
    obtain ⟨hyT, hyf⟩ := mem_filter.mp hy
    exact ⟨y, mem_erase.mpr ⟨by simpa using hyx, hyT⟩, mem_filter.mpr ⟨hfg, hxf, hyf⟩⟩
  have hcover (x : Finset α) : O x ⊆ (T.erase x).biUnion (B x) :=
    fun _ hf => mem_biUnion.mpr (hneighbor _ _ hf)
  have hmany (x) (hx : x ∈ T) (U : Finset (Finset α)) (hU : U ⊆ T.erase x) :
      (U.biUnion (B x)).card ≤ U.card := by
    simpa using card_biUnion_le_card_mul U (B x) 1 (fun y hy =>
      hB _ _ hx (mem_erase.mp (hU hy)).2 (mem_erase.mp (hU hy)).1.symm)
  have hOhi (x) (hx : x ∈ T) : (O x).card ≤ n - 1 := by
    have h := (card_le_card (hcover x)).trans (hmany x hx _ Subset.rfl)
    simpa [card_erase_of_mem hx, hT] using h
  let good := T.filter fun x => n - 1 ≤ (O x).card
  have htwo : 2 ≤ good.card := by
    have h := sum_le_sum (s := T) (g := fun x => (n - 2) + if n - 1 ≤ (O x).card then 1 else 0)
      (fun x hx => show (O x).card ≤ _ by have := hOhi x hx; split <;> omega)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← card_filter, hT] at h
    change 2 ≤ (T.filter (fun x => n - 1 ≤ (O x).card)).card
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp htwo
  have exclusive (i) (hi : i ∈ good) (j) (hj : j ∈ T) (hij : i ≠ j) :
      ∃ f ∈ G, i ⊆ f ∧ j ⊆ f ∧ ∀ k ∈ T, k ≠ i → k ≠ j → ¬ k ⊆ f := by
    obtain ⟨hiT, hiO⟩ := mem_filter.mp hi
    let U := (T.erase i).erase j
    have hj' := mem_erase.mpr ⟨hij.symm, hj⟩
    have hsmall := hmany i hiT U (erase_subset ..)
    have hcard : U.card = n - 2 := by simp [U, card_erase_of_mem hj', card_erase_of_mem hiT, hT, Nat.sub_sub]
    have hnot : ¬ O i ⊆ U.biUnion (B i) := fun hs => by
      have := card_le_card hs
      omega
    obtain ⟨f, hf, hfU⟩ := not_subset.mp hnot
    obtain ⟨k, hk, hf'⟩ := hneighbor i f hf
    have hkj : k = j := by
      by_contra h
      exact hfU (mem_biUnion.mpr ⟨k, mem_erase.mpr ⟨h, hk⟩, hf'⟩)
    subst k
    obtain ⟨hfg, hif, hjf⟩ := mem_filter.mp hf'
    exact ⟨f, hfg, hif, hjf, fun k hk hki hkj hkf => hfU <| mem_biUnion.mpr
      ⟨k, mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, hk⟩⟩, mem_filter.mpr ⟨hfg,hif,hkf⟩⟩⟩
  have hxT := (mem_filter.mp hx).1
  have hyT := (mem_filter.mp hy).1
  obtain ⟨f, hf, hxf, hyf, hsole⟩ := exclusive x hx y hyT hxy
  have hunion := ridge_union_eq (hridge x hxT) (hridge y hyT) hxy
    (uniform f (hGF hf)) hxf hyf
  have hcore (z) (hz : z ∈ T) : x ∩ y ⊆ z := by
    by_cases hzx : z = x
    · exact hzx ▸ inter_subset_left
    by_cases hzy : z = y
    · exact hzy ▸ inter_subset_right
    intro a ha
    by_contra haz
    have hzcard := (hridge z hz)
    have haux (i) (hi : i ∈ good) (hiz : i ≠ z) (hai : a ∈ i) : i ⊆ insert a z := by
      obtain ⟨g, hg, hig, hzg, _⟩ := exclusive i hi z hz hiz
      have heq := eq_of_subset_of_card_le (insert_subset (hig hai) hzg)
        (by rw [card_insert_of_notMem haz, uniform g (hGF hg), hzcard])
      exact heq.symm ▸ hig
    have hh := union_subset (haux x hx (Ne.symm hzx) (mem_inter.mp ha).1)
      (haux y hy (Ne.symm hzy) (mem_inter.mp ha).2)
    rw [hunion] at hh
    have heq := eq_of_subset_of_card_le hh
      (by rw [card_insert_of_notMem haz, uniform f (hGF hf), hzcard])
    exact hsole z hz hzx hzy (heq.symm ▸ subset_insert ..)
  have hbound := width hGF ⟨f, hf⟩
    (x ∩ y) (by
      intro g hg
      obtain ⟨z, hz, hzg⟩ := mem_biUnion.mp hg
      exact (hcore z hz).trans (mem_filter.mp hzg).2)
  have hsize := card_union_add_card_inter x y
  rw [hunion, uniform f (hGF hf), (hridge x hxT), (hridge y hyT)] at hsize
  omega

end RidgeBudgets

section ConnectedFacets
variable {α : Type*} [DecidableEq α]

/-- Connectedness of the single-exchange graph, in cut form. -/
def FacetConnected (F : Finset (Finset α)) : Prop :=
  ∀ G ⊆ F, G.Nonempty → G ≠ F →
    ∃ P ∈ G, ∃ B ∈ F, B ∉ G ∧ (P \ B).card ≤ 1 ∧ (B \ P).card ≤ 1

/-- The common vertices within a prescribed finite ambient vertex set. For a
    nonempty family, one may take any one of its facets as the ambient set. -/
def facetCore (V : Finset α) (G : Finset (Finset α)) : Finset α :=
  V.filter fun x => ∀ P ∈ G, x ∈ P

theorem core_card_step {V : Finset α} {G : Finset (Finset α)} {P B : Finset α}
    (hP : P ∈ G) (hd : (P \ B).card ≤ 1) :
    (facetCore V G).card ≤ (facetCore V (insert B G)).card + 1 := by
  have sub : facetCore V G \ facetCore V (insert B G) ⊆ P \ B := by
    intro x hx
    simp only [mem_sdiff, facetCore, mem_filter, mem_insert, forall_eq_or_imp] at hx ⊢
    exact ⟨hx.1.2 P hP, fun h => hx.2 ⟨hx.1.1, h, hx.1.2⟩⟩
  have := card_le_card sub
  have := card_le_card_sdiff_add_card (s := facetCore V G) (t := facetCore V (insert B G))
  omega

theorem support_card_step {G : Finset (Finset α)} {P B : Finset α}
    (hP : P ∈ G) (hd : (B \ P).card ≤ 1) :
    ((insert B G).biUnion id).card ≤ (G.biUnion id).card + 1 := by
  have sub : B \ G.biUnion id ⊆ B \ P := by
    intro x hx
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1, fun h =>
      (mem_sdiff.mp hx).2 <| mem_biUnion.mpr ⟨P, hP, h⟩⟩
  have := card_le_card sub
  rw [biUnion_insert]
  change (B ∪ G.biUnion id).card ≤ _
  have := card_sdiff_add_card B (G.biUnion id)
  omega

/-- Each outside attachment introduces at most one support vertex and removes
    at most one common vertex. The starting subfamily can be any nonempty
    subfamily of the connected ambient family. -/
theorem connected_facet_growth (V : Finset α) {F G : Finset (Finset α)}
    (hc : FacetConnected F) (hG : G ⊆ F) (hn : G.Nonempty) :
    (facetCore V G).card + G.card ≤ (facetCore V F).card + F.card ∧
    (F.biUnion id).card + G.card ≤ (G.biUnion id).card + F.card := by
  by_cases eq : G = F
  · subst G
    exact ⟨le_rfl, le_rfl⟩
  obtain ⟨P, hP, B, hB, hfresh, hcut, hjump⟩ := hc G hG hn eq
  have sub : insert B G ⊆ F := insert_subset hB hG
  have hcard := card_insert_of_notMem hfresh
  obtain ⟨ih₁, ih₂⟩ := connected_facet_growth V hc sub (insert_nonempty B G)
  have := core_card_step (V := V) hP hcut
  have := support_card_step hP hjump
  constructor <;> omega
termination_by F.card - G.card
decreasing_by
  have hbound := card_le_card sub
  omega


/-- In a connected family with empty common core, every vertex common to a
nonempty group of facets requires one more facet outside that group. -/
theorem common_core_width {F : Finset (Finset α)} (hc : FacetConnected F)
    (cone : facetCore (F.biUnion id) F = ∅) (T : Finset α) :
    (F.filter (T ⊆ ·)).card ≤ F.card - T.card := by
  let G := F.filter (T ⊆ ·)
  by_cases hn : G.Nonempty
  · have h := (connected_facet_growth (F.biUnion id) hc (filter_subset .. : G ⊆ F) hn).1
    rw [cone, card_empty, zero_add] at h
    obtain ⟨g,hg⟩ := hn
    have cover : T ⊆ facetCore (F.biUnion id) G := fun x hx => mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨g, (mem_filter.mp hg).1, (mem_filter.mp hg).2 hx⟩,
        fun f hf => (mem_filter.mp hf).2 hx⟩
    change (facetCore (F.biUnion id) G).card + G.card ≤ F.card at h
    have := card_le_card cover
    change G.card ≤ _
    omega
  · have empty := not_nonempty_iff_eq_empty.mp hn
    change G.card ≤ _
    simp [empty]

end ConnectedFacets

namespace RowChecks

private def uTableSmall : Array (Array ℕ) := #[
  #[0],
  #[0, 0],
  #[0, 0, 1],
  #[0, 0, 2, 3],
  #[0, 0, 4, 5, 6],
  #[0, 0, 6, 8, 8, 10],
  #[0, 0, 9, 12, 11, 12, 15],
  #[0, 0, 12, 15, 15, 15, 17, 21],
  #[0, 0, 16, 19, 19, 19, 20, 23, 28],
  #[0, 0, 19, 23, 24, 24, 24, 26, 30, 36],
  #[0, 0, 23, 27, 30, 28, 29, 30, 33, 38, 45],
  #[0, 0, 27, 32, 35, 34, 35, 35, 37, 41, 47, 55],
  #[0, 0, 31, 36, 41, 39, 39, 41, 42, 45, 50, 57, 66],
  #[0, 0, 36, 41, 47, 45, 44, 48, 48, 50, 54, 60, 68, 78],
  #[0, 0, 41, 47, 54, 52, 50, 52, 55, 56, 59, 64, 71, 80, 91],
  #[0, 0, 45, 52, 60, 60, 57, 57, 63, 63, 65, 69, 75, 83, 93, 105],
  #[0, 0, 51, 58, 66, 67, 65, 63, 67, 71, 72, 75, 80, 87, 96, 107, 120],
  #[0, 0, 56, 63, 72, 75, 72, 71, 72, 80, 80, 82, 86, 92, 100, 110, 122, 136],
  #[0, 0, 61, 69, 78, 83, 80, 78, 78, 84, 89, 90, 93, 98, 105, 114, 125, 138, 153],
  #[0, 0, 67, 76, 85, 92, 88, 86, 85, 89, 99, 99, 101, 105, 111, 119, 129, 141, 155, 171],
  #[0, 0, 73, 82, 92, 100, 97, 94, 93, 95, 103, 109, 110, 113, 118, 125, 134, 145, 158, 173, 190],
  #[0, 0, 79, 88, 99, 108, 105, 103, 102, 102, 108, 120, 120, 122, 126, 132, 140, 150, 162, 176, 192, 210]
]

private def wTableSmall : Array (Array ℕ) := #[
  #[0],
  #[0, 0],
  #[0, 0, 1],
  #[0, 0, 2, 3],
  #[0, 0, 4, 5, 6],
  #[0, 0, 6, 8, 8, 10],
  #[0, 0, 9, 12, 12, 12, 15],
  #[0, 0, 12, 15, 15, 15, 17, 21],
  #[0, 0, 16, 19, 19, 19, 20, 23, 28],
  #[0, 0, 19, 23, 24, 24, 24, 26, 30, 36],
  #[0, 0, 23, 27, 30, 30, 30, 30, 33, 38, 45],
  #[0, 0, 27, 32, 35, 35, 35, 35, 37, 41, 47, 55],
  #[0, 0, 31, 36, 41, 41, 41, 41, 42, 45, 50, 57, 66],
  #[0, 0, 36, 41, 47, 47, 47, 48, 48, 50, 54, 60, 68, 78],
  #[0, 0, 41, 47, 54, 54, 54, 54, 55, 56, 59, 64, 71, 80, 91],
  #[0, 0, 45, 52, 60, 60, 60, 60, 63, 63, 65, 69, 75, 83, 93, 105],
  #[0, 0, 51, 58, 66, 67, 67, 67, 67, 71, 72, 75, 80, 87, 96, 107, 120],
  #[0, 0, 56, 63, 72, 75, 75, 75, 75, 80, 80, 82, 86, 92, 100, 110, 122, 136],
  #[0, 0, 61, 69, 78, 83, 83, 83, 83, 84, 89, 90, 93, 98, 105, 114, 125, 138, 153],
  #[0, 0, 67, 76, 85, 92, 92, 92, 92, 92, 99, 99, 101, 105, 111, 119, 129, 141, 155, 171],
  #[0, 0, 73, 82, 92, 100, 100, 100, 100, 100, 103, 109, 110, 113, 118, 125, 134, 145, 158, 173, 190],
  #[0, 0, 79, 88, 99, 108, 108, 108, 108, 108, 108, 120, 120, 122, 126, 132, 140, 150, 162, 176, 192, 210]
]

def uSmall (n j : ℕ) : ℕ := (uTableSmall[n]?.getD #[])[j]?.getD 0
def wSmall (n j : ℕ) : ℕ := (wTableSmall[n]?.getD #[])[min n j]?.getD 0


/-! ## 5. Two-budget surplus of repeated pairs -/

private def surplusRead (dp : Array (Array ℕ)) (i j : ℕ) : ℕ :=
  (dp[i]?.getD #[])[j]?.getD 0

private def surplusCell (q i j : ℕ) (dp : Array (Array ℕ)) : ℕ :=
  (List.range (min q (min (i + 1) (j + 2)) - 1)).foldl (fun best t =>
    let p := t + 2
    let gain := p * min 2 (q - p) + p * (p - 1) / 2 - 2 * p
    max best (gain + surplusRead dp (i - (p - 1)) (j - (p - 2)))) 0

private def surplusStep (q width : ℕ) (dp : Array (Array ℕ)) (i : ℕ) : Array (Array ℕ) :=
  dp.push ((List.range (width + 1)).map (fun j => surplusCell q i j dp)).toArray

private def surplusRows (q n width : ℕ) : Array (Array ℕ) :=
  (List.range n).foldl (surplusStep q width) #[]

private def surplusTable (q k1 k2 : ℕ) : Array (Array ℕ) :=
  surplusRows q (k1 + 1) k2

private theorem surplusRows_succ (q n k : ℕ) :
    surplusRows q (n + 1) k = surplusStep q k (surplusRows q n k) n := by
  simp [surplusRows, List.range_succ]

private theorem surplusRows_size (q n k : ℕ) : (surplusRows q n k).size = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [surplusRows_succ, surplusStep, ih]

private theorem surplusRows_read_step (q n k i j : ℕ) (hj : j ≤ k) :
    surplusRead (surplusRows q (n + 1) k) i j =
      if i = n then surplusCell q n j (surplusRows q n k)
      else surplusRead (surplusRows q n k) i j := by
  rw [surplusRows_succ]
  simp only [surplusRead, surplusStep, Array.getElem?_push, surplusRows_size]
  split
  · simp only [Option.getD_some, List.getElem?_toArray, List.getElem?_map,
      List.getElem?_range (Nat.lt_succ_of_le hj), Option.map_some]
  · rfl

private theorem surplusCell_congr (q i j : ℕ) (a b : Array (Array ℕ))
    (h : ∀ x y, y ≤ j → surplusRead a x y = surplusRead b x y) :
    surplusCell q i j a = surplusCell q i j b := by
  unfold surplusCell
  congr 1
  funext best t
  dsimp only
  rw [h _ _ (Nat.sub_le ..)]

/-- Wider rows agree on every column of the smaller rectangle. -/
private theorem surplusRows_columns (q n k₁ k₂ : ℕ) (hk : k₁ ≤ k₂)
    (x y : ℕ) (hy : y ≤ k₁) :
    surplusRead (surplusRows q n k₁) x y = surplusRead (surplusRows q n k₂) x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    rw [surplusRows_read_step _ _ _ _ _ hy, surplusRows_read_step _ _ _ _ _ (hy.trans hk)]
    by_cases h : x = n
    · simp only [h, ite_true]
      exact surplusCell_congr _ _ _ _ _ (fun i j hj => ih i j (hj.trans hy))
    · simpa [h] using ih x y hy

/-- Enlarging either budget preserves the already computed entries. -/
private theorem surplusTable_rectangle (q x y k1 k2 : ℕ) (hx : x ≤ k1) (hy : y ≤ k2) :
    ((surplusTable q x y)[x]?.getD #[])[y]?.getD 0 =
      ((surplusTable q k1 k2)[x]?.getD #[])[y]?.getD 0 := by
  change surplusRead (surplusRows q (x + 1) y) x y =
    surplusRead (surplusRows q (k1 + 1) k2) x y
  induction k1, hx using Nat.le_induction with
  | base => exact surplusRows_columns q _ _ _ hy _ _ le_rfl
  | succ n hn ih =>
    rw [surplusRows_read_step _ _ _ _ _ hy]
    simpa [show x ≠ n + 1 by omega] using ih

/-- Maximum gain for groups of size at least two, with budgets for the
    sums of their sizes minus one and of their sizes minus two. -/
def exactSurplusCap2 (q k1 k2 : ℕ) : ℕ :=
  let dp := surplusTable q k1 k2
  (dp[k1]?.getD #[])[k2]?.getD 0

/-- In the finite budget range, pairs fill unused first-coordinate capacity.
    The remaining gain is the sum of triangular numbers for equal maximal
    groups and one residual group. -/
private def surplusFormula (q k1 k2 : ℕ) : ℕ :=
  if q < 4 then 0 else
    let m := q - 4
    let n := min (k1 / (m + 1)) (k2 / m)
    let r := min m (min (k1 - n * (m + 1) - 1) (k2 - n * m))
    k1 + n * (m * (m + 1) / 2) + r * (r + 1) / 2

private def fastSurplus (q k1 k2 : ℕ) : ℕ :=
  if 3 ≤ q ∧ q ≤ 16 ∧ k1 ≤ 21 ∧ k2 ≤ 21 then surplusFormula q k1 k2
  else exactSurplusCap2 q k1 k2

private def checkSurplusFormula (q : ℕ) : Bool :=
  let dp := surplusTable q 21 21
  (List.range 22).all fun x =>
    (List.range 22).all fun y =>
      surplusFormula q x y == (dp[x]?.getD #[])[y]?.getD 0

private def checkSurplusSplits (q a1 : ℕ) : Bool :=
  (List.range (22 - a1)).all fun b1 =>
    (List.range (a1 + 1)).all fun a2 =>
      (List.range (b1 + 1)).all fun b2 =>
        decide (exactSurplusCap2 q a1 a2 + exactSurplusCap2 q b1 b2 ≤
          exactSurplusCap2 q (a1 + b1) (a2 + b2))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem surplus_formula_correct (q : ℕ) (hq : 3 ≤ q) (hq' : q ≤ 16) :
    checkSurplusFormula q = true := by
  interval_cases q <;> decide +kernel

/-- The triangular-number formula agrees with the two-budget dynamic program
    throughout the range of the row certificates. -/
theorem exactSurplusCap2_eq_formula (q x y : ℕ) (hq : 3 ≤ q) (hq' : q ≤ 16)
    (hx : x ≤ 21) (hy : y ≤ 21) :
    exactSurplusCap2 q x y = surplusFormula q x y := by
  have h := surplus_formula_correct q hq hq'
  simp only [checkSurplusFormula, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact (surplusTable_rectangle q x y 21 21 hx hy).trans
    (h x (by omega) y (by omega)).symm

theorem surplus_eq_fast : exactSurplusCap2 = fastSurplus := by
  funext q x y
  by_cases h : 3 ≤ q ∧ q ≤ 16 ∧ x ≤ 21 ∧ y ≤ 21
  · simpa [fastSurplus, h] using
      exactSurplusCap2_eq_formula q x y h.1 h.2.1 h.2.2.1 h.2.2.2
  · simp [fastSurplus, h]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
private theorem surplus_splits (q a1 : ℕ) (hq : 3 ≤ q) (hq' : q ≤ 16) (ha : a1 ≤ 21) :
    checkSurplusSplits q a1 = true := by
  unfold checkSurplusSplits
  rw [surplus_eq_fast]
  interval_cases q <;> interval_cases a1 <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- Individual groups obey both linear estimates. Surplus is superadditive for
two exterior budgets whose first coordinates sum to at most twenty-one. -/
theorem repeated_pair_surplus_bounds :
    ((List.range 14).all (fun i =>
      let q := i + 3
      (List.range q).all fun k =>
        let p := k + 1
        (List.range (min 2 (q - p) + 1)).all fun d =>
          let pairs := p * d + p * (p - 1) / 2
          decide (pairs ≤ 2 * p + exactSurplusCap2 q (p - 1) (p - 2)) &&
            decide (2 * pairs ≤ 4 * p + (q - 2) * (p - 1)) &&
            decide (2 * pairs ≤ 4 * p + (q - 3) * p)) = true) ∧
    (∀ q a1 a2 b1 b2 : ℕ, 3 ≤ q → q ≤ 16 → a1 + b1 ≤ 21 → a2 ≤ a1 → b2 ≤ b1 →
      exactSurplusCap2 q a1 a2 + exactSurplusCap2 q b1 b2 ≤
        exactSurplusCap2 q (a1 + b1) (a2 + b2)) := by
  constructor
  · rw [surplus_eq_fast]
    decide +kernel
  · intro q a1 a2 b1 b2 hq hq' hab ha hb
    have h := surplus_splits q a1 hq hq' (by omega)
    simp only [checkSurplusSplits, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
    exact h b1 (by omega) a2 (by omega) b2 (by omega)

/-- After reserving one witness for each omitted coordinate, the internal
edge bounds of the positive layers can be combined into a single term.
The maximum is over the size of the residual class. -/
def omissionLayerCap (wSmall : ℕ → ℕ → ℕ) (q z u d p : ℕ) : ℕ :=
  if u == 0 then z * p + wSmall z d else
    (List.range (z - u + 1)).foldl (fun best c =>
      max best (c * p + wSmall c d + (z - c) * (q - 1) + wSmall (z - c - u + 1) d)) 0

/-- Uniform line-graph row options `(internal, loss, triangles, maxHits)` for a row of size `s`
    under star size `h` and exterior clique cap `j`:
    - Maximum clique size `d ∈ {1..min(j, s)}` in the row's line graph `L(G_y)` yields
      `internal ≤ min(W(s, j), s*(d - 1), C(d, 2) + min(d, 2)*(s - d) + W(s - d, j))`.
    - When `d = h ≥ 4`, the `h`-star in `R_y` cannot center on `H_0` (else `h + 1`-star),
      losing at least `d` star-contact edges (`loss = d`, applied only with the `matches` bound).
    - Every triangle in `G_y` uses 3 distinct edges of `L(G_y)` (`tri ≤ internal / 3`), and
      when `d ≥ 4` (a star in `G_y`), at most `b + C(b, 2)/3` triangles exist (`b = s - d`).
    - If `tri = 0`, deep facets make at most `min(2, s)` hits in `R_y`. -/
private def rowOptions (wSmall : ℕ → ℕ → ℕ) (s h q j : ℕ) (forceMax : Bool) : List (ℕ × ℕ × ℕ × ℕ) :=
  if s == 0 then [(0, 0, 0, 0)]
  else
    let sizes := if forceMax then [j] else (List.range (min j s)).map (· + 1)
    let raw := sizes.map fun d =>
      let b := s - d
      let internal := min (wSmall s j) (min (s * (d - 1))
        (d * (d - 1) / 2 + min d 2 * b + wSmall b j))
      let loss := if d == h && h ≥ 4 then d else 0
      let tri0 := internal / 3
      let tri := if d ≥ 4 then min tri0 (b + (b * (b - 1) / 2) / 3) else tri0
      let maxHits := if tri > 0 && q ≥ 4 then min 3 s else min 2 s
      (internal, loss, tri, maxHits)
    raw.filter fun v =>
      !(raw.any fun w =>
        w != v && v.1 ≤ w.1 && w.2.1 ≤ v.2.1 && v.2.2.1 ≤ w.2.2.1 && v.2.2.2 ≤ w.2.2.2)

private def sumMinQ (q p u : ℕ) : ℕ :=
  (List.range u).foldl (fun acc i => acc + min (q - 1) (p + i)) 0

/-- Base bound for the shallow-row sizes and the deep facets. -/
def rowBaseValue (wSmall : ℕ → ℕ → ℕ) (core h q j z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let l := rows.length
  let s := rows.getD 0 0
  let t := rows.getD 1 0
  let u := core - l
  let repeated := (rows.zipIdx).foldl (fun acc p => acc + p.1 * p.2) 0
  let contact := 2 * a + min repeated (min ((q - 2) * (a - s) / 2) ((q - 3) * a / 2))
  let inside := rows.foldl (fun acc r => acc + wSmall r j) 0
  let fixed := h * (h - 1) / 2 + contact + inside
  let deepInternal := wSmall z j
  let hits3 := z * min 3 s + (z - u) * min 3 t
  let triangles := rows.foldl (fun acc r => acc + (r * (r - 1) / 2) / 3) 0
  let hits2 := z * min 2 s + (z - u) * min 2 t + (q - 3) * triangles
  let rest := z - u
  let ordered := sumMinQ q (min 3 s) u + rest * (min 3 s + min 3 t + u) + wSmall rest j
  let deepBound := min (hits3 + deepInternal) (min (hits2 + deepInternal) ordered)
  fixed + deepBound

/-- Largest number of contacts with a deep star of size `d` and the remaining
deep facets. The star has `g` shallow members. Splitting by the number of new
omissions among the two or three ridge differences limits both the participating
rows and the deep outsiders that can meet two rows. At distance at least four
there are no shallow contacts with the star. -/
private def starHitsBound (q triSum z s t u p1 p2 p3 d g : ℕ) : ℕ :=
  let rem := z - d
  let outsideWith := fun r2 =>
    min (rem * p1 + r2 * p2) (rem * min 2 s + r2 * min 2 t + (q - 3) * triSum)
  let outside := fun c => outsideWith (min rem (rem + c - u))
  let atTwo0 := if u ≤ rem then
    s + t + (d - 1) * min (s + t) g + outside 0 else 0
  let atTwo1 := if g ≤ 1 && u ≤ rem + 1 then
    s + (d - 1) * min s (min 1 g) + outside 1 else 0
  let atTwo2 := if g == 0 && u ≤ rem + 2 then outside 2 else 0
  let atTwo := max atTwo0 (max atTwo1 atTwo2)
  if g != 0 then atTwo
  else
    let atThree := ([p1 + p2 + p3, p1 + p2, p1, 0].zipIdx).foldl (fun best v =>
      if u ≤ rem + v.2 then max best (2 * v.1 + outside v.2) else best) 0
    let far := outsideWith (min rem (z - u))
    max atTwo (max atThree far)

/-- If three or more deep facets form a clique they identify its star or coface.
Only full extenders can hit more than two of those facets. In the single-row
case (`l = 1`, shallow row `R_0` omitting `y_0`) with a deep `d`-coface `D ⊆ C'`
(`|C'| = r + 2`) satisfying `u > z - d + 1`:
- If `y_0 ∈ C'`, at most one facet of `D` omits `y_0`, so `D` hits `R_0` at most `p1` times.
- If `y_0 ∉ C'` and `S \ {y_0} ⊆ C'`, then `C' = (S \ {y_0}) ∪ T` (`|T| = 3`).
  Every facet of `D` omits `y_0` and an element of `S \ {y_0}`, and every facet of `R_0`
  adjacent to `D` lies inside `C'`, so at most `q - d` facets of `R_0` touch `D` at all,
  giving at most `d * min p1 (q - d)` hits.
- If `y_0 ∉ C'` and `C'` misses exactly one `w ∈ S \ {y_0}`, then `C' = (S \ {y_0, w}) ∪ T'`
  (`|T'| = 4`). At least `u - 1 - rem` facets of `D` omit a ridge vertex in `S \ {y_0, w}`
  (and hence three vertices of `S`, making zero contacts with `R_0`). Each of the remaining
  at most `min (d - (u - 1 - rem)) 4` facets `C' \ {t}` (`t ∈ T'`) meets only `R_0` facets
  inside the coface `(C' \ {t}) ∪ {w}`, making at most `min p1 (q - 1)` hits.
- If `y_0 ∉ C'` and `C'` misses two or more vertices of `S \ {y_0}`, every facet of `D`
  omits at least three vertices of `S` and makes zero contacts with `R_0`. -/
private def hitsForDeepClique (q triSum j z a l s t u p1 p2 p3 hits d : ℕ) : ℕ :=
  if d < 3 then hits else
    let rem := z - d
    let general := min hits (2 * a + (d - 2) * min a (j - d) +
      rem * p1 + min rem (z - u) * p2)
    let star := if u ≤ rem + 2 then
      (List.range (min 2 (j - d) + 1)).foldl (fun best g =>
        max best (starHitsBound q triSum z s t u p1 p2 p3 d g)) 0 else 0
    let coface := if d > q then 0 else
      if l == 1 && u > rem + 1 then
        max p1 (max (d * min p1 (q - d))
          (min (d - (u - 1 - rem)) 4 * min p1 (q - 1))) + rem * p1
      else general
    min general (max star coface)

/-- Check one choice of the internal edge, loss, triangle and contact bounds for
every row. The omission-layer estimate is applied first at the exterior clique bound and
again at the actual maximum deep clique size. A deep facet attaining three
contacts in two rows determines one triangle in each row. The number of such double attainments is at most the sum
of pairwise minima of the triangle counts. -/
private def checkChosenRows (uSmall wSmall : ℕ → ℕ → ℕ) (h q j z a s t u matches_ surplusCap cap : ℕ)
    (opts : List (ℕ × ℕ × ℕ × ℕ)) (requiresStar : Bool) : Bool :=
  let ints := opts.foldl (fun acc v => acc + v.1) 0
  let loss := opts.foldl (fun acc v => acc + v.2.1) 0
  let triangles := opts.map (·.2.2.1)
  let (p1, p2, p3) := opts.foldl (fun (ps : ℕ × ℕ × ℕ) v =>
    let b := v.2.2.2
    (max b ps.1, max (min b ps.1) ps.2.1, max (min b ps.2.1) ps.2.2)) (0, 0, 0)
  let contact := min (2 * a + matches_ - loss) (2 * a + surplusCap)
  let fixed := h * (h - 1) / 2 + contact + ints
  let rest := z - u
  let ordered := min (sumMinQ q p1 u + rest * (p1 + p2 + u) + wSmall rest j)
    (omissionLayerCap wSmall q z u j (p1 + p2))
  if fixed + ordered ≤ cap then true else
    let triPairs := (triangles.zipIdx).foldl (fun acc v =>
      acc + (triangles.drop (v.2 + 1)).foldl (fun n t => n + min v.1 t) 0) 0
    let missed := if p1 == 3 && p2 == 3 then rest - triPairs else 0
    let triSum := triangles.foldl (· + ·) 0
    let hits := min (z * p1 + rest * p2 - missed)
      (z * min 2 s + rest * min 2 t + (q - 3) * triSum)
    if fixed + hits + wSmall z j ≤ cap then true
    else
      let checkDeep := fun (dMin extra : ℕ) =>
        (List.range (min j z + 1 - dMin)).all fun idx =>
          let d := dMin + idx
          let upper := hitsForDeepClique q triSum j z a opts.length s t u p1 p2 p3 hits d
          fixed + min (uSmall z d + min upper extra)
            (omissionLayerCap wSmall q z u d (p1 + p2)) ≤ cap
      if requiresStar then
        (List.range 3).all fun g =>
          let d0 := j - g
          d0 > z || u > z - d0 + 2 - g ||
            checkDeep d0 (starHitsBound q triSum z s t u p1 p2 p3 d0 g)
      else if z == 0 then fixed ≤ cap
      else checkDeep 1 hits

private def checkRowCombos (uSmall wSmall : ℕ → ℕ → ℕ) (h q j z a s t u matches_ surplusCap cap : ℕ)
    (requiresStar : Bool) (rows : List (ℕ × ℕ)) (forced : Option ℕ)
    (opts : List (ℕ × ℕ × ℕ × ℕ)) : Bool :=
  match rows with
  | [] => checkChosenRows uSmall wSmall h q j z a s t u matches_ surplusCap cap opts requiresStar
  | (r, i) :: tail =>
    (rowOptions wSmall r h q j (forced == some i)).all fun opt =>
      checkRowCombos uSmall wSmall h q j z a s t u matches_ surplusCap cap requiresStar tail forced (opt :: opts)

/-- Enumerate each exterior clique number, deep-facet count and shallow-row
partition. At least `core` distinct omissions are required. When `j > q` the
exterior clique is a star. If its ridge differs from the main ridge in one
element, a specific row attains the full clique size. At greater distance
at most two members are shallow, and the deep star and maximum deep clique
independently bound the contacts of the same family. -/
def checkInterval (uSmall wSmall : ℕ → ℕ → ℕ) (surplus : ℕ → ℕ → ℕ → ℕ)
    (exterior : ℕ → ℕ) (n core h q first limit cap : ℕ) : Bool :=
  (List.range (limit + 1 - first)).all fun i =>
    let j := first + i
    let ue := min (uSmall (n - h) j) (exterior j)
    (List.range (n - h + 1)).all fun z =>
      let a := n - h - z
      h * (h - 1) / 2 + 2 * a + ue ≤ cap ||
        (partitions a a).all fun rows =>
          let l := rows.length
          let u := core - l
          let s := rows.getD 0 0
          let t := rows.getD 1 0
          if u > z || (j > q && j > max s (z + 2 - u)) then true
          else if rowBaseValue wSmall core h q j z rows ≤ cap then true
          else
            let indexed := rows.zipIdx
            let matches_ := indexed.foldl (fun acc r => acc + r.1 * r.2) 0
            let surplusCap := min matches_ (min (surplus q (a - s) (a - s - t)) ((q - 3) * a / 2))
            let check := fun needs forced =>
              checkRowCombos uSmall wSmall h q j z a s t u matches_ surplusCap cap needs indexed forced []
            if j ≤ q then check false none
            else (indexed.all fun r => r.1 < j || check false (some r.2)) &&
              (z + 2 < j || check true none)

end RowChecks

end AlanLewEngine

#print axioms AlanLewEngine.matrix_moment
#print axioms AlanLewEngine.split_matrix_moment
#print axioms AlanLewEngine.global_variance_matrix
#print axioms AlanLewEngine.le_findWedgeCap
#print axioms AlanLewEngine.unitSignedVec_norm
#print axioms AlanLewEngine.unitSignedVec_orthogonal
#print axioms AlanLewEngine.unitSignedVec_ray
