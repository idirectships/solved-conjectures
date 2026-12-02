import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kirchhoff's matrix-tree theorem

Cauchy–Binet expresses a reduced Laplacian determinant as a sum of squares
of incidence minors. For a connected selection of edges, paths provide
integral preimages of the coordinate vectors. For a disconnected selection,
the indicator of the vertices unreachable from the root annihilates the minor.
The surviving squares count the spanning trees on the original vertex set.

The final sections evaluate the cofactor for complete and complete bipartite
graphs. The scalar-plus-constant determinant identity uses row and column
operations over an arbitrary commutative ring.
-/

open Finset Matrix SimpleGraph
open scoped Matrix
noncomputable section

namespace KirchhoffMatrixTree

section CauchyBinet

variable {m n : ℕ} {R : Type*} [CommRing R]

private theorem det_mul_expansion (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ f : Fin m → Fin n, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
    prod_mul_distrib, submatrix_apply, id_eq, sum_mul, mul_assoc]
  rw [Finset.sum_comm]

private theorem enum_fiber (S : Finset (Fin n)) (hS : S.card = m) :
    (univ.filter Function.Injective).filter (fun f : Fin m → Fin n => univ.image f = S) =
      univ.image (fun p : Equiv.Perm (Fin m) => S.orderEmbOfFin hS ∘ p) := by
  classical
  ext f
  simp only [mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨hi, hf⟩
    have hr : Set.range f = S := by rw [← hf]; simp
    let e := (Equiv.ofInjective f hi).trans (Set.equivOfEq hr)
    exact ⟨e.trans (S.orderIsoOfFin hS).toEquiv.symm, funext fun i =>
      congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply (e i))⟩
  · rintro ⟨p, rfl⟩
    exact ⟨(S.orderEmbOfFin hS).injective.comp p.injective, by simp [← image_image]⟩

/-- The product of the two maximal minors indexed by a column set. -/
def minorProduct (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (S : Finset (Fin n)) : R :=
  if h : S.card = m then
    (A.submatrix id (S.orderEmbOfFin h)).det * (B.submatrix (S.orderEmbOfFin h) id).det
  else 0

/-- Cauchy–Binet formula over an arbitrary commutative ring. -/
theorem cauchy_binet (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, minorProduct A B S := by
  classical
  let w := fun f : Fin m → Fin n => (A.submatrix id f).det * ∏ i, B (f i) i
  rw [det_mul_expansion]
  change ∑ f, w f = _
  have vanish (f : Fin m → Fin n) (hf : ¬ Function.Injective f) : w f = 0 := by
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall] using hf
    exact mul_eq_zero_of_left (det_zero_of_column_eq hne (fun k => congrArg (A k) hij)) _
  rw [← sum_subset (filter_subset Function.Injective univ)
    (fun f _ hf => vanish f (by simpa using hf))]
  rw [← sum_fiberwise_of_maps_to (g := fun f : Fin m → Fin n => univ.image f)
    (t := univ.powersetCard m) (fun f hf => mem_powersetCard.mpr
      ⟨subset_univ _, by simp [card_image_of_injective _ (mem_filter.mp hf).2]⟩) w]
  refine sum_congr rfl fun S h => ?_
  have hs := (mem_powersetCard.mp h).2
  let e := S.orderEmbOfFin hs
  rw [enum_fiber S hs, sum_image, minorProduct, dite_eq_left hs, det_apply' (B.submatrix e id),
    mul_sum]
  · apply sum_congr rfl
    intro p _
    change ((A.submatrix id e).submatrix id p).det * _ = _
    rw [det_permute']
    simp only [submatrix_apply, Function.comp_apply, id_eq, e]
    ring
  · intro p _ q _ hp
    exact Equiv.ext (fun i => e.injective (congrFun hp i))

/-- Cauchy–Binet formula indexed over attached `m`-element column subsets, without branching. -/
theorem cauchy_binet_attach (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ S ∈ (univ.powersetCard m : Finset (Finset (Fin n))).attach,
      let e := S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2
      (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [cauchy_binet, ← sum_attach]
  exact sum_congr rfl fun S _ => dite_eq_left (mem_powersetCard.mp S.property).2

/-- The determinant of `A * Aᵀ` is the sum of squares of the maximal minors of `A`. -/
theorem cauchy_binet_mul_transpose (A : Matrix (Fin m) (Fin n) R) :
    (A * Aᵀ).det = ∑ S ∈ (univ.powersetCard m : Finset (Finset (Fin n))).attach,
      (A.submatrix id (S.val.orderEmbOfFin (mem_powersetCard.mp S.property).2)).det ^ 2 := by
  rw [cauchy_binet_attach]
  exact sum_congr rfl fun S _ => by dsimp only; rw [← transpose_submatrix, det_transpose, sq]

/-- Over a linearly ordered ring, `det (A * Aᵀ)` is nonnegative. -/
theorem det_mul_transpose_nonneg [LinearOrder R] [IsStrictOrderedRing R]
    (A : Matrix (Fin m) (Fin n) R) : 0 ≤ (A * Aᵀ).det := by
  rw [cauchy_binet_mul_transpose]
  exact sum_nonneg fun _ _ => sq_nonneg _

end CauchyBinet

variable {k n : ℕ}

/-- Number the edges and retain their membership proofs. -/
def edgeEquiv (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    Fin G.edgeFinset.card ≃ G.edgeFinset :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm

/-- Embedding of edge indices into unordered pairs of vertices. -/
def edgeEmbedding (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    Fin G.edgeFinset.card ↪ Sym2 (Fin k) :=
  (edgeEquiv G).toEmbedding.trans (Function.Embedding.subtype _)

/-- The column of an edge has its positive entry at the smaller endpoint. -/
private def edgeEntry (i : Fin k) : Sym2 (Fin k) → ℤ :=
  Sym2.lift ⟨fun x y => (if i = min x y then 1 else 0) - (if i = max x y then 1 else 0),
    fun x y => by dsimp only; rw [min_comm x y, max_comm x y]⟩

/-- Integer incidence matrix with columns oriented from the smaller to the larger endpoint. -/
def orientedIncMatrix (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    Matrix (Fin k) (Fin G.edgeFinset.card) ℤ :=
  Matrix.of fun i j => edgeEntry i (edgeEmbedding G j)

private theorem edgeEntry_prod (G : SimpleGraph (Fin k)) (i j : Fin k)
    (e : Sym2 (Fin k)) (he : e ∈ G.edgeSet) :
    edgeEntry i e * edgeEntry j e =
      if i = j then (if i ∈ e then 1 else 0) else (if e = s(i, j) then -1 else 0) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := (G.mem_edgeSet.mp he).ne
    rcases lt_or_gt_of_ne hxy with h | h <;>
      simp only [edgeEntry, Sym2.lift_mk, min_eq_left_of_lt, max_eq_right_of_lt,
        min_eq_right_of_lt, max_eq_left_of_lt, h, Sym2.mem_iff, Sym2.eq_iff] <;>
      split_ifs <;> grind

/-- The integer Laplacian equals `B * Bᵀ` for the oriented incidence matrix `B`. -/
theorem lapMatrix_eq_inc_mul_transpose (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    G.lapMatrix ℤ = orientedIncMatrix G * (orientedIncMatrix G)ᵀ := by
  classical
  ext i j
  rw [mul_apply]
  change _ = ∑ t, edgeEntry i (edgeEquiv G t).val * edgeEntry j (edgeEquiv G t).val
  rw [(edgeEquiv G).sum_comp (fun e => edgeEntry i e.val * edgeEntry j e.val),
    ← Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl) (fun e => edgeEntry i e * edgeEntry j e)]
  rw [sum_congr rfl (fun e he => edgeEntry_prod G i j e (G.mem_edgeFinset.mp he))]
  by_cases h : i = j
  · subst j
    simp [sum_boole, ← G.incidenceFinset_eq_filter, G.card_incidenceFinset_eq_degree,
      lapMatrix, degMatrix]
  · by_cases ha : G.Adj i j <;> simp [h, ha, lapMatrix, degMatrix, adjMatrix]

/-- Delete the root row while preserving the order of the remaining vertices. -/
def reducedIncMatrix (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (r : Fin (n + 1)) :
    Matrix (Fin n) (Fin G.edgeFinset.card) ℤ :=
  (orientedIncMatrix G).submatrix r.succAbove id

/-- The reduced integer Laplacian equals the reduced incidence matrix times its transpose. -/
theorem reduced_lapMatrix_eq (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (r : Fin (n + 1)) :
    (G.lapMatrix ℤ).submatrix r.succAbove r.succAbove =
      reducedIncMatrix G r * (reducedIncMatrix G r)ᵀ := by
  rw [lapMatrix_eq_inc_mul_transpose]
  rfl

/-- The spanning subgraph retaining precisely the specified edge indices. -/
def selectedGraph (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (S : Finset (Fin G.edgeFinset.card)) : SimpleGraph (Fin k) :=
  fromEdgeSet (S.map (edgeEmbedding G) : Finset _)

private theorem selected_edgeSet (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (S : Finset (Fin G.edgeFinset.card)) :
    (selectedGraph G S).edgeSet = ↑(S.map (edgeEmbedding G)) := by
  rw [selectedGraph, edgeSet_fromEdgeSet, sdiff_eq_left]
  refine Set.disjoint_left.mpr ?_
  intro e he
  obtain ⟨j, _, rfl⟩ := mem_map.mp he
  exact G.not_isDiag_of_mem_edgeSet (G.mem_edgeFinset.mp (edgeEquiv G j).property)

private theorem selected_card (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (S : Finset (Fin G.edgeFinset.card)) : Nat.card (selectedGraph G S).edgeSet = S.card := by
  rw [selected_edgeSet, Nat.card_eq_fintype_card]
  exact (Fintype.card_coe _).trans (card_map _)

/-- The `n × n` submatrix of the reduced incidence matrix indexed by `n` selected edges. -/
def incidenceMinor (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (r : Fin (n + 1))
    (S : Finset (Fin G.edgeFinset.card)) (hS : S.card = n) : Matrix (Fin n) (Fin n) ℤ :=
  (reducedIncMatrix G r).submatrix id (S.orderEmbOfFin hS)

section Minors

variable {n : ℕ} (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (r : Fin (n + 1)) (S : Finset (Fin G.edgeFinset.card)) (hS : S.card = n)

private def delta (r x : Fin (n + 1)) (i : Fin n) : ℤ := if r.succAbove i = x then 1 else 0

private theorem delta_root : delta r r = 0 := by
  funext i
  simp [delta, Fin.succAbove_ne]

private theorem delta_other (i : Fin n) : delta r (r.succAbove i) = Pi.single i 1 := by
  funext j
  simp [delta, Pi.single_apply]

private theorem orderedEnds (e : Sym2 (Fin (n + 1))) :
    ∃ x y, x ≤ y ∧ e = s(x, y) := by
  induction e using Sym2.ind with
  | _ x y =>
    rcases le_total x y with h | h
    · exact ⟨x, y, h, rfl⟩
    · exact ⟨y, x, h, Sym2.eq_swap⟩

private theorem minor_column (j : Fin n) :
    ∃ x y, (selectedGraph G S).Adj x y ∧
      edgeEmbedding G (S.orderEmbOfFin hS j) = s(x, y) ∧
      (incidenceMinor G r S hS).col j = delta r x - delta r y := by
  obtain ⟨x, y, hxy, he⟩ := orderedEnds (edgeEmbedding G (S.orderEmbOfFin hS j))
  refine ⟨x, y, ?_, he, ?_⟩
  · apply (selectedGraph G S).mem_edgeSet.mp
    rw [selected_edgeSet, ← he]
    exact mem_map.mpr ⟨_, S.orderEmbOfFin_mem hS j, rfl⟩
  · funext i
    change edgeEntry _ _ = _
    simp only [id_eq, he]
    simp [edgeEntry, delta, min_eq_left hxy, max_eq_right hxy]

private theorem adj_difference_mem {x y : Fin (n + 1)} (h : (selectedGraph G S).Adj x y) :
    delta r x - delta r y ∈ LinearMap.range (incidenceMinor G r S hS).mulVecLin := by
  have hm := (selectedGraph G S).mem_edgeSet.mpr h
  rw [selected_edgeSet] at hm
  obtain ⟨e, he, hxy⟩ := mem_map.mp hm
  let j := (S.orderIsoOfFin hS).symm ⟨e, he⟩
  have hj : S.orderEmbOfFin hS j = e :=
    congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨e, he⟩)
  obtain ⟨u, v, _, huv, hc⟩ := minor_column G r S hS j
  have hcol : (incidenceMinor G r S hS).col j ∈
      LinearMap.range (incidenceMinor G r S hS).mulVecLin :=
    ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]⟩
  rw [hc] at hcol
  rw [hj, hxy, Sym2.eq_iff] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcol
  · simpa using Submodule.neg_mem _ hcol

/-- A spanning-tree selection gives a unimodular minor (`|det| = 1`): along a path,
successive column differences telescope, giving an integral preimage of every coordinate
vector in the reduced vertex space. -/
theorem incidenceMinor_abs_of_isTree (ht : (selectedGraph G S).IsTree) :
    |(incidenceMinor G r S hS).det| = 1 := by
  let M := incidenceMinor G r S hS
  let U := LinearMap.range M.mulVecLin
  have path {x y} (p : (selectedGraph G S).Walk x y) : delta r x - delta r y ∈ U := by
    induction p with
    | nil => simp
    | cons h _ ih => simpa using U.add_mem (adj_difference_mem G r S hS h) ih
  have full : U = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℤ (Fin n)).span_eq, Submodule.span_le, Set.range_subset_iff]
    intro i
    obtain ⟨p⟩ := ht.connected.preconnected (r.succAbove i) r
    simpa [delta_root, delta_other, Pi.basisFun_apply] using path p
  apply Int.isUnit_iff_abs_eq.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  exact LinearMap.range_eq_top.mp full

/-- A spanning-tree selection contributes `1` to the Cauchy–Binet sum of squared minors. -/
theorem incidenceMinor_sq_of_isTree (ht : (selectedGraph G S).IsTree) :
    (incidenceMinor G r S hS).det ^ 2 = 1 := by
  rw [← sq_abs, incidenceMinor_abs_of_isTree G r S hS ht, one_pow]

/-- If `n` selected edges do not form a spanning tree, the minor is singular: the selection
is disconnected, and the indicator of the vertices unreachable from the root is a left null
vector. -/
theorem incidenceMinor_det_of_not_isTree (ht : ¬ (selectedGraph G S).IsTree) :
    (incidenceMinor G r S hS).det = 0 := by
  classical
  let H := selectedGraph G S
  have hx : ∃ x, ¬ H.Reachable r x := by
    by_contra! hall
    apply ht
    apply SimpleGraph.isTree_iff_connected_and_card.mpr
    refine ⟨⟨fun x y => (hall x).symm.trans (hall y)⟩, ?_⟩
    rw [selected_card, hS, Nat.card_eq_fintype_card, Fintype.card_fin]
  obtain ⟨x, hx⟩ := hx
  let f := fun v => if H.Reachable r v then (0 : ℤ) else 1
  let w := f ∘ r.succAbove
  have hr : f r = 0 := by simp [f]
  have eval (v) : w ⬝ᵥ delta r v = f v := by
    refine r.succAboveCases ?_ (fun i => ?_) v
    · simp [delta_root, hr]
    · rw [delta_other, dotProduct_single_one]; rfl
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨w, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (show x ≠ r by rintro rfl; exact hx .rfl)
    intro hw
    have := congrFun hw i
    simp [w, f, hx] at this
  · funext j
    obtain ⟨u, v, ha, _, hc⟩ := minor_column G r S hS j
    change w ⬝ᵥ (incidenceMinor G r S hS).col j = 0
    rw [hc, dotProduct_sub, eval, eval]
    have hi : H.Reachable r u ↔ H.Reachable r v :=
      ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
    simp [f, hi]

end Minors

/-- Number of spanning trees, as graphs on the original labeled vertex set. -/
def spanningTreeCount (G : SimpleGraph (Fin k)) : ℕ :=
  Nat.card {T : SimpleGraph (Fin k) // T ≤ G ∧ T.IsTree}

private theorem selected_le (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (S : Finset (Fin G.edgeFinset.card)) : selectedGraph G S ≤ G := by
  apply edgeSet_subset_edgeSet.mp
  rw [selected_edgeSet]
  rintro e he
  obtain ⟨i, _, rfl⟩ := mem_map.mp he
  exact G.mem_edgeFinset.mp (edgeEquiv G i).property

private theorem selected_injective (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    Function.Injective (selectedGraph G) := by
  intro S T h
  have he := congrArg SimpleGraph.edgeSet h
  rw [selected_edgeSet, selected_edgeSet, Finset.coe_inj] at he
  exact Finset.map_injective _ he

private theorem exists_selected (G T : SimpleGraph (Fin k)) [DecidableRel G.Adj] (ht : T ≤ G) :
    ∃ S, selectedGraph G S = T := by
  classical
  refine ⟨univ.filter (fun j => edgeEmbedding G j ∈ T.edgeSet), edgeSet_inj.mp ?_⟩
  rw [selected_edgeSet]
  ext e
  constructor
  · intro he
    obtain ⟨j, hj, rfl⟩ := mem_map.mp he
    exact (mem_filter.mp hj).2
  · intro he
    let t : G.edgeFinset := ⟨e, G.mem_edgeFinset.mpr (edgeSet_mono ht he)⟩
    have hj : edgeEmbedding G ((edgeEquiv G).symm t) = e :=
      congrArg Subtype.val ((edgeEquiv G).apply_symm_apply t)
    exact mem_map.mpr ⟨_, mem_filter.mpr ⟨mem_univ _, hj ▸ he⟩, hj⟩

/-- Every principal cofactor of the integer Laplacian counts the spanning trees. -/
theorem matrix_tree (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj] (r : Fin (n + 1)) :
    ((G.lapMatrix ℤ).submatrix r.succAbove r.succAbove).det = (spanningTreeCount G : ℤ) := by
  classical
  rw [reduced_lapMatrix_eq, cauchy_binet_mul_transpose]
  let P := (univ : Finset (Fin G.edgeFinset.card)).powersetCard n
  let trees := P.attach.filter (fun S => (selectedGraph G S.val).IsTree)
  calc
    _ = ∑ S ∈ P.attach, (if (selectedGraph G S.val).IsTree then (1 : ℤ) else 0) := by
      refine sum_congr rfl fun S _ => ?_
      let h := (mem_powersetCard.mp S.property).2
      change (incidenceMinor G r S.val h).det ^ 2 = _
      split_ifs with ht
      · exact incidenceMinor_sq_of_isTree G r S.val h ht
      · rw [incidenceMinor_det_of_not_isTree G r S.val h ht, zero_pow (by decide : 2 ≠ 0)]
    _ = (trees.card : ℤ) := sum_boole _ _
    _ = _ := by
      congr 1
      rw [spanningTreeCount, Nat.card_eq_fintype_card, ← Fintype.card_coe trees]
      let f (s : trees) : {T : SimpleGraph (Fin (n + 1)) // T ≤ G ∧ T.IsTree} :=
        ⟨selectedGraph G s.val.val, selected_le _ _, (mem_filter.mp s.property).2⟩
      apply Fintype.card_of_bijective (f := f)
      constructor
      · intro s t h
        exact Subtype.ext (Subtype.ext (selected_injective G (congrArg Subtype.val h)))
      · rintro ⟨T, ht, htree⟩
        obtain ⟨S, rfl⟩ := exists_selected G T ht
        have hcard := (isTree_iff_connected_and_card.mp htree).2
        rw [selected_card, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
        let s : P := ⟨S, mem_powersetCard.mpr ⟨subset_univ _, by omega⟩⟩
        exact ⟨⟨s, mem_filter.mpr ⟨mem_attach _ s, htree⟩⟩, rfl⟩

/-- All principal cofactors of the integer Laplacian are equal. -/
theorem principal_cofactors_eq (G : SimpleGraph (Fin (n + 1))) [DecidableRel G.Adj]
    (r₁ r₂ : Fin (n + 1)) :
    ((G.lapMatrix ℤ).submatrix r₁.succAbove r₁.succAbove).det =
      ((G.lapMatrix ℤ).submatrix r₂.succAbove r₂.succAbove).det := by
  rw [matrix_tree, matrix_tree]

/-- Determinant of a scalar matrix plus a constant matrix, including over rings
with zero divisors. -/
theorem det_scalar_add_constant {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) (a b : R) :
    (a • (1 : Matrix (Fin m) (Fin m) R) + b • Matrix.of (fun _ _ => 1)).det =
      (a + (m : R) * b) * a ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let M := a • (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) R) + b • Matrix.of (fun _ _ => 1)
  have entry (i j) : M i j = (if i = j then a else 0) + b := by
    simp [M, Matrix.one_apply, mul_ite]
  let N := M.updateCol 0 (fun i => ∑ j, M i j)
  have hN : N.det = M.det := by
    simpa [N] using det_updateCol_sum M 0 (fun _ => (1 : R))
  have first (i) : N i 0 = a + ↑(k + 1) * b := by
    simp [N, entry, sum_add_distrib]
  let c := fun i : Fin (k + 1) => if i = 0 then (0 : R) else -1
  let P := Matrix.of fun i j => N i j + c i * N 0 j
  have hP : P.det = N.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (by intros; rfl)
  have minor : P.submatrix Fin.succ Fin.succ = a • (1 : Matrix (Fin k) (Fin k) R) := by
    ext i j
    simp [P, N, c, entry, Matrix.one_apply, mul_ite, Ne.symm (Fin.succ_ne_zero j)]
  change M.det = _
  rw [← hN, ← hP, det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, minor, det_smul]
  simp [P, c, first]

/-- Cayley's formula for the complete graph on `Fin (n + 1)` for all `n`, including the
single-vertex case `n = 0`. -/
theorem cayley_succ (n : ℕ) :
    spanningTreeCount (⊤ : SimpleGraph (Fin (n + 1))) = (n + 1) ^ (n - 1) := by
  let r : Fin (n + 1) := 0
  have ht := matrix_tree (⊤ : SimpleGraph (Fin (n + 1))) r
  cases n with
  | zero => simpa using ht.symm
  | succ n =>
    have hm : ((⊤ : SimpleGraph (Fin (n + 1 + 1))).lapMatrix ℤ).submatrix
        r.succAbove r.succAbove =
        ((n + 1 + 1 : ℕ) : ℤ) • 1 + (-1 : ℤ) • Matrix.of (fun _ _ => 1) := by
      ext i j
      rw [lapMatrix_top]
      simp [Matrix.natCast_apply, Matrix.one_apply, sub_eq_add_neg]
    rw [hm, det_scalar_add_constant (by omega)] at ht
    norm_num at ht ⊢
    exact_mod_cast ht.symm

/-- Cayley's formula: the complete graph on `n ≥ 2` labeled vertices has `n ^ (n - 2)`
spanning trees. -/
theorem cayley {n : ℕ} (hn : 2 ≤ n) :
    spanningTreeCount (⊤ : SimpleGraph (Fin n)) = n ^ (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact cayley_succ k

/-- The complete bipartite graph on `Fin (a + b)` (distinct from Mathlib's
`SimpleGraph.completeBipartiteGraph` on `V ⊕ W`), whose two vertex classes are the first `a`
labels and the last `b` labels. -/
def completeBipartiteGraph (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj i j := ¬ ((i.val < a) ↔ (j.val < a))
  symm := ⟨fun _ _ h e => h e.symm⟩

instance (a b : ℕ) : DecidableRel (completeBipartiteGraph a b).Adj :=
  fun i j => inferInstanceAs (Decidable (¬ ((i.val < a) ↔ (j.val < a))))

private theorem bipartite_adj (a b : ℕ) (i j : Fin (a + b)) :
    (completeBipartiteGraph a b).Adj i j ↔ ¬ ((i.val < a) ↔ (j.val < a)) := Iff.rfl

private theorem bipartite_degree (a b : ℕ) (i : Fin (a + b)) :
    (completeBipartiteGraph a b).degree i = if i.val < a then b else a := by
  have h := (completeBipartiteGraph a b).degree_eq_sum_if_adj (R := ℕ) i
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type] at h
  by_cases hi : i.val < a <;>
    simpa [completeBipartiteGraph, hi, Fin.is_lt] using h

private def bipartiteBlock (a d : ℕ) : Matrix (Fin a ⊕ Fin d) (Fin a ⊕ Fin d) ℚ :=
  fromBlocks ((d + 1 : ℚ) • 1) (Matrix.of fun _ _ => -1)
    (Matrix.of fun _ _ => -1) ((a : ℚ) • 1)

private theorem bipartiteBlock_det (a d : ℕ) (ha : 1 ≤ a) :
    (bipartiteBlock a d).det = (a : ℚ) ^ d * (d + 1 : ℚ) ^ (a - 1) := by
  have h0 : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  let D := (a : ℚ) • (1 : Matrix (Fin d) (Fin d) ℚ)
  let _ : Invertible D :=
    ⟨(a : ℚ)⁻¹ • 1, by simp [D, smul_smul, h0],
      by simp [D, smul_smul, h0]⟩
  let B : Matrix (Fin a) (Fin d) ℚ := of fun _ _ => -1
  let C : Matrix (Fin d) (Fin a) ℚ := of fun _ _ => -1
  change (fromBlocks _ B C D).det = _
  rw [det_fromBlocks₂₂]
  have hInv : ⅟D = (a : ℚ)⁻¹ • 1 := rfl
  have hSchur : (d + 1 : ℚ) • 1 - B * ⅟D * C =
      (d + 1 : ℚ) • 1 + (-((d : ℚ) / a)) • Matrix.of (fun _ _ => 1) := by
    rw [hInv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    ext i j
    simp [B, C, mul_apply, div_eq_mul_inv, sub_eq_add_neg, mul_comm]
  rw [hSchur, det_scalar_add_constant ha]
  have hfactor : (d + 1 : ℚ) + a * -((d : ℚ) / a) = 1 := by field_simp; ring
  rw [hfactor]
  simp [D]

/-- Delete the final vertex of the second part. The remaining two diagonal
blocks are scalar matrices and the off-diagonal blocks are constant. -/
theorem completeBipartite_last_det (a d : ℕ) (ha : 1 ≤ a) :
    let r := Fin.last (a + d)
    (((completeBipartiteGraph a (d + 1)).lapMatrix ℤ).submatrix r.succAbove r.succAbove).det =
      (a : ℤ) ^ d * (d + 1 : ℤ) ^ (a - 1) := by
  let r := Fin.last (a + d)
  let L := ((completeBipartiteGraph a (d + 1)).lapMatrix ℤ).submatrix r.succAbove r.succAbove
  let e : Fin a ⊕ Fin d ≃ Fin (a + d) := finSumFinEquiv
  let f := Int.castRingHom ℚ
  have block : (f.mapMatrix L).submatrix e e = bipartiteBlock a d := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        by_cases h : i = j <;>
          simp [L, r, e, f, bipartiteBlock, lapMatrix, degMatrix, adjMatrix, bipartite_degree,
            bipartite_adj, Fin.is_lt, h]
      | inr j =>
        simp [L, r, e, f, bipartiteBlock, lapMatrix, degMatrix, adjMatrix,
          bipartite_adj, Fin.is_lt, Matrix.diagonal_apply, Fin.ext_iff]
        omega
    | inr i =>
      cases j with
      | inl j =>
        simp [L, r, e, f, bipartiteBlock, lapMatrix, degMatrix, adjMatrix,
          bipartite_adj, Fin.is_lt, Matrix.diagonal_apply, Fin.ext_iff]
        omega
      | inr j =>
        by_cases h : i = j <;>
          simp [L, r, e, f, bipartiteBlock, lapMatrix, degMatrix, adjMatrix, bipartite_degree,
            bipartite_adj, h]
  have eq := congrArg Matrix.det block
  rw [det_submatrix_equiv_self, ← RingHom.map_det, bipartiteBlock_det _ _ ha] at eq
  change L.det = _
  change (L.det : ℚ) = _ at eq
  exact_mod_cast eq

/-- The complete bipartite graph `K_{a,b}` (`a, b ≥ 1`) has `a ^ (b - 1) * b ^ (a - 1)`
spanning trees. -/
theorem completeBipartite_count (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    spanningTreeCount (completeBipartiteGraph a b) = a ^ (b - 1) * b ^ (a - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have h := completeBipartite_last_det a d ha
  dsimp only at h
  rw [matrix_tree] at h
  exact_mod_cast h

/-- Every principal cofactor of the integer Laplacian of `K_{a, d + 1}` (`a ≥ 1`) equals
`a ^ d * (d + 1) ^ (a - 1)`. -/
theorem completeBipartite_reduced_det (a d : ℕ) (ha : 1 ≤ a) (r : Fin (a + d + 1)) :
    (((completeBipartiteGraph a (d + 1)).lapMatrix ℤ).submatrix r.succAbove r.succAbove).det =
      (a : ℤ) ^ d * (d + 1 : ℤ) ^ (a - 1) := by
  rw [matrix_tree, completeBipartite_count a (d + 1) ha (by omega)]
  simp

end KirchhoffMatrixTree
