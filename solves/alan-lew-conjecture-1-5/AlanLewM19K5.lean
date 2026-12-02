import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Exact Zero-Float Certificates for Alan Lew Conjecture 1.5 at (m, k) = (19, 5)

Kernel-checked numerical, recursive, spectral, Hermitian-matrix, and
real-algebraic certificates supporting the accompanying paper's combinatorial
reductions for the case
(m = 19, k = 5, D = 24, e ≥ 79, h ∈ {4, 5, 6, 7, 8, 9, 10, 11}) of Alan Lew's
Conjecture 1.5, advancing the universal cutoff N(5) from 18 to 19 in every
dimension r ≥ 1.

Formalization scope: this file kernel-verifies all finite numerical, recursive,
spectral, Hermitian-matrix, and real-algebraic certificate theorems under
explicit hypotheses; the geometric and combinatorial reductions from a facet
family to those hypotheses — specifically Ky Fan decompositions, clique-block
spectral setups, the star-clique row-partition model, and the coordinate-cut
strong-induction setup — remain proved in the accompanying paper.

Components kernel-verified below (zero sorry, zero native_decide, zero floats,
standard axioms only):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to n = 19, global variance (140*e ≤ 19*24^2 iff e ≤ 78, closing h ∈ {1, 2, 3}),
   and rank-one clique subtraction (`testRankOne`, closing h ∈ {12..19}).
2. Dimension-independent closure of h = 11:
   - h2 = 8: two-clique Ky Fan numerical bound S_5(A) ≤ 14 + √80 < 24.
   - h2 ≤ 7 (e_ext ≤ 23): 3-block AM-GM (3, 5, 3) gives Q_{+1} ≤ 16193/690 < 24.
3. Dimension-independent closure of h = 10:
   - h2 = 9: two-clique Ky Fan numerical bound S_5(A) ≤ 14 + √90 < 24.
   - h2 = 8:
     * (+1, +1): e ≤ 45 + 28 + 18 + 2 = 93 => tr(A^2) ≤ 186, disjoint unit vectors
       (1_{C1}/√10, 1_{C2}/√8) give λ_1 + λ_2 ≥ 9 + 7 = 16; full Hermitian matrix
       Eigenvalue Quadratic-Center Theorem (`h10_h2_eq8_pos_matrix_closure`, centers
       (8^[2], 3^[3], (-2)^[14]), ∑ c_i^2 = 211) proves 10*S_5(A) ≤ 237 => S_5(A) ≤ 23.7 < 24.
     * (+1, -1), (-1, +1), (-1, -1): S_5(A_{C1} ⊕ A_{C2} ⊕ 0) ∈ {13, 11, 5} ≤ 13, so
       3-term Ky Fan (`h10_h2_eq8_kyfan`) gives S_5(A) ≤ 13 + √90 + √2 < 24 (720 < 841).
   - h2 ≤ 7 (e_ext ≤ 26): rank-5 P_0, 3-block AM-GM (3, 6, 3) gives Q_{+1} ≤ 3989/168 < 24.
4. Dimension-independent closure of h = 9:
   - h2 ∈ {8, 9}: full Hermitian matrix theorem (`h9_two_cliques_matrix_closure`) via
     eigenvalue quadratic centers (7^[2], 3^[3], (-2)^[14]) for two stars and
     (5^[5], (-1)^[13], (-7)^[1]) for ≥ 1 negative clique, proving S_5(A) ≤ 239/10 < 24.
   - h2 ≤ 7, t1 ≥ 1 (e_ext ≤ 30): rank-5 P_0, 3-block AM-GM (3, 6, 3) gives Q_{+1} ≤ 6461/270 < 24.
   - h2 ≤ 7, t1 = 0: exact eigenvector u (eigenvalue 8σ). For σ = +1, p = 1, rank-4 P_0
     with (β, γ) = (6, 3) gives exact perfect square 24 - Q(p0) = (21/20)*(p0 - 2/3)^2 ≥ 0;
     other 3 branches close by centered moment inequalities (65*470 ≤ 236^2, 196^2; 56*470 ≤ 272^2).
5. Two-Stage Spectral Bootstrap & Combinatorial Star-Clique Row-Partition Closure of h ∈ {6, 7, 8}
   (all connected cone-free r ≥ 6, plus c ≥ 9 for h = 6):
   - Stage 1 (e ≤ 87): spectral variance excludes λ_j ≤ -6 (900/49 > 618/35), forbidding
     negative 7-cliques (p + j ≤ 6 => 2*(p*j + C(p,2)) ≤ 7*p); row-partition enumeration
     gives e ≤ 81 ≤ 83 for h = 7 and e ≤ 80 ≤ 83 for h = 8.
   - Direct combinatorial Stage 1 for h = 6 (without link-inheritance hypotheses): since
     ω(F) = ω(F^c) = 6, there is no negative 7-clique in F or F^c (with r ≥ 6 and
     r^c = c - 1 ≥ 8 ≥ 6); Stage 1 row-partition enumeration (`stage1_combinatorial_closure_h6`)
     directly gives e ≤ 78 for all z ∈ {0..4}, and z_ub ≤ 78 for z ≥ 5 (closing h = 6
     immediately by global variance, and also feeding Stage 2 for e ≤ 75).
   - Stage 2 (e ≤ 83): spectral variance excludes λ_j ≤ -5 (529/49 > 338/35), forbidding
     negative 6-cliques (p + j ≤ 5 => p*j + C(p,2) ≤ 3*p); tight row-partition enumeration
     with W_sharp(s_i, h) internal row caps and deep-facet coverage u = max(0, 6 - ℓ) gives
     e ≤ 75 for h = 6, e ≤ 78 for h = 7, and e ≤ 76 for h = 8 (all ≤ 78, closed by variance).
6. Universal closure of h ∈ {4, 5} (connected cone-free r ≥ 6, c ≥ 9, so |V| ≥ 16):
   - Coordinate-Cut Strong Induction (`coord_cut_bounds_m19`, `coord_cut_finish_m19`):
     verifies the inductive cut and double-counting bounds for C(n) under the paper's
     coordinate-cut model (q(H) ≥ 2*n - 22, b_x ≤ 4*min(a, n - a), ∑ b_x = 2*e(H)),
     yielding C(15)=58, C(16)=63, C(17)=68, C(18)=72, C(19)=77 => e(F) ≤ 77 ≤ 78
     (direct without link-inheritance hypotheses, closed by global variance).
   - Full Hermitian matrix Third-Moment Spectral Theorem (`h45_third_moment_matrix_le79`):
     for any 19×19 real symmetric matrix with tr(A) = 0, tr(A^2) = 2*e (e ≤ 79), and
     tr(A^3) = 6*(T_+ - T_-) where r2 + 3*r3 + 6*r4 + 10*r5 = e, proves S_5(A) ≤ 24
     (at e = 79: T_+ ≤ 75 => tr(A^3) ≤ 450, whereas S_5 > 24 forces tr(A^3) > 574736/1225 > 450).
-/

namespace AlanLewM19K5

open Finset
open scoped BigOperators RealInnerProductSpace

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 19 -/

def wedgeOk (n h u : ℕ) : Bool :=
  decide (2 * u * u + 7 * n * u ≤ 2 * n * h * u + 2 * n * n * (n - 1))

def findWedgeCap (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | cap + 1 => if wedgeOk n h (cap + 1) then cap + 1 else findWedgeCap n h cap

def crossCliqueCap (h h2 : ℕ) : ℕ :=
  if h2 == h && h ≥ 3 then max h 6 else h2 * min 2 (h - 1)

def nextRow (rowsU : List (List ℕ)) (n : ℕ) : List ℕ :=
  let getU (m j : ℕ) : ℕ := (rowsU.getD m []).getD j 0
  List.range (n + 1) |>.map fun h =>
    if h == 0 then 0
    else
      let t := n - h
      let cliqueEdges := h * (h - 1) / 2
      let cap :=
        if t == 0 then cliqueEdges
        else
          let maxH2 := min t h
          let best := (List.range maxH2).foldl (fun acc idx =>
            let h2 := idx + 1
            let rem := t - h2
            let val := crossCliqueCap h h2 + rem * min 2 (h - 1) + getU t h2
            max acc val) 0
          cliqueEdges + best
      findWedgeCap n h cap

def buildTableU : ℕ → List (List ℕ)
  | 0 => [[0]]
  | n + 1 =>
    let prev := buildTableU n
    prev ++ [nextRow prev (n + 1)]

def tableU19 : List (List ℕ) := buildTableU 19

def U_sharp (n h : ℕ) : ℕ := (tableU19.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp at n = 19. -/
theorem U_sharp_19_values :
    U_sharp 19 1 = 0 ∧ U_sharp 19 2 = 67 ∧ U_sharp 19 3 = 76 ∧
    U_sharp 19 4 = 85 ∧ U_sharp 19 5 = 92 ∧ U_sharp 19 6 = 88 ∧
    U_sharp 19 7 = 86 ∧ U_sharp 19 8 = 85 ∧ U_sharp 19 9 = 89 ∧
    U_sharp 19 10 = 99 ∧ U_sharp 19 11 = 99 ∧ U_sharp 19 12 = 101 ∧
    U_sharp 19 13 = 105 ∧ U_sharp 19 14 = 111 ∧ U_sharp 19 15 = 119 ∧
    U_sharp 19 16 = 129 ∧ U_sharp 19 17 = 141 ∧ U_sharp 19 18 = 155 ∧
    U_sharp 19 19 = 171 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 19, k = 5. -/
theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 9 7 = 26 ∧ W_sharp 10 7 = 30 ∧
    W_sharp 11 8 = 37 ∧ W_sharp 12 7 = 41 ∧ W_sharp 13 6 = 47 ∧
    W_sharp 15 6 = 60 ∧ W_sharp 16 6 = 67 ∧ W_sharp 17 6 = 75 := by
  decide

/-- Global variance test at (n, k) = (19, 5), D = 24: 2*5*14*e ≤ 19*24^2 iff e ≤ 78. -/
theorem global_variance_19_5 (e : ℕ) (he : e ≤ 78) :
    2 * 5 * (19 - 5) * e ≤ 19 * 24 ^ 2 := by
  omega

/-- Rank-one subtraction on the dominant clique closes h ∈ {12, ..., 19}. -/
def testRankOne (n k h u : ℕ) : Bool :=
  let D := n - k + k * (k - 1) / 2
  let m := max k (n - k)
  (List.range 20).any fun idx =>
    let j := idx + 1
    let lhs_d := 10 * n * D
    let sub_d := j * h * m
    if sub_d > lhs_d then false
    else
      let d := lhs_d - sub_d
      let pos := 200 * n * u + j * j * h * h * (n - 1)
      let neg := 20 * j * n * h * (h - 1)
      decide (k * (n - k) * (pos - neg) ≤ d * d)

theorem phase2_closes_h_ge_12 :
    (List.range 8).all (fun idx =>
      let h := idx + 12
      testRankOne 19 5 h (U_sharp 19 h)) = true := by
  decide

/-! ## Shared AM-GM Helpers -/

lemma am_gm_quad (x y c : ℝ) (hc : 0 < c) :
    2 * x * y ≤ x ^ 2 / c + c * y ^ 2 := by
  have h : 0 ≤ (x - c * y) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have heq : x ^ 2 / c + c * y ^ 2 - 2 * x * y = (x - c * y) ^ 2 / c := by
    field_simp
    ring
  linarith

lemma am_gm_quarter (x y c : ℝ) (hc : 0 < c) :
    x * y ≤ x ^ 2 / (4 * c) + c * y ^ 2 := by
  have h : 0 ≤ (x - 2 * c * y) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have heq : x ^ 2 / (4 * c) + c * y ^ 2 - x * y = (x - 2 * c * y) ^ 2 / (4 * c) := by
    field_simp
    ring
  linarith

/-! ## 2. Dimension-independent closure of h = 11 -/

/-- Subcase h = 11, h2 = 8 (two disjoint cliques of sizes 11 and 8):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 14 and S_5(A_off) ≤ √(5 * 16) = √80 < 10. -/
theorem h11_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 16) :
    14 + s_off ≤ 24 := by
  nlinarith

/-- Subcase h = 11, h2 ≤ 7 (t = 8, e_ext ≤ 23): constant term under (α, β, γ) = (3, 5, 3). -/
lemma h11_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 11) / 3 + (2 * t2 + 10 * t1 / 11) / 5 + (2 * e_ext) / (4 * 3) ≤ 211 / 30 := by
  linarith

lemma h11_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 10 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 10) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 24 := by
  have h1 : 0 ≤ (23 / 40 : ℝ) * (p0 + (15 / 23) * p - 35 / 23) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 23 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (215 / 23 : ℝ) * (1 - p) := by linarith
  have hid :
      24 - (p * 10 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 10) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (23 / 40) * (p0 + (15 / 23) * p - 35 / 23) ^ 2 +
      (3 / 23) * (1 - p) ^ 2 + (215 / 23) * (1 - p) + 367 / 690 := by
    ring
  linarith

lemma h11_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-10) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 10) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 24 := by
  have h1 : 0 ≤ (23 / 40 : ℝ) * (p0 + (15 / 23) * p - 75 / 23) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 23 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (269 / 23 : ℝ) * p := by linarith
  have hid :
      24 - (p * (-10) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 10) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (23 / 40) * (p0 + (15 / 23) * p - 75 / 23) ^ 2 +
      (3 / 23) * p ^ 2 + (269 / 23) * p + 3607 / 690 := by
    ring
  linarith

theorem h11_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 11)
    (hB : B_norm ^ 2 = 2 * t2 + 10 * t1 / 11)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 10)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 10 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 24 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h11_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h11_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h11_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## Shared Spectral & Clique-Block Helpers (n = 19) -/

abbrev I19 := Fin 19

def topFiveTerm (d : I19 → ℝ) (i : I19) : ℝ := if i.val < 5 then d i else 0
noncomputable def S5 (d : I19 → ℝ) : ℝ := ∑ i, topFiveTerm d i

private abbrev V19 := EuclideanSpace ℝ I19
private noncomputable def rawVec (C : Finset I19) : V19 := ∑ i ∈ C, EuclideanSpace.basisFun I19 ℝ i
private noncomputable def unitVec (C : Finset I19) : V19 := ‖rawVec C‖⁻¹ • rawVec C

private theorem rawVec_sq (C : Finset I19) : ‖rawVec C‖ ^ 2 = C.card := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [rawVec, sum_inner, inner_sum, OrthonormalBasis.inner_eq_ite]
  simp

private theorem unitVec_norm {C : Finset I19} (h : 0 < C.card) : ‖unitVec C‖ = 1 := by
  have h' : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C‖ ≠ 0 := by nlinarith [rawVec_sq C]
  simp [unitVec, norm_smul, hn]

private theorem unitVec_orthogonal {C D : Finset I19} (h : Disjoint C D) :
    ⟪unitVec C, unitVec D⟫ = 0 := by
  suffices hh : ⟪rawVec C, rawVec D⟫ = 0 by
    simp [unitVec, real_inner_smul_left, real_inner_smul_right, hh]
  simp only [rawVec, sum_inner, inner_sum, OrthonormalBasis.inner_eq_ite]
  exact Finset.sum_eq_zero (fun i hi => by simp [Finset.disjoint_left.mp h.symm hi])

def CliqueBlock (A : Matrix I19 I19 ℝ) (C : Finset I19) (s : ℝ) : Prop :=
  ∀ i ∈ C, ∀ j ∈ C, A i j = if i = j then 0 else s

private theorem unitVec_ray {A : Matrix I19 I19 ℝ} {C : Finset I19} {s : ℝ}
    (h : 0 < C.card) (block : CliqueBlock A C s) :
    ⟪unitVec C, A.toEuclideanLin (unitVec C)⟫ = (C.card - 1 : ℝ) * s := by
  have entry (i j : I19) :
      ⟪EuclideanSpace.basisFun I19 ℝ i, A.toEuclideanLin (EuclideanSpace.basisFun I19 ℝ j)⟫ = A i j := by
    rw [EuclideanSpace.basisFun_inner, EuclideanSpace.basisFun_apply, Matrix.toLpLin_apply]
    change (A.mulVec (Pi.single j 1)) i = A i j
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  have sumRow (i : I19) (hi : i ∈ C) : ∑ j ∈ C, A i j = (C.card - 1 : ℝ) * s := by
    calc
      _ = ∑ j ∈ C, (s - if i = j then s else 0) := by
        apply Finset.sum_congr rfl; intro j hj
        rw [block i hi j hj]
        split <;> simp_all
      _ = _ := by simp [sum_sub_distrib, hi]; ring
  have rawVal : ⟪rawVec C, A.toEuclideanLin (rawVec C)⟫ = C.card * ((C.card - 1 : ℝ) * s) := by
    simp only [rawVec, map_sum, sum_inner, inner_sum, entry]
    rw [Finset.sum_comm, Finset.sum_congr rfl sumRow]
    simp
  have hc : 0 < (C.card : ℝ) := by exact_mod_cast h
  have hn : ‖rawVec C‖ ≠ 0 := by nlinarith [rawVec_sq C]
  simp only [unitVec, map_smul, real_inner_smul_left, real_inner_smul_right, rawVal]
  field_simp
  rw [rawVec_sq]

private theorem rayleigh_bounds_from_operator {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 19) :
    let d := hA.eigenvalues dimV
    (∀ v : V, ‖v‖ = 1 → d 18 ≤ ⟪v, A v⟫) ∧
    (∀ v : Fin 2 → V, Orthonormal ℝ v → ∑ j, ⟪v j, A (v j)⟫ ≤ d 0 + d 1) := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I19) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have sorted : Antitone d := hA.eigenvalues_antitone dimV
  have ray (v : V) : ∑ i, d i * ⟪v, b i⟫ ^ 2 = ⟪v, A v⟫ := by
    rw [← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hA (b i) v, eig, real_inner_smul_left, real_inner_comm (b i) v]
    ring
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · have term (i : I19) : d 18 * ⟪v, b i⟫ ^ 2 ≤ d i * ⟪v, b i⟫ ^ 2 :=
      mul_le_mul_of_nonneg_right (sorted (by omega)) (sq_nonneg _)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    rw [← mul_sum, b.sum_sq_inner_left, hv, one_pow, mul_one, ray] at bound
    exact bound
  · let w (i : I19) := ∑ j, ⟪v j, b i⟫ ^ 2
    have nonneg (i : I19) : 0 ≤ w i := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have cap : w 0 ≤ 1 := by
      simpa [w, b.orthonormal.1] using hv.sum_inner_products_le (s := univ) (b 0)
    have total : ∑ i, w i = 2 := by
      dsimp [w]
      rw [Finset.sum_comm]
      simp [b.sum_sq_inner_left, hv.1]
    have raySum : ∑ i, d i * w i = ∑ j, ⟪v j, A (v j)⟫ := by
      dsimp [w]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun j _ => ray (v j))
    have term (i : I19) :
        d i * w i ≤ d 1 * w i + if i = 0 then (d 0 - d 1) * w 0 else 0 := by
      by_cases h₀ : i = 0
      · subst i; simp; ring_nf; rfl
      · simp only [h₀, ↓reduceIte, add_zero]
        have h1 : (1 : I19) ≤ i := by
          change 1 ≤ i.val
          have : i.val ≠ 0 := fun h => h₀ (Fin.ext h)
          omega
        exact mul_le_mul_of_nonneg_right (sorted h1) (nonneg i)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => term i)
    simp only [sum_add_distrib, ← mul_sum, total, sum_ite_eq', mem_univ, ite_true] at bound
    have h01 : 0 ≤ d 0 - d 1 := sub_nonneg.mpr (sorted (by omega))
    nlinarith

/-! ## 3. Dimension-independent closure of h = 10 -/

/-- Subcase h = 10, h2 = 9 (two disjoint cliques of sizes 10 and 9):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 14 and S_5(A_off) ≤ √(5 * 18) = √90 < 10. -/
theorem h10_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 18) :
    14 + s_off ≤ 24 := by
  nlinarith

private def h10PosCost (i : I19) : ℕ :=
  if i = 0 ∨ i = 1 then 64 else if i.val < 5 then 9 else 4

/-- Spectral quadratic-center closure for h = 10, h2 = 8, sign (+1, +1):
    e ≤ 45 + 28 + 18 + 2 = 93 => ∑ d_i^2 ≤ 186, d_0 + d_1 ≥ 9 + 7 = 16;
    centers (8^[2], 3^[3], (-2)^[14]) with ∑ c_i^2 = 211 yield
    186 ≥ 10*(d_0 + d_1) + 10*S5(d) - 211 => 10*S5(d) ≤ 237 => S5(d) ≤ 23.7 < 24. -/
theorem h10_h2_eq8_pos_spectral_closure (d : I19 → ℝ) (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 186) (stars : 16 ≤ d 0 + d 1) :
    10 * S5 d ≤ 237 := by
  have point (i : I19) : -4 * d i + 10 * topFiveTerm d i +
      (if i = 0 then 10 * d i else 0) + (if i = 1 then 10 * d i else 0) -
      (h10PosCost i : ℝ) ≤ d i ^ 2 := by
    by_cases h₀ : i = 0
    · subst i
      simpa [topFiveTerm, h10PosCost] using
        (show -4 * d 0 + 10 * d 0 + 10 * d 0 - 64 ≤ d 0 ^ 2 by nlinarith [sq_nonneg (d 0 - 8)])
    by_cases h₁ : i = 1
    · subst i
      simpa [topFiveTerm, h10PosCost] using
        (show -4 * d 1 + 10 * d 1 + 10 * d 1 - 64 ≤ d 1 ^ 2 by nlinarith [sq_nonneg (d 1 - 8)])
    by_cases h₅ : i.val < 5 <;> simp [topFiveTerm, h10PosCost, h₀, h₁, h₅] <;>
      nlinarith [sq_nonneg (d i - 3), sq_nonneg (d i + 2)]
  have cost : ∑ i : I19, (h10PosCost i : ℝ) = 211 := by
    exact_mod_cast (show ∑ i : I19, h10PosCost i = 211 by decide)
  have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
    zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
  unfold S5
  linarith

/-- Full Hermitian matrix closure of h = 10, h2 = 8, sign (+1, +1) (e ≤ 93 => tr(A^2) ≤ 186):
    disjoint unit vectors (1_{C1}/√10, 1_{C2}/√8) give λ_1 + λ_2 ≥ 16, proving
    S_5(A) ≤ 237/10 = 23.7 < 24 in every dimension r ≥ 1. -/
theorem h10_h2_eq8_pos_matrix_closure {A : Matrix I19 I19 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0) (energy : (A * A).trace ≤ 186)
    {C D : Finset I19} (disjoint : Disjoint C D) (ten : C.card = 10) (eight : D.card = 8)
    (cPosBlock : CliqueBlock A C 1) (dPosBlock : CliqueBlock A D 1) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V19 = 19)) ≤ 237 / 10 := by
  classical
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  let hA := Matrix.isSymmetric_toEuclideanLin_iff.mpr symm
  let dimV : Module.finrank ℝ V19 = 19 := finrank_euclideanSpace_fin
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I19) : A.toEuclideanLin (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have traceZero : ∑ i, d i = 0 := by
    have ht : LinearMap.trace ℝ V19 A.toEuclideanLin = 0 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
      simp [Matrix.trace, diagonal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using ht
  have traceSq : ∑ i, d i ^ 2 ≤ 186 := by
    have ht : LinearMap.trace ℝ V19 (A.toEuclideanLin.comp A.toEuclideanLin) ≤ 186 := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
      exact energy
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at ht
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using ht
  have ⟨_, hray2⟩ := rayleigh_bounds_from_operator hA dimV
  have hv : Orthonormal ℝ ![unitVec C, unitVec D] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [unitVec_orthogonal disjoint, unitVec_orthogonal disjoint.symm,
        unitVec_norm cPos, unitVec_norm dPos]
  have hS2 : 16 ≤ d 0 + d 1 := by
    have hb := hray2 ![unitVec C, unitVec D] hv
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      unitVec_ray cPos cPosBlock, unitVec_ray dPos dPosBlock, ten, eight, mul_one] at hb
    norm_num at hb
    exact hb
  have hspec := h10_h2_eq8_pos_spectral_closure d traceZero traceSq hS2
  change S5 d ≤ 237 / 10
  linarith

/-- For the remaining 3 sign combinations (+1, -1), (-1, +1), (-1, -1) of h = 10, h2 = 8,
    the top-5 eigenvalue sum of A_{C1} ⊕ A_{C2} ⊕ 0 is 13, 11, or 5 (all ≤ 13). -/
theorem h10_h2_eq8_other_signs_top5 :
    (9 + 1 + 1 + 1 + 1 : ℕ) ≤ 13 ∧
    (7 + 1 + 1 + 1 + 1 : ℕ) ≤ 13 ∧
    (1 + 1 + 1 + 1 + 1 : ℕ) ≤ 13 := by
  decide

/-- Subcase h = 10, h2 = 8, signs (+1, -1), (-1, +1), (-1, -1) ONLY
    (where S_5(A_{C1} ⊕ A_{C2} ⊕ 0) ∈ {13, 11, 5} ≤ 13; sign (+1, +1) is closed above
    by `h10_h2_eq8_pos_matrix_closure`):
    3-term Ky Fan gives S_5(A) ≤ 13 + √90 + √2 < 24 (since 720 < 841 = 29^2). -/
theorem h10_h2_eq8_kyfan (s_bip s_star : ℝ)
    (hbip0 : 0 ≤ s_bip) (hstar0 : 0 ≤ s_star)
    (hbip : s_bip ^ 2 ≤ 90) (hstar : s_star ^ 2 ≤ 2) :
    13 + s_bip + s_star ≤ 24 := by
  have hprod : (s_bip * s_star) ^ 2 ≤ 180 := by
    have : (s_bip * s_star) ^ 2 = s_bip ^ 2 * s_star ^ 2 := by ring
    nlinarith
  have h2 : 2 * s_bip * s_star ≤ 29 := by nlinarith
  have hsq : (s_bip + s_star) ^ 2 ≤ 121 := by nlinarith
  nlinarith

/-- Subcase h = 10, h2 ≤ 7 (t = 9, e_ext ≤ 26): constant term under (α, β, γ) = (3, 6, 3). -/
lemma h10_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26) :
    (t1 / 10) / 3 + (2 * t2 + 9 * t1 / 10) / 6 + (2 * e_ext) / (4 * 3) ≤ 22 / 3 := by
  linarith

lemma h10_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 9 - p0 + 22 / 3 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 24 := by
  have h1 : 0 ≤ (14 / 15 : ℝ) * (p0 + (5 / 14) * p - 5 / 4) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 14 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (113 / 14 : ℝ) * (1 - p) := by linarith
  have hid :
      24 - (p * 9 - p0 + 22 / 3 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (14 / 15) * (p0 + (5 / 14) * p - 5 / 4) ^ 2 +
      (3 / 14) * (1 - p) ^ 2 + (113 / 14) * (1 - p) + 43 / 168 := by
    ring
  linarith

lemma h10_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-9) + p0 + 22 / 3 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 24 := by
  have h1 : 0 ≤ (14 / 15 : ℝ) * (p0 + (5 / 14) * p - 65 / 28) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 14 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (143 / 14 : ℝ) * p := by linarith
  have hid :
      24 - (p * (-9) + p0 + 22 / 3 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (14 / 15) * (p0 + (5 / 14) * p - 65 / 28) ^ 2 +
      (3 / 14) * p ^ 2 + (143 / 14) * p + 835 / 168 := by
    ring
  linarith

theorem h10_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26)
    (hw : w_norm ^ 2 = t1 / 10)
    (hB : B_norm ^ 2 = 2 * t2 + 9 * t1 / 10)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 9 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 9 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 24 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h10_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h10_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h10_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 4. Dimension-independent closure of h = 9 -/

private def starCost (i : I19) : ℕ :=
  if i = 0 ∨ i = 1 then 49 else if i.val < 5 then 9 else 4

private def topCost (i : I19) : ℕ :=
  if i = 18 then 49 else if i.val < 5 then 25 else 1

/-- Spectral quadratic-center closure for h = 9, h2 ∈ {8, 9} (e ≤ 89 => ∑ d_i^2 ≤ 178):
    - Two positive cliques (stars): d_0 + d_1 ≥ 15, centers (7^[2], 3^[3], (-2)^[14]) => 10*S5 ≤ 239.
    - At least one negative clique (top): d_18 ≤ -7, centers (5^[5], (-1)^[13], (-7)^[1]) => 12*S5 ≤ 281. -/
theorem h9_two_cliques_spectral_closure (d : I19 → ℝ) (traceZero : ∑ i, d i = 0)
    (energy : ∑ i, d i ^ 2 ≤ 178) (cliques : 15 ≤ d 0 + d 1 ∨ d 18 ≤ -7) :
    10 * S5 d ≤ 239 := by
  rcases cliques with stars | top
  · have point (i : I19) : -4 * d i + 10 * topFiveTerm d i +
        (if i = 0 then 8 * d i else 0) + (if i = 1 then 8 * d i else 0) -
        (starCost i : ℝ) ≤ d i ^ 2 := by
      by_cases h₀ : i = 0
      · subst i
        simpa [topFiveTerm, starCost] using
          (show -4 * d 0 + 10 * d 0 + 8 * d 0 - 49 ≤ d 0 ^ 2 by nlinarith [sq_nonneg (d 0 - 7)])
      by_cases h₁ : i = 1
      · subst i
        simpa [topFiveTerm, starCost] using
          (show -4 * d 1 + 10 * d 1 + 8 * d 1 - 49 ≤ d 1 ^ 2 by nlinarith [sq_nonneg (d 1 - 7)])
      by_cases h₅ : i.val < 5 <;> simp [topFiveTerm, starCost, h₀, h₁, h₅] <;>
        nlinarith [sq_nonneg (d i - 3), sq_nonneg (d i + 2)]
    have cost : ∑ i : I19, (starCost i : ℝ) = 181 := by
      exact_mod_cast (show ∑ i : I19, starCost i = 181 by decide)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
      zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
    unfold S5
    linarith
  · have point (i : I19) : -2 * d i + 12 * topFiveTerm d i -
        (if i = 18 then 12 * d i else 0) - (topCost i : ℝ) ≤ d i ^ 2 := by
      by_cases h : i = 18
      · subst i
        simp [topFiveTerm, topCost]
        nlinarith [sq_nonneg (d 18 + 7)]
      by_cases h₅ : i.val < 5 <;> simp [topFiveTerm, topCost, h, h₅] <;>
        nlinarith [sq_nonneg (d i - 5), sq_nonneg (d i + 1)]
    have cost : ∑ i : I19, (topCost i : ℝ) = 187 := by
      exact_mod_cast (show ∑ i : I19, topCost i = 187 by decide)
    have bound := Finset.sum_le_sum (s := univ) (fun i _ => point i)
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, traceZero, mul_zero,
      zero_add, sum_ite_eq', mem_univ, ite_true, cost] at bound
    unfold S5
    linarith

private theorem h9_operator_closure {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {A : V →ₗ[ℝ] V} (hA : A.IsSymmetric)
    (dimV : Module.finrank ℝ V = 19)
    (traceZero : LinearMap.trace ℝ V A = 0)
    (energy : LinearMap.trace ℝ V (A.comp A) ≤ 178)
    (cliques : (∃ v : Fin 2 → V, Orthonormal ℝ v ∧ 15 ≤ ∑ j, ⟪v j, A (v j)⟫) ∨
      (∃ v : V, ‖v‖ = 1 ∧ ⟪v, A v⟫ ≤ -7)) :
    S5 (hA.eigenvalues dimV) ≤ 239 / 10 := by
  classical
  let b := hA.eigenvectorBasis dimV
  let d := hA.eigenvalues dimV
  have eig (i : I19) : A (b i) = d i • b i := hA.apply_eigenvectorBasis dimV i
  have moments₁ : ∑ i, d i = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at traceZero
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig] using traceZero
  have moments₂ : ∑ i, d i ^ 2 ≤ 178 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis] at energy
    simpa [Matrix.trace, LinearMap.toMatrix_apply, eig, pow_two] using energy
  have ⟨hray1, hray2⟩ := rayleigh_bounds_from_operator hA dimV
  have consequence : 15 ≤ d 0 + d 1 ∨ d 18 ≤ -7 := by
    rcases cliques with ⟨v, hv, val⟩ | ⟨v, hv, val⟩
    · left; exact val.trans (hray2 v hv)
    · right; exact (hray1 v hv).trans val
  have := h9_two_cliques_spectral_closure d moments₁ moments₂ consequence
  change S5 d ≤ 239 / 10
  linarith

/-- Full Hermitian matrix closure of h = 9, h2 ∈ {8, 9} (any 9-clique contains an 8-clique).
    Proves S_5(A) ≤ 239/10 < 24 in every dimension r ≥ 1. -/
theorem h9_two_cliques_matrix_closure {A : Matrix I19 I19 ℝ} (symm : A.IsHermitian)
    (diagonal : ∀ i, A i i = 0) (energy : (A * A).trace ≤ 178)
    {C D : Finset I19} (disjoint : Disjoint C D) (nine : C.card = 9) (eight : D.card = 8)
    (cSign : CliqueBlock A C 1 ∨ CliqueBlock A C (-1))
    (dSign : CliqueBlock A D 1 ∨ CliqueBlock A D (-1)) :
    S5 (Matrix.isSymmetric_toEuclideanLin_iff.mpr symm |>.eigenvalues
      (finrank_euclideanSpace_fin : Module.finrank ℝ V19 = 19)) ≤ 239 / 10 := by
  have cPos : 0 < C.card := by omega
  have dPos : 0 < D.card := by omega
  apply h9_operator_closure
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
    simp [Matrix.trace, diagonal]
  · rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul, Matrix.trace_toLin_eq]
    exact energy
  · rcases cSign with c | c
    · rcases dSign with d | d
      · left
        refine ⟨![unitVec C, unitVec D], ?_, ?_⟩
        · rw [orthonormal_iff_ite]
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [unitVec_orthogonal disjoint, unitVec_orthogonal disjoint.symm,
              unitVec_norm cPos, unitVec_norm dPos]
        · simp [Fin.sum_univ_two, unitVec_ray cPos c, unitVec_ray dPos d, nine, eight]
          norm_num
      · right
        refine ⟨unitVec D, unitVec_norm dPos, ?_⟩
        rw [unitVec_ray dPos d, eight]
        norm_num
    · right
      refine ⟨unitVec C, unitVec_norm cPos, ?_⟩
      rw [unitVec_ray cPos c, nine]
      norm_num

/-- Subcase h = 9, h2 ≤ 7, t1 ≥ 1 (t = 10, t1 + t2 ≤ 10, e_ext ≤ 30):
    constant term under (α, β, γ) = (3, 6, 3). -/
lemma h9_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 9) / 3 + (2 * t2 + 8 * t1 / 9) / 6 + (2 * e_ext) / (4 * 3) ≤ 221 / 27 := by
  linarith

lemma h9_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 8 - p0 + 221 / 27 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 24 := by
  have h1 : 0 ≤ (9 / 10 : ℝ) * (p0 + (1 / 3) * p - 10 / 9) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (104 / 15 : ℝ) * (1 - p) := by linarith
  have hid :
      24 - (p * 8 - p0 + 221 / 27 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (9 / 10) * (p0 + (1 / 3) * p - 10 / 9) ^ 2 +
      (1 / 5) * (1 - p) ^ 2 + (104 / 15) * (1 - p) + 19 / 270 := by
    ring
  linarith

lemma h9_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    p * (-8) + p0 + 221 / 27 + 3 * (p0 - p0 ^ 2 / 5) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 24 := by
  have h1 : 0 ≤ (9 / 10 : ℝ) * (p0 + (1 / 3) * p - 20 / 9) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (28 / 3 : ℝ) * p := by linarith
  have hid :
      24 - (p * (-8) + p0 + 221 / 27 + 3 * (p0 - p0 ^ 2 / 5) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (9 / 10) * (p0 + (1 / 3) * p - 20 / 9) ^ 2 +
      (1 / 5) * p ^ 2 + (28 / 3) * p + 209 / 54 := by
    ring
  linarith

/-- Rank-5 P_0 tightening with integer AM-GM (α, β, γ) = (3, 6, 3) closes h = 9, h2 ≤ 7, t1 ≥ 1. -/
theorem h9_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 9)
    (hB : B_norm ^ 2 = 2 * t2 + 8 * t1 / 9)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 5)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 8 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 24 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h9_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h9_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h9_t1_ge1_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-- Subcase h = 9, h2 ≤ 7, t1 = 0, σ = +1, p = 1: exact eigenvector with eigenvalue +8,
    rank-4 P_0, (β, γ) = (6, 3) gives exact perfect square (21/20)*(p0 - 2/3)^2 ≥ 0. -/
theorem h9_t1_eq0_pos_exact_square (p0 : ℝ) :
    24 - (8 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h9_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    8 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 24 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h9_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Remaining 3 eigenvector branches for h = 9, h2 ≤ 7, t1 = 0 (e ≤ 86 => T'_cent ≤ 940/9):
    - σ = +1, excluding u: (-20/9) + √(65*470/81) ≤ 24 <=> 65*470 ≤ 236^2.
    - σ = -1, excluding u: (+20/9) + √(65*470/81) ≤ 24 <=> 65*470 ≤ 196^2.
    - σ = -1, including u: (-8 + 16/9) + √(56*470/81) ≤ 24 <=> 56*470 ≤ 272^2. -/
theorem h9_t1_eq0_other_branches_closed :
    65 * 470 ≤ 236 ^ 2 ∧ 65 * 470 ≤ 196 ^ 2 ∧ 56 * 470 ≤ 272 ^ 2 := by
  decide

/-! ## 5. Two-Stage Spectral Bootstrap & Tight Star-Clique Row-Partition Closure (h = 6, 7, 8) -/

/-- Stage 1 Spectral Negative-7-Clique Exclusion at (m, k) = (19, 5), D = 24, e ≤ 87:
    Budget < 2*87 - 5472/35 = 618/35 < 900/49 = (-6 + 12/7)^2, so no eigenvalue λ_j ≤ -6. -/
theorem spectral_no_neg_7clique_m19
    (lam : Fin 19 → ℝ) (e : ℝ) (he : e ≤ 87)
    (htr : (∑ i : Fin 19, lam i) = 0)
    (htr2 : (∑ i : Fin 19, (lam i) ^ 2) = 2 * e)
    (hS : 24 < ∑ i : Fin 5, lam (Fin.castAdd 14 i))
    (j : Fin 14) :
    -6 < lam (Fin.natAdd 5 j) := by
  let top : ℝ := ∑ i : Fin 5, lam (Fin.castAdd 14 i)
  let bot : ℝ := ∑ i : Fin 14, lam (Fin.natAdd 5 i)
  have hsplit1 : (∑ i : Fin 19, lam i) = top + bot := by
    simpa [top, bot] using Fin.sum_univ_add (a := 5) (b := 14) lam
  have hsplit2 :
      (∑ i : Fin 19, (lam i) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i)) ^ 2) +
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i)) ^ 2) := by
    simpa using Fin.sum_univ_add (a := 5) (b := 14) (fun i => (lam i) ^ 2)
  have hbot : bot = -top := by linarith
  have hsq_top :
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i) - 24 / 5) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i)) ^ 2) - 2 * (24 / 5) * top + 5 * (24 / 5) ^ 2 := by
    simp only [top, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have hsq_bot :
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2) =
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i)) ^ 2) + 2 * (12 / 7) * bot + 14 * (12 / 7) ^ 2 := by
    simp only [bot, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have htop_nn : 0 ≤ ∑ i : Fin 5, (lam (Fin.castAdd 14 i) - 24 / 5) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbot_ge : (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 ≤
      ∑ i : Fin 14, (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 14 => (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hbudget : (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 < 618 / 35 := by
    nlinarith [hsplit2, htr2, he, hbot, hS, hsq_top, hsq_bot, htop_nn, hbot_ge]
  by_contra hle
  have hle' : lam (Fin.natAdd 5 j) ≤ -6 := not_lt.mp hle
  have hcost : (900 / 49 : ℝ) ≤ (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 := by
    nlinarith
  linarith

/-- Stage 2 Spectral Negative-6-Clique Exclusion at (m, k) = (19, 5), D = 24, e ≤ 83:
    Budget < 2*83 - 5472/35 = 338/35 < 529/49 = (-5 + 12/7)^2, so no eigenvalue λ_j ≤ -5. -/
theorem spectral_no_neg_6clique_m19
    (lam : Fin 19 → ℝ) (e : ℝ) (he : e ≤ 83)
    (htr : (∑ i : Fin 19, lam i) = 0)
    (htr2 : (∑ i : Fin 19, (lam i) ^ 2) = 2 * e)
    (hS : 24 < ∑ i : Fin 5, lam (Fin.castAdd 14 i))
    (j : Fin 14) :
    -5 < lam (Fin.natAdd 5 j) := by
  let top : ℝ := ∑ i : Fin 5, lam (Fin.castAdd 14 i)
  let bot : ℝ := ∑ i : Fin 14, lam (Fin.natAdd 5 i)
  have hsplit1 : (∑ i : Fin 19, lam i) = top + bot := by
    simpa [top, bot] using Fin.sum_univ_add (a := 5) (b := 14) lam
  have hsplit2 :
      (∑ i : Fin 19, (lam i) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i)) ^ 2) +
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i)) ^ 2) := by
    simpa using Fin.sum_univ_add (a := 5) (b := 14) (fun i => (lam i) ^ 2)
  have hbot : bot = -top := by linarith
  have hsq_top :
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i) - 24 / 5) ^ 2) =
      (∑ i : Fin 5, (lam (Fin.castAdd 14 i)) ^ 2) - 2 * (24 / 5) * top + 5 * (24 / 5) ^ 2 := by
    simp only [top, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have hsq_bot :
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2) =
      (∑ i : Fin 14, (lam (Fin.natAdd 5 i)) ^ 2) + 2 * (12 / 7) * bot + 14 * (12 / 7) ^ 2 := by
    simp only [bot, Fin.sum_univ_succ, Fin.sum_univ_zero]
    ring
  have htop_nn : 0 ≤ ∑ i : Fin 5, (lam (Fin.castAdd 14 i) - 24 / 5) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hbot_ge : (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 ≤
      ∑ i : Fin 14, (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin 14 => (lam (Fin.natAdd 5 i) + 12 / 7) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hbudget : (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 < 338 / 35 := by
    nlinarith [hsplit2, htr2, he, hbot, hS, hsq_top, hsq_bot, htop_nn, hbot_ge]
  by_contra hle
  have hle' : lam (Fin.natAdd 5 j) ≤ -5 := not_lt.mp hle
  have hcost : (529 / 49 : ℝ) ≤ (lam (Fin.natAdd 5 j) + 12 / 7) ^ 2 := by
    nlinarith
  linarith

/-- Repeated-pair edge bounds:
    - Stage 1 (no neg-7-clique, p + j ≤ 6, j ≤ 2): 2*(p*j + C(p,2)) ≤ 7*p.
    - Stage 2 (no neg-6-clique, p + j ≤ 5, j ≤ 2): p*j + C(p,2) ≤ 3*p. -/
theorem repeated_pair_edge_bounds (p j : ℕ) (hj : j ≤ 2) :
    (p + j ≤ 6 → 2 * (p * j + p * (p - 1) / 2) ≤ 7 * p) ∧
    (p + j ≤ 5 → p * j + p * (p - 1) / 2 ≤ 3 * p) := by
  constructor
  · intro hpj
    have hp : p ≤ 6 := by omega
    interval_cases j <;> interval_cases p <;> omega
  · intro hpj
    have hp : p ≤ 5 := by omega
    interval_cases j <;> interval_cases p <;> omega

def partitionsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _, 0, _ => [[]]
  | _, _, 0 => []
  | fuel + 1, total + 1, maxPart + 1 =>
    let useMax :=
      if maxPart + 1 ≤ total + 1 then
        (partitionsFuel fuel (total + 1 - (maxPart + 1)) (maxPart + 1)).map
          (fun rest => (maxPart + 1) :: rest)
      else []
    useMax ++ partitionsFuel fuel (total + 1) maxPart

def partitions (total maxPart : ℕ) : List (List ℕ) :=
  partitionsFuel (total + maxPart + 1) total maxPart

/-- Tight star-clique row-partition upper bound at m = 19:
    - Internal row edges bounded by W_sharp(s_i, min(s_i, h)) (induced subfamily of clique number ≤ h).
    - Cross-row + star contacts bounded by min(pairCap, 2*a + ∑ (i-1)*s_i), where
      pairCap = (7*a)/2 (Stage 1) or 3*a (Stage 2).
    - Deep-to-row edges: at least u = 6 - ℓ facets in Z miss a core element outside X_R
      and thus meet at most 1 row (≤ min(3, s_1) edges); the remaining z - u facets meet
      at most 2 rows (≤ min(3, s_1) + min(3, s_2) edges). -/
def rowUpperBoundM19 (stage : ℕ) (h z : ℕ) (rows : List ℕ) : ℕ :=
  let a := rows.foldl (· + ·) 0
  let ell := rows.length
  let cliqueEdges := h * (h - 1) / 2
  let internalRowEdges := rows.foldl (fun acc s => acc + W_sharp s (min s h)) 0
  let matchingBound := (rows.zipIdx).foldl (fun acc p => acc + p.2 * p.1) 0
  let pairCap := if stage == 1 then (7 * a) / 2 else 3 * a
  let contactsAndMatches := min pairCap (2 * a + matchingBound)
  let s1 := rows.getD 0 0
  let s2 := rows.getD 1 0
  let u := 6 - ell
  let deepToRows := z * min 3 s1 + (z - u) * min 3 s2
  cliqueEdges + internalRowEdges + contactsAndMatches + deepToRows + z * (z - 1) / 2

def checkRowPartitionsM19 (stage h z cap : ℕ) : Bool :=
  let a := 19 - h - z
  (partitions a a).all fun rows =>
    if rows.length + z ≥ 6 then decide (rowUpperBoundM19 stage h z rows ≤ cap) else true

/-- Sanity check on partition counts p(7..13) without fuel exhaustion. -/
theorem partitions_counts_verified :
    (partitions 7 7).length = 15 ∧
    (partitions 8 8).length = 22 ∧
    (partitions 9 9).length = 30 ∧
    (partitions 10 10).length = 42 ∧
    (partitions 11 11).length = 56 ∧
    (partitions 12 12).length = 77 ∧
    (partitions 13 13).length = 101 := by
  decide

/-- Cutoffs on z from exterior cap W_sharp(19 - h, h):
    - Stage 1 (target e ≤ 83): z ≥ 2 already gives e ≤ 83 for h = 7 (21 + 2*(12-z) + 41 ≤ 82)
      and h = 8 (28 + 2*(11-z) + 37 ≤ 83).
    - Stage 2 (target e ≤ 78): z ≥ 5 for h = 6, z ≥ 4 for h = 7, z ≥ 5 for h = 8. -/
theorem z_cutoffs_m19 (z : ℕ) :
    (2 ≤ z → 21 + 2 * (12 - z) + 41 ≤ 83) ∧
    (2 ≤ z → 28 + 2 * (11 - z) + 37 ≤ 83) ∧
    (5 ≤ z → 15 + 2 * (13 - z) + 47 ≤ 78) ∧
    (4 ≤ z → 21 + 2 * (12 - z) + 41 ≤ 78) ∧
    (5 ≤ z → 28 + 2 * (11 - z) + 37 ≤ 78) := by
  omega

/-- Stage 1 Combinatorial Closure of h = 6 (direct, without link-inheritance hypotheses):
    Since ω(F) = ω(F^c) = 6, there is no negative 7-clique in F or F^c (and core size
    r ≥ 6 in F, r^c = c - 1 ≥ 8 ≥ 6 in F^c). Thus Stage 1 holds purely combinatorially
    and directly closes h = 6 with e ≤ 78 for all z ∈ {0..4} (and z ≥ 5 via `z_cutoffs_m19`). -/
theorem stage1_combinatorial_closure_h6 :
    checkRowPartitionsM19 1 6 0 77 = true ∧
    checkRowPartitionsM19 1 6 1 76 = true ∧
    checkRowPartitionsM19 1 6 2 76 = true ∧
    checkRowPartitionsM19 1 6 3 77 = true ∧
    checkRowPartitionsM19 1 6 4 78 = true := by
  decide

/-- Stage 1 Bootstrap: for h ∈ {7, 8} (e ≤ 86 ≤ 87 => no neg-7-clique), every admissible
    partition for z ∈ {0, 1} has e ≤ 81 ≤ 83 (h = 7) and e ≤ 80 ≤ 83 (h = 8), bootstrapping
    directly into Stage 2 (no neg-6-clique). -/
theorem stage1_bootstrap_h7_h8 :
    checkRowPartitionsM19 1 7 0 81 = true ∧
    checkRowPartitionsM19 1 7 1 77 = true ∧
    checkRowPartitionsM19 1 8 0 80 = true ∧
    checkRowPartitionsM19 1 8 1 77 = true := by
  decide

/-- Stage 2 Closure: under no neg-6-clique (e ≤ 83), every admissible partition closes
    h = 6 (e ≤ 75), h = 7 (e ≤ 78), and h = 8 (e ≤ 76) — all ≤ 78 (closed by variance). -/
theorem stage2_closure_h6_h7_h8 :
    checkRowPartitionsM19 2 6 0 74 = true ∧
    checkRowPartitionsM19 2 6 1 72 = true ∧
    checkRowPartitionsM19 2 6 2 73 = true ∧
    checkRowPartitionsM19 2 6 3 74 = true ∧
    checkRowPartitionsM19 2 6 4 75 = true ∧
    checkRowPartitionsM19 2 7 0 78 = true ∧
    checkRowPartitionsM19 2 7 1 77 = true ∧
    checkRowPartitionsM19 2 7 2 75 = true ∧
    checkRowPartitionsM19 2 7 3 75 = true ∧
    checkRowPartitionsM19 2 8 0 76 = true ∧
    checkRowPartitionsM19 2 8 1 76 = true ∧
    checkRowPartitionsM19 2 8 2 74 = true ∧
    checkRowPartitionsM19 2 8 3 74 = true ∧
    checkRowPartitionsM19 2 8 4 76 = true := by
  decide

/-! ## 6. Coordinate-Cut Strong Induction for h ∈ {4, 5} (e ≤ 77 ≤ 78, direct without link-inheritance) -/

/-- Inductive edge cap C(n) for every nonempty n-facet subfamily H ⊆ F (connected cone-free
    m = 19, r ≥ 6, c ≥ 9 => |V| ≥ 16, h ≤ 5):
    C(n) = W_sharp(n, min(n, 5)) for n ≤ 14, and
    C(15) = 58, C(16) = 63, C(17) = 68, C(18) = 72, C(19) = 77. -/
def capH5 (n : ℕ) : ℕ :=
  if n ≤ 14 then W_sharp n (min n 5)
  else if n == 15 then 58
  else if n == 16 then 63
  else if n == 17 then 68
  else if n == 18 then 72
  else if n == 19 then 77
  else 0

def CutBoundsH5 (n cutoff inside : ℕ) : Prop :=
  ∀ d : Fin (n / 2 + 1), 0 < d.val →
    (d.val ≤ cutoff → capH5 d.val + capH5 (n - d.val) + 4 * d.val ≤ capH5 n) ∧
    (cutoff < d.val → capH5 d.val + capH5 (n - d.val) ≤ inside)

instance (n cutoff inside : ℕ) : Decidable (CutBoundsH5 n cutoff inside) := by
  unfold CutBoundsH5
  infer_instance

/-- Finite verification of all 5 coordinate-cut induction steps (n = 15..19):
    For any nonempty n-facet subfamily H ⊆ F (connected or disconnected),
    q(H) = |⋃ H| - |⋂ H| ≥ |V| - 2*(19 - n) ≥ 2*n - 22 varying coordinates;
    each crossing cut has b_x ≤ 4*min(a, n - a) and ∑ b_x = 2*e(H). -/
theorem coord_cut_bounds_m19 :
    CutBoundsH5 15 2 44 ∧
    CutBoundsH5 16 2 50 ∧
    CutBoundsH5 17 2 57 ∧
    CutBoundsH5 18 2 61 ∧
    CutBoundsH5 19 2 66 := by
  decide

/-- Double-counting contradiction when every varying coordinate has min(|H_x|, |H_{\bar x}|) > cutoff:
    q_0 * (e - inside) ≤ 2 * e forces e ≤ C(n) for n = 15..19, yielding e(F) ≤ 77 ≤ 78. -/
theorem coord_cut_finish_m19 (e : ℕ) :
    (8 * (e - 44) ≤ 2 * e → e ≤ 58) ∧
    (10 * (e - 50) ≤ 2 * e → e ≤ 63) ∧
    (12 * (e - 57) ≤ 2 * e → e ≤ 68) ∧
    (14 * (e - 61) ≤ 2 * e → e ≤ 72) ∧
    (16 * (e - 66) ≤ 2 * e → e ≤ 77) := by
  omega

/-! ## 7. Dimension-Independent Third-Moment Spectral Closure for h ∈ {4, 5}, e ≤ 79 -/

private theorem expand2 {n : ℕ} (f : Fin n → ℝ) (a : ℝ) :
    (∑ i, (f i - a) ^ 2) = (∑ i, (f i) ^ 2) - 2 * a * (∑ i, f i) + n * a ^ 2 := by
  simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem dev_near {n : ℕ} (f : Fin n → ℝ) (a : ℝ) (i : Fin n)
    (small : (∑ j, (f j - a) ^ 2) < 4) : -2 ≤ f i - a := by
  have h := Finset.single_le_sum (f := fun j => (f j - a) ^ 2)
    (fun j _ => sq_nonneg (f j - a)) (Finset.mem_univ i)
  nlinarith [sq_nonneg (f i - a + 2)]

private theorem cube_lower_bound {n : ℕ} (f : Fin n → ℝ) (a : ℝ)
    (ha : -2 ≤ a) (small : (∑ i, (f i - a) ^ 2) < 4) :
    n * a ^ 3 + 3 * a ^ 2 * ((∑ i, f i) - n * a) - 8 * (∑ i, (f i - a) ^ 2) ≤ ∑ i, (f i) ^ 3 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    show a ^ 3 + 3 * a ^ 2 * (f i - a) - 8 * (f i - a) ^ 2 ≤ (f i) ^ 3 by
      have hi := dev_near f a i small
      nlinarith only [mul_nonneg (sq_nonneg (f i - a)) (show 0 ≤ (f i - a) + 3 * a + 8 by linarith)])
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

/-- Exact ridge-star positive-triangle bound for h ≤ 5 at e = 79:
    r2 + 3*r3 + 6*r4 + 10*r5 = 79 => T_+ = r3 + 4*r4 + 10*r5 ≤ 75 (so tr(A^3) ≤ 450). -/
theorem h45_positive_triangle_cap (r₂ r₃ r₄ r₅ : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = 79) :
    r₃ + 4 * r₄ + 10 * r₅ ≤ 75 := by
  omega

private theorem h45_third_moment_scalar (top : Fin 5 → ℝ) (bot : Fin 14 → ℝ)
    (r₂ r₃ r₄ r₅ negTri : ℕ)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = 79)
    (trace₁ : (∑ i, top i) + (∑ i, bot i) = 0)
    (trace₂ : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 158)
    (trace₃ : (∑ i, (top i) ^ 3) + (∑ i, (bot i) ^ 3) =
      6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i, top i) ≤ 24 := by
  by_contra! hi
  let a : ℝ := 24 / 5
  let b : ℝ := -(12 / 7)
  have ea := expand2 top a
  have eb := expand2 bot b
  have qa : 0 ≤ ∑ i, (top i - a) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i - b) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  dsimp [a, b] at ea eb qa qb
  have budget : (∑ i, (top i - a) ^ 2) + (∑ i, (bot i - b) ^ 2) < 58 / 35 := by
    dsimp [a, b]
    norm_num at ea eb ⊢
    linarith
  have ca := cube_lower_bound top a (by norm_num [a]) (by dsimp [a, b] at *; linarith)
  have cb := cube_lower_bound bot b (by norm_num [b]) (by dsimp [a, b] at *; linarith)
  have tri : ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) : ℝ) ≤ 75 := by
    exact_mod_cast h45_positive_triangle_cap r₂ r₃ r₄ r₅ edges
  have hn : (0 : ℝ) ≤ negTri := Nat.cast_nonneg _
  dsimp [a, b] at ca cb budget
  norm_num at ca cb budget
  linarith

private theorem matrix_moment {A : Matrix I19 I19 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    (A ^ k).trace = ∑ i : I19, (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 19).symm i)) ^ k := by
  let e : Fin (Fintype.card I19) ≃ I19 := Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    _ = ∑ i, (hA.eigenvalues i) ^ k := by
      conv_lhs => rw [hA.spectral_theorem, ← map_pow]
      rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
      simp [Matrix.diagonal_pow, Matrix.trace_diagonal]
    _ = ∑ i, (hA.eigenvalues₀ i) ^ k := e.symm.sum_comp (fun i => (hA.eigenvalues₀ i) ^ k)
    _ = _ := ((finCongr (Fintype.card_fin 19).symm).sum_comp
      (fun i => (hA.eigenvalues₀ i) ^ k)).symm

private theorem split_matrix_moment {A : Matrix I19 I19 ℝ} (hA : A.IsHermitian) (k : ℕ) :
    let f (i : I19) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 19).symm i)
    (A ^ k).trace = (∑ i : Fin 5, (f (i.castAdd 14)) ^ k) + ∑ i : Fin 14, (f (i.natAdd 5)) ^ k :=
  (matrix_moment hA k).trans (Fin.sum_univ_add (fun i : Fin (5 + 14) =>
    (hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 19).symm i)) ^ k))

/-- Full Hermitian matrix closure of h ∈ {4, 5} for all e ≤ 79 (in every dimension r ≥ 1):
    - e ≤ 78: closed by global variance.
    - e = 79: closed by third-moment spectral bound (tr(A^3) ≤ 450 vs > 574736/1225). -/
theorem h45_third_moment_matrix_le79 {A : Matrix I19 I19 ℝ} (hA : A.IsHermitian)
    (e r₂ r₃ r₄ r₅ negTri : ℕ) (cap : e ≤ 79)
    (edges : r₂ + 3 * r₃ + 6 * r₄ + 10 * r₅ = e)
    (tr₁ : A.trace = 0) (tr₂ : (A ^ 2).trace = 2 * e)
    (tr₃ : (A ^ 3).trace = 6 * ((r₃ + 4 * r₄ + 10 * r₅ : ℕ) - (negTri : ℝ))) :
    (∑ i : Fin 5, hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 19).symm (i.castAdd 14))) ≤ 24 := by
  let f (i : I19) := hA.eigenvalues₀ (Fin.cast (Fintype.card_fin 19).symm i)
  rcases eq_or_lt_of_le cap with he | he
  · rw [he] at edges tr₂
    apply h45_third_moment_scalar (fun i => f (i.castAdd 14)) (fun i => f (i.natAdd 5))
      r₂ r₃ r₄ r₅ negTri edges
    · simpa [f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
    · have htr2' : (A ^ 2).trace = 158 := by norm_num at tr₂ ⊢; exact tr₂
      exact (split_matrix_moment hA 2).symm.trans htr2'
    · exact (split_matrix_moment hA 3).symm.trans tr₃
  let top (i : Fin 5) := f (i.castAdd 14)
  let bot (i : Fin 14) := f (i.natAdd 5)
  change (∑ i, top i) ≤ 24
  have one : (∑ i, top i) + (∑ i, bot i) = 0 := by
    simpa [top, bot, f] using (split_matrix_moment hA 1).symm.trans (by simpa using tr₁)
  have two : (∑ i, (top i) ^ 2) + (∑ i, (bot i) ^ 2) = 2 * e :=
    (split_matrix_moment hA 2).symm.trans tr₂
  have ea := expand2 top (24 / 5)
  have eb := expand2 bot (-(12 / 7))
  have qa : 0 ≤ ∑ i, (top i - 24 / 5) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have qb : 0 ≤ ∑ i, (bot i + 12 / 7) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he' : (e : ℝ) ≤ 78 := by exact_mod_cast (show e ≤ 78 by omega)
  norm_num at ea eb
  linarith

end AlanLewM19K5

#print axioms AlanLewM19K5.U_sharp_19_values
#print axioms AlanLewM19K5.W_sharp_critical_values
#print axioms AlanLewM19K5.global_variance_19_5
#print axioms AlanLewM19K5.phase2_closes_h_ge_12
#print axioms AlanLewM19K5.h11_two_cliques_kyfan
#print axioms AlanLewM19K5.h11_full_3block_closed
#print axioms AlanLewM19K5.h10_two_cliques_kyfan
#print axioms AlanLewM19K5.h10_h2_eq8_pos_spectral_closure
#print axioms AlanLewM19K5.h10_h2_eq8_pos_matrix_closure
#print axioms AlanLewM19K5.h10_h2_eq8_other_signs_top5
#print axioms AlanLewM19K5.h10_h2_eq8_kyfan
#print axioms AlanLewM19K5.h10_full_3block_closed
#print axioms AlanLewM19K5.h9_two_cliques_spectral_closure
#print axioms AlanLewM19K5.h9_two_cliques_matrix_closure
#print axioms AlanLewM19K5.h9_t1_ge1_3block_closed
#print axioms AlanLewM19K5.h9_t1_eq0_pos_exact_square
#print axioms AlanLewM19K5.h9_t1_eq0_pos_p1_closed
#print axioms AlanLewM19K5.h9_t1_eq0_other_branches_closed
#print axioms AlanLewM19K5.spectral_no_neg_7clique_m19
#print axioms AlanLewM19K5.spectral_no_neg_6clique_m19
#print axioms AlanLewM19K5.repeated_pair_edge_bounds
#print axioms AlanLewM19K5.partitions_counts_verified
#print axioms AlanLewM19K5.z_cutoffs_m19
#print axioms AlanLewM19K5.stage1_combinatorial_closure_h6
#print axioms AlanLewM19K5.stage1_bootstrap_h7_h8
#print axioms AlanLewM19K5.stage2_closure_h6_h7_h8
#print axioms AlanLewM19K5.coord_cut_bounds_m19
#print axioms AlanLewM19K5.coord_cut_finish_m19
#print axioms AlanLewM19K5.h45_positive_triangle_cap
#print axioms AlanLewM19K5.h45_third_moment_matrix_le79
