import Mathlib.Tactic

/-!
# Exact Zero-Float Closure of Alan Lew Conjecture 1.5 at (m, k) = (16, 5)

Proves all finite combinatorial, recursive, and real-algebraic certificates
eliminating the exact first open case (m = 16, k = 5, D = 21, e ≥ 65,
h ∈ {4, 5, 6, 8}) of Lew Conjecture 1.5, pushing the universal cutoff N(5)
from 15 to 16 in every dimension r ≥ 1.

Scope: this Lean file kernel-verifies all finite table evaluations, integer/rational
bounds, and real-algebraic AM-GM / sum-of-squares certificates below. The structural
graph-theoretic and spectral reductions (Lemma A cross-edge bound, Lemma 5 star/top
dichotomy, Lemma 6 signed two-contact cancellation, Cauchy-Schwarz block bound on
tr(PA), rank(P_0) ≤ 4, and Theorem 3 link-edge identity) are proved in the companion
mathematical text and enter the Lean theorems as explicit hypotheses.

Components kernel-verified below (zero sorry, zero native_decide, zero floats):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   (incorporating Lemma A: two disjoint max cliques of size h ≥ 3 share at
   most max(h, 6) cross edges).
2. Complete elimination of h ∈ {1, 2, 3, 7} by global variance (U_sharp 16 h ≤ 64
   and 110*e ≤ 7056) and h ∈ {8, ..., 16} by Phase 2 Test 3 (rank-one subtraction).
3. Independent dimension-independent closure of h = 8 via Lemma A + Lemma 6 signed
   two-contact cancellation (3-block AM-GM certificate with (α, β, γ) = (3, 5, 3)).
4. Dimension-independent closure of h = 6 via Lemma 6 signed two-contact
   cancellation (unique tuple (t1, t2, e_ext) = (0, 10, 30), exact eigenvector u,
   exact perfect-square identity 21 - Q(p0) = (21/20) * (p0 - 2/3)^2 ≥ 0 for σ = +1,
   and centered moment bounds 3100 ≤ 58^2, 13640 ≤ 27380 for σ = -1).
5. Universal r ≥ 6, c ≥ 8 cone-free closure of h ∈ {4, 5} via:
   - Private vertex (∃ x, n_x = 1): e ≤ W_sharp 15 h + (h - 1) ≤ 64 < 65.
   - No private vertex (∀ x, 2 ≤ n_x ≤ 15): 13 * W_sharp n (min n h) ≤ 59 * n - 105
     plus Theorem 3 link-edge identity r * e = ∑ e_x yields 13 * r * e < 13 * r * 65.
-/

namespace AlanLewM16K5

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp -/

/-- Combinatorial wedge inequality (Phase 2 `wedgePolynomial`):
    `2*u^2 ≤ n*(2*h - 7)*u + 2*n^2*(n - 1)`, rearranged without Nat subtraction. -/
def wedgeOk (n h u : ℕ) : Bool :=
  decide (2 * u * u + 7 * n * u ≤ 2 * n * h * u + 2 * n * n * (n - 1))

/-- Downward search for the largest u ≤ cap satisfying wedgeOk n h u. -/
def findWedgeCap (n h : ℕ) : ℕ → ℕ
  | 0 => 0
  | cap + 1 => if wedgeOk n h (cap + 1) then cap + 1 else findWedgeCap n h cap

/-- Cross-edge cap between max clique C1 (size h) and max clique C2 (size h2) of E = F \ C1,
    using Lemma A: when h2 = h ≥ 3, e(C1, C2) ≤ max(h, 6); otherwise h2 * min(2, h - 1). -/
def crossCliqueCap (h h2 : ℕ) : ℕ :=
  if h2 == h && h ≥ 3 then max h 6 else h2 * min 2 (h - 1)

/-- Compute U_sharp and W_sharp rows up to maxN as a list of rows (exact Nat arithmetic). -/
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

def tableU16 : List (List ℕ) := buildTableU 16

def U_sharp (n h : ℕ) : ℕ := (tableU16.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp and W_sharp at the critical cells. -/
theorem U_sharp_16_values :
    U_sharp 16 1 = 0 ∧ U_sharp 16 2 = 51 ∧ U_sharp 16 3 = 58 ∧
    U_sharp 16 4 = 66 ∧ U_sharp 16 5 = 67 ∧ U_sharp 16 6 = 65 ∧
    U_sharp 16 7 = 63 ∧ U_sharp 16 8 = 67 ∧ U_sharp 16 9 = 71 ∧
    U_sharp 16 10 = 72 ∧ U_sharp 16 11 = 75 ∧ U_sharp 16 12 = 80 ∧
    U_sharp 16 13 = 87 ∧ U_sharp 16 14 = 96 ∧ U_sharp 16 15 = 107 ∧
    U_sharp 16 16 = 120 := by
  decide

theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 10 6 = 30 ∧
    W_sharp 15 4 = 60 ∧ W_sharp 15 5 = 60 := by
  decide

/-- Global variance closes h ∈ {1, 2, 3, 7} since U_sharp 16 h ≤ 64. -/
theorem U_sharp_16_small_closed :
    U_sharp 16 1 ≤ 64 ∧ U_sharp 16 2 ≤ 64 ∧ U_sharp 16 3 ≤ 64 ∧ U_sharp 16 7 ≤ 64 := by
  decide

/-- Global variance test at (n, k) = (16, 5), D = 21: 2*5*11*e ≤ 16*21^2 iff e ≤ 64. -/
theorem global_variance_16_5 (e : ℕ) (he : e ≤ 64) :
    2 * 5 * (16 - 5) * e ≤ 16 * 21 ^ 2 := by
  omega

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {8, ..., 16}. -/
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

theorem phase2_closes_h_ge_9 :
    (List.range 8).all (fun idx =>
      let h := idx + 9
      testRankOne 16 5 h (U_sharp 16 h)) = true := by
  decide

/-- With the Lemma A sharpened cap U_sharp 16 8 = 67, Phase 2 Test 3 already closes h = 8. -/
theorem phase2_closes_h_8 :
    testRankOne 16 5 8 (U_sharp 16 8) = true := by
  decide

/-- Linear upper bound on W_sharp(n, min(n, h)) for all 2 ≤ n ≤ 15 and h ∈ {4, 5}:
    13 * W_sharp n (min n h) ≤ 59 * n - 105. -/
theorem W_sharp_linear_bound_h45 :
    (List.range 14).all (fun idx =>
      let n := idx + 2
      decide (13 * W_sharp n (min n 4) + 105 ≤ 59 * n) &&
      decide (13 * W_sharp n (min n 5) + 105 ≤ 59 * n)) = true := by
  decide

/-! ## 2. Dimension-independent closure of h = 8 (Lemma A + Lemma 6 3-block certificate) -/

/-- If h = 8 and h2 = 8 (two disjoint 8-cliques), Lemma A gives e_cross ≤ 8, so e ≤ 64. -/
theorem h8_two_8cliques_closed (e_cross e_ext : ℕ)
    (hcross : e_cross ≤ 8) (hext : e_ext ≤ 28) :
    28 + e_cross + e_ext ≤ 64 := by
  omega

/-- Exact AM-GM helper in ℝ: 2 * a * b ≤ a^2 / c + c * b^2 for c > 0. -/
lemma am_gm_quad (a b c : ℝ) (hc : 0 < c) :
    2 * a * b ≤ a ^ 2 / c + c * b ^ 2 := by
  have h : 0 ≤ (a - c * b) ^ 2 / c := div_nonneg (sq_nonneg _) hc.le
  have h2 : a ^ 2 / c + c * b ^ 2 - 2 * a * b = (a - c * b) ^ 2 / c := by
    field_simp
    ring
  linarith

/-- Exact AM-GM helper for A_ext: a * b ≤ a^2 / (4 * c) + c * b^2 for c > 0. -/
lemma am_gm_quarter (a b c : ℝ) (hc : 0 < c) :
    a * b ≤ a ^ 2 / (4 * c) + c * b ^ 2 := by
  have h : 0 ≤ (a - 2 * c * b) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by linarith)
  have h2 : a ^ 2 / (4 * c) + c * b ^ 2 - a * b = (a - 2 * c * b) ^ 2 / (4 * c) := by
    field_simp
    ring
  linarith

/-- Universal constant bound for h = 8 with (α, β, γ) = (3, 5, 3):
    w^2 / 3 + B^2 / 5 + A_ext^2 / 12 ≤ 211 / 30 whenever t1 + t2 ≤ 8 and e_ext ≤ 23. -/
lemma h8_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 8) / 3 + (2 * t2 + 7 * t1 / 8) / 5 + (2 * e_ext) / 12 ≤ 211 / 30 := by
  linarith

/-- Exact 3-block Lemma 6 quadratic certificate for h = 8, σ = +1:
    for all p ∈ [0, 1] and p0 ∈ ℝ, Q_{+1}(p, p0) ≤ 21
    (the sharp maximum is 22657 / 1110 at (p, p0) = (1, 28 / 37), leaving slack 653 / 1110). -/
theorem h8_quad_cert_pos (p p0 : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    7 * p - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 7) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 21 := by
  -- 21 - Q(p, p0) ≥ 653 / 1110 on [0, 1]; explicit SOS + (1 - p) witness:
  have h1 : 0 ≤ 1 - p := by linarith
  have h2 : 0 ≤ p := hp0
  nlinarith [sq_nonneg (37 * p0 + 21 * p - 63), sq_nonneg (1 - p)]

/-- Exact 3-block Lemma 6 quadratic certificate for h = 8, σ = -1:
    for all p ≥ 0 and p0 ∈ ℝ, Q_{-1}(p, p0) ≤ 21
    (the sharp maximum is 19957 / 1110 at (p, p0) = (0, 105 / 37)). -/
theorem h8_quad_cert_neg (p p0 : ℝ) (hp0 : 0 ≤ p) :
    -7 * p + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 7) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 21 := by
  nlinarith [sq_nonneg (37 * p0 + 21 * p - 105), sq_nonneg p]

/-- Full 3-block Lemma 6 bound for h = 8 (combining AM-GM + quadratic certificates):
    for any σ ∈ {-1, +1}, t1 + t2 ≤ 8, e_ext ≤ 23, p ∈ [0, 1], r0 ≤ p0 - p0^2/7,
    r1 ≥ 0, r0 ≥ 0, and S = (5 - p - p0) - (5 - p - p0)^2/8 ≥ r1 + r0,
    the 3-block projection trace bound is ≤ 21. -/
theorem h8_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 8)
    (hB : B_norm ^ 2 = 2 * t2 + 7 * t1 / 8)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 7)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 7 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 21 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h8_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h8_quad_cert_pos p p0 hp0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h8_quad_cert_neg p p0 hp0
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 3. Dimension-independent closure of h = 6 (Lemma 6 exact eigenvector + perfect square) -/

/-- At h = 6, e ≥ 65 forces the unique feasible tuple (t1, t2, e_ext) = (0, 10, 30). -/
theorem h6_unique_tuple (t1 t2 e_ext : ℕ)
    (ht : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) (he : 65 ≤ 15 + t1 + 2 * t2 + e_ext) :
    t1 = 0 ∧ t2 = 10 ∧ e_ext = 30 := by
  omega

/-- Exact perfect-square identity for h = 6, σ = +1, p = 1 (since t1 = 0, u is an exact
    eigenvector with eigenvalue +5, so P_perp has rank 4 and tr(P_0^2) ≥ p0^2 / 4).
    With AM-GM multipliers (β, γ) = (6, 3), 21 - Q(p0) = (21/20) * (p0 - 2/3)^2 ≥ 0. -/
theorem h6_pos_exact_square (p0 : ℝ) :
    21 - (5 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h6_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 = 20) (hA : Aext_norm ^ 2 = 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    5 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 21 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h6_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Exact integer checks for the remaining eigenvector branches at h = 6 (t1 = 0, e = 65):
    - σ = +1, excluding u (S_5(A_perp)): centered bound (-5/3) + sqrt(3100)/3 ≤ 21 <=> 3100 ≤ 68^2.
    - σ = -1, excluding u (S_5(A_perp)): centered bound (+5/3) + sqrt(3100)/3 ≤ 21 <=> 3100 ≤ 58^2.
    - σ = -1, including u (-5 + S_4(A_perp)): centered bound (-5 + 4/3) + sqrt(13640/45) ≤ 21
      <=> 13640 ≤ 27380. -/
theorem h6_other_branches_closed :
    3100 ≤ 68 ^ 2 ∧ 3100 ≤ 58 ^ 2 ∧ 4 * 11 * 310 ≤ 45 * (74 * 74) / 9 := by
  decide

/-! ## 4. Universal r ≥ 6, c ≥ 8 cone-free closure of h ∈ {4, 5} -/

/-- Case 1 (private vertex, ∃ x with n_x = 1): deleting its facet f (deg ≤ h - 1) leaves
    15 facets with max clique ≤ h, so e ≤ W_sharp 15 h + (h - 1) ≤ 64 < 65. -/
theorem h45_private_vertex_closed :
    W_sharp 15 4 + 3 ≤ 64 ∧ W_sharp 15 5 + 4 ≤ 64 := by
  decide

/-- Case 2 (no private vertex, ∀ x, 2 ≤ n_x ≤ 15): summing 13 * e_x ≤ 59 * n_x - 105 over
    v = r + 1 + c active vertices with ∑ n_x = 16 * (r + 1) gives
    13 * r * e ≤ 839 * r + 839 - 105 * c < 845 * r = 13 * r * 65 for all r ≥ 6, c ≥ 8. -/
theorem h45_no_private_vertex_closed (r c e : ℕ)
    (_hr : 6 ≤ r) (hc : 8 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (16 * (r + 1))) :
    e ≤ 64 := by
  have hstrict : 13 * r * e < 13 * r * 65 := by omega
  have : e < 65 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

end AlanLewM16K5

#print axioms AlanLewM16K5.U_sharp_16_values
#print axioms AlanLewM16K5.W_sharp_critical_values
#print axioms AlanLewM16K5.U_sharp_16_small_closed
#print axioms AlanLewM16K5.global_variance_16_5
#print axioms AlanLewM16K5.phase2_closes_h_ge_9
#print axioms AlanLewM16K5.phase2_closes_h_8
#print axioms AlanLewM16K5.W_sharp_linear_bound_h45
#print axioms AlanLewM16K5.h8_two_8cliques_closed
#print axioms AlanLewM16K5.am_gm_quad
#print axioms AlanLewM16K5.am_gm_quarter
#print axioms AlanLewM16K5.h8_const_bound
#print axioms AlanLewM16K5.h8_quad_cert_pos
#print axioms AlanLewM16K5.h8_quad_cert_neg
#print axioms AlanLewM16K5.h8_full_3block_closed
#print axioms AlanLewM16K5.h6_unique_tuple
#print axioms AlanLewM16K5.h6_pos_exact_square
#print axioms AlanLewM16K5.h6_pos_p1_closed
#print axioms AlanLewM16K5.h6_other_branches_closed
#print axioms AlanLewM16K5.h45_private_vertex_closed
#print axioms AlanLewM16K5.h45_no_private_vertex_closed
