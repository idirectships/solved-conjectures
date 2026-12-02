import Mathlib.Tactic

/-!
# Exact Zero-Float Closure of Alan Lew Conjecture 1.5 at (m, k) = (17, 5)

Kernel-verifies all finite combinatorial, recursive, integer/rational, and
real-algebraic AM-GM / sum-of-squares certificates eliminating the exact first
open case (m = 17, k = 5, D = 22, e ≥ 69, h ∈ {4, 5, 6, 7, 8, 9}) of Alan Lew's
Conjecture 1.5, pushing the universal cutoff N(5) from 16 to 17 in every
dimension r ≥ 1.

Scope: this Lean file kernel-verifies all finite table evaluations, integer/rational
bounds, and real-algebraic AM-GM / sum-of-squares certificates below. The structural
graph-theoretic and spectral reductions (Lemma A two-clique cross-edge bound,
Lemma 5 star/top dichotomy, Lemma 6 signed two-contact cancellation, Phase 2
Theorem 7 rank-one subtraction, Ky Fan inequality, Cauchy-Schwarz block bound on
tr(PA), rank(P_0) ≤ 4 from rank(P_perp) = 4, Theorem 3 link-edge identity, and the
minimal-counterexample reduction to connected cone-free families with r ≥ 6, c ≥ 9;
low-dimension r ≤ 5 and c ≤ 8 cases are covered in the companion baseline) are proved
in the companion mathematical text and enter the Lean theorems as explicit hypotheses.

Components kernel-verified below (zero sorry, zero native_decide, zero floats):
1. Two-clique-sharpened Johnson-graph edge recurrence `U_sharp` / `W_sharp`
   up to n = 17 (incorporating Lemma A: two disjoint max cliques of size h ≥ 3
   share at most max(h, 6) cross edges).
2. Complete elimination of h ∈ {1, 2, 3} by global variance (120*e ≤ 8228 ↔ e ≤ 68,
   with U_sharp 17 h ≤ 63 ≤ 68) and h ∈ {10, ..., 17} by Phase 2 rank-one
   subtraction (`testRankOne`, guarded against Nat underflow).
3. Dimension-independent closure of h = 9:
   - h2 = 8 (two disjoint cliques of sizes 9 and 8): Ky Fan inequality gives
     S_5(A) ≤ 12 + √80 < 22 (80 < 10^2).
   - h2 ≤ 7 (e_ext ≤ W_sharp 8 7 = 23): 3-block Lemma 6 AM-GM with (α, β, γ) = (3, 5, 3)
     gives Q_{+1} ≤ 643/30 < 22 and Q_{-1} ≤ 1097/60 < 22.
4. Dimension-independent closure of h = 8:
   - h2 = 8: Lemma A gives e_cross ≤ 8 + 2 = 10 and U_sharp 9 8 = 30, so e ≤ 68.
   - h2 ≤ 7 (e_ext ≤ W_sharp 9 7 = 26): 3-block Lemma 6 AM-GM with (α, β, γ) = (3, 5, 3)
     gives Q_{+1} ≤ 4247/195 < 22 and Q_{-1} ≤ 3722/195 < 22.
5. Dimension-independent closure of h = 7:
   - t1 ≥ 1 (t1 + t2 ≤ 10, e_ext ≤ 30): 3-block Lemma 6 AM-GM with (α, β, γ) = (5, 6, 3)
     gives Q_{+1} ≤ 12311/560 < 22 and Q_{-1} ≤ 1447/70 < 22.
   - t1 = 0: u is an exact eigenvector (eigenvalue 6σ). For σ = +1, p = 1, P_perp
     has rank 4 (so rank(P_0) ≤ 4) and (β, γ) = (6, 3) gives the exact perfect square
     22 - Q(p0) = (21/20) * (p0 - 2/3)^2 ≥ 0 (non-strict ≤ 22 with equality at p0 = 2/3,
     which still eliminates any counterexample S_5 > 22). The other 3 eigenvector
     branches close strictly by centered moment inequalities.
6. Universal r ≥ 6, c ≥ 9 connected cone-free closure of h ∈ {4, 5, 6}:
   - Base Lemma 15 (m = 15, r ≥ 5, c ≥ 7, cone-free, h ≤ 6): e ≤ 59 via
     12 * W_sharp n (min n 6) ≤ 53 * n - 94 (2 ≤ n ≤ 14) and W_sharp 14 6 + 5 = 59.
   - Base Lemma 16 (m = 16, r ≥ 5, c ≥ 8, cone-free, h ≤ 6): e ≤ 64 via
     13 * W_sharp n (min n 6) ≤ 59 * n - 105 (2 ≤ n ≤ 15) and private-vertex
     reduction to Lemma 15 (59 + 5 = 64).
   - No private vertex at m = 17 (2 ≤ n_x ≤ 16):
     * 6 ≤ r ≤ 46, c ≥ 9: n_x = 16 link has e_x ≤ 64 (Lemma 16); summing
       13 * e_x ≤ 59 * n_x - 105 gives 13*r*e ≤ 898*r + 898 - 105*c < 897*r => e ≤ 68.
     * r ≥ 8, c ≥ 9: n_x = 16 link has e_x ≤ 64 (Lemma 16) and n_x = 15 link has
       e_x ≤ 59 (Lemma 15 after stripping ≤ 2 cone vertices); summing
       2 * e_x ≤ 9 * n_x - 16 gives 2*r*e ≤ 137*r + 137 - 16*c < 138*r => e ≤ 68.
   - Private vertex at m = 17 (∃ x, n_x = 1, unique facet f ∋ x):
     * s ≥ 1 cone vertices in F \ {f} or ≥ 2 private vertices in f: d(f) ≤ 1 => e ≤ 68.
     * s = 0 cone vertices: F \ {f} satisfies Lemma 16, so e(F \ {f}) ≤ 64.
       - h ∈ {4, 5}: d(f) ≤ 4 => e ≤ 68.
       - h = 6: d(f) ≤ 5 => e ≤ 69; if e = 69 then f ∈ C_1 has 0 contacts in E,
         so the 4-block decomposition (u, v_f, C'_0, E) with integer AM-GM
         (α_u, α_v, β, γ) = (6, 3, 6, 3) closes ALL feasible tuples simultaneously
         with Q_{+1} ≤ 3959/180 < 22 and Q_{-1} ≤ 3707/180 < 22.
-/

namespace AlanLewM17K5

/-! ## 1. Two-clique-sharpened recurrence U_sharp / W_sharp up to n = 17 -/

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

def tableU17 : List (List ℕ) := buildTableU 17

def U_sharp (n h : ℕ) : ℕ := (tableU17.getD n []).getD h 0

def W_sharp (n h : ℕ) : ℕ :=
  (List.range (min n h + 1)).foldl (fun acc j => max acc (U_sharp n j)) 0

/-- Exact kernel-checked values of U_sharp at n = 17. -/
theorem U_sharp_17_values :
    U_sharp 17 1 = 0 ∧ U_sharp 17 2 = 56 ∧ U_sharp 17 3 = 63 ∧
    U_sharp 17 4 = 72 ∧ U_sharp 17 5 = 75 ∧ U_sharp 17 6 = 72 ∧
    U_sharp 17 7 = 71 ∧ U_sharp 17 8 = 72 ∧ U_sharp 17 9 = 80 ∧
    U_sharp 17 10 = 80 ∧ U_sharp 17 11 = 82 ∧ U_sharp 17 12 = 86 ∧
    U_sharp 17 13 = 92 ∧ U_sharp 17 14 = 100 ∧ U_sharp 17 15 = 110 ∧
    U_sharp 17 16 = 122 ∧ U_sharp 17 17 = 136 := by
  decide

/-- Exact kernel-checked critical exterior caps for m = 17, k = 5. -/
theorem W_sharp_critical_values :
    W_sharp 8 7 = 23 ∧ W_sharp 9 7 = 26 ∧ U_sharp 9 8 = 30 ∧
    W_sharp 10 7 = 30 ∧ W_sharp 11 6 = 35 ∧
    W_sharp 14 6 = 54 ∧ W_sharp 15 6 = 60 ∧ W_sharp 16 6 = 67 := by
  decide

/-- Global variance test at (n, k) = (17, 5), D = 22: 2*5*12*e ≤ 17*22^2 iff e ≤ 68. -/
theorem global_variance_17_5 (e : ℕ) :
    2 * 5 * (17 - 5) * e ≤ 17 * 22 ^ 2 ↔ e ≤ 68 := by
  omega

/-- Small clique sizes h ∈ {1, 2, 3} satisfy U_sharp 17 h ≤ 68 and thus close by global variance. -/
theorem h123_closed_by_variance :
    U_sharp 17 1 ≤ 68 ∧ U_sharp 17 2 ≤ 68 ∧ U_sharp 17 3 ≤ 68 := by
  decide

/-- Phase 2 Theorem 7 Test 3 (rank-one subtraction on the clique) closes h ∈ {10, ..., 17}.
    Guarded explicitly with `neg ≤ pos` so Nat subtraction can never truncate silently. -/
def testRankOne (n k h u : ℕ) : Bool :=
  let D := n - k + k * (k - 1) / 2
  let mk := max k (n - k)
  (List.range 20).any fun idx =>
    let j := idx + 1
    let lhs_d := 10 * n * D
    let sub_d := j * h * mk
    if sub_d > lhs_d then false
    else
      let d := lhs_d - sub_d
      let pos := 200 * n * u + j * j * h * h * (n - 1)
      let neg := 20 * j * n * h * (h - 1)
      decide (neg ≤ pos) && decide (k * (n - k) * (pos - neg) ≤ d * d)

theorem phase2_closes_h_ge_10 :
    (List.range 8).all (fun idx =>
      let h := idx + 10
      testRankOne 17 5 h (U_sharp 17 h)) = true := by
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

/-! ## 2. Dimension-independent closure of h = 9 -/

/-- Subcase h = 9, h2 = 8 (two disjoint cliques of sizes 9 and 8):
    S_5(A_{C1} ⊕ A_{C2}) ≤ 12 for all (σ1, σ2) ∈ {±1}^2, and
    S_5(A_off) ≤ √(5 * e_cross) ≤ √80 < 10, so S_5(A) ≤ 12 + √80 < 22. -/
theorem h9_two_cliques_kyfan (s_off : ℝ) (hs : s_off ^ 2 ≤ 5 * 16) :
    12 + s_off ≤ 22 := by
  nlinarith

/-- Subcase h = 9, h2 ≤ 7 (t = 8, e_ext ≤ 23): constant term under (α, β, γ) = (3, 5, 3). -/
lemma h9_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23) :
    (t1 / 9) / 3 + (2 * t2 + 8 * t1 / 9) / 5 + (2 * e_ext) / (4 * 3) ≤ 211 / 30 := by
  linarith

lemma h9_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 8 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 8) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 22 := by
  have h1 : 0 ≤ (5 / 8 : ℝ) * (p0 + (3 / 5) * p - 7 / 5) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 20 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (37 / 5 : ℝ) * (1 - p) := by linarith
  have hid :
      22 - (p * 8 - p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 8) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (5 / 8) * (p0 + (3 / 5) * p - 7 / 5) ^ 2 +
      (3 / 20) * (1 - p) ^ 2 + (37 / 5) * (1 - p) + 17 / 30 := by
    ring
  linarith

lemma h9_quad_cert_neg (p p0 : ℝ) (hp_nonneg : 0 ≤ p) :
    p * (-8) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 8) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8) ≤ 22 := by
  have h1 : 0 ≤ (5 / 8 : ℝ) * (p0 + (3 / 5) * p - 3) ^ 2 := by positivity
  have h2 : 0 ≤ (3 / 20 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (19 / 2 : ℝ) * p := by linarith
  have hid :
      22 - (p * (-8) + p0 + 211 / 30 + 2 * (p0 - p0 ^ 2 / 8) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 8)) =
      (5 / 8) * (p0 + (3 / 5) * p - 3) ^ 2 +
      (3 / 20) * p ^ 2 + (19 / 2) * p + 223 / 60 := by
    ring
  linarith

theorem h9_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp_nonneg : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 8) (hext : e_ext ≤ 23)
    (hw : w_norm ^ 2 = t1 / 9)
    (hB : B_norm ^ 2 = 2 * t2 + 8 * t1 / 9)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 8)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 8 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 8 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 22 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h9_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h9_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h9_quad_cert_neg p p0 hp_nonneg
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 3. Dimension-independent closure of h = 8 -/

/-- Subcase h = 8, h2 = 8: Lemma A gives e_cross ≤ 8 + 2 = 10, and U_sharp 9 8 = 30,
    so e ≤ 28 + 10 + 30 = 68 (closed by global variance). -/
theorem h8_two_8cliques_closed (e_cross e_ext : ℕ)
    (hcross : e_cross ≤ 10) (hext : e_ext ≤ 30) :
    28 + e_cross + e_ext ≤ 68 := by
  omega

/-- Subcase h = 8, h2 ≤ 7 (t = 9, e_ext ≤ 26): constant term under (α, β, γ) = (3, 5, 3). -/
lemma h8_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26) :
    (t1 / 8) / 3 + (2 * t2 + 7 * t1 / 8) / 5 + (2 * e_ext) / (4 * 3) ≤ 119 / 15 := by
  linarith

lemma h8_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 7 - p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 7) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 22 := by
  have h1 : 0 ≤ (13 / 21 : ℝ) * (p0 + (7 / 13) * p - 14 / 13) ^ 2 := by positivity
  have h2 : 0 ≤ (2 / 13 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (82 / 13 : ℝ) * (1 - p) := by linarith
  have hid :
      22 - (p * 7 - p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 7) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (13 / 21) * (p0 + (7 / 13) * p - 14 / 13) ^ 2 +
      (2 / 13) * (1 - p) ^ 2 + (82 / 13) * (1 - p) + 43 / 195 := by
    ring
  linarith

lemma h8_quad_cert_neg (p p0 : ℝ) (hp_nonneg : 0 ≤ p) :
    p * (-7) + p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 7) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9) ≤ 22 := by
  have h1 : 0 ≤ (13 / 21 : ℝ) * (p0 + (7 / 13) * p - 35 / 13) ^ 2 := by positivity
  have h2 : 0 ≤ (2 / 13 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (110 / 13 : ℝ) * p := by linarith
  have hid :
      22 - (p * (-7) + p0 + 119 / 15 + 2 * (p0 - p0 ^ 2 / 7) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 9)) =
      (13 / 21) * (p0 + (7 / 13) * p - 35 / 13) ^ 2 +
      (2 / 13) * p ^ 2 + (110 / 13) * p + 568 / 195 := by
    ring
  linarith

theorem h8_full_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp_nonneg : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 0 ≤ t1) (ht12 : t1 + t2 ≤ 9) (hext : e_ext ≤ 26)
    (hw : w_norm ^ 2 = t1 / 8)
    (hB : B_norm ^ 2 = 2 * t2 + 7 * t1 / 8)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 7)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 9 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 7 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 22 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 3 + 3 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 3 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 5 + 5 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 5 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h8_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h8_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]
  · have hq := h8_quad_cert_neg p p0 hp_nonneg
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr0_ub]

/-! ## 4. Dimension-independent closure of h = 7 -/

/-- Subcase h = 7, t1 ≥ 1 (t = 10, t1 + t2 ≤ 10, e_ext ≤ 30):
    constant term under (α, β, γ) = (5, 6, 3). -/
lemma h7_t1_ge1_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30) :
    (t1 / 7) / 5 + (2 * t2 + 6 * t1 / 7) / 6 + (2 * e_ext) / (4 * 3) ≤ 286 / 35 := by
  linarith

lemma h7_t1_ge1_quad_cert_pos (p p0 : ℝ) (hp1 : p ≤ 1) :
    p * 6 - p0 + 286 / 35 + 2 * (p * (1 - p)) + 3 * (p0 - p0 ^ 2 / 6) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 22 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 5 / 4) ^ 2 := by positivity
  have h2 : 0 ≤ (35 / 16 : ℝ) * (1 - p) ^ 2 := by positivity
  have h3 : 0 ≤ (23 / 8 : ℝ) * (1 - p) := by linarith
  have hid :
      22 - (p * 6 - p0 + 286 / 35 + 2 * (p * (1 - p)) + 3 * (p0 - p0 ^ 2 / 6) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 5 / 4) ^ 2 +
      (35 / 16) * (1 - p) ^ 2 + (23 / 8) * (1 - p) + 9 / 560 := by
    ring
  linarith

lemma h7_t1_ge1_quad_cert_neg (p p0 : ℝ) (hp_nonneg : 0 ≤ p) :
    p * (-6) + p0 + 286 / 35 + 2 * (p * (1 - p)) + 3 * (p0 - p0 ^ 2 / 6) +
      3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10) ≤ 22 := by
  have h1 : 0 ≤ (4 / 5 : ℝ) * (p0 + (3 / 8) * p - 5 / 2) ^ 2 := by positivity
  have h2 : 0 ≤ (35 / 16 : ℝ) * p ^ 2 := by positivity
  have h3 : 0 ≤ (11 / 2 : ℝ) * p := by linarith
  have hid :
      22 - (p * (-6) + p0 + 286 / 35 + 2 * (p * (1 - p)) + 3 * (p0 - p0 ^ 2 / 6) +
        3 * ((5 - p - p0) - (5 - p - p0) ^ 2 / 10)) =
      (4 / 5) * (p0 + (3 / 8) * p - 5 / 2) ^ 2 +
      (35 / 16) * p ^ 2 + (11 / 2) * p + 93 / 70 := by
    ring
  linarith

theorem h7_t1_ge1_3block_closed
    (σ p p0 r1 r0 t1 t2 e_ext w_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hp_nonneg : 0 ≤ p) (hp1 : p ≤ 1)
    (ht1 : 1 ≤ t1) (ht12 : t1 + t2 ≤ 10) (hext : e_ext ≤ 30)
    (hw : w_norm ^ 2 = t1 / 7)
    (hB : B_norm ^ 2 = 2 * t2 + 6 * t1 / 7)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hr1_ub : r1 ≤ p * (1 - p))
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 6)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - p - p0) - (5 - p - p0) ^ 2 / 10 - r1 - r0)
    (s_r1 s_r0 : ℝ) (hs1 : s_r1 ^ 2 = r1) (hs0 : s_r0 ^ 2 = r0) :
    p * σ * 6 - σ * p0 + 2 * w_norm * s_r1 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 22 := by
  have ham1 : 2 * w_norm * s_r1 ≤ w_norm ^ 2 / 5 + 5 * s_r1 ^ 2 :=
    am_gm_quad w_norm s_r1 5 (by norm_num)
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h7_t1_ge1_const_bound t1 t2 e_ext ht1 ht12 hext
  rcases hσ with rfl | rfl
  · have hq := h7_t1_ge1_quad_cert_pos p p0 hp1
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr1_ub, hr0_ub]
  · have hq := h7_t1_ge1_quad_cert_neg p p0 hp_nonneg
    linarith [ham1, ham2, ham3, hconst, hq, hw, hB, hA, hs1, hs0, hs_rem, hr1_ub, hr0_ub]

/-- Subcase h = 7, t1 = 0, σ = +1, p = 1: since t1 = 0, u is an exact eigenvector
    with eigenvalue +6, so P_perp has rank 4 (hence rank(P_0) ≤ 4) and tr(P_0^2) ≥ p0^2 / 4.
    With AM-GM multipliers (β, γ) = (6, 3), 22 - Q(p0) = (21/20) * (p0 - 2/3)^2 ≥ 0
    (non-strict ≤ 22 with equality at p0 = 2/3, eliminating any counterexample S_5 > 22). -/
theorem h7_t1_eq0_pos_exact_square (p0 : ℝ) :
    22 - (6 - p0 + 20 / 6 + 60 / 12 + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((4 - p0) - (4 - p0) ^ 2 / 10)) = (21 / 20) * (p0 - 2 / 3) ^ 2 := by
  ring

theorem h7_t1_eq0_pos_p1_closed
    (p0 r0 s_r0 s_rem B_norm Aext_norm : ℝ)
    (hB : B_norm ^ 2 ≤ 20) (hA : Aext_norm ^ 2 ≤ 60)
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (hs0 : s_r0 ^ 2 = r0)
    (hs_rem : s_rem ^ 2 = (4 - p0) - (4 - p0) ^ 2 / 10 - r0) :
    6 - p0 + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 22 := by
  have ham2 : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have ham3 : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hsq := h7_t1_eq0_pos_exact_square p0
  have hnn : 0 ≤ (21 / 20 : ℝ) * (p0 - 2 / 3) ^ 2 := by positivity
  linarith [ham2, ham3, hB, hA, hs0, hs_rem, hr0_ub, hsq, hnn]

/-- Remaining 3 eigenvector branches for h = 7, t1 = 0 (e ≤ 71 => T'_cent ≤ 415/4):
    - σ = +1, excluding u: (-15/8) + √(5*11*415/64) ≤ 22 <=> 5*11*415 ≤ 191^2.
    - σ = -1, excluding u: (+15/8) + √(5*11*415/64) ≤ 22 <=> 5*11*415 ≤ 161^2.
    - σ = -1, including u: (-9/2) + √(4*12*415/64) ≤ 22 <=> 3*415 ≤ 53^2. -/
theorem h7_t1_eq0_other_branches_closed :
    5 * 11 * 415 ≤ 191 ^ 2 ∧ 5 * 11 * 415 ≤ 161 ^ 2 ∧ 3 * 415 ≤ 53 ^ 2 := by
  decide

/-! ## 5. Universal r ≥ 6, c ≥ 9 connected cone-free closure of h ∈ {4, 5, 6} -/

/-- Linear upper bounds on W_sharp(n, min(n, 6)) for Lemma 15, Lemma 16, and m = 17. -/
theorem W_sharp_linear_bounds_h6 :
    ((List.range 13).all (fun idx =>
      let n := idx + 2
      decide (12 * W_sharp n (min n 6) + 94 ≤ 53 * n) &&
      decide (2 * W_sharp n (min n 6) + 16 ≤ 9 * n)) &&
     (List.range 14).all (fun idx =>
      let n := idx + 2
      decide (13 * W_sharp n (min n 6) + 105 ≤ 59 * n))) = true := by
  decide

/-- Base Lemma 15 (m = 15, r ≥ 5, c ≥ 7, cone-free, h ≤ 6): e ≤ 59. -/
theorem lemma15_private_vertex : W_sharp 14 6 + 5 ≤ 59 := by decide

theorem lemma15_no_private_vertex (r c e : ℕ)
    (hr : 5 ≤ r) (hc : 7 ≤ c)
    (hlink : 12 * r * e + 94 * (r + 1 + c) ≤ 53 * (15 * (r + 1))) :
    e ≤ 59 := by
  have hstrict : 12 * r * e < 12 * r * 60 := by omega
  have : e < 60 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Base Lemma 16 (m = 16, r ≥ 5, c ≥ 8, cone-free, h ≤ 6): e ≤ 64. -/
theorem lemma16_private_vertex :
    W_sharp 15 6 + 1 ≤ 64 ∧ 59 + 5 ≤ 64 := by
  decide

theorem lemma16_no_private_vertex (r c e : ℕ)
    (hc : 8 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (16 * (r + 1))) :
    e ≤ 64 := by
  have hstrict : 13 * r * e < 13 * r * 65 := by omega
  have : e < 65 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- No-private-vertex closure at m = 17, h ∈ {4, 5, 6} for ALL r ≥ 6, c ≥ 9:
    - Subcase 6 ≤ r ≤ 46: 13 * e_x ≤ 59 * n_x - 105 (using e_x ≤ 64 at n_x = 16).
    - Subcase r ≥ 8: 2 * e_x ≤ 9 * n_x - 16 (using e_x ≤ 59 at n_x = 15, e_x ≤ 64 at n_x = 16). -/
theorem m17_link_caps_fit :
    13 * 64 + 105 ≤ 59 * 16 ∧ 2 * 59 + 16 ≤ 9 * 15 ∧ 2 * 64 + 16 ≤ 9 * 16 := by
  decide

/-- Regime 1 (6 ≤ r ≤ 46, c ≥ 9): `hr_lo : 6 ≤ r` is retained as an explicit scope marker
    (note that `hlink` + `hc` alone already forces `r ≥ 1`). -/
theorem m17_h456_no_private_low_r (r c e : ℕ)
    (hr_lo : 6 ≤ r) (hr_hi : r ≤ 46) (hc : 9 ≤ c)
    (hlink : 13 * r * e + 105 * (r + 1 + c) ≤ 59 * (17 * (r + 1))) :
    e ≤ 68 := by
  have hstrict : 13 * r * e < 13 * r * 69 := by omega
  have : e < 69 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

theorem m17_h456_no_private_high_r (r c e : ℕ)
    (hc : 9 ≤ c)
    (hlink : 2 * r * e + 16 * (r + 1 + c) ≤ 9 * (17 * (r + 1))) :
    e ≤ 68 := by
  have hstrict : 2 * r * e < 2 * r * 69 := by omega
  have : e < 69 := Nat.lt_of_mul_lt_mul_left hstrict
  omega

/-- Private-vertex closure at m = 17 for h ∈ {4, 5} (and cone/isolated subcases of h = 6). -/
theorem m17_h45_private_vertex_closed :
    W_sharp 16 6 + 1 ≤ 68 ∧ 64 + 4 ≤ 68 := by
  decide

/-! ## 6. Private-vertex h = 6, e = 69: Uniform 4-Block Certificate -/

/-- At h = 6, e = 69 (t = 11, e_ext ≤ 35), t1 ≤ 3 is forced. -/
theorem h6_e69_t1_le_3 (t1 t2 e_ext : ℕ)
    (ht : t1 + t2 ≤ 11) (hext : e_ext ≤ 35) (he : 15 + t1 + 2 * t2 + e_ext = 69) :
    t1 ≤ 3 := by
  omega

/-- Constant term under 4-block AM-GM (α_u, α_v, β, γ) = (6, 3, 6, 3):
    t2 cancels identically and C_const = 9 + t1/180 ≤ 541/60. -/
lemma h6_4block_const_bound (t1 t2 e_ext : ℝ)
    (ht1 : t1 ≤ 3) (he : 15 + t1 + 2 * t2 + e_ext = 69) :
    (t1 / 6) / 6 + (t1 / 30) / 3 + (2 * t2 + 4 * t1 / 5) / 6 + (2 * e_ext) / (4 * 3) ≤ 541 / 60 := by
  linarith

lemma h6_4block_quad_pos (pu pv p0 : ℝ) (hpu : pu ≤ 1) (hpv : 0 ≤ pv) :
    pu * 5 - pv - p0 + 541 / 60 + 3 * (pu * (1 - pu)) + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((5 - pu - pv - p0) - (5 - pu - pv - p0) ^ 2 / 11) ≤ 22 := by
  have h1 : 0 ≤ (45 / 44 : ℝ) * (p0 + (4 / 15) * pu + (4 / 15) * pv - 38 / 45) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (pv - (1 - pu)) ^ 2 := by positivity
  have h3 : 0 ≤ (3 : ℝ) * (1 - pu) ^ 2 := by positivity
  have h4 : 0 ≤ (13 / 15 : ℝ) * (1 - pu) := by linarith
  have h5 : 0 ≤ (32 / 15 : ℝ) * pv := by linarith
  have hid :
      22 - (pu * 5 - pv - p0 + 541 / 60 + 3 * (pu * (1 - pu)) + 3 * (p0 - p0 ^ 2 / 4) +
        3 * ((5 - pu - pv - p0) - (5 - pu - pv - p0) ^ 2 / 11)) =
      (45 / 44) * (p0 + (4 / 15) * pu + (4 / 15) * pv - 38 / 45) ^ 2 +
      (1 / 5) * (pv - (1 - pu)) ^ 2 + 3 * (1 - pu) ^ 2 +
      (13 / 15) * (1 - pu) + (32 / 15) * pv + 1 / 180 := by
    ring
  linarith

lemma h6_4block_quad_neg (pu pv p0 : ℝ) (hpu : 0 ≤ pu) (hpv : 0 ≤ pv) :
    pu * (-5) + pv + p0 + 541 / 60 + 3 * (pu * (1 - pu)) + 3 * (p0 - p0 ^ 2 / 4) +
      3 * ((5 - pu - pv - p0) - (5 - pu - pv - p0) ^ 2 / 11) ≤ 22 := by
  have h1 : 0 ≤ (45 / 44 : ℝ) * (p0 + (4 / 15) * pu + (4 / 15) * pv - 82 / 45) ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 5 : ℝ) * (pv + pu) ^ 2 := by positivity
  have h3 : 0 ≤ (3 : ℝ) * pu ^ 2 := by positivity
  have h4 : 0 ≤ (49 / 15 : ℝ) * pu := by linarith
  have h5 : 0 ≤ (4 / 15 : ℝ) * pv := by linarith
  have hid :
      22 - (pu * (-5) + pv + p0 + 541 / 60 + 3 * (pu * (1 - pu)) + 3 * (p0 - p0 ^ 2 / 4) +
        3 * ((5 - pu - pv - p0) - (5 - pu - pv - p0) ^ 2 / 11)) =
      (45 / 44) * (p0 + (4 / 15) * pu + (4 / 15) * pv - 82 / 45) ^ 2 +
      (1 / 5) * (pv + pu) ^ 2 + 3 * pu ^ 2 +
      (49 / 15) * pu + (4 / 15) * pv + 253 / 180 := by
    ring
  linarith

/-- Full 4-block projection trace bound for h = 6, e = 69 with private vertex f ∈ C_1
    (0 contacts between f and E): closes ALL feasible (t1, t2, e_ext) and both σ = ±1. -/
theorem h6_e69_private_4block_closed
    (σ pu pv p0 ru rv r0 t1 t2 e_ext wu_norm wv_norm B_norm Aext_norm : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hpu0 : 0 ≤ pu) (hpu1 : pu ≤ 1) (hpv0 : 0 ≤ pv)
    (ht1 : t1 ≤ 3) (he : 15 + t1 + 2 * t2 + e_ext = 69)
    (hwu : wu_norm ^ 2 = t1 / 6)
    (hwv : wv_norm ^ 2 = t1 / 30)
    (hB : B_norm ^ 2 = 2 * t2 + 4 * t1 / 5)
    (hA : Aext_norm ^ 2 = 2 * e_ext)
    (hru_ub : ru ≤ pu * (1 - pu))
    (hr0_ub : r0 ≤ p0 - p0 ^ 2 / 4)
    (s_rem : ℝ) (hs_rem : s_rem ^ 2 = (5 - pu - pv - p0) - (5 - pu - pv - p0) ^ 2 / 11 - ru - rv - r0)
    (s_ru s_rv s_r0 : ℝ) (hsu : s_ru ^ 2 = ru) (hsv : s_rv ^ 2 = rv) (hs0 : s_r0 ^ 2 = r0) :
    pu * σ * 5 - σ * pv - σ * p0 +
      2 * wu_norm * s_ru + 2 * wv_norm * s_rv + 2 * B_norm * s_r0 + Aext_norm * s_rem ≤ 22 := by
  have hamu : 2 * wu_norm * s_ru ≤ wu_norm ^ 2 / 6 + 6 * s_ru ^ 2 :=
    am_gm_quad wu_norm s_ru 6 (by norm_num)
  have hamv : 2 * wv_norm * s_rv ≤ wv_norm ^ 2 / 3 + 3 * s_rv ^ 2 :=
    am_gm_quad wv_norm s_rv 3 (by norm_num)
  have hamB : 2 * B_norm * s_r0 ≤ B_norm ^ 2 / 6 + 6 * s_r0 ^ 2 :=
    am_gm_quad B_norm s_r0 6 (by norm_num)
  have hamA : Aext_norm * s_rem ≤ Aext_norm ^ 2 / (4 * 3) + 3 * s_rem ^ 2 :=
    am_gm_quarter Aext_norm s_rem 3 (by norm_num)
  have hconst := h6_4block_const_bound t1 t2 e_ext ht1 he
  rcases hσ with rfl | rfl
  · have hq := h6_4block_quad_pos pu pv p0 hpu1 hpv0
    linarith [hamu, hamv, hamB, hamA, hconst, hq, hwu, hwv, hB, hA, hsu, hsv, hs0, hs_rem, hru_ub, hr0_ub]
  · have hq := h6_4block_quad_neg pu pv p0 hpu0 hpv0
    linarith [hamu, hamv, hamB, hamA, hconst, hq, hwu, hwv, hB, hA, hsu, hsv, hs0, hs_rem, hru_ub, hr0_ub]

end AlanLewM17K5

#print axioms AlanLewM17K5.U_sharp_17_values
#print axioms AlanLewM17K5.W_sharp_critical_values
#print axioms AlanLewM17K5.global_variance_17_5
#print axioms AlanLewM17K5.h123_closed_by_variance
#print axioms AlanLewM17K5.phase2_closes_h_ge_10
#print axioms AlanLewM17K5.h9_two_cliques_kyfan
#print axioms AlanLewM17K5.h9_full_3block_closed
#print axioms AlanLewM17K5.h8_two_8cliques_closed
#print axioms AlanLewM17K5.h8_full_3block_closed
#print axioms AlanLewM17K5.h7_t1_ge1_3block_closed
#print axioms AlanLewM17K5.h7_t1_eq0_pos_exact_square
#print axioms AlanLewM17K5.h7_t1_eq0_pos_p1_closed
#print axioms AlanLewM17K5.h7_t1_eq0_other_branches_closed
#print axioms AlanLewM17K5.W_sharp_linear_bounds_h6
#print axioms AlanLewM17K5.lemma15_private_vertex
#print axioms AlanLewM17K5.lemma15_no_private_vertex
#print axioms AlanLewM17K5.lemma16_private_vertex
#print axioms AlanLewM17K5.lemma16_no_private_vertex
#print axioms AlanLewM17K5.m17_link_caps_fit
#print axioms AlanLewM17K5.m17_h456_no_private_low_r
#print axioms AlanLewM17K5.m17_h456_no_private_high_r
#print axioms AlanLewM17K5.m17_h45_private_vertex_closed
#print axioms AlanLewM17K5.h6_e69_t1_le_3
#print axioms AlanLewM17K5.h6_e69_private_4block_closed
