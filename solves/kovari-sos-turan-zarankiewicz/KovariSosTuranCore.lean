import Mathlib

/-!
# Zarankiewicz, Kővári–Sós–Turán, and Point–Line Incidence Bounds

This file formalizes, for a bipartite relation `E : U → V → Prop` with orientation `s` on `V`
and `t` on `U` (assuming `1 ≤ s` and `1 ≤ t`):
* double counting `bipartite_double_counting` and convexity/Jensen bounds for falling factorials;
* Zarankiewicz polynomial and real-power bounds `zarankiewicz_poly_bound` and
  `zarankiewicz_rpow_bound`;
* the Kővári–Sós–Turán `K_{s,t}`-free graph bounds `kovari_sos_turan_poly_bound` and
  `kovari_sos_turan_rpow_bound`;
* `C₄`-free point–line incidence bounds `point_line_incidence_bound_left`,
  `point_line_incidence_bound_right`, and `point_line_incidence_square_bound`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace KovariSosTuranCore

open Finset
open scoped Classical

noncomputable section

section Bipartite

variable {U V : Type*} [Fintype U] [Fintype V]

/-- `K_{s,t}`-freeness of a bipartite relation `E : U → V → Prop`: every `s`-subset of `V` has
strictly fewer than `t` common neighbors in `U`. -/
def BipartiteFree (E : U → V → Prop) (s t : ℕ) : Prop :=
  ∀ S : Finset V, S.card = s → (univ.filter fun u : U ↦ ∀ v ∈ S, E u v).card < t

def bipartiteDeg (E : U → V → Prop) (u : U) : ℕ := (univ.filter (E u)).card

/-- Total number of incident pairs `∑ u, deg u` in the bipartite relation `E`. -/
def bipartiteEdges (E : U → V → Prop) : ℕ := ∑ u, bipartiteDeg E u

theorem bipartite_double_counting {E : U → V → Prop} {s t : ℕ}
    (_hs : 1 ≤ s) (_ht : 1 ≤ t) (h : BipartiteFree E s t) :
    ∑ u, (bipartiteDeg E u).choose s ≤ (t - 1) * (Fintype.card V).choose s := by
  let F := powersetCard s (univ : Finset V)
  let R (u : U) (S : Finset V) := ∀ v ∈ S, E u v
  have fiber (u : U) : F.bipartiteAbove R u = powersetCard s (univ.filter (E u)) := by
    ext S
    simp [F, R, mem_powersetCard, subset_iff, and_comm]
  calc
    _ = ∑ u, (F.bipartiteAbove R u).card := by simp [fiber, bipartiteDeg]
    _ = ∑ S ∈ F, (univ.bipartiteBelow R S).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ ≤ ∑ _S ∈ F, (t - 1) := by
      apply sum_le_sum
      intro S hS
      exact Nat.le_sub_one_of_lt (h S (mem_powersetCard.mp hS).2)
    _ = _ := by simp [F, mul_comm]

theorem bipartiteEdges_transpose (E : U → V → Prop) :
    bipartiteEdges E = bipartiteEdges (fun v u ↦ E u v) :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow E

end Bipartite

/-- The falling factorial polynomial `x (x - 1) ⋯ (x - s + 1)`. -/
def fallingPoly (s : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range s, (x - (j : ℝ))

theorem fallingPoly_natCast (s d : ℕ) :
    fallingPoly s (d : ℝ) = (s.factorial : ℝ) * (d.choose s : ℝ) := by
  by_cases h : d < s
  · rw [Nat.choose_eq_zero_of_lt h]
    simp only [Nat.cast_zero, mul_zero]
    exact prod_eq_zero (mem_range.mpr h) (sub_self _)
  · rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact prod_congr rfl fun j hj ↦ (Nat.cast_sub (by have := mem_range.mp hj; omega)).symm

private theorem index_le {j s : ℕ} (hj : j ∈ range s) : (j : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
  exact_mod_cast Nat.le_sub_one_of_lt (mem_range.mp hj)

private theorem falling_nonneg (s : ℕ) {x : ℝ} (hx : ((s - 1 : ℕ) : ℝ) ≤ x) :
    0 ≤ fallingPoly s x :=
  prod_nonneg fun _ hj ↦ sub_nonneg.mpr ((index_le hj).trans hx)

private theorem falling_monotone (s : ℕ) :
    MonotoneOn (fallingPoly s) (Set.Ici ((s - 1 : ℕ) : ℝ)) := by
  intro x hx y _ hxy
  exact prod_le_prod₀ (fun _ hj ↦ sub_nonneg.mpr ((index_le hj).trans hx))
    fun _ _ ↦ sub_le_sub_right hxy _

theorem convexOn_fallingPoly (s : ℕ) :
    ConvexOn ℝ (Set.Ici ((s - 1 : ℕ) : ℝ)) (fallingPoly s) := by
  induction s with
  | zero => exact convexOn_const (1 : ℝ) (convex_Ici _)
  | succ s ih =>
    simp only [Nat.add_one_sub_one]
    have hsub : Set.Ici (s : ℝ) ⊆ Set.Ici ((s - 1 : ℕ) : ℝ) :=
      Set.Ici_subset_Ici.mpr (by exact_mod_cast Nat.sub_le s 1)
    have lin : ConvexOn ℝ (Set.Ici (s : ℝ)) (fun x ↦ x - s) :=
      (convexOn_id (convex_Ici _)).sub (concaveOn_const _ (convex_Ici _))
    have mono : MonotoneOn (fun x : ℝ ↦ x - s) (Set.Ici (s : ℝ)) :=
      fun _ _ _ _ h ↦ sub_le_sub_right h _
    have hp := (ih.subset hsub (convex_Ici _)).mul lin
      (fun _ hx ↦ falling_nonneg s (hsub hx)) (fun _ hx ↦ sub_nonneg.mpr hx)
      (((falling_monotone s).mono hsub).monovaryOn mono)
    have heq : fallingPoly (s + 1) = fallingPoly s * (fun x : ℝ ↦ x - s) := by
      funext x
      exact prod_range_succ _ _
    rw [heq]
    exact hp

def truncFallingPoly (s : ℕ) (x : ℝ) : ℝ := fallingPoly s (max x ((s - 1 : ℕ) : ℝ))

theorem convexOn_truncFallingPoly (s : ℕ) : ConvexOn ℝ Set.univ (truncFallingPoly s) := by
  let c : ℝ := (s - 1 : ℕ)
  let f (x : ℝ) := max x c
  have hf : ConvexOn ℝ Set.univ f :=
    (convexOn_id convex_univ).sup (convexOn_const c convex_univ)
  have him : f '' Set.univ = Set.Ici c := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact le_max_right x c
    · intro hy
      exact ⟨y, trivial, max_eq_left hy⟩
  refine ConvexOn.comp (f := f) ?_ hf ?_
  · rw [him]
    exact convexOn_fallingPoly s
  · rw [him]
    exact falling_monotone s

theorem truncFallingPoly_eq {s : ℕ} {x : ℝ} (hx : ((s - 1 : ℕ) : ℝ) ≤ x) :
    truncFallingPoly s x = fallingPoly s x := by simp [truncFallingPoly, max_eq_left hx]

theorem truncFallingPoly_natCast {s : ℕ} (hs : 1 ≤ s) (d : ℕ) :
    truncFallingPoly s (d : ℝ) = fallingPoly s (d : ℝ) := by
  rcases le_or_gt (s - 1) d with h | h
  · exact truncFallingPoly_eq (by exact_mod_cast h)
  · simp [truncFallingPoly, max_eq_right (by exact_mod_cast h.le : (d : ℝ) ≤ ((s - 1 : ℕ) : ℝ)),
      fallingPoly_natCast, Nat.choose_eq_zero_of_lt (show s - 1 < s by omega),
      Nat.choose_eq_zero_of_lt (show d < s by omega)]

theorem fallingPoly_jensen {U : Type*} [Fintype U] {s : ℕ} (hs : 1 ≤ s)
    (hU : 0 < Fintype.card U) (deg : U → ℕ) (h : (s - 1) * Fintype.card U ≤ ∑ u, deg u) :
    (Fintype.card U : ℝ) * fallingPoly s ((∑ u, (deg u : ℝ)) / Fintype.card U) ≤
      ∑ u, fallingPoly s (deg u : ℝ) := by
  have hn : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hU
  have hav : ((s - 1 : ℕ) : ℝ) ≤ (∑ u, (deg u : ℝ)) / Fintype.card U :=
    (le_div_iff₀ hn).mpr (by exact_mod_cast h)
  have hj := (convexOn_truncFallingPoly s).map_sum_le
    (t := (univ : Finset U)) (w := fun _ ↦ (Fintype.card U : ℝ)⁻¹)
    (p := fun u ↦ (deg u : ℝ)) (fun _ _ ↦ inv_nonneg.mpr hn.le)
    (by simp [hn.ne']) (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum, truncFallingPoly_natCast hs] at hj
  simp only [← div_eq_inv_mul, truncFallingPoly_eq hav] at hj
  simpa only [mul_comm] using (le_div_iff₀ hn).mp hj

theorem pow_sub_le_fallingPoly {s : ℕ} (_hs : 1 ≤ s) {x : ℝ} (hx : ((s - 1 : ℕ) : ℝ) ≤ x) :
    (x - ((s - 1 : ℕ) : ℝ)) ^ s ≤ fallingPoly s x := by
  simpa [fallingPoly] using prod_le_prod₀ (s := range s)
    (f := fun _ ↦ x - ((s - 1 : ℕ) : ℝ)) (g := fun j : ℕ ↦ x - (j : ℝ))
    (fun _ _ ↦ sub_nonneg.mpr hx) (fun _ hj ↦ sub_le_sub_left (index_le hj) x)

section Zarankiewicz

variable {U V : Type*} [Fintype U] [Fintype V] {E : U → V → Prop} {s t : ℕ}

/-- The positive part gives the real counterpart of truncated natural subtraction. -/
theorem zarankiewicz_poly_bound_real (hs : 1 ≤ s) (ht : 1 ≤ t) (h : BipartiteFree E s t) :
    (max ((bipartiteEdges E : ℝ) - ((s - 1 : ℕ) : ℝ) * Fintype.card U) 0) ^ s ≤
      ((t - 1 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ (s - 1) * (Fintype.card V : ℝ) ^ s := by
  let m : ℝ := Fintype.card U
  let n : ℝ := Fintype.card V
  let e : ℝ := bipartiteEdges E
  let c : ℝ := (s - 1 : ℕ)
  let k : ℝ := (t - 1 : ℕ)
  change max (e - c * m) 0 ^ s ≤ k * m ^ (s - 1) * n ^ s
  by_cases hcut : (s - 1) * Fintype.card U < bipartiteEdges E
  · have hU : 0 < Fintype.card U := by
      by_contra! hz
      have : IsEmpty U := Fintype.card_eq_zero_iff.mp (by omega)
      simp [bipartiteEdges] at hcut
    have hm : 0 < m := Nat.cast_pos.mpr hU
    have hex : c * m ≤ e := by unfold c m e; exact_mod_cast hcut.le
    have hav := (le_div_iff₀ hm).mpr hex
    have hj : m * fallingPoly s (e / m) ≤ ∑ u, fallingPoly s (bipartiteDeg E u : ℝ) := by
      simpa [m, e, bipartiteEdges] using fallingPoly_jensen hs hU (bipartiteDeg E) hcut.le
    have hcount : ∑ u, fallingPoly s (bipartiteDeg E u : ℝ) ≤ k * n ^ s := by
      simp only [fallingPoly_natCast, ← mul_sum]
      have hb := Nat.mul_le_mul_left s.factorial (bipartite_double_counting hs ht h)
      have hd := (Fintype.card V).descFactorial_le_pow s
      rw [Nat.descFactorial_eq_factorial_mul_choose] at hd
      have hnat := hb.trans (calc
        s.factorial * ((t - 1) * (Fintype.card V).choose s) =
          (t - 1) * (s.factorial * (Fintype.card V).choose s) := by ac_rfl
        _ ≤ (t - 1) * Fintype.card V ^ s := Nat.mul_le_mul_left _ hd)
      unfold k n
      exact_mod_cast hnat
    have hmean : m * (e / m - c) ^ s ≤ k * n ^ s :=
      (mul_le_mul_of_nonneg_left (pow_sub_le_fallingPoly hs hav) hm.le).trans (hj.trans hcount)
    rw [max_eq_left (sub_nonneg.mpr hex)]
    calc
      (e - c * m) ^ s = ((e / m - c) * m) ^ s := by rw [sub_mul, div_mul_cancel₀ _ hm.ne']
      _ = m ^ (s - 1) * (m * (e / m - c) ^ s) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hs, mul_comm]
      _ ≤ m ^ (s - 1) * (k * n ^ s) := mul_le_mul_of_nonneg_left hmean (pow_nonneg hm.le _)
      _ = _ := by ring
  · have hex : e ≤ c * m := by unfold e c m; exact_mod_cast Nat.le_of_not_gt hcut
    rw [max_eq_right (sub_nonpos.mpr hex), zero_pow (by omega : s ≠ 0)]
    dsimp [k, m, n]
    positivity

/-- Natural-number Zarankiewicz polynomial bound:
`(e - (s - 1)|U|)^s ≤ (t - 1) |U|^(s - 1) |V|^s`. -/
theorem zarankiewicz_poly_bound (hs : 1 ≤ s) (ht : 1 ≤ t) (h : BipartiteFree E s t) :
    (bipartiteEdges E - (s - 1) * Fintype.card U) ^ s ≤
      (t - 1) * Fintype.card U ^ (s - 1) * Fintype.card V ^ s := by
  by_cases he : (s - 1) * Fintype.card U ≤ bipartiteEdges E
  · have hr := zarankiewicz_poly_bound_real hs ht h
    rw [max_eq_left (sub_nonneg.mpr (by exact_mod_cast he))] at hr
    exact_mod_cast (by simpa only [Nat.cast_sub he, Nat.cast_mul] using hr :
      ((bipartiteEdges E - (s - 1) * Fintype.card U : ℕ) : ℝ) ^ s ≤
        ((t - 1 : ℕ) : ℝ) * (Fintype.card U : ℝ) ^ (s - 1) * (Fintype.card V : ℝ) ^ s)
  · simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge he), zero_pow (by omega : s ≠ 0)]

/-- Real-power Zarankiewicz / Kővári–Sós–Turán bipartite bound:
`e ≤ (t - 1)^(1/s) |U|^(1 - 1/s) |V| + (s - 1) |U|`. -/
theorem zarankiewicz_rpow_bound (hs : 1 ≤ s) (ht : 1 ≤ t) (h : BipartiteFree E s t) :
    (bipartiteEdges E : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) *
      (Fintype.card U : ℝ) ^ (1 - 1 / (s : ℝ)) * Fintype.card V +
      ((s - 1 : ℕ) : ℝ) * Fintype.card U := by
  have hp := zarankiewicz_poly_bound_real hs ht h
  have hs0 : s ≠ 0 := by omega
  have hexp : ((s - 1 : ℕ) : ℝ) * (s : ℝ)⁻¹ = 1 - 1 / (s : ℝ) := by
    rw [Nat.cast_sub hs, Nat.cast_one, sub_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hs0)]
    ring
  have hr := Real.rpow_le_rpow (pow_nonneg (le_max_right _ _) _) hp
    (inv_nonneg.mpr (Nat.cast_nonneg s : 0 ≤ (s : ℝ)))
  rw [Real.pow_rpow_inv_natCast (le_max_right _ _) hs0, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.pow_rpow_inv_natCast (by positivity) hs0,
    ← Real.rpow_natCast_mul (by positivity), hexp] at hr
  rw [← sub_le_iff_le_add]
  simpa only [one_div] using (le_max_left _ _).trans hr

end Zarankiewicz

section Graph

variable {V : Type*}

/-- A simple graph `G` is `K_{s,t}`-free if it contains no complete bipartite subgraph with
disjoint parts of sizes `s` and `t`. -/
def SimpleGraph.KstFree (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ¬ ∃ A B : Finset V, A.card = s ∧ B.card = t ∧ Disjoint A B ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

variable [Fintype V] {G : SimpleGraph V} {s t : ℕ}

theorem SimpleGraph.KstFree.bipartiteFree (h : SimpleGraph.KstFree G s t) :
    BipartiteFree G.Adj s t := by
  intro A hA
  by_contra! hc
  obtain ⟨B, hB, hcard⟩ := exists_subset_card_eq hc
  have adj (b : V) (hb : b ∈ B) : ∀ a ∈ A, G.Adj b a := (mem_filter.mp (hB hb)).2
  refine h ⟨A, B, hA, hcard, Finset.disjoint_left.mpr ?_, fun a ha b hb ↦ (adj b hb a ha).symm⟩
  intro v ha hb
  exact G.loopless.irrefl v (adj v hb v ha)

variable [DecidableRel G.Adj]

private theorem graph_edges : bipartiteEdges G.Adj = 2 * G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl fun v _ ↦ by
    unfold bipartiteDeg SimpleGraph.degree
    rw [SimpleGraph.neighborFinset_eq_filter]
    apply congrArg Finset.card
    ext w
    simp

/-- Kővári–Sós–Turán polynomial bound for `K_{s,t}`-free simple graphs:
`(2|E| - (s - 1)|V|)^s ≤ (t - 1) |V|^(2s - 1)`. -/
theorem kovari_sos_turan_poly_bound (hs : 1 ≤ s) (ht : 1 ≤ t) (h : SimpleGraph.KstFree G s t) :
    (2 * G.edgeFinset.card - (s - 1) * Fintype.card V) ^ s ≤
      (t - 1) * Fintype.card V ^ (2 * s - 1) := by
  have hb := zarankiewicz_poly_bound hs ht h.bipartiteFree
  rwa [graph_edges, mul_assoc, ← pow_add, show s - 1 + s = 2 * s - 1 by omega] at hb

/-- Kővári–Sós–Turán real-power bound for `K_{s,t}`-free simple graphs:
`2|E| ≤ (t - 1)^(1/s) |V|^(2 - 1/s) + (s - 1) |V|`. -/
theorem kovari_sos_turan_rpow_bound (hs : 1 ≤ s) (ht : 1 ≤ t) (h : SimpleGraph.KstFree G s t) :
    2 * (G.edgeFinset.card : ℝ) ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) *
      (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) + ((s - 1 : ℕ) : ℝ) * Fintype.card V := by
  have hb := zarankiewicz_rpow_bound hs ht h.bipartiteFree
  have hsR : 1 ≤ (s : ℝ) := by exact_mod_cast hs
  have he : 0 ≤ 1 - 1 / (s : ℝ) := sub_nonneg.mpr ((div_le_one (by linarith)).mpr hsR)
  have hpow := Real.rpow_add_one' (Nat.cast_nonneg (Fintype.card V) : 0 ≤ (Fintype.card V : ℝ))
    (show 1 - 1 / (s : ℝ) + 1 ≠ 0 by linarith)
  rw [graph_edges, Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← hpow,
    show 1 - 1 / (s : ℝ) + 1 = 2 - 1 / (s : ℝ) by ring] at hb
  exact hb

end Graph

section Incidence

variable {P L : Type*} {I : P → L → Prop}

/-- A `C₄`-free point–line incidence relation: no two distinct points lie on two distinct lines. -/
def PointLineFree (I : P → L → Prop) : Prop :=
  ∀ p₁ p₂, p₁ ≠ p₂ → ∀ l₁ l₂, l₁ ≠ l₂ →
    ¬ (I p₁ l₁ ∧ I p₁ l₂ ∧ I p₂ l₁ ∧ I p₂ l₂)

variable [Fintype P] [Fintype L]

theorem PointLineFree.bipartiteFree (h : PointLineFree I) : BipartiteFree I 2 2 := by
  intro S hS
  by_contra! hc
  obtain ⟨l, l', hl, hl', hll⟩ := one_lt_card_iff.mp (by omega : 1 < S.card)
  obtain ⟨p, p', hp, hp', hpp⟩ := one_lt_card_iff.mp hc
  have a := (mem_filter.mp hp).2
  have b := (mem_filter.mp hp').2
  exact h p p' hpp l l' hll ⟨a l hl, a l' hl', b l hl, b l' hl'⟩

theorem PointLineFree.bipartiteFree_transpose (h : PointLineFree I) :
    BipartiteFree (fun l p ↦ I p l) 2 2 := by
  apply PointLineFree.bipartiteFree
  intro l l' hll p p' hpp ⟨a, b, c, d⟩
  exact h p p' hpp l l' hll ⟨a, c, b, d⟩

/-- Point–line incidence bound: `|I| ≤ |P|^(1/2) |L| + |P|`. -/
theorem point_line_incidence_bound_left (h : PointLineFree I) :
    (bipartiteEdges I : ℝ) ≤ (Fintype.card P : ℝ) ^ ((1 : ℝ) / 2) * Fintype.card L +
      Fintype.card P := by
  convert zarankiewicz_rpow_bound (by decide) (by decide) h.bipartiteFree using 1
  norm_num

/-- Dual point–line incidence bound: `|I| ≤ |L|^(1/2) |P| + |L|`. -/
theorem point_line_incidence_bound_right (h : PointLineFree I) :
    (bipartiteEdges I : ℝ) ≤ (Fintype.card L : ℝ) ^ ((1 : ℝ) / 2) * Fintype.card P +
      Fintype.card L := by
  rw [bipartiteEdges_transpose]
  convert zarankiewicz_rpow_bound (by decide) (by decide) h.bipartiteFree_transpose using 1
  norm_num

/-- Square point–line incidence bound for `|P| = |L| = n`: `|I| ≤ n^(3/2) + n`. -/
theorem point_line_incidence_square_bound (h : PointLineFree I) {n : ℕ}
    (hp : Fintype.card P = n) (hl : Fintype.card L = n) :
    (bipartiteEdges I : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 2) + (n : ℝ) := by
  have hb := point_line_incidence_bound_left h
  rw [hp, hl, ← Real.rpow_add_one' (Nat.cast_nonneg n) (by norm_num : (1 : ℝ) / 2 + 1 ≠ 0),
    show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num] at hb
  exact hb

end Incidence

end
end KovariSosTuranCore
