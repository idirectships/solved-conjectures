import Mathlib

/-!
# Discrete Cheeger Inequality for Regular Graphs

For a `d`-regular finite simple graph `G`, this module defines the `d`-normalized
conductance `|∂S| / (d |S|)` of a nonempty vertex cut `S`, the Cheeger constant
`h(G) = inf { |∂S| / (d |S|) : 0 < |S| ≤ |V| / 2 }`, and the combinatorial
Laplacian spectral gap `gap = λ₂(L)` via the Rayleigh quotient. It proves both
directions of the discrete Cheeger inequality: `h(G)² / 2 ≤ gap / d ≤ 2 h(G)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace DiscreteCheegerInequalityCore

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The factor of one half counts each undirected edge once. -/
def dirichletEnergy (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u, ∑ v, if G.Adj u v then (f u - f v) ^ 2 else 0

def l2Energy (f : V → ℝ) : ℝ := ∑ v, (f v) ^ 2

def rayleighQuotient (d : ℕ) (f : V → ℝ) : ℝ :=
  dirichletEnergy G f / (d * l2Energy f)

omit [DecidableEq V] in
theorem dirichletEnergy_nonneg (f : V → ℝ) : 0 ≤ dirichletEnergy G f := by
  unfold dirichletEnergy
  positivity

omit [DecidableEq V] in
theorem l2Energy_nonneg (f : V → ℝ) : 0 ≤ l2Energy f := by
  unfold l2Energy
  positivity

omit [DecidableEq V] in
theorem dirichletEnergy_shift (f : V → ℝ) (c : ℝ) :
    dirichletEnergy G (fun v => f v - c) = dirichletEnergy G f := by
  simp only [dirichletEnergy, sub_sub_sub_cancel_right]

def edgeBoundary (S : Finset V) : Finset (V × V) :=
  univ.filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2

def boundarySize (S : Finset V) : ℕ := (edgeBoundary G S).card

def conductance (d : ℕ) (S : Finset V) : ℝ := boundarySize G S / ((d : ℝ) * S.card)

variable (V) in
def validCuts : Finset (Finset V) :=
  univ.filter fun S => 0 < S.card ∧ 2 * S.card ≤ Fintype.card V

omit [DecidableEq V] in
@[simp] theorem mem_validCuts (S : Finset V) :
    S ∈ validCuts V ↔ 0 < S.card ∧ 2 * S.card ≤ Fintype.card V := by simp [validCuts]

omit [DecidableEq V] in
theorem validCuts_nonempty (hn : 2 ≤ Fintype.card V) : (validCuts V).Nonempty := by
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  exact ⟨{v}, (mem_validCuts _).2 (by simpa using hn)⟩

/-- The minimum cut conductance, extended by zero when there are no valid cuts. -/
def cheegerConstant (d : ℕ) : ℝ :=
  let values := (validCuts V).image (conductance G d)
  if h : values.Nonempty then values.min' h else 0

theorem cheegerConstant_le (d : ℕ) (S : Finset V) (hs : 0 < S.card)
    (hh : 2 * S.card ≤ Fintype.card V) : cheegerConstant G d ≤ conductance G d S := by
  have hm := mem_image_of_mem (conductance G d) ((mem_validCuts S).2 ⟨hs, hh⟩)
  have h : ((validCuts V).image (conductance G d)).Nonempty := ⟨_, hm⟩
  simp only [cheegerConstant, dite_eq_left h]
  exact min'_le _ _ hm

theorem exists_validCut_cheegerConstant (d : ℕ) (hn : 2 ≤ Fintype.card V) :
    ∃ S ∈ validCuts V, conductance G d S = cheegerConstant G d := by
  have h := (validCuts_nonempty hn).image (conductance G d)
  simpa only [cheegerConstant, dite_eq_left h] using mem_image.mp (min'_mem _ h)

theorem cheegerConstant_nonneg (d : ℕ) : 0 ≤ cheegerConstant G d := by
  simp only [cheegerConstant]
  split
  · apply le_min'
    intro x hx
    obtain ⟨S, _, rfl⟩ := mem_image.mp hx
    unfold conductance
    positivity
  · rfl

/-- The mean-zero cut indicator scaled by the number of vertices. -/
def centeredIndicator (S : Finset V) (v : V) : ℝ :=
  if v ∈ S then (Fintype.card V : ℝ) - S.card else -(S.card : ℝ)

private theorem sum_two_values (S : Finset V) (a b : ℝ) :
    (∑ v : V, if v ∈ S then a else b) =
      S.card * a + ((Fintype.card V : ℝ) - S.card) * b := by
  rw [sum_ite]
  have h : univ.filter (fun v => v ∉ S) = Sᶜ := by ext; simp
  simp [h, card_compl, Nat.cast_sub S.card_le_univ]

theorem centeredIndicator_sum (S : Finset V) : ∑ v, centeredIndicator S v = 0 := by
  unfold centeredIndicator
  rw [sum_two_values]
  ring

theorem centeredIndicator_l2Energy (S : Finset V) :
    l2Energy (centeredIndicator S) =
      (Fintype.card V : ℝ) * S.card * ((Fintype.card V : ℝ) - S.card) := by
  simp only [l2Energy, centeredIndicator, apply_ite (fun x : ℝ => x ^ 2)]
  rw [sum_two_values]
  ring

omit [DecidableEq V] in
private theorem sum_swap (F : V × V → ℝ) : ∑ p : V × V, F p.swap = ∑ p, F p :=
  (Equiv.prodComm V V).sum_comp F

private theorem boundary_weight (S : Finset V) (w : ℝ) :
    (∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then w else 0) =
      (boundarySize G S : ℝ) * w := by
  rw [← sum_filter]
  simp [boundarySize, edgeBoundary]

theorem centeredIndicator_dirichletEnergy (S : Finset V) :
    dirichletEnergy G (centeredIndicator S) = (Fintype.card V : ℝ) ^ 2 * boundarySize G S := by
  let W (p : V × V) : ℝ :=
    if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then (Fintype.card V : ℝ) ^ 2 else 0
  have h (p : V × V) :
      (if G.Adj p.1 p.2 then (centeredIndicator S p.1 - centeredIndicator S p.2) ^ 2 else 0) =
        W p + W p.swap := by
    by_cases ha : G.Adj p.1 p.2 <;> by_cases hu : p.1 ∈ S <;> by_cases hv : p.2 ∈ S <;>
      simp [W, centeredIndicator, hu, hv, ha, G.adj_comm p.2 p.1]
    ring
  unfold dirichletEnergy
  rw [← Fintype.sum_prod_type (fun p : V × V =>
    if G.Adj p.1 p.2 then (centeredIndicator S p.1 - centeredIndicator S p.2) ^ 2 else 0)]
  simp_rw [h]
  rw [sum_add_distrib, sum_swap, show ∑ p, W p = _ from boundary_weight G S _]
  ring

theorem easyCheeger_cut_sharp {d : ℕ} (hd : 1 ≤ d) (gap : ℝ)
    (hl : ∀ f : V → ℝ, ∑ v, f v = 0 → gap * l2Energy f ≤ dirichletEnergy G f)
    (S : Finset V) (hs : 0 < S.card) (hh : 2 * S.card ≤ Fintype.card V) :
    gap * (1 - (S.card : ℝ) / Fintype.card V) / d ≤ conductance G d S := by
  have h := hl _ (centeredIndicator_sum S)
  rw [centeredIndicator_l2Energy, centeredIndicator_dirichletEnergy] at h
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hS : (0 : ℝ) < S.card := by exact_mod_cast hs
  unfold conductance
  field_simp
  nlinarith [le_of_mul_le_mul_left (a := (Fintype.card V : ℝ))
    (b := gap * (Fintype.card V - S.card) * S.card)
    (c := (Fintype.card V : ℝ) * boundarySize G S) (by linarith only [h]) hn]

theorem easyCheeger_cut {d : ℕ} (hd : 1 ≤ d) (gap : ℝ)
    (hl : ∀ f : V → ℝ, ∑ v, f v = 0 → gap * l2Energy f ≤ dirichletEnergy G f)
    (S : Finset V) (hs : 0 < S.card) (hh : 2 * S.card ≤ Fintype.card V) :
    gap / (2 * (d : ℝ)) ≤ conductance G d S := by
  by_cases hgap : 0 ≤ gap
  · have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
    have hr : (S.card : ℝ) / Fintype.card V ≤ 1 / 2 := by
      apply (div_le_iff₀ hn).2
      have : 2 * (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hh
      linarith
    apply le_trans _ (easyCheeger_cut_sharp G hd gap hl S hs hh)
    rw [div_mul_eq_div_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg d)
    nlinarith [mul_nonneg hgap (sub_nonneg.mpr hr)]
  · apply le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    unfold conductance
    positivity

theorem easyCheeger {d : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ Fintype.card V) (gap : ℝ)
    (hl : ∀ f : V → ℝ, ∑ v, f v = 0 → gap * l2Energy f ≤ dirichletEnergy G f) :
    gap / (2 * (d : ℝ)) ≤ cheegerConstant G d := by
  obtain ⟨S, hS, he⟩ := exists_validCut_cheegerConstant G d hn
  obtain ⟨hs, hh⟩ := (mem_validCuts S).1 hS
  exact he ▸ easyCheeger_cut G hd gap hl S hs hh

/-- An enumeration in increasing order of the vertex values, with ties allowed. -/
def sortedVertices (g : V → ℝ) : Fin (Fintype.card V) ≃ V :=
  let e := (Fintype.equivFin V).symm
  (Tuple.sort (g ∘ e)).trans e

omit [DecidableEq V] in
theorem sortedVertices_monotone (g : V → ℝ) : Monotone (g ∘ sortedVertices g) :=
  Tuple.monotone_sort (g ∘ (Fintype.equivFin V).symm)

def supp (g : V → ℝ) : Finset V := univ.filter fun v => 0 < g v

variable {n : ℕ}

def sweepCut (σ : Fin n ≃ V) (k : Fin n) : Finset V := univ.filter fun v => k ≤ σ.symm v

omit [DecidableEq V] in
@[simp] theorem mem_sweepCut (σ : Fin n ≃ V) (k : Fin n) (v : V) :
    v ∈ sweepCut σ k ↔ k ≤ σ.symm v := by simp [sweepCut]

omit [DecidableEq V] in
theorem sweepCut_valid {g : V → ℝ} {σ : Fin n ≃ V} (hm : Monotone (g ∘ σ))
    (hh : 2 * (supp g).card ≤ Fintype.card V) {k : Fin n} (hk : 0 < g (σ k)) :
    sweepCut σ k ∈ validCuts V := by
  have hsub : sweepCut σ k ⊆ supp g := by
    intro v hv
    have h := hm ((mem_sweepCut σ k v).1 hv)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    exact mem_filter.mpr ⟨mem_univ _, hk.trans_le h⟩
  exact (mem_validCuts _).2 ⟨card_pos.mpr ⟨σ k, by simp⟩, by
    have := card_le_card hsub
    omega⟩

omit [DecidableEq V] in
theorem sorted_first_zero {g : V → ℝ} {σ : Fin n ≃ V} (hn : 0 < n)
    (hm : Monotone (g ∘ σ)) (hg : ∀ v, 0 ≤ g v)
    (hh : 2 * (supp g).card ≤ Fintype.card V) : g (σ ⟨0, hn⟩) = 0 := by
  by_contra h
  have hp := lt_of_le_of_ne (hg _) (Ne.symm h)
  have hu : supp g = univ := by
    apply eq_univ_of_forall
    intro v
    have hl := hm (show (⟨0, hn⟩ : Fin n) ≤ σ.symm v from Nat.zero_le _)
    exact mem_filter.mpr ⟨mem_univ _, hp.trans_le (by simpa using hl)⟩
  rw [hu, card_univ] at hh
  have he : n = Fintype.card V := by simpa using Fintype.card_congr σ
  omega

def lowerIndex (k : Fin (n - 1)) : Fin n := ⟨k.val, by have := k.isLt; omega⟩

def upperIndex (k : Fin (n - 1)) : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩

/-- The change in squared height across consecutive vertices in the enumeration. -/
def layerWeight (g : V → ℝ) (σ : Fin n ≃ V) (k : Fin (n - 1)) : ℝ :=
  g (σ (upperIndex k)) ^ 2 - g (σ (lowerIndex k)) ^ 2

/-- Telescoping up to a given rank, holding the endpoint fixed after that rank. -/
private theorem sum_layers_at (a : Fin n → ℝ) (i : Fin n) (hn : 0 < n) :
    (∑ k : Fin (n - 1), if upperIndex k ≤ i then a (upperIndex k) - a (lowerIndex k) else 0) =
      a i - a ⟨0, hn⟩ := by
  let capped (j : ℕ) : Fin n := ⟨min j i.val, lt_of_le_of_lt (min_le_right _ _) i.isLt⟩
  have step (k : Fin (n - 1)) :
      (if upperIndex k ≤ i then a (upperIndex k) - a (lowerIndex k) else 0) =
        a (capped (k.val + 1)) - a (capped k.val) := by
    by_cases h : k.val + 1 ≤ i.val
    · have h' : k.val ≤ i.val := by omega
      rw [ite_eq_left (show upperIndex k ≤ i from h)]
      simp [upperIndex, lowerIndex, capped, h, h']
    · have h' : i.val ≤ k.val := by omega
      rw [ite_eq_right (show ¬upperIndex k ≤ i from h)]
      simp [capped, min_eq_right h',
        min_eq_right (by omega : i.val ≤ k.val + 1)]
  simp_rw [step]
  rw [Fin.sum_univ_eq_sum_range (fun j => a (capped (j + 1)) - a (capped j)),
    sum_range_sub (fun j => a (capped j))]
  have hi : i.val ≤ n - 1 := by have := i.isLt; omega
  simp [capped, min_eq_right hi]

private theorem vertex_layers {g : V → ℝ} {σ : Fin n ≃ V} (hn : 0 < n)
    (hz : g (σ ⟨0, hn⟩) = 0) (v : V) :
    (∑ k, if v ∈ sweepCut σ (upperIndex k) then layerWeight g σ k else 0) = g v ^ 2 := by
  simp only [mem_sweepCut, layerWeight]
  rw [sum_layers_at (fun i => g (σ i) ^ 2) (σ.symm v) hn, Equiv.apply_symm_apply, hz]
  ring

/-- Each squared vertex value is the sum of the layer weights up to its rank. -/
theorem coarea_l2Energy {g : V → ℝ} {σ : Fin n ≃ V} (hn : 0 < n)
    (hm : Monotone (g ∘ σ)) (hg : ∀ v, 0 ≤ g v) (hh : 2 * (supp g).card ≤ Fintype.card V) :
    l2Energy g = ∑ k, layerWeight g σ k * ((sweepCut σ (upperIndex k)).card : ℝ) := by
  have hz := sorted_first_zero hn hm hg hh
  unfold l2Energy
  simp_rw [← vertex_layers hn hz]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_ite_mem]
  simp [mul_comm]

def directedUpEdges (g : V → ℝ) : Finset (V × V) :=
  univ.filter fun p => G.Adj p.1 p.2 ∧ g p.2 < g p.1

/-- Each edge contributes its squared-height difference across the layers it crosses. -/
theorem coarea_edges {g : V → ℝ} {σ : Fin n ≃ V} (hn : 0 < n)
    (hm : Monotone (g ∘ σ)) (hg : ∀ v, 0 ≤ g v) (hh : 2 * (supp g).card ≤ Fintype.card V) :
    (∑ p ∈ directedUpEdges G g, (g p.1 ^ 2 - g p.2 ^ 2)) =
      ∑ k, layerWeight g σ k * (boundarySize G (sweepCut σ (upperIndex k)) : ℝ) := by
  have hz := sorted_first_zero hn hm hg hh
  let crosses (p : V × V) (k : Fin (n - 1)) :=
    p.1 ∈ sweepCut σ (upperIndex k) ∧ p.2 ∉ sweepCut σ (upperIndex k) ∧ G.Adj p.1 p.2
  have edge (p : V × V) :
      (if G.Adj p.1 p.2 ∧ g p.2 < g p.1 then g p.1 ^ 2 - g p.2 ^ 2 else 0) =
        ∑ k, if crosses p k then layerWeight g σ k else 0 := by
    by_cases ha : G.Adj p.1 p.2
    · by_cases hr : σ.symm p.2 ≤ σ.symm p.1
      · have hval : g p.2 ≤ g p.1 := by simpa using hm hr
        have he : (if G.Adj p.1 p.2 ∧ g p.2 < g p.1 then g p.1 ^ 2 - g p.2 ^ 2 else 0) =
            g p.1 ^ 2 - g p.2 ^ 2 := by
          rcases hval.eq_or_lt with he | hl
          · simp [he]
          · simp [ha, hl]
        rw [he, ← vertex_layers hn hz p.1, ← vertex_layers hn hz p.2, ← sum_sub_distrib]
        apply sum_congr rfl
        intro k _
        have hsub : p.2 ∈ sweepCut σ (upperIndex k) → p.1 ∈ sweepCut σ (upperIndex k) :=
          fun h => (mem_sweepCut ..).2 (((mem_sweepCut ..).1 h).trans hr)
        by_cases h₁ : p.1 ∈ sweepCut σ (upperIndex k) <;>
          by_cases h₂ : p.2 ∈ sweepCut σ (upperIndex k) <;>
          simp only [crosses, h₁, h₂, ha, and_self, and_true, not_true_eq_false,
            and_false, not_false_eq_true, ite_true, ite_false, sub_zero, sub_self]
        tauto
      · have hr' := le_of_not_ge hr
        have hval : g p.1 ≤ g p.2 := by simpa using hm hr'
        rw [ite_eq_right (by exact fun h => (not_lt_of_ge hval) h.2)]
        symm
        apply sum_eq_zero
        intro k _
        apply ite_eq_right
        intro ⟨h₁, h₂, _⟩
        exact h₂ ((mem_sweepCut ..).2 (((mem_sweepCut ..).1 h₁).trans hr'))
    · simp [crosses, ha]
  unfold directedUpEdges
  rw [sum_filter]
  simp_rw [edge]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  exact (boundary_weight G _ _).trans (mul_comm ..)

omit [DecidableEq V] in
/-- Each strictly oriented edge and its reverse contribute to the full ordered-pair sum. -/
private theorem twice_up_le (g : V → ℝ) (F : V × V → ℝ)
    (hs : ∀ p, F p.swap = F p) (hp : ∀ p, 0 ≤ F p) :
    2 * ∑ p ∈ directedUpEdges G g, F p ≤
      ∑ p : V × V, if G.Adj p.1 p.2 then F p else 0 := by
  let A (p : V × V) := if G.Adj p.1 p.2 ∧ g p.2 < g p.1 then F p else 0
  have h (p : V × V) : A p + A p.swap ≤ if G.Adj p.1 p.2 then F p else 0 := by
    by_cases ha : G.Adj p.1 p.2
    · rcases lt_trichotomy (g p.2) (g p.1) with hl | he | hl
      · simp [A, ha, G.adj_comm p.2 p.1, hl, not_lt_of_ge hl.le]
      · simpa [A, ha, G.adj_comm p.2 p.1, he] using hp p
      · simp [A, ha, G.adj_comm p.2 p.1, hl, not_lt_of_ge hl.le, hs]
    · simp [A, ha, G.adj_comm p.2 p.1]
  have hh := sum_le_sum (s := univ) (fun p _ => h p)
  rw [sum_add_distrib, sum_swap] at hh
  unfold directedUpEdges
  rw [sum_filter, two_mul]
  exact hh

omit [DecidableEq V] in
private theorem endpoint_sum {d : ℕ} (hreg : G.IsRegularOfDegree d) (g : V → ℝ) :
    (∑ p : V × V, if G.Adj p.1 p.2 then g p.1 ^ 2 + g p.2 ^ 2 else 0) =
      2 * (d : ℝ) * l2Energy g := by
  let A (p : V × V) := if G.Adj p.1 p.2 then g p.1 ^ 2 else 0
  have h (p : V × V) : (if G.Adj p.1 p.2 then g p.1 ^ 2 + g p.2 ^ 2 else 0) =
      A p + A p.swap := by
    by_cases ha : G.Adj p.1 p.2 <;> simp [A, ha, G.adj_comm p.2 p.1]
  have hA : ∑ p, A p = (d : ℝ) * l2Energy g := by
    rw [Fintype.sum_prod_type, l2Energy, mul_sum]
    apply sum_congr rfl
    intro u _
    change (∑ v, if G.Adj u v then g u ^ 2 else 0) = _
    rw [← sum_filter, ← G.neighborFinset_eq_filter]
    simp [hreg u]
  simp_rw [h]
  rw [sum_add_distrib, sum_swap, hA]
  ring

omit [DecidableEq V] in
theorem edge_cauchySchwarz {d : ℕ} (hreg : G.IsRegularOfDegree d) (g : V → ℝ) :
    (∑ p ∈ directedUpEdges G g, (g p.1 ^ 2 - g p.2 ^ 2)) ^ 2 ≤
      2 * (d : ℝ) * dirichletEnergy G g * l2Energy g := by
  let D (p : V × V) := g p.1 - g p.2
  let P (p : V × V) := g p.1 + g p.2
  let U := directedUpEdges G g
  have hD : ∑ p ∈ U, D p ^ 2 ≤ dirichletEnergy G g := by
    have h := twice_up_le G g (fun p => D p ^ 2) (fun p => by dsimp [D]; ring)
      (fun _ => sq_nonneg _)
    rw [Fintype.sum_prod_type] at h
    unfold dirichletEnergy
    dsimp [D] at h
    linarith
  have hP : ∑ p ∈ U, P p ^ 2 ≤ 2 * (d : ℝ) * l2Energy g := by
    calc
      _ ≤ ∑ p ∈ U, 2 * (g p.1 ^ 2 + g p.2 ^ 2) := by
        apply sum_le_sum
        intro p _
        dsimp [P]
        nlinarith [sq_nonneg (g p.1 - g p.2)]
      _ = 2 * ∑ p ∈ U, (g p.1 ^ 2 + g p.2 ^ 2) := (mul_sum ..).symm
      _ ≤ _ := (twice_up_le G g (fun p => g p.1 ^ 2 + g p.2 ^ 2)
        (fun _ => add_comm ..) (fun _ => by positivity)).trans_eq (endpoint_sum G hreg g)
  have he (p : V × V) : g p.1 ^ 2 - g p.2 ^ 2 = D p * P p := by dsimp [D, P]; ring
  simp_rw [he]
  calc
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq U D P
    _ ≤ dirichletEnergy G g * (2 * (d : ℝ) * l2Energy g) :=
      mul_le_mul hD hP (by positivity) (dirichletEnergy_nonneg G g)
    _ = _ := by ring

/-- Among positive-weight layers, one ratio is at most the ratio of weighted totals. -/
private theorem exists_layer_le {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : 0 < ∑ i, w i * a i) :
    ∃ i, 0 < w i ∧ b i * (∑ j, w j * a j) ≤ a i * (∑ j, w j * b j) := by
  by_contra h
  push Not at h
  have hex : ∃ i, 0 < w i := by
    by_contra hz
    push Not at hz
    have he (i : ι) := le_antisymm (hz i) (hw i)
    simp [he] at ha
  obtain ⟨i, hi⟩ := hex
  let A := ∑ j, w j * a j
  let B := ∑ j, w j * b j
  have strict (j : ι) (hj : 0 < w j) : w j * a j * B < w j * b j * A := by
    simpa only [mul_assoc] using mul_lt_mul_of_pos_left (h j hj) hj
  have cmp (j : ι) : w j * a j * B ≤ w j * b j * A := by
    rcases (hw j).eq_or_lt with hz | hp
    · simp [← hz]
    · exact (strict j hp).le
  have ht := sum_lt_sum (s := univ) (fun j _ => cmp j) ⟨i, mem_univ _, strict i hi⟩
  simp only [← sum_mul] at ht
  exact (lt_irrefl (A * B)) (ht.trans_eq (mul_comm B A))

omit [DecidableEq V] in
theorem l2Energy_pos_of_supp {g : V → ℝ} (hs : 0 < (supp g).card) : 0 < l2Energy g := by
  obtain ⟨v, hv⟩ := card_pos.mp hs
  have hp := (mem_filter.mp hv).2
  exact sum_pos' (fun x _ => sq_nonneg (g x)) ⟨v, mem_univ _, pow_pos hp 2⟩

/-- A positive jump in the sorted enumeration yields a cut with the Cheeger bound. -/
theorem exists_sweepCut {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (hs : 0 < (supp g).card)
    (hh : 2 * (supp g).card ≤ Fintype.card V) :
    ∃ k : Fin (Fintype.card V - 1),
      let S := sweepCut (sortedVertices g) (upperIndex k)
      S ∈ validCuts V ∧ (conductance G d S) ^ 2 / 2 ≤ rayleighQuotient G d g := by
  let σ := sortedVertices g
  have hm : Monotone (g ∘ σ) := sortedVertices_monotone g
  have hn : 0 < Fintype.card V := by omega
  let w := layerWeight g σ
  let S (k : Fin (Fintype.card V - 1)) := sweepCut σ (upperIndex k)
  let T := ∑ p ∈ directedUpEdges G g, (g p.1 ^ 2 - g p.2 ^ 2)
  have ha : l2Energy g = ∑ k, w k * ((S k).card : ℝ) := coarea_l2Energy hn hm hg hh
  have hb : T = ∑ k, w k * (boundarySize G (S k) : ℝ) := coarea_edges G hn hm hg hh
  have hw (k : Fin (Fintype.card V - 1)) : 0 ≤ w k := by
    have h : lowerIndex k ≤ upperIndex k := Nat.le_succ _
    exact sub_nonneg.mpr ((sq_le_sq₀ (hg _) (hg _)).2 (hm h))
  have hL := l2Energy_pos_of_supp hs
  obtain ⟨k, hk, hratio⟩ := exists_layer_le w (fun k => ((S k).card : ℝ))
    (fun k => (boundarySize G (S k) : ℝ)) hw (ha ▸ hL)
  rw [← ha, ← hb] at hratio
  have hkpos : 0 < g (σ (upperIndex k)) := by
    by_contra h
    have he := le_antisymm (le_of_not_gt h) (hg (σ (upperIndex k)))
    change 0 < g (σ (upperIndex k)) ^ 2 - g (σ (lowerIndex k)) ^ 2 at hk
    rw [he] at hk
    nlinarith [sq_nonneg (g (σ (lowerIndex k)))]
  have hcut : S k ∈ validCuts V := sweepCut_valid hm hh hkpos
  refine ⟨k, hcut, ?_⟩
  have hC : (0 : ℝ) < (S k).card := by exact_mod_cast ((mem_validCuts _).1 hcut).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hq : conductance G d (S k) ≤ T / (d * l2Energy g) := by
    apply (div_le_div_iff₀ (mul_pos hd' hC) (mul_pos hd' hL)).2
    nlinarith only [mul_le_mul_of_nonneg_left hratio hd'.le]
  have hcn : 0 ≤ conductance G d (S k) := by unfold conductance; positivity
  have hcs : T ^ 2 ≤ 2 * (d : ℝ) * dirichletEnergy G g * l2Energy g := edge_cauchySchwarz G hreg g
  calc
    _ ≤ (T / (d * l2Energy g)) ^ 2 / 2 :=
      div_le_div_of_nonneg_right ((sq_le_sq₀ hcn (hcn.trans hq)).2 hq) (by norm_num)
    _ ≤ _ := by
      unfold rayleighQuotient
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hcs (mul_pos hd' hL).le]

theorem sweepCut_cheeger {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (hs : 0 < (supp g).card)
    (hh : 2 * (supp g).card ≤ Fintype.card V) :
    ∃ S ∈ validCuts V, (conductance G d S) ^ 2 / 2 ≤ rayleighQuotient G d g := by
  obtain ⟨k, hcut, h⟩ := exists_sweepCut G hd hreg hg hs hh
  exact ⟨_, hcut, h⟩

theorem cheeger_half_supported {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (hs : 0 < (supp g).card)
    (hh : 2 * (supp g).card ≤ Fintype.card V) :
    (cheegerConstant G d) ^ 2 / 2 ≤ rayleighQuotient G d g := by
  obtain ⟨S, hm, hq⟩ := sweepCut_cheeger G hd hreg hg hs hh
  obtain ⟨hs', hh'⟩ := (mem_validCuts _).1 hm
  have hc := cheegerConstant_le G d S hs' hh'
  have hz := cheegerConstant_nonneg G d
  exact (div_le_div_of_nonneg_right ((sq_le_sq₀ hz (hz.trans hc)).2 hc) (by norm_num)).trans hq

def medianIndex (n : ℕ) (hn : 0 < n) : Fin n := ⟨n / 2, by omega⟩

def median (f : V → ℝ) (hn : 0 < Fintype.card V) : ℝ :=
  f (sortedVertices f (medianIndex _ hn))

def fPlus (f : V → ℝ) (m : ℝ) (v : V) : ℝ := max (f v - m) 0

def fMinus (f : V → ℝ) (m : ℝ) (v : V) : ℝ := max (m - f v) 0

omit [DecidableEq V] in
/-- Ranks strictly above and strictly below the median each contain at most half the vertices. -/
theorem median_supports (f : V → ℝ) (hn : 0 < Fintype.card V) :
    2 * (supp (fPlus f (median f hn))).card ≤ Fintype.card V ∧
    2 * (supp (fMinus f (median f hn))).card ≤ Fintype.card V := by
  let σ := sortedVertices f
  let j := medianIndex _ hn
  have hm : Monotone (f ∘ σ) := sortedVertices_monotone f
  have hp : (supp (fPlus f (median f hn))).card ≤ (Ioi j).card := by
    apply card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
    intro v hv
    have h : f (σ j) < f v := by simpa [supp, fPlus, median, σ, j] using hv
    apply mem_Ioi.mpr
    by_contra h'
    have hl := hm (le_of_not_gt h')
    exact h.not_ge (by simpa using hl)
  have hq : (supp (fMinus f (median f hn))).card ≤ (Iio j).card := by
    apply card_le_card_of_injOn σ.symm _ σ.symm.injective.injOn
    intro v hv
    have h : f v < f (σ j) := by simpa [supp, fMinus, median, σ, j] using hv
    apply mem_Iio.mpr
    by_contra h'
    have hl := hm (le_of_not_gt h')
    exact h.not_ge (by simpa using hl)
  rw [Fin.card_Ioi] at hp
  rw [Fin.card_Iio] at hq
  dsimp [j, medianIndex] at hp hq
  omega

omit [Fintype V] [DecidableEq V] in
theorem edge_contraction (f : V → ℝ) (m : ℝ) (u v : V) :
    (fPlus f m u - fPlus f m v) ^ 2 + (fMinus f m u - fMinus f m v) ^ 2 ≤
      (f u - f v) ^ 2 := by
  by_cases hu : m ≤ f u <;> by_cases hv : m ≤ f v
  · simp [fPlus, fMinus, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv),
      max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv)]
  · have hv' := le_of_not_ge hv
    simp only [fPlus, fMinus, max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hv'),
      max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hv')]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv')]
  · have hu' := le_of_not_ge hu
    simp only [fPlus, fMinus, max_eq_left (sub_nonneg.mpr hu'), max_eq_left (sub_nonneg.mpr hv),
      max_eq_right (sub_nonpos.mpr hu'), max_eq_right (sub_nonpos.mpr hv)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv)]
  · have hu' := le_of_not_ge hu
    have hv' := le_of_not_ge hv
    simp only [fPlus, fMinus, max_eq_left (sub_nonneg.mpr hu'), max_eq_left (sub_nonneg.mpr hv'),
      max_eq_right (sub_nonpos.mpr hu'), max_eq_right (sub_nonpos.mpr hv')]
    nlinarith

omit [DecidableEq V] in
theorem truncations_dirichletEnergy (f : V → ℝ) (m : ℝ) :
    dirichletEnergy G (fPlus f m) + dirichletEnergy G (fMinus f m) ≤ dirichletEnergy G f := by
  unfold dirichletEnergy
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro u _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  by_cases h : G.Adj u v
  · simpa only [ite_eq_left h] using edge_contraction f m u v
  · simp [h]

omit [DecidableEq V] in
theorem truncations_l2Energy (f : V → ℝ) (m : ℝ) :
    l2Energy (fPlus f m) + l2Energy (fMinus f m) = l2Energy (fun v => f v - m) := by
  unfold l2Energy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  rcases le_total m (f v) with h | h <;>
    simp [fPlus, fMinus, max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
  ring

omit [DecidableEq V] in
theorem shift_l2Energy_of_sum_zero (f : V → ℝ) (m : ℝ) (hz : ∑ v, f v = 0) :
    l2Energy (fun v => f v - m) = l2Energy f + (Fintype.card V : ℝ) * m ^ 2 := by
  have h (v : V) : (f v - m) ^ 2 = f v ^ 2 - f v * (2 * m) + m ^ 2 := by ring
  simp only [l2Energy, h, sum_add_distrib, sum_sub_distrib, ← sum_mul, hz, zero_mul,
    sub_zero, sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq V] in
theorem shift_l2Energy_ge (f : V → ℝ) (m : ℝ) (hz : ∑ v, f v = 0) :
    l2Energy f ≤ l2Energy (fun v => f v - m) := by
  rw [shift_l2Energy_of_sum_zero f m hz]
  exact le_add_of_nonneg_right (by positivity)

/-- The homogeneous estimate also covers the identically zero truncation. -/
private theorem half_supported_energy {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    {g : V → ℝ} (hg : ∀ v, 0 ≤ g v) (hh : 2 * (supp g).card ≤ Fintype.card V) :
    (cheegerConstant G d ^ 2 / 2 * d) * l2Energy g ≤ dirichletEnergy G g := by
  by_cases hs : 0 < (supp g).card
  · have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have h := cheeger_half_supported G hd hreg hg hs hh
    rw [mul_assoc]
    exact (le_div_iff₀ (mul_pos hd' (l2Energy_pos_of_supp hs))).1 h
  · have he : supp g = ∅ := card_eq_zero.mp (Nat.eq_zero_of_not_pos hs)
    have hz (v : V) : g v = 0 := by
      apply le_antisymm _ (hg v)
      by_contra hp
      have hmem : v ∈ supp g := mem_filter.mpr ⟨mem_univ _, lt_of_not_ge hp⟩
      simp [he] at hmem
    have hL : l2Energy g = 0 := by simp [l2Energy, hz]
    simpa [hL] using dirichletEnergy_nonneg G g

/-- Adding the two half-support estimates bounds the Rayleigh quotient of a mean-zero function. -/
theorem hardCheeger {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (f : V → ℝ) (hz : ∑ v, f v = 0) (hL : 0 < l2Energy f) :
    cheegerConstant G d ^ 2 / 2 ≤ rayleighQuotient G d f := by
  have hn : 0 < Fintype.card V := by
    by_contra h
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos h)
    simp [l2Energy] at hL
  let m := median f hn
  obtain ⟨hp, hq⟩ := median_supports f hn
  have h₁ := half_supported_energy G hd hreg (g := fPlus f m) (fun _ => le_max_right ..) hp
  have h₂ := half_supported_energy G hd hreg (g := fMinus f m) (fun _ => le_max_right ..) hq
  have h := (add_le_add h₁ h₂).trans (truncations_dirichletEnergy G f m)
  rw [← mul_add, truncations_l2Energy] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply (le_div_iff₀ (mul_pos hd' hL)).2
  rw [← mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_left (shift_l2Energy_ge f m hz) (by positivity)) h

/-- Two-sided Cheeger inequality for an attained variational gap of the combinatorial Laplacian. -/
theorem discreteCheeger {d : ℕ} (hd : 1 ≤ d) (hn : 2 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree d) (gap : ℝ)
    (hl : ∀ f : V → ℝ, ∑ v, f v = 0 → gap * l2Energy f ≤ dirichletEnergy G f)
    (hu : ∃ f : V → ℝ, (∑ v, f v) = 0 ∧ 0 < l2Energy f ∧
      dirichletEnergy G f ≤ gap * l2Energy f) :
    cheegerConstant G d ^ 2 / 2 ≤ gap / d ∧ gap / d ≤ 2 * cheegerConstant G d := by
  obtain ⟨f, hz, hL, he⟩ := hu
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  constructor
  · apply (hardCheeger G hd hreg f hz hL).trans
    apply (div_le_div_iff₀ (mul_pos hd' hL) hd').2
    nlinarith only [mul_le_mul_of_nonneg_right he hd'.le]
  · have h := easyCheeger G hd hn gap hl
    rw [div_le_iff₀ (by positivity)] at h
    apply (div_le_iff₀ hd').2
    linarith

/-- The cycle with edges between consecutive residues modulo four. -/
abbrev cycle4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

theorem cycle4_regular : cycle4.IsRegularOfDegree 2 :=
  fun _ => SimpleGraph.cycleGraph_degree_three_le (n := 1)

private theorem sum_four (f : Fin 4 → ℝ) :
    ∑ v, f v = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem cycle4_energy (f : Fin 4 → ℝ) :
    dirichletEnergy cycle4 f = (f 0 - f 1) ^ 2 + (f 1 - f 2) ^ 2 +
      (f 2 - f 3) ^ 2 + (f 3 - f 0) ^ 2 := by
  simp +decide only [dirichletEnergy, sum_four, ite_true, ite_false]
  ring

theorem cycle4_gap_lower (f : Fin 4 → ℝ) (hz : ∑ v, f v = 0) :
    2 * l2Energy f ≤ dirichletEnergy cycle4 f := by
  rw [sum_four] at hz
  have h₃ : f 3 = -(f 0 + f 1 + f 2) := by linarith
  rw [cycle4_energy, l2Energy, sum_four, h₃]
  nlinarith [sq_nonneg (f 0 + f 2)]

theorem cycle4_gap_attained :
    ∃ f : Fin 4 → ℝ, (∑ v, f v) = 0 ∧ 0 < l2Energy f ∧
      dirichletEnergy cycle4 f = 2 * l2Energy f := by
  let f (v : Fin 4) : ℝ := if v = 0 then 1 else if v = 2 then -1 else 0
  refine ⟨f, ?_⟩
  norm_num [cycle4_energy, l2Energy, sum_four, f]

theorem cycle4_cheegerConstant : cheegerConstant cycle4 2 = 1 / 2 := by
  apply le_antisymm
  · let S : Finset (Fin 4) := {0, 1}
    have hS : S.card = 2 := by decide
    have hB : boundarySize cycle4 S = 2 := by decide
    have hc := cheegerConstant_le cycle4 2 S (by omega) (by rw [hS]; decide)
    norm_num [conductance, hB, hS] at hc ⊢
    exact hc
  · have h := easyCheeger cycle4 (d := 2) (by decide) (by decide) 2 cycle4_gap_lower
    norm_num at h ⊢
    linarith

theorem cycle4_two_sided :
    cheegerConstant cycle4 2 ^ 2 / 2 ≤ (2 : ℝ) / 2 ∧
      (2 : ℝ) / 2 ≤ 2 * cheegerConstant cycle4 2 := by
  obtain ⟨f, hz, hp, he⟩ := cycle4_gap_attained
  have h := discreteCheeger cycle4 (d := 2) (by decide) (by decide) cycle4_regular
    2 cycle4_gap_lower ⟨f, hz, hp, he.le⟩
  simpa only [Nat.cast_ofNat] using h

end DiscreteCheegerInequalityCore
