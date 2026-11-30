import Erdos610.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The forward recoloring in Algorithm 1 of Joret–Micek–Reed–Smid,
and the domain of the assignment that their Lemma 7 proposes to record. -/

namespace Erdos610

variable {V C : Type*} (G : SimpleGraph V)

/-- `none` denotes a blank. -/
def IsPartialCliqueColoring (σ : V → Option C) : Prop :=
  ∀ (K : Finset V), Maximal G.IsClique (K : Set V) → 2 ≤ K.card →
    ∀ c : C, ¬ ∀ x ∈ K, σ x = some c

/-- Membership in the list defined using the exterior of the open neighborhood. -/
def InRecolorList (σ : V → Option C) (v u : V) (a : Option C) : Prop :=
  a = none ∨ ∀ x, G.Adj u x → ¬ G.Adj v x → σ x ≠ a

/-- A possible joint assignment of the independent choices in Algorithm 1. -/
def RecolorsAt (σ τ : V → Option C) (v : V) : Prop :=
  (∀ x, ¬ G.Adj v x → τ x = σ x) ∧
    ∀ u, G.Adj v u → InRecolorList G σ v u (τ u)

/-- Forward resampling preserves partial clique colorings. A monochromatic
clique meeting both parts would violate an exterior list restriction. -/
theorem RecolorsAt.preserves [Fintype V] {σ τ : V → Option C} {v : V}
    (step : RecolorsAt G σ τ v) (valid : IsPartialCliqueColoring G σ) :
    IsPartialCliqueColoring G τ := by
  classical
  intro K hK hk c hmono
  by_cases h : ∃ u ∈ K, G.Adj v u
  · obtain ⟨u, hu, hvu⟩ := h
    have hext : ∀ x ∈ K, G.Adj v x := by
      intro x hx
      by_contra hout
      have hux : u ≠ x := fun e ↦ hout (e ▸ hvu)
      rcases step.2 u hvu with blank | ok
      · simp [hmono u hu] at blank
      · exact ok x (hK.prop hu hx hux) hout
          ((step.1 x hout).symm.trans ((hmono x hx).trans (hmono u hu).symm))
    exact neighborhood_avoids G v K hK hk fun x hx ↦
      (G.mem_neighborFinset _ _).mpr (hext x hx)
  · exact valid K hK hk c fun x hx ↦
      (step.1 x (fun hadj ↦ h ⟨x, hx, hadj⟩)).symm.trans (hmono x hx)

namespace RecolorExample

open scoped Classical

/-- Two cliques sharing the hub, the inner vertices and the padding. The
center belongs only to the first clique and the guards only to the second. -/
inductive Vertex (q m : ℕ)
  | center | hub | inner (c : Fin q) | guard (c : Fin q) | padding (i : Fin m)
  deriving DecidableEq, Fintype

open Vertex
variable {q m : ℕ}

private def isGuard : Vertex q m → Prop
  | .guard _ => True
  | _ => False

private def graph (q m : ℕ) : SimpleGraph (Vertex q m) where
  Adj a b := a ≠ b ∧ ¬ (a = center ∧ isGuard b) ∧ ¬ (b = center ∧ isGuard a)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def before : Vertex q m → Option (Fin q)
  | .inner c | .guard c => some c
  | _ => none

/-- A blank universal hub certifies the partial coloring. After an allowed
resampling from the all-blank state, every color occurs in the center's
neighborhood, yet every new list there consists solely of the blank. -/
theorem old_assignment_outside_lists (q m : ℕ) (hq : 0 < q) :
    ∃ (G : SimpleGraph (Vertex q m)) (v w : Vertex q m) (σ : Vertex q m → Option (Fin q)),
      G.maxDegree = 2*q + m + 1 ∧ G.degree w = G.maxDegree ∧ G.Adj w v ∧
      RecolorsAt G (fun _ ↦ none) σ w ∧ IsPartialCliqueColoring G σ ∧
      (∀ c, ∃ u, G.Adj v u ∧ σ u = some c) ∧
      (∀ u, G.Adj v u → ∀ a, InRecolorList G σ v u a ↔ a = none) ∧
      ¬ (∀ u, G.Adj v u → InRecolorList G σ v u (σ u)) := by
  let G := graph q m
  let σ := @before q m
  have hubAdj (x : Vertex q m) (hx : x ≠ hub) : G.Adj hub x := by
    exact ⟨Ne.symm hx, by simp, by simp [isGuard]⟩
  have step : RecolorsAt G (fun _ ↦ none) σ hub := by
    constructor
    · intro x hx
      have : x = hub := by_contra fun h ↦ hx (hubAdj x h)
      simp [this, σ, before]
    · intro u _
      cases e : σ u with
      | none => exact Or.inl rfl
      | some c => exact Or.inr (by simp)
  have emptyValid : IsPartialCliqueColoring G (fun _ ↦ (none : Option (Fin q))) := by
    intro K _ hk c h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
    simpa using h x hx
  have allColors (c : Fin q) : ∃ u, G.Adj center u ∧ σ u = some c :=
    ⟨inner c, by simp [G, graph, isGuard], rfl⟩
  have onlyBlank (u : Vertex q m) (hu : G.Adj center u) (a : Option (Fin q)) :
      InRecolorList G σ center u a ↔ a = none := by
    refine ⟨?_, Or.inl⟩
    rintro (ha | h)
    · exact ha
    · cases a with
      | none => rfl
      | some c =>
        have hug : G.Adj u (guard c) := by
          cases u <;> simp_all [G, graph, isGuard]
        exact False.elim (h (guard c) hug (by simp [G, graph, isGuard]) rfl)
  have cardV : Fintype.card (Vertex q m) = 2*q + m + 2 := by
    rw [← Fintype.card_congr (proxy_equiv% (Vertex q m))]
    simp
    omega
  have hh := (G.degree_eq_card_sub_one hub).mpr (fun _ h ↦ hubAdj _ h.symm)
  have hdegree : G.maxDegree = 2*q + m + 1 := by
    have : Nonempty (Vertex q m) := ⟨hub⟩
    have lower := G.degree_le_maxDegree hub
    have upper := G.maxDegree_lt_card_verts
    omega
  refine ⟨G, center, hub, σ, hdegree, by omega, hubAdj center (by simp),
    step, step.preserves G emptyValid, allColors, onlyBlank, ?_⟩
  intro h
  obtain ⟨u, hu, hc⟩ := allColors ⟨0, hq⟩
  have := (onlyBlank u hu _).mp (h u hu)
  simp [hc] at this

private noncomputable def unusedColors {V : Type*} {q : ℕ} (G : SimpleGraph V)
    (σ : V → Option (Fin q)) (v : V) : Finset (Fin q) :=
  Finset.univ.filter (fun c ↦ ∀ u, G.Adj v u → σ u ≠ some c)

private theorem mem_unusedColors {V : Type*} {q : ℕ} (G : SimpleGraph V)
    (σ : V → Option (Fin q)) (v : V) (c : Fin q) :
    c ∈ unusedColors G σ v ↔ ∀ u, G.Adj v u → σ u ≠ some c := by simp [unusedColors]

/-- Flaw B counts the blank and every ordinary color absent from the open neighborhood. -/
def BFlaw {V : Type*} {q : ℕ} (G : SimpleGraph V) (σ : V → Option (Fin q))
    (v : V) (L : ℝ) : Prop :=
  1 + ((unusedColors G σ v).card : ℝ) < L

/-- Flaw Z sums, for each available ordinary color, the number of blank
neighbors at which that color is available. -/
def ZFlaw {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V) (σ : V → Option (Fin q))
    (v : V) (L : ℝ) : Prop :=
  L * (1 + ((unusedColors G σ v).card : ℝ)) / 10 <
    ∑ c ∈ unusedColors G σ v,
      (((G.neighborFinset v).filter (fun u ↦ σ u = none ∧ c ∈ unusedColors G σ u)).card : ℝ)

private theorem initial_zFlaw_iff {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (w : V) (L : ℝ) :
    ZFlaw G (fun _ ↦ (none : Option (Fin q))) w L ↔ L*(1+q)/10 < q * (G.degree w : ℝ) := by
  simp [ZFlaw, unusedColors, SimpleGraph.card_neighborFinset_eq_degree]

private theorem no_zFlaw_of_blank_lists {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    {σ τ : V → Option (Fin q)} {v : V} {L : ℝ} (hL : 0 ≤ L) (step : RecolorsAt G σ τ v)
    (onlyBlank : ∀ u, G.Adj v u → ∀ a, InRecolorList G σ v u a ↔ a = none) :
    ¬ ZFlaw G τ v L := by
  have hempty (c : Fin q) : ((G.neighborFinset v).filter
      (fun u ↦ τ u = none ∧ c ∈ unusedColors G τ u)) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu hav
    have hlist : InRecolorList G σ v u (some c) := by
      right
      intro x hux hx
      rw [← step.1 x hx]
      exact (mem_unusedColors G τ u c).mp hav.2 x hux
    exact Option.some_ne_none _ ((onlyBlank u ((G.mem_neighborFinset ..).mp hu) _).mp hlist)
  simp only [ZFlaw, hempty, Finset.card_empty, Nat.cast_zero, Finset.sum_const_zero, not_lt]
  positivity

/-- At the paper's actual palette size and threshold for 0 < ε ≤ 1, and for
every degree at least 1024, the old state has flaw B but no assignment
from the modified lists at the center has either flaw. The old state
therefore has no index in the log of Lemma 7. -/
theorem missing_log_index (D : ℕ) (hD : 1024 ≤ D) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    let q := ⌊(1+ε)*D / Real.log D⌋₊
    let V := Vertex q (D - (2*q + 1))
    ∃ (G : SimpleGraph V) (v w : V) (σ : V → Option (Fin q)),
      G.maxDegree = D ∧ G.Adj w v ∧
      ZFlaw G (fun _ ↦ (none : Option (Fin q))) w ((D : ℝ)^(ε/2)) ∧
      RecolorsAt G (fun _ ↦ none) σ w ∧ IsPartialCliqueColoring G σ ∧
      BFlaw G σ v ((D : ℝ)^(ε/2)) ∧
      (¬ ∀ u, G.Adj v u → InRecolorList G σ v u (σ u)) ∧
      ∀ τ, RecolorsAt G σ τ v →
        ¬ BFlaw G τ v ((D : ℝ)^(ε/2)) ∧ ¬ ZFlaw G τ v ((D : ℝ)^(ε/2)) := by
  intro q V
  have hd : (1024 : ℝ) ≤ D := by exact_mod_cast hD
  have hdpos : (0 : ℝ) < D := by linarith
  have hlog : 5 ≤ Real.log D := by
    have hh := Real.log_le_log (by norm_num : (0 : ℝ) < 2^10)
      (show (2 : ℝ)^10 ≤ D by norm_num; exact hD)
    rw [Real.log_pow] at hh
    have htwo := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at hh htwo
    linarith
  have hlpos : 0 < Real.log D := by linarith
  have hsq := Real.sq_sqrt hdpos.le
  have hspos := Real.sqrt_pos.mpr hdpos
  have hslog : Real.log D ≤ Real.sqrt D := by
    have hh := Real.log_le_sub_one_of_pos (half_pos hspos)
    rw [Real.log_div hspos.ne' (by norm_num), Real.log_sqrt hdpos.le] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hscale : Real.sqrt D ≤ (1+ε)*D / Real.log D := by
    apply (le_div_iff₀ hlpos).mpr
    nlinarith [mul_le_mul_of_nonneg_left hslog hspos.le, mul_pos hε hdpos]
  have hf : (1+ε)*D / Real.log D < q+1 := Nat.lt_floor_add_one _
  have hroot : 1 < (D : ℝ)^(ε/2) := Real.one_lt_rpow (by linarith) (half_pos hε)
  have hthreshold : (D : ℝ)^(ε/2) ≤ Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hq : 0 < q := by
    by_contra! hz
    have he : q = 0 := by omega
    rw [he] at hf
    norm_num at hf
    linarith
  have hpalette : 2*q + 1 ≤ D := by
    have hf' : (q : ℝ) ≤ (1+ε)*D / Real.log D := Nat.floor_le (by positivity)
    have hh := (le_div_iff₀ hlpos).mp hf'
    have hcap : 2*(q : ℝ)+1 ≤ D := by
      nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg q),
        mul_le_mul_of_nonneg_right hε₁ hdpos.le]
    exact_mod_cast hcap
  obtain ⟨G, v, w, σ, hdegree, hw, hwv, step, valid, allColors, onlyBlank, hold⟩ :=
    old_assignment_outside_lists q (D - (2*q + 1)) hq
  have heq : G.maxDegree = D := by omega
  refine ⟨G, v, w, σ, heq, hwv, ?_, step, valid, ?_, hold, ?_⟩
  · apply (initial_zFlaw_iff G w _).mpr
    rw [hw, heq]
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have hrootD : Real.sqrt D ≤ D := Real.sqrt_le_self_iff.mpr
      (Or.inr (by linarith only [hd]))
    have hprod := mul_le_mul (hthreshold.trans hrootD) (show 1+(q : ℝ) ≤ 2*q by linarith only [hq'])
      (by positivity) hdpos.le
    nlinarith only [hprod, mul_pos (show (0 : ℝ) < q by linarith only [hq']) hdpos]
  · have hempty : unusedColors G σ v = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      obtain ⟨u, hu, he⟩ := allColors c
      exact (mem_unusedColors G σ v c).mp hc u hu he
    unfold BFlaw
    rw [hempty]
    simpa using hroot
  · intro τ hτ
    refine ⟨?_, no_zFlaw_of_blank_lists G (by positivity) hτ onlyBlank⟩
    have hall (c : Fin q) (u) (hu : G.Adj v u) : τ u ≠ some c := by
      rw [(onlyBlank u hu _).mp (hτ.2 u hu)]
      simp
    have huniv : unusedColors G τ v = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun c ↦ (mem_unusedColors G τ v c).mpr (hall c)
    unfold BFlaw
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    linarith only [hthreshold, hscale, hf]

end RecolorExample
end Erdos610
