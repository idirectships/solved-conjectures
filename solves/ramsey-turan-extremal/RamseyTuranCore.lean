import Mathlib

/-!
# Four-cycles and finite Ramsey numbers

An ordered pair of distinct endpoints determines at most one cherry in a
four-cycle-free graph. Counting these pairs and applying Cauchy–Schwarz gives
the extremal inequality. The Ramsey bounds use vertex neighborhoods, degree
parity, and three explicit cyclic graphs.
-/

set_option relaxedAutoImplicit false
set_option pp.unicode.fun true

namespace RamseyTuranCore

open Finset SimpleGraph
open scoped BigOperators

def IsC4Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

def AtMostOneCommonNeighbor {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u w x y : V, u ≠ w → G.Adj u x → G.Adj w x → G.Adj u y → G.Adj w y → x = y

theorem isC4Free_iff {V : Type*} {G : SimpleGraph V} :
    IsC4Free G ↔ AtMostOneCommonNeighbor G := by
  constructor
  · intro h u w x y huw hux hwx huy hwy
    by_contra hxy
    exact h ⟨u, x, w, y, hux.ne, huw, huy.ne, hwx.ne.symm, hxy, hwy.ne,
      hux, hwx.symm, hwy, huy.symm⟩
  · rintro h ⟨a, b, c, d, _, hac, _, _, hbd, _, hab, hbc, hcd, hda⟩
    exact hbd (h a c b d hac hab hbc.symm hda.symm hcd)

section Extremal

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem cherry_bound (h : IsC4Free G) :
    ∑ v : V, G.degree v * (G.degree v - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  classical
  let P (v : V) := (G.neighborFinset v).offDiag
  have hd : (Set.univ : Set V).PairwiseDisjoint P := by
    intro v _ w _ hvw
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨hv₁, hv₂, hn⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hw₁, hw₂, _⟩ := Finset.mem_offDiag.mp hq
    exact hvw (isC4Free_iff.mp h p.1 p.2 v w hn
      ((G.mem_neighborFinset _ _).mp hv₁).symm ((G.mem_neighborFinset _ _).mp hv₂).symm
      ((G.mem_neighborFinset _ _).mp hw₁).symm ((G.mem_neighborFinset _ _).mp hw₂).symm)
  calc
    _ = ∑ v : V, (P v).card := by
      simp [P, Finset.offDiag_card, Nat.mul_sub]
    _ = (univ.biUnion P).card := by
      exact (Finset.card_biUnion (by simpa only [Finset.coe_univ] using hd)).symm
    _ ≤ (univ : Finset V).offDiag.card := Finset.card_le_card (by
      intro p hp
      obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hp
      exact Finset.offDiag_mono (Finset.subset_univ _) hv)
    _ = _ := by simp [Finset.offDiag_card, Nat.mul_sub]

theorem kst_nat (h : IsC4Free G) :
    4 * G.edgeFinset.card ^ 2 ≤ Fintype.card V ^ 2 * (Fintype.card V - 1) +
      2 * G.edgeFinset.card * Fintype.card V := by
  have hs : (∑ v : V, G.degree v) ^ 2 ≤ Fintype.card V * ∑ v : V, G.degree v ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V) (fun _ => 1) (fun v => G.degree v)
  have splitDeg (d : ℕ) : d ^ 2 = d * (d - 1) + d := by
    cases d with
    | zero => decide
    | succ d => rw [Nat.succ_sub_one]; ring
  have hsum : (∑ v : V, G.degree v ^ 2) =
      (∑ v : V, G.degree v * (G.degree v - 1)) + 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun v _ => splitDeg (G.degree v))
  rw [hsum, G.sum_degrees_eq_twice_card_edges] at hs
  calc
    _ = (2 * G.edgeFinset.card) ^ 2 := by ring
    _ ≤ _ := hs
    _ ≤ Fintype.card V * (Fintype.card V * (Fintype.card V - 1) + 2 * G.edgeFinset.card) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (cherry_bound G h) _)
    _ = _ := by ring

theorem kst_int (h : IsC4Free G) (hn : 1 ≤ Fintype.card V) :
    2 * (G.edgeFinset.card : ℤ) * (2 * (G.edgeFinset.card : ℤ) - (Fintype.card V : ℤ)) ≤
      (Fintype.card V : ℤ) ^ 2 * ((Fintype.card V : ℤ) - 1) := by
  have hb := kst_nat G h
  zify [hn] at hb
  linarith only [hb]

omit [DecidableEq V] in
theorem edges_of_card_zero (hn : Fintype.card V = 0) : G.edgeFinset.card = 0 := by
  have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
  have hh := G.sum_degrees_eq_twice_card_edges
  have hz : (∑ v : V, G.degree v) = 0 := by simp
  rw [hz] at hh
  omega

theorem kst_real (h : IsC4Free G) (hn : 1 ≤ Fintype.card V) :
    (G.edgeFinset.card : ℝ) ≤ (Fintype.card V : ℝ) / 4 *
      (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
  let n : ℝ := Fintype.card V
  let e : ℝ := G.edgeFinset.card
  have hn' : 1 ≤ n := by
    dsimp only [n]
    exact_mod_cast hn
  have hb : 2 * e * (2 * e - n) ≤ n ^ 2 * (n - 1) := by
    dsimp only [e, n]
    exact_mod_cast kst_int G h hn
  let t := Real.sqrt (4 * n - 3)
  have ht : t ^ 2 = 4 * n - 3 := Real.sq_sqrt (by linarith)
  have hsq : (4 * e - n) ^ 2 ≤ (n * t) ^ 2 := by
    rw [mul_pow, ht]
    nlinarith only [hb]
  have hnt : 0 ≤ n * t := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  change e ≤ n / 4 * (1 + t)
  nlinarith only [le_of_sq_le_sq hsq hnt]

end Extremal

/-- A clique of prescribed finite size. -/
abbrev HasClique {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ A : Finset V, A.card = k ∧ G.IsClique (A : Set V)

def HasRamseyProperty (N r s : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasClique G r ∨ HasClique Gᶜ s

theorem clique_compl_iff_indep {V : Type*} (G : SimpleGraph V) (S : Set V) :
    Gᶜ.IsClique S ↔ G.IsIndepSet S := by simp

theorem hasRamseyProperty_symm {N r s : ℕ} (h : HasRamseyProperty N r s) :
    HasRamseyProperty N s r := by
  intro G
  simpa only [compl_compl] using (h Gᶜ).symm

private theorem mapClique {U V : Type*} {G : SimpleGraph U} {H : SimpleGraph V}
    (f : U ↪ V) (hf : ∀ {x y}, G.Adj x y → H.Adj (f x) (f y))
    {A : Finset U} (hA : G.IsClique (A : Set U)) : H.IsClique (A.map f : Set V) := by
  intro x hx y hy hxy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
  exact hf (hA hi hj (fun e => hxy (congrArg f e)))

private theorem restrictRamsey {N r s M : ℕ} (h : HasRamseyProperty N r s)
    (G : SimpleGraph (Fin M)) (S : Finset (Fin M)) (hs : N ≤ S.card) :
    (∃ A ⊆ S, A.card = r ∧ G.IsClique (A : Set (Fin M))) ∨
    (∃ B ⊆ S, B.card = s ∧ Gᶜ.IsClique (B : Set (Fin M))) := by
  let f := (S.orderEmbOfCardLe hs).toEmbedding
  have sub (A : Finset (Fin N)) : A.map f ⊆ S := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
    exact S.orderEmbOfCardLe_mem hs i
  rcases h (G.comap f) with ⟨A, hc, hA⟩ | ⟨A, hc, hA⟩
  · exact Or.inl ⟨A.map f, sub A, (Finset.card_map _).trans hc, mapClique (G := G.comap f) f (fun e => e) hA⟩
  · exact Or.inr ⟨A.map f, sub A, (Finset.card_map _).trans hc,
      mapClique (G := (G.comap f)ᶜ) (H := Gᶜ) f (fun e => ⟨f.injective.ne e.1, e.2⟩) hA⟩

theorem hasRamseyProperty_mono {N r s M : ℕ} (h : HasRamseyProperty N r s) (hm : N ≤ M) :
    HasRamseyProperty M r s := by
  intro G
  rcases restrictRamsey h G univ (by simpa using hm) with ⟨A, _, ha⟩ | ⟨B, _, hb⟩
  · exact Or.inl ⟨A, ha⟩
  · exact Or.inr ⟨B, hb⟩

theorem hasRamseyProperty_two_right (r : ℕ) : HasRamseyProperty r r 2 := by
  classical
  intro G
  by_cases hedge : ∃ a b : Fin r, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a, b, hab, h⟩ := hedge
    exact Or.inr ⟨{a, b}, by simp [hab], by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      exact fun _ => ⟨hab, h⟩⟩
  · refine Or.inl ⟨univ, by simp, ?_⟩
    intro a _ b _ hab
    by_contra h
    exact hedge ⟨a, b, hab, h⟩

theorem hasRamseyProperty_two_left (s : ℕ) : HasRamseyProperty s 2 s :=
  hasRamseyProperty_symm (hasRamseyProperty_two_right s)

private theorem neighborhood_step {N b r s : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (v : Fin N) (hb : HasRamseyProperty b r (s + 1))
    (hd : b ≤ G.degree v) : HasClique G (r + 1) ∨ HasClique Gᶜ (s + 1) := by
  rcases restrictRamsey hb G (G.neighborFinset v) (by simpa using hd) with
    ⟨A, hA, hc, hcl⟩ | ⟨B, _, hB⟩
  · have adj : ∀ x ∈ A, G.Adj v x := fun _ hx => (G.mem_neighborFinset _ _).mp (hA hx)
    have hv : v ∉ A := fun hx => (adj v hx).ne rfl
    exact Or.inl ⟨insert v A, by simp [hv, hc], by
      rw [Finset.coe_insert]
      exact hcl.insert (fun x hx _ => adj x hx)⟩
  · exact Or.inr ⟨B, hB⟩

private theorem small_degrees {N a b r s : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (ha : HasRamseyProperty a (r + 1) s)
    (hb : HasRamseyProperty b r (s + 1))
    (bad : ¬ (HasClique G (r + 1) ∨ HasClique Gᶜ (s + 1))) (v : Fin N) :
    G.degree v < b ∧ N - 1 - G.degree v < a := by
  classical
  constructor
  · by_contra! hd
    exact bad (neighborhood_step G v hb hd)
  · by_contra! hd
    have hdc : a ≤ Gᶜ.degree v := by simpa only [G.degree_compl, Fintype.card_fin] using hd
    have hc := neighborhood_step Gᶜ v (hasRamseyProperty_symm ha) hdc
    exact bad (by simpa only [compl_compl] using hc.symm)

/-- The positive total excludes the empty graph with both input sizes zero. -/
theorem hasRamseyProperty_step {a b r s : ℕ} (ha : HasRamseyProperty a (r + 1) s)
    (hb : HasRamseyProperty b r (s + 1)) (hn : 0 < a + b := by omega) :
    HasRamseyProperty (a + b) (r + 1) (s + 1) := by
  classical
  intro G
  by_contra bad
  obtain ⟨hd, hc⟩ := small_degrees G ha hb bad ⟨0, hn⟩
  omega

theorem hasRamseyProperty_step_even {a b r s : ℕ} (ha : HasRamseyProperty a (r + 1) s)
    (hb : HasRamseyProperty b r (s + 1)) (ea : Even a) (eb : Even b)
    (hn : 0 < a + b := by omega) : HasRamseyProperty (a + b - 1) (r + 1) (s + 1) := by
  classical
  obtain ⟨i, rfl⟩ := ea
  obtain ⟨j, rfl⟩ := eb
  intro G
  by_contra bad
  have bounds := small_degrees G ha hb bad
  have hpos : 0 < i + i + (j + j) - 1 := by omega
  obtain ⟨hd, hc⟩ := bounds ⟨0, hpos⟩
  have reg (v) : G.degree v = j + j - 1 := by
    obtain ⟨hv, hw⟩ := bounds v
    omega
  have hh := G.sum_degrees_eq_twice_card_edges
  simp only [reg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  have hj : j + j - 1 = 2 * (j - 1) + 1 := by omega
  have hn' : i + i + (j + j) - 1 = 2 * (i + j - 1) + 1 := by omega
  have parity := (congrArg₂ (· * ·) hn' hj).symm.trans hh
  ring_nf at parity
  omega

theorem ramsey_3_3_upper : HasRamseyProperty 6 3 3 :=
  hasRamseyProperty_step (hasRamseyProperty_two_right 3) (hasRamseyProperty_two_left 3)

theorem ramsey_3_4_upper : HasRamseyProperty 9 3 4 :=
  hasRamseyProperty_symm (hasRamseyProperty_step_even (hasRamseyProperty_two_right 4)
    ramsey_3_3_upper ⟨2, rfl⟩ ⟨3, rfl⟩)

theorem ramsey_4_4_upper : HasRamseyProperty 18 4 4 :=
  hasRamseyProperty_step (hasRamseyProperty_symm ramsey_3_4_upper) ramsey_3_4_upper

/-! ## Finite witnesses for the lower bounds -/

private def cycle5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel (fun a b => a + 1 = b)

private def circulant8Adj (a b : Fin 8) : Bool :=
  a != b && (a + 1 == b || a + 4 == b || b + 1 == a || b + 4 == a)

private def circulant8 : SimpleGraph (Fin 8) where
  Adj a b := circulant8Adj a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel circulant8.Adj := fun a b =>
  inferInstanceAs (Decidable (circulant8Adj a b = true))

private def residue17 (x : Fin 17) : Bool :=
  match x.val with
  | 1 | 2 | 4 | 8 | 9 | 13 | 15 | 16 => true
  | _ => false

private abbrev paleyAdj (a b : Fin 17) : Prop := a ≠ b ∧ residue17 (a - b) = true

/-- The nonzero squares in the field of order seventeen define the Paley graph. -/
def paley17 : SimpleGraph (Fin 17) where
  Adj := paleyAdj
  symm := ⟨by decide⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel paley17.Adj := fun a b => inferInstanceAs (Decidable (paleyAdj a b))

private def timesThree : Fin 17 ≃ Fin 17 where
  toFun a := 3 * a
  invFun a := 6 * a
  left_inv := (by decide : ∀ a : Fin 17, 6 * (3 * a) = a)
  right_inv := (by decide : ∀ a : Fin 17, 3 * (6 * a) = a)

/-- Multiplication by three interchanges the two colors. -/
def paley17IsoCompl : paley17 ≃g paley17ᶜ where
  toEquiv := timesThree
  map_rel_iff' := by
    intro a b
    exact (by decide : ∀ x y : Fin 17, paley17ᶜ.Adj (timesThree x) (timesThree y) ↔
      paley17.Adj x y) a b

private theorem ordered_triangle_free {N : ℕ} (G : SimpleGraph (Fin N))
    (check : ∀ a b c, a < b → b < c → ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    ¬ HasClique G 3 := by
  rintro ⟨A, hc, hA⟩
  let f := A.orderEmbOfFin hc
  have edge (i j : Fin 3) (h : i < j) : G.Adj (f i) (f j) :=
    hA (A.orderEmbOfFin_mem hc i) (A.orderEmbOfFin_mem hc j) (f.strictMono h).ne
  exact check (f 0) (f 1) (f 2) (f.strictMono (by decide)) (f.strictMono (by decide))
    ⟨edge 0 1 (by decide), edge 0 2 (by decide), edge 1 2 (by decide)⟩

private theorem ordered_four_free {N : ℕ} (G : SimpleGraph (Fin N))
    (check : ∀ a b c d, a < b → b < c → c < d →
      ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj a d ∧ G.Adj b c ∧ G.Adj b d ∧ G.Adj c d)) :
    ¬ HasClique G 4 := by
  rintro ⟨A, hc, hA⟩
  let f := A.orderEmbOfFin hc
  have edge (i j : Fin 4) (h : i < j) : G.Adj (f i) (f j) :=
    hA (A.orderEmbOfFin_mem hc i) (A.orderEmbOfFin_mem hc j) (f.strictMono h).ne
  exact check (f 0) (f 1) (f 2) (f 3) (f.strictMono (by decide)) (f.strictMono (by decide))
    (f.strictMono (by decide)) ⟨edge 0 1 (by decide), edge 0 2 (by decide),
      edge 0 3 (by decide), edge 1 2 (by decide), edge 1 3 (by decide), edge 2 3 (by decide)⟩

theorem ramsey_3_3_lower : ¬ HasRamseyProperty 5 3 3 := by
  intro h
  rcases h cycle5 with ha | hb
  · exact ordered_triangle_free cycle5 (by unfold cycle5; decide) ha
  · exact ordered_triangle_free cycle5ᶜ (by unfold cycle5; decide) hb

theorem ramsey_3_3_exact : HasRamseyProperty 6 3 3 ∧ ¬ HasRamseyProperty 5 3 3 :=
  ⟨ramsey_3_3_upper, ramsey_3_3_lower⟩

theorem ramsey_3_4_lower : ¬ HasRamseyProperty 8 3 4 := by
  intro h
  rcases h circulant8 with ha | hb
  · exact ordered_triangle_free circulant8 (by decide) ha
  · exact ordered_four_free circulant8ᶜ (by decide) hb

theorem ramsey_3_4_exact : HasRamseyProperty 9 3 4 ∧ ¬ HasRamseyProperty 8 3 4 :=
  ⟨ramsey_3_4_upper, ramsey_3_4_lower⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem paley17_cliqueFree_4 : paley17.CliqueFree 4 := by
  have h := ordered_four_free paley17 (by decide +kernel)
  intro A hA
  exact h ⟨A, hA.2, hA.1⟩

theorem paley17_indepFree_4 : paley17ᶜ.CliqueFree 4 := by
  intro A hA
  let f := paley17IsoCompl.symm
  apply paley17_cliqueFree_4 (A.map f.toEquiv.toEmbedding)
  exact ⟨mapClique f.toEquiv.toEmbedding (fun e => f.map_rel_iff.mpr e) hA.1,
    (Finset.card_map _).trans hA.2⟩

theorem ramsey_4_4_lower : ¬ HasRamseyProperty 17 4 4 := by
  intro h
  rcases h paley17 with ⟨A, hc, hA⟩ | ⟨B, hc, hB⟩
  · exact paley17_cliqueFree_4 A ⟨hA, hc⟩
  · exact paley17_indepFree_4 B ⟨hB, hc⟩

theorem ramsey_4_4_exact : HasRamseyProperty 18 4 4 ∧ ¬ HasRamseyProperty 17 4 4 :=
  ⟨ramsey_4_4_upper, ramsey_4_4_lower⟩

end RamseyTuranCore
