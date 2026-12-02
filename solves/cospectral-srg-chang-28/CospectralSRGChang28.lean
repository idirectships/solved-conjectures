import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cospectral Strongly Regular Graphs: Triangular Graph `T(8)` vs. the Three Chang Graphs

This file formalizes the four Chang–Connor `SRG(28, 12, 6, 4)` graphs on `Fin 28`—four pairwise
non-isomorphic strongly regular graphs with identical five-matrix power-trace moments (the
classification theorem that no fifth `SRG(28, 12, 6, 4)` exists is external to this file):
1. The Triangular graph `T(8)` (`t8Graph`), whose 28 vertices are indexed by the unordered pairs of
   `Fin 8`, with two distinct pairs adjacent iff they share a coordinate.
2. The first Chang graph (`chang1Graph`), obtained by Seidel switching `T(8)` on the 4-matching
   (4-coclique) `{(0,1), (2,3), (4,5), (6,7)}`.
3. The second Chang graph (`chang2Graph`), obtained by Seidel switching `T(8)` on the 8-vertex
   switching set corresponding to the 8-cycle `0-1-2-3-4-5-6-7-0` in `K₈`.
4. The third Chang graph (`chang3Graph`), obtained by Seidel switching `T(8)` on the 8-vertex
   switching set corresponding to `C₃ ⊔ C₅` (`0-1-2-0` and `3-4-5-6-7-3`) in `K₈`.

## Main Results
- All four graphs satisfy Mathlib's `SimpleGraph.IsSRGWith 28 12 6 4`, have complement
  `SRG(28, 15, 6, 10)`, and have exact extended diameter `2`.
- For any `G : SimpleGraph (Fin 28)` satisfying `G.IsSRGWith 28 12 6 4`, we bridge the algebraic
  matrices `L`, `Q`, `D`, `DL` to Mathlib's `lapMatrix`, `degMatrix`, `G.dist`, and constant
  vertex transmission `42`, construct the three orthogonal spectral idempotents `E₀, E₁, E₂` of its
  Bose–Mesner algebra (with traces `1, 7, 20`), and prove exact power, power-trace moment,
  annihilating-cubic, and exponential trace series (Estrada index) identities across all five graph
  matrices (equal power-trace moments of all orders are equivalent over `ℝ` to cospectrality via
  Newton's identities):
  * Adjacency matrix `A`: Bose–Mesner coefficients `(12, 4, -2)` with idempotent traces `(1, 7, 20)`,
    exponential trace series `exp 12 + 7 * exp 4 + 20 * exp (-2)`
  * Laplacian matrix `L = G.lapMatrix ℝ = 12I - A`: coefficients `(0, 8, 14)`,
    exponential trace series `1 + 7 * exp 8 + 20 * exp 14`
  * Signless Laplacian `Q = G.degMatrix ℝ + A = 12I + A`: coefficients `(24, 16, 10)`,
    exponential trace series `exp 24 + 7 * exp 16 + 20 * exp 10`
  * Distance matrix `D = (G.dist · ·) = 2J - 2I - A`: coefficients `(42, -6, 0)`,
    exponential trace series `exp 42 + 7 * exp (-6) + 20`
  * Distance-Laplacian `DL = 42I - D`: coefficients `(0, 48, 42)`,
    exponential trace series `1 + 7 * exp 48 + 20 * exp 42`
- Consequently, all `6` pairs among `t8Graph`, `chang1Graph`, `chang2Graph`, and `chang3Graph`
  have identical power-trace moments of all orders and identical exponential trace series across all
  five matrices (`A, L, Q, D, DL`); we also record the Bose–Mesner coefficient energy arithmetic
  (`bmCoeffEnergy`: `80`, `80`, `84`, `84`).
- We prove pairwise non-isomorphism (`IsEmpty (Gᵢ ≃g Gⱼ)` for all `6` pairs):
  1. `HasK7` separates `T(8)` from all three Chang graphs: `T(8)` contains a `K₇` clique
     (`{(0,1), ..., (0,7)}`), whereas all three Chang graphs are `K₇`-free (proved via the
     obstruction that every `K₇` contains an edge with at least `5` common neighbors each having
     degree `≥ 4` inside `N(u) ∩ N(v)`).
  2. `HasCommonNbrDeg` separates `Chang1` from `Chang2` and `Chang3` via `d = 1`, separates
     `Chang2` from `Chang3` via `d = 5`, and provides a second independent proof of
     `T(8) ≄g Chang1` via `d = 0`.
-/

namespace CospectralSRGChang28

open SimpleGraph Matrix Finset

/-- The 28-element vertex set `Fin 28`. -/
abbrev V := Fin 28

theorem card_V : Fintype.card V = 28 := by decide

/-! ### 1. Explicit Constructions of `T(8)`, Seidel Switching, and the Three Chang Graphs -/

/-- Explicit injective indexing of `Fin 28` into the `C(8,2) = 28` ordered pairs `(i, j)` with
`i < j` in `Fin 8 × Fin 8`, in lexicographic order. -/
def pairOf (u : V) : Fin 8 × Fin 8 :=
  match u.val with
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3) | 3  => (0, 4)
  | 4  => (0, 5) | 5  => (0, 6) | 6  => (0, 7)
  | 7  => (1, 2) | 8  => (1, 3) | 9  => (1, 4) | 10 => (1, 5)
  | 11 => (1, 6) | 12 => (1, 7)
  | 13 => (2, 3) | 14 => (2, 4) | 15 => (2, 5) | 16 => (2, 6) | 17 => (2, 7)
  | 18 => (3, 4) | 19 => (3, 5) | 20 => (3, 6) | 21 => (3, 7)
  | 22 => (4, 5) | 23 => (4, 6) | 24 => (4, 7)
  | 25 => (5, 6) | 26 => (5, 7)
  | _  => (6, 7)

theorem pairOf_lt : ∀ u : V, (pairOf u).1 < (pairOf u).2 := by decide

theorem pairOf_injective : Function.Injective pairOf := by
  intro u v h
  revert u v h
  decide

/-- Boolean adjacency predicate of the Triangular graph `T(8)`. -/
def t8AdjB (u v : V) : Bool :=
  u != v &&
    let p := pairOf u
    let q := pairOf v
    p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2

private theorem t8AdjB_symm : ∀ u v : V, t8AdjB u v = true → t8AdjB v u = true := by
  decide

private theorem t8AdjB_irrefl : ∀ u : V, t8AdjB u u = false := by
  decide

/-- The 28-vertex Triangular graph `T(8)` (line graph of `K₈`). -/
def t8Graph : SimpleGraph V where
  Adj u v := t8AdjB u v = true
  symm := ⟨fun u v h => t8AdjB_symm u v h⟩
  loopless := ⟨fun u h => by rw [t8AdjB_irrefl u] at h; cases h⟩

instance : DecidableRel t8Graph.Adj := fun u v =>
  inferInstanceAs (Decidable (t8AdjB u v = true))

/-- General Seidel switching of a simple graph `G` with respect to a boolean vertex subset `S`:
adjacency between vertices both inside `S` or both outside `S` is preserved, while adjacency
(edges ↔ non-edges) crossing the cut `(S, Sᶜ)` is flipped. -/
def seidelSwitch (G : SimpleGraph V) (S : V → Bool) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (if S u != S v then ¬ G.Adj u v else G.Adj u v)
  symm := ⟨fun u v ⟨hne, h⟩ => by
    refine ⟨hne.symm, ?_⟩
    have hneB : (S v != S u) = (S u != S v) := by
      cases S u <;> cases S v <;> rfl
    rw [hneB]
    cases hc : (S u != S v)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h.symm
    · simp only [hc, ↓reduceIte] at h ⊢
      exact fun hadj => h hadj.symm⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (S : V → Bool) :
    DecidableRel (seidelSwitch G S).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (if S u != S v then ¬ G.Adj u v else G.Adj u v)))

/-- Seidel switching is an involution on simple graphs. -/
theorem seidelSwitch_involutive (G : SimpleGraph V) (S : V → Bool) :
    seidelSwitch (seidelSwitch G S) S = G := by
  ext u v
  simp only [seidelSwitch]
  by_cases huv : u = v
  · subst huv
    simp
  · cases hsu : S u <;> cases hsv : S v <;> simp [huv]

/-- Switching set for the 1st Chang graph: the 4-matching `{(0,1), (2,3), (4,5), (6,7)}`
(a 4-coclique in `T(8)`). -/
def chang1Set (u : V) : Bool :=
  u.val == 0 || u.val == 13 || u.val == 22 || u.val == 27

/-- Switching set for the 2nd Chang graph: the 8-cycle `0-1-2-3-4-5-6-7-0` in `K₈`. -/
def chang2Set (u : V) : Bool :=
  u.val == 0 || u.val == 6 || u.val == 7 || u.val == 13 ||
  u.val == 18 || u.val == 22 || u.val == 25 || u.val == 27

/-- Switching set for the 3rd Chang graph: `C₃ ⊔ C₅` (`0-1-2-0` and `3-4-5-6-7-3`) in `K₈`. -/
def chang3Set (u : V) : Bool :=
  u.val == 0 || u.val == 1 || u.val == 7 || u.val == 18 ||
  u.val == 21 || u.val == 22 || u.val == 25 || u.val == 27

theorem chang1Set_card : (Finset.univ.filter (fun u : V => chang1Set u = true)).card = 4 := by
  decide

theorem chang2Set_card : (Finset.univ.filter (fun u : V => chang2Set u = true)).card = 8 := by
  decide

theorem chang3Set_card : (Finset.univ.filter (fun u : V => chang3Set u = true)).card = 8 := by
  decide

/-- The 4-matching switching set `chang1Set` is an independent set (4-coclique) in `T(8)`. -/
theorem chang1Set_independent :
    ∀ u v : V, chang1Set u = true → chang1Set v = true → ¬ t8Graph.Adj u v := by
  decide

/-- Boolean adjacency of the Seidel switch of `t8Graph` by `S`. -/
def switchAdjB (S : V → Bool) (u v : V) : Bool :=
  u != v && (if S u != S v then !t8AdjB u v else t8AdjB u v)

/-- The 1st Chang graph: Seidel switching of `T(8)` on the 4-matching `chang1Set`. -/
def chang1Graph : SimpleGraph V := seidelSwitch t8Graph chang1Set

/-- The 2nd Chang graph: Seidel switching of `T(8)` on the 8-cycle `chang2Set`. -/
def chang2Graph : SimpleGraph V := seidelSwitch t8Graph chang2Set

/-- The 3rd Chang graph: Seidel switching of `T(8)` on `C₃ ⊔ C₅` (`chang3Set`). -/
def chang3Graph : SimpleGraph V := seidelSwitch t8Graph chang3Set

instance : DecidableRel chang1Graph.Adj :=
  inferInstanceAs (DecidableRel (seidelSwitch t8Graph chang1Set).Adj)

instance : DecidableRel chang2Graph.Adj :=
  inferInstanceAs (DecidableRel (seidelSwitch t8Graph chang2Set).Adj)

instance : DecidableRel chang3Graph.Adj :=
  inferInstanceAs (DecidableRel (seidelSwitch t8Graph chang3Set).Adj)

private theorem seidelSwitch_t8_adj_iff (S : V → Bool) (u v : V) :
    (seidelSwitch t8Graph S).Adj u v ↔ switchAdjB S u v = true := by
  simp only [seidelSwitch, t8Graph, switchAdjB, Bool.and_eq_true, bne_iff_ne, ne_eq]
  cases h : (S u != S v) <;> simp

/-! ### 2. Kernel-Verified `Fin 28` Combinators and `SRG(28, 12, 6, 4)` Proofs -/

private def allUpTo (p : V → Bool) : (n : ℕ) → n ≤ 28 → Bool
  | 0, _ => true
  | n + 1, hn => if p ⟨n, hn⟩ then allUpTo p n (Nat.le_of_succ_le hn) else false

private def all28 (p : V → Bool) : Bool := allUpTo p 28 (Nat.le_refl 28)

private theorem allUpTo_eq_true (p : V → Bool) :
    ∀ (n : ℕ) (hn : n ≤ 28), allUpTo p n hn = true → ∀ i : V, i.val < n → p i = true
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, hn, h, i, hi => by
    simp only [allUpTo] at h
    split at h
    · rename_i hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact allUpTo_eq_true p n (Nat.le_of_succ_le hn) h i hlt
      · have hi_eq : i = ⟨n, hn⟩ := Fin.ext heq
        simpa [hi_eq] using hp
    · cases h

private theorem all28_spec {p : V → Bool} (h : all28 p = true) (i : V) : p i = true :=
  allUpTo_eq_true p 28 (Nat.le_refl 28) h i i.isLt

private def countUpTo (p : V → Bool) : (n : ℕ) → n ≤ 28 → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, hn, acc =>
      countUpTo p n (Nat.le_of_succ_le hn) (if p ⟨n, hn⟩ then acc + 1 else acc)

private def count28 (p : V → Bool) : ℕ := countUpTo p 28 (Nat.le_refl 28) 0

private theorem countUpTo_eq (p : V → Bool) :
    ∀ (n : ℕ) (hn : n ≤ 28) (acc : ℕ),
      countUpTo p n hn acc =
        acc + (Finset.univ.filter (fun i : V => i.val < n ∧ p i = true)).card
  | 0, _, acc => by
    simp [countUpTo]
  | n + 1, hn, acc => by
    simp only [countUpTo]
    rw [countUpTo_eq p n (Nat.le_of_succ_le hn)]
    by_cases hp : p ⟨n, hn⟩ = true
    · have hs2 :
          Finset.univ.filter (fun i : V => i.val < n + 1 ∧ p i = true) =
            insert ⟨n, hn⟩ (Finset.univ.filter (fun i : V => i.val < n ∧ p i = true)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro ⟨hlt, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hpi⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨hlt', hpi⟩)
          · exact ⟨Nat.lt_succ_self n, hp⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hpi⟩
      have hnotmem :
          (⟨n, hn⟩ : V) ∉ Finset.univ.filter (fun i : V => i.val < n ∧ p i = true) := by
        simp
      simp only [hp, ↓reduceIte, hs2, Finset.card_insert_of_notMem hnotmem]
      omega
    · have hs2 :
          Finset.univ.filter (fun i : V => i.val < n + 1 ∧ p i = true) =
            Finset.univ.filter (fun i : V => i.val < n ∧ p i = true) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro ⟨hlt, hpi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact ⟨hlt', hpi⟩
          · have : i = ⟨n, hn⟩ := Fin.ext heq
            subst this
            exact absurd hpi hp
        · intro ⟨hlt', hpi⟩
          exact ⟨Nat.lt_succ_of_lt hlt', hpi⟩
      rw [hs2]
      simp [hp]

private theorem count28_eq_card_filter (p : V → Bool) :
    count28 p = (Finset.univ.filter (fun i : V => p i = true)).card := by
  simpa [count28, Fin.is_lt] using countUpTo_eq p 28 (Nat.le_refl 28) 0

private def isSRG28Check (adj : V → V → Bool) : Bool :=
  all28 fun u =>
    count28 (fun v => adj u v) == 12 &&
    all28 fun v =>
      if u == v then true
      else count28 (fun w => adj u w && adj v w) == (if adj u v then 6 else 4)

private theorem isSRGWith_of_check (G : SimpleGraph V) [DecidableRel G.Adj]
    (adj : V → V → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    (hchk : isSRG28Check adj = true) :
    G.IsSRGWith 28 12 6 4 where
  card := card_V
  regular := by
    intro u
    have hu := all28_spec hchk u
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    rw [SimpleGraph.degree]
    have hfilt : G.neighborFinset u = Finset.univ.filter (fun v : V => adj u v = true) := by
      ext v
      simp [SimpleGraph.mem_neighborFinset, hadj]
    rw [hfilt, ← count28_eq_card_filter]
    exact hu.1
  of_adj := by
    intro u v huv
    have hu := all28_spec hchk u
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    have hv := all28_spec hu.2 v
    have hne : u ≠ v := G.ne_of_adj huv
    have huvB : adj u v = true := (hadj u v).mp huv
    simp only [beq_iff_eq, hne, ↓reduceIte, huvB] at hv
    rw [Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun w : V => w ∈ G.commonNeighbors u v) =
          Finset.univ.filter (fun w : V => (adj u w && adj v w) = true) := by
      ext w
      simp [SimpleGraph.mem_commonNeighbors, hadj, Bool.and_eq_true]
    rw [hfilt, ← count28_eq_card_filter]
    exact hv
  of_not_adj := by
    intro u v hne hna
    have hu := all28_spec hchk u
    simp only [Bool.and_eq_true, beq_iff_eq] at hu
    have hv := all28_spec hu.2 v
    have hnaB : adj u v = false := Bool.eq_false_iff.mpr fun h => hna ((hadj u v).mpr h)
    simp only [beq_iff_eq, hne, ↓reduceIte, hnaB, Bool.false_eq_true] at hv
    rw [Fintype.card_subtype]
    have hfilt :
        Finset.univ.filter (fun w : V => w ∈ G.commonNeighbors u v) =
          Finset.univ.filter (fun w : V => (adj u w && adj v w) = true) := by
      ext w
      simp [SimpleGraph.mem_commonNeighbors, hadj, Bool.and_eq_true]
    rw [hfilt, ← count28_eq_card_filter]
    exact hv

private theorem t8_srg_check : isSRG28Check t8AdjB = true := by decide
private theorem chang1_srg_check : isSRG28Check (switchAdjB chang1Set) = true := by decide
private theorem chang2_srg_check : isSRG28Check (switchAdjB chang2Set) = true := by decide
private theorem chang3_srg_check : isSRG28Check (switchAdjB chang3Set) = true := by decide

/-- The Triangular graph `T(8)` is strongly regular with parameters `(28, 12, 6, 4)`. -/
theorem t8Graph_isSRG : t8Graph.IsSRGWith 28 12 6 4 :=
  isSRGWith_of_check t8Graph t8AdjB (fun _ _ => Iff.rfl) t8_srg_check

/-- The 1st Chang graph is strongly regular with parameters `(28, 12, 6, 4)`. -/
theorem chang1Graph_isSRG : chang1Graph.IsSRGWith 28 12 6 4 :=
  isSRGWith_of_check chang1Graph (switchAdjB chang1Set) (seidelSwitch_t8_adj_iff chang1Set)
    chang1_srg_check

/-- The 2nd Chang graph is strongly regular with parameters `(28, 12, 6, 4)`. -/
theorem chang2Graph_isSRG : chang2Graph.IsSRGWith 28 12 6 4 :=
  isSRGWith_of_check chang2Graph (switchAdjB chang2Set) (seidelSwitch_t8_adj_iff chang2Set)
    chang2_srg_check

/-- The 3rd Chang graph is strongly regular with parameters `(28, 12, 6, 4)`. -/
theorem chang3Graph_isSRG : chang3Graph.IsSRGWith 28 12 6 4 :=
  isSRGWith_of_check chang3Graph (switchAdjB chang3Set) (seidelSwitch_t8_adj_iff chang3Set)
    chang3_srg_check

/-- Complement of `T(8)` is `SRG(28, 15, 6, 10)`. -/
theorem t8Graph_compl_isSRG : t8Graphᶜ.IsSRGWith 28 15 6 10 := by
  simpa using t8Graph_isSRG.compl

/-- Complement of `chang1Graph` is `SRG(28, 15, 6, 10)`. -/
theorem chang1Graph_compl_isSRG : chang1Graphᶜ.IsSRGWith 28 15 6 10 := by
  simpa using chang1Graph_isSRG.compl

/-- Complement of `chang2Graph` is `SRG(28, 15, 6, 10)`. -/
theorem chang2Graph_compl_isSRG : chang2Graphᶜ.IsSRGWith 28 15 6 10 := by
  simpa using chang2Graph_isSRG.compl

/-- Complement of `chang3Graph` is `SRG(28, 15, 6, 10)`. -/
theorem chang3Graph_compl_isSRG : chang3Graphᶜ.IsSRGWith 28 15 6 10 := by
  simpa using chang3Graph_isSRG.compl

private theorem ne_top_of_isSRG (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsSRGWith 28 12 6 4) : G ≠ ⊤ := by
  intro htop
  subst htop
  have hdeg : (⊤ : SimpleGraph V).degree 0 = 12 := h.regular 0
  have hcard : ((⊤ : SimpleGraph V).neighborFinset 0).card = 27 := by
    have : (⊤ : SimpleGraph V).neighborFinset 0 = Finset.univ.erase 0 := by
      ext x
      simp [SimpleGraph.mem_neighborFinset, ne_comm]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_V]
  rw [SimpleGraph.degree, hcard] at hdeg
  omega

theorem t8Graph_ne_top : t8Graph ≠ ⊤ := ne_top_of_isSRG t8Graph t8Graph_isSRG
theorem chang1Graph_ne_top : chang1Graph ≠ ⊤ := ne_top_of_isSRG chang1Graph chang1Graph_isSRG
theorem chang2Graph_ne_top : chang2Graph ≠ ⊤ := ne_top_of_isSRG chang2Graph chang2Graph_isSRG
theorem chang3Graph_ne_top : chang3Graph ≠ ⊤ := ne_top_of_isSRG chang3Graph chang3Graph_isSRG

/-- Every `SRG(28, 12, 6, 4)` has extended diameter `2`. -/
theorem ediam_eq_two_of_isSRG (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.IsSRGWith 28 12 6 4) : G.ediam = 2 := by
  have : Nontrivial V := ⟨⟨0, 1, by decide⟩⟩
  exact h.ediam_eq_two (ne_top_of_isSRG G h) (by norm_num)

theorem t8Graph_ediam_eq_two : t8Graph.ediam = 2 := ediam_eq_two_of_isSRG t8Graph t8Graph_isSRG
theorem chang1Graph_ediam_eq_two : chang1Graph.ediam = 2 :=
  ediam_eq_two_of_isSRG chang1Graph chang1Graph_isSRG
theorem chang2Graph_ediam_eq_two : chang2Graph.ediam = 2 :=
  ediam_eq_two_of_isSRG chang2Graph chang2Graph_isSRG
theorem chang3Graph_ediam_eq_two : chang3Graph.ediam = 2 :=
  ediam_eq_two_of_isSRG chang3Graph chang3Graph_isSRG

/-! ### 3. General Bose–Mesner Algebra & Five-Matrix Spectral Theory for `SRG(28, 12, 6, 4)` -/

noncomputable section BoseMesner

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The `28 × 28` all-ones matrix `J` over `ℝ`. -/
def J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ)

/-- Adjacency matrix `A` of `G` over `ℝ`. -/
abbrev A : Matrix V V ℝ := G.adjMatrix ℝ

/-- Combinatorial Laplacian `L = 12I - A`. -/
def L : Matrix V V ℝ := (12 : ℝ) • (1 : Matrix V V ℝ) - A G

/-- Signless Laplacian `Q = 12I + A`. -/
def Q : Matrix V V ℝ := (12 : ℝ) • (1 : Matrix V V ℝ) + A G

/-- Distance matrix `D = 2J - 2I - A` (exact for any connected graph of diameter `≤ 2`). -/
def D : Matrix V V ℝ := (2 : ℝ) • J - (2 : ℝ) • (1 : Matrix V V ℝ) - A G

/-- Distance-Laplacian `DL = 42I - D` (for any `SRG(28, 12, 6, 4)`, every vertex has transmission
`42`, proved below in `transmission_eq`). -/
def DL : Matrix V V ℝ := (42 : ℝ) • (1 : Matrix V V ℝ) - D G

/-- Principal spectral idempotent `E₀ = (1/28) J` (eigenvalue `12` of `A`, multiplicity `1`). -/
def E0 : Matrix V V ℝ := ((1 : ℝ) / 28) • J

/-- Second spectral idempotent `E₁ = (1/6) A + (1/3) I - (1/12) J`
(eigenvalue `4` of `A`, multiplicity `7`). -/
def E1 : Matrix V V ℝ :=
  ((1 : ℝ) / 6) • A G + ((1 : ℝ) / 3) • (1 : Matrix V V ℝ) - ((1 : ℝ) / 12) • J

/-- Third spectral idempotent `E₂ = (2/3) I - (1/6) A + (1/21) J`
(eigenvalue `-2` of `A`, multiplicity `20`). -/
def E2 : Matrix V V ℝ :=
  ((2 : ℝ) / 3) • (1 : Matrix V V ℝ) - ((1 : ℝ) / 6) • A G + ((1 : ℝ) / 21) • J

theorem J_apply (u v : V) : J u v = 1 := rfl

theorem J_mul_J : J * J = (28 : ℝ) • J := by
  ext u v
  simp [Matrix.mul_apply, J]

theorem J_trace : J.trace = 28 := by
  simp [Matrix.trace, J]

theorem one_trace : (1 : Matrix V V ℝ).trace = 28 := by
  simp [Matrix.trace]

theorem A_trace : (A G).trace = 0 := by
  simp [Matrix.trace, A, SimpleGraph.adjMatrix_apply]

theorem compl_adjMatrix_eq : Gᶜ.adjMatrix ℝ = J - (1 : Matrix V V ℝ) - A G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [J, A, SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · simp [J, A, SimpleGraph.adjMatrix_apply, huv, hadj]
    · simp [J, A, SimpleGraph.adjMatrix_apply, huv, hadj]

/-- Every entry of `D G` equals `0` on the diagonal, `1` on edges, and `2` on non-edges. -/
theorem D_apply (u v : V) :
    D G u v = if u = v then 0 else if G.Adj u v then 1 else 2 := by
  by_cases huv : u = v
  · subst huv
    simp [D, J, A, SimpleGraph.adjMatrix_apply]
  · by_cases hadj : G.Adj u v
    · simp [D, J, A, SimpleGraph.adjMatrix_apply, huv, hadj]
      norm_num
    · simp [D, J, A, SimpleGraph.adjMatrix_apply, huv, hadj]

/-- For any `SRG(28, 12, 6, 4)`, the algebraic distance matrix `D G` agrees entrywise with
the exact graph distance `G.dist`. -/
theorem D_apply_eq_dist (h : G.IsSRGWith 28 12 6 4) (u v : V) :
    D G u v = (G.dist u v : ℝ) := by
  rw [D_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : G.Adj u v
    · simp only [huv, ite_false, hadj, ite_true]
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      norm_num
    · simp only [huv, ite_false, hadj, ite_false]
      have hcomm : Fintype.card (G.commonNeighbors u v) = 4 := h.of_not_adj huv hadj
      have hne_empty : Nonempty (G.commonNeighbors u v) :=
        Fintype.card_pos_iff.mp (by omega)
      obtain ⟨⟨w, hwu, hwv⟩⟩ := hne_empty
      have hreach : G.Reachable u v :=
        SimpleGraph.Adj.reachable hwu |>.trans (SimpleGraph.Adj.reachable hwv.symm)
      have hle2 : G.dist u v ≤ 2 := by
        let hp : G.Walk u v := SimpleGraph.Walk.cons hwu (SimpleGraph.Walk.cons hwv.symm .nil)
        have hlen : hp.length = 2 := rfl
        exact hlen ▸ G.dist_le hp
      have hne0 : G.dist u v ≠ 0 := by
        intro h0
        exact huv
          ((SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h0).resolve_right
            (not_not.mpr hreach))
      have hne1 : G.dist u v ≠ 1 := by
        intro h1
        exact hadj (SimpleGraph.dist_eq_one_iff_adj.mp h1)
      have hdist2 : G.dist u v = 2 := by omega
      rw [hdist2]
      norm_num

theorem A_mul_J (h : G.IsSRGWith 28 12 6 4) : A G * J = (12 : ℝ) • J := by
  ext u v
  simp only [Matrix.mul_apply, A, J, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_one]
  have hsum : ∑ x : V, (G.adjMatrix ℝ) u x = ((G.neighborFinset u).card : ℝ) := by
    calc
      ∑ x : V, (G.adjMatrix ℝ) u x
          = ∑ x : V, if G.Adj u x then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [SimpleGraph.adjMatrix_apply]
      _ = ∑ _x ∈ Finset.univ.filter (fun x => G.Adj u x), (1 : ℝ) := by
            rw [Finset.sum_filter]
      _ = ((G.neighborFinset u).card : ℝ) := by
            have hfilt : Finset.univ.filter (fun x => G.Adj u x) = G.neighborFinset u := by
              ext x
              simp [SimpleGraph.mem_neighborFinset]
            rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hdeg : (G.neighborFinset u).card = 12 := h.regular u
  rw [hdeg]
  norm_num

/-- For any `SRG(28, 12, 6, 4)`, Mathlib's degree matrix equals `12 • I`. -/
theorem degMatrix_eq (h : G.IsSRGWith 28 12 6 4) :
    G.degMatrix ℝ = (12 : ℝ) • (1 : Matrix V V ℝ) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    have hdeg : G.degree u = 12 := h.regular u
    simp [SimpleGraph.degMatrix, hdeg]
  · simp [SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

/-- For any `SRG(28, 12, 6, 4)`, `L G` equals Mathlib's combinatorial Laplacian `G.lapMatrix ℝ`. -/
theorem L_eq_lapMatrix (h : G.IsSRGWith 28 12 6 4) : L G = G.lapMatrix ℝ := by
  rw [L, SimpleGraph.lapMatrix, degMatrix_eq G h]

/-- For any `SRG(28, 12, 6, 4)`, `Q G` equals `G.degMatrix ℝ + G.adjMatrix ℝ`. -/
theorem Q_eq_deg_add_adj (h : G.IsSRGWith 28 12 6 4) :
    Q G = G.degMatrix ℝ + G.adjMatrix ℝ := by
  rw [Q, degMatrix_eq G h]

/-- Matrix-level distance bridge: `D G` equals `Matrix.of (fun u v => (G.dist u v : ℝ))`. -/
theorem D_eq_distMatrix (h : G.IsSRGWith 28 12 6 4) :
    D G = Matrix.of (fun u v => (G.dist u v : ℝ)) := by
  ext u v
  exact D_apply_eq_dist G h u v

/-- For any `SRG(28, 12, 6, 4)`, every vertex has constant transmission `∑ v, G.dist u v = 42`. -/
theorem transmission_eq (h : G.IsSRGWith 28 12 6 4) (u : V) :
    ∑ v : V, (G.dist u v : ℝ) = 42 := by
  have hDJ : D G * J = (42 : ℝ) • J := by
    calc
      D G * J = ((2 : ℝ) • J - (2 : ℝ) • (1 : Matrix V V ℝ) - A G) * J := rfl
      _ = (2 : ℝ) • (J * J) - (2 : ℝ) • J - A G * J := by
            simp [Matrix.sub_mul]
      _ = (2 : ℝ) • ((28 : ℝ) • J) - (2 : ℝ) • J - (12 : ℝ) • J := by
            rw [J_mul_J, A_mul_J G h]
      _ = (42 : ℝ) • J := by
            ext x y
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, J_apply]
            norm_num
  have hentry := congrFun (congrFun hDJ u) u
  simp only [Matrix.mul_apply, J_apply, mul_one, Matrix.smul_apply, smul_eq_mul] at hentry
  calc
    ∑ v : V, (G.dist u v : ℝ) = ∑ v : V, D G u v := by
      refine Finset.sum_congr rfl fun v _ => (D_apply_eq_dist G h u v).symm
    _ = 42 := hentry

/-- For any `SRG(28, 12, 6, 4)`, `DL G` equals the diagonal transmission matrix minus `D G`. -/
theorem DL_eq_transmission_sub_D (h : G.IsSRGWith 28 12 6 4) :
    DL G = Matrix.diagonal (fun u => ∑ v : V, (G.dist u v : ℝ)) - D G := by
  ext u v
  by_cases huv : u = v
  · subst huv
    simp [DL, transmission_eq G h u]
  · simp [DL, Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]

theorem J_mul_A (h : G.IsSRGWith 28 12 6 4) : J * A G = (12 : ℝ) • J := by
  have hT : (A G * J)ᵀ = ((12 : ℝ) • J)ᵀ := congrArg Matrix.transpose (A_mul_J G h)
  have hJT : Jᵀ = J := by ext u v; rfl
  have hAT : (A G)ᵀ = A G := G.isSymm_adjMatrix
  simpa [Matrix.transpose_mul, hJT, hAT] using hT

/-- Quadratic SRG matrix identity: `A² = 8I + 2A + 4J` for every `SRG(28, 12, 6, 4)`. -/
theorem A_sq_eq (h : G.IsSRGWith 28 12 6 4) :
    A G ^ 2 = (8 : ℝ) • (1 : Matrix V V ℝ) + (2 : ℝ) • A G + (4 : ℝ) • J := by
  have hmat := h.matrix_eq (α := ℝ)
  rw [compl_adjMatrix_eq G] at hmat
  ext u v
  have h1 := congrFun (congrFun hmat u) v
  simp only [A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 ⊢
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at h1
  linarith

theorem A_mul_A (h : G.IsSRGWith 28 12 6 4) :
    A G * A G = (8 : ℝ) • (1 : Matrix V V ℝ) + (2 : ℝ) • A G + (4 : ℝ) • J := by
  rw [← sq]
  exact A_sq_eq G h

/-! #### Bose–Mesner Idempotent Algebra -/

theorem E0_add_E1_add_E2 : E0 + E1 G + E2 G = 1 := by
  ext u v
  simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem A_eq_spectral : A G = (12 : ℝ) • E0 + (4 : ℝ) • E1 G + (-2 : ℝ) • E2 G := by
  ext u v
  simp only [E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E0_mul_E0 : E0 * E0 = E0 := by
  simp only [E0, Matrix.smul_mul, Matrix.mul_smul, J_mul_J, smul_smul]
  norm_num

theorem E0_mul_A (h : G.IsSRGWith 28 12 6 4) : E0 * A G = (12 : ℝ) • E0 := by
  simp only [E0, Matrix.smul_mul, J_mul_A G h, smul_smul]
  ring_nf

theorem A_mul_E0 (h : G.IsSRGWith 28 12 6 4) : A G * E0 = (12 : ℝ) • E0 := by
  simp only [E0, Matrix.mul_smul, A_mul_J G h, smul_smul]
  ring_nf

theorem E0_mul_E1 (h : G.IsSRGWith 28 12 6 4) : E0 * E1 G = 0 := by
  have h1 : E0 * A G = (12 : ℝ) • E0 := E0_mul_A G h
  have h2 : E0 * J = J := by
    simp only [E0, Matrix.smul_mul, J_mul_J, smul_smul]
    norm_num
  calc
    E0 * E1 G
        = ((1 : ℝ) / 6) • (E0 * A G) + ((1 : ℝ) / 3) • E0 - ((1 : ℝ) / 12) • (E0 * J) := by
          simp [E1, Matrix.mul_add, Matrix.mul_sub]
    _ = ((1 : ℝ) / 6) • ((12 : ℝ) • E0) + ((1 : ℝ) / 3) • E0 - ((1 : ℝ) / 12) • J := by
          rw [h1, h2]
    _ = 0 := by
          ext u v
          simp [E0]
          ring

theorem E1_mul_E0 (h : G.IsSRGWith 28 12 6 4) : E1 G * E0 = 0 := by
  have h1 : A G * E0 = (12 : ℝ) • E0 := A_mul_E0 G h
  have h2 : J * E0 = J := by
    simp only [E0, Matrix.mul_smul, J_mul_J, smul_smul]
    norm_num
  calc
    E1 G * E0
        = ((1 : ℝ) / 6) • (A G * E0) + ((1 : ℝ) / 3) • E0 - ((1 : ℝ) / 12) • (J * E0) := by
          simp [E1, Matrix.add_mul, Matrix.sub_mul]
    _ = ((1 : ℝ) / 6) • ((12 : ℝ) • E0) + ((1 : ℝ) / 3) • E0 - ((1 : ℝ) / 12) • J := by
          rw [h1, h2]
    _ = 0 := by
          ext u v
          simp [E0]
          ring

theorem E0_mul_E2 (h : G.IsSRGWith 28 12 6 4) : E0 * E2 G = 0 := by
  have hsum : E0 * (E0 + E1 G + E2 G) = E0 := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E0_mul_E0, E0_mul_E1 G h, add_zero] at hsum
  have : E0 * E2 G = E0 - E0 := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E0 (h : G.IsSRGWith 28 12 6 4) : E2 G * E0 = 0 := by
  have hsum : (E0 + E1 G + E2 G) * E0 = E0 := by rw [E0_add_E1_add_E2 G, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.add_mul, E0_mul_E0, E1_mul_E0 G h, add_zero] at hsum
  have : E2 G * E0 = E0 - E0 := eq_sub_of_add_eq' hsum
  simpa using this

theorem E1_mul_E1 (h : G.IsSRGWith 28 12 6 4) : E1 G * E1 G = E1 G := by
  have hAA := A_mul_A G h
  have hAJ := A_mul_J G h
  have hJA := J_mul_A G h
  have hJJ := J_mul_J
  have hE1 :
      E1 G * E1 G =
        ((1 : ℝ) / 36) • (A G * A G) + ((1 : ℝ) / 9) • A G + ((1 : ℝ) / 9) • (1 : Matrix V V ℝ)
          - ((1 : ℝ) / 72) • (A G * J) - ((1 : ℝ) / 72) • (J * A G)
          - ((1 : ℝ) / 18) • J + ((1 : ℝ) / 144) • (J * J) := by
    simp only [E1, Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    ext u v
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hE1, hAA, hAJ, hJA, hJJ]
  ext u v
  simp only [E1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem E1_mul_E2 (h : G.IsSRGWith 28 12 6 4) : E1 G * E2 G = 0 := by
  have hsum : E1 G * (E0 + E1 G + E2 G) = E1 G := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E1_mul_E0 G h, E1_mul_E1 G h, zero_add] at hsum
  have : E1 G * E2 G = E1 G - E1 G := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E1 (h : G.IsSRGWith 28 12 6 4) : E2 G * E1 G = 0 := by
  have hsum : (E0 + E1 G + E2 G) * E1 G = E1 G := by rw [E0_add_E1_add_E2 G, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.add_mul, E0_mul_E1 G h, E1_mul_E1 G h, zero_add] at hsum
  have : E2 G * E1 G = E1 G - E1 G := eq_sub_of_add_eq' hsum
  simpa using this

theorem E2_mul_E2 (h : G.IsSRGWith 28 12 6 4) : E2 G * E2 G = E2 G := by
  have hsum : E2 G * (E0 + E1 G + E2 G) = E2 G := by rw [E0_add_E1_add_E2 G, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, E2_mul_E0 G h, E2_mul_E1 G h, zero_add, zero_add] at hsum
  exact hsum

/-- Trace (eigenvalue multiplicity) of `E₀` is `1`. -/
theorem E0_trace : E0.trace = 1 := by
  simp [E0, Matrix.trace_smul, J_trace]

/-- Trace (eigenvalue multiplicity) of `E₁` is `7`. -/
theorem E1_trace : (E1 G).trace = 7 := by
  simp only [E1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    A_trace, one_trace, J_trace, smul_eq_mul]
  norm_num

/-- Trace (eigenvalue multiplicity) of `E₂` is `20`. -/
theorem E2_trace : (E2 G).trace = 20 := by
  simp only [E2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    A_trace, one_trace, J_trace, smul_eq_mul]
  norm_num

/-- Multiplication rule in the 3-dimensional Bose–Mesner spectral basis `{E₀, E₁, E₂}`. -/
theorem spectral_combo_mul (h : G.IsSRGWith 28 12 6 4) (a0 a1 a2 b0 b1 b2 : ℝ) :
    (a0 • E0 + a1 • E1 G + a2 • E2 G) * (b0 • E0 + b1 • E1 G + b2 • E2 G) =
      (a0 * b0) • E0 + (a1 * b1) • E1 G + (a2 * b2) • E2 G := by
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    E0_mul_E0, E0_mul_E1 G h, E0_mul_E2 G h,
    E1_mul_E0 G h, E1_mul_E1 G h, E1_mul_E2 G h,
    E2_mul_E0 G h, E2_mul_E1 G h, E2_mul_E2 G h,
    smul_zero, add_zero, zero_add, smul_smul]
  rw [mul_comm b0 a0, mul_comm b1 a1, mul_comm b2 a2]

/-- Exact power formula in the Bose–Mesner basis for all `m : ℕ`. -/
theorem spectral_combo_pow (h : G.IsSRGWith 28 12 6 4) (c0 c1 c2 : ℝ) :
    ∀ m : ℕ, (c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m =
      c0 ^ m • E0 + c1 ^ m • E1 G + c2 ^ m • E2 G
  | 0 => by
      simp [E0_add_E1_add_E2 G]
  | m + 1 => by
      rw [pow_succ, spectral_combo_pow h c0 c1 c2 m, spectral_combo_mul G h]
      simp [pow_succ]

/-- Exact trace-moment formula in the Bose–Mesner basis for all `m : ℕ`. -/
theorem spectral_combo_pow_trace (h : G.IsSRGWith 28 12 6 4) (c0 c1 c2 : ℝ) (m : ℕ) :
    ((c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m).trace =
      c0 ^ m + 7 * c1 ^ m + 20 * c2 ^ m := by
  rw [spectral_combo_pow G h c0 c1 c2 m]
  simp only [Matrix.trace_add, Matrix.trace_smul, E0_trace, E1_trace, E2_trace, smul_eq_mul]
  ring

/-- Annihilating cubic for any Bose–Mesner matrix `M = c₀ E₀ + c₁ E₁ + c₂ E₂`. -/
theorem spectral_combo_cubic (h : G.IsSRGWith 28 12 6 4) (c0 c1 c2 : ℝ) :
    let M := c0 • E0 + c1 • E1 G + c2 • E2 G
    (M - c0 • 1) * (M - c1 • 1) * (M - c2 • 1) = 0 := by
  intro M
  have hsub : ∀ r : ℝ,
      M - r • (1 : Matrix V V ℝ) =
        (c0 - r) • E0 + (c1 - r) • E1 G + (c2 - r) • E2 G := by
    intro r
    rw [← E0_add_E1_add_E2 G]
    ext u v
    simp [M]
    ring
  rw [hsub c0, hsub c1, hsub c2, spectral_combo_mul G h, spectral_combo_mul G h]
  simp

private theorem hasSum_real_exp_div (x : ℝ) :
    HasSum (fun m : ℕ => x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
  have h1 : HasSum (fun m : ℕ => (m.factorial : ℝ)⁻¹ • x ^ m) (NormedSpace.exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  rw [← Real.exp_eq_exp_ℝ] at h1
  refine h1.congr_fun ?_
  intro m
  simp [div_eq_inv_mul]

/-- Exact Estrada-type exponential trace series for any Bose–Mesner matrix
`M = c₀ E₀ + c₁ E₁ + c₂ E₂`. -/
theorem spectral_combo_estrada (h : G.IsSRGWith 28 12 6 4) (c0 c1 c2 : ℝ) :
    HasSum
      (fun m : ℕ => ((c0 • E0 + c1 • E1 G + c2 • E2 G) ^ m).trace / (m.factorial : ℝ))
      (Real.exp c0 + 7 * Real.exp c1 + 20 * Real.exp c2) := by
  have h0 := hasSum_real_exp_div c0
  have h1 := (hasSum_real_exp_div c1).mul_left 7
  have h2 := (hasSum_real_exp_div c2).mul_left 20
  have hsum := (h0.add h1).add h2
  refine hsum.congr_fun ?_
  intro m
  rw [spectral_combo_pow_trace G h c0 c1 c2 m]
  ring

/-! #### Bose–Mesner Identities for `A`, `L`, `Q`, `D`, and `DL` -/

/-- Annihilating cubic polynomial of `A`: `(A - 12I)(A - 4I)(A + 2I) = 0`. -/
theorem A_annihilating_cubic (h : G.IsSRGWith 28 12 6 4) :
    (A G - (12 : ℝ) • 1) * (A G - (4 : ℝ) • 1) * (A G + (2 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 12 4 (-2)
  rw [← A_eq_spectral G] at hc
  simpa [sub_neg_eq_add] using hc

/-- Exact adjacency power formula: `Aᵐ = 12ᵐ E₀ + 4ᵐ E₁ + (-2)ᵐ E₂`. -/
theorem A_pow_eq (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    A G ^ m = (12 : ℝ) ^ m • E0 + (4 : ℝ) ^ m • E1 G + (-2 : ℝ) ^ m • E2 G := by
  rw [A_eq_spectral G]
  exact spectral_combo_pow G h 12 4 (-2) m

/-- Exact adjacency power-trace moments (coefficients `(12, 4, -2)` with idempotent traces
`(1, 7, 20)`). -/
theorem A_pow_trace (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    (A G ^ m).trace = (12 : ℝ) ^ m + 7 * (4 : ℝ) ^ m + 20 * (-2 : ℝ) ^ m := by
  rw [A_eq_spectral G]
  exact spectral_combo_pow_trace G h 12 4 (-2) m

/-- Exact adjacency exponential trace series (Estrada index):
`∑ (tr Aᵐ) / m! = exp 12 + 7 exp 4 + 20 exp (-2)`. -/
theorem A_estrada_hasSum (h : G.IsSRGWith 28 12 6 4) :
    HasSum (fun m : ℕ => (A G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 12 + 7 * Real.exp 4 + 20 * Real.exp (-2)) := by
  rw [A_eq_spectral G]
  exact spectral_combo_estrada G h 12 4 (-2)

/-- Exact Laplacian spectral decomposition: `L = 0·E₀ + 8·E₁ + 14·E₂`. -/
theorem L_eq_spectral : L G = (0 : ℝ) • E0 + (8 : ℝ) • E1 G + (14 : ℝ) • E2 G := by
  ext u v
  simp only [L, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Laplacian annihilating cubic: `L (L - 8I) (L - 14I) = 0`. -/
theorem L_annihilating_cubic (h : G.IsSRGWith 28 12 6 4) :
    L G * (L G - (8 : ℝ) • 1) * (L G - (14 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 0 8 14
  rw [← L_eq_spectral G] at hc
  simpa using hc

/-- Exact Laplacian power-trace moments (coefficients `(0, 8, 14)` with idempotent traces
`(1, 7, 20)`). -/
theorem L_pow_trace (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    (L G ^ m).trace = (0 : ℝ) ^ m + 7 * (8 : ℝ) ^ m + 20 * (14 : ℝ) ^ m := by
  rw [L_eq_spectral G]
  exact spectral_combo_pow_trace G h 0 8 14 m

/-- Exact Laplacian exponential trace series (Estrada index):
`∑ (tr Lᵐ) / m! = 1 + 7 exp 8 + 20 exp 14`. -/
theorem L_estrada_hasSum (h : G.IsSRGWith 28 12 6 4) :
    HasSum (fun m : ℕ => (L G ^ m).trace / (m.factorial : ℝ))
      (1 + 7 * Real.exp 8 + 20 * Real.exp 14) := by
  rw [L_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 0 8 14

/-- Exact signless Laplacian spectral decomposition: `Q = 24·E₀ + 16·E₁ + 10·E₂`. -/
theorem Q_eq_spectral : Q G = (24 : ℝ) • E0 + (16 : ℝ) • E1 G + (10 : ℝ) • E2 G := by
  ext u v
  simp only [Q, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Signless Laplacian annihilating cubic: `(Q - 24I)(Q - 16I)(Q - 10I) = 0`. -/
theorem Q_annihilating_cubic (h : G.IsSRGWith 28 12 6 4) :
    (Q G - (24 : ℝ) • 1) * (Q G - (16 : ℝ) • 1) * (Q G - (10 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 24 16 10
  rw [← Q_eq_spectral G] at hc
  simpa using hc

/-- Exact signless Laplacian power-trace moments (coefficients `(24, 16, 10)` with idempotent traces
`(1, 7, 20)`). -/
theorem Q_pow_trace (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    (Q G ^ m).trace = (24 : ℝ) ^ m + 7 * (16 : ℝ) ^ m + 20 * (10 : ℝ) ^ m := by
  rw [Q_eq_spectral G]
  exact spectral_combo_pow_trace G h 24 16 10 m

/-- Exact signless Laplacian exponential trace series (Estrada index):
`exp 24 + 7 exp 16 + 20 exp 10`. -/
theorem Q_estrada_hasSum (h : G.IsSRGWith 28 12 6 4) :
    HasSum (fun m : ℕ => (Q G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 24 + 7 * Real.exp 16 + 20 * Real.exp 10) := by
  rw [Q_eq_spectral G]
  exact spectral_combo_estrada G h 24 16 10

/-- Exact distance matrix spectral decomposition: `D = 42·E₀ + (-6)·E₁ + 0·E₂`. -/
theorem D_eq_spectral : D G = (42 : ℝ) • E0 + (-6 : ℝ) • E1 G + (0 : ℝ) • E2 G := by
  ext u v
  simp only [D, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Distance matrix annihilating cubic: `(D - 42I)(D + 6I)D = 0`. -/
theorem D_annihilating_cubic (h : G.IsSRGWith 28 12 6 4) :
    (D G - (42 : ℝ) • 1) * (D G + (6 : ℝ) • 1) * D G = 0 := by
  have hc := spectral_combo_cubic G h 42 (-6) 0
  rw [← D_eq_spectral G] at hc
  simpa [sub_neg_eq_add] using hc

/-- Exact distance matrix power-trace moments (coefficients `(42, -6, 0)` with idempotent traces
`(1, 7, 20)`). -/
theorem D_pow_trace (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    (D G ^ m).trace = (42 : ℝ) ^ m + 7 * (-6 : ℝ) ^ m + 20 * (0 : ℝ) ^ m := by
  rw [D_eq_spectral G]
  exact spectral_combo_pow_trace G h 42 (-6) 0 m

/-- Exact distance exponential trace series (Estrada index): `exp 42 + 7 exp (-6) + 20`. -/
theorem D_estrada_hasSum (h : G.IsSRGWith 28 12 6 4) :
    HasSum (fun m : ℕ => (D G ^ m).trace / (m.factorial : ℝ))
      (Real.exp 42 + 7 * Real.exp (-6) + 20) := by
  rw [D_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 42 (-6) 0

/-- Exact Distance-Laplacian spectral decomposition: `DL = 0·E₀ + 48·E₁ + 42·E₂`. -/
theorem DL_eq_spectral : DL G = (0 : ℝ) • E0 + (48 : ℝ) • E1 G + (42 : ℝ) • E2 G := by
  ext u v
  simp only [DL, D, E0, E1, E2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Distance-Laplacian annihilating cubic: `DL (DL - 48I) (DL - 42I) = 0`. -/
theorem DL_annihilating_cubic (h : G.IsSRGWith 28 12 6 4) :
    DL G * (DL G - (48 : ℝ) • 1) * (DL G - (42 : ℝ) • 1) = 0 := by
  have hc := spectral_combo_cubic G h 0 48 42
  rw [← DL_eq_spectral G] at hc
  simpa using hc

/-- Exact Distance-Laplacian power-trace moments (coefficients `(0, 48, 42)` with idempotent traces
`(1, 7, 20)`). -/
theorem DL_pow_trace (h : G.IsSRGWith 28 12 6 4) (m : ℕ) :
    (DL G ^ m).trace = (0 : ℝ) ^ m + 7 * (48 : ℝ) ^ m + 20 * (42 : ℝ) ^ m := by
  rw [DL_eq_spectral G]
  exact spectral_combo_pow_trace G h 0 48 42 m

/-- Exact Distance-Laplacian exponential trace series (Estrada index):
`1 + 7 exp 48 + 20 exp 42`. -/
theorem DL_estrada_hasSum (h : G.IsSRGWith 28 12 6 4) :
    HasSum (fun m : ℕ => (DL G ^ m).trace / (m.factorial : ℝ))
      (1 + 7 * Real.exp 48 + 20 * Real.exp 42) := by
  rw [DL_eq_spectral G]
  simpa [Real.exp_zero] using spectral_combo_estrada G h 0 48 42

end BoseMesner

/-- Weighted absolute sum `1·|c₀| + 7·|c₁| + 20·|c₂|` of Bose–Mesner spectral coefficients
corresponding to the idempotent traces `(tr E₀, tr E₁, tr E₂) = (1, 7, 20)`.
Note: this evaluates the Bose–Mesner coefficient arithmetic directly rather than invoking a
spectral-theorem eigenvalue decomposition. -/
def bmCoeffEnergy (c0 c1 c2 : ℝ) : ℝ :=
  1 * |c0| + 7 * |c1| + 20 * |c2|

/-- Bose–Mesner coefficient energy for adjacency coefficients `(12, 4, -2)` is `80`. -/
theorem adjacency_bmCoeffEnergy_eq : bmCoeffEnergy 12 4 (-2) = 80 := by
  simp only [bmCoeffEnergy]
  norm_num

/-- Bose–Mesner coefficient energy for centered Laplacian coefficients `(-12, -4, 2)`
(relative to average degree `12`) is `80`. -/
theorem laplacian_bmCoeffEnergy_eq : bmCoeffEnergy (-12) (-4) 2 = 80 := by
  simp only [bmCoeffEnergy]
  norm_num

/-- Bose–Mesner coefficient energy for distance coefficients `(42, -6, 0)` is `84`. -/
theorem distance_bmCoeffEnergy_eq : bmCoeffEnergy 42 (-6) 0 = 84 := by
  simp only [bmCoeffEnergy]
  norm_num

/-- Bose–Mesner coefficient energy for centered Distance-Laplacian coefficients `(-42, 6, 0)`
(relative to mean transmission `42`) is `84`. -/
theorem distance_laplacian_bmCoeffEnergy_eq : bmCoeffEnergy (-42) 6 0 = 84 := by
  simp only [bmCoeffEnergy]
  norm_num

/-! ### 4. Five-Matrix Power-Trace Moment Equality of `T(8)` and the Three Chang Graphs -/

/-- Equal adjacency power-trace moments of all orders for any two `SRG(28, 12, 6, 4)` graphs
(equivalent over `ℝ` to cospectrality via Newton's identities). -/
theorem srg28_A_trace_moments_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    (A G ^ m).trace = (A H ^ m).trace := by
  rw [A_pow_trace G hG m, A_pow_trace H hH m]

/-- Equal Laplacian power-trace moments of all orders for any two `SRG(28, 12, 6, 4)` graphs
(equivalent over `ℝ` to cospectrality via Newton's identities). -/
theorem srg28_L_trace_moments_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    (L G ^ m).trace = (L H ^ m).trace := by
  rw [L_pow_trace G hG m, L_pow_trace H hH m]

/-- Equal signless-Laplacian power-trace moments of all orders for any two `SRG(28, 12, 6, 4)`
graphs (equivalent over `ℝ` to cospectrality via Newton's identities). -/
theorem srg28_Q_trace_moments_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    (Q G ^ m).trace = (Q H ^ m).trace := by
  rw [Q_pow_trace G hG m, Q_pow_trace H hH m]

/-- Equal distance-matrix power-trace moments of all orders for any two `SRG(28, 12, 6, 4)` graphs
(equivalent over `ℝ` to cospectrality via Newton's identities). -/
theorem srg28_D_trace_moments_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    (D G ^ m).trace = (D H ^ m).trace := by
  rw [D_pow_trace G hG m, D_pow_trace H hH m]

/-- Equal Distance-Laplacian power-trace moments of all orders for any two `SRG(28, 12, 6, 4)`
graphs (equivalent over `ℝ` to cospectrality via Newton's identities). -/
theorem srg28_DL_trace_moments_eq {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    (DL G ^ m).trace = (DL H ^ m).trace := by
  rw [DL_pow_trace G hG m, DL_pow_trace H hH m]

/-- Five-matrix power-trace moment equality for any two `SRG(28, 12, 6, 4)` graphs. -/
def AllFiveTraceMomentsEq (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (m : ℕ) : Prop :=
  (A G ^ m).trace = (A H ^ m).trace ∧
  (L G ^ m).trace = (L H ^ m).trace ∧
  (Q G ^ m).trace = (Q H ^ m).trace ∧
  (D G ^ m).trace = (D H ^ m).trace ∧
  (DL G ^ m).trace = (DL H ^ m).trace

theorem srg28_all_five_trace_moments_eq {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) (m : ℕ) :
    AllFiveTraceMomentsEq G H m :=
  ⟨srg28_A_trace_moments_eq hG hH m,
   srg28_L_trace_moments_eq hG hH m,
   srg28_Q_trace_moments_eq hG hH m,
   srg28_D_trace_moments_eq hG hH m,
   srg28_DL_trace_moments_eq hG hH m⟩

theorem srg28_A_estrada_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) :
    (∑' m : ℕ, (A G ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (A H ^ m).trace / (m.factorial : ℝ)) := by
  rw [(A_estrada_hasSum G hG).tsum_eq, (A_estrada_hasSum H hH).tsum_eq]

theorem srg28_L_estrada_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) :
    (∑' m : ℕ, (L G ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (L H ^ m).trace / (m.factorial : ℝ)) := by
  rw [(L_estrada_hasSum G hG).tsum_eq, (L_estrada_hasSum H hH).tsum_eq]

theorem srg28_Q_estrada_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) :
    (∑' m : ℕ, (Q G ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (Q H ^ m).trace / (m.factorial : ℝ)) := by
  rw [(Q_estrada_hasSum G hG).tsum_eq, (Q_estrada_hasSum H hH).tsum_eq]

theorem srg28_D_estrada_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) :
    (∑' m : ℕ, (D G ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (D H ^ m).trace / (m.factorial : ℝ)) := by
  rw [(D_estrada_hasSum G hG).tsum_eq, (D_estrada_hasSum H hH).tsum_eq]

theorem srg28_DL_estrada_equal {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsSRGWith 28 12 6 4) (hH : H.IsSRGWith 28 12 6 4) :
    (∑' m : ℕ, (DL G ^ m).trace / (m.factorial : ℝ)) =
      (∑' m : ℕ, (DL H ^ m).trace / (m.factorial : ℝ)) := by
  rw [(DL_estrada_hasSum G hG).tsum_eq, (DL_estrada_hasSum H hH).tsum_eq]

/-- `T(8)` and `Chang1` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem t8_chang1_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq t8Graph chang1Graph m :=
  srg28_all_five_trace_moments_eq t8Graph_isSRG chang1Graph_isSRG m

/-- `T(8)` and `Chang2` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem t8_chang2_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq t8Graph chang2Graph m :=
  srg28_all_five_trace_moments_eq t8Graph_isSRG chang2Graph_isSRG m

/-- `T(8)` and `Chang3` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem t8_chang3_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq t8Graph chang3Graph m :=
  srg28_all_five_trace_moments_eq t8Graph_isSRG chang3Graph_isSRG m

/-- `Chang1` and `Chang2` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem chang1_chang2_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq chang1Graph chang2Graph m :=
  srg28_all_five_trace_moments_eq chang1Graph_isSRG chang2Graph_isSRG m

/-- `Chang1` and `Chang3` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem chang1_chang3_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq chang1Graph chang3Graph m :=
  srg28_all_five_trace_moments_eq chang1Graph_isSRG chang3Graph_isSRG m

/-- `Chang2` and `Chang3` have identical power-trace moments across `(A, L, Q, D, DL)`. -/
theorem chang2_chang3_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq chang2Graph chang3Graph m :=
  srg28_all_five_trace_moments_eq chang2Graph_isSRG chang3Graph_isSRG m

/-- All `6` pairs among `T(8)`, `Chang1`, `Chang2`, and `Chang3` have identical power-trace
moments of every order `m` across all five matrices `(A, L, Q, D, DL)` (equivalent over `ℝ` to
five-matrix cospectrality via Newton's identities). -/
theorem four_srg28_all_five_trace_moments_eq (m : ℕ) :
    AllFiveTraceMomentsEq t8Graph chang1Graph m ∧
    AllFiveTraceMomentsEq t8Graph chang2Graph m ∧
    AllFiveTraceMomentsEq t8Graph chang3Graph m ∧
    AllFiveTraceMomentsEq chang1Graph chang2Graph m ∧
    AllFiveTraceMomentsEq chang1Graph chang3Graph m ∧
    AllFiveTraceMomentsEq chang2Graph chang3Graph m :=
  ⟨t8_chang1_all_five_trace_moments_eq m,
   t8_chang2_all_five_trace_moments_eq m,
   t8_chang3_all_five_trace_moments_eq m,
   chang1_chang2_all_five_trace_moments_eq m,
   chang1_chang3_all_five_trace_moments_eq m,
   chang2_chang3_all_five_trace_moments_eq m⟩

/-! ### 5. Pairwise Non-Isomorphism of `T(8)` and the Three Chang Graphs -/

/-- A graph contains a `K₇` clique if there is a map `f : Fin 7 → V` of pairwise adjacent
vertices. -/
def HasK7 (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 7 → V, ∀ i j : Fin 7, i ≠ j → G.Adj (f i) (f j)

/-- `HasK7` is an isomorphism invariant. -/
theorem HasK7.map {G H : SimpleGraph V} (e : G ≃g H) (h : HasK7 G) : HasK7 H := by
  rcases h with ⟨f, hf⟩
  exact ⟨fun i => e (f i), fun i j hij => e.map_rel_iff.mpr (hf i j hij)⟩

/-- `T(8)` contains a `K₇` clique: the 7 pairs `{0, 1}, {0, 2}, ..., {0, 7}` sharing vertex `0`. -/
theorem t8Graph_hasK7 : HasK7 t8Graph := by
  refine ⟨fun i => ⟨i.val, by omega⟩, ?_⟩
  decide

/-- Number of common neighbors of `u, v, w` (equivalently, the degree of `w` inside the
induced common neighborhood `N(u) ∩ N(v)`). -/
def commonNbrDeg (G : SimpleGraph V) [DecidableRel G.Adj] (u v w : V) : ℕ :=
  (Finset.univ.filter (fun x : V => G.Adj u x ∧ G.Adj v x ∧ G.Adj w x)).card

/-- Number of vertices `w ∈ N(u) ∩ N(v)` whose degree inside `N(u) ∩ N(v)` is at least `4`. -/
def deg4CommonNbrCount (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℕ :=
  (Finset.univ.filter (fun w : V =>
    G.Adj u w ∧ G.Adj v w ∧ 4 ≤ commonNbrDeg G u v w)).card

/-- **Key `K₇` Obstruction Lemma**: If `G` contains a `K₇` clique `{f 0, ..., f 6}`, then for the
edge `(f 0, f 1)`, the 5 remaining vertices `f 2, ..., f 6` all lie in `N(f 0) ∩ N(f 1)` and each
has degree at least `4` inside `N(f 0) ∩ N(f 1)`. -/
theorem HasK7.exists_edge_five_deg4_commonNbrs {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : HasK7 G) :
    ∃ u v : V, G.Adj u v ∧ 5 ≤ deg4CommonNbrCount G u v := by
  rcases h with ⟨f, hf⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hadj := hf i j hne
    rw [hij] at hadj
    exact G.loopless.irrefl (f j) hadj
  refine ⟨f 0, f 1, hf 0 1 (by decide), ?_⟩
  let tail : Finset (Fin 7) := {2, 3, 4, 5, 6}
  have htail_card : tail.card = 5 := by decide
  have hsub : tail.image f ⊆
      Finset.univ.filter (fun w : V =>
        G.Adj (f 0) w ∧ G.Adj (f 1) w ∧ 4 ≤ commonNbrDeg G (f 0) (f 1) w) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    have hi0 : (0 : Fin 7) ≠ i := by
      simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    have hi1 : (1 : Fin 7) ≠ i := by
      simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> decide
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0 i hi0, hf 1 i hi1, ?_⟩
    have hsub_i : (tail.erase i).image f ⊆
        Finset.univ.filter (fun x : V => G.Adj (f 0) x ∧ G.Adj (f 1) x ∧ G.Adj (f i) x) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hj_tail : j ∈ tail := (Finset.mem_erase.mp hj).2
      have hj0 : (0 : Fin 7) ≠ j := by
        simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hj_tail
        rcases hj_tail with rfl | rfl | rfl | rfl | rfl <;> decide
      have hj1 : (1 : Fin 7) ≠ j := by
        simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hj_tail
        rcases hj_tail with rfl | rfl | rfl | rfl | rfl <;> decide
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf 0 j hj0, hf 1 j hj1, hf i j hji.symm⟩
    have hcard_erase : ((tail.erase i).image f).card = 4 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_erase_of_mem hi, htail_card]
    calc
      4 = ((tail.erase i).image f).card := hcard_erase.symm
      _ ≤ commonNbrDeg G (f 0) (f 1) (f i) := Finset.card_le_card hsub_i
  have hcard_tail : (tail.image f).card = 5 := by
    rw [Finset.card_image_of_injective _ hf_inj, htail_card]
  calc
    5 = (tail.image f).card := hcard_tail.symm
    _ ≤ deg4CommonNbrCount G (f 0) (f 1) := Finset.card_le_card hsub

private def noFiveDeg4Check (adj : V → V → Bool) : Bool :=
  all28 fun u =>
    all28 fun v =>
      if adj u v then
        count28 (fun w =>
          adj u w && adj v w &&
          (4 ≤ count28 (fun x => adj u x && adj v x && adj w x))) < 5
      else true

private theorem not_hasK7_of_check (G : SimpleGraph V) [DecidableRel G.Adj]
    (adj : V → V → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true)
    (hchk : noFiveDeg4Check adj = true) :
    ¬ HasK7 G := by
  intro hk7
  rcases hk7.exists_edge_five_deg4_commonNbrs with ⟨u, v, huv, h5⟩
  have hv := all28_spec (all28_spec hchk u) v
  have huvB : adj u v = true := (hadj u v).mp huv
  simp only [huvB, ↓reduceIte, decide_eq_true_eq] at hv
  have heq :
      count28 (fun w =>
        adj u w && adj v w &&
        (4 ≤ count28 (fun x => adj u x && adj v x && adj w x))) =
      deg4CommonNbrCount G u v := by
    rw [count28_eq_card_filter, deg4CommonNbrCount]
    congr 1
    ext w
    have hdeg :
        count28 (fun x => adj u x && adj v x && adj w x) = commonNbrDeg G u v w := by
      rw [count28_eq_card_filter, commonNbrDeg]
      congr 1
      ext x
      simp [hadj, Bool.and_eq_true, and_assoc]
    simp [hadj, hdeg, Bool.and_eq_true, and_assoc]
  omega

private theorem chang1_noFiveDeg4 : noFiveDeg4Check (switchAdjB chang1Set) = true := by decide
private theorem chang2_noFiveDeg4 : noFiveDeg4Check (switchAdjB chang2Set) = true := by decide
private theorem chang3_noFiveDeg4 : noFiveDeg4Check (switchAdjB chang3Set) = true := by decide

/-- The 1st Chang graph is `K₇`-free. -/
theorem chang1Graph_K7_free : ¬ HasK7 chang1Graph :=
  not_hasK7_of_check chang1Graph (switchAdjB chang1Set) (seidelSwitch_t8_adj_iff chang1Set)
    chang1_noFiveDeg4

/-- The 2nd Chang graph is `K₇`-free. -/
theorem chang2Graph_K7_free : ¬ HasK7 chang2Graph :=
  not_hasK7_of_check chang2Graph (switchAdjB chang2Set) (seidelSwitch_t8_adj_iff chang2Set)
    chang2_noFiveDeg4

/-- The 3rd Chang graph is `K₇`-free. -/
theorem chang3Graph_K7_free : ¬ HasK7 chang3Graph :=
  not_hasK7_of_check chang3Graph (switchAdjB chang3Set) (seidelSwitch_t8_adj_iff chang3Set)
    chang3_noFiveDeg4

/-- **Non-isomorphism (`T(8) ≄g Chang1`)** via `K₇` clique obstruction. -/
theorem t8_not_iso_chang1 : IsEmpty (t8Graph ≃g chang1Graph) :=
  ⟨fun e => chang1Graph_K7_free (t8Graph_hasK7.map e)⟩

/-- **Non-isomorphism (`T(8) ≄g Chang2`)** via `K₇` clique obstruction. -/
theorem t8_not_iso_chang2 : IsEmpty (t8Graph ≃g chang2Graph) :=
  ⟨fun e => chang2Graph_K7_free (t8Graph_hasK7.map e)⟩

/-- **Non-isomorphism (`T(8) ≄g Chang3`)** via `K₇` clique obstruction. -/
theorem t8_not_iso_chang3 : IsEmpty (t8Graph ≃g chang3Graph) :=
  ⟨fun e => chang3Graph_K7_free (t8Graph_hasK7.map e)⟩

/-! #### Common-Neighborhood Degree Spectrum Obstruction (Separating All Four Graphs) -/

/-- `HasCommonNbrDeg G d` asserts that there exists a triangle `(u, v, w)` in `G` such that `w`
has exact degree `d` inside the induced common neighborhood `N(u) ∩ N(v)`. -/
def HasCommonNbrDeg (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w ∧ commonNbrDeg G u v w = d

/-- `HasCommonNbrDeg` is an isomorphism invariant. -/
theorem HasCommonNbrDeg.map {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {d : ℕ} (h : HasCommonNbrDeg G d) : HasCommonNbrDeg H d := by
  rcases h with ⟨u, v, w, huv, huw, hvw, hdeg⟩
  refine ⟨e u, e v, e w, e.map_rel_iff.mpr huv, e.map_rel_iff.mpr huw, e.map_rel_iff.mpr hvw, ?_⟩
  rw [← hdeg, commonNbrDeg, commonNbrDeg]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨e.map_rel_iff.mp (by simpa using hx.1),
           e.map_rel_iff.mp (by simpa using hx.2.1),
           e.map_rel_iff.mp (by simpa using hx.2.2)⟩
  · intro x _ y _ hxy
    exact e.symm.injective hxy
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨e.map_rel_iff.mpr hy.1, e.map_rel_iff.mpr hy.2.1, e.map_rel_iff.mpr hy.2.2⟩

private def noCommonNbrDegCheck (adj : V → V → Bool) (d : ℕ) : Bool :=
  all28 fun u =>
    all28 fun v =>
      if adj u v then
        all28 fun w =>
          if adj u w && adj v w then
            count28 (fun x => adj u x && adj v x && adj w x) != d
          else true
      else true

private theorem not_hasCommonNbrDeg_of_check (G : SimpleGraph V) [DecidableRel G.Adj]
    (adj : V → V → Bool) (hadj : ∀ u v, G.Adj u v ↔ adj u v = true) (d : ℕ)
    (hchk : noCommonNbrDegCheck adj d = true) :
    ¬ HasCommonNbrDeg G d := by
  rintro ⟨u, v, w, huv, huw, hvw, hdeg⟩
  have hv := all28_spec (all28_spec hchk u) v
  have huvB : adj u v = true := (hadj u v).mp huv
  simp only [huvB, ↓reduceIte] at hv
  have hw := all28_spec hv w
  have huwB : adj u w = true := (hadj u w).mp huw
  have hvwB : adj v w = true := (hadj v w).mp hvw
  simp only [huwB, hvwB, Bool.and_self, ↓reduceIte, bne_iff_ne, ne_eq] at hw
  have hcnt : count28 (fun x => adj u x && adj v x && adj w x) = commonNbrDeg G u v w := by
    rw [count28_eq_card_filter, commonNbrDeg]
    congr 1
    ext x
    simp [hadj, Bool.and_eq_true, and_assoc]
  rw [hcnt] at hw
  exact hw hdeg

/-- In `T(8)`, the triangle `{(0,1), (0,2), (1,2)}` has common-neighborhood degree `0`. -/
theorem t8Graph_has_cnDeg_0 : HasCommonNbrDeg t8Graph 0 := by
  refine ⟨0, 1, 7, by decide, by decide, by decide, ?_⟩
  have h : count28 (fun x => t8AdjB 0 x && t8AdjB 1 x && t8AdjB 7 x) = 0 := by decide
  rw [count28_eq_card_filter] at h
  have hset :
      Finset.univ.filter (fun x : V => t8Graph.Adj 0 x ∧ t8Graph.Adj 1 x ∧ t8Graph.Adj 7 x) =
        Finset.univ.filter (fun x : V => (t8AdjB 0 x && t8AdjB 1 x && t8AdjB 7 x) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, and_assoc]
    rfl
  rw [commonNbrDeg, hset, h]

/-- In `Chang1`, the triangle on vertices `1, 3, 14` (pairs `(0,2), (0,4), (2,4)`) has
common-neighborhood degree `1`. -/
theorem chang1Graph_has_cnDeg_1 : HasCommonNbrDeg chang1Graph 1 := by
  refine ⟨1, 3, 14, by decide, by decide, by decide, ?_⟩
  have h :
      count28 (fun x =>
        switchAdjB chang1Set 1 x && switchAdjB chang1Set 3 x && switchAdjB chang1Set 14 x) = 1 := by
    decide
  rw [count28_eq_card_filter] at h
  have hset :
      Finset.univ.filter (fun x : V =>
          chang1Graph.Adj 1 x ∧ chang1Graph.Adj 3 x ∧ chang1Graph.Adj 14 x) =
        Finset.univ.filter (fun x : V =>
          (switchAdjB chang1Set 1 x && switchAdjB chang1Set 3 x && switchAdjB chang1Set 14 x) = true) := by
    ext x
    simp [chang1Graph, seidelSwitch_t8_adj_iff, Bool.and_eq_true, and_assoc]
  rw [commonNbrDeg, hset, h]

/-- In `Chang3`, the triangle on vertices `0, 1, 7` (pairs `(0,1), (0,2), (1,2)`) has
common-neighborhood degree `5`. -/
theorem chang3Graph_has_cnDeg_5 : HasCommonNbrDeg chang3Graph 5 := by
  refine ⟨0, 1, 7, by decide, by decide, by decide, ?_⟩
  have h :
      count28 (fun x =>
        switchAdjB chang3Set 0 x && switchAdjB chang3Set 1 x && switchAdjB chang3Set 7 x) = 5 := by
    decide
  rw [count28_eq_card_filter] at h
  have hset :
      Finset.univ.filter (fun x : V =>
          chang3Graph.Adj 0 x ∧ chang3Graph.Adj 1 x ∧ chang3Graph.Adj 7 x) =
        Finset.univ.filter (fun x : V =>
          (switchAdjB chang3Set 0 x && switchAdjB chang3Set 1 x && switchAdjB chang3Set 7 x) = true) := by
    ext x
    simp [chang3Graph, seidelSwitch_t8_adj_iff, Bool.and_eq_true, and_assoc]
  rw [commonNbrDeg, hset, h]

private theorem chang1_no_cnDeg_0_chk : noCommonNbrDegCheck (switchAdjB chang1Set) 0 = true := by
  decide
private theorem chang2_no_cnDeg_1_chk : noCommonNbrDegCheck (switchAdjB chang2Set) 1 = true := by
  decide
private theorem chang3_no_cnDeg_1_chk : noCommonNbrDegCheck (switchAdjB chang3Set) 1 = true := by
  decide
private theorem chang2_no_cnDeg_5_chk : noCommonNbrDegCheck (switchAdjB chang2Set) 5 = true := by
  decide

theorem chang1Graph_no_cnDeg_0 : ¬ HasCommonNbrDeg chang1Graph 0 :=
  not_hasCommonNbrDeg_of_check chang1Graph (switchAdjB chang1Set)
    (seidelSwitch_t8_adj_iff chang1Set) 0 chang1_no_cnDeg_0_chk

theorem chang2Graph_no_cnDeg_1 : ¬ HasCommonNbrDeg chang2Graph 1 :=
  not_hasCommonNbrDeg_of_check chang2Graph (switchAdjB chang2Set)
    (seidelSwitch_t8_adj_iff chang2Set) 1 chang2_no_cnDeg_1_chk

theorem chang3Graph_no_cnDeg_1 : ¬ HasCommonNbrDeg chang3Graph 1 :=
  not_hasCommonNbrDeg_of_check chang3Graph (switchAdjB chang3Set)
    (seidelSwitch_t8_adj_iff chang3Set) 1 chang3_no_cnDeg_1_chk

theorem chang2Graph_no_cnDeg_5 : ¬ HasCommonNbrDeg chang2Graph 5 :=
  not_hasCommonNbrDeg_of_check chang2Graph (switchAdjB chang2Set)
    (seidelSwitch_t8_adj_iff chang2Set) 5 chang2_no_cnDeg_5_chk

/-- **Second independent proof (`T(8) ≄g Chang1`)** via common-neighborhood degree `0`. -/
theorem t8_not_iso_chang1_via_cnDeg : IsEmpty (t8Graph ≃g chang1Graph) :=
  ⟨fun e => chang1Graph_no_cnDeg_0 (t8Graph_has_cnDeg_0.map e)⟩

/-- **Non-isomorphism (`Chang1 ≄g Chang2`)** via common-neighborhood degree `1`. -/
theorem chang1_not_iso_chang2 : IsEmpty (chang1Graph ≃g chang2Graph) :=
  ⟨fun e => chang2Graph_no_cnDeg_1 (chang1Graph_has_cnDeg_1.map e)⟩

/-- **Non-isomorphism (`Chang1 ≄g Chang3`)** via common-neighborhood degree `1`. -/
theorem chang1_not_iso_chang3 : IsEmpty (chang1Graph ≃g chang3Graph) :=
  ⟨fun e => chang3Graph_no_cnDeg_1 (chang1Graph_has_cnDeg_1.map e)⟩

/-- **Non-isomorphism (`Chang2 ≄g Chang3`)** via common-neighborhood degree `5`. -/
theorem chang2_not_iso_chang3 : IsEmpty (chang2Graph ≃g chang3Graph) :=
  ⟨fun e => chang2Graph_no_cnDeg_5 (chang3Graph_has_cnDeg_5.map e.symm)⟩

/-- **Pairwise Non-Isomorphism of `T(8)` and the Three Chang Graphs**: All four
`SRG(28, 12, 6, 4)` graphs (`T(8)`, `Chang1`, `Chang2`, `Chang3`) are pairwise non-isomorphic. -/
theorem four_srg28_pairwise_nonisomorphic :
    IsEmpty (t8Graph ≃g chang1Graph) ∧
    IsEmpty (t8Graph ≃g chang2Graph) ∧
    IsEmpty (t8Graph ≃g chang3Graph) ∧
    IsEmpty (chang1Graph ≃g chang2Graph) ∧
    IsEmpty (chang1Graph ≃g chang3Graph) ∧
    IsEmpty (chang2Graph ≃g chang3Graph) :=
  ⟨t8_not_iso_chang1, t8_not_iso_chang2, t8_not_iso_chang3,
   chang1_not_iso_chang2, chang1_not_iso_chang3, chang2_not_iso_chang3⟩

end CospectralSRGChang28
