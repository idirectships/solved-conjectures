import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic

/-!
# The friendship theorem

In a finite nonempty graph where each pair of distinct vertices has exactly
one common neighbor, some vertex is adjacent to every other vertex. We follow
the spectral proof: nonadjacency forces equal degrees, and the trace of the
adjacency matrix forces a regular example of degree at least two to be a triangle.
The final section derives the windmill structure corollaries: every non-universal
vertex has a unique partner and degree `2`, and the graph has odd order.

Note: Mathlib's archive already contains a formalization of this theorem
(`Archive/Wiedijk100Theorems/Friendship.lean`). This standalone module presents
a self-contained Hermitian-spectrum route via `Matrix.IsHermitian.eigenvalues`
together with the windmill characterization corollaries.
-/

set_option autoImplicit false

namespace FriendshipTheorem

open Finset Matrix
open scoped BigOperators Matrix

noncomputable section

variable {V : Type*} (G : SimpleGraph V)

/-- A politician is adjacent to every other vertex. -/
def HasUniversalVertex : Prop := ∃ p : V, ∀ v : V, v ≠ p → G.Adj p v

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A finite graph is a friendship graph if every pair of distinct vertices has
exactly one common neighbor. -/
def IsFriendshipGraph : Prop :=
  ∀ u v : V, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card = 1

theorem friendship_iff_existsUnique : IsFriendshipGraph G ↔
    ∀ u v : V, u ≠ v → ∃! w, G.Adj u w ∧ G.Adj v w := by
  simp only [IsFriendshipGraph, card_eq_one_iff_existsUnique, mem_inter,
    SimpleGraph.mem_neighborFinset]

theorem friendship_iff_commonNeighbors_toFinset : IsFriendshipGraph G ↔
    ∀ u v : V, u ≠ v → (G.commonNeighbors u v).toFinset.card = 1 := by
  simp only [friendship_iff_existsUnique, card_eq_one_iff_existsUnique, Set.mem_toFinset,
    SimpleGraph.mem_commonNeighbors]

theorem friendship_iff_commonNeighbors_ncard : IsFriendshipGraph G ↔
    ∀ u v : V, u ≠ v → (G.commonNeighbors u v).ncard = 1 := by
  simp only [Set.ncard_eq_toFinset_card', friendship_iff_commonNeighbors_toFinset]

theorem no_four_cycle (h : IsFriendshipGraph G) {a b c d : V} (hac : a ≠ c) (hbd : b ≠ d) :
    ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) := by
  rintro ⟨hab, hbc, hcd, hda⟩
  exact hbd (((friendship_iff_existsUnique G).mp h a c hac).unique
    ⟨hab, hbc.symm⟩ ⟨hda.symm, hcd⟩)

/-- Send a neighbor of `u` to its unique common neighbor with `v`. Its image
and `u` in turn have a unique common neighbor, which recovers the input. -/
private theorem degree_le_of_not_adj (h : IsFriendshipGraph G) {u v : V}
    (hn : ¬ G.Adj u v) : G.degree u ≤ G.degree v := by
  let N := fun a ↦ ↥(G.neighborFinset a)
  have adj {a} (x : N a) : G.Adj a x := (G.mem_neighborFinset _ _).mp x.property
  have common (x : N u) := (friendship_iff_existsUnique G).mp h (x : V) v
    (fun he ↦ hn (he ▸ adj x))
  let f (x : N u) : N v :=
    ⟨(common x).choose, (G.mem_neighborFinset _ _).mpr (common x).choose_spec.1.2⟩
  have edge (x : N u) : G.Adj (x : V) (f x) := (common x).choose_spec.1.1
  have hinj : Function.Injective f := by
    intro x y he
    have hu : u ≠ (f x : V) := fun eq ↦ hn (eq ▸ (adj (f x)).symm)
    apply Subtype.ext
    apply ((friendship_iff_existsUnique G).mp h u (f x) hu).unique
    · exact ⟨adj x, (edge x).symm⟩
    · exact ⟨adj y, he ▸ (edge y).symm⟩
  simpa only [N, Fintype.card_coe, SimpleGraph.card_neighborFinset_eq_degree] using Fintype.card_le_of_injective f hinj

theorem degree_eq_of_nonadjacent (h : IsFriendshipGraph G) {u v : V}
    (hn : ¬ G.Adj u v) : G.degree u = G.degree v :=
  le_antisymm (degree_le_of_not_adj G h hn) (degree_le_of_not_adj G h (fun e ↦ hn e.symm))

variable {k : ℕ}

/-- A `k`-regular friendship graph has `k ^ 2 - k + 1` vertices. Project a
two-step walk without backtracking to its endpoint; friendship gives the inverse
by uniquely determining the intermediate vertex. -/
theorem regular_card (h : IsFriendshipGraph G) (hk : G.IsRegularOfDegree k) [Nonempty V] :
    Fintype.card V = k ^ 2 - k + 1 := by
  let v := Classical.choice ‹Nonempty V›
  let walks := (G.neighborFinset v).sigma fun w ↦ (G.neighborFinset w).erase v
  have mem (w x : V) : (⟨w, x⟩ : Σ _ : V, V) ∈ walks ↔
      G.Adj v w ∧ x ≠ v ∧ G.Adj w x := by simp [walks]
  have endpoints : walks.card = (univ.erase v).card := by
    apply card_bij (fun q _ ↦ q.2)
    · rintro ⟨w, x⟩ hw
      exact mem_erase.mpr ⟨((mem w x).mp hw).2.1, mem_univ x⟩
    · rintro ⟨w, x⟩ hw ⟨w', x'⟩ hw' (rfl : x = x')
      obtain ⟨ha, hn, hb⟩ := (mem w x).mp hw
      obtain ⟨ha', _, hb'⟩ := (mem w' x).mp hw'
      congr 1
      exact ((friendship_iff_existsUnique G).mp h v x hn.symm).unique
        ⟨ha, hb.symm⟩ ⟨ha', hb'.symm⟩
    · intro x hx
      obtain ⟨w, ⟨ha, hb⟩, _⟩ :=
        (friendship_iff_existsUnique G).mp h v x (mem_erase.mp hx).1.symm
      exact ⟨⟨w, x⟩, (mem w x).mpr ⟨ha, (mem_erase.mp hx).1, hb.symm⟩, rfl⟩
  have count : walks.card = k * (k - 1) := by
    dsimp only [walks]
    rw [card_sigma]
    calc
      _ = ∑ _w ∈ G.neighborFinset v, (k - 1) := by
        apply sum_congr rfl
        intro w hw
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr
          ((G.mem_neighborFinset _ _).mp hw).symm), G.card_neighborFinset_eq_degree, hk w]
      _ = _ := by simp [hk v]
  rw [count, card_erase_of_mem (mem_univ v), card_univ] at endpoints
  have hp := Fintype.card_pos (α := V)
  rw [Nat.mul_sub, mul_one, ← sq] at endpoints
  omega

/-- In a friendship graph with at least two vertices, every vertex has degree at
least `2` (the proof exhibits a triangle containing `u`). -/
theorem two_le_degree (h : IsFriendshipGraph G) {u v : V} (huv : u ≠ v) : 2 ≤ G.degree u := by
  have unique := (friendship_iff_existsUnique G).mp h
  obtain ⟨c, ⟨hc, _⟩, _⟩ := unique u v huv
  obtain ⟨d, ⟨hd, hcd⟩, _⟩ := unique u c hc.ne
  rw [← G.card_neighborFinset_eq_degree]
  exact one_lt_card.mpr ⟨c, (G.mem_neighborFinset _ _).mpr hc,
    d, (G.mem_neighborFinset _ _).mpr hd, hcd.ne⟩

theorem regularity_dichotomy [Nonempty V] (h : IsFriendshipGraph G) :
    HasUniversalVertex G ∨
      ∃ k : ℕ, 2 ≤ k ∧ G.IsRegularOfDegree k ∧ Fintype.card V = k ^ 2 - k + 1 := by
  classical
  by_cases hp : HasUniversalVertex G
  · exact Or.inl hp
  have missing (p : V) : ∃ v, v ≠ p ∧ ¬ G.Adj p v := by
    by_contra! hall
    exact hp ⟨p, hall⟩
  let u := Classical.choice ‹Nonempty V›
  obtain ⟨v, hv, huv⟩ := missing u
  have hvdeg := degree_eq_of_nonadjacent G h huv
  obtain ⟨c, _, hc⟩ := (friendship_iff_existsUnique G).mp h u v hv.symm
  have away (w : V) (hw : w ≠ c) : G.degree w = G.degree u := by
    by_cases ha : G.Adj u w
    · have hb : ¬ G.Adj v w := fun hb ↦ hw (hc w ⟨ha, hb⟩)
      exact (degree_eq_of_nonadjacent G h hb).symm.trans hvdeg.symm
    · exact (degree_eq_of_nonadjacent G h ha).symm
  have reg : G.IsRegularOfDegree (G.degree u) := by
    intro w
    rcases eq_or_ne w c with rfl | hw
    · obtain ⟨z, hz, hn⟩ := missing w
      exact (degree_eq_of_nonadjacent G h hn).trans (away z hz)
    · exact away w hw
  exact Or.inr ⟨_, two_le_degree G h hv.symm, reg, regular_card G h reg⟩

section Spectrum

omit [Fintype V] [DecidableEq V] in
theorem adjMatrix_isHermitian : (G.adjMatrix ℝ).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, G.adj_comm]

/-- For a `k`-regular friendship graph, `A ^ 2 = (k - 1) • I + J`. The diagonal
counts backtracking walks; off the diagonal there is one two-step walk through
the unique common neighbor. -/
theorem adjacency_square (h : IsFriendshipGraph G) (hk : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ ^ 2 = ((k : ℝ) - 1) • (1 : Matrix V V ℝ) +
      Matrix.of (fun _ _ ↦ (1 : ℝ)) := by
  ext u v
  rcases eq_or_ne u v with rfl | hn
  · rw [sq, G.adjMatrix_mul_self_apply_self, hk]
    simp
  · have walks : (G.neighborFinset u).filter (fun w ↦ G.Adj w v) =
        G.neighborFinset u ∩ G.neighborFinset v := by
      ext w
      simp [G.adj_comm w v]
    simp [sq, -SimpleGraph.mul_adjMatrix_apply, hn, walks, h u v hn]

omit [DecidableEq V] in
theorem regular_mulVec_ones (hk : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ 1 = (k : ℝ) • 1 := by
  funext v
  simp [hk v]

abbrev eigenvalue := (adjMatrix_isHermitian G).eigenvalues
private abbrev vec (i : V) : V → ℝ := (adjMatrix_isHermitian G).eigenvectorBasis i

private theorem vec_ne (i : V) : vec G i ≠ 0 :=
  (WithLp.ofLp_eq_zero 2).ne.2 ((adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.ne_zero i)

private theorem eigen_coordinate (h : IsFriendshipGraph G) (hk : G.IsRegularOfDegree k)
    (i v : V) : (eigenvalue G i ^ 2 - ((k : ℝ) - 1)) * vec G i v = ∑ w, vec G i w := by
  have he : G.adjMatrix ℝ *ᵥ vec G i = eigenvalue G i • vec G i :=
    (adjMatrix_isHermitian G).mulVec_eigenvectorBasis i
  have hh := congrArg (fun M : Matrix V V ℝ ↦ (M *ᵥ vec G i) v) (adjacency_square G h hk)
  simp only [sq, ← mulVec_mulVec, he, mulVec_smul, add_mulVec, smul_mulVec, one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh
  change _ = _ + ∑ w, (1 : ℝ) * vec G i w at hh
  simp only [one_mul] at hh
  linear_combination hh

private theorem degree_in_spectrum [Nonempty V] (hk : G.IsRegularOfDegree k) :
    ∃ j, eigenvalue G j = k := by
  change (k : ℝ) ∈ Set.range (adjMatrix_isHermitian G).eigenvalues
  rw [← (adjMatrix_isHermitian G).spectrum_real_eq_range_eigenvalues,
    ← Matrix.spectrum_toLpLin 2]
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 (1 : V → ℝ))
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, (WithLp.toLp_eq_zero 2).ne.mpr one_ne_zero⟩
  exact congrArg (WithLp.toLp 2) (regular_mulVec_ones G hk)

/-- The degree occurs once in the eigenbasis. All remaining eigenvectors
are orthogonal to the constant direction, so their squared eigenvalue is
`k - 1`. -/
theorem regular_eigenvalues [Nonempty V] (h : IsFriendshipGraph G) (hk : G.IsRegularOfDegree k)
    (hk₂ : 2 ≤ k) :
    ∃ j, (∀ i, eigenvalue G i = k ↔ i = j) ∧ ∀ i, i ≠ j →
      eigenvalue G i = √((k : ℝ) - 1) ∨ eigenvalue G i = -√((k : ℝ) - 1) := by
  obtain ⟨j, hj⟩ := degree_in_spectrum G hk
  have coeff : (k : ℝ) ^ 2 - (k - 1) ≠ 0 := by nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
  obtain ⟨a, ha⟩ : ∃ a, vec G j a ≠ 0 := Function.ne_iff.mp (vec_ne G j)
  have constant (v : V) : vec G j v = vec G j a := by
    have he := (eigen_coordinate G h hk j v).trans (eigen_coordinate G h hk j a).symm
    rw [hj] at he
    exact mul_left_cancel₀ coeff he
  have square (i : V) (hi : i ≠ j) : eigenvalue G i ^ 2 = (k : ℝ) - 1 := by
    have orth := (adjMatrix_isHermitian G).eigenvectorBasis.orthonormal.inner_eq_zero hi
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at orth
    change ∑ v, vec G j v * vec G i v = 0 at orth
    simp_rw [constant, ← mul_sum] at orth
    obtain ⟨b, hb⟩ : ∃ b, vec G i b ≠ 0 := Function.ne_iff.mp (vec_ne G i)
    have he := eigen_coordinate G h hk i b
    rw [(mul_eq_zero.mp orth).resolve_left ha] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hb)
  refine ⟨j, fun i ↦ ⟨fun he ↦ ?_, fun hij ↦ hij ▸ hj⟩, fun i hi ↦ ?_⟩
  · by_contra hi
    exact coeff (sub_eq_zero.mpr (he ▸ square i hi))
  · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ((square i hi).trans (Real.sq_sqrt (by linarith)).symm)

/-- Multiplicity of `t` in the Hermitian eigenvalue list of `G.adjMatrix ℝ`. -/
def multiplicity (t : ℝ) : ℕ := (univ.filter fun i ↦ eigenvalue G i = t).card

theorem regular_multiplicities [Nonempty V] (h : IsFriendshipGraph G)
    (hk : G.IsRegularOfDegree k) (hk₂ : 2 ≤ k) :
    ∃ r s : ℕ, r = multiplicity G (√((k : ℝ) - 1)) ∧ s = multiplicity G (-√((k : ℝ) - 1)) ∧
      r + s = k ^ 2 - k ∧ (k : ℝ) + ((r : ℝ) - s) * √((k : ℝ) - 1) = 0 := by
  classical
  obtain ⟨j, unique, roots⟩ := regular_eigenvalues G h hk hk₂
  let t := √((k : ℝ) - 1)
  let rest := (univ : Finset V).erase j
  let pos := fun i ↦ eigenvalue G i = t
  have hj := (unique j).mpr rfl
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk₂
  have ht : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hsq : t ^ 2 = (k : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hkt : (k : ℝ) ≠ t := by
    intro he
    rw [← he] at hsq
    nlinarith [sq_nonneg ((k : ℝ) - 1 / 2)]
  have hkn : (k : ℝ) ≠ -t := by linarith
  have hpos : rest.filter pos = univ.filter (fun i ↦ eigenvalue G i = t) := by
    ext i
    simp only [rest, pos, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact ⟨And.right, fun hi ↦ ⟨fun e ↦ hkt (hj.symm.trans (e ▸ hi)), hi⟩⟩
  have hneg : rest.filter (fun i ↦ ¬ pos i) = univ.filter (fun i ↦ eigenvalue G i = -t) := by
    ext i
    simp only [rest, pos, mem_filter, mem_erase, mem_univ, and_true, true_and]
    constructor
    · rintro ⟨hi, hn⟩
      exact (roots i hi).resolve_left hn
    · intro hi
      exact ⟨fun e ↦ hkn (hj.symm.trans (e ▸ hi)), fun he ↦ by linarith [he.symm.trans hi]⟩
  have size := rest.card_filter_add_card_filter_not pos
  have card : rest.card = k ^ 2 - k := by simp [rest, regular_card G h hk]
  refine ⟨_, _, congrArg Finset.card hpos, congrArg Finset.card hneg, size.trans card, ?_⟩
  have trace0 : ∑ i, eigenvalue G i = 0 :=
    (adjMatrix_isHermitian G).trace_eq_sum_eigenvalues.symm.trans (G.trace_adjMatrix ℝ)
  have sum0 : (∑ i ∈ rest, eigenvalue G i) + k = 0 := by
    rw [← hj]
    exact (univ.sum_erase_add _ (mem_univ j)).trans trace0
  have terms (i) (hi : i ∈ rest) : eigenvalue G i = if pos i then t else -t := by
    split_ifs with hp
    · exact hp
    · exact (roots i (mem_erase.mp hi).1).resolve_left hp
  have he := sum_congr (s₁ := rest) rfl terms
  simp only [sum_ite, sum_const, nsmul_eq_mul, mul_neg] at he
  change (k : ℝ) + (_ - _) * t = 0
  linarith only [he, sum0]

end Spectrum

/-- From the trace equation `k + (r - s) * √(k - 1) = 0` with `2 ≤ k`, we have
`k = a ^ 2 + 1` for some `1 ≤ a` with `a ∣ k`. The nonzero degree makes the
square root rational, and its integral value divides the degree by the same
equation. -/
theorem square_root_dvd_degree {r s : ℕ} (hk : 2 ≤ k)
    (trace0 : (k : ℝ) + ((r : ℝ) - s) * √((k : ℝ) - 1) = 0) :
    ∃ a : ℕ, 1 ≤ a ∧ k = a ^ 2 + 1 ∧ a ∣ k := by
  let n := k - 1
  have hn : (n : ℝ) = (k : ℝ) - 1 := by simp [n, Nat.cast_sub (by omega : 1 ≤ k)]
  have he : √(n : ℝ) * ((s : ℝ) - r) = k := by rw [hn]; linarith only [trace0]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hne : (s : ℝ) - r ≠ 0 := by intro hz; rw [hz, mul_zero] at he; linarith
  have hs : IsSquare n := by
    by_contra hns
    apply ((irrational_iff_ne_rational _).mp (irrational_sqrt_natCast_iff.mpr hns))
      (k : ℤ) ((s : ℤ) - r) (by exact_mod_cast hne)
    push_cast
    exact (eq_div_iff hne).mpr he
  obtain ⟨a, ha⟩ := hs
  have hroot : √(n : ℝ) = a := by rw [ha, Nat.cast_mul, Real.sqrt_mul_self (by positivity)]
  rw [hroot] at he
  have heZ : (a : ℤ) * ((s : ℤ) - r) = k := by exact_mod_cast he
  have hdvd : (a : ℤ) ∣ k := ⟨_, heZ.symm⟩
  have heq : k = a ^ 2 + 1 := by change k - 1 = a * a at ha; rw [sq]; omega
  refine ⟨a, ?_, heq, by exact_mod_cast hdvd⟩
  by_contra! h
  have : a = 0 := by omega
  simp [this] at heq
  omega

theorem regular_degree_and_order [Nonempty V] (h : IsFriendshipGraph G)
    (hk : G.IsRegularOfDegree k) (hk₂ : 2 ≤ k) : k = 2 ∧ Fintype.card V = 3 := by
  obtain ⟨_, _, _, _, _, trace0⟩ := regular_multiplicities G h hk hk₂
  obtain ⟨a, _, heq, hdvd⟩ := square_root_dvd_degree hk₂ trace0
  rw [heq] at hdvd
  have hs : a ∣ a ^ 2 := ⟨a, sq a⟩
  have ha : a = 1 := Nat.dvd_one.mp ((Nat.dvd_add_right hs).mp hdvd)
  have hk' : k = 2 := by simpa [ha] using heq
  exact ⟨hk', by rw [regular_card G h hk, hk']; decide⟩

omit [DecidableEq V] in
theorem universal_of_degree_two_order_three (hk : G.IsRegularOfDegree 2) (hn : Fintype.card V = 3) :
    HasUniversalVertex G := by
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let p := Classical.choice nonempty
  have hp := (G.degree_eq_card_sub_one p).mp (by simp [hn, hk p])
  exact ⟨p, fun _ h ↦ hp h.symm⟩

/-- The Erdős–Rényi–Sós friendship theorem: every finite nonempty friendship graph
has a universal vertex adjacent to all others. -/
theorem friendship_theorem [Nonempty V] (h : IsFriendshipGraph G) : HasUniversalVertex G := by
  obtain hp | ⟨k, hk₂, hk, _⟩ := regularity_dichotomy G h
  · exact hp
  · obtain ⟨rfl, hn⟩ := regular_degree_and_order G h hk hk₂
    exact universal_of_degree_two_order_three G hk hn

section Windmill

variable {p : V}

/-- The partner of `v` is the third vertex of its triangle with the politician. -/
theorem windmill_partner (h : IsFriendshipGraph G) (hp : ∀ v, v ≠ p → G.Adj p v)
    {v : V} (hv : v ≠ p) : ∃! w, w ≠ p ∧ G.Adj v w := by
  obtain ⟨w, ⟨hpw, hvw⟩, hw⟩ := (friendship_iff_existsUnique G).mp h p v hv.symm
  exact ⟨w, ⟨hpw.ne.symm, hvw⟩, fun x hx ↦ hw x ⟨hp x hx.1, hx.2⟩⟩

theorem windmill_degree (h : IsFriendshipGraph G) (hp : ∀ v, v ≠ p → G.Adj p v)
    {v : V} (hv : v ≠ p) : G.degree v = 2 := by
  obtain ⟨w, ⟨hw, hvw⟩, unique⟩ := windmill_partner G h hp hv
  have neighbors : G.neighborFinset v = {p, w} := by
    ext x
    simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    constructor
    · intro hx
      exact or_iff_not_imp_left.mpr fun hxp ↦ unique x ⟨hxp, hx⟩
    · rintro (rfl | rfl)
      · exact (hp v hv).symm
      · exact hvw
  rw [← G.card_neighborFinset_eq_degree, neighbors, card_pair hw.symm]

/-- Every friendship graph with a universal vertex has odd order `2 * m + 1`.
The degree sum is three times the number of vertices other than the politician,
so the handshaking lemma makes that number even. -/
theorem windmill_odd_card (h : IsFriendshipGraph G) (hp : ∀ v, v ≠ p → G.Adj p v) :
    ∃ m : ℕ, Fintype.card V = 2 * m + 1 := by
  let others := (univ : Finset V).erase p
  have size : others.card = Fintype.card V - 1 := by simp [others]
  have hpdeg := (G.degree_eq_card_sub_one p).mpr (fun _ hv ↦ hp _ hv.symm)
  have sum : ∑ v ∈ others, G.degree v = 2 * others.card := by
    calc
      _ = ∑ _v ∈ others, 2 := sum_congr rfl fun _ hv ↦ windmill_degree G h hp (mem_erase.mp hv).1
      _ = _ := by simp [Nat.mul_comm]
  have total : (∑ v ∈ others, G.degree v) + G.degree p = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    exact univ.sum_erase_add (fun v ↦ G.degree v) (mem_univ p)
  rw [sum, size, hpdeg] at total
  have hn := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨p⟩)
  exact ⟨(Fintype.card V - 1) / 2, by omega⟩

end Windmill
end
end FriendshipTheorem
