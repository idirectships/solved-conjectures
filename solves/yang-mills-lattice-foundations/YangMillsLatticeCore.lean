import Mathlib

/-!
# YangMillsLatticeCore — Finite-Lattice Gauge-Invariance Lemmas, an Abstract Reflection-Positivity Lemma, and Exact Two-State Transfer-Matrix / Independent-Plaquette Computations

This standalone Lean 4 / Mathlib module proves three independent finite-model and analytic
building blocks for discrete lattice gauge theory with zero `sorry`, zero `native_decide`,
and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Discrete Lattice Gauge Theory & Exact Local Gauge Invariance**
   - Arbitrary directed graphs with involutive edge reversal (`Graph`), link configurations
     (`Links`), and the local gauge `MulAction (V → G) (Links D G)` for any group `G`.
   - Covariance of ordered path holonomy (`hol_gauge`), conjugacy transformation of
     closed-loop / plaquette holonomy (`hol_loop_gauge`), and exact local gauge invariance
     of the Wilson plaquette action (`wilsonAction_gauge`), Boltzmann weight `exp (-S_W)`
     (`boltzmannWeight_gauge`), and normalized finite-group expectations
     (`gaugeExpectation_comp_gaugeEquiv`, `wilsonExpectation_gauge`).
   - Concrete class-function examples for `SU(2)` (`Matrix.specialUnitaryGroup (Fin 2) ℂ`),
     `U(1)` (`Circle`), and `ℤ₂` (`Multiplicative (ZMod 2)`).

2. **Abstract Finite-State Reflection-Positivity / Schur-Product PSD Lemma**
   - On a finite product state space `X × X` with log-weight
     `S(x, y) = s x + s y + ∑ i, c i * A i x * A i y` (`c i ≥ 0`, using the `exp (+S)`
     convention), proves `reflectionPositivity` (`B(F, F) ≥ 0`) for real-valued observables
     `F : X → ℝ` via exact power-series / Schur-product expansion through `HasSum` and
     `tsum_nonneg`.
   - Proves strict positivity of the partition function (`reflectionPartition_pos`),
     normalized reflection positivity (`normalizedReflectionForm_nonneg`), and the
     reflection-positivity Cauchy–Schwarz inequality (`reflection_cauchy_schwarz`).

3. **Independent-Plaquette `ℤ₂` Area Law & Two-State 1D Ising Transfer-Matrix Spectral Gap**
   - Under independent `±1` plaquette weights on a finite set `P`, proves
     `areaLawExpectation = (Real.tanh β) ^ R.card = Real.exp (-stringTension β * R.card)`
     with strictly positive `stringTension β = -Real.log (Real.tanh β) > 0` for `β > 0`.
   - For the symmetric 2×2 transfer matrix `transfer β`, proves exact eigenvalues
     `λ₀ = 2 cosh β > λ₁ = 2 sinh β > 0`, strictly positive logarithmic spectral gap
     `spectralGap β = Real.log (λ₀ / λ₁) = -Real.log (Real.tanh β) > 0`, exact exponential
     decay `freeChainCorr β t = Real.exp (-spectralGap β * t)` on the open chain, and the
     exact periodic-ring two-point function `ringCorr β L t = (r^t + r^(L-t)) / (1 + r^L)`
     with finite-volume deviation, thermodynamic limit `L → ∞`, and periodic exponential
     decay upper bounds.

## Honest Scope Notice (What Is NOT Formalized Here)

**These are kernel-checked finite-model and analytic building blocks, NOT a proof of the
4D Clay Millennium Yang–Mills Existence and Mass Gap problem** (no continuum limit `a → 0`,
no 4D infinite-volume limit `L → ∞`, and no uniform weak-coupling `β → ∞` infrared mass
gap for compact simple groups such as `SU(N)`).

Specifically, the three pillars in this file are **formally independent**:
- **Pillar 1 (`Fintype` scope):** `gaugePartitionFunction`, `gaugeExpectation`, and
  `wilsonExpectation_gauge` require `[Fintype (ConfigSpace D G)]`, which covers finite
  gauge groups (e.g. `ℤ₂`) and **excludes continuous Lie groups** (`SU(2)`, `U(1)`), where
  Haar integration is required. `Graph` is an arbitrary involutive digraph and
  `PlaquetteSystem` is an arbitrary finite family of closed walks (no geometric length-4
  plaquette constraint).
- **Pillar 2 (abstract PSD lemma, `exp (+S)` convention):** `reflectionPositivity` is an
  abstract finite-state Schur-product lemma for real-valued observables `F : X → ℝ` with
  the reflection-symmetric log-weight form `s x + s y + K(x, y)` baked into
  `reflectedAction` (using `exp (+S)`, opposite in sign to Pillar 1's `exp (-S_W)`). It is
  **not** derived from `wilsonAction`, does not construct a lattice reflection operator `Θ`
  (reflection acts as the identity on `X`), and does not treat complex-valued observables.
- **Pillar 3 (independent spins & hardcoded 2×2 matrix):** `areaLawExpectation` formalizes
  independent `±1` plaquette variables directly; the planar axial-gauge links-to-plaquettes
  change of variables (`Walk`/`hol`) is **not** formalized here. Similarly, `transfer β` is
  a hardcoded 2×2 1D Ising transfer matrix (not derived from a gauge action), and
  `freeChainCorr` / `ringCorr` are defined directly by matrix-vector / trace formulas
  without a Markov-chain construction. Note also that `spectralGap β → 0` as `β → ∞`.
-/

open scoped BigOperators

noncomputable section

namespace YangMillsLatticeCore

/-! ## Pillar 1: Discrete Lattice Gauge Theory & Exact Local Gauge Invariance -/

/-- A directed graph with an involutive edge-reversal map. -/
structure Graph (V E : Type*) where
  src : E → V
  tgt : E → V
  rev : E → E
  rev_rev : Function.Involutive rev
  src_rev : ∀ e, src (rev e) = tgt e
  tgt_rev : ∀ e, tgt (rev e) = src e

section GaugeTheory

variable {V E G : Type*} [Group G]

/-- Link-variable gauge transformation `(g • U) e = g (src e) * U e * (g (tgt e))⁻¹`. -/
def gauge (D : Graph V E) (g : V → G) (U : E → G) (e : E) : G :=
  g (D.src e) * U e * (g (D.tgt e))⁻¹

@[simp]
theorem gauge_one (D : Graph V E) (U : E → G) :
    gauge D 1 U = U := by
  funext e
  simp [gauge]

theorem gauge_mul (D : Graph V E) (g h : V → G) (U : E → G) :
    gauge D (g * h) U = gauge D g (gauge D h U) := by
  funext e
  simp [gauge, mul_assoc]

/-- Wrapper type for link configurations so `MulAction (V → G) (Links D G)` does not collide
with the pointwise function action. -/
@[ext]
structure Links (D : Graph V E) (G : Type*) where
  val : E → G

instance instMulActionLinks (D : Graph V E) : MulAction (V → G) (Links D G) where
  smul g U := ⟨gauge D g U.val⟩
  one_smul U := by ext e; exact congrFun (gauge_one D U.val) e
  mul_smul g h U := by ext e; exact congrFun (gauge_mul D g h U.val) e

/-- Reversal compatibility of a link configuration: `U (rev e) = (U e)⁻¹`. -/
def Compatible (D : Graph V E) (U : E → G) : Prop :=
  ∀ e, U (D.rev e) = (U e)⁻¹

instance instDecidablePredCompatible [Fintype E] [DecidableEq G] (D : Graph V E) :
    DecidablePred (Compatible (G := G) D) := fun _ =>
  Fintype.decidableForallFintype

theorem compatible_const_one (D : Graph V E) : Compatible D (fun _ => (1 : G)) := by
  intro e
  simp

theorem gauge_compatible (D : Graph V E) (g : V → G) (U : E → G)
    (hU : Compatible D U) : Compatible D (gauge D g U) := by
  intro e
  simp [gauge, D.src_rev, D.tgt_rev, hU e, mul_assoc]

/-- Directed walks indexed by their start and end vertices. -/
inductive Walk (D : Graph V E) : V → V → Type _ where
  | nil (v : V) : Walk D v v
  | cons {v : V} (e : E) (p : Walk D (D.tgt e) v) : Walk D (D.src e) v

/-- Ordered path holonomy (parallel transport) along a walk. -/
def hol {D : Graph V E} (U : E → G) {u v : V} : Walk D u v → G
  | .nil _ => 1
  | .cons e p => U e * hol U p

/-- Exact gauge covariance of path holonomy. -/
theorem hol_gauge {D : Graph V E} (g : V → G) (U : E → G)
    {u v : V} (p : Walk D u v) :
    hol (gauge D g U) p = g u * hol U p * (g v)⁻¹ := by
  induction p with
  | nil => simp [hol]
  | cons e p ih => simp [hol, gauge, ih, mul_assoc]

/-- Closed-loop (and plaquette) holonomy transforms by conjugation at the basepoint. -/
theorem hol_loop_gauge {D : Graph V E} (g : V → G) (U : E → G)
    {v : V} (p : Walk D v v) :
    hol (gauge D g U) p = g v * hol U p * (g v)⁻¹ :=
  hol_gauge g U p

/-- A real-valued class function on `G` (invariant under conjugation). -/
def IsClass (χ : G → ℝ) : Prop :=
  ∀ h x : G, χ (h * x * h⁻¹) = χ x

/-- Exact local gauge invariance of a Wilson loop observable `χ (hol U p)`. -/
theorem wilson_gauge {D : Graph V E} (χ : G → ℝ) (hχ : IsClass χ)
    (g : V → G) (U : E → G) {v : V} (p : Walk D v v) :
    χ (hol (gauge D g U) p) = χ (hol U p) := by
  rw [hol_loop_gauge, hχ]

/-- A finite family of oriented plaquettes (closed walks with chosen basepoints). -/
structure PlaquetteSystem (D : Graph V E) (P : Type*) where
  base : P → V
  face : (p : P) → Walk D (base p) (base p)

/-- Wilson plaquette action `S_W(U) = β ∑_p (normConst - χ(hol U (face p)))`.
Physical convention: `normConst = χ(1)` and `β ≥ 0` (the algebraic gauge-invariance
theorem below holds for arbitrary real `β` and `normConst`). -/
def wilsonAction {D : Graph V E} {P : Type*} [Fintype P]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (β normConst : ℝ) (U : E → G) : ℝ :=
  β * ∑ p : P, (normConst - χ (hol U (PS.face p)))

/-- Exact local gauge invariance of the Wilson plaquette action. -/
theorem wilsonAction_gauge {D : Graph V E} {P : Type*} [Fintype P]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (hχ : IsClass χ)
    (β normConst : ℝ) (g : V → G) (U : E → G) :
    wilsonAction PS χ β normConst (gauge D g U) =
      wilsonAction PS χ β normConst U := by
  unfold wilsonAction
  congr 1
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [wilson_gauge χ hχ g U (PS.face p)]

/-- Boltzmann weight `exp (-S_W(U))`. -/
def boltzmannWeight {D : Graph V E} {P : Type*} [Fintype P]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (β normConst : ℝ) (U : E → G) : ℝ :=
  Real.exp (-wilsonAction PS χ β normConst U)

/-- Exact local gauge invariance of the Boltzmann weight. -/
theorem boltzmannWeight_gauge {D : Graph V E} {P : Type*} [Fintype P]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (hχ : IsClass χ)
    (β normConst : ℝ) (g : V → G) (U : E → G) :
    boltzmannWeight PS χ β normConst (gauge D g U) =
      boltzmannWeight PS χ β normConst U := by
  unfold boltzmannWeight
  rw [wilsonAction_gauge PS χ hχ β normConst g U]

/-- Configuration space of reversal-compatible link assignments. -/
abbrev ConfigSpace (D : Graph V E) (G : Type*) [Group G] :=
  { U : E → G // Compatible D U }

/-- Gauge transformation as a bijection on `ConfigSpace D G`. -/
def gaugeEquiv (D : Graph V E) (g : V → G) : ConfigSpace D G ≃ ConfigSpace D G where
  toFun U := ⟨gauge D g U.1, gauge_compatible D g U.1 U.2⟩
  invFun U := ⟨gauge D g⁻¹ U.1, gauge_compatible D g⁻¹ U.1 U.2⟩
  left_inv U := by
    ext e
    change gauge D g⁻¹ (gauge D g U.1) e = U.1 e
    rw [← gauge_mul, inv_mul_cancel, gauge_one]
  right_inv U := by
    ext e
    change gauge D g (gauge D g⁻¹ U.1) e = U.1 e
    rw [← gauge_mul, mul_inv_cancel, gauge_one]

/-- Finite-group partition function over all reversal-compatible link configurations.
Requires `[Fintype (ConfigSpace D G)]`, so it applies to finite groups (e.g. `ℤ₂`) and
excludes continuous Lie groups (`SU(2)`, `U(1)`), which require Haar integration. -/
def gaugePartitionFunction {D : Graph V E} {P : Type*} [Fintype P]
    [Fintype (ConfigSpace D G)]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (β normConst : ℝ) : ℝ :=
  ∑ U : ConfigSpace D G, boltzmannWeight PS χ β normConst U.1

/-- Strict positivity of the finite-group lattice gauge partition function. -/
theorem gaugePartitionFunction_pos {D : Graph V E} {P : Type*} [Fintype P]
    [Fintype (ConfigSpace D G)]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (β normConst : ℝ) :
    0 < gaugePartitionFunction PS χ β normConst := by
  let U0 : ConfigSpace D G := ⟨fun _ => (1 : G), compatible_const_one D⟩
  have hnonneg : ∀ U ∈ (Finset.univ : Finset (ConfigSpace D G)),
      0 ≤ boltzmannWeight PS χ β normConst U.1 := fun U _ =>
    le_of_lt (Real.exp_pos _)
  have hpos : 0 < boltzmannWeight PS χ β normConst U0.1 := Real.exp_pos _
  exact lt_of_lt_of_le hpos (Finset.single_le_sum hnonneg (Finset.mem_univ U0))

/-- Normalized finite-group expectation value of an observable `O : ConfigSpace D G → ℝ`. -/
def gaugeExpectation {D : Graph V E} {P : Type*} [Fintype P]
    [Fintype (ConfigSpace D G)]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (β normConst : ℝ)
    (O : ConfigSpace D G → ℝ) : ℝ :=
  (∑ U : ConfigSpace D G, boltzmannWeight PS χ β normConst U.1 * O U) /
    gaugePartitionFunction PS χ β normConst

/-- Change-of-variables gauge invariance of finite-group expectations for any observable. -/
theorem gaugeExpectation_comp_gaugeEquiv {D : Graph V E} {P : Type*} [Fintype P]
    [Fintype (ConfigSpace D G)]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (hχ : IsClass χ)
    (β normConst : ℝ) (g : V → G) (O : ConfigSpace D G → ℝ) :
    gaugeExpectation PS χ β normConst (fun U => O (gaugeEquiv D g U)) =
      gaugeExpectation PS χ β normConst O := by
  unfold gaugeExpectation
  congr 1
  calc
    ∑ U : ConfigSpace D G,
        boltzmannWeight PS χ β normConst U.1 * O (gaugeEquiv D g U)
      = ∑ U : ConfigSpace D G,
          boltzmannWeight PS χ β normConst (gaugeEquiv D g U).1 *
            O (gaugeEquiv D g U) := by
          refine Finset.sum_congr rfl ?_
          intro U _
          change boltzmannWeight PS χ β normConst U.1 * O (gaugeEquiv D g U) =
            boltzmannWeight PS χ β normConst (gauge D g U.1) * O (gaugeEquiv D g U)
          rw [boltzmannWeight_gauge PS χ hχ β normConst g U.1]
    _ = ∑ U : ConfigSpace D G, boltzmannWeight PS χ β normConst U.1 * O U :=
          Equiv.sum_comp (gaugeEquiv D g)
            (fun U : ConfigSpace D G => boltzmannWeight PS χ β normConst U.1 * O U)

/-- Exact pointwise gauge invariance of normalized finite-group Wilson loop expectations
(compare `gaugeExpectation_comp_gaugeEquiv`, which uses the bijection `gaugeEquiv`). -/
theorem wilsonExpectation_gauge {D : Graph V E} {P : Type*} [Fintype P]
    [Fintype (ConfigSpace D G)]
    (PS : PlaquetteSystem D P) (χ : G → ℝ) (hχ : IsClass χ)
    (β normConst : ℝ) (g : V → G) {v : V} (loop : Walk D v v) :
    (∑ U : ConfigSpace D G,
        boltzmannWeight PS χ β normConst (gauge D g U.1) *
          χ (hol (gauge D g U.1) loop)) /
      (∑ U : ConfigSpace D G,
        boltzmannWeight PS χ β normConst (gauge D g U.1)) =
      gaugeExpectation PS χ β normConst (fun U => χ (hol U.1 loop)) := by
  unfold gaugeExpectation gaugePartitionFunction
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro U _
    rw [boltzmannWeight_gauge PS χ hχ β normConst g U.1, wilson_gauge χ hχ g U.1 loop]
  · refine Finset.sum_congr rfl ?_
    intro U _
    rw [boltzmannWeight_gauge PS χ hχ β normConst g U.1]

end GaugeTheory

/-! ### Concrete Class-Function Examples (`SU(2)`, `U(1)`, `ℤ₂`)
Note: `SU(2)` and `U(1)` are continuous Lie groups and do not satisfy `[Fintype (ConfigSpace D G)]`;
these class functions instantiate the pointwise gauge-invariance lemmas (`wilson_gauge`,
`wilsonAction_gauge`, `boltzmannWeight_gauge`), not the finite-sum expectations above. -/

/-- `SU(2)` realized as `Matrix.specialUnitaryGroup (Fin 2) ℂ`. -/
abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

/-- Real trace class function on `SU(2)`. -/
def su2Trace (U : SU2) : ℝ :=
  (Matrix.trace U.1).re

/-- `su2Trace` is a class function on `SU(2)`. -/
theorem su2Trace_isClass : IsClass su2Trace := by
  intro h x
  have hc : (h⁻¹).1 * h.1 = 1 :=
    congrArg (fun u : SU2 => u.1) (inv_mul_cancel h)
  change (Matrix.trace (h.1 * x.1 * (h⁻¹).1)).re = (Matrix.trace x.1).re
  rw [Matrix.trace_mul_cycle, hc, one_mul]

/-- Real-part class function on `U(1)` (`Circle`); note `Re z = (z + z⁻¹)/2` is a
real-valued class function, not a group homomorphism. -/
def u1Trace (z : Circle) : ℝ :=
  (z : ℂ).re

/-- `u1Trace` is a class function on `U(1)`. -/
theorem u1Trace_isClass : IsClass u1Trace := by
  intro h x
  rw [mul_comm h x, mul_assoc, mul_inv_cancel, mul_one]

/-- `ℤ₂` as a multiplicative group `Multiplicative (ZMod 2)`. -/
abbrev Z2 := Multiplicative (ZMod 2)

/-- Sign character on `ℤ₂`: identity maps to `+1`, non-identity to `-1`. -/
def z2Char (u : Z2) : ℝ :=
  if Multiplicative.toAdd u = 0 then 1 else -1

/-- `z2Char` is a class function on `ℤ₂`. -/
theorem z2Char_isClass : IsClass z2Char := by
  intro h x
  rw [mul_comm h x, mul_assoc, mul_inv_cancel, mul_one]

/-- Concrete non-vacuity witness showing `[Fintype (ConfigSpace D Z2)]` is synthesized
automatically via `instDecidablePredCompatible` on a finite 2-vertex, 2-edge graph and
instantiates `gaugePartitionFunction_pos` and `gaugeExpectation_comp_gaugeEquiv`. -/
example (β normConst : ℝ) (g : Fin 2 → Z2) :
    let D : Graph (Fin 2) Bool :=
      { src := fun b => if b then 0 else 1
        tgt := fun b => if b then 1 else 0
        rev := Bool.not
        rev_rev := Bool.not_not
        src_rev := by intro b; cases b <;> rfl
        tgt_rev := by intro b; cases b <;> rfl }
    let PS : PlaquetteSystem D Unit :=
      { base := fun _ => 0
        face := fun _ => .cons true (.cons false (.nil 0)) }
    0 < gaugePartitionFunction PS z2Char β normConst ∧
      gaugeExpectation PS z2Char β normConst
          (fun U => z2Char (hol (gaugeEquiv D g U).1 (PS.face ()))) =
        gaugeExpectation PS z2Char β normConst
          (fun U => z2Char (hol U.1 (PS.face ()))) := by
  intro D PS
  exact ⟨gaugePartitionFunction_pos PS z2Char β normConst,
    gaugeExpectation_comp_gaugeEquiv PS z2Char z2Char_isClass β normConst g
      (fun U => z2Char (hol U.1 (PS.face ())))⟩

/-! ## Pillar 2: Abstract Finite-State Reflection-Positivity / Schur-Product PSD Lemma

Note on sign convention and scope: unlike Pillar 1 (`exp (-S_W)`), this section uses the
`exp (+S)` log-weight convention `reflectedAction s c A x y = s x + s y + ∑ i, c i * A i x * A i y`
on a product space `X × X` with real-valued observables `F : X → ℝ` (no separate lattice
reflection map `Θ` is constructed, and this lemma is not linked to `wilsonAction`). -/

section ReflectionPositivity

private theorem exp_hasSum (z : ℝ) :
    HasSum (fun n : ℕ => z ^ n / (n.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private theorem finset_sum_hasSum {J : Type*} (t : Finset J)
    (a : J → ℕ → ℝ) (b : J → ℝ)
    (h : ∀ j ∈ t, HasSum (a j) (b j)) :
    HasSum (fun n => ∑ j ∈ t, a j n) (∑ j ∈ t, b j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    simpa only [Finset.sum_insert hj] using
      (h j (Finset.mem_insert_self j t)).add
        (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

variable {X I : Type*} [Fintype X] [Fintype I]

/-- Cross-plane interaction kernel `K(x, y) = ∑ i, c i * A i x * A i y`. -/
def crossKernel (c : I → ℝ) (A : I → X → ℝ) (x y : X) : ℝ :=
  ∑ i : I, c i * A i x * A i y

/-- Reflection-symmetric log-weight `S(x, y) = s x + s y + K(x, y)` (using the `exp (+S)`
convention, opposite in sign to Pillar 1's `exp (-S_W)`). -/
def reflectedAction (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) (x y : X) : ℝ :=
  s x + s y + crossKernel c A x y

/-- Unnormalized reflection bilinear form
`B(F, G) = ∑ x, ∑ y, F x * G y * exp (+S(x, y))` for real-valued observables `F, G : X → ℝ`. -/
def reflectionForm (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) (F G : X → ℝ) : ℝ :=
  ∑ x : X, ∑ y : X, F x * G y * Real.exp (reflectedAction s c A x y)

/-- Key algebraic identity: the `n`-th power of the cross-plane kernel produces a nonneg
sum of weighted squares. -/
theorem kernelPowForm_eq_sum_sq (c : I → ℝ) (A : I → X → ℝ) (f : X → ℝ) (n : ℕ) :
    (∑ x : X, ∑ y : X, f x * f y * (crossKernel c A x y) ^ n) =
      ∑ q : Fin n → I,
        (∏ j : Fin n, c (q j)) * (∑ x : X, f x * ∏ j : Fin n, A (q j) x) ^ 2 := by
  have hpow : ∀ x y : X,
      f x * f y * (crossKernel c A x y) ^ n =
        ∑ q : Fin n → I,
          (∏ j : Fin n, c (q j)) *
            ((f x * ∏ j : Fin n, A (q j) x) * (f y * ∏ j : Fin n, A (q j) y)) := by
    intro x y
    unfold crossKernel
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro q _
    have hprod :
        (∏ j : Fin n, c (q j) * A (q j) x * A (q j) y) =
          (∏ j : Fin n, c (q j)) *
            (∏ j : Fin n, A (q j) x) * (∏ j : Fin n, A (q j) y) := by
      simp only [Finset.prod_mul_distrib]
    rw [hprod]
    ring
  calc
    ∑ x : X, ∑ y : X, f x * f y * (crossKernel c A x y) ^ n
      = ∑ x : X, ∑ y : X, ∑ q : Fin n → I,
          (∏ j : Fin n, c (q j)) *
            ((f x * ∏ j : Fin n, A (q j) x) * (f y * ∏ j : Fin n, A (q j) y)) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          refine Finset.sum_congr rfl ?_
          intro y _
          exact hpow x y
    _ = ∑ x : X, ∑ q : Fin n → I, ∑ y : X,
          (∏ j : Fin n, c (q j)) *
            ((f x * ∏ j : Fin n, A (q j) x) * (f y * ∏ j : Fin n, A (q j) y)) := by
          refine Finset.sum_congr rfl ?_
          intro x _
          exact Finset.sum_comm
    _ = ∑ q : Fin n → I, ∑ x : X, ∑ y : X,
          (∏ j : Fin n, c (q j)) *
            ((f x * ∏ j : Fin n, A (q j) x) * (f y * ∏ j : Fin n, A (q j) y)) :=
          Finset.sum_comm
    _ = ∑ q : Fin n → I,
          (∏ j : Fin n, c (q j)) * (∑ x : X, f x * ∏ j : Fin n, A (q j) x) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro q _
          rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x _
          rw [Finset.mul_sum, Finset.mul_sum]

/-- Every power-series term `D_n(f)` is nonnegative when all cross-plane couplings `c i ≥ 0`. -/
theorem kernelPowForm_nonneg (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : I → X → ℝ) (f : X → ℝ) (n : ℕ) :
    0 ≤ ∑ x : X, ∑ y : X, f x * f y * (crossKernel c A x y) ^ n := by
  rw [kernelPowForm_eq_sum_sq]
  refine Finset.sum_nonneg ?_
  intro q _
  exact mul_nonneg (Finset.prod_nonneg (fun j _ => hc (q j))) (sq_nonneg _)

/-- **Abstract Finite-State Reflection Positivity (Unnormalized Schur-Product Form):**
For any finite state space `X`, any real half-space log-weight `s : X → ℝ`, and any
nonnegative cross-plane couplings `c i ≥ 0`, `B(F, F) ≥ 0` for every real observable `F : X → ℝ`. -/
theorem reflectionPositivity (s : X → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i)
    (A : I → X → ℝ) (F : X → ℝ) :
    0 ≤ reflectionForm s c A F F := by
  let f : X → ℝ := fun x => F x * Real.exp (s x)
  have hxy : ∀ x y : X,
      HasSum (fun n : ℕ => f x * f y * ((crossKernel c A x y) ^ n / (n.factorial : ℝ)))
        (f x * f y * Real.exp (crossKernel c A x y)) :=
    fun x y => (exp_hasSum (crossKernel c A x y)).mul_left (f x * f y)
  have hx : ∀ x : X,
      HasSum
        (fun n : ℕ => ∑ y : X, f x * f y * ((crossKernel c A x y) ^ n / (n.factorial : ℝ)))
        (∑ y : X, f x * f y * Real.exp (crossKernel c A x y)) :=
    fun x => finset_sum_hasSum Finset.univ _ _ (fun y _ => hxy x y)
  have hall :
      HasSum
        (fun n : ℕ =>
          ∑ x : X, ∑ y : X, f x * f y * ((crossKernel c A x y) ^ n / (n.factorial : ℝ)))
        (∑ x : X, ∑ y : X, f x * f y * Real.exp (crossKernel c A x y)) :=
    finset_sum_hasSum Finset.univ _ _ (fun x _ => hx x)
  have hlim :
      (∑ x : X, ∑ y : X, f x * f y * Real.exp (crossKernel c A x y)) =
        reflectionForm s c A F F := by
    unfold reflectionForm reflectedAction
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    dsimp [f]
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [hlim] at hall
  rw [← hall.tsum_eq]
  refine tsum_nonneg ?_
  intro n
  have hterm :
      (∑ x : X, ∑ y : X, f x * f y * ((crossKernel c A x y) ^ n / (n.factorial : ℝ))) =
        (∑ x : X, ∑ y : X, f x * f y * (crossKernel c A x y) ^ n) / (n.factorial : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro y _
    ring
  rw [hterm]
  exact div_nonneg (kernelPowForm_nonneg c hc A f n) (Nat.cast_nonneg _)

/-- Partition function `Z = B(1, 1)` of the reflection-symmetric model. -/
def reflectionPartition (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) : ℝ :=
  reflectionForm s c A (fun _ => 1) (fun _ => 1)

theorem reflectionPartition_pos [Nonempty X] (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) :
    0 < reflectionPartition s c A := by
  unfold reflectionPartition reflectionForm
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hnonneg : ∀ x ∈ (Finset.univ : Finset X),
      0 ≤ ∑ y : X, (1 : ℝ) * 1 * Real.exp (reflectedAction s c A x y) := by
    intro x _
    exact Finset.sum_nonneg (fun y _ => by positivity)
  have hrow : 0 < ∑ y : X, (1 : ℝ) * 1 * Real.exp (reflectedAction s c A x0 y) := by
    have hrow_nonneg : ∀ y ∈ (Finset.univ : Finset X),
        0 ≤ (1 : ℝ) * 1 * Real.exp (reflectedAction s c A x0 y) := fun y _ => by positivity
    have hterm : 0 < (1 : ℝ) * 1 * Real.exp (reflectedAction s c A x0 x0) := by positivity
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hrow_nonneg (Finset.mem_univ x0))
  exact lt_of_lt_of_le hrow (Finset.single_le_sum hnonneg (Finset.mem_univ x0))

/-- Normalized reflection bilinear form `B(F, G) / Z` for real observables `F, G : X → ℝ`. -/
def normalizedReflectionForm (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) (F G : X → ℝ) : ℝ :=
  reflectionForm s c A F G / reflectionPartition s c A

/-- Normalized finite-state reflection positivity: `B(F, F) / Z ≥ 0`. -/
theorem normalizedReflectionForm_nonneg [Nonempty X]
    (s : X → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (A : I → X → ℝ) (F : X → ℝ) :
    0 ≤ normalizedReflectionForm s c A F F :=
  div_nonneg (reflectionPositivity s c hc A F)
    (le_of_lt (reflectionPartition_pos s c A))

omit [Fintype X] in
theorem crossKernel_symm (c : I → ℝ) (A : I → X → ℝ) (x y : X) :
    crossKernel c A x y = crossKernel c A y x := by
  unfold crossKernel
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem reflectionForm_symm (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ) (F G : X → ℝ) :
    reflectionForm s c A F G = reflectionForm s c A G F := by
  unfold reflectionForm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro y _
  refine Finset.sum_congr rfl ?_
  intro x _
  unfold reflectedAction
  rw [crossKernel_symm c A x y]
  ring_nf

theorem reflectionForm_quadratic (s : X → ℝ) (c : I → ℝ) (A : I → X → ℝ)
    (F G : X → ℝ) (t : ℝ) :
    reflectionForm s c A (fun x => t * F x + G x) (fun x => t * F x + G x) =
      t ^ 2 * reflectionForm s c A F F +
        2 * t * reflectionForm s c A F G +
        reflectionForm s c A G G := by
  have hsym : reflectionForm s c A G F = reflectionForm s c A F G :=
    reflectionForm_symm s c A G F
  have hexpand :
      reflectionForm s c A (fun x => t * F x + G x) (fun x => t * F x + G x) =
        t ^ 2 * reflectionForm s c A F F +
          t * reflectionForm s c A F G +
          t * reflectionForm s c A G F +
          reflectionForm s c A G G := by
    unfold reflectionForm
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro x _
    refine Finset.sum_congr rfl ?_
    intro y _
    ring
  rw [hexpand, hsym]
  ring

/-- **Reflection-Positivity Cauchy–Schwarz Inequality:**
`(B(F, G) / Z)² ≤ (B(F, F) / Z) · (B(G, G) / Z)` for all real observables `F, G : X → ℝ`. -/
theorem reflection_cauchy_schwarz [Nonempty X]
    (s : X → ℝ) (c : I → ℝ) (hc : ∀ i, 0 ≤ c i) (A : I → X → ℝ) (F G : X → ℝ) :
    (normalizedReflectionForm s c A F G) ^ 2 ≤
      normalizedReflectionForm s c A F F * normalizedReflectionForm s c A G G := by
  set a := normalizedReflectionForm s c A F F
  set d := normalizedReflectionForm s c A F G
  set e := normalizedReflectionForm s c A G G
  have hZ : 0 < reflectionPartition s c A := reflectionPartition_pos s c A
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * d + e := by
    intro t
    have h0 := normalizedReflectionForm_nonneg s c hc A (fun x => t * F x + G x)
    unfold normalizedReflectionForm at h0
    rw [reflectionForm_quadratic] at h0
    have hdiv :
        (t ^ 2 * reflectionForm s c A F F +
            2 * t * reflectionForm s c A F G +
            reflectionForm s c A G G) / reflectionPartition s c A =
          t ^ 2 * a + 2 * t * d + e := by
      dsimp [a, d, e, normalizedReflectionForm]
      ring
    linarith
  have ha : 0 ≤ a := normalizedReflectionForm_nonneg s c hc A F
  rcases ha.eq_or_lt with ha0 | hapos
  · have hd0 : d = 0 := by
      by_contra hne
      have hbad := hquad (-(e + 1) / (2 * d))
      rw [← ha0] at hbad
      have hcalc : 2 * (-(e + 1) / (2 * d)) * d = -(e + 1) := by
        field_simp [hne]
      linarith
    rw [← ha0, hd0]
    norm_num
  · have hmin := hquad (-d / a)
    have hcalc : (-d / a) ^ 2 * a + 2 * (-d / a) * d + e = (a * e - d ^ 2) / a := by
      field_simp [ne_of_gt hapos]
      ring
    rw [hcalc] at hmin
    have hmul := (div_nonneg_iff.mp hmin).resolve_right (fun h => by linarith)
    linarith [hmul.1]

end ReflectionPositivity

/-! ## Pillar 3A: Independent-Plaquette `ℤ₂` Area Law

Modeling hypothesis: this section models plaquette variables directly as independent
`±1` spins on a finite index set `P`. The planar axial-gauge links-to-plaquettes change
of variables (reducing a boundary Wilson loop `hol` to `∏ p ∈ R, spinVal (u p)`) is not
formalized here. -/

section AreaLaw2D

/-- Real sign of a Boolean `ℤ₂` plaquette variable (`true ↦ 1`, `false ↦ -1`). -/
def spinVal (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Independent-plaquette Boltzmann weight `w(u) = ∏ p, exp (β * spinVal (u p))`. -/
def plaquetteWeight {P : Type*} [Fintype P] (β : ℝ) (u : P → Bool) : ℝ :=
  ∏ p : P, Real.exp (β * spinVal (u p))

/-- Region product observable `W_R(u) = ∏ p ∈ R, spinVal (u p)` on independent plaquette
variables (motivated by the boundary Wilson loop in planar axial gauge, not derived from
link holonomies in this file). -/
def regionObservable {P : Type*} (R : Finset P) (u : P → Bool) : ℝ :=
  ∏ p ∈ R, spinVal (u p)

/-- Normalized expectation value of `W_R` under independent `ℤ₂` plaquette weights. -/
def areaLawExpectation {P : Type*} [Fintype P] [DecidableEq P] (β : ℝ) (R : Finset P) : ℝ :=
  (∑ u : P → Bool, plaquetteWeight β u * regionObservable R u) /
    (∑ u : P → Bool, plaquetteWeight β u)

/-- Exact `ℤ₂` string tension `σ(β) = -log (tanh β)`. -/
def stringTension (β : ℝ) : ℝ :=
  -Real.log (Real.tanh β)

theorem tanh_pos_of_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hβ) (Real.cosh_pos β)

theorem tanh_lt_one_of_real (β : ℝ) : Real.tanh β < 1 :=
  Real.tanh_lt_one β

/-- Strictly positive string tension `σ(β) > 0` for every coupling `β > 0`. -/
theorem stringTension_pos {β : ℝ} (hβ : 0 < β) : 0 < stringTension β := by
  unfold stringTension
  have h1 : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have h2 : Real.tanh β < 1 := tanh_lt_one_of_real β
  linarith [Real.log_neg h1 h2]

private theorem exp_sub_div_exp_add_eq_tanh (β : ℝ) :
    (Real.exp β - Real.exp (-β)) / (Real.exp β + Real.exp (-β)) = Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  field_simp

/-- **Independent-Plaquette `ℤ₂` Moment Identity (Area-Law Algebraic Form):**
`⟨W_R⟩ = (tanh β)^|R|` for every finite plaquette set `P` and region `R ⊆ P`.
On a 2D lattice this reproduces the `ℤ₂` Wilson-loop area law under free boundary conditions
(where plaquettes are independent in axial gauge; not on a closed torus where `∏_p U_p = 1`). -/
theorem areaLawExpectation_eq_tanh_pow {P : Type*} [Fintype P] [DecidableEq P]
    (β : ℝ) (R : Finset P) :
    areaLawExpectation β R = (Real.tanh β) ^ R.card := by
  unfold areaLawExpectation plaquetteWeight regionObservable
  have hden :
      (∑ u : P → Bool, ∏ p : P, Real.exp (β * spinVal (u p))) =
        ∏ _p : P, (Real.exp β + Real.exp (-β)) := by
    rw [← Fintype.prod_sum (fun (_ : P) (b : Bool) => Real.exp (β * spinVal b))]
    refine Finset.prod_congr rfl ?_
    intro p _
    simp [spinVal]
  have hnum_factor : ∀ u : P → Bool,
      (∏ p : P, Real.exp (β * spinVal (u p))) * (∏ p ∈ R, spinVal (u p)) =
        ∏ p : P, Real.exp (β * spinVal (u p)) * (if p ∈ R then spinVal (u p) else 1) := by
    intro u
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  have hnum :
      (∑ u : P → Bool,
          (∏ p : P, Real.exp (β * spinVal (u p))) * (∏ p ∈ R, spinVal (u p))) =
        ∏ p : P,
          (if p ∈ R then Real.exp β - Real.exp (-β) else Real.exp β + Real.exp (-β)) := by
    have h1 :
        (∑ u : P → Bool,
            (∏ p : P, Real.exp (β * spinVal (u p))) * (∏ p ∈ R, spinVal (u p))) =
          ∑ u : P → Bool,
            ∏ p : P, Real.exp (β * spinVal (u p)) * (if p ∈ R then spinVal (u p) else 1) := by
      refine Finset.sum_congr rfl ?_
      intro u _
      exact hnum_factor u
    rw [h1, ← Fintype.prod_sum
      (fun (p : P) (b : Bool) =>
        Real.exp (β * spinVal b) * (if p ∈ R then spinVal b else 1))]
    refine Finset.prod_congr rfl ?_
    intro p _
    by_cases hp : p ∈ R <;> simp [spinVal, hp, sub_eq_add_neg]
  rw [hnum, hden, ← Finset.prod_div_distrib]
  have hpos : Real.exp β + Real.exp (-β) ≠ 0 := by positivity
  calc
    ∏ p : P,
        (if p ∈ R then Real.exp β - Real.exp (-β) else Real.exp β + Real.exp (-β)) /
          (Real.exp β + Real.exp (-β))
      = ∏ p : P, (if p ∈ R then Real.tanh β else 1) := by
          refine Finset.prod_congr rfl ?_
          intro p _
          by_cases hp : p ∈ R
          · simp [hp, exp_sub_div_exp_add_eq_tanh]
          · simp [hp, div_self hpos]
    _ = ∏ _p ∈ R, Real.tanh β := by
          rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = (Real.tanh β) ^ R.card := by
          simp

/-- **Independent-Plaquette `ℤ₂` Moment Identity (Area-Law Exponential Form):**
For `β > 0`, `⟨W_R⟩ = exp (-σ(β) * |R|)` with `σ(β) > 0`.
On a 2D lattice this reproduces the `ℤ₂` Wilson-loop area law under free boundary conditions
(not on a closed torus where `∏_p U_p = 1`). -/
theorem areaLawExpectation_eq_exp_neg_area {P : Type*} [Fintype P] [DecidableEq P]
    {β : ℝ} (hβ : 0 < β) (R : Finset P) :
    areaLawExpectation β R = Real.exp (-stringTension β * (R.card : ℝ)) := by
  rw [areaLawExpectation_eq_tanh_pow]
  unfold stringTension
  have hpos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have hexp : -(-Real.log (Real.tanh β)) * (R.card : ℝ) =
      (R.card : ℝ) * Real.log (Real.tanh β) := by ring
  rw [hexp, Real.exp_nat_mul, Real.exp_log hpos]

/-- Rectangular index-set specialization (`P = Fin m × Fin n`, cardinality `m * n`). -/
theorem areaLaw_rectangle {β : ℝ} (hβ : 0 < β) (m n : ℕ) :
    areaLawExpectation β (Finset.univ : Finset (Fin m × Fin n)) =
      Real.exp (-stringTension β * ((m * n : ℕ) : ℝ)) := by
  rw [areaLawExpectation_eq_exp_neg_area hβ]
  simp [Fintype.card_prod]

end AreaLaw2D

/-! ## Pillar 3B: Exact Two-State 1D Ising Transfer-Matrix Spectral Gap (`Δ > 0`) & Exponential Decay

Modeling note: `transfer β` is the explicit 2×2 1D Ising transfer matrix (not derived
from a lattice gauge action in this file), and `freeChainCorr` / `ringCorr` are defined
directly by matrix-vector and trace formulas rather than via a Markov-chain construction.
Note also that `spectralGap β = -log (tanh β) → 0` as `β → ∞`. -/

section TransferMatrixGap

/-- Symmetric 2×2 1D Ising transfer matrix `T(β) = [[e^β, e^{-β}], [e^{-β}, e^β]]`. -/
def transfer (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.exp β, Real.exp (-β); Real.exp (-β), Real.exp β]

/-- Diagonal spin insertion matrix `σ_z = [[1, 0], [0, -1]]`. -/
def spinMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 0; 0, -1]

/-- Normalized Hadamard-like eigenvector matrix `H = [[1, 1], [1, -1]]`. -/
def eigenBasis : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 : ℝ), 1; 1, -1]

/-- Symmetric eigenvector `v₊ = (1, 1)^T` (vacuum). -/
def vPlus : Fin 2 → ℝ := ![1, 1]

/-- Antisymmetric eigenvector `v₋ = (1, -1)^T` (first excited state). -/
def vMinus : Fin 2 → ℝ := ![1, -1]

/-- Leading transfer-matrix eigenvalue `λ₀(β) = e^β + e^{-β} = 2 cosh β`. -/
def lambda0 (β : ℝ) : ℝ :=
  Real.exp β + Real.exp (-β)

/-- Subleading transfer-matrix eigenvalue `λ₁(β) = e^β - e^{-β} = 2 sinh β`. -/
def lambda1 (β : ℝ) : ℝ :=
  Real.exp β - Real.exp (-β)

/-- Exact logarithmic spectral gap `Δ(β) = log (λ₀(β) / λ₁(β))`. -/
def spectralGap (β : ℝ) : ℝ :=
  Real.log (lambda0 β / lambda1 β)

theorem lambda0_eq_two_cosh (β : ℝ) : lambda0 β = 2 * Real.cosh β := by
  unfold lambda0
  rw [Real.cosh_eq]
  ring

theorem lambda1_eq_two_sinh (β : ℝ) : lambda1 β = 2 * Real.sinh β := by
  unfold lambda1
  rw [Real.sinh_eq]
  ring

theorem lambda1_pos {β : ℝ} (hβ : 0 < β) : 0 < lambda1 β := by
  unfold lambda1
  have h : Real.exp (-β) < Real.exp β := Real.exp_lt_exp.mpr (by linarith)
  linarith

theorem lambda1_lt_lambda0 (β : ℝ) : lambda1 β < lambda0 β := by
  unfold lambda1 lambda0
  have h : 0 < Real.exp (-β) := Real.exp_pos (-β)
  linarith

theorem lambda0_pos (β : ℝ) : 0 < lambda0 β := by
  unfold lambda0
  positivity

theorem lambda1_div_lambda0_eq_tanh (β : ℝ) :
    lambda1 β / lambda0 β = Real.tanh β :=
  exp_sub_div_exp_add_eq_tanh β

/-- Exact spectral gap identity `Δ(β) = -log (tanh β) = σ(β)`. -/
theorem spectralGap_eq_neg_log_tanh (β : ℝ) :
    spectralGap β = -Real.log (Real.tanh β) := by
  unfold spectralGap
  have h1 : lambda0 β / lambda1 β = (Real.tanh β)⁻¹ := by
    rw [← lambda1_div_lambda0_eq_tanh, inv_div]
  rw [h1, Real.log_inv]

/-- **Strictly Positive Spectral Gap (`Δ(β) > 0` for all `β > 0`).** -/
theorem spectralGap_pos {β : ℝ} (hβ : 0 < β) : 0 < spectralGap β := by
  rw [spectralGap_eq_neg_log_tanh]
  exact stringTension_pos hβ

/-- `v₊` is an eigenvector of `transfer β` with eigenvalue `λ₀(β)`. -/
theorem transfer_mulVec_vPlus (β : ℝ) :
    (transfer β).mulVec vPlus = lambda0 β • vPlus := by
  ext i
  fin_cases i <;>
    simp [transfer, vPlus, lambda0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- `v₋` is an eigenvector of `transfer β` with eigenvalue `λ₁(β)`. -/
theorem transfer_mulVec_vMinus (β : ℝ) :
    (transfer β).mulVec vMinus = lambda1 β • vMinus := by
  ext i
  fin_cases i <;>
    simp [transfer, vMinus, lambda1, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
    ring

/-- The spin operator swaps the vacuum and excited eigenvectors. -/
theorem spinMat_mulVec_vPlus : spinMat.mulVec vPlus = vMinus := by
  ext i
  fin_cases i <;> simp [spinMat, vPlus, vMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem spinMat_mulVec_vMinus : spinMat.mulVec vMinus = vPlus := by
  ext i
  fin_cases i <;> simp [spinMat, vPlus, vMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Normalized Markov transition matrix `P(β) = (1 / λ₀(β)) • T(β)` for the stationary
open chain. -/
def transitionMat (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (lambda0 β)⁻¹ • transfer β

theorem transitionMat_pow_mulVec_vMinus (β : ℝ) (t : ℕ) :
    (transitionMat β ^ t).mulVec vMinus = (Real.tanh β) ^ t • vMinus := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, transitionMat,
      Matrix.smul_mulVec, transfer_mulVec_vMinus, smul_smul, smul_smul]
    congr 1
    have hrat : (lambda0 β)⁻¹ * lambda1 β = Real.tanh β := by
      rw [inv_mul_eq_div, lambda1_div_lambda0_eq_tanh]
    rw [pow_succ', ← hrat]
    ring

/-- Open-chain two-point spin correlation defined via the normalized transfer matrix:
`(1/2) v₋ᵀ P(β)^t v₋` (no separate Markov-chain measure is constructed here). -/
def freeChainCorr (β : ℝ) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct vMinus ((transitionMat β ^ t).mulVec vMinus)

/-- **Exact Exponential Decay of Connected Correlations on the Open Chain:**
`⟨σ(t) σ(0)⟩_conn = (tanh β)^t = exp (-Δ(β) * t)`. -/
theorem freeChainCorr_eq_exp_neg_gap {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    freeChainCorr β t = Real.exp (-spectralGap β * (t : ℝ)) := by
  unfold freeChainCorr
  rw [transitionMat_pow_mulVec_vMinus]
  have hdot : dotProduct vMinus ((Real.tanh β) ^ t • vMinus) = 2 * (Real.tanh β) ^ t := by
    simp [vMinus, dotProduct, Fin.sum_univ_two]
    ring
  rw [hdot]
  have h1 : (1 / 2 : ℝ) * (2 * (Real.tanh β) ^ t) = (Real.tanh β) ^ t := by ring
  rw [h1, spectralGap_eq_neg_log_tanh]
  have hpos : 0 < Real.tanh β := tanh_pos_of_pos hβ
  have hexp : -(-Real.log (Real.tanh β)) * (t : ℝ) = (t : ℝ) * Real.log (Real.tanh β) := by
    ring
  rw [hexp, Real.exp_nat_mul, Real.exp_log hpos]

/-- Diagonalized transfer matrix `D(β) = diag(λ₀(β), λ₁(β))`. -/
def diagTransfer (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![lambda0 β, 0; 0, lambda1 β]

/-- Swap matrix `X = [[0, 1], [1, 0]]`. -/
def swapMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1; 1, 0]

private theorem eigenBasis_mul_self :
    eigenBasis * eigenBasis = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenBasis, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private theorem transfer_eq_conj_diag (β : ℝ) :
    transfer β = (1 / 2 : ℝ) • (eigenBasis * diagTransfer β * eigenBasis) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, eigenBasis, diagTransfer, lambda0, lambda1] <;> ring

private theorem diagTransfer_pow (β : ℝ) (k : ℕ) :
    diagTransfer β ^ k = !![(lambda0 β) ^ k, 0; 0, (lambda1 β) ^ k] := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagTransfer]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagTransfer, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]

private theorem transfer_pow_eq (β : ℝ) (k : ℕ) :
    transfer β ^ k = (1 / 2 : ℝ) • (eigenBasis * (diagTransfer β ^ k) * eigenBasis) := by
  induction k with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [eigenBasis] <;> norm_num
  | succ k ih =>
    rw [pow_succ, ih, transfer_eq_conj_diag]
    calc
      ((1 / 2 : ℝ) • (eigenBasis * diagTransfer β ^ k * eigenBasis)) *
          ((1 / 2 : ℝ) • (eigenBasis * diagTransfer β * eigenBasis))
        = (1 / 4 : ℝ) •
            (eigenBasis * diagTransfer β ^ k * (eigenBasis * eigenBasis) *
              diagTransfer β * eigenBasis) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            norm_num
      _ = (1 / 2 : ℝ) • (eigenBasis * (diagTransfer β ^ k * diagTransfer β) * eigenBasis) := by
            rw [eigenBasis_mul_self]
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_one,
              Matrix.mul_assoc]
            norm_num
      _ = (1 / 2 : ℝ) • (eigenBasis * diagTransfer β ^ (k + 1) * eigenBasis) := by
            rw [pow_succ]

private theorem eigenBasis_mul_spinMat_mul_eigenBasis :
    eigenBasis * spinMat * eigenBasis = (2 : ℝ) • swapMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenBasis, spinMat, swapMat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Exact trace of `T(β)^L` on a periodic ring of length `L`. -/
theorem trace_transfer_pow (β : ℝ) (L : ℕ) :
    Matrix.trace (transfer β ^ L) = (lambda0 β) ^ L + (lambda1 β) ^ L := by
  rw [transfer_pow_eq, diagTransfer_pow]
  simp [eigenBasis, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

/-- Exact spin-inserted transfer trace `tr(T^{L-t} σ_z T^t σ_z)` on a periodic ring. -/
theorem trace_transfer_spin_corr (β : ℝ) (L t : ℕ) :
    Matrix.trace (transfer β ^ (L - t) * spinMat * transfer β ^ t * spinMat) =
      (lambda0 β) ^ (L - t) * (lambda1 β) ^ t +
        (lambda1 β) ^ (L - t) * (lambda0 β) ^ t := by
  rw [transfer_pow_eq β (L - t), transfer_pow_eq β t, diagTransfer_pow, diagTransfer_pow]
  simp [eigenBasis, spinMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Periodic-ring two-point spin correlation defined by the transfer-matrix trace ratio
`tr(T^{L-t} σ_z T^t σ_z) / tr(T^L)` on a ring of length `L`. -/
def ringCorr (β : ℝ) (L t : ℕ) : ℝ :=
  Matrix.trace (transfer β ^ (L - t) * spinMat * transfer β ^ t * spinMat) /
    Matrix.trace (transfer β ^ L)

/-- Exact closed form for the periodic-ring two-point correlation:
`C_L(t) = (r^t + r^(L - t)) / (1 + r^L)` with `r = tanh β`. -/
theorem ringCorr_eq {β : ℝ} (L t : ℕ) (ht : t ≤ L) :
    ringCorr β L t =
      ((Real.tanh β) ^ t + (Real.tanh β) ^ (L - t)) / (1 + (Real.tanh β) ^ L) := by
  unfold ringCorr
  rw [trace_transfer_spin_corr, trace_transfer_pow]
  have h0 : lambda0 β ≠ 0 := ne_of_gt (lambda0_pos β)
  have h0L : (lambda0 β) ^ L ≠ 0 := pow_ne_zero L h0
  have hadd : L - t + t = L := Nat.sub_add_cancel ht
  have hrat : lambda1 β / lambda0 β = Real.tanh β := lambda1_div_lambda0_eq_tanh β
  have hL : (lambda0 β) ^ L = (lambda0 β) ^ (L - t) * (lambda0 β) ^ t := by
    rw [← pow_add, hadd]
  have hnum :
      ((lambda0 β) ^ (L - t) * (lambda1 β) ^ t + (lambda1 β) ^ (L - t) * (lambda0 β) ^ t) /
          (lambda0 β) ^ L =
        (Real.tanh β) ^ t + (Real.tanh β) ^ (L - t) := by
    rw [hL, add_div]
    congr 1
    · rw [← hrat, div_pow]
      field_simp [pow_ne_zero (L - t) h0, pow_ne_zero t h0]
    · rw [← hrat, div_pow]
      field_simp [pow_ne_zero (L - t) h0, pow_ne_zero t h0]
  have hden :
      ((lambda0 β) ^ L + (lambda1 β) ^ L) / (lambda0 β) ^ L = 1 + (Real.tanh β) ^ L := by
    rw [add_div, div_self h0L, ← div_pow, hrat]
  rw [← div_div_div_cancel_right₀ h0L, hnum, hden]

/-- Finite-volume deviation of the periodic ring from the infinite-chain exponential decay:
`0 ≤ C_L(t) - (tanh β)^t ≤ (tanh β)^(L - t)`. -/
theorem ringCorr_finite_volume_bound {β : ℝ} (hβ : 0 < β) {L t : ℕ} (ht : t ≤ L) :
    0 ≤ ringCorr β L t - (Real.tanh β) ^ t ∧
      ringCorr β L t - (Real.tanh β) ^ t ≤ (Real.tanh β) ^ (L - t) := by
  rw [ringCorr_eq L t ht]
  set r := Real.tanh β
  have hr0 : 0 < r := tanh_pos_of_pos hβ
  have hr1 : r < 1 := tanh_lt_one_of_real β
  have hrL0 : 0 ≤ r ^ L := pow_nonneg (le_of_lt hr0) L
  have hden : 0 < 1 + r ^ L := by linarith
  have hadd : L - t + t = L := Nat.sub_add_cancel ht
  have hdiff :
      (r ^ t + r ^ (L - t)) / (1 + r ^ L) - r ^ t =
        r ^ (L - t) * (1 - r ^ (2 * t)) / (1 + r ^ L) := by
    have hpow : r ^ t * r ^ L = r ^ (L - t) * r ^ (2 * t) := by
      have hexp : t + L = L - t + 2 * t := by omega
      rw [← pow_add, ← pow_add, hexp]
    field_simp [ne_of_gt hden]
    linarith [hpow]
  rw [hdiff]
  have hr2t_le : r ^ (2 * t) ≤ 1 := pow_le_one₀ (le_of_lt hr0) (le_of_lt hr1)
  have hr2t_ge : 0 ≤ r ^ (2 * t) := pow_nonneg (le_of_lt hr0) (2 * t)
  have hrlm_ge : 0 ≤ r ^ (L - t) := pow_nonneg (le_of_lt hr0) (L - t)
  constructor
  · exact div_nonneg (mul_nonneg hrlm_ge (by linarith)) (le_of_lt hden)
  · rw [div_le_iff₀ hden]
    nlinarith

/-- Periodic exponential decay upper bound (by minimum distance around the ring):
`C_L(t) ≤ 2 * exp (-Δ(β) * min(t, L - t))`. -/
theorem ringCorr_le_two_exp_neg_gap_min {β : ℝ} (hβ : 0 < β) {L t : ℕ} (ht : t ≤ L) :
    ringCorr β L t ≤ 2 * Real.exp (-spectralGap β * ((min t (L - t) : ℕ) : ℝ)) := by
  rw [ringCorr_eq L t ht]
  set r := Real.tanh β
  have hr0 : 0 < r := tanh_pos_of_pos hβ
  have hr1 : r ≤ 1 := le_of_lt (tanh_lt_one_of_real β)
  have hden : 1 ≤ 1 + r ^ L := by linarith [pow_nonneg (le_of_lt hr0) L]
  have hpow_le : ∀ a b : ℕ, a ≤ b → r ^ b ≤ r ^ a := fun a b hab =>
    pow_le_pow_of_le_one (le_of_lt hr0) hr1 hab
  have h1 : r ^ t ≤ r ^ (min t (L - t)) := hpow_le _ _ (min_le_left _ _)
  have h2 : r ^ (L - t) ≤ r ^ (min t (L - t)) := hpow_le _ _ (min_le_right _ _)
  have hsum : (r ^ t + r ^ (L - t)) / (1 + r ^ L) ≤ 2 * r ^ (min t (L - t)) := by
    have hnum_le : r ^ t + r ^ (L - t) ≤ 2 * r ^ (min t (L - t)) := by linarith
    have hnum_nonneg : 0 ≤ r ^ t + r ^ (L - t) := by positivity
    exact le_trans (div_le_self hnum_nonneg hden) hnum_le
  have hexp_eq :
      Real.exp (-spectralGap β * ((min t (L - t) : ℕ) : ℝ)) = r ^ (min t (L - t)) := by
    rw [spectralGap_eq_neg_log_tanh]
    have hrew :
        -(-Real.log r) * ((min t (L - t) : ℕ) : ℝ) =
          ((min t (L - t) : ℕ) : ℝ) * Real.log r := by ring
    rw [hrew, Real.exp_nat_mul, Real.exp_log hr0]
  rw [hexp_eq]
  exact hsum

/-- Thermodynamic limit (`L → ∞`) of the periodic-ring two-point correlation:
`ringCorr β L t → (tanh β)^t = exp (-Δ(β) * t)`. -/
theorem ringCorr_tendsto {β : ℝ} (hβ : 0 < β) (t : ℕ) :
    Filter.Tendsto (fun L : ℕ => ringCorr β L t) Filter.atTop (nhds ((Real.tanh β) ^ t)) := by
  have hr0 : 0 ≤ Real.tanh β := le_of_lt (tanh_pos_of_pos hβ)
  have hr1 : Real.tanh β < 1 := tanh_lt_one_of_real β
  have hpow : Filter.Tendsto (fun k : ℕ => (Real.tanh β) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hshift : Filter.Tendsto (fun L : ℕ => (Real.tanh β) ^ (L - t)) Filter.atTop (nhds 0) := by
    refine hpow.comp ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    exact ⟨b + t, fun L hL => by omega⟩
  have hupper :
      Filter.Tendsto (fun L : ℕ => (Real.tanh β) ^ t + (Real.tanh β) ^ (L - t))
        Filter.atTop (nhds ((Real.tanh β) ^ t)) := by
    simpa using tendsto_const_nhds.add hshift
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop t] with L hL
    linarith [(ringCorr_finite_volume_bound hβ hL).1]
  · filter_upwards [Filter.eventually_ge_atTop t] with L hL
    linarith [(ringCorr_finite_volume_bound hβ hL).2]

end TransferMatrixGap

end YangMillsLatticeCore

#print axioms YangMillsLatticeCore.wilsonAction_gauge
#print axioms YangMillsLatticeCore.reflectionPositivity
#print axioms YangMillsLatticeCore.areaLawExpectation_eq_tanh_pow
#print axioms YangMillsLatticeCore.ringCorr_eq
#print axioms YangMillsLatticeCore.ringCorr_tendsto
