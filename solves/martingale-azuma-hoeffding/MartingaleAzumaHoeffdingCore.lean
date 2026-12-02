import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- Finite conditional expectations, bounded stopping, and concentration of martingales. -/

namespace MartingaleAzumaHoeffding

open Finset
noncomputable section
open scoped Classical

variable {Ω : Type*} [Fintype Ω]

structure FiniteProbSpace (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ x, 0 ≤ weight x
  total : ∑ x, weight x = 1

variable (w : FiniteProbSpace Ω)

def expectation (X : Ω → ℝ) : ℝ := ∑ x, w.weight x * X x

def prob (P : Ω → Prop) [DecidablePred P] : ℝ :=
  expectation w (fun x => if P x then 1 else 0)

structure FinitePartition (Ω : Type*) where
  equiv : Ω → Ω → Prop
  isEquiv : Equivalence equiv
  dec : DecidableRel equiv

variable (F G : FinitePartition Ω)

def atom (x : Ω) : Finset Ω :=
  @Finset.filter Ω (F.equiv x) (F.dec x) univ

@[simp] theorem mem_atom {x y : Ω} : y ∈ atom F x ↔ F.equiv x y := by
  simp [atom]

private theorem atom_eq {x y : Ω} (h : F.equiv x y) : atom F x = atom F y := by
  ext z
  simp only [mem_atom]
  exact ⟨F.isEquiv.trans (F.isEquiv.symm h), F.isEquiv.trans h⟩

def IsMeasurable (X : Ω → ℝ) : Prop :=
  ∀ x y, F.equiv x y → X x = X y

/-- Every atom of the second partition lies within an atom of the first. -/
def Refines : Prop := ∀ x y, G.equiv x y → F.equiv x y

def atomWeight (x : Ω) : ℝ := ∑ y ∈ atom F x, w.weight y

def condExp (X : Ω → ℝ) (x : Ω) : ℝ :=
  if 0 < atomWeight w F x then
    (∑ y ∈ atom F x, w.weight y * X y) / atomWeight w F x
  else 0

theorem condExp_measurable (X : Ω → ℝ) : IsMeasurable F (condExp w F X) := by
  intro x y h
  unfold condExp atomWeight
  rw [atom_eq F h]

/-- Summing a conditional expectation on any union of atoms preserves its integral. -/
private theorem sum_condExp (s : Finset Ω)
    (hs : ∀ x ∈ s, ∀ y, F.equiv x y → y ∈ s) (X : Ω → ℝ) :
    ∑ x ∈ s, w.weight x * condExp w F X x = ∑ x ∈ s, w.weight x * X x := by
  classical
  let atoms := s.image (atom F)
  have cover : ∀ x ∈ s, atom F x ∈ atoms := fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to cover, ← sum_fiberwise_of_maps_to cover (fun x => w.weight x * X x)]
  apply sum_congr rfl
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  have fiber : s.filter (fun y => atom F y = atom F x) = atom F x := by
    ext y
    rw [mem_filter]
    constructor
    · rintro ⟨_, he⟩
      rw [← he]
      exact (mem_atom F).2 (F.isEquiv.refl y)
    · intro hy
      have hxy := (mem_atom F).1 hy
      exact ⟨hs x hx y hxy, (atom_eq F hxy).symm⟩
  rw [fiber]
  calc
    _ = ∑ y ∈ atom F x, w.weight y * condExp w F X x := by
      apply sum_congr rfl
      intro y hy
      rw [condExp_measurable w F X x y ((mem_atom F).1 hy)]
    _ = atomWeight w F x * condExp w F X x := (sum_mul ..).symm
    _ = _ := by
      by_cases hp : 0 < atomWeight w F x
      · rw [condExp, ite_eq_left hp]
        field_simp
      · have hz : atomWeight w F x = 0 :=
          le_antisymm (le_of_not_gt hp) (sum_nonneg fun y _ => w.nonneg y)
        have hall := (sum_eq_zero_iff_of_nonneg (fun y (_ : y ∈ atom F x) => w.nonneg y)).1 hz
        rw [hz, zero_mul]
        exact (sum_eq_zero fun y hy => by rw [hall y hy, zero_mul]).symm

theorem expectation_condExp (X : Ω → ℝ) :
    expectation w (condExp w F X) = expectation w X :=
  sum_condExp w F univ (by simp) X

theorem condExp_condExp_of_refines (h : Refines F G) (X : Ω → ℝ) :
    condExp w F (condExp w G X) = condExp w F X := by
  funext x
  have hs : ∀ y ∈ atom F x, ∀ z, G.equiv y z → z ∈ atom F x := by
    intro y hy z hyz
    exact (mem_atom F).2 (F.isEquiv.trans ((mem_atom F).1 hy) (h y z hyz))
  rw [condExp, sum_condExp w G _ hs, ← condExp]

theorem condExp_add (X Y : Ω → ℝ) :
    condExp w F (fun x => X x + Y x) = fun x => condExp w F X x + condExp w F Y x := by
  funext x
  by_cases h : 0 < atomWeight w F x <;> simp [condExp, h, mul_add, sum_add_distrib, add_div]

theorem condExp_sub (X Y : Ω → ℝ) :
    condExp w F (fun x => X x - Y x) = fun x => condExp w F X x - condExp w F Y x := by
  funext x
  by_cases h : 0 < atomWeight w F x <;> simp [condExp, h, mul_sub, sum_sub_distrib, sub_div]

theorem condExp_mul_of_measurable {Y : Ω → ℝ} (hY : IsMeasurable F Y) (X : Ω → ℝ) (x : Ω) :
    condExp w F (fun y => Y y * X y) x = Y x * condExp w F X x := by
  by_cases h : 0 < atomWeight w F x
  · simp only [condExp, ite_eq_left h, ← mul_div_assoc, mul_sum]
    congr 1
    apply sum_congr rfl
    intro y hy
    rw [hY x y ((mem_atom F).1 hy)]
    ring
  · simp [condExp, h]

theorem condExp_smul (a : ℝ) (X : Ω → ℝ) :
    condExp w F (fun x => a * X x) = fun x => a * condExp w F X x := by
  funext x
  exact condExp_mul_of_measurable w F (Y := fun _ => a) (fun _ _ _ => rfl) X x

theorem condExp_const (a : ℝ) {x : Ω} (h : 0 < atomWeight w F x) :
    condExp w F (fun _ => a) x = a := by
  rw [condExp, ite_eq_left h, ← sum_mul, div_eq_iff h.ne']
  exact mul_comm _ _

theorem condExp_mono {X Y : Ω → ℝ} (hXY : ∀ y, X y ≤ Y y) (x : Ω) :
    condExp w F X x ≤ condExp w F Y x := by
  by_cases h : 0 < atomWeight w F x
  · simp only [condExp, ite_eq_left h]
    exact div_le_div_of_nonneg_right (sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (hXY y) (w.nonneg y)) h.le
  · simp [condExp, h]

theorem condExp_exp_jensen (X : Ω → ℝ) {x : Ω} (h : 0 < atomWeight w F x) :
    Real.exp (condExp w F X x) ≤ condExp w F (fun y => Real.exp (X y)) x := by
  have hsum : ∑ y ∈ atom F x, w.weight y / atomWeight w F x = 1 := by
    rw [← sum_div]
    exact div_self h.ne'
  have hj := convexOn_exp.map_sum_le (fun y (_ : y ∈ atom F x) =>
    div_nonneg (w.nonneg y) h.le) hsum (fun y _ => Set.mem_univ (X y))
  simpa only [condExp, ite_eq_left h, sum_div, smul_eq_mul, div_mul_eq_mul_div] using hj

theorem conditional_hoeffding {D : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ x, |D x| ≤ c) (hm : ∀ x, condExp w F D x = 0) (lam : ℝ) (x : Ω) :
    condExp w F (fun y => Real.exp (lam * D y)) x ≤ Real.exp (lam ^ 2 * c ^ 2 / 2) := by
  by_cases hp : 0 < atomWeight w F x
  · rcases hc.eq_or_lt with rfl | hc
    · have hz (y : Ω) : D y = 0 := abs_nonpos_iff.mp (hb y)
      simp [hz, condExp_const w F _ hp]
    · let u := lam * c
      have chord (y : Ω) : Real.exp (lam * D y) ≤
          Real.cosh u + (Real.sinh u / c) * D y := by
        have h := Real.exp_mul_le_cosh_add_mul_sinh
          (t := D y / c) (by rw [abs_div, abs_of_pos hc, div_le_one hc]; exact hb y) u
        convert h using 1
        · congr 1
          dsimp [u]
          field_simp
        · ring
      calc
        _ ≤ _ := condExp_mono w F chord x
        _ = Real.cosh u := by
          simp only [condExp_add w F (fun _ => Real.cosh u) (fun y => (Real.sinh u / c) * D y),
            condExp_const w F _ hp, condExp_smul, hm, mul_zero, add_zero]
        _ ≤ _ := by simpa [u, mul_pow] using Real.cosh_le_exp_half_sq u
  · simpa [condExp, hp] using (Real.exp_pos (lam ^ 2 * c ^ 2 / 2)).le


/- Filtrations and bounded stopping -/

structure FiniteFiltration (Ω : Type*) (N : ℕ) where
  partition : ℕ → FinitePartition Ω
  step : ∀ k < N, Refines (partition k) (partition (k + 1))

instance {N : ℕ} : CoeFun (FiniteFiltration Ω N) (fun _ => ℕ → FinitePartition Ω) :=
  ⟨FiniteFiltration.partition⟩

variable {N : ℕ} (ℱ : FiniteFiltration Ω N)

omit [Fintype Ω] in
private theorem refines_le {i j : ℕ} (hij : i ≤ j) (hj : j ≤ N) :
    Refines (ℱ i) (ℱ j) := by
  induction j, hij using Nat.le_induction with
  | base => exact fun _ _ h => h
  | succ j hij ih =>
    exact fun x y h => ih (by omega) x y (ℱ.step j (by omega) x y h)

def IsAdapted (F : ℕ → FinitePartition Ω) (n : ℕ) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ k ≤ n, IsMeasurable (F k) (X k)

def IsMartingale (F : ℕ → FinitePartition Ω) (n : ℕ) (M : ℕ → Ω → ℝ) : Prop :=
  IsAdapted F n M ∧ ∀ k < n, ∀ x, condExp w (F k) (fun y => M (k + 1) y - M k y) x = 0

def IsSubmartingale (F : ℕ → FinitePartition Ω) (n : ℕ) (X : ℕ → Ω → ℝ) : Prop :=
  IsAdapted F n X ∧ ∀ k < n, ∀ x, 0 ≤ condExp w (F k) (fun y => X (k + 1) y - X k y) x

def IsStoppingTime (F : ℕ → FinitePartition Ω) (n : ℕ) (τ : Ω → ℕ) : Prop :=
  (∀ x, τ x ≤ n) ∧ ∀ k ≤ n, ∀ x y, (F k).equiv x y → (τ x = k ↔ τ y = k)

private theorem expectation_mono {X Y : Ω → ℝ} (h : ∀ x, X x ≤ Y x) :
    expectation w X ≤ expectation w Y :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (w.nonneg x)

private theorem expectation_sub (X Y : Ω → ℝ) :
    expectation w (fun x => X x - Y x) = expectation w X - expectation w Y := by
  simp [expectation, mul_sub, sum_sub_distrib]

private theorem expectation_mul_condExp {Y : Ω → ℝ} (hY : IsMeasurable F Y) (X : Ω → ℝ) :
    expectation w (fun x => Y x * condExp w F X x) = expectation w (fun x => Y x * X x) := by
  rw [← expectation_condExp w F (fun x => Y x * X x)]
  exact congrArg (expectation w) (funext fun x => (condExp_mul_of_measurable w F hY X x).symm)

private def alive (τ : Ω → ℕ) (k : ℕ) (x : Ω) : ℝ := if k < τ x then 1 else 0

omit [Fintype Ω] in
private theorem alive_measurable {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ N τ)
    {k : ℕ} (hk : k ≤ N) : IsMeasurable (ℱ k) (alive τ k) := by
  intro x y hxy
  have transfer (a b : Ω) (hab : (ℱ k).equiv a b) (ha : τ a ≤ k) : τ b ≤ k := by
    have he := (hτ.2 (τ a) (ha.trans hk) a b (refines_le ℱ ha hk a b hab)).1 rfl
    omega
  have hiff : k < τ x ↔ k < τ y := by
    have hx := transfer x y hxy
    have hy := transfer y x ((ℱ k).isEquiv.symm hxy)
    omega
  simp [alive, hiff]

private def stopped (X : ℕ → Ω → ℝ) (τ : Ω → ℕ) (k : ℕ) : Ω → ℝ :=
  fun x => X (min k (τ x)) x

/-- One stopped increment integrates its conditional drift over the paths still running. -/
private theorem stopped_step {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ N τ) (X : ℕ → Ω → ℝ)
    {k : ℕ} (hk : k < N) :
    expectation w (stopped X τ (k + 1)) - expectation w (stopped X τ k) =
      expectation w (fun x => alive τ k x * condExp w (ℱ k) (fun y => X (k + 1) y - X k y) x) := by
  rw [expectation_mul_condExp w _ (alive_measurable ℱ hτ hk.le), ← expectation_sub]
  apply congrArg (expectation w)
  funext x
  by_cases h : k < τ x
  · simp [stopped, alive, h, min_eq_left h.le]
  · have h' : τ x ≤ k := by omega
    simp [stopped, alive, h, min_eq_right h', min_eq_right (show τ x ≤ k + 1 by omega)]

private theorem stopped_compare {X : ℕ → Ω → ℝ} (hX : IsSubmartingale w ℱ N X)
    {σ τ : Ω → ℕ} (hσ : IsStoppingTime ℱ N σ) (hτ : IsStoppingTime ℱ N τ)
    (hle : ∀ x, σ x ≤ τ x) :
    expectation w (fun x => X (σ x) x) ≤ expectation w (fun x => X (τ x) x) := by
  have aux (k : ℕ) (hk : k ≤ N) :
      expectation w (stopped X σ k) ≤ expectation w (stopped X τ k) := by
    induction k with
    | zero => simp [expectation, stopped]
    | succ k ih =>
      have hinc : expectation w (stopped X σ (k + 1)) - expectation w (stopped X σ k) ≤
          expectation w (stopped X τ (k + 1)) - expectation w (stopped X τ k) := by
        rw [stopped_step w ℱ hσ X (by omega), stopped_step w ℱ hτ X (by omega)]
        apply expectation_mono
        intro x
        apply mul_le_mul_of_nonneg_right _ (hX.2 k (by omega) x)
        by_cases hs : k < σ x
        · simp [alive, hs, hs.trans_le (hle x)]
        · simp only [alive, hs, ↓reduceIte]
          split <;> norm_num
      linarith [ih (by omega)]
  simpa [expectation, stopped, min_eq_right (hσ.1 _), min_eq_right (hτ.1 _)] using aux N le_rfl

omit [Fintype Ω] in
private theorem const_stopping {j : ℕ} (hj : j ≤ N) : IsStoppingTime ℱ N (fun _ => j) :=
  ⟨fun _ => hj, fun _ _ _ _ _ => Iff.rfl⟩

theorem doob_optional_stopping_submartingale {X : ℕ → Ω → ℝ} (hX : IsSubmartingale w ℱ N X)
    {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ N τ) :
    expectation w (X 0) ≤ expectation w (fun x => X (τ x) x) ∧
    expectation w (fun x => X (τ x) x) ≤ expectation w (X N) :=
  ⟨stopped_compare w ℱ hX (const_stopping ℱ (Nat.zero_le N)) hτ (fun _ => Nat.zero_le _),
   stopped_compare w ℱ hX hτ (const_stopping ℱ le_rfl) hτ.1⟩

theorem doob_optional_stopping {M : ℕ → Ω → ℝ} (hM : IsMartingale w ℱ N M)
    {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ N τ) :
    expectation w (fun x => M (τ x) x) = expectation w (M 0) := by
  have aux (k : ℕ) (hk : k ≤ N) : expectation w (stopped M τ k) = expectation w (M 0) := by
    induction k with
    | zero => simp [expectation, stopped]
    | succ k ih =>
      have hs := stopped_step w ℱ hτ M (k := k) (by omega)
      simp only [hM.2 k (by omega), mul_zero, expectation, sum_const_zero] at hs
      unfold expectation at ih ⊢
      linarith [ih (by omega)]
  simpa [expectation, stopped, min_eq_right (hτ.1 _)] using aux N le_rfl

/-- The first threshold crossing, with the terminal time as a fallback. -/
private def firstHit (X : ℕ → Ω → ℝ) (t : ℝ) (x : Ω) : ℕ :=
  Nat.find (show ∃ k, t ≤ X k x ∨ k = N from ⟨N, Or.inr rfl⟩)

omit [Fintype Ω] in
private theorem firstHit_stopping {X : ℕ → Ω → ℝ} (hX : IsAdapted ℱ N X) (t : ℝ) :
    IsStoppingTime ℱ N (firstHit (N := N) X t) := by
  constructor
  · intro x
    exact Nat.find_min' _ (Or.inr rfl)
  · intro k hk x y hxy
    have transfer (j : ℕ) (hj : j ≤ k) :
        (t ≤ X j x ∨ j = N) ↔ (t ≤ X j y ∨ j = N) := by
      rw [hX j (hj.trans hk) x y (refines_le ℱ hj hk x y hxy)]
    simp only [firstHit, Nat.find_eq_iff]
    exact and_congr (transfer k le_rfl) (forall_congr' fun j =>
      forall_congr' fun hj => not_congr (transfer j hj.le))

theorem doob_maximal_inequality {X : ℕ → Ω → ℝ} (hX : IsSubmartingale w ℱ N X)
    (hn : ∀ k ≤ N, ∀ x, 0 ≤ X k x) {t : ℝ} (_ht : 0 < t) :
    t * prob w (fun x => ∃ k ≤ N, t ≤ X k x) ≤ expectation w (X N) := by
  classical
  let τ := firstHit (N := N) X t
  have hτ := firstHit_stopping ℱ hX.1 t
  calc
    _ = expectation w (fun x => t * (if ∃ k ≤ N, t ≤ X k x then 1 else 0)) := by
      simp only [prob, expectation, mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ ≤ expectation w (fun x => X (τ x) x) := by
      apply expectation_mono
      intro x
      split_ifs with hit
      · rw [mul_one]
        obtain ⟨j, hj, threshold⟩ := hit
        have hmin : τ x ≤ j := Nat.find_min' _ (Or.inl threshold)
        have hspec : t ≤ X (τ x) x ∨ τ x = N := Nat.find_spec
          (show ∃ k, t ≤ X k x ∨ k = N from ⟨N, Or.inr rfl⟩)
        rcases hspec with good | last
        · exact good
        · rwa [show τ x = j by omega]
      · simpa using hn _ (hτ.1 x) x
    _ ≤ _ := (doob_optional_stopping_submartingale w ℱ hX hτ).2


/- Exponential concentration for bounded increments -/

private theorem expectation_smul (a : ℝ) (X : Ω → ℝ) :
    expectation w (fun y => a * X y) = a * expectation w X := by
  simp only [expectation, mul_sum]
  apply sum_congr rfl
  intro y _
  ring

theorem azuma_hoeffding_mgf {M : ℕ → Ω → ℝ} (hM : IsMartingale w ℱ N M)
    {c : ℕ → ℝ} (hc : ∀ k < N, 0 ≤ c k)
    (hb : ∀ k < N, ∀ x, |M (k + 1) x - M k x| ≤ c k) (lam : ℝ) :
    expectation w (fun x => Real.exp (lam * (M N x - M 0 x))) ≤
      Real.exp (lam ^ 2 * (∑ k ∈ range N, (c k) ^ 2) / 2) := by
  let Z (k : ℕ) (x : Ω) := Real.exp (lam * (M k x - M 0 x))
  have aux (n : ℕ) (hn : n ≤ N) : expectation w (Z n) ≤
      Real.exp (lam ^ 2 * (∑ k ∈ range n, (c k) ^ 2) / 2) := by
    induction n with
    | zero => simp [Z, expectation, w.total]
    | succ k ih =>
      have hk : k < N := by omega
      let D (x : Ω) := M (k + 1) x - M k x
      let B := Real.exp (lam ^ 2 * c k ^ 2 / 2)
      have hm : IsMeasurable (ℱ k) (Z k) := by
        intro x y h
        simp only [Z, hM.1 k hk.le x y h,
          hM.1 0 (Nat.zero_le N) x y (refines_le ℱ (Nat.zero_le k) hk.le x y h)]
      have step (x : Ω) : Z (k + 1) x = Z k x * Real.exp (lam * D x) := by
        dsimp [Z, D]
        rw [← Real.exp_add]
        congr 1
        ring
      calc
        expectation w (Z (k + 1)) = expectation w (fun x => Z k x * Real.exp (lam * D x)) :=
          congrArg (expectation w) (funext step)
        _ = _ := (expectation_mul_condExp w _ hm (fun x => Real.exp (lam * D x))).symm
        _ ≤ expectation w (fun x => B * Z k x) := by
          apply expectation_mono
          intro x
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left
            (conditional_hoeffding w _ (hc k hk) (hb k hk) (hM.2 k hk) lam x) (Real.exp_pos _).le
        _ = B * expectation w (Z k) := expectation_smul w _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (ih hk.le) (Real.exp_pos _).le
        _ = _ := by
          dsimp [B]
          rw [← Real.exp_add, sum_range_succ]
          congr 1
          ring
  exact aux N le_rfl

/-- Exponential Markov bound with the optimizing parameter for a quadratic MGF. -/
private theorem upper_tail_of_mgf {Z : Ω → ℝ} {V t : ℝ} (hV : 0 < V) (ht : 0 ≤ t)
    (hmgf : ∀ a : ℝ, expectation w (fun x => Real.exp (a * Z x)) ≤ Real.exp (a ^ 2 * V / 2)) :
    prob w (fun x => t ≤ Z x) ≤ Real.exp (-(t ^ 2) / (2 * V)) := by
  let a := t / V
  have ha : 0 ≤ a := div_nonneg ht hV.le
  calc
    _ ≤ expectation w (fun x => Real.exp (-(a * t)) * Real.exp (a * Z x)) := by
      apply expectation_mono
      intro x
      split_ifs with h
      · rw [← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left h ha]
      · positivity
    _ = _ := expectation_smul w _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hmgf a) (Real.exp_pos _).le
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      dsimp [a]
      field_simp
      ring

theorem azuma_hoeffding_one_sided {M : ℕ → Ω → ℝ} (hM : IsMartingale w ℱ N M)
    {c : ℕ → ℝ} (hc : ∀ k < N, 0 ≤ c k)
    (hb : ∀ k < N, ∀ x, |M (k + 1) x - M k x| ≤ c k) {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ k ∈ range N, (c k) ^ 2) :
    prob w (fun x => t ≤ M N x - M 0 x) ≤
      Real.exp (-(t ^ 2) / (2 * ∑ k ∈ range N, (c k) ^ 2)) :=
  upper_tail_of_mgf w hV ht (azuma_hoeffding_mgf w ℱ hM hc hb)

theorem azuma_hoeffding_two_sided {M : ℕ → Ω → ℝ} (hM : IsMartingale w ℱ N M)
    {c : ℕ → ℝ} (hc : ∀ k < N, 0 ≤ c k)
    (hb : ∀ k < N, ∀ x, |M (k + 1) x - M k x| ≤ c k) {t : ℝ} (ht : 0 ≤ t)
    (hV : 0 < ∑ k ∈ range N, (c k) ^ 2) :
    prob w (fun x => t ≤ |M N x - M 0 x|) ≤
      2 * Real.exp (-(t ^ 2) / (2 * ∑ k ∈ range N, (c k) ^ 2)) := by
  let Z (x : Ω) := M N x - M 0 x
  have hneg : prob w (fun x => t ≤ -Z x) ≤ _ := upper_tail_of_mgf w hV ht
    (Z := fun x => -Z x) (fun a => by
      simpa only [Z, neg_mul, mul_neg, neg_sq] using azuma_hoeffding_mgf w ℱ hM hc hb (-a))
  have hpos := azuma_hoeffding_one_sided w ℱ hM hc hb ht hV
  calc
    _ ≤ prob w (fun x => t ≤ Z x) + prob w (fun x => t ≤ -Z x) := by
      unfold prob expectation
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro x _
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (w.nonneg x)
      change (if t ≤ |Z x| then (1 : ℝ) else 0) ≤
        (if t ≤ Z x then 1 else 0) + (if t ≤ -Z x then 1 else 0)
      rcases le_total 0 (Z x) with h | h
      · rw [abs_of_nonneg h]
        split_ifs <;> norm_num
      · rw [abs_of_nonpos h]
        split_ifs <;> norm_num
    _ ≤ _ := by dsimp [Z] at hneg ⊢; linarith


/- Uniform signed walks with their prefix filtration -/

def uniformBoolProbSpace (n : ℕ) : FiniteProbSpace (Fin n → Bool) where
  weight _ := (2 : ℝ)⁻¹ ^ n
  nonneg _ := by positivity
  total := by simp [Fintype.card_pi, inv_pow]

def prefixFiltration (n : ℕ) : FiniteFiltration (Fin n → Bool) n where
  partition k := {
    equiv := fun x y => ∀ i : Fin n, i.val < k → x i = y i
    isEquiv := {
      refl := fun _ _ _ => rfl
      symm := fun h i hi => (h i hi).symm
      trans := fun h g i hi => (h i hi).trans (g i hi) }
    dec := inferInstance }
  step := fun _ _ _ _ h i hi => h i (by omega)

def rademacherStep (b : Bool) : ℝ := if b then 1 else -1

def rademacherWalk (n k : ℕ) (x : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if i.val < k then rademacherStep (x i) else 0

private theorem walk_increment {k : ℕ} (hk : k < N) (x : Fin N → Bool) :
    rademacherWalk N (k + 1) x - rademacherWalk N k x = rademacherStep (x ⟨k, hk⟩) := by
  unfold rademacherWalk
  rw [← sum_sub_distrib, sum_eq_single (⟨k, hk⟩ : Fin N)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ k := fun h => hi (Fin.ext h)
    by_cases h : i.val < k
    · simp [h, show i.val < k + 1 by omega]
    · simp [h, show ¬i.val < k + 1 by omega]
  · simp

theorem rademacherWalk_bounded_diff (n : ℕ) (k : ℕ) (hk : k < n) (x : Fin n → Bool) :
    |rademacherWalk n (k + 1) x - rademacherWalk n k x| ≤ 1 := by
  rw [walk_increment hk]
  cases x ⟨k, hk⟩ <;> norm_num [rademacherStep]

/-- Flipping the next bit pairs paths of opposite increment in each prefix atom. -/
private def flipBit (j : Fin N) (x : Fin N → Bool) (i : Fin N) : Bool :=
  if i = j then (x i).not else x i

theorem rademacherWalk_isMartingale (n : ℕ) :
    IsMartingale (uniformBoolProbSpace n) (prefixFiltration n) n (rademacherWalk n) := by
  constructor
  · intro k _ x y h
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · simp [hi, h i hi]
    · simp [hi]
  · intro k hk x
    let j : Fin n := ⟨k, hk⟩
    let s := atom (prefixFiltration n k) x
    have closed (y : Fin n → Bool) (hy : y ∈ s) : flipBit j y ∈ s := by
      apply (mem_atom _).2
      intro i hi
      have hne : i ≠ j := fun e => by subst i; exact (Nat.lt_irrefl k) hi
      simpa [flipBit, hne] using (mem_atom _).1 hy i hi
    have invol (y : Fin n → Bool) (_hy : y ∈ s) : flipBit j (flipBit j y) = y := by
      funext i
      by_cases h : i = j <;> simp [flipBit, h]
    let f (y : Fin n → Bool) := (2 : ℝ)⁻¹ ^ n * rademacherStep (y j)
    have pair (y : Fin n → Bool) (_hy : y ∈ s) : f y = -f (flipBit j y) := by
      cases h : y j <;> simp [f, flipBit, h, rademacherStep]
    have cancel := sum_nbij' (s := s) (t := s) (f := f) (g := fun y => -f y)
      (flipBit j) (flipBit j)
      closed closed invol invol pair
    rw [sum_neg_distrib] at cancel
    have hz : ∑ y ∈ s, f y = 0 := by linarith
    unfold condExp
    split
    · simp only [walk_increment hk]
      change (∑ y ∈ s, f y) / _ = 0
      rw [hz, zero_div]
    · rfl

theorem rademacherWalk_azuma_two_sided (n : ℕ) (hn : 1 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    prob (uniformBoolProbSpace n) (fun x => t ≤ |rademacherWalk n n x|) ≤
      2 * Real.exp (-(t ^ 2) / (2 * (n : ℝ))) := by
  have v : 0 < ∑ _k ∈ range n, (1 : ℝ) ^ 2 := by simp; exact_mod_cast hn
  have h := azuma_hoeffding_two_sided _ _ (rademacherWalk_isMartingale n)
    (c := fun _ => 1) (by intros; norm_num) (rademacherWalk_bounded_diff n) ht v
  have walk_zero (x : Fin n → Bool) : rademacherWalk n 0 x = 0 := by simp [rademacherWalk]
  simpa [walk_zero] using h

end
end MartingaleAzumaHoeffding

