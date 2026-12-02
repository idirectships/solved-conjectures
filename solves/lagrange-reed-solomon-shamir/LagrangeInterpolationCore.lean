import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Option
import Mathlib.Order.Interval.Finset.Fin

/-!
# Polynomial interpolation, Reed–Solomon distance, and Shamir sharing

Self-contained API over Mathlib's `Lagrange` and `Matrix.vandermonde` for:
- Lagrange basis polynomials, uniqueness of degree-`< n` interpolation, and barycentric forms
  on `n` distinct (`Function.Injective`) nodes over an arbitrary field `F`.
- The Vandermonde determinant/invertibility criterion and the evaluation linear equivalence
  `(Fin n → F) ≃ₗ[F] degreeLT F n`.
- Reed–Solomon evaluation codes of degree `< k`, exact minimum Hamming distance `n - k + 1`
  (with explicit minimum-weight witness), and uniqueness of decoding within radius `⌊(n - k) / 2⌋`.
- Shamir `(k, n)` threshold reconstruction and the combinatorial bijection core of perfect secrecy.
-/

namespace LagrangeInterpolationCore

open scoped BigOperators Polynomial
open Finset Polynomial

noncomputable section

variable {F : Type*} [Field F] {n k : ℕ} {x : Fin n → F}

/-! ## Interpolation on distinct nodes -/

/-- The `i`-th Lagrange basis polynomial on the node family `x : Fin n → F`. -/
def lagrangeBasis (x : Fin n → F) (i : Fin n) : F[X] :=
  Lagrange.basis univ x i

/-- The unique degree-`< n` Lagrange interpolating polynomial for values `y` at nodes `x`. -/
def lagrangeInterpolant (x y : Fin n → F) : F[X] :=
  Lagrange.interpolate univ x y

/-- Each Lagrange basis polynomial evaluates to `1` at its own node. -/
theorem lagrangeBasis_eval_self (hx : Function.Injective x) (i : Fin n) :
    (lagrangeBasis x i).eval (x i) = 1 :=
  Lagrange.eval_basis_self hx.injOn (mem_univ i)

/-- Each Lagrange basis polynomial vanishes at every other node. -/
theorem lagrangeBasis_eval_ne (hx : Function.Injective x) {i j : Fin n} (hij : i ≠ j) :
    (lagrangeBasis x i).eval (x j) = 0 := by
  rw [lagrangeBasis, Lagrange.eval_basis_not_at_node (mem_univ i) (hx.ne hij.symm),
    Lagrange.eval_nodal_at_node (mem_univ j), zero_mul]

/-- Kronecker-delta evaluation of the Lagrange basis at distinct nodes. -/
theorem lagrangeBasis_eval (hx : Function.Injective x) (i j : Fin n) :
    (lagrangeBasis x i).eval (x j) = if i = j then 1 else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · simpa using lagrangeBasis_eval_self hx i
  · simpa [hij] using lagrangeBasis_eval_ne hx hij

/-- Every Lagrange basis polynomial on `n` distinct nodes has degree strictly less than `n`. -/
theorem degree_lagrangeBasis_lt (hx : Function.Injective x) (i : Fin n) :
    (lagrangeBasis x i).degree < n := by
  rw [lagrangeBasis, Lagrange.degree_basis hx.injOn (mem_univ i)]
  simp only [card_univ, Fintype.card_fin, Nat.cast_withBot, WithBot.coe_lt_coe]
  exact Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) zero_lt_one

/-- Every Lagrange basis polynomial on `n` distinct nodes has `natDegree = n - 1`. -/
theorem natDegree_lagrangeBasis (hx : Function.Injective x) (i : Fin n) :
    (lagrangeBasis x i).natDegree = n - 1 := by
  simpa [lagrangeBasis] using Lagrange.natDegree_basis hx.injOn (mem_univ i)

private theorem unique_interpolant {ι : Type*} [DecidableEq ι] (S : Finset ι)
    {v : ι → F} (hv : Set.InjOn v S) (y : ι → F) :
    ∃! P : F[X], P.degree < S.card ∧ ∀ i ∈ S, P.eval (v i) = y i :=
  ⟨Lagrange.interpolate S v y, (Lagrange.eq_interpolate_iff y hv).2 rfl,
    fun _ h => (Lagrange.eq_interpolate_iff y hv).1 h⟩

/-- Existence and uniqueness of a polynomial of degree `< n` taking values `y` at distinct nodes `x`. -/
theorem existsUnique_degree_lt_interpolation (hx : Function.Injective x) (y : Fin n → F) :
    ∃! P : F[X], P.degree < n ∧ ∀ i, P.eval (x i) = y i := by
  simpa using unique_interpolant univ hx.injOn y

/-- Existence and uniqueness of an interpolating polynomial stated via `P = 0 ∨ P.natDegree < n`. -/
theorem existsUnique_lagrange_interpolation (hx : Function.Injective x) (y : Fin n → F) :
    ∃! P : F[X], (P = 0 ∨ P.natDegree < n) ∧ ∀ i, P.eval (x i) = y i := by
  have degree_iff (P : F[X]) : P.degree < n ↔ P = 0 ∨ P.natDegree < n := by
    rcases eq_or_ne P 0 with rfl | h
    · simp
    · simp [h, natDegree_lt_iff_degree_lt h]
  simpa only [degree_iff] using existsUnique_degree_lt_interpolation hx y

/-- Partition of unity: the Lagrange basis polynomials on `n > 0` distinct nodes sum to `1`. -/
theorem sum_lagrangeBasis_eq_one (hn : 0 < n) (hx : Function.Injective x) :
    ∑ i : Fin n, lagrangeBasis x i = 1 :=
  Lagrange.sum_basis hx.injOn ⟨⟨0, hn⟩, mem_univ _⟩

/-- Monomial reproduction: `X ^ k` is recovered by interpolating `(x i) ^ k` for `k < n`. -/
theorem sum_pow_smul_lagrangeBasis (hx : Function.Injective x) (hk : k < n) :
    ∑ i : Fin n, (x i) ^ k • lagrangeBasis x i = X ^ k := by
  have hd : ((X : F[X]) ^ k).degree < (univ : Finset (Fin n)).card := by simpa using hk
  simpa only [lagrangeBasis, Lagrange.interpolate_apply, eval_pow, eval_X, C_mul'] using
    (Lagrange.eq_interpolate hx.injOn hd).symm

/-! ## Barycentric weights and evaluation -/

/-- The `i`-th barycentric weight `(∏_{j ≠ i} (x i - x j))⁻¹`. -/
def barycentricWeight (x : Fin n → F) (i : Fin n) : F :=
  (∏ j ∈ univ.erase i, (x i - x j))⁻¹

/-- The monic nodal polynomial `∏_j (X - x j)` vanishing at all nodes `x`. -/
def nodalPoly (x : Fin n → F) : F[X] :=
  ∏ j : Fin n, (X - C (x j))

private theorem weight_eq_nodalWeight (x : Fin n → F) (i : Fin n) :
    barycentricWeight x i = Lagrange.nodalWeight univ x i := by
  simp only [barycentricWeight, Lagrange.nodalWeight, prod_inv_distrib]

/-- Barycentric weights are nonzero when the nodes are distinct. -/
theorem barycentricWeight_ne_zero (hx : Function.Injective x) (i : Fin n) :
    barycentricWeight x i ≠ 0 := by
  rw [weight_eq_nodalWeight]
  exact Lagrange.nodalWeight_ne_zero hx.injOn (mem_univ i)

/-- Factoring each Lagrange basis polynomial through the nodal polynomial and barycentric weight. -/
theorem lagrangeBasis_mul_sub_eq_barycentric (x : Fin n → F) (i : Fin n) :
    lagrangeBasis x i * (X - C (x i)) = C (barycentricWeight x i) * nodalPoly x := by
  change Lagrange.basis univ x i * _ = _ * Lagrange.nodal univ x
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div (mem_univ i), weight_eq_nodalWeight,
    ← Lagrange.nodal_erase_eq_nodal_div (mem_univ i), mul_assoc, mul_comm (Lagrange.nodal _ _),
    ← Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)]

/-- First barycentric interpolation formula at any point `t` away from the nodes. -/
theorem lagrangeInterpolant_eval_first_barycentric (x y : Fin n → F) (t : F)
    (ht : ∀ i, t ≠ x i) :
    (lagrangeInterpolant x y).eval t = (nodalPoly x).eval t *
      ∑ i : Fin n, barycentricWeight x i * y i / (t - x i) := by
  simpa only [lagrangeInterpolant, nodalPoly, Lagrange.nodal, weight_eq_nodalWeight,
    div_eq_mul_inv, mul_right_comm] using
    Lagrange.eval_interpolate_not_at_node (s := univ) y (fun i _ => ht i)

/-- Second (true) barycentric interpolation formula at any point `t` away from the nodes.
The hypothesis `hn : 0 < n` ensures the node set is nonempty so the denominator is nonzero. -/
theorem lagrangeInterpolant_eval_second_barycentric (hx : Function.Injective x)
    (hn : 0 < n) (y : Fin n → F) (t : F) (ht : ∀ i, t ≠ x i) :
    (lagrangeInterpolant x y).eval t =
      (∑ i : Fin n, barycentricWeight x i * y i / (t - x i)) /
      (∑ i : Fin n, barycentricWeight x i / (t - x i)) := by
  simpa only [lagrangeInterpolant, weight_eq_nodalWeight, div_eq_mul_inv, mul_right_comm] using
    Lagrange.eval_interpolate_not_at_node' y hx.injOn
      (s := univ) ⟨⟨0, hn⟩, mem_univ _⟩ (fun i _ => ht i)

/-! ## Vandermonde determinant and the interpolation equivalence -/

/-- Explicit product formula for the Vandermonde determinant (re-exported from Mathlib). -/
theorem det_vandermonde_eq (x : Fin n → F) :
    (Matrix.vandermonde x).det = ∏ i : Fin n, ∏ j ∈ Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- The Vandermonde matrix is invertible if and only if the nodes `x` are pairwise distinct. -/
theorem isUnit_vandermonde_iff (x : Fin n → F) :
    IsUnit (Matrix.vandermonde x) ↔ Function.Injective x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_vandermonde_ne_zero_iff]

/-- Linear equivalence between value vectors `Fin n → F` and polynomials in `degreeLT F n`
via Lagrange interpolation and node evaluation. -/
def evalLinearEquiv (hx : Function.Injective x) : (Fin n → F) ≃ₗ[F] degreeLT F n where
  toFun y := ⟨lagrangeInterpolant x y, mem_degreeLT.2 (by
    simpa [lagrangeInterpolant] using Lagrange.degree_interpolate_lt (s := univ) y hx.injOn)⟩
  invFun P i := P.1.eval (x i)
  left_inv y := funext fun i => Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ i)
  right_inv P := Subtype.ext (Lagrange.eq_interpolate hx.injOn (by
    simpa using mem_degreeLT.1 P.2)).symm
  map_add' y z := Subtype.ext ((Lagrange.interpolate univ x).map_add y z)
  map_smul' a y := Subtype.ext ((Lagrange.interpolate univ x).map_smul a y)

/-- Forward map of `evalLinearEquiv` is `lagrangeInterpolant`. -/
@[simp] theorem evalLinearEquiv_apply (hx : Function.Injective x) (y : Fin n → F) :
    (evalLinearEquiv hx y).1 = lagrangeInterpolant x y := rfl

/-- Inverse map of `evalLinearEquiv` evaluates the polynomial at each node `x i`. -/
@[simp] theorem evalLinearEquiv_symm_apply (hx : Function.Injective x)
    (P : degreeLT F n) (i : Fin n) :
    (evalLinearEquiv hx).symm P i = P.1.eval (x i) := rfl

/-- Evaluating the interpolated polynomial from `evalLinearEquiv` recovers the target value `y i`. -/
theorem evalLinearEquiv_apply_eval (hx : Function.Injective x) (y : Fin n → F) (i : Fin n) :
    (evalLinearEquiv hx y).1.eval (x i) = y i :=
  Lagrange.eval_interpolate_at_node y hx.injOn (mem_univ i)

/-! ## Reed–Solomon codes -/

/-- The Reed–Solomon evaluation code of length `n` and message-degree bound `< k` on nodes `x`. -/
def reedSolomonCode (x : Fin n → F) (k : ℕ) : Submodule F (Fin n → F) :=
  (degreeLT F k).map (LinearMap.pi fun i => leval (x i))

/-- Membership characterization of `reedSolomonCode x k` as evaluations of degree-`< k` polynomials. -/
theorem mem_reedSolomonCode_iff {c : Fin n → F} :
    c ∈ reedSolomonCode x k ↔ ∃ P : F[X], P.degree < k ∧ ∀ i, c i = P.eval (x i) := by
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact ⟨P, mem_degreeLT.1 hP, fun _ => rfl⟩
  · rintro ⟨P, hP, hc⟩
    exact ⟨P, mem_degreeLT.2 hP, funext fun i => (hc i).symm⟩

section Distance

open scoped Classical

/-- Any two distinct Reed–Solomon codewords have Hamming distance at least `n - k + 1`. -/
theorem reedSolomon_hammingDist_ge (hx : Function.Injective x) (hkn : k ≤ n)
    {c₁ c₂ : Fin n → F}
    (h₁ : c₁ ∈ reedSolomonCode x k) (h₂ : c₂ ∈ reedSolomonCode x k)
    (hne : c₁ ≠ c₂) : n - k + 1 ≤ hammingDist c₁ c₂ := by
  obtain ⟨P, hP, hc₁⟩ := mem_reedSolomonCode_iff.1 h₁
  obtain ⟨Q, hQ, hc₂⟩ := mem_reedSolomonCode_iff.1 h₂
  let A := univ.filter fun i => c₁ i = c₂ i
  have hA : A.card < k := by
    by_contra! h
    have hdeg : (k : WithBot ℕ) ≤ A.card := by exact_mod_cast h
    have heq := eq_of_degrees_lt_of_eval_index_eq A hx.injOn (hP.trans_le hdeg)
      (hQ.trans_le hdeg) fun i hi =>
        (hc₁ i).symm.trans ((mem_filter.1 hi).2.trans (hc₂ i))
    exact hne (funext fun i => (hc₁ i).trans (heq ▸ (hc₂ i).symm))
  have hcount : A.card + hammingDist c₁ c₂ = n := by
    simpa only [A, hammingDist, card_univ, Fintype.card_fin] using
      univ.card_filter_add_card_filter_not (fun i => c₁ i = c₂ i)
  omega

/-- The product over the first `k - 1` nodes evaluates to a minimum-weight word. -/
theorem reedSolomon_minDist_attained (hx : Function.Injective x) (hk : 1 ≤ k) (hkn : k ≤ n) :
    let S := univ.filter fun j : Fin n => (j : ℕ) < k - 1
    let P : F[X] := ∏ j ∈ S, (X - C (x j))
    let c : Fin n → F := fun i => P.eval (x i)
    c ∈ reedSolomonCode x k ∧ c ≠ 0 ∧ hammingNorm c = n - k + 1 ∧
      hammingDist c 0 = n - k + 1 := by
  intro S P c
  let b : Fin n := ⟨k - 1, by omega⟩
  have hS : S = Iio b := by ext i; simp [S, b, Fin.lt_def]
  have hcard : S.card = k - 1 := by rw [hS, Fin.card_Iio]
  have hd : P.degree < k := by
    change (Lagrange.nodal S x).degree < k
    rw [Lagrange.degree_nodal, hcard]
    exact_mod_cast (show k - 1 < k by omega)
  have hsupport : (univ.filter fun i => c i ≠ 0) = Ici b := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_Ici]
    by_cases hi : i ∈ S
    · have hz : c i = 0 := Lagrange.eval_nodal_at_node hi
      have hil : i < b := mem_Iio.1 (hS ▸ hi)
      simp [hz, not_le_of_gt hil]
    · have hnz : c i ≠ 0 := Lagrange.eval_nodal_not_at_node fun j hj hij => hi (hx hij ▸ hj)
      have hbi : b ≤ i := le_of_not_gt fun hil => hi (hS ▸ mem_Iio.2 hil)
      simp [hnz, hbi]
  have hw : hammingNorm c = n - k + 1 := by
    rw [hammingNorm, hsupport, Fin.card_Ici]
    dsimp [b]
    omega
  exact ⟨mem_reedSolomonCode_iff.2 ⟨P, hd, fun _ => rfl⟩,
    hammingNorm_pos_iff.1 (hw ▸ Nat.zero_lt_succ _), hw, (hammingDist_zero_right c).trans hw⟩

/-- The set of distances between distinct codewords has least element `n - k + 1`. -/
theorem reedSolomon_exact_min_distance (hx : Function.Injective x) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsLeast {d : ℕ | ∃ c₁ ∈ reedSolomonCode x k, ∃ c₂ ∈ reedSolomonCode x k,
      c₁ ≠ c₂ ∧ hammingDist c₁ c₂ = d} (n - k + 1) := by
  obtain ⟨hc, hnz, _, hd⟩ := reedSolomon_minDist_attained hx hk hkn
  refine ⟨⟨_, hc, 0, (reedSolomonCode x k).zero_mem, hnz, hd⟩, ?_⟩
  rintro _ ⟨c₁, h₁, c₂, h₂, hne, rfl⟩
  exact reedSolomon_hammingDist_ge hx hkn h₁ h₂ hne

/-- Uniqueness of Reed–Solomon decoding within the tight radius `⌊(n - k) / 2⌋`: at most one
codeword lies within Hamming distance `(n - k) / 2` of any received word `r`. (Uniqueness only;
no decoding algorithm is asserted.) -/
theorem reedSolomon_unique_decoding (hx : Function.Injective x) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : Fin n → F) {c₁ c₂ : Fin n → F}
    (h₁ : c₁ ∈ reedSolomonCode x k) (h₂ : c₂ ∈ reedSolomonCode x k)
    (hr₁ : hammingDist r c₁ ≤ (n - k) / 2) (hr₂ : hammingDist r c₂ ≤ (n - k) / 2) :
    c₁ = c₂ := by
  by_contra hne
  have hlo := (reedSolomon_exact_min_distance hx hk hkn).2 ⟨c₁, h₁, c₂, h₂, hne, rfl⟩
  have hhi := hammingDist_triangle_left c₁ c₂ r
  omega

end Distance

/-! ## Shamir threshold sharing -/

/-- The `n` Shamir shares obtained by evaluating the sharing polynomial `P` at the nodes `x`. -/
def shamirShares (x : Fin n → F) (P : F[X]) : Fin n → F := fun i => P.eval (x i)

/-- The Shamir secret encoded as the constant term `P.eval 0`. -/
def shamirSecret (P : F[X]) : F := P.eval 0

/-- Any `k` or more shares at distinct nodes uniquely determine both a degree-`< k` sharing
polynomial and its secret. -/
theorem shamir_reconstruct_unique (hx : Function.Injective x) (S : Finset (Fin n))
    (hS : k ≤ S.card) {P Q : F[X]} (hP : P.degree < k) (hQ : Q.degree < k)
    (hvals : ∀ i ∈ S, P.eval (x i) = Q.eval (x i)) :
    P = Q ∧ shamirSecret P = shamirSecret Q := by
  have hd : (k : WithBot ℕ) ≤ S.card := by exact_mod_cast hS
  have heq := eq_of_degrees_lt_of_eval_index_eq S hx.injOn (hP.trans_le hd) (hQ.trans_le hd) hvals
  exact ⟨heq, congrArg shamirSecret heq⟩

/-- Explicit Lagrange reconstruction of `shamirSecret P` from any subset `S` of at least `k`
shares. -/
theorem shamir_reconstruct_formula (hx : Function.Injective x) (S : Finset (Fin n))
    (hS : k ≤ S.card) {P : F[X]} (hP : P.degree < k) :
    shamirSecret P = ∑ i ∈ S, shamirShares x P i * (Lagrange.basis S x i).eval 0 := by
  have hd : (k : WithBot ℕ) ≤ S.card := by exact_mod_cast hS
  simpa only [shamirSecret, shamirShares, Lagrange.interpolate_apply, eval_finsetSum, eval_mul,
    eval_C] using congrArg (eval 0) (Lagrange.eq_interpolate hx.injOn (hP.trans_le hd))

/-- Combinatorial core of Shamir perfect secrecy: for any `k - 1` observed shares at nonzero
distinct nodes and every candidate secret `s`, there is a unique degree-`< k` polynomial
consistent with both `P.eval 0 = s` and the observed shares. -/
theorem shamir_perfect_secrecy (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hk : 1 ≤ k) (S : Finset (Fin n)) (hS : S.card = k - 1) (y : Fin n → F) (s : F) :
    ∃! P : F[X], P.degree < k ∧ P.eval 0 = s ∧ ∀ i ∈ S, P.eval (x i) = y i := by
  let v : Option (Fin n) → F := fun o => o.elim 0 x
  let z : Option (Fin n) → F := fun o => o.elim s y
  have hv : Function.Injective v := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some j => exact False.elim (hx0 j hab.symm)
    | some i =>
      cases b with
      | none => exact False.elim (hx0 i hab)
      | some j => exact congrArg some (hx hab)
  have hcard : S.insertNone.card = k := by rw [card_insertNone, hS]; omega
  simpa only [hcard, forall_mem_insertNone, v, z, Option.elim_none, Option.elim_some] using
    unique_interpolant S.insertNone hv.injOn z

end
end LagrangeInterpolationCore
