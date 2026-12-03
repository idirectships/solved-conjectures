import Mathlib

/-! Alan Lew's Conjecture 1.5 (arXiv:2508.04209v1) at rank five,
for complexes with at most 27 faces of the chosen dimension. -/

namespace AlanLewN5

open scoped BigOperators
noncomputable section

/-- Vertex sets of size `s` on `n` labeled vertices. -/
abbrev Faces (n s : ℕ) := {t : Finset (Fin n) // t.card = s}

/-- In the increasing vertex order, deleting the vertex in position j has sign (-1)^j. -/
def incidence {n r : ℕ} (e : Faces n r) (t : Faces n (r + 1)) : ℝ :=
  ∑ v ∈ t.val, if t.val.erase v = e.val then (-1 : ℝ) ^ (t.val.filter (· < v)).card else 0

/-- The up-Laplacian on ridges, obtained by summing the signed facet outer products. -/
def upLaplacian {n r : ℕ} (F : Finset (Faces n (r + 1))) : Matrix (Faces n r) (Faces n r) ℝ :=
  fun e f => ∑ t ∈ F, incidence e t * incidence f t

theorem upLaplacian_isHermitian {n r : ℕ} (F : Finset (Faces n (r + 1))) :
    (upLaplacian F).IsHermitian := by
  ext e f
  simp [Matrix.conjTranspose_apply, upLaplacian, mul_comm]

/-- Add the five largest eigenvalues in decreasing order, padding with zeros. -/
def topFive {n r : ℕ} (F : Finset (Faces n (r + 1))) : ℝ :=
  ∑ i : Fin 5, if h : i.val < Fintype.card (Faces n r)
    then (upLaplacian_isHermitian F).eigenvalues₀ ⟨i.val, h⟩ else 0

/-- N(5) ≥ 27. Here r is the dimension and F contains all r-simplices. -/
theorem n5_ge_27 {n r : ℕ} (hr : 1 ≤ r) (F : Finset (Faces n (r + 1))) (hm : F.card ≤ 27) :
    topFive F ≤ (F.card : ℝ) + 5 * (r : ℝ) + 10 := by sorry

end
end AlanLewN5
