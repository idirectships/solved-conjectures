import Mathlib

/-!
# A uniformly unextendible partial third basis in dimension ten

Standalone Mathlib statement file with three open proof obligations for the
family and anchors, uniform gap, and perturbation theorem. The no-fifth-ray
corollary assumes the open gap statement.
The Python checker and the report give the computational and analytic proofs.
-/

open scoped BigOperators
namespace MUB10
noncomputable section

abbrev Vec := Fin 10 → ℂ
abbrev BasisColumns := Fin 10 → Vec

def overlap (v w : Vec) : ℂ := ∑ j, star (v j) * w j
def lengthSq (v : Vec) : ℝ := ∑ j, Complex.normSq (v j)
def probability (v x : Vec) : ℝ := Complex.normSq (overlap v x)
def normalize (v : Vec) : Vec := fun j => v j / (Real.sqrt 10 : ℂ)

-- Outer index labels columns; the ten entries of each inner vector label rows.
def phaseH : Fin 10 → Fin 10 → ℕ :=
  ![![0, 1, 1, 1, 3, 3, 1, 3, 3, 1],
    ![1, 0, 1, 3, 1, 3, 3, 1, 3, 1],
    ![1, 1, 0, 3, 3, 1, 3, 3, 1, 1],
    ![1, 3, 3, 0, 1, 1, 1, 3, 3, 1],
    ![3, 1, 3, 1, 0, 1, 3, 1, 3, 1],
    ![3, 3, 1, 1, 1, 0, 3, 3, 1, 1],
    ![1, 3, 3, 1, 3, 3, 0, 1, 1, 1],
    ![3, 1, 3, 3, 1, 3, 1, 0, 1, 1],
    ![3, 3, 1, 3, 3, 1, 1, 1, 0, 1],
    ![1, 1, 1, 1, 1, 1, 1, 1, 1, 0]]

def phaseS : Fin 4 → Fin 10 → ℕ :=
  ![![0, 0, 0, 0, 0, 0, 2, 2, 3, 1],
    ![0, 0, 1, 0, 3, 2, 3, 0, 2, 3],
    ![0, 2, 1, 2, 0, 1, 1, 1, 2, 2],
    ![0, 2, 2, 1, 2, 0, 2, 3, 2, 0]]

def h (k : Fin 10) : Vec := fun j => Complex.I ^ phaseH k j
def s (k : Fin 4) : Vec := fun j => Complex.I ^ phaseS k j

/-- U(t) fixes the symmetric line in coordinates 0,1 and multiplies
the antisymmetric line by t. -/
def switch (t : ℂ) (v : Vec) : Vec := fun j =>
  if j = 0 then ((1+t)*v 0 + (1-t)*v 1)/2
  else if j = 1 then ((1-t)*v 0 + (1+t)*v 1)/2
  else v j

def coordinate (k : Fin 10) : Vec := fun j => if j = k then 1 else 0

/-- Normalized columns of U(t) H U(t)*. -/
def family (t : ℂ) (k : Fin 10) : Vec :=
  let u := switch (star t) (coordinate k)
  normalize (switch t (fun j => ∑ l, h l j * u l))

def anchor (t : ℂ) (k : Fin 4) : Vec := normalize (switch t (s k))

def frame {m : ℕ} (v : Fin m → Vec) : Prop :=
  ∀ j k, overlap (v j) (v k) = if j = k then 1 else 0

def testRay (t : ℂ) (q : Fin 2) : BasisColumns :=
  if q = 0 then coordinate else family t

def nearRay (v w : Vec) : Prop :=
  ∃ u : ℂ, Complex.normSq u = 1 ∧
    lengthSq (fun j => v j - u * w j) ≤ (1 / 10000 : ℝ)^2

theorem family_and_anchors (t : ℂ) (ht : Complex.normSq t = 1) :
    frame (family t) ∧ frame (anchor t) ∧
    (∀ j k, probability (coordinate j) (family t k) = 1/10) ∧
    (∀ q j k, probability (testRay t q j) (anchor t k) = 1/10) := by
  sorry

theorem uniform_gap (t : ℂ) (ht : Complex.normSq t = 1) (x : Vec)
    (hx : lengthSq x = 1) (hs : ∀ k, overlap (anchor t k) x = 0) :
    ∃ (q : Fin 2) (j : Fin 10), 2 ≤ j.val ∧
      1/3200 < |probability (testRay t q j) x - 1/10| := by
  sorry

theorem no_fifth_ray (t : ℂ) (ht : Complex.normSq t = 1) :
    ¬ ∃ x : Vec, lengthSq x = 1 ∧ (∀ k, overlap (anchor t k) x = 0) ∧
      ∀ q j, probability (testRay t q j) x = 1/10 := by
  rintro ⟨x, hx, hs, hu⟩
  obtain ⟨q, j, _, hgap⟩ := uniform_gap t ht x hx hs
  rw [hu q j, sub_self, abs_zero] at hgap
  norm_num at hgap

/-- Every listed ray may move independently up to phase. -/
theorem perturbation_obstruction (t : ℂ) (ht : Complex.normSq t = 1)
    (b : Fin 2 → BasisColumns) (a : Fin 4 → Vec)
    (hb : ∀ q j, lengthSq (b q j) = 1 ∧ nearRay (b q j) (testRay t q j))
    (ha : ∀ k, lengthSq (a k) = 1 ∧ nearRay (a k) (anchor t k)) :
    ¬ ∃ x : Vec, lengthSq x = 1 ∧ (∀ k, overlap (a k) x = 0) ∧
      ∀ q j, probability (b q j) x = 1/10 := by
  sorry

end
end MUB10
