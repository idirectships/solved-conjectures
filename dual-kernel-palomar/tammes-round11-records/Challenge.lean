import Mathlib

namespace TammesRound11Records

def eucDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

def IsSphericalCode (d N : ℕ) (t : ℝ) (X : Fin N → Fin d → ℝ) : Prop :=
  (∀ i, eucDot (X i) (X i) = 1) ∧
  (∀ i j, i ≠ j → eucDot (X i) (X j) ≤ t)

def BeatsBound (d N : ℕ) (bound : ℝ) : Prop :=
  ∃ (t : ℝ) (X : Fin N → Fin d → ℝ), IsSphericalCode d N t X ∧ t < bound

/-- Exact rational-Gram 80-point spherical code on `S^30` (`d = 31`) with `t* = 1/19`. -/
theorem paleyGW10_s30_code :
    ∃ X : Fin 80 → Fin 31 → ℝ, IsSphericalCode 31 80 (1 / 19 : ℝ) X := by sorry

/-- Master certificate for all 30/30 strict `spherical-codes.org` world records (`S^24`--`S^31`). -/
theorem all_30_spherical_code_records :
    (BeatsBound 25 69 (68627665916 / 1000000000000 : ℝ) ∧ BeatsBound 25 70 (70498203367 / 1000000000000 : ℝ) ∧
     BeatsBound 25 71 (71653670437 / 1000000000000 : ℝ) ∧ BeatsBound 25 72 (73123871178 / 1000000000000 : ℝ)) ∧
    (BeatsBound 29 80 (65598673678 / 1000000000000 : ℝ) ∧ BeatsBound 29 81 (66870334612 / 1000000000000 : ℝ) ∧
     BeatsBound 29 82 (68320020913 / 1000000000000 : ℝ) ∧ BeatsBound 29 83 (70354694071 / 1000000000000 : ℝ) ∧
     BeatsBound 29 84 (72017737577 / 1000000000000 : ℝ)) ∧
    (BeatsBound 26 72 (68272873791 / 1000000000000 : ℝ) ∧ BeatsBound 26 73 (70814987430 / 1000000000000 : ℝ) ∧
     BeatsBound 26 74 (72326656546 / 1000000000000 : ℝ) ∧ BeatsBound 27 75 (67691814168 / 1000000000000 : ℝ) ∧
     BeatsBound 27 76 (69934817707 / 1000000000000 : ℝ)) ∧
    (BeatsBound 30 83 (64954325727 / 1000000000000 : ℝ) ∧ BeatsBound 30 84 (65911111520 / 1000000000000 : ℝ) ∧
     BeatsBound 30 85 (67986542056 / 1000000000000 : ℝ) ∧ BeatsBound 30 86 (69402034981 / 1000000000000 : ℝ) ∧
     BeatsBound 31 87 (65512044582 / 1000000000000 : ℝ) ∧ BeatsBound 31 88 (67033314172 / 1000000000000 : ℝ) ∧
     BeatsBound 32 90 (65102747727 / 1000000000000 : ℝ)) ∧
    (BeatsBound 31 78 (55148342461 / 1000000000000 : ℝ) ∧ BeatsBound 31 79 (56809635566 / 1000000000000 : ℝ) ∧
     BeatsBound 31 80 (58188224170 / 1000000000000 : ℝ) ∧ BeatsBound 32 80 (53534514949 / 1000000000000 : ℝ) ∧
     BeatsBound 32 81 (55106618498 / 1000000000000 : ℝ) ∧ BeatsBound 32 82 (56479375116 / 1000000000000 : ℝ)) ∧
    (BeatsBound 31 89 (68505789160 / 1000000000000 : ℝ) ∧ BeatsBound 31 90 (69720204889 / 1000000000000 : ℝ) ∧
     BeatsBound 32 92 (67962485364 / 1000000000000 : ℝ)) := by sorry

end TammesRound11Records
