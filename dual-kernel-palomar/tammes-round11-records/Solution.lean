import TammesRound11Records

namespace TammesRound11Records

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
     BeatsBound 32 92 (67962485364 / 1000000000000 : ℝ)) := by
  have hbase25 :
      BeatsBound 25 69 (68627665916 / 1000000000000 : ℝ) ∧
      BeatsBound 25 70 (70498203367 / 1000000000000 : ℝ) ∧
      BeatsBound 25 71 (71653670437 / 1000000000000 : ℝ) ∧
      BeatsBound 25 72 (73123871178 / 1000000000000 : ℝ) := by
    obtain ⟨X, hX⟩ := bh12_s24_code
    have ht : 0 ≤ tStarSimplex 2 12 := (tStarSimplex_pos (by norm_num) (by norm_num)).le
    have hub := tStar_2_12_bounds.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 69) ht hX (by omega)
      exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 70) ht hX (by omega)
      exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 71) ht hX (by omega)
      exact ⟨tStarSimplex 2 12, Y, hY, by linarith⟩
    · exact ⟨tStarSimplex 2 12, X, hX, by linarith⟩
  have hbase29 :
      BeatsBound 29 80 (65598673678 / 1000000000000 : ℝ) ∧
      BeatsBound 29 81 (66870334612 / 1000000000000 : ℝ) ∧
      BeatsBound 29 82 (68320020913 / 1000000000000 : ℝ) ∧
      BeatsBound 29 83 (70354694071 / 1000000000000 : ℝ) ∧
      BeatsBound 29 84 (72017737577 / 1000000000000 : ℝ) := by
    obtain ⟨X, hX⟩ := paley14_s28_code
    have ht : 0 ≤ tStarSimplex 2 13 := (tStarSimplex_pos (by norm_num) (by norm_num)).le
    have hub := tStar_2_13_bounds.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 80) ht hX (by omega)
      exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 81) ht hX (by omega)
      exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 82) ht hX (by omega)
      exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
    · obtain ⟨Y, hY⟩ := sphericalCode_subcode (N' := 83) ht hX (by omega)
      exact ⟨tStarSimplex 2 13, Y, hY, by linarith⟩
    · exact ⟨tStarSimplex 2 13, X, hX, by linarith⟩
  exact ⟨hbase25, hbase29, records_bh12_lifts_five, records_paley14_lifts_seven,
    records_paleyGW10_six, records_cw15_three⟩

end TammesRound11Records
