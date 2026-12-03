import Challenge
import TammesRound11Records

namespace TammesRound11Records

theorem paleyGW10_s30_code : TammesChallenge.PaleyGW10S30Contact :=
  Construction.paleyGW10_s30_code

theorem all_30_spherical_code_records : TammesChallenge.ThirtyTableBounds :=
  ⟨records_bh12_base_four, records_paley14_base_five, all_21_round11_records⟩

end TammesRound11Records
