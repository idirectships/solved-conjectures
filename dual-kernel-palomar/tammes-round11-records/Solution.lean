import Challenge
import TammesRound11Records

namespace TammesRound11Records

theorem paleyGW10_s30_code : TammesChallenge.PaleyGW10S30Contact :=
  Construction.paleyGW10_s30_code

theorem all_30_spherical_code_records : TammesChallenge.ThirtyTableBounds :=
  ⟨records_bh12_base_four, records_paley14_base_five, records_bh12_lifts_five,
    records_paley14_lifts_seven, records_paleyGW10_six, records_cw15_three⟩

end TammesRound11Records
