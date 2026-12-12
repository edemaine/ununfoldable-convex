module

public import Durer.Champions.Tet220TwinPeak.Replay88a
public import Durer.Champions.Tet220TwinPeak.Replay88b

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer.Cert

theorem hReplay_88 (ν : Nat → Bool)
    (hprev : ∀ j, j < 49670 → ClauseTrue ν (clauseOf clauseDB j)) :
    ∀ j, j < 49952 → ClauseTrue ν (clauseOf clauseDB j) :=
  hReplay_88b ν (hReplay_88a ν hprev)

end Durer.Champions.Tet220TwinPeak

end
