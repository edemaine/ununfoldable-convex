module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Spread.UltraSpread.Data
public import Durer.Champions.Cap57Spread.UltraSpread.GeomCert
public import Durer.Champions.Cap57Spread.UltraSpread.Clauses
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert0
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert1
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert2
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert3
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert4
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert5
public import Durer.Champions.Cap57Spread.UltraSpread.OrigCert6
public import Durer.Champions.Cap57Spread.UltraSpread.Replay0
public import Durer.Champions.Cap57Spread.UltraSpread.Replay1
public import Durer.Champions.Cap57Spread.UltraSpread.Replay2
public import Durer.Champions.Cap57Spread.UltraSpread.Replay3
public import Durer.Champions.Cap57Spread.UltraSpread.Replay4
public import Durer.Champions.Cap57Spread.UltraSpread.Replay5
public import Durer.Champions.Cap57Spread.UltraSpread.Replay6
public import Durer.Champions.Cap57Spread.UltraSpread.Replay7
public import Durer.Champions.Cap57Spread.UltraSpread.Replay8
public import Durer.Champions.Cap57Spread.UltraSpread.Replay9
public import Durer.Champions.Cap57Spread.UltraSpread.Replay10

public section

namespace Durer.Champions.Cap57Spread.UltraSpread

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets CapFrame.vertical s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC CapFrame.vertical
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 8965 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB
    by_cases h0 : j < 2400
    · exact hchunk 2400 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 4800
    · exact hchunk 2400 2400 hOrigChunk_1 j (by omega) h1
    by_cases h2 : j < 7200
    · exact hchunk 2400 4800 hOrigChunk_2 j (by omega) h2
    by_cases h3 : j < 8391
    · exact hchunk 1191 7200 hOrigChunk_3 j (by omega) h3
    by_cases h4 : j < 8631
    · exact hchunk 240 8391 hOrigChunk_4 j (by omega) h4
    by_cases h5 : j < 8871
    · exact hchunk 240 8631 hOrigChunk_5 j (by omega) h5
    · exact hchunk 94 8871 hOrigChunk_6 j (by omega) (by omega)
  · intro ν h0
    have hr0 := hReplay_0 ν h0
    have hr1 := hReplay_1 ν hr0
    have hr2 := hReplay_2 ν hr1
    have hr3 := hReplay_3 ν hr2
    have hr4 := hReplay_4 ν hr3
    have hr5 := hReplay_5 ν hr4
    have hr6 := hReplay_6 ν hr5
    have hr7 := hReplay_7 ν hr6
    have hr8 := hReplay_8 ν hr7
    have hr9 := hReplay_9 ν hr8
    have hr10 := hReplay_10 ν hr9
    exact hr10
  · exact hEmptyClause

end Durer.Champions.Cap57Spread.UltraSpread

end
