module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Data
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.GeomCert
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Clauses
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert0
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert1
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert2
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert3
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert4
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert5
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert6
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.OrigCert7
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay0
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay1
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay2
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay3
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay4
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay5
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay6
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay7
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay8
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay9
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay10
public import Durer.Champions.Cap57Feature.MaxFeature6Rim.Replay11

public section

namespace Durer.Champions.Cap57Feature.MaxFeature6Rim

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets CapFrame.vertical s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC CapFrame.vertical
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 10448 := rfl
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
    by_cases h3 : j < 9258
    · exact hchunk 2058 7200 hOrigChunk_3 j (by omega) h3
    by_cases h4 : j < 9905
    · exact hchunk 647 9258 hOrigChunk_4 j (by omega) h4
    by_cases h5 : j < 10145
    · exact hchunk 240 9905 hOrigChunk_5 j (by omega) h5
    by_cases h6 : j < 10385
    · exact hchunk 240 10145 hOrigChunk_6 j (by omega) h6
    · exact hchunk 63 10385 hOrigChunk_7 j (by omega) (by omega)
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
    have hr11 := hReplay_11 ν hr10
    exact hr11
  · exact hEmptyClause

end Durer.Champions.Cap57Feature.MaxFeature6Rim

end
