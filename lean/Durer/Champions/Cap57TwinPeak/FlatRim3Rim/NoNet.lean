module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Data
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.GeomCert
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Clauses
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert0
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert1
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert2
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert3
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert4
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert5
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert6
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert7
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert8
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.OrigCert9
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay0
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay1
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay2
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay3
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay4
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay5
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay6
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay7
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay8
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay9
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay10
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay11
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay12
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay13
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay14
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay15
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay16
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay17
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay18
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay19
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay20
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay21
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay22
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay23
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay24
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay25
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay26
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay27
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay28
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay29
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.Replay30

public section

namespace Durer.Champions.Cap57TwinPeak.FlatRim3Rim

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets CapFrame.vertical s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC CapFrame.vertical
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 14089 := rfl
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
    by_cases h3 : j < 9600
    · exact hchunk 2400 7200 hOrigChunk_3 j (by omega) h3
    by_cases h4 : j < 12000
    · exact hchunk 2400 9600 hOrigChunk_4 j (by omega) h4
    by_cases h5 : j < 13304
    · exact hchunk 1304 12000 hOrigChunk_5 j (by omega) h5
    by_cases h6 : j < 13544
    · exact hchunk 240 13304 hOrigChunk_6 j (by omega) h6
    by_cases h7 : j < 13784
    · exact hchunk 240 13544 hOrigChunk_7 j (by omega) h7
    by_cases h8 : j < 14024
    · exact hchunk 240 13784 hOrigChunk_8 j (by omega) h8
    · exact hchunk 65 14024 hOrigChunk_9 j (by omega) (by omega)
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
    have hr12 := hReplay_12 ν hr11
    have hr13 := hReplay_13 ν hr12
    have hr14 := hReplay_14 ν hr13
    have hr15 := hReplay_15 ν hr14
    have hr16 := hReplay_16 ν hr15
    have hr17 := hReplay_17 ν hr16
    have hr18 := hReplay_18 ν hr17
    have hr19 := hReplay_19 ν hr18
    have hr20 := hReplay_20 ν hr19
    have hr21 := hReplay_21 ν hr20
    have hr22 := hReplay_22 ν hr21
    have hr23 := hReplay_23 ν hr22
    have hr24 := hReplay_24 ν hr23
    have hr25 := hReplay_25 ν hr24
    have hr26 := hReplay_26 ν hr25
    have hr27 := hReplay_27 ν hr26
    have hr28 := hReplay_28 ν hr27
    have hr29 := hReplay_29 ν hr28
    have hr30 := hReplay_30 ν hr29
    exact hr30
  · exact hEmptyClause

end Durer.Champions.Cap57TwinPeak.FlatRim3Rim

end
