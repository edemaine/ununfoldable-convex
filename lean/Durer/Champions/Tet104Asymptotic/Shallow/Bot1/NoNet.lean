module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Data
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.GeomCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Clauses
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.OrigCert0
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.OrigCert1
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.OrigCert2
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.OrigCert3
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay0
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay1
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay2
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay3
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay4
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay5
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay6
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay7
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.Replay8

public section

namespace Durer.Champions.Tet104Asymptotic.Shallow.Bot1

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets verticalNeg s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC verticalNeg
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 2696 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB
    by_cases h0 : j < 2122
    · exact hchunk 2122 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 2368
    · exact hchunk 246 2122 hOrigChunk_1 j (by omega) h1
    by_cases h2 : j < 2608
    · exact hchunk 240 2368 hOrigChunk_2 j (by omega) h2
    · exact hchunk 88 2608 hOrigChunk_3 j (by omega) (by omega)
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
    exact hr8
  · exact hEmptyClause

end Durer.Champions.Tet104Asymptotic.Shallow.Bot1

end
