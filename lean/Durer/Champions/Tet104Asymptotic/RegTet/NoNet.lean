module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.RegTet.Data
public import Durer.Champions.Tet104Asymptotic.RegTet.GeomCert
public import Durer.Champions.Tet104Asymptotic.RegTet.Clauses
public import Durer.Champions.Tet104Asymptotic.RegTet.OrigCert0
public import Durer.Champions.Tet104Asymptotic.RegTet.OrigCert1
public import Durer.Champions.Tet104Asymptotic.RegTet.OrigCert2
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay0
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay1
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay2
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay3
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay4
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay5
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay6
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay7
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay8
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay9
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay10
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay11
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay12
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay13
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay14
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay15
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay16
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay17
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay18
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay19
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay20
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay21
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay22
public import Durer.Champions.Tet104Asymptotic.RegTet.Replay23

public section

namespace Durer.Champions.Tet104Asymptotic.RegTet

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets regTetFrame0 s) := by
  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC regTetFrame0
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 2813 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkOrigRange_sound (A := 2) (B := 6) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB
    by_cases h0 : j < 2224
    · exact hchunk 2224 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 2604
    · exact hchunk 380 2224 hOrigChunk_1 j (by omega) h1
    · exact hchunk 209 2604 hOrigChunk_2 j (by omega) (by omega)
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
    exact hr23
  · exact hEmptyClause

end Durer.Champions.Tet104Asymptotic.RegTet

end
