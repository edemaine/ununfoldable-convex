module

public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Clauses
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.OrigCert0
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.OrigCert1
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.OrigCert2
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.OrigCert3
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay0
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay1
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay2
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay3
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay4
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay5
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay6
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay7
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay8
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay9
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay10
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay11
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay12
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay13
public import Durer.Champions.Lens87ZeroDeg3.Bot.K2.Replay14

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.K2

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hSubWit :
    ∀ par : Fin capAC.C.n → Fin capAC.C.n, capAC.C.IsRimForest par →
      (∃ x : Fin capAC.C.n, capAC.C.nRim ≤ x.val ∧ 0 < capAC.edgeScoreLin par x) ∨
      (∃ spec : capAC.VertexFanSpec, spec.HasOverlapCone par) := by
  apply exists_overlap_of_chunked_lrat capAC
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoB j hj
    have hnOrig : nOrig = 2773 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB
    by_cases h0 : j < 2151
    · exact hchunk 2151 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 2517
    · exact hchunk 366 2151 hOrigChunk_1 j (by omega) h1
    by_cases h2 : j < 2757
    · exact hchunk 240 2517 hOrigChunk_2 j (by omega) h2
    · exact hchunk 16 2757 hOrigChunk_3 j (by omega) (by omega)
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
    exact hr14
  · exact hEmptyClause

end Durer.Champions.Lens87ZeroDeg3.Bot.K2

end
