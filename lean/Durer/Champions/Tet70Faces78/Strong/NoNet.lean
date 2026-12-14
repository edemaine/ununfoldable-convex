module

public import Durer.AsymptoticCapBridge.PolygonalCapLift
public import Durer.Champions.Tet70Faces78.Strong.Data
public import Durer.Champions.Tet70Faces78.Strong.GeomCert
public import Durer.Champions.Tet70Faces78.Strong.Clauses
public import Durer.Champions.Tet70Faces78.Strong.OrigCert0
public import Durer.Champions.Tet70Faces78.Strong.OrigCert1
public import Durer.Champions.Tet70Faces78.Strong.Replay0
public import Durer.Champions.Tet70Faces78.Strong.Replay1
public import Durer.Champions.Tet70Faces78.Strong.Replay2
public import Durer.Champions.Tet70Faces78.Strong.Replay3
public import Durer.Champions.Tet70Faces78.Strong.Replay4
public import Durer.Champions.Tet70Faces78.Strong.Replay5

public section

namespace Durer.Champions.Tet70Faces78.Strong

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

theorem hCap_noNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ : Finset E3 → E3 → E2,
        ¬ IsNet (capPolyFinsets (capAC.pts CapFrame.vertical s) capPolys) φ := by
  apply polygonal_asymptotic_cap_no_isNet_of_chunked_lrat capAC CapFrame.vertical
    capPolys capOwner capFlatEdges hPolyComb
    (fun s _ => capPolysPlanarConvex_of_checkCap0PolysGeomRaw hDen capPolyGrad hPolyGeom s)
    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hflat hnoA hnoB j hj
    have hnOrig : nOrig = 1974 := rfl
    have hsc_pos : 0 < capEdgeScale := by decide
    have hchunk := checkPolyOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB
      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hflat hnoA hnoB
    by_cases h0 : j < 1862
    · exact hchunk 1862 0 hOrigChunk_0 j (by omega) h0
    · exact hchunk 112 1862 hOrigChunk_1 j (by omega) (by omega)
  · intro ν h0
    have hr0 := hReplay_0 ν h0
    have hr1 := hReplay_1 ν hr0
    have hr2 := hReplay_2 ν hr1
    have hr3 := hReplay_3 ν hr2
    have hr4 := hReplay_4 ν hr3
    have hr5 := hReplay_5 ν hr4
    exact hr5
  · exact hEmptyClause

end Durer.Champions.Tet70Faces78.Strong

end
