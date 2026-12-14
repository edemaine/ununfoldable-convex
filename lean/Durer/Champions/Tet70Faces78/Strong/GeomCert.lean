module

public import Durer.AsymptoticCapBridge.PolygonalCapLift
public import Durer.Champions.Tet70Faces78.Strong.Data

public section

namespace Durer.Champions.Tet70Faces78.Strong

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

set_option maxHeartbeats 1000000

lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel
lemma hDist : checkPRDistinct capPR = true := by decide +kernel
lemma hPos : checkFacesPosRaw capC capPR = true := by decide +kernel
lemma hFDist : checkCapFacesDistinct capC = true := by decide +kernel
lemma hShared : checkCapSharedEdgesInt capC = true := by decide +kernel
lemma hOpp : checkEdgeOppOrient capC = true := by decide +kernel

@[expose] noncomputable def capAC : AsymptoticCap :=
  ofAnisoRatCap 1 1 (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp

lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by decide +kernel
lemma hNbrs : checkNbrs capC capNbrs = true := by decide +kernel
lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := by decide +kernel
lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by decide +kernel
lemma hCoordKapBnd : checkCoordKapFloor capPScale capKapScale capC capPR capKapR capPx capPy capKap = true := by decide +kernel
lemma hPolyComb : checkPolygonalCapComb capC capPolys capOwner capFlatEdges = true := by decide +kernel
lemma hPolyGeom : checkCap0PolysGeomRaw capC capPR capZR capPolys capPolyGrad = true := by decide +kernel

private lemma hEdgeW_0 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 0 18 = true := by decide +kernel
private lemma hEdgeW_1 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 18 28 = true := by decide +kernel

theorem hEdgeW : ∀ (x y : Fin capC.n) (ws : List ℤ), capEdgeWLo x y = some ws →
    ws.length = capC.n ∧ ∀ z : Fin capC.n, capC.nRim ≤ z.val → z ≠ x →
      RawRat.leB (ws.getD z.val 0, capEdgeScale)
        (RawRat.mul (capKapR z) (dot2AnisoRaw 1 1 (sub2Raw (capPR z) (capPR x)) (sub2Raw (capPR y) (capPR x)))) = true := by
  intro x y ws hxy
  by_cases h0 : x.val < 18
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 0 18 hEdgeW_0 x y ws (by omega) h0 hxy
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 18 28 hEdgeW_1 x y ws (by omega) x.isLt hxy

lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := by
  have hc : (List.finRange capNFans).all (fun fi => checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (capFanSpecs fi)) = true := by decide +kernel
  exact fun fi => List.all_eq_true.mp hc fi (List.mem_finRange fi)

end Durer.Champions.Tet70Faces78.Strong

end
