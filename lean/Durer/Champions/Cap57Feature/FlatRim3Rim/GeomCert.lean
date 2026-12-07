module

public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Feature.FlatRim3Rim.Data

public section

namespace Durer.Champions.Cap57Feature.FlatRim3Rim

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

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

private lemma hEdgeW_0 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 0 5 = true := by decide +kernel
private lemma hEdgeW_1 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 5 9 = true := by decide +kernel
private lemma hEdgeW_2 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 9 25 = true := by decide +kernel
private lemma hEdgeW_3 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 25 39 = true := by decide +kernel
private lemma hEdgeW_4 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 39 52 = true := by decide +kernel
private lemma hEdgeW_5 : checkEdgeWLoSliceInt 1 1 capEdgeScale capPScale capKapScale capC capPx capPy capKap capEdgeWLo 52 57 = true := by decide +kernel

theorem hEdgeW : ∀ (x y : Fin capC.n) (ws : List ℤ), capEdgeWLo x y = some ws →
    ws.length = capC.n ∧ ∀ z : Fin capC.n, capC.nRim ≤ z.val → z ≠ x →
      RawRat.leB (ws.getD z.val 0, capEdgeScale)
        (RawRat.mul (capKapR z) (dot2AnisoRaw 1 1 (sub2Raw (capPR z) (capPR x)) (sub2Raw (capPR y) (capPR x)))) = true := by
  intro x y ws hxy
  by_cases h0 : x.val < 5
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 0 5 hEdgeW_0 x y ws (by omega) h0 hxy
  by_cases h1 : x.val < 9
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 5 9 hEdgeW_1 x y ws (by omega) h1 hxy
  by_cases h2 : x.val < 25
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 9 25 hEdgeW_2 x y ws (by omega) h2 hxy
  by_cases h3 : x.val < 39
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 25 39 hEdgeW_3 x y ws (by omega) h3 hxy
  by_cases h4 : x.val < 52
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 39 52 hEdgeW_4 x y ws (by omega) h4 hxy
  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd 52 57 hEdgeW_5 x y ws (by omega) x.isLt hxy

lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := fun fi => Fin.elim0 fi

end Durer.Champions.Cap57Feature.FlatRim3Rim

end
