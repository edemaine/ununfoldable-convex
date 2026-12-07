module

public import Durer.AsymptoticCapBridge
public import Durer.AsymptoticCapBridge.FastCap
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel
private lemma hDistFast : checkPRDistinctFast capPR capPROrder = true := by decide +kernel
lemma hDist : checkPRDistinct capPR = true := checkPRDistinct_of_fast capPR capPROrder hDistFast
private lemma hPosList : capC.faces.all (fun f => (det2Raw (capPR f.1) (capPR f.2.1) (capPR f.2.2)).pos) = true := by decide +kernel
lemma hPos : checkFacesPosRaw capC capPR = true := checkFacesPosRaw_of_list capC capPR hPosList
lemma hFDist : checkCapFacesDistinct capC = true := checkCapFacesDistinct_of_pos_mesh hDen hPos hMesh
lemma hShared : checkCapSharedEdgesInt capC = true := checkCapSharedEdgesInt_of_mesh hDen hPos hMesh hNbrs
lemma hOpp : checkEdgeOppOrient capC = true := checkEdgeOppOrient_of_mesh hDen hPos hMesh hNbrs hLeftF

@[expose] noncomputable def capAC : AsymptoticCap :=
  ofAnisoRatCap 2 6 (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp

private lemma hGrad_s0 : finRangeSlice 1057 0 265 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel
private lemma hGrad_s1 : finRangeSlice 1057 265 530 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel
private lemma hGrad_s2 : finRangeSlice 1057 530 795 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel
private lemma hGrad_s3 : finRangeSlice 1057 795 1057 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel

lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by
  refine checkGradsRaw_of_fast capC capFaceGet capPR capZR capGradR hFaceGetMatch (fun i => ?_)
  have hi := i.isLt
  by_cases h0 : i.val < 265
  · exact finRangeSlice_sound hGrad_s0 i (Nat.zero_le _) h0
  · by_cases h1 : i.val < 530
    · exact finRangeSlice_sound hGrad_s1 i (by omega) h1
    · by_cases h2 : i.val < 795
      · exact finRangeSlice_sound hGrad_s2 i (by omega) h2
      · exact finRangeSlice_sound hGrad_s3 i (by omega) hi

end Durer.Champions.Tet2116LowAngle

end
