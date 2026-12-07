module

public import Durer.AsymptoticCapBridge.LargeTetBridge
public import Durer.AsymptoticCapBridge.FastCap
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.GeomCert

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private lemma hBaryHdr : checkBaryCap0HeaderFast capC (by decide) capBaryR capZR = true := by decide +kernel
private lemma hLoc_s0 : finRangeSlice 531 0 135 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel
private lemma hLoc_s1 : finRangeSlice 531 135 270 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel
private lemma hLoc_s2 : finRangeSlice 531 270 405 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel
private lemma hLoc_s3 : finRangeSlice 531 405 531 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel

theorem hBaryCap0Local : checkBaryCap0LocalRaw capC (by decide) capBaryR capZR capNbrs capLeftF = true := by
  refine checkBaryCap0LocalRaw_of_fast capC (by decide) capFaceGet capBaryR capZR capNbrs capLeftF hFaceGetMatch hBaryHdr hMesh hLeftF (fun u => ?_)
  have hu := u.isLt
  by_cases h0 : u.val < 135
  · exact finRangeSlice_sound hLoc_s0 u (Nat.zero_le _) h0
  · by_cases h1 : u.val < 270
    · exact finRangeSlice_sound hLoc_s1 u (by omega) h1
    · by_cases h2 : u.val < 405
      · exact finRangeSlice_sound hLoc_s2 u (by omega) h2
      · exact finRangeSlice_sound hLoc_s3 u (by omega) hu

private def flatAngPred (i : Fin 1057) : Bool :=
  let f := capFaceGet i
  let pa := capPR f.1; let pb := capPR f.2.1; let pc := capPR f.2.2
  cosGtAniso26NegRaw (sub2Raw pb pa) (sub2Raw pc pa) (-88171) 100000 &&
  cosGtAniso26NegRaw (sub2Raw pa pb) (sub2Raw pc pb) (-88171) 100000 &&
  cosGtAniso26NegRaw (sub2Raw pa pc) (sub2Raw pb pc) (-88171) 100000

private lemma hFlat_s0 : finRangeSlice 1057 0 135 flatAngPred = true := by decide +kernel
private lemma hFlat_s1 : finRangeSlice 1057 135 270 flatAngPred = true := by decide +kernel
private lemma hFlat_s2 : finRangeSlice 1057 270 405 flatAngPred = true := by decide +kernel
private lemma hFlat_s3 : finRangeSlice 1057 405 540 flatAngPred = true := by decide +kernel
private lemma hFlat_s4 : finRangeSlice 1057 540 675 flatAngPred = true := by decide +kernel
private lemma hFlat_s5 : finRangeSlice 1057 675 810 flatAngPred = true := by decide +kernel
private lemma hFlat_s6 : finRangeSlice 1057 810 945 flatAngPred = true := by decide +kernel
private lemma hFlat_s7 : finRangeSlice 1057 945 1057 flatAngPred = true := by decide +kernel

theorem hFlatMaxAngle15185 : checkCapFlatMaxAngleAniso26 capC capPR (-88171) 100000 = true := by
  have hfg : ∀ i : Fin capC.faces.length, capFaceGet i = capC.faces[i] := idxTreeMatch_eq capC.faces capFaceGet hFaceGetMatch
  unfold checkCapFlatMaxAngleAniso26
  rw [List.all_eq_true]
  intro i _
  have hpi : flatAngPred i = true := by
    have hi := i.isLt
    by_cases h0 : i.val < 135
    · exact finRangeSlice_sound hFlat_s0 i (Nat.zero_le _) h0
    · by_cases h1 : i.val < 270
      · exact finRangeSlice_sound hFlat_s1 i (by omega) h1
      · by_cases h2 : i.val < 405
        · exact finRangeSlice_sound hFlat_s2 i (by omega) h2
        · by_cases h3 : i.val < 540
          · exact finRangeSlice_sound hFlat_s3 i (by omega) h3
          · by_cases h4 : i.val < 675
            · exact finRangeSlice_sound hFlat_s4 i (by omega) h4
            · by_cases h5 : i.val < 810
              · exact finRangeSlice_sound hFlat_s5 i (by omega) h5
              · by_cases h6 : i.val < 945
                · exact finRangeSlice_sound hFlat_s6 i (by omega) h6
                · exact finRangeSlice_sound hFlat_s7 i (by omega) hi
  unfold flatAngPred at hpi
  simpa only [hfg] using hpi

end Durer.Champions.Tet2116LowAngle

end
