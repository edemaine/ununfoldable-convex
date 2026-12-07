module

public import Durer.AsymptoticCapBridge
public import Durer.AsymptoticCapBridge.FastCap
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private def kapVertPred (z : Fin 531) : Bool :=
  if z.val < capC.nRim then true
  else
    let D := capKapDen z
    let kz := capKapR z
    let terms := (capNbrs z).map fun w => det2Raw0 (capGradR (capLeftF w z)) (capGradR (capLeftF z w))
    let divOk := terms.all fun t => decide (0 < t.2 ∧ D % t.2 = 0)
    let sumNum : ℤ := (terms.map fun t => t.1 * Int.ofNat (D / t.2)).sum
    decide (0 < D ∧ 0 < kz.2) && divOk &&
      decide (2 * kz.1 * Int.ofNat D = sumNum * Int.ofNat kz.2)

private lemma hKap_0_3 : finRangeSlice 531 0 3 kapVertPred = true := by decide +kernel
private lemma hKap_3 : finRangeSlice 531 3 4 kapVertPred = true := by decide +kernel
private lemma hKap_4 : finRangeSlice 531 4 5 kapVertPred = true := by decide +kernel
private lemma hKap_5 : finRangeSlice 531 5 6 kapVertPred = true := by decide +kernel
private lemma hKap_6_180 : finRangeSlice 531 6 180 kapVertPred = true := by decide +kernel
private lemma hKap_180_360 : finRangeSlice 531 180 360 kapVertPred = true := by decide +kernel
private lemma hKap_360_end : finRangeSlice 531 360 531 kapVertPred = true := by decide +kernel

lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by
  unfold checkKappasRaw
  refine finRangeAll_of_slices fun z => ?_
  change kapVertPred z = true
  have hz := z.isLt
  by_cases h0 : z.val < 3
  · exact finRangeSlice_sound hKap_0_3 z (Nat.zero_le _) h0
  · by_cases h1 : z.val < 4
    · exact finRangeSlice_sound hKap_3 z (by omega) h1
    · by_cases h2 : z.val < 5
      · exact finRangeSlice_sound hKap_4 z (by omega) h2
      · by_cases h3 : z.val < 6
        · exact finRangeSlice_sound hKap_5 z (by omega) h3
        · by_cases h4 : z.val < 180
          · exact finRangeSlice_sound hKap_6_180 z (by omega) h4
          · by_cases h5 : z.val < 360
            · exact finRangeSlice_sound hKap_180_360 z (by omega) h5
            · exact finRangeSlice_sound hKap_360_end z (by omega) hz

lemma hCoordKapBnd : checkCoordKapFloor capPScale capKapScale capC capPR capKapR capPx capPy capKap = true := by decide +kernel

end Durer.Champions.Tet2116LowAngle

end
