module

public import Durer.Champions.Tet220TwinPeak.CapGeomDef0a
public import Durer.Champions.Tet220TwinPeak.CapGeomDef0b
public import Durer.Champions.Tet220TwinPeak.CapGeomDef0c

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Finite3DCapBridge

theorem hCapGeomDef_0 :
    ∀ v : Fin cap0.n, 0 ≤ v.val → v.val < 9 →
      checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness v = true := by
  intro v h1 h2
  by_cases ha : v.val < 4
  · exact hCapGeomDef_0a v h1 ha
  by_cases hb : v.val < 6
  · exact hCapGeomDef_0b v (by omega) hb
  exact hCapGeomDef_0c v (by omega) h2

end Durer.Champions.Tet220TwinPeak

end
