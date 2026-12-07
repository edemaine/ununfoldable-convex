module

public import Durer.Champions.Tet196SuperDome.CapGeomData
public import Durer.Champions.Tet196SuperDome.CapGeomDef0
public import Durer.Champions.Tet196SuperDome.CapGeomDef1
public import Durer.Champions.Tet196SuperDome.CapGeomDef2
public import Durer.Champions.Tet196SuperDome.CapGeomDef3
public import Durer.Champions.Tet196SuperDome.CapGeomDef4
public import Durer.Champions.Tet196SuperDome.CapGeomDef5

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Finite3DCapBridge

instance : NeZero cap0.intEdges.length := ⟨by decide +kernel⟩

theorem hCapGeomCheck : checkCapGeomCert cap0 fan0 capGeomData capGeomWitness = true := by
  refine checkCapGeomCert_of_parts cap0 fan0 capGeomData capGeomWitness hCapGeomBasic ?_
  intro v
  have hv_lt : v.val < 51 := v.isLt
  by_cases hd0 : v.val < 9
  · exact hCapGeomDef_0 v (by omega) hd0
  by_cases hd1 : v.val < 18
  · exact hCapGeomDef_1 v (by omega) hd1
  by_cases hd2 : v.val < 27
  · exact hCapGeomDef_2 v (by omega) hd2
  by_cases hd3 : v.val < 36
  · exact hCapGeomDef_3 v (by omega) hd3
  by_cases hd4 : v.val < 45
  · exact hCapGeomDef_4 v (by omega) hd4
  by_cases hd5 : v.val < 51
  · exact hCapGeomDef_5 v (by omega) hd5
  omega

theorem hCapGeomSound : CapGeomSound cap0 fan0 pts0 capGeomData :=
  capGeomCert_sound cap0 fan0 hFD pts0 capGeomData capGeomWitness
    mem_piI hCapPtsMatch (capFacesDistinct_sound cap0 hfacesDistinct) hCapGeomCheck

end Durer.Champions.Tet196SuperDome

end
