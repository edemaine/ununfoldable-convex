module

public import Durer.Champions.Tet196SuperDome.CapGeomData

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Finite3DCapBridge

theorem hCapGeomDef_1 :
    ∀ v : Fin cap0.n, 9 ≤ v.val → v.val < 18 →
      checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness v = true := by
  have hc : ((List.finRange 51).filter fun v : Fin 51 => decide (9 ≤ v.val ∧ v.val < 18)).all
      (checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness) = true := by decide +kernel
  intro v h1 h2
  exact List.all_eq_true.mp hc v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨h1, h2⟩⟩)

end Durer.Champions.Tet196SuperDome

end
