module

public import Durer.Champions.Tet220MaxFeature.CapGeomData

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Finite3DCapBridge

theorem hCapGeomDef_4 :
    ∀ v : Fin cap0.n, 36 ≤ v.val → v.val < 45 →
      checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness v = true := by
  have hc : ((List.finRange 57).filter fun v : Fin 57 => decide (36 ≤ v.val ∧ v.val < 45)).all
      (checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness) = true := by decide +kernel
  intro v h1 h2
  exact List.all_eq_true.mp hc v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨h1, h2⟩⟩)

end Durer.Champions.Tet220MaxFeature

end
