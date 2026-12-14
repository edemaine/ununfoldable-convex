module

public import Durer.AsymptoticCapBridge.PolygonalCapLift
public import Durer.Champions.Tet70Faces78.Weak.Data
public import Durer.Champions.Tet70Faces78.Weak.Clauses
public import Durer.Champions.Tet70Faces78.Weak.OrigCert
public import Durer.Champions.Tet70Faces78.Weak.Replay
public import Durer.Champions.Tet70Faces78.Weak.PathCert0
public import Durer.Champions.Tet70Faces78.Weak.PathCert1

public section

namespace Durer.Champions.Tet70Faces78.Weak

open Durer Durer.Interval Durer.Finite3DCapBridge Durer.AsymptoticCapBridge

theorem hAllPathCerts : ∀ cert ∈ weakCerts, checkWeakPathCert weakC weakPtsI weakDist3I cert = true := by
  intro cert hc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlen : weakCerts.length = 37 := by decide
  by_cases h0 : i < 20
  · have hm : weakCerts[i] ∈ (weakCerts.drop 0).take 20 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 0, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hPathCert_0 _ hm
  · have hm : weakCerts[i] ∈ (weakCerts.drop 20).take 17 := by
      rw [List.mem_iff_getElem]
      refine ⟨i - 20, by simp; omega, ?_⟩
      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
    exact List.all_eq_true.mp hPathCert_1 _ hm

theorem hWeak_noNet (pts : ℝ → Fin weakC.n → E3)
    (hcont : ∀ v : Fin weakC.n, ContinuousAt (fun s => pts s v) 0)
    (hpts0 : ∀ v : Fin weakC.n, Mem3 weakP (pts 0 v) (weakPtsI v))
    (hgeom : ∃ s_g > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_g → CapPolysPlanarConvex (pts s) weakPolys) :
    ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (capPolyFinsets (pts s) weakPolys) φ :=
  polygonal_weakCap_no_isNet_near_zero weakC pts hcont weakPtsI weakDist3I hpts0
    weakPolys weakOwner weakFlatEdges hWeakPolyComb hgeom
    hWeakBasic hWeakFDist weakNbrs hWeakNbrs weakVarOf weakCerts
    hAllPathCerts clauseDB nOrig nTotal (by decide) hOrig hReplay hEmptyClause

end Durer.Champions.Tet70Faces78.Weak

end
