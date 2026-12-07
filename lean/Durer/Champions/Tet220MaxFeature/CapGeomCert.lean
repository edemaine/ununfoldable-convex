module

public import Durer.Champions.Tet220MaxFeature.CapGeomData
public import Durer.Champions.Tet220MaxFeature.CapGeomDef0
public import Durer.Champions.Tet220MaxFeature.CapGeomDef1
public import Durer.Champions.Tet220MaxFeature.CapGeomDef2
public import Durer.Champions.Tet220MaxFeature.CapGeomDef3
public import Durer.Champions.Tet220MaxFeature.CapGeomDef4
public import Durer.Champions.Tet220MaxFeature.CapGeomDef5
public import Durer.Champions.Tet220MaxFeature.CapGeomDef6

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Finite3DCapBridge

instance : NeZero cap0.intEdges.length := ⟨by decide +kernel⟩

theorem hCapGeomCheck : checkCapGeomCert cap0 fan0 capGeomData capGeomWitness = true := by
  refine checkCapGeomCert_of_parts cap0 fan0 capGeomData capGeomWitness hCapGeomBasic ?_
  intro v
  have hv_lt : v.val < 57 := v.isLt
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
  by_cases hd5 : v.val < 54
  · exact hCapGeomDef_5 v (by omega) hd5
  by_cases hd6 : v.val < 57
  · exact hCapGeomDef_6 v (by omega) hd6
  omega

theorem hCapGeomSound : CapGeomSound cap0 fan0 pts0 capGeomData :=
  capGeomCert_sound cap0 fan0 hFD pts0 capGeomData capGeomWitness
    mem_piI hCapPtsMatch (capFacesDistinct_sound cap0 hfacesDistinct) hCapGeomCheck

/-- Split `checkEdgeRefCert` into two independent kernel checks (base + global FP) so the kernel
clears its WHNF cache between them. -/
lemma checkEdgeRefCert_of_split {P : ℕ} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (S : EdgeRefSummary P C) (W : EdgeRefWitness P C)
    (M_g : Fin C.n → ℤ) (gw : GlobalFpWitness P C)
    (hS : S.M_glob_hi? = some M_g) (hW : W.glob? = some gw)
    (h1 : checkEdgeRefCert C FD G { S with M_glob_hi? := none } { W with glob? := none } = true)
    (h2 : checkGlobalFpWitness C G S gw M_g = true) :
    checkEdgeRefCert C FD G S W = true := by
  unfold checkEdgeRefCert at h1 ⊢
  dsimp only at h1 ⊢
  rw [hS, hW]
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  have hrest := h1.2
  cases hfan : runFanWalkI C G S.x S.p (G.dist3I S.p S.x, Ival.zero P) (rotateAfter (FD.cwFan S.x) S.p) W.fanCy with
  | none => rw [hfan] at hrest; simp at hrest
  | some fanPts =>
    rw [hfan] at hrest
    cases hbfs : runBfsStepsI C G W.bfsSteps ((List.replicate C.faces.length none).set S.fR.val
      (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
        (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR)))) with
    | none => rw [hbfs] at hrest; simp at hrest
    | some placed =>
      rw [hbfs] at hrest
      simp only [Bool.and_eq_true, Bool.and_true] at hrest ⊢
      exact ⟨hrest, h2⟩

end Durer.Champions.Tet220MaxFeature

end
