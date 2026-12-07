module

public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Bot.Data
public import Durer.Champions.Lens87ZeroDeg3.Bot.GeomCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.EmbedCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Vars
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Clauses
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.OrigCert0
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.OrigCert1
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.OrigCert2
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay0
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay1
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay2
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay3
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay4
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay5
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay6
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay7
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay8
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay9
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay10
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay11
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay12
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay13
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay14
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay15
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay16
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.Replay17

public section

namespace Durer.Champions.Lens87ZeroDeg3.Bot.AB

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge
open Durer.Champions.Lens87ZeroDeg3.Bot (capC capPR capZR capGradR capKapR capKapDen capNbrs capLeftF capAC hDen hDist hPos hFDist hShared hOpp hGrad hNbrs hLeftF hKap embK1 embK2)

lemma hRimTriple : IsRimTriple capAC.C r1 r2 r3 := by
  exact ⟨rfl, by decide, by decide, by decide,
    fun h => by have := congrArg Fin.val h; simp [r1, r2] at this,
    fun h => by have := congrArg Fin.val h; simp [r1, r3] at this,
    fun h => by have := congrArg Fin.val h; simp [r2, r3] at this⟩

theorem hCaseNoNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ (φ : Finset E3 → E3 → E2), IsDevelopment (capAC.capFaceFinsets verticalNeg s) φ →
        ¬ Overlaps (capAC.capFaceFinsets verticalNeg s) φ →
        ∀ (Fstar : Finset capAC.C.EdgeIdx) (P_bridge : List capAC.C.EdgeIdx) (par : Fin capAC.C.n → Fin capAC.C.n),
          IsTwoPieceForest capAC.C r1 r2 r3 par →
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par r1 r2 →
          Fstar.card ≤ capAC.C.faces.length →
          (∀ k ∈ Fstar, Hinged φ (capAC.C.faceFinset (capAC.pts verticalNeg s) (capAC.C.face1 k))
                                 (capAC.C.faceFinset (capAC.pts verticalNeg s) (capAC.C.face2 k))) →
          (∀ k : capAC.C.EdgeIdx,
            k ∉ Fstar ↔ par capAC.C.intEdges[k].1 = capAC.C.intEdges[k].2 ∨ par capAC.C.intEdges[k].2 = capAC.C.intEdges[k].1) →
          (∀ k : capAC.C.EdgeIdx, k ∉ P_bridge → capAC.C.dualGraph.Reachable Fstar (capAC.C.face1 k) (capAC.C.face2 k)) →
          (∀ k ∈ P_bridge,
            ∃ x : Fin capAC.C.n, x ≠ r1 ∧ x ≠ r3 ∧
              (capAC.C.intEdges[k] = (x, par x) ∨ capAC.C.intEdges[k] = (par x, x)) ∧
              FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par x r2) → False := by
  apply twoPiece_no_nonoverlapping_of_chunked_lrat capAC verticalNeg r1 r2 r3 hRimTriple
    (valOfAsymForest2 capC r1 r3 caseFanSpecs caseVarOf) clauseDB nOrig nTotal (by decide)
  · intro par h2p hr1 hnoA hnoB j hj
    have hnOrig : nOrig = 5270 := rfl
    have hsc_pos : 0 < caseEdgeScale := by decide
    have hSubEntry : ∀ edges ∈ caseSubCaps, ∃ e ∈ edges, par e.1 = e.2 := by
      intro edges hedges
      simp only [caseSubCaps, List.mem_cons, List.not_mem_nil, or_false] at hedges
      rcases hedges with rfl | rfl
      · exact exists_mem_subCapEntryEdges_of_2p embK1 Durer.Champions.Lens87ZeroDeg3.Bot.K1.hSubWit hRimTriple h2p hnoA hnoB
      · exact exists_mem_subCapEntryEdges_of_2p embK2 Durer.Champions.Lens87ZeroDeg3.Bot.K2.hSubWit hRimTriple h2p hnoA hnoB
    have hnoB_pa : ¬ ∃ spec : capAC.VertexFanSpec,
        par spec.v ∉ spec.arc ∧
        (¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧
          FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par u r2) ∧
        spec.HasOverlapCone (parRim capAC.C par) :=
      fun ⟨spec, hpa, hfa, hc⟩ => hnoB ⟨spec, Or.inl ⟨hpa, hfa⟩, hc⟩
    have hchunk := checkOrigRange2_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)
      (C := capC) (PR := capPR) (ZR := capZR)
      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      r1 r2 r3 hRimTriple capGradR capNbrs capLeftF capKapR capKapDen caseFanSpecs caseVarOf caseEdgeWLo
      caseSubCaps clauseDB hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs h2p hr1 hSubEntry hnoA hnoB_pa
    by_cases h0 : j < 2400
    · exact hchunk 2400 0 hOrigChunk_0 j (by omega) h0
    by_cases h1 : j < 4670
    · exact hchunk 2270 2400 hOrigChunk_1 j (by omega) h1
    · exact hchunk 600 4670 hOrigChunk_2 j (by omega) (by omega)
  · intro ν h0
    have hr0 := hReplay_0 ν h0
    have hr1 := hReplay_1 ν hr0
    have hr2 := hReplay_2 ν hr1
    have hr3 := hReplay_3 ν hr2
    have hr4 := hReplay_4 ν hr3
    have hr5 := hReplay_5 ν hr4
    have hr6 := hReplay_6 ν hr5
    have hr7 := hReplay_7 ν hr6
    have hr8 := hReplay_8 ν hr7
    have hr9 := hReplay_9 ν hr8
    have hr10 := hReplay_10 ν hr9
    have hr11 := hReplay_11 ν hr10
    have hr12 := hReplay_12 ν hr11
    have hr13 := hReplay_13 ν hr12
    have hr14 := hReplay_14 ν hr13
    have hr15 := hReplay_15 ν hr14
    have hr16 := hReplay_16 ν hr15
    have hr17 := hReplay_17 ν hr16
    exact hr17
  · exact hEmptyClause

end Durer.Champions.Lens87ZeroDeg3.Bot.AB

end
