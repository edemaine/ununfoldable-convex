module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.KapCert
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.L4_global.Meta
public import Durer.Champions.Tet2116LowAngle.L4_global.Clauses
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert0
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert1
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert2
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert3
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert4
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert5
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert6
public import Durer.Champions.Tet2116LowAngle.L4_global.OrigCert7
public import Durer.Champions.Tet2116LowAngle.L4_global.Replay0
public import Durer.Champions.Tet2116LowAngle.L3_sector_3.Thm
public import Durer.Champions.Tet2116LowAngle.L3_sector_4.Thm
public import Durer.Champions.Tet2116LowAngle.L3_sector_5.Thm
public import Durer.Champions.Tet2116LowAngle.Node_W1_PURE
public import Durer.Champions.Tet2116LowAngle.Node_W4_PURE
public import Durer.Champions.Tet2116LowAngle.W0_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W1_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W2_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W3_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W4_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W5_COMP.Thm

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle.L4_global

set_option maxRecDepth 4000

private lemma hU_all : ∀ v : Fin capC.n, capC.nRim ≤ v.val → v ∈ nodeU := by
  have hc : (List.finRange capC.n).all (fun v => decide (v.val < capC.nRim) || nodeU.any (· == v)) = true := by decide +kernel
  intro v hv
  have h := List.all_eq_true.mp hc v (List.mem_finRange v)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, hw, hwe⟩ := List.any_eq_true.mp (h.resolve_left (by omega))
  exact (beq_iff_eq.mp hwe) ▸ hw

theorem hCap_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets regTetFrame0 s) := by
  apply asymptotic_cap_hasNoNet_of_hier_lrat capAC regTetFrame0 capNbrs nodeU hU_all (valOfSubForest capC node_varOf) clauseDB nOrig nTotal (by decide)
  · intro par hrim hnoA hnoExit j hj
    dsimp only [nOrig] at hj
    have hCh : ∀ ce ∈ nodeChildEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [nodeChildEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Durer.Champions.Tet2116LowAngle.L3_sector_3.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.L3_sector_4.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.L3_sector_5.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W0_COMP.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W1_COMP.thm par hrim hnoA
      · exact thm_W1_PURE par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W2_COMP.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W3_COMP.thm par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W4_COMP.thm par hrim hnoA
      · exact thm_W4_PURE par hrim hnoA
      · exact Durer.Champions.Tet2116LowAngle.W5_COMP.thm par hrim hnoA
    by_cases hs0 : j < 714
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 714 0 hOrig_0 j (by omega) hs0
    by_cases hs1 : j < 814
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 714 hOrig_1 j (by omega) hs1
    by_cases hs2 : j < 914
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 814 hOrig_2 j (by omega) hs2
    by_cases hs3 : j < 1014
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 914 hOrig_3 j (by omega) hs3
    by_cases hs4 : j < 1114
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 1014 hOrig_4 j (by omega) hs4
    by_cases hs5 : j < 1214
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 1114 hOrig_5 j (by omega) hs5
    by_cases hs6 : j < 1314
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 100 1214 hOrig_6 j (by omega) hs6
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 28 1314 hOrig_7 j (by omega) (by omega)
  · intro ν h0
    dsimp only [nOrig] at h0
    have hR0 := replay_0 ν h0
    intro j hj; dsimp only [nTotal] at hj; exact hR0 j hj
  · exact hEmptyClause

end Durer.Champions.Tet2116LowAngle

end
