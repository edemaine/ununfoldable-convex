module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.KapCert
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Meta
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Clauses
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.OrigCert0
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.OrigCert1
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay0
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay1
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay2
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay3
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay4
public import Durer.Champions.Tet2116LowAngle.W4_PLUS.Replay5
public import Durer.Champions.Tet2116LowAngle.Node_W4_P16_r1
public import Durer.Champions.Tet2116LowAngle.Node_W4_PURE
public import Durer.Champions.Tet2116LowAngle.W4_COMP.Thm
public import Durer.Champions.Tet2116LowAngle.W4_Tiny0
public import Durer.Champions.Tet2116LowAngle.W4_Tiny1
public import Durer.Champions.Tet2116LowAngle.W4_Tiny2
public import Durer.Champions.Tet2116LowAngle.W4_Tiny3

public section

namespace Durer.Champions.Tet2116LowAngle.W4_PLUS

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge Durer.Champions.Tet2116LowAngle

set_option maxRecDepth 4000

theorem thm : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W4_PLUS := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs nodeU nodeFb edges_W4_PLUS (valOfSubForest capC node_varOf) clauseDB nOrig nTotal (by decide) hCov
  · intro par hrim hnoA hnoExit j hj
    dsimp only [nOrig] at hj
    have hCh : ∀ ce ∈ nodeChildEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [nodeChildEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Durer.Champions.Tet2116LowAngle.W4_COMP.thm par hrim hnoA
      · exact thm_W4_P16_r1 par hrim hnoA
      · exact thm_W4_PURE par hrim hnoA
      · exact thm_W4_P_3 par hrim hnoA
      · exact thm_W4_P_5 par hrim hnoA
      · exact thm_W4_bay_0 par hrim hnoA
      · exact thm_W4_bay_10 par hrim hnoA
      · exact thm_W4_bay_5 par hrim hnoA
      · exact thm_W4_bay_6 par hrim hnoA
      · exact thm_W4_bt_5 par hrim hnoA
      · exact thm_W4_bt_6 par hrim hnoA
    by_cases hs0 : j < 1800
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 1800 0 hOrig_0 j (by omega) hs0
    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh 1642 1800 hOrig_1 j (by omega) (by omega)
  · intro ν h0
    dsimp only [nOrig] at h0
    have hR0 := replay_0 ν h0
    have hR1 := replay_1 ν hR0
    have hR2 := replay_2 ν hR1
    have hR3 := replay_3 ν hR2
    have hR4 := replay_4 ν hR3
    have hR5 := replay_5 ν hR4
    intro j hj; dsimp only [nTotal] at hj; exact hR5 j hj
  · exact hEmptyClause

end Durer.Champions.Tet2116LowAngle.W4_PLUS

end
