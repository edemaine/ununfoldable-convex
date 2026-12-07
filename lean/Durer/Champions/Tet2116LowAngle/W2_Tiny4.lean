module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.KapCert
public import Durer.Champions.Tet2116LowAngle.EdgeDefs

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private def W2_bay_4_U : List (Fin 531) := [232, 233, 234]
private def W2_bay_4_fb : List (Fin 531 × Fin 531) := [(232, 207), (233, 208), (234, 207), (234, 208)]
private def W2_bay_4_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W2_bay_4_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W2_bay_4_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 232 191)) (BitTree.node (some (mkVarP 232 234)) (BitTree.node (some (mkVarP 234 232)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 233 232)) (BitTree.node (some (mkVarD 234 232)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 232 233)) (BitTree.node (some (mkVarP 233 191)) (BitTree.node (some (mkVarP 234 233)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 233 234)) (BitTree.node (some (mkVarD 234 233)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W2_bay_4_varTree : BitTree (Option (SubVar capC)) := W2_bay_4_varTree_s0

private def W2_bay_4_varOf (vid : ℕ) : Option (SubVar capC) := W2_bay_4_varTree.getD vid none

private def W2_bay_4_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W2_bay_4_dbTree : CTree := W2_bay_4_ct0
private noncomputable def W2_bay_4_db (i : ℕ) : ℕ := W2_bay_4_dbTree.get i

private def W2_bay_4_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W2_bay_4_hints : List ℕ := W2_bay_4_hp0

private lemma W2_bay_4_hU : checkValidSubU capC W2_bay_4_U = true := by decide +kernel
private lemma W2_bay_4_hGuards : W2_bay_4_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W2_bay_4_U gs A0) = true := by decide +kernel
private lemma W2_bay_4_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W2_bay_4_U W2_bay_4_fb capSep2 W2_bay_4_guards W2_bay_4_childEdges W2_bay_4_varOf W2_bay_4_db 0 11 = true := by decide +kernel
private lemma W2_bay_4_hEmpty : clauseOf W2_bay_4_db (19 - 1) = [] := by decide +kernel
private lemma W2_bay_4_hReplay : checkR W2_bay_4_db 11 W2_bay_4_hints = true := by decide +kernel
private lemma W2_bay_4_hHlen : W2_bay_4_hints.length = 8 := by decide +kernel
private lemma W2_bay_4_hCov : checkSubgraphCovers capC capNbrs W2_bay_4_U W2_bay_4_fb edges_W2_bay_4 = true := by decide +kernel
theorem thm_W2_bay_4 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W2_bay_4 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W2_bay_4_U W2_bay_4_fb edges_W2_bay_4 (valOfSubForest capC W2_bay_4_varOf) W2_bay_4_db 11 19 (by decide) W2_bay_4_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W2_bay_4_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W2_bay_4_U W2_bay_4_fb capSep2 W2_bay_4_guards W2_bay_4_childEdges W2_bay_4_varOf W2_bay_4_db hGrad hNbrs hLeftF hKap hCoordKapBnd W2_bay_4_hU hSep2 W2_bay_4_hGuards hrim hnoA hnoExit hCh 11 0 W2_bay_4_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W2_bay_4_db W2_bay_4_hints 11 W2_bay_4_hReplay h0
    intro j hj; exact hUp j (by rw [W2_bay_4_hHlen]; omega)
  · exact W2_bay_4_hEmpty

end Durer.Champions.Tet2116LowAngle

end
