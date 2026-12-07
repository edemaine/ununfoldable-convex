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

private def W0_bay_1_U : List (Fin 531) := [49, 50, 51]
private def W0_bay_1_fb : List (Fin 531 × Fin 531) := [(49, 30), (50, 31), (51, 30), (51, 31)]
private def W0_bay_1_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W0_bay_1_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W0_bay_1_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 49 14)) (BitTree.node (some (mkVarP 49 51)) (BitTree.node (some (mkVarP 51 49)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 50 49)) (BitTree.node (some (mkVarD 51 49)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 49 50)) (BitTree.node (some (mkVarP 50 14)) (BitTree.node (some (mkVarP 51 50)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 50 51)) (BitTree.node (some (mkVarD 51 50)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W0_bay_1_varTree : BitTree (Option (SubVar capC)) := W0_bay_1_varTree_s0

private def W0_bay_1_varOf (vid : ℕ) : Option (SubVar capC) := W0_bay_1_varTree.getD vid none

private def W0_bay_1_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W0_bay_1_dbTree : CTree := W0_bay_1_ct0
private noncomputable def W0_bay_1_db (i : ℕ) : ℕ := W0_bay_1_dbTree.get i

private def W0_bay_1_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W0_bay_1_hints : List ℕ := W0_bay_1_hp0

private lemma W0_bay_1_hU : checkValidSubU capC W0_bay_1_U = true := by decide +kernel
private lemma W0_bay_1_hGuards : W0_bay_1_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W0_bay_1_U gs A0) = true := by decide +kernel
private lemma W0_bay_1_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W0_bay_1_U W0_bay_1_fb capSep2 W0_bay_1_guards W0_bay_1_childEdges W0_bay_1_varOf W0_bay_1_db 0 11 = true := by decide +kernel
private lemma W0_bay_1_hEmpty : clauseOf W0_bay_1_db (19 - 1) = [] := by decide +kernel
private lemma W0_bay_1_hReplay : checkR W0_bay_1_db 11 W0_bay_1_hints = true := by decide +kernel
private lemma W0_bay_1_hHlen : W0_bay_1_hints.length = 8 := by decide +kernel
private lemma W0_bay_1_hCov : checkSubgraphCovers capC capNbrs W0_bay_1_U W0_bay_1_fb edges_W0_bay_1 = true := by decide +kernel
theorem thm_W0_bay_1 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W0_bay_1 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W0_bay_1_U W0_bay_1_fb edges_W0_bay_1 (valOfSubForest capC W0_bay_1_varOf) W0_bay_1_db 11 19 (by decide) W0_bay_1_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W0_bay_1_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W0_bay_1_U W0_bay_1_fb capSep2 W0_bay_1_guards W0_bay_1_childEdges W0_bay_1_varOf W0_bay_1_db hGrad hNbrs hLeftF hKap hCoordKapBnd W0_bay_1_hU hSep2 W0_bay_1_hGuards hrim hnoA hnoExit hCh 11 0 W0_bay_1_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W0_bay_1_db W0_bay_1_hints 11 W0_bay_1_hReplay h0
    intro j hj; exact hUp j (by rw [W0_bay_1_hHlen]; omega)
  · exact W0_bay_1_hEmpty

private def W0_bay_3_U : List (Fin 531) := [55, 56, 57]
private def W0_bay_3_fb : List (Fin 531 × Fin 531) := [(55, 32), (56, 33), (57, 32), (57, 33)]
private def W0_bay_3_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W0_bay_3_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W0_bay_3_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 55 16)) (BitTree.node (some (mkVarP 55 57)) (BitTree.node (some (mkVarP 57 55)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 56 55)) (BitTree.node (some (mkVarD 57 55)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 55 56)) (BitTree.node (some (mkVarP 56 16)) (BitTree.node (some (mkVarP 57 56)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 56 57)) (BitTree.node (some (mkVarD 57 56)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W0_bay_3_varTree : BitTree (Option (SubVar capC)) := W0_bay_3_varTree_s0

private def W0_bay_3_varOf (vid : ℕ) : Option (SubVar capC) := W0_bay_3_varTree.getD vid none

private def W0_bay_3_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W0_bay_3_dbTree : CTree := W0_bay_3_ct0
private noncomputable def W0_bay_3_db (i : ℕ) : ℕ := W0_bay_3_dbTree.get i

private def W0_bay_3_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W0_bay_3_hints : List ℕ := W0_bay_3_hp0

private lemma W0_bay_3_hU : checkValidSubU capC W0_bay_3_U = true := by decide +kernel
private lemma W0_bay_3_hGuards : W0_bay_3_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W0_bay_3_U gs A0) = true := by decide +kernel
private lemma W0_bay_3_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W0_bay_3_U W0_bay_3_fb capSep2 W0_bay_3_guards W0_bay_3_childEdges W0_bay_3_varOf W0_bay_3_db 0 11 = true := by decide +kernel
private lemma W0_bay_3_hEmpty : clauseOf W0_bay_3_db (19 - 1) = [] := by decide +kernel
private lemma W0_bay_3_hReplay : checkR W0_bay_3_db 11 W0_bay_3_hints = true := by decide +kernel
private lemma W0_bay_3_hHlen : W0_bay_3_hints.length = 8 := by decide +kernel
private lemma W0_bay_3_hCov : checkSubgraphCovers capC capNbrs W0_bay_3_U W0_bay_3_fb edges_W0_bay_3 = true := by decide +kernel
theorem thm_W0_bay_3 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W0_bay_3 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W0_bay_3_U W0_bay_3_fb edges_W0_bay_3 (valOfSubForest capC W0_bay_3_varOf) W0_bay_3_db 11 19 (by decide) W0_bay_3_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W0_bay_3_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W0_bay_3_U W0_bay_3_fb capSep2 W0_bay_3_guards W0_bay_3_childEdges W0_bay_3_varOf W0_bay_3_db hGrad hNbrs hLeftF hKap hCoordKapBnd W0_bay_3_hU hSep2 W0_bay_3_hGuards hrim hnoA hnoExit hCh 11 0 W0_bay_3_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W0_bay_3_db W0_bay_3_hints 11 W0_bay_3_hReplay h0
    intro j hj; exact hUp j (by rw [W0_bay_3_hHlen]; omega)
  · exact W0_bay_3_hEmpty

private def W0_bay_4_U : List (Fin 531) := [58, 59, 60]
private def W0_bay_4_fb : List (Fin 531 × Fin 531) := [(58, 33), (59, 34), (60, 33), (60, 34)]
private def W0_bay_4_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W0_bay_4_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W0_bay_4_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 58 17)) (BitTree.node (some (mkVarP 58 60)) (BitTree.node (some (mkVarP 60 58)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 59 58)) (BitTree.node (some (mkVarD 60 58)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 58 59)) (BitTree.node (some (mkVarP 59 17)) (BitTree.node (some (mkVarP 60 59)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 59 60)) (BitTree.node (some (mkVarD 60 59)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W0_bay_4_varTree : BitTree (Option (SubVar capC)) := W0_bay_4_varTree_s0

private def W0_bay_4_varOf (vid : ℕ) : Option (SubVar capC) := W0_bay_4_varTree.getD vid none

private def W0_bay_4_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W0_bay_4_dbTree : CTree := W0_bay_4_ct0
private noncomputable def W0_bay_4_db (i : ℕ) : ℕ := W0_bay_4_dbTree.get i

private def W0_bay_4_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W0_bay_4_hints : List ℕ := W0_bay_4_hp0

private lemma W0_bay_4_hU : checkValidSubU capC W0_bay_4_U = true := by decide +kernel
private lemma W0_bay_4_hGuards : W0_bay_4_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W0_bay_4_U gs A0) = true := by decide +kernel
private lemma W0_bay_4_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W0_bay_4_U W0_bay_4_fb capSep2 W0_bay_4_guards W0_bay_4_childEdges W0_bay_4_varOf W0_bay_4_db 0 11 = true := by decide +kernel
private lemma W0_bay_4_hEmpty : clauseOf W0_bay_4_db (19 - 1) = [] := by decide +kernel
private lemma W0_bay_4_hReplay : checkR W0_bay_4_db 11 W0_bay_4_hints = true := by decide +kernel
private lemma W0_bay_4_hHlen : W0_bay_4_hints.length = 8 := by decide +kernel
private lemma W0_bay_4_hCov : checkSubgraphCovers capC capNbrs W0_bay_4_U W0_bay_4_fb edges_W0_bay_4 = true := by decide +kernel
theorem thm_W0_bay_4 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W0_bay_4 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W0_bay_4_U W0_bay_4_fb edges_W0_bay_4 (valOfSubForest capC W0_bay_4_varOf) W0_bay_4_db 11 19 (by decide) W0_bay_4_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W0_bay_4_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W0_bay_4_U W0_bay_4_fb capSep2 W0_bay_4_guards W0_bay_4_childEdges W0_bay_4_varOf W0_bay_4_db hGrad hNbrs hLeftF hKap hCoordKapBnd W0_bay_4_hU hSep2 W0_bay_4_hGuards hrim hnoA hnoExit hCh 11 0 W0_bay_4_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W0_bay_4_db W0_bay_4_hints 11 W0_bay_4_hReplay h0
    intro j hj; exact hUp j (by rw [W0_bay_4_hHlen]; omega)
  · exact W0_bay_4_hEmpty

end Durer.Champions.Tet2116LowAngle

end
