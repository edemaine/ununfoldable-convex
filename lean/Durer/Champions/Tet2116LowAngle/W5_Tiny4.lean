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

private def W5_bay_1_U : List (Fin 531) := [483, 484, 485]
private def W5_bay_1_fb : List (Fin 531 × Fin 531) := [(483, 464), (484, 465), (485, 464), (485, 465)]
private def W5_bay_1_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_1_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_1_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 483 448)) (BitTree.node (some (mkVarP 483 485)) (BitTree.node (some (mkVarP 485 483)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 484 483)) (BitTree.node (some (mkVarD 485 483)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 483 484)) (BitTree.node (some (mkVarP 484 448)) (BitTree.node (some (mkVarP 485 484)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 484 485)) (BitTree.node (some (mkVarD 485 484)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_1_varTree : BitTree (Option (SubVar capC)) := W5_bay_1_varTree_s0

private def W5_bay_1_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_1_varTree.getD vid none

private def W5_bay_1_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_1_dbTree : CTree := W5_bay_1_ct0
private noncomputable def W5_bay_1_db (i : ℕ) : ℕ := W5_bay_1_dbTree.get i

private def W5_bay_1_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_1_hints : List ℕ := W5_bay_1_hp0

private lemma W5_bay_1_hU : checkValidSubU capC W5_bay_1_U = true := by decide +kernel
private lemma W5_bay_1_hGuards : W5_bay_1_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_1_U gs A0) = true := by decide +kernel
private lemma W5_bay_1_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_1_U W5_bay_1_fb capSep2 W5_bay_1_guards W5_bay_1_childEdges W5_bay_1_varOf W5_bay_1_db 0 11 = true := by decide +kernel
private lemma W5_bay_1_hEmpty : clauseOf W5_bay_1_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_1_hReplay : checkR W5_bay_1_db 11 W5_bay_1_hints = true := by decide +kernel
private lemma W5_bay_1_hHlen : W5_bay_1_hints.length = 8 := by decide +kernel
private lemma W5_bay_1_hCov : checkSubgraphCovers capC capNbrs W5_bay_1_U W5_bay_1_fb edges_W5_bay_1 = true := by decide +kernel
theorem thm_W5_bay_1 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_1 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_1_U W5_bay_1_fb edges_W5_bay_1 (valOfSubForest capC W5_bay_1_varOf) W5_bay_1_db 11 19 (by decide) W5_bay_1_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_1_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_1_U W5_bay_1_fb capSep2 W5_bay_1_guards W5_bay_1_childEdges W5_bay_1_varOf W5_bay_1_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_1_hU hSep2 W5_bay_1_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_1_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_1_db W5_bay_1_hints 11 W5_bay_1_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_1_hHlen]; omega)
  · exact W5_bay_1_hEmpty

private def W5_bay_14_U : List (Fin 531) := [522, 523, 524]
private def W5_bay_14_fb : List (Fin 531 × Fin 531) := [(522, 477), (523, 478), (524, 477), (524, 478)]
private def W5_bay_14_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_14_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_14_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 522 461)) (BitTree.node (some (mkVarP 522 524)) (BitTree.node (some (mkVarP 524 522)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 523 522)) (BitTree.node (some (mkVarD 524 522)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 522 523)) (BitTree.node (some (mkVarP 523 461)) (BitTree.node (some (mkVarP 524 523)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 523 524)) (BitTree.node (some (mkVarD 524 523)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_14_varTree : BitTree (Option (SubVar capC)) := W5_bay_14_varTree_s0

private def W5_bay_14_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_14_varTree.getD vid none

private def W5_bay_14_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_14_dbTree : CTree := W5_bay_14_ct0
private noncomputable def W5_bay_14_db (i : ℕ) : ℕ := W5_bay_14_dbTree.get i

private def W5_bay_14_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_14_hints : List ℕ := W5_bay_14_hp0

private lemma W5_bay_14_hU : checkValidSubU capC W5_bay_14_U = true := by decide +kernel
private lemma W5_bay_14_hGuards : W5_bay_14_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_14_U gs A0) = true := by decide +kernel
private lemma W5_bay_14_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_14_U W5_bay_14_fb capSep2 W5_bay_14_guards W5_bay_14_childEdges W5_bay_14_varOf W5_bay_14_db 0 11 = true := by decide +kernel
private lemma W5_bay_14_hEmpty : clauseOf W5_bay_14_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_14_hReplay : checkR W5_bay_14_db 11 W5_bay_14_hints = true := by decide +kernel
private lemma W5_bay_14_hHlen : W5_bay_14_hints.length = 8 := by decide +kernel
private lemma W5_bay_14_hCov : checkSubgraphCovers capC capNbrs W5_bay_14_U W5_bay_14_fb edges_W5_bay_14 = true := by decide +kernel
theorem thm_W5_bay_14 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_14 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_14_U W5_bay_14_fb edges_W5_bay_14 (valOfSubForest capC W5_bay_14_varOf) W5_bay_14_db 11 19 (by decide) W5_bay_14_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_14_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_14_U W5_bay_14_fb capSep2 W5_bay_14_guards W5_bay_14_childEdges W5_bay_14_varOf W5_bay_14_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_14_hU hSep2 W5_bay_14_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_14_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_14_db W5_bay_14_hints 11 W5_bay_14_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_14_hHlen]; omega)
  · exact W5_bay_14_hEmpty

private def W5_bay_2_U : List (Fin 531) := [486, 487, 488]
private def W5_bay_2_fb : List (Fin 531 × Fin 531) := [(486, 465), (487, 466), (488, 465), (488, 466)]
private def W5_bay_2_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_2_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_2_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 486 449)) (BitTree.node (some (mkVarP 486 488)) (BitTree.node (some (mkVarP 488 486)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 487 486)) (BitTree.node (some (mkVarD 488 486)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 486 487)) (BitTree.node (some (mkVarP 487 449)) (BitTree.node (some (mkVarP 488 487)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 487 488)) (BitTree.node (some (mkVarD 488 487)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_2_varTree : BitTree (Option (SubVar capC)) := W5_bay_2_varTree_s0

private def W5_bay_2_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_2_varTree.getD vid none

private def W5_bay_2_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_2_dbTree : CTree := W5_bay_2_ct0
private noncomputable def W5_bay_2_db (i : ℕ) : ℕ := W5_bay_2_dbTree.get i

private def W5_bay_2_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_2_hints : List ℕ := W5_bay_2_hp0

private lemma W5_bay_2_hU : checkValidSubU capC W5_bay_2_U = true := by decide +kernel
private lemma W5_bay_2_hGuards : W5_bay_2_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_2_U gs A0) = true := by decide +kernel
private lemma W5_bay_2_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_2_U W5_bay_2_fb capSep2 W5_bay_2_guards W5_bay_2_childEdges W5_bay_2_varOf W5_bay_2_db 0 11 = true := by decide +kernel
private lemma W5_bay_2_hEmpty : clauseOf W5_bay_2_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_2_hReplay : checkR W5_bay_2_db 11 W5_bay_2_hints = true := by decide +kernel
private lemma W5_bay_2_hHlen : W5_bay_2_hints.length = 8 := by decide +kernel
private lemma W5_bay_2_hCov : checkSubgraphCovers capC capNbrs W5_bay_2_U W5_bay_2_fb edges_W5_bay_2 = true := by decide +kernel
theorem thm_W5_bay_2 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_2 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_2_U W5_bay_2_fb edges_W5_bay_2 (valOfSubForest capC W5_bay_2_varOf) W5_bay_2_db 11 19 (by decide) W5_bay_2_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_2_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_2_U W5_bay_2_fb capSep2 W5_bay_2_guards W5_bay_2_childEdges W5_bay_2_varOf W5_bay_2_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_2_hU hSep2 W5_bay_2_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_2_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_2_db W5_bay_2_hints 11 W5_bay_2_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_2_hHlen]; omega)
  · exact W5_bay_2_hEmpty

end Durer.Champions.Tet2116LowAngle

end
