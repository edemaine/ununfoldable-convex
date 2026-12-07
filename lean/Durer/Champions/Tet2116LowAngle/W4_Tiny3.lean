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

private def W4_bay_5_U : List (Fin 531) := [409, 410, 411]
private def W4_bay_5_fb : List (Fin 531 × Fin 531) := [(409, 382), (410, 383), (411, 382), (411, 383)]
private def W4_bay_5_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W4_bay_5_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W4_bay_5_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 409 366)) (BitTree.node (some (mkVarP 409 411)) (BitTree.node (some (mkVarP 411 409)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 410 409)) (BitTree.node (some (mkVarD 411 409)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 409 410)) (BitTree.node (some (mkVarP 410 366)) (BitTree.node (some (mkVarP 411 410)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 410 411)) (BitTree.node (some (mkVarD 411 410)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W4_bay_5_varTree : BitTree (Option (SubVar capC)) := W4_bay_5_varTree_s0

private def W4_bay_5_varOf (vid : ℕ) : Option (SubVar capC) := W4_bay_5_varTree.getD vid none

private def W4_bay_5_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W4_bay_5_dbTree : CTree := W4_bay_5_ct0
private noncomputable def W4_bay_5_db (i : ℕ) : ℕ := W4_bay_5_dbTree.get i

private def W4_bay_5_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W4_bay_5_hints : List ℕ := W4_bay_5_hp0

private lemma W4_bay_5_hU : checkValidSubU capC W4_bay_5_U = true := by decide +kernel
private lemma W4_bay_5_hGuards : W4_bay_5_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W4_bay_5_U gs A0) = true := by decide +kernel
private lemma W4_bay_5_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W4_bay_5_U W4_bay_5_fb capSep2 W4_bay_5_guards W4_bay_5_childEdges W4_bay_5_varOf W4_bay_5_db 0 11 = true := by decide +kernel
private lemma W4_bay_5_hEmpty : clauseOf W4_bay_5_db (19 - 1) = [] := by decide +kernel
private lemma W4_bay_5_hReplay : checkR W4_bay_5_db 11 W4_bay_5_hints = true := by decide +kernel
private lemma W4_bay_5_hHlen : W4_bay_5_hints.length = 8 := by decide +kernel
private lemma W4_bay_5_hCov : checkSubgraphCovers capC capNbrs W4_bay_5_U W4_bay_5_fb edges_W4_bay_5 = true := by decide +kernel
theorem thm_W4_bay_5 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W4_bay_5 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W4_bay_5_U W4_bay_5_fb edges_W4_bay_5 (valOfSubForest capC W4_bay_5_varOf) W4_bay_5_db 11 19 (by decide) W4_bay_5_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W4_bay_5_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W4_bay_5_U W4_bay_5_fb capSep2 W4_bay_5_guards W4_bay_5_childEdges W4_bay_5_varOf W4_bay_5_db hGrad hNbrs hLeftF hKap hCoordKapBnd W4_bay_5_hU hSep2 W4_bay_5_hGuards hrim hnoA hnoExit hCh 11 0 W4_bay_5_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W4_bay_5_db W4_bay_5_hints 11 W4_bay_5_hReplay h0
    intro j hj; exact hUp j (by rw [W4_bay_5_hHlen]; omega)
  · exact W4_bay_5_hEmpty

end Durer.Champions.Tet2116LowAngle

end
