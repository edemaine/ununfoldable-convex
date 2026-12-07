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

private def W5_bay_0_U : List (Fin 531) := [480, 481, 482]
private def W5_bay_0_fb : List (Fin 531 × Fin 531) := [(480, 5), (481, 464), (482, 5), (482, 464)]
private def W5_bay_0_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_0_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_0_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 480 447)) (BitTree.node (some (mkVarP 480 482)) (BitTree.node (some (mkVarP 482 480)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 481 480)) (BitTree.node (some (mkVarD 482 480)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 480 481)) (BitTree.node (some (mkVarP 481 447)) (BitTree.node (some (mkVarP 482 481)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 481 482)) (BitTree.node (some (mkVarD 482 481)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_0_varTree : BitTree (Option (SubVar capC)) := W5_bay_0_varTree_s0

private def W5_bay_0_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_0_varTree.getD vid none

private def W5_bay_0_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_0_dbTree : CTree := W5_bay_0_ct0
private noncomputable def W5_bay_0_db (i : ℕ) : ℕ := W5_bay_0_dbTree.get i

private def W5_bay_0_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_0_hints : List ℕ := W5_bay_0_hp0

private lemma W5_bay_0_hU : checkValidSubU capC W5_bay_0_U = true := by decide +kernel
private lemma W5_bay_0_hGuards : W5_bay_0_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_0_U gs A0) = true := by decide +kernel
private lemma W5_bay_0_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_0_U W5_bay_0_fb capSep2 W5_bay_0_guards W5_bay_0_childEdges W5_bay_0_varOf W5_bay_0_db 0 11 = true := by decide +kernel
private lemma W5_bay_0_hEmpty : clauseOf W5_bay_0_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_0_hReplay : checkR W5_bay_0_db 11 W5_bay_0_hints = true := by decide +kernel
private lemma W5_bay_0_hHlen : W5_bay_0_hints.length = 8 := by decide +kernel
private lemma W5_bay_0_hCov : checkSubgraphCovers capC capNbrs W5_bay_0_U W5_bay_0_fb edges_W5_bay_0 = true := by decide +kernel
theorem thm_W5_bay_0 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_0 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_0_U W5_bay_0_fb edges_W5_bay_0 (valOfSubForest capC W5_bay_0_varOf) W5_bay_0_db 11 19 (by decide) W5_bay_0_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_0_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_0_U W5_bay_0_fb capSep2 W5_bay_0_guards W5_bay_0_childEdges W5_bay_0_varOf W5_bay_0_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_0_hU hSep2 W5_bay_0_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_0_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_0_db W5_bay_0_hints 11 W5_bay_0_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_0_hHlen]; omega)
  · exact W5_bay_0_hEmpty

private def W5_bt_0_U : List (Fin 531) := [447, 480, 481, 482]
private def W5_bt_0_fb : List (Fin 531 × Fin 531) := [(447, 5), (447, 464), (480, 5), (481, 464), (482, 5), (482, 464)]
private def W5_bt_0_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_0_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_0_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 480 447)) (BitTree.node (some (mkVarP 480 482)) (BitTree.node (some (mkVarP 482 480)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 481 480)) (BitTree.node (some (mkVarD 482 480)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 480 481)) (BitTree.node (some (mkVarP 481 447)) (BitTree.node (some (mkVarP 482 481)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 481 482)) (BitTree.node (some (mkVarD 482 481)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_0_varTree : BitTree (Option (SubVar capC)) := W5_bt_0_varTree_s0

private def W5_bt_0_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_0_varTree.getD vid none

private def W5_bt_0_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_0_dbTree : CTree := W5_bt_0_ct0
private noncomputable def W5_bt_0_db (i : ℕ) : ℕ := W5_bt_0_dbTree.get i

private def W5_bt_0_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_0_hints : List ℕ := W5_bt_0_hp0

private lemma W5_bt_0_hU : checkValidSubU capC W5_bt_0_U = true := by decide +kernel
private lemma W5_bt_0_hGuards : W5_bt_0_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_0_U gs A0) = true := by decide +kernel
private lemma W5_bt_0_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_0_U W5_bt_0_fb capSep2 W5_bt_0_guards W5_bt_0_childEdges W5_bt_0_varOf W5_bt_0_db 0 11 = true := by decide +kernel
private lemma W5_bt_0_hEmpty : clauseOf W5_bt_0_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_0_hReplay : checkR W5_bt_0_db 11 W5_bt_0_hints = true := by decide +kernel
private lemma W5_bt_0_hHlen : W5_bt_0_hints.length = 8 := by decide +kernel
private lemma W5_bt_0_hCov : checkSubgraphCovers capC capNbrs W5_bt_0_U W5_bt_0_fb edges_W5_bt_0 = true := by decide +kernel
theorem thm_W5_bt_0 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_0 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_0_U W5_bt_0_fb edges_W5_bt_0 (valOfSubForest capC W5_bt_0_varOf) W5_bt_0_db 11 19 (by decide) W5_bt_0_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_0_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_0_U W5_bt_0_fb capSep2 W5_bt_0_guards W5_bt_0_childEdges W5_bt_0_varOf W5_bt_0_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_0_hU hSep2 W5_bt_0_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_0_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_0_db W5_bt_0_hints 11 W5_bt_0_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_0_hHlen]; omega)
  · exact W5_bt_0_hEmpty

private def W5_bt_1_U : List (Fin 531) := [448, 483, 484, 485]
private def W5_bt_1_fb : List (Fin 531 × Fin 531) := [(448, 464), (448, 465), (483, 464), (484, 465), (485, 464), (485, 465)]
private def W5_bt_1_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_1_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_1_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 483 448)) (BitTree.node (some (mkVarP 483 485)) (BitTree.node (some (mkVarP 485 483)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 484 483)) (BitTree.node (some (mkVarD 485 483)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 483 484)) (BitTree.node (some (mkVarP 484 448)) (BitTree.node (some (mkVarP 485 484)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 484 485)) (BitTree.node (some (mkVarD 485 484)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_1_varTree : BitTree (Option (SubVar capC)) := W5_bt_1_varTree_s0

private def W5_bt_1_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_1_varTree.getD vid none

private def W5_bt_1_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_1_dbTree : CTree := W5_bt_1_ct0
private noncomputable def W5_bt_1_db (i : ℕ) : ℕ := W5_bt_1_dbTree.get i

private def W5_bt_1_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_1_hints : List ℕ := W5_bt_1_hp0

private lemma W5_bt_1_hU : checkValidSubU capC W5_bt_1_U = true := by decide +kernel
private lemma W5_bt_1_hGuards : W5_bt_1_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_1_U gs A0) = true := by decide +kernel
private lemma W5_bt_1_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_1_U W5_bt_1_fb capSep2 W5_bt_1_guards W5_bt_1_childEdges W5_bt_1_varOf W5_bt_1_db 0 11 = true := by decide +kernel
private lemma W5_bt_1_hEmpty : clauseOf W5_bt_1_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_1_hReplay : checkR W5_bt_1_db 11 W5_bt_1_hints = true := by decide +kernel
private lemma W5_bt_1_hHlen : W5_bt_1_hints.length = 8 := by decide +kernel
private lemma W5_bt_1_hCov : checkSubgraphCovers capC capNbrs W5_bt_1_U W5_bt_1_fb edges_W5_bt_1 = true := by decide +kernel
theorem thm_W5_bt_1 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_1 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_1_U W5_bt_1_fb edges_W5_bt_1 (valOfSubForest capC W5_bt_1_varOf) W5_bt_1_db 11 19 (by decide) W5_bt_1_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_1_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_1_U W5_bt_1_fb capSep2 W5_bt_1_guards W5_bt_1_childEdges W5_bt_1_varOf W5_bt_1_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_1_hU hSep2 W5_bt_1_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_1_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_1_db W5_bt_1_hints 11 W5_bt_1_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_1_hHlen]; omega)
  · exact W5_bt_1_hEmpty

private def W5_I0_L2_U : List (Fin 531) := [447, 448, 464, 480, 481, 482, 483, 484, 485]
private def W5_I0_L2_fb : List (Fin 531 × Fin 531) := [(447, 5), (448, 465), (464, 5), (464, 465), (480, 5), (482, 5), (484, 465), (485, 465)]
private def W5_I0_L2_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_I0_L2_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W5_bay_0, edges_W5_bt_0, edges_W5_bt_1]

private def W5_I0_L2_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 447 464)) (BitTree.node (some (mkVarP 447 481)) (BitTree.node (some (mkVarP 464 448)) (BitTree.node (some (mkVarP 485 464)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 464 485)) (BitTree.node (some (mkVarD 482 464)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 464 358)) (BitTree.node (some (mkVarP 464 482)) (BitTree.node (some (mkVarD 464 447)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 482 464)) (BitTree.node (some (mkVarD 485 464)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 447 480)) (BitTree.node (some (mkVarP 448 464)) (BitTree.node (some (mkVarP 464 481)) (BitTree.node (some (mkVarD 448 464)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 481 464)) (BitTree.node (some (mkVarD 483 464)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 464 447)) (BitTree.node (some (mkVarP 464 483)) (BitTree.node (some (mkVarD 481 464)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 483 464)) BitTree.empty BitTree.empty))))
private def W5_I0_L2_varTree : BitTree (Option (SubVar capC)) := W5_I0_L2_varTree_s0

private def W5_I0_L2_varOf (vid : ℕ) : Option (SubVar capC) := W5_I0_L2_varTree.getD vid none

private def W5_I0_L2_ct0 : CTree := (CTree.split 24 (CTree.split 12 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 2097161) (CTree.split 2 (CTree.leaf 2228237) (CTree.leaf 2359321))) (CTree.split 4 (CTree.leaf 2490395) (CTree.split 5 (CTree.leaf 2621469) (CTree.leaf 2752543)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 1743043754162253616627990659082) (CTree.split 8 (CTree.leaf 327683) (CTree.leaf 458755))) (CTree.split 10 (CTree.leaf 1114127) (CTree.split 11 (CTree.leaf 1245199) (CTree.leaf 1376273))))) (CTree.split 18 (CTree.split 15 (CTree.split 13 (CTree.leaf 1507345) (CTree.split 14 (CTree.leaf 1376275) (CTree.leaf 1507347))) (CTree.split 16 (CTree.leaf 31432514036904745872261124) (CTree.split 17 (CTree.leaf 31432514036904745872654338) (CTree.leaf 36268291103465474496528392)))) (CTree.split 21 (CTree.split 19 (CTree.leaf 2293765) (CTree.split 20 (CTree.leaf 2293767) (CTree.leaf 2424843))) (CTree.split 22 (CTree.leaf 2555915) (CTree.split 23 (CTree.leaf 2424845) (CTree.leaf 2555917)))))) (CTree.split 36 (CTree.split 30 (CTree.split 27 (CTree.split 25 (CTree.leaf 2424847) (CTree.split 26 (CTree.leaf 2555919) (CTree.leaf 2162705))) (CTree.split 28 (CTree.leaf 2686993) (CTree.split 29 (CTree.leaf 2818065) (CTree.leaf 2162707)))) (CTree.split 33 (CTree.split 31 (CTree.leaf 2686995) (CTree.split 32 (CTree.leaf 2818067) (CTree.leaf 2424853))) (CTree.split 34 (CTree.leaf 2555925) (CTree.split 35 (CTree.leaf 2424855) (CTree.leaf 2555927))))) (CTree.split 42 (CTree.split 39 (CTree.split 37 (CTree.leaf 479619849593386696716) (CTree.split 38 (CTree.leaf 7318426704936972) (CTree.leaf 111670329360))) (CTree.split 40 (CTree.leaf 17) (CTree.split 41 (CTree.leaf 19) (CTree.leaf 26)))) (CTree.split 45 (CTree.split 43 (CTree.leaf 38) (CTree.split 44 (CTree.leaf 11) (CTree.leaf 13))) (CTree.split 47 (CTree.split 46 (CTree.leaf 15) (CTree.leaf 21)) (CTree.split 48 (CTree.leaf 23) (CTree.leaf 0)))))))
private def W5_I0_L2_dbTree : CTree := W5_I0_L2_ct0
private noncomputable def W5_I0_L2_db (i : ℕ) : ℕ := W5_I0_L2_dbTree.get i

private def W5_I0_L2_hp0 : List ℕ := [18446753969322590225, 9304640338305313679226045274258407461, 21267651735534633189446943914388881446, 27584928504602792420071561288232463960430179747484401674, 27584928504602792420071565091187891426035994837964029963, 42880995426345, 4194346, 23068715, 25165867, 27263019, 35651627, 37748779, 9756630522762019131340021942463238762397743]
private def W5_I0_L2_hints : List ℕ := W5_I0_L2_hp0

private lemma W5_I0_L2_hU : checkValidSubU capC W5_I0_L2_U = true := by decide +kernel
private lemma W5_I0_L2_hGuards : W5_I0_L2_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_I0_L2_U gs A0) = true := by decide +kernel
private lemma W5_I0_L2_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_I0_L2_U W5_I0_L2_fb capSep2 W5_I0_L2_guards W5_I0_L2_childEdges W5_I0_L2_varOf W5_I0_L2_db 0 36 = true := by decide +kernel
private lemma W5_I0_L2_hEmpty : clauseOf W5_I0_L2_db (49 - 1) = [] := by decide +kernel
private lemma W5_I0_L2_hReplay : checkR W5_I0_L2_db 36 W5_I0_L2_hints = true := by decide +kernel
private lemma W5_I0_L2_hHlen : W5_I0_L2_hints.length = 13 := by decide +kernel
private lemma W5_I0_L2_hCov : checkSubgraphCovers capC capNbrs W5_I0_L2_U W5_I0_L2_fb edges_W5_I0_L2 = true := by decide +kernel
theorem thm_W5_I0_L2 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_I0_L2 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_I0_L2_U W5_I0_L2_fb edges_W5_I0_L2 (valOfSubForest capC W5_I0_L2_varOf) W5_I0_L2_db 36 49 (by decide) W5_I0_L2_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_I0_L2_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W5_I0_L2_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W5_bay_0 par hrim hnoA
      · exact thm_W5_bt_0 par hrim hnoA
      · exact thm_W5_bt_1 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_I0_L2_U W5_I0_L2_fb capSep2 W5_I0_L2_guards W5_I0_L2_childEdges W5_I0_L2_varOf W5_I0_L2_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_I0_L2_hU hSep2 W5_I0_L2_hGuards hrim hnoA hnoExit hCh 36 0 W5_I0_L2_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_I0_L2_db W5_I0_L2_hints 36 W5_I0_L2_hReplay h0
    intro j hj; exact hUp j (by rw [W5_I0_L2_hHlen]; omega)
  · exact W5_I0_L2_hEmpty

private def W5_bt_2_U : List (Fin 531) := [449, 486, 487, 488]
private def W5_bt_2_fb : List (Fin 531 × Fin 531) := [(449, 465), (449, 466), (486, 465), (487, 466), (488, 465), (488, 466)]
private def W5_bt_2_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_2_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_2_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 486 449)) (BitTree.node (some (mkVarP 486 488)) (BitTree.node (some (mkVarP 488 486)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 487 486)) (BitTree.node (some (mkVarD 488 486)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 486 487)) (BitTree.node (some (mkVarP 487 449)) (BitTree.node (some (mkVarP 488 487)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 487 488)) (BitTree.node (some (mkVarD 488 487)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_2_varTree : BitTree (Option (SubVar capC)) := W5_bt_2_varTree_s0

private def W5_bt_2_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_2_varTree.getD vid none

private def W5_bt_2_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_2_dbTree : CTree := W5_bt_2_ct0
private noncomputable def W5_bt_2_db (i : ℕ) : ℕ := W5_bt_2_dbTree.get i

private def W5_bt_2_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_2_hints : List ℕ := W5_bt_2_hp0

private lemma W5_bt_2_hU : checkValidSubU capC W5_bt_2_U = true := by decide +kernel
private lemma W5_bt_2_hGuards : W5_bt_2_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_2_U gs A0) = true := by decide +kernel
private lemma W5_bt_2_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_2_U W5_bt_2_fb capSep2 W5_bt_2_guards W5_bt_2_childEdges W5_bt_2_varOf W5_bt_2_db 0 11 = true := by decide +kernel
private lemma W5_bt_2_hEmpty : clauseOf W5_bt_2_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_2_hReplay : checkR W5_bt_2_db 11 W5_bt_2_hints = true := by decide +kernel
private lemma W5_bt_2_hHlen : W5_bt_2_hints.length = 8 := by decide +kernel
private lemma W5_bt_2_hCov : checkSubgraphCovers capC capNbrs W5_bt_2_U W5_bt_2_fb edges_W5_bt_2 = true := by decide +kernel
theorem thm_W5_bt_2 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_2 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_2_U W5_bt_2_fb edges_W5_bt_2 (valOfSubForest capC W5_bt_2_varOf) W5_bt_2_db 11 19 (by decide) W5_bt_2_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_2_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_2_U W5_bt_2_fb capSep2 W5_bt_2_guards W5_bt_2_childEdges W5_bt_2_varOf W5_bt_2_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_2_hU hSep2 W5_bt_2_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_2_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_2_db W5_bt_2_hints 11 W5_bt_2_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_2_hHlen]; omega)
  · exact W5_bt_2_hEmpty

private def W5_I0_L3_U : List (Fin 531) := [447, 448, 449, 464, 465, 480, 481, 482, 483, 484, 485, 486, 487, 488]
private def W5_I0_L3_fb : List (Fin 531 × Fin 531) := [(447, 5), (449, 466), (464, 5), (465, 5), (465, 466), (480, 5), (482, 5), (487, 466), (488, 466)]
private def W5_I0_L3_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_I0_L3_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W5_I0_L2, edges_W5_bt_2]

private def W5_I0_L3_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 448 465)) (BitTree.node (some (mkVarP 464 465)) (BitTree.node (some (mkVarP 465 464)) (BitTree.node (some (mkVarP 487 449)) (BitTree.node (some (mkVarD 486 465)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 449 465)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 465 488)) (BitTree.node (some (mkVarP 488 486)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 465 487)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 465 448)) (BitTree.node (some (mkVarP 465 485)) (BitTree.node (some (mkVarP 487 488)) (BitTree.node (some (mkVarD 488 465)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 464 465)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 485 465)) (BitTree.node (some (mkVarD 448 465)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 484 465)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 449 465)) (BitTree.node (some (mkVarP 465 358)) (BitTree.node (some (mkVarP 465 484)) (BitTree.node (some (mkVarP 487 486)) (BitTree.node (some (mkVarD 487 449)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 449 487)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 484 465)) (BitTree.node (some (mkVarP 488 487)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 465 488)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 465 449)) (BitTree.node (some (mkVarP 465 486)) (BitTree.node (some (mkVarP 488 465)) (BitTree.node (some (mkVarD 488 487)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 464 487)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 486 465)) (BitTree.node (some (mkVarD 448 487)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 485 465)) BitTree.empty BitTree.empty)))))
private def W5_I0_L3_varTree : BitTree (Option (SubVar capC)) := W5_I0_L3_varTree_s0

private def W5_I0_L3_varOf (vid : ℕ) : Option (SubVar capC) := W5_I0_L3_varTree.getD vid none

private def W5_I0_L3_ct0 : CTree := (CTree.split 48 (CTree.split 24 (CTree.split 12 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 4259889) (CTree.split 2 (CTree.leaf 2752515) (CTree.leaf 3014661))) (CTree.split 4 (CTree.leaf 3276807) (CTree.split 5 (CTree.leaf 3670039) (CTree.leaf 3801113)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 3932187) (CTree.split 8 (CTree.leaf 4063261) (CTree.leaf 4194335))) (CTree.split 10 (CTree.leaf 4325413) (CTree.split 11 (CTree.leaf 4456489) (CTree.leaf 188982165507))))) (CTree.split 18 (CTree.split 15 (CTree.split 13 (CTree.leaf 223341903879) (CTree.split 14 (CTree.leaf 3604489) (CTree.leaf 236226084875))) (CTree.split 16 (CTree.leaf 236226347021) (CTree.split 17 (CTree.leaf 236226609167) (CTree.leaf 114232115472777453019331995833597960)))) (CTree.split 21 (CTree.split 19 (CTree.leaf 146030985246) (CTree.split 20 (CTree.leaf 171801182244) (CTree.leaf 851979))) (CTree.split 22 (CTree.leaf 1376267) (CTree.split 23 (CTree.leaf 983053) (CTree.leaf 1114125)))))) (CTree.split 36 (CTree.split 30 (CTree.split 27 (CTree.split 25 (CTree.leaf 1245197) (CTree.split 26 (CTree.leaf 1376271) (CTree.leaf 1376273))) (CTree.split 28 (CTree.leaf 1507345) (CTree.split 29 (CTree.leaf 1376275) (CTree.leaf 1507347)))) (CTree.split 33 (CTree.split 31 (CTree.leaf 43521846021153249544634372) (CTree.split 32 (CTree.leaf 135001619819566820590804346736082946) (CTree.leaf 4259845))) (CTree.split 34 (CTree.leaf 2818057) (CTree.split 35 (CTree.leaf 3342345) (CTree.leaf 3866633))))) (CTree.split 42 (CTree.split 39 (CTree.split 37 (CTree.leaf 3997705) (CTree.split 38 (CTree.leaf 3080203) (CTree.leaf 4128779))) (CTree.split 40 (CTree.leaf 4390923) (CTree.split 41 (CTree.leaf 2818061) (CTree.leaf 3342349)))) (CTree.split 45 (CTree.split 43 (CTree.leaf 3866637) (CTree.split 44 (CTree.leaf 3997709) (CTree.leaf 3080207))) (CTree.split 46 (CTree.leaf 4128783) (CTree.split 47 (CTree.leaf 4390927) (CTree.leaf 3080209))))))) (CTree.split 72 (CTree.split 60 (CTree.split 54 (CTree.split 51 (CTree.split 49 (CTree.leaf 4128785) (CTree.split 50 (CTree.leaf 4390929) (CTree.leaf 3080211))) (CTree.split 52 (CTree.leaf 4128787) (CTree.split 53 (CTree.leaf 4390931) (CTree.leaf 2818069)))) (CTree.split 57 (CTree.split 55 (CTree.leaf 3342357) (CTree.split 56 (CTree.leaf 3866645) (CTree.leaf 3997717))) (CTree.split 58 (CTree.leaf 4390933) (CTree.split 59 (CTree.leaf 3866647) (CTree.leaf 3997719))))) (CTree.split 66 (CTree.split 63 (CTree.split 61 (CTree.leaf 4390935) (CTree.split 62 (CTree.leaf 2949151) (CTree.leaf 3473439))) (CTree.split 64 (CTree.leaf 231932755999) (CTree.split 65 (CTree.leaf 4522017) (CTree.leaf 4522019)))) (CTree.split 69 (CTree.split 67 (CTree.leaf 3735589) (CTree.split 68 (CTree.leaf 3735591) (CTree.leaf 4522051))) (CTree.split 70 (CTree.leaf 296354185236) (CTree.split 71 (CTree.leaf 4522005) (CTree.leaf 69)))))) (CTree.split 84 (CTree.split 78 (CTree.split 75 (CTree.split 73 (CTree.leaf 41) (CTree.split 74 (CTree.leaf 57) (CTree.leaf 23))) (CTree.split 76 (CTree.leaf 24178848438189570023620651) (CTree.split 77 (CTree.leaf 24178848438189570023620659) (CTree.leaf 24178848438189570023620667)))) (CTree.split 81 (CTree.split 79 (CTree.leaf 332045897012299563018) (CTree.split 80 (CTree.leaf 1310731) (CTree.leaf 1310735))) (CTree.split 82 (CTree.leaf 1310737) (CTree.split 83 (CTree.leaf 2814835667370000) (CTree.leaf 20))))) (CTree.split 90 (CTree.split 87 (CTree.split 85 (CTree.leaf 11) (CTree.split 86 (CTree.leaf 15) (CTree.leaf 17))) (CTree.split 88 (CTree.leaf 19) (CTree.split 89 (CTree.leaf 43) (CTree.leaf 51)))) (CTree.split 93 (CTree.split 91 (CTree.leaf 59) (CTree.split 92 (CTree.leaf 61) (CTree.leaf 3))) (CTree.split 95 (CTree.split 94 (CTree.leaf 7) (CTree.leaf 25)) (CTree.split 96 (CTree.leaf 27) (CTree.leaf 0))))))))
private def W5_I0_L3_dbTree : CTree := W5_I0_L3_ct0
private noncomputable def W5_I0_L3_db (i : ℕ) : ℕ := W5_I0_L3_dbTree.get i

private def W5_I0_L3_hp0 : List ℕ := [38447890905883612780702525387973222441354866579271511567352694972403502851343265544859081176514626, 44327379095267840862596442207516568375597735506876500483600472945675157362402988738703059838204613906037586905792581, 68351599408732613096999137178887866066915364301300973643849343742272186315204912424732376557420610, 75153378326988674581530651657438505731796478819566361695398227139122319896567454606320729650704816743743750209, 11534408, 23058504858997882953, 5242954, 20752632162935636043, 20752633262448312395, 20752634361960988747, 30330010705875119509815109769803099314524397941365659841636708909131, 45306564695234373373722972758774361241160321597515, 45306564695234373373722981221263169001793375961163, 45306564695234373373722984848044086613493256552523, 47507376381870078294724956362978103630436118973788454987, 95692575042406711376, 23068756, 27263060, 28311636, 30408788, 56623188, 57671764, 58720340, 59768916, 2097241, 4194394, 6291547, 7340124, 46768172261207319975812376247341311321787477262431]
private def W5_I0_L3_hints : List ℕ := W5_I0_L3_hp0

private lemma W5_I0_L3_hU : checkValidSubU capC W5_I0_L3_U = true := by decide +kernel
private lemma W5_I0_L3_hGuards : W5_I0_L3_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_I0_L3_U gs A0) = true := by decide +kernel
private lemma W5_I0_L3_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_I0_L3_U W5_I0_L3_fb capSep2 W5_I0_L3_guards W5_I0_L3_childEdges W5_I0_L3_varOf W5_I0_L3_db 0 68 = true := by decide +kernel
private lemma W5_I0_L3_hEmpty : clauseOf W5_I0_L3_db (97 - 1) = [] := by decide +kernel
private lemma W5_I0_L3_hReplay : checkR W5_I0_L3_db 68 W5_I0_L3_hints = true := by decide +kernel
private lemma W5_I0_L3_hHlen : W5_I0_L3_hints.length = 29 := by decide +kernel
private lemma W5_I0_L3_hCov : checkSubgraphCovers capC capNbrs W5_I0_L3_U W5_I0_L3_fb edges_W5_I0_L3 = true := by decide +kernel
theorem thm_W5_I0_L3 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_I0_L3 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_I0_L3_U W5_I0_L3_fb edges_W5_I0_L3 (valOfSubForest capC W5_I0_L3_varOf) W5_I0_L3_db 68 97 (by decide) W5_I0_L3_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_I0_L3_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W5_I0_L3_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W5_I0_L2 par hrim hnoA
      · exact thm_W5_bt_2 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_I0_L3_U W5_I0_L3_fb capSep2 W5_I0_L3_guards W5_I0_L3_childEdges W5_I0_L3_varOf W5_I0_L3_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_I0_L3_hU hSep2 W5_I0_L3_hGuards hrim hnoA hnoExit hCh 68 0 W5_I0_L3_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_I0_L3_db W5_I0_L3_hints 68 W5_I0_L3_hReplay h0
    intro j hj; exact hUp j (by rw [W5_I0_L3_hHlen]; omega)
  · exact W5_I0_L3_hEmpty

private def W5_bay_16_U : List (Fin 531) := [528, 529, 530]
private def W5_bay_16_fb : List (Fin 531 × Fin 531) := [(528, 479), (529, 5), (530, 5), (530, 479)]
private def W5_bay_16_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_16_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_16_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 528 463)) (BitTree.node (some (mkVarP 528 530)) (BitTree.node (some (mkVarP 530 528)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 529 528)) (BitTree.node (some (mkVarD 530 528)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 528 529)) (BitTree.node (some (mkVarP 529 463)) (BitTree.node (some (mkVarP 530 529)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 529 530)) (BitTree.node (some (mkVarD 530 529)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_16_varTree : BitTree (Option (SubVar capC)) := W5_bay_16_varTree_s0

private def W5_bay_16_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_16_varTree.getD vid none

private def W5_bay_16_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_16_dbTree : CTree := W5_bay_16_ct0
private noncomputable def W5_bay_16_db (i : ℕ) : ℕ := W5_bay_16_dbTree.get i

private def W5_bay_16_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_16_hints : List ℕ := W5_bay_16_hp0

private lemma W5_bay_16_hU : checkValidSubU capC W5_bay_16_U = true := by decide +kernel
private lemma W5_bay_16_hGuards : W5_bay_16_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_16_U gs A0) = true := by decide +kernel
private lemma W5_bay_16_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_16_U W5_bay_16_fb capSep2 W5_bay_16_guards W5_bay_16_childEdges W5_bay_16_varOf W5_bay_16_db 0 11 = true := by decide +kernel
private lemma W5_bay_16_hEmpty : clauseOf W5_bay_16_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_16_hReplay : checkR W5_bay_16_db 11 W5_bay_16_hints = true := by decide +kernel
private lemma W5_bay_16_hHlen : W5_bay_16_hints.length = 8 := by decide +kernel
private lemma W5_bay_16_hCov : checkSubgraphCovers capC capNbrs W5_bay_16_U W5_bay_16_fb edges_W5_bay_16 = true := by decide +kernel
theorem thm_W5_bay_16 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_16 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_16_U W5_bay_16_fb edges_W5_bay_16 (valOfSubForest capC W5_bay_16_varOf) W5_bay_16_db 11 19 (by decide) W5_bay_16_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_16_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_16_U W5_bay_16_fb capSep2 W5_bay_16_guards W5_bay_16_childEdges W5_bay_16_varOf W5_bay_16_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_16_hU hSep2 W5_bay_16_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_16_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_16_db W5_bay_16_hints 11 W5_bay_16_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_16_hHlen]; omega)
  · exact W5_bay_16_hEmpty

private def W5_bt_15_U : List (Fin 531) := [462, 525, 526, 527]
private def W5_bt_15_fb : List (Fin 531 × Fin 531) := [(462, 478), (462, 479), (525, 478), (526, 479), (527, 478), (527, 479)]
private def W5_bt_15_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_15_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_15_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 525 462)) (BitTree.node (some (mkVarP 525 527)) (BitTree.node (some (mkVarP 527 525)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 526 525)) (BitTree.node (some (mkVarD 527 525)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 525 526)) (BitTree.node (some (mkVarP 526 462)) (BitTree.node (some (mkVarP 527 526)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 526 527)) (BitTree.node (some (mkVarD 527 526)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_15_varTree : BitTree (Option (SubVar capC)) := W5_bt_15_varTree_s0

private def W5_bt_15_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_15_varTree.getD vid none

private def W5_bt_15_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_15_dbTree : CTree := W5_bt_15_ct0
private noncomputable def W5_bt_15_db (i : ℕ) : ℕ := W5_bt_15_dbTree.get i

private def W5_bt_15_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_15_hints : List ℕ := W5_bt_15_hp0

private lemma W5_bt_15_hU : checkValidSubU capC W5_bt_15_U = true := by decide +kernel
private lemma W5_bt_15_hGuards : W5_bt_15_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_15_U gs A0) = true := by decide +kernel
private lemma W5_bt_15_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_15_U W5_bt_15_fb capSep2 W5_bt_15_guards W5_bt_15_childEdges W5_bt_15_varOf W5_bt_15_db 0 11 = true := by decide +kernel
private lemma W5_bt_15_hEmpty : clauseOf W5_bt_15_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_15_hReplay : checkR W5_bt_15_db 11 W5_bt_15_hints = true := by decide +kernel
private lemma W5_bt_15_hHlen : W5_bt_15_hints.length = 8 := by decide +kernel
private lemma W5_bt_15_hCov : checkSubgraphCovers capC capNbrs W5_bt_15_U W5_bt_15_fb edges_W5_bt_15 = true := by decide +kernel
theorem thm_W5_bt_15 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_15 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_15_U W5_bt_15_fb edges_W5_bt_15 (valOfSubForest capC W5_bt_15_varOf) W5_bt_15_db 11 19 (by decide) W5_bt_15_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_15_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_15_U W5_bt_15_fb capSep2 W5_bt_15_guards W5_bt_15_childEdges W5_bt_15_varOf W5_bt_15_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_15_hU hSep2 W5_bt_15_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_15_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_15_db W5_bt_15_hints 11 W5_bt_15_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_15_hHlen]; omega)
  · exact W5_bt_15_hEmpty

private def W5_I15_L2_U : List (Fin 531) := [462, 463, 479, 525, 526, 527, 528, 529, 530]
private def W5_I15_L2_fb : List (Fin 531 × Fin 531) := [(462, 478), (463, 5), (479, 5), (479, 478), (525, 478), (527, 478), (529, 5), (530, 5)]
private def W5_I15_L2_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_I15_L2_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W5_bay_16, edges_W5_bt_15]

private def W5_I15_L2_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 462 479)) (BitTree.node (some (mkVarP 463 529)) (BitTree.node (some (mkVarP 479 526)) (BitTree.node (some (mkVarP 528 529)) (BitTree.node (some (mkVarD 530 463)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 462 479)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 526 479)) (BitTree.node (some (mkVarP 529 530)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 528 479)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 479 462)) (BitTree.node (some (mkVarP 479 528)) (BitTree.node (some (mkVarP 529 463)) (BitTree.node (some (mkVarD 530 529)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 527 479)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 528 463)) (BitTree.node (some (mkVarP 530 528)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 528 530)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 463 528)) (BitTree.node (some (mkVarP 479 8)) (BitTree.node (some (mkVarP 479 527)) (BitTree.node (some (mkVarP 528 530)) (BitTree.node (some (mkVarD 530 479)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 526 479)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 527 479)) (BitTree.node (some (mkVarP 530 479)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 528 529)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 479 463)) (BitTree.node (some (mkVarP 479 530)) (BitTree.node (some (mkVarP 529 528)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 528 463)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 528 479)) (BitTree.node (some (mkVarP 530 529)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 529 463)) BitTree.empty BitTree.empty)))))
private def W5_I15_L2_varTree : BitTree (Option (SubVar capC)) := W5_I15_L2_varTree_s0

private def W5_I15_L2_varOf (vid : ℕ) : Option (SubVar capC) := W5_I15_L2_varTree.getD vid none

private def W5_I15_L2_ct0 : CTree := (CTree.split 35 (CTree.split 17 (CTree.split 8 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 3014659) (CTree.leaf 3145751)) (CTree.split 3 (CTree.leaf 3276825) (CTree.leaf 3407899))) (CTree.split 6 (CTree.split 5 (CTree.leaf 3538973) (CTree.leaf 3670047)) (CTree.split 7 (CTree.leaf 3801121) (CTree.leaf 3932195)))) (CTree.split 12 (CTree.split 10 (CTree.split 9 (CTree.leaf 4194345) (CTree.leaf 4325421)) (CTree.split 11 (CTree.leaf 257701511205) (CTree.leaf 257702166567))) (CTree.split 14 (CTree.split 13 (CTree.leaf 266291445803) (CTree.leaf 283471577131)) (CTree.split 15 (CTree.leaf 1584585011245191661076590755848) (CTree.split 16 (CTree.leaf 9007328105594906) (CTree.leaf 163211116578)))))) (CTree.split 26 (CTree.split 21 (CTree.split 19 (CTree.split 18 (CTree.leaf 188981313576) (CTree.leaf 1245195)) (CTree.split 20 (CTree.leaf 1376267) (CTree.leaf 1245199))) (CTree.split 23 (CTree.split 22 (CTree.leaf 1376271) (CTree.leaf 1245201)) (CTree.split 24 (CTree.leaf 1376273) (CTree.split 25 (CTree.leaf 48357549299048807699709956) (CTree.leaf 29014625503624381560651778))))) (CTree.split 30 (CTree.split 28 (CTree.split 27 (CTree.leaf 3997701) (CTree.leaf 3997703)) (CTree.split 29 (CTree.leaf 3604489) (CTree.leaf 4259849))) (CTree.split 32 (CTree.split 31 (CTree.leaf 3604491) (CTree.leaf 4259851)) (CTree.split 33 (CTree.leaf 3604493) (CTree.split 34 (CTree.leaf 4259853) (CTree.leaf 3604495))))))) (CTree.split 53 (CTree.split 44 (CTree.split 39 (CTree.split 37 (CTree.split 36 (CTree.leaf 4259855) (CTree.leaf 3604497)) (CTree.split 38 (CTree.leaf 4259857) (CTree.leaf 3080211))) (CTree.split 41 (CTree.split 40 (CTree.leaf 3211283) (CTree.leaf 3342355)) (CTree.split 42 (CTree.leaf 4259859) (CTree.split 43 (CTree.leaf 3080213) (CTree.leaf 3211285))))) (CTree.split 48 (CTree.split 46 (CTree.split 45 (CTree.leaf 3342357) (CTree.leaf 4259861)) (CTree.split 47 (CTree.leaf 4390949) (CTree.leaf 4390951))) (CTree.split 50 (CTree.split 49 (CTree.leaf 3866667) (CTree.leaf 2251842764144705)) (CTree.split 51 (CTree.leaf 65) (CTree.split 52 (CTree.leaf 41) (CTree.leaf 19)))))) (CTree.split 62 (CTree.split 57 (CTree.split 55 (CTree.split 54 (CTree.leaf 21) (CTree.leaf 55)) (CTree.split 56 (CTree.leaf 29) (CTree.leaf 61))) (CTree.split 59 (CTree.split 58 (CTree.leaf 35) (CTree.leaf 67)) (CTree.split 60 (CTree.leaf 45) (CTree.split 61 (CTree.leaf 42) (CTree.leaf 57))))) (CTree.split 66 (CTree.split 64 (CTree.split 63 (CTree.leaf 59) (CTree.leaf 31)) (CTree.split 65 (CTree.leaf 33) (CTree.leaf 26))) (CTree.split 68 (CTree.split 67 (CTree.leaf 52) (CTree.leaf 37)) (CTree.split 69 (CTree.leaf 62) (CTree.split 70 (CTree.leaf 38) (CTree.leaf 0))))))))
private def W5_I15_L2_dbTree : CTree := W5_I15_L2_ct0
private noncomputable def W5_I15_L2_db (i : ℕ) : ℕ := W5_I15_L2_dbTree.get i

private def W5_I15_L2_hp0 : List ℕ := [18133940328654829063766052, 57646112613771247646, 9437235, 39844888447020809904504873614363111195778174750316036115, 39844888447020809904504878684970347816585926371767746580, 20906997805102671047979609138402745367134262, 5242935, 33230735388872344272405836223891898420, 8388665, 19599718354923814970, 10485819, 19791263825980, 15393224654909, 51380285, 6291518, 7340095, 18446815542024077376, 4194370, 12094687674435, 14293715124291, 18691758489668, 13835120727517298758]
private def W5_I15_L2_hints : List ℕ := W5_I15_L2_hp0

private lemma W5_I15_L2_hU : checkValidSubU capC W5_I15_L2_U = true := by decide +kernel
private lemma W5_I15_L2_hGuards : W5_I15_L2_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_I15_L2_U gs A0) = true := by decide +kernel
private lemma W5_I15_L2_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_I15_L2_U W5_I15_L2_fb capSep2 W5_I15_L2_guards W5_I15_L2_childEdges W5_I15_L2_varOf W5_I15_L2_db 0 49 = true := by decide +kernel
private lemma W5_I15_L2_hEmpty : clauseOf W5_I15_L2_db (71 - 1) = [] := by decide +kernel
private lemma W5_I15_L2_hReplay : checkR W5_I15_L2_db 49 W5_I15_L2_hints = true := by decide +kernel
private lemma W5_I15_L2_hHlen : W5_I15_L2_hints.length = 22 := by decide +kernel
private lemma W5_I15_L2_hCov : checkSubgraphCovers capC capNbrs W5_I15_L2_U W5_I15_L2_fb edges_W5_I15_L2 = true := by decide +kernel
theorem thm_W5_I15_L2 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_I15_L2 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_I15_L2_U W5_I15_L2_fb edges_W5_I15_L2 (valOfSubForest capC W5_I15_L2_varOf) W5_I15_L2_db 49 71 (by decide) W5_I15_L2_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_I15_L2_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W5_I15_L2_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W5_bay_16 par hrim hnoA
      · exact thm_W5_bt_15 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_I15_L2_U W5_I15_L2_fb capSep2 W5_I15_L2_guards W5_I15_L2_childEdges W5_I15_L2_varOf W5_I15_L2_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_I15_L2_hU hSep2 W5_I15_L2_hGuards hrim hnoA hnoExit hCh 49 0 W5_I15_L2_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_I15_L2_db W5_I15_L2_hints 49 W5_I15_L2_hReplay h0
    intro j hj; exact hUp j (by rw [W5_I15_L2_hHlen]; omega)
  · exact W5_I15_L2_hEmpty

private def W5_bt_14_U : List (Fin 531) := [461, 522, 523, 524]
private def W5_bt_14_fb : List (Fin 531 × Fin 531) := [(461, 477), (461, 478), (522, 477), (523, 478), (524, 477), (524, 478)]
private def W5_bt_14_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_14_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_14_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 522 461)) (BitTree.node (some (mkVarP 522 524)) (BitTree.node (some (mkVarP 524 522)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 523 522)) (BitTree.node (some (mkVarD 524 522)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 522 523)) (BitTree.node (some (mkVarP 523 461)) (BitTree.node (some (mkVarP 524 523)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 523 524)) (BitTree.node (some (mkVarD 524 523)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_14_varTree : BitTree (Option (SubVar capC)) := W5_bt_14_varTree_s0

private def W5_bt_14_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_14_varTree.getD vid none

private def W5_bt_14_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_14_dbTree : CTree := W5_bt_14_ct0
private noncomputable def W5_bt_14_db (i : ℕ) : ℕ := W5_bt_14_dbTree.get i

private def W5_bt_14_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_14_hints : List ℕ := W5_bt_14_hp0

private lemma W5_bt_14_hU : checkValidSubU capC W5_bt_14_U = true := by decide +kernel
private lemma W5_bt_14_hGuards : W5_bt_14_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_14_U gs A0) = true := by decide +kernel
private lemma W5_bt_14_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_14_U W5_bt_14_fb capSep2 W5_bt_14_guards W5_bt_14_childEdges W5_bt_14_varOf W5_bt_14_db 0 11 = true := by decide +kernel
private lemma W5_bt_14_hEmpty : clauseOf W5_bt_14_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_14_hReplay : checkR W5_bt_14_db 11 W5_bt_14_hints = true := by decide +kernel
private lemma W5_bt_14_hHlen : W5_bt_14_hints.length = 8 := by decide +kernel
private lemma W5_bt_14_hCov : checkSubgraphCovers capC capNbrs W5_bt_14_U W5_bt_14_fb edges_W5_bt_14 = true := by decide +kernel
theorem thm_W5_bt_14 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_14 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_14_U W5_bt_14_fb edges_W5_bt_14 (valOfSubForest capC W5_bt_14_varOf) W5_bt_14_db 11 19 (by decide) W5_bt_14_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_14_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_14_U W5_bt_14_fb capSep2 W5_bt_14_guards W5_bt_14_childEdges W5_bt_14_varOf W5_bt_14_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_14_hU hSep2 W5_bt_14_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_14_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_14_db W5_bt_14_hints 11 W5_bt_14_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_14_hHlen]; omega)
  · exact W5_bt_14_hEmpty

private def W5_I14_L3_U : List (Fin 531) := [461, 462, 463, 478, 479, 522, 523, 524, 525, 526, 527, 528, 529, 530]
private def W5_I14_L3_fb : List (Fin 531 × Fin 531) := [(461, 477), (463, 5), (478, 5), (478, 477), (479, 5), (522, 477), (524, 477), (529, 5), (530, 5)]
private def W5_I14_L3_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_I14_L3_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W5_I15_L2, edges_W5_bt_14]

private def W5_I14_L3_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 461 478)) (BitTree.node (some (mkVarP 478 8)) (BitTree.node (some (mkVarP 478 523)) (BitTree.node (some (mkVarP 523 478)) (BitTree.node (some (mkVarD 523 478)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 462 478)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 479 478)) (BitTree.node (some (mkVarP 525 478)) (BitTree.node (some (mkVarD 527 478)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 479 478)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 478 462)) (BitTree.node (some (mkVarP 478 525)) (BitTree.node (some (mkVarP 524 522)) (BitTree.node (some (mkVarD 524 522)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 478 522)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 522 523)) (BitTree.node (some (mkVarD 461 478)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 479 524)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 462 478)) (BitTree.node (some (mkVarP 478 461)) (BitTree.node (some (mkVarP 478 524)) (BitTree.node (some (mkVarP 524 478)) (BitTree.node (some (mkVarD 524 478)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 462 522)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 522 461)) (BitTree.node (some (mkVarP 527 478)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 479 522)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 478 479)) (BitTree.node (some (mkVarP 478 527)) (BitTree.node (some (mkVarP 524 523)) (BitTree.node (some (mkVarD 525 478)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 478 524)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 522 524)) (BitTree.node (some (mkVarD 461 522)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 522 461)) BitTree.empty BitTree.empty)))))
private def W5_I14_L3_varTree : BitTree (Option (SubVar capC)) := W5_I14_L3_varTree_s0

private def W5_I14_L3_varOf (vid : ℕ) : Option (SubVar capC) := W5_I14_L3_varTree.getD vid none

private def W5_I14_L3_ct0 : CTree := (CTree.split 52 (CTree.split 26 (CTree.split 13 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 3997741) (CTree.split 2 (CTree.leaf 2752515) (CTree.leaf 3014661))) (CTree.split 4 (CTree.leaf 3407889) (CTree.split 5 (CTree.leaf 3538967) (CTree.leaf 3932185)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 4063263) (CTree.split 8 (CTree.leaf 4194337) (CTree.leaf 4325411))) (CTree.split 11 (CTree.split 10 (CTree.leaf 4456487) (CTree.leaf 4587561)) (CTree.split 12 (CTree.leaf 206161772549) (CTree.leaf 240521510935))))) (CTree.split 19 (CTree.split 16 (CTree.split 14 (CTree.leaf 249111576599) (CTree.split 15 (CTree.leaf 219046215689) (CTree.leaf 219046477835))) (CTree.split 17 (CTree.leaf 219047002125) (CTree.split 18 (CTree.leaf 103847363296964880700315451775254534) (CTree.leaf 120260788248)))) (CTree.split 22 (CTree.split 20 (CTree.leaf 154621050912) (CTree.split 21 (CTree.leaf 720905) (CTree.leaf 851977))) (CTree.split 24 (CTree.split 23 (CTree.leaf 1245193) (CTree.leaf 1376265)) (CTree.split 25 (CTree.leaf 983051) (CTree.leaf 1114123)))))) (CTree.split 39 (CTree.split 32 (CTree.split 29 (CTree.split 27 (CTree.leaf 983053) (CTree.split 28 (CTree.leaf 1114125) (CTree.leaf 1245199))) (CTree.split 30 (CTree.leaf 1376271) (CTree.split 31 (CTree.leaf 1245201) (CTree.leaf 1376273)))) (CTree.split 35 (CTree.split 33 (CTree.leaf 38686179634494004634583042) (CTree.split 34 (CTree.leaf 207694885038165384157518324994539524) (CTree.leaf 3997699))) (CTree.split 37 (CTree.split 36 (CTree.leaf 2818055) (CTree.leaf 4128775)) (CTree.split 38 (CTree.leaf 4259847) (CTree.leaf 3080201))))) (CTree.split 45 (CTree.split 42 (CTree.split 40 (CTree.leaf 3604489) (CTree.split 41 (CTree.leaf 4521993) (CTree.leaf 4653065))) (CTree.split 43 (CTree.leaf 2818059) (CTree.split 44 (CTree.leaf 4128779) (CTree.leaf 4259851)))) (CTree.split 48 (CTree.split 46 (CTree.leaf 2818061) (CTree.split 47 (CTree.leaf 4128781) (CTree.leaf 4259853))) (CTree.split 50 (CTree.split 49 (CTree.leaf 3080207) (CTree.leaf 3604495)) (CTree.split 51 (CTree.leaf 4128783) (CTree.leaf 4259855))))))) (CTree.split 78 (CTree.split 65 (CTree.split 58 (CTree.split 55 (CTree.split 53 (CTree.leaf 4521999) (CTree.split 54 (CTree.leaf 4653071) (CTree.leaf 3080209))) (CTree.split 56 (CTree.leaf 4128785) (CTree.split 57 (CTree.leaf 4259857) (CTree.leaf 4522001)))) (CTree.split 61 (CTree.split 59 (CTree.leaf 4653073) (CTree.split 60 (CTree.leaf 2818067) (CTree.leaf 4128787))) (CTree.split 63 (CTree.split 62 (CTree.leaf 4259859) (CTree.leaf 2818069)) (CTree.split 64 (CTree.leaf 4128789) (CTree.leaf 4259861))))) (CTree.split 71 (CTree.split 68 (CTree.split 66 (CTree.leaf 3211289) (CTree.split 67 (CTree.leaf 3735577) (CTree.leaf 214752755737))) (CTree.split 69 (CTree.leaf 4390939) (CTree.split 70 (CTree.leaf 4390941) (CTree.leaf 3866657)))) (CTree.split 74 (CTree.split 72 (CTree.leaf 3866661) (CTree.split 73 (CTree.leaf 590304254616597430291) (CTree.leaf 85899870271))) (CTree.split 76 (CTree.split 75 (CTree.leaf 103846571034682624957749877969780750) (CTree.leaf 2251928664801291)) (CTree.split 77 (CTree.leaf 2251928664801293) (CTree.leaf 85899870273)))))) (CTree.split 91 (CTree.split 84 (CTree.split 81 (CTree.split 79 (CTree.leaf 5629533895131151) (CTree.split 80 (CTree.leaf 16325634549088274) (CTree.leaf 249109413896))) (CTree.split 82 (CTree.leaf 3801108) (CTree.split 83 (CTree.leaf 21) (CTree.leaf 58)))) (CTree.split 87 (CTree.split 85 (CTree.leaf 33) (CTree.split 86 (CTree.leaf 37) (CTree.leaf 34))) (CTree.split 89 (CTree.split 88 (CTree.leaf 66) (CTree.leaf 27)) (CTree.split 90 (CTree.leaf 29) (CTree.leaf 24))))) (CTree.split 98 (CTree.split 94 (CTree.split 92 (CTree.leaf 60) (CTree.split 93 (CTree.leaf 49) (CTree.leaf 50))) (CTree.split 96 (CTree.split 95 (CTree.leaf 45) (CTree.leaf 3)) (CTree.split 97 (CTree.leaf 5) (CTree.leaf 11)))) (CTree.split 101 (CTree.split 99 (CTree.leaf 9) (CTree.split 100 (CTree.leaf 63) (CTree.leaf 31))) (CTree.split 103 (CTree.split 102 (CTree.leaf 19) (CTree.leaf 15)) (CTree.split 104 (CTree.leaf 56) (CTree.leaf 0))))))))
private def W5_I14_L3_dbTree : CTree := W5_I14_L3_ct0
private noncomputable def W5_I14_L3_db (i : ℕ) : ℕ := W5_I14_L3_dbTree.get i

private def W5_I14_L3_hp0 : List ℕ := [36283916222493, 23926181250882799538959486029767114789, 2535344721824011359086938423370, 2417889685686189402619929, 2417889685689487939600411, 23926182518534608694161424759764549670, 66050762715100162657984871378170299879391727195811314403862793975304726224864663306314, 72623581628726109175257989272726038192969590800451842884243441599314315477081980610454528587726922, 2787690183536079324278455318714380591300682, 60072818737444470260002045850480417280198983411138340481838814731374166097, 50572364540597187551731693061999504572234969585763221528, 85983315, 74448980, 75497556, 21990321684566, 9437271, 72351832, 73400408, 20890815299673, 6291547, 69206107, 74766882963547, 1048668, 36700252, 13194237050974, 17592283562078, 16492772982879, 81363947487331, 7340132, 88251682830304673087357029, 91080890123509825638, 69259244564748868254668978663119468137914964193184678584414857295740477353809917468128313438, 73667388112987]
private def W5_I14_L3_hints : List ℕ := W5_I14_L3_hp0

private lemma W5_I14_L3_hU : checkValidSubU capC W5_I14_L3_U = true := by decide +kernel
private lemma W5_I14_L3_hGuards : W5_I14_L3_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_I14_L3_U gs A0) = true := by decide +kernel
private lemma W5_I14_L3_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_I14_L3_U W5_I14_L3_fb capSep2 W5_I14_L3_guards W5_I14_L3_childEdges W5_I14_L3_varOf W5_I14_L3_db 0 72 = true := by decide +kernel
private lemma W5_I14_L3_hEmpty : clauseOf W5_I14_L3_db (105 - 1) = [] := by decide +kernel
private lemma W5_I14_L3_hReplay : checkR W5_I14_L3_db 72 W5_I14_L3_hints = true := by decide +kernel
private lemma W5_I14_L3_hHlen : W5_I14_L3_hints.length = 33 := by decide +kernel
private lemma W5_I14_L3_hCov : checkSubgraphCovers capC capNbrs W5_I14_L3_U W5_I14_L3_fb edges_W5_I14_L3 = true := by decide +kernel
theorem thm_W5_I14_L3 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_I14_L3 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_I14_L3_U W5_I14_L3_fb edges_W5_I14_L3 (valOfSubForest capC W5_I14_L3_varOf) W5_I14_L3_db 72 105 (by decide) W5_I14_L3_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_I14_L3_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W5_I14_L3_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W5_I15_L2 par hrim hnoA
      · exact thm_W5_bt_14 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_I14_L3_U W5_I14_L3_fb capSep2 W5_I14_L3_guards W5_I14_L3_childEdges W5_I14_L3_varOf W5_I14_L3_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_I14_L3_hU hSep2 W5_I14_L3_hGuards hrim hnoA hnoExit hCh 72 0 W5_I14_L3_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_I14_L3_db W5_I14_L3_hints 72 W5_I14_L3_hReplay h0
    intro j hj; exact hUp j (by rw [W5_I14_L3_hHlen]; omega)
  · exact W5_I14_L3_hEmpty

private def W5_bay_7_U : List (Fin 531) := [501, 502, 503]
private def W5_bay_7_fb : List (Fin 531 × Fin 531) := [(501, 470), (502, 471), (503, 5), (503, 470), (503, 471)]
private def W5_bay_7_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bay_7_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bay_7_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 501 454)) (BitTree.node (some (mkVarP 501 503)) (BitTree.node (some (mkVarP 503 501)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 502 501)) (BitTree.node (some (mkVarD 503 501)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 501 502)) (BitTree.node (some (mkVarP 502 454)) (BitTree.node (some (mkVarP 503 502)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 502 503)) (BitTree.node (some (mkVarD 503 502)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bay_7_varTree : BitTree (Option (SubVar capC)) := W5_bay_7_varTree_s0

private def W5_bay_7_varOf (vid : ℕ) : Option (SubVar capC) := W5_bay_7_varTree.getD vid none

private def W5_bay_7_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bay_7_dbTree : CTree := W5_bay_7_ct0
private noncomputable def W5_bay_7_db (i : ℕ) : ℕ := W5_bay_7_dbTree.get i

private def W5_bay_7_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W5_bay_7_hints : List ℕ := W5_bay_7_hp0

private lemma W5_bay_7_hU : checkValidSubU capC W5_bay_7_U = true := by decide +kernel
private lemma W5_bay_7_hGuards : W5_bay_7_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bay_7_U gs A0) = true := by decide +kernel
private lemma W5_bay_7_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bay_7_U W5_bay_7_fb capSep2 W5_bay_7_guards W5_bay_7_childEdges W5_bay_7_varOf W5_bay_7_db 0 11 = true := by decide +kernel
private lemma W5_bay_7_hEmpty : clauseOf W5_bay_7_db (19 - 1) = [] := by decide +kernel
private lemma W5_bay_7_hReplay : checkR W5_bay_7_db 11 W5_bay_7_hints = true := by decide +kernel
private lemma W5_bay_7_hHlen : W5_bay_7_hints.length = 8 := by decide +kernel
private lemma W5_bay_7_hCov : checkSubgraphCovers capC capNbrs W5_bay_7_U W5_bay_7_fb edges_W5_bay_7 = true := by decide +kernel
theorem thm_W5_bay_7 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bay_7 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bay_7_U W5_bay_7_fb edges_W5_bay_7 (valOfSubForest capC W5_bay_7_varOf) W5_bay_7_db 11 19 (by decide) W5_bay_7_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bay_7_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bay_7_U W5_bay_7_fb capSep2 W5_bay_7_guards W5_bay_7_childEdges W5_bay_7_varOf W5_bay_7_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bay_7_hU hSep2 W5_bay_7_hGuards hrim hnoA hnoExit hCh 11 0 W5_bay_7_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bay_7_db W5_bay_7_hints 11 W5_bay_7_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bay_7_hHlen]; omega)
  · exact W5_bay_7_hEmpty

private def W5_bt_7_U : List (Fin 531) := [454, 501, 502, 503]
private def W5_bt_7_fb : List (Fin 531 × Fin 531) := [(454, 470), (454, 471), (501, 470), (502, 471), (503, 5), (503, 470), (503, 471)]
private def W5_bt_7_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_7_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_7_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 501 454)) (BitTree.node (some (mkVarP 501 503)) (BitTree.node (some (mkVarP 503 501)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 502 501)) (BitTree.node (some (mkVarD 503 501)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 501 502)) (BitTree.node (some (mkVarP 502 454)) (BitTree.node (some (mkVarP 503 502)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 502 503)) (BitTree.node (some (mkVarD 503 502)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_7_varTree : BitTree (Option (SubVar capC)) := W5_bt_7_varTree_s0

private def W5_bt_7_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_7_varTree.getD vid none

private def W5_bt_7_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_7_dbTree : CTree := W5_bt_7_ct0
private noncomputable def W5_bt_7_db (i : ℕ) : ℕ := W5_bt_7_dbTree.get i

private def W5_bt_7_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_7_hints : List ℕ := W5_bt_7_hp0

private lemma W5_bt_7_hU : checkValidSubU capC W5_bt_7_U = true := by decide +kernel
private lemma W5_bt_7_hGuards : W5_bt_7_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_7_U gs A0) = true := by decide +kernel
private lemma W5_bt_7_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_7_U W5_bt_7_fb capSep2 W5_bt_7_guards W5_bt_7_childEdges W5_bt_7_varOf W5_bt_7_db 0 11 = true := by decide +kernel
private lemma W5_bt_7_hEmpty : clauseOf W5_bt_7_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_7_hReplay : checkR W5_bt_7_db 11 W5_bt_7_hints = true := by decide +kernel
private lemma W5_bt_7_hHlen : W5_bt_7_hints.length = 8 := by decide +kernel
private lemma W5_bt_7_hCov : checkSubgraphCovers capC capNbrs W5_bt_7_U W5_bt_7_fb edges_W5_bt_7 = true := by decide +kernel
theorem thm_W5_bt_7 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_7 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_7_U W5_bt_7_fb edges_W5_bt_7 (valOfSubForest capC W5_bt_7_varOf) W5_bt_7_db 11 19 (by decide) W5_bt_7_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_7_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_7_U W5_bt_7_fb capSep2 W5_bt_7_guards W5_bt_7_childEdges W5_bt_7_varOf W5_bt_7_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_7_hU hSep2 W5_bt_7_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_7_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_7_db W5_bt_7_hints 11 W5_bt_7_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_7_hHlen]; omega)
  · exact W5_bt_7_hEmpty

private def W5_bt_8_U : List (Fin 531) := [455, 504, 505, 506]
private def W5_bt_8_fb : List (Fin 531 × Fin 531) := [(455, 471), (455, 472), (504, 471), (505, 472), (506, 5), (506, 471), (506, 472)]
private def W5_bt_8_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_bt_8_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W5_bt_8_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 504 455)) (BitTree.node (some (mkVarP 504 506)) (BitTree.node (some (mkVarP 506 504)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 505 504)) (BitTree.node (some (mkVarD 506 504)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 504 505)) (BitTree.node (some (mkVarP 505 455)) (BitTree.node (some (mkVarP 506 505)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 505 506)) (BitTree.node (some (mkVarD 506 505)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W5_bt_8_varTree : BitTree (Option (SubVar capC)) := W5_bt_8_varTree_s0

private def W5_bt_8_varOf (vid : ℕ) : Option (SubVar capC) := W5_bt_8_varTree.getD vid none

private def W5_bt_8_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W5_bt_8_dbTree : CTree := W5_bt_8_ct0
private noncomputable def W5_bt_8_db (i : ℕ) : ℕ := W5_bt_8_dbTree.get i

private def W5_bt_8_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W5_bt_8_hints : List ℕ := W5_bt_8_hp0

private lemma W5_bt_8_hU : checkValidSubU capC W5_bt_8_U = true := by decide +kernel
private lemma W5_bt_8_hGuards : W5_bt_8_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_bt_8_U gs A0) = true := by decide +kernel
private lemma W5_bt_8_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_bt_8_U W5_bt_8_fb capSep2 W5_bt_8_guards W5_bt_8_childEdges W5_bt_8_varOf W5_bt_8_db 0 11 = true := by decide +kernel
private lemma W5_bt_8_hEmpty : clauseOf W5_bt_8_db (19 - 1) = [] := by decide +kernel
private lemma W5_bt_8_hReplay : checkR W5_bt_8_db 11 W5_bt_8_hints = true := by decide +kernel
private lemma W5_bt_8_hHlen : W5_bt_8_hints.length = 8 := by decide +kernel
private lemma W5_bt_8_hCov : checkSubgraphCovers capC capNbrs W5_bt_8_U W5_bt_8_fb edges_W5_bt_8 = true := by decide +kernel
theorem thm_W5_bt_8 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_bt_8 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_bt_8_U W5_bt_8_fb edges_W5_bt_8 (valOfSubForest capC W5_bt_8_varOf) W5_bt_8_db 11 19 (by decide) W5_bt_8_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_bt_8_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_bt_8_U W5_bt_8_fb capSep2 W5_bt_8_guards W5_bt_8_childEdges W5_bt_8_varOf W5_bt_8_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_bt_8_hU hSep2 W5_bt_8_hGuards hrim hnoA hnoExit hCh 11 0 W5_bt_8_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_bt_8_db W5_bt_8_hints 11 W5_bt_8_hReplay h0
    intro j hj; exact hUp j (by rw [W5_bt_8_hHlen]; omega)
  · exact W5_bt_8_hEmpty

private def W5_I7_L2_U : List (Fin 531) := [454, 455, 471, 501, 502, 503, 504, 505, 506]
private def W5_I7_L2_fb : List (Fin 531 × Fin 531) := [(454, 470), (455, 472), (471, 5), (501, 470), (503, 5), (503, 470), (505, 472), (506, 5), (506, 472)]
private def W5_I7_L2_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W5_I7_L2_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W5_bay_7, edges_W5_bt_7, edges_W5_bt_8]

private def W5_I7_L2_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 454 471)) (BitTree.node (some (mkVarP 454 502)) (BitTree.node (some (mkVarP 471 455)) (BitTree.node (some (mkVarP 506 471)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 471 506)) (BitTree.node (some (mkVarD 503 471)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 471 445)) (BitTree.node (some (mkVarP 471 503)) (BitTree.node (some (mkVarD 471 454)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 503 471)) (BitTree.node (some (mkVarD 506 471)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 454 501)) (BitTree.node (some (mkVarP 455 471)) (BitTree.node (some (mkVarP 471 502)) (BitTree.node (some (mkVarD 455 471)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 502 471)) (BitTree.node (some (mkVarD 504 471)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 471 454)) (BitTree.node (some (mkVarP 471 504)) (BitTree.node (some (mkVarD 502 471)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 504 471)) BitTree.empty BitTree.empty))))
private def W5_I7_L2_varTree : BitTree (Option (SubVar capC)) := W5_I7_L2_varTree_s0

private def W5_I7_L2_varOf (vid : ℕ) : Option (SubVar capC) := W5_I7_L2_varTree.getD vid none

private def W5_I7_L2_ct0 : CTree := (CTree.split 26 (CTree.split 13 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 2097161) (CTree.split 2 (CTree.leaf 2228237) (CTree.leaf 2359321))) (CTree.split 4 (CTree.leaf 2490395) (CTree.split 5 (CTree.leaf 2621469) (CTree.leaf 2752543)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 1743043754162253616627990659082) (CTree.split 8 (CTree.leaf 327683) (CTree.leaf 458755))) (CTree.split 11 (CTree.split 10 (CTree.leaf 1114127) (CTree.leaf 1245199)) (CTree.split 12 (CTree.leaf 1376273) (CTree.leaf 1507345))))) (CTree.split 19 (CTree.split 16 (CTree.split 14 (CTree.leaf 1376275) (CTree.split 15 (CTree.leaf 1507347) (CTree.leaf 31432514036904745872261124))) (CTree.split 17 (CTree.leaf 31432514036904745872654338) (CTree.split 18 (CTree.leaf 36268291103465474496528392) (CTree.leaf 2293765)))) (CTree.split 22 (CTree.split 20 (CTree.leaf 2293767) (CTree.split 21 (CTree.leaf 2424843) (CTree.leaf 2555915))) (CTree.split 24 (CTree.split 23 (CTree.leaf 2424845) (CTree.leaf 2555917)) (CTree.split 25 (CTree.leaf 2424847) (CTree.leaf 2555919)))))) (CTree.split 39 (CTree.split 32 (CTree.split 29 (CTree.split 27 (CTree.leaf 2162705) (CTree.split 28 (CTree.leaf 2686993) (CTree.leaf 2818065))) (CTree.split 30 (CTree.leaf 2162707) (CTree.split 31 (CTree.leaf 2686995) (CTree.leaf 2818067)))) (CTree.split 35 (CTree.split 33 (CTree.leaf 2424853) (CTree.split 34 (CTree.leaf 2555925) (CTree.leaf 2424855))) (CTree.split 37 (CTree.split 36 (CTree.leaf 2555927) (CTree.leaf 295152971840604340236)) (CTree.split 38 (CTree.leaf 19) (CTree.leaf 68720263207))))) (CTree.split 45 (CTree.split 42 (CTree.split 40 (CTree.leaf 68720263194) (CTree.split 41 (CTree.leaf 1048588) (CTree.leaf 16))) (CTree.split 43 (CTree.leaf 15) (CTree.split 44 (CTree.leaf 21) (CTree.leaf 23)))) (CTree.split 48 (CTree.split 46 (CTree.leaf 33) (CTree.split 47 (CTree.leaf 41) (CTree.leaf 43))) (CTree.split 50 (CTree.split 49 (CTree.leaf 9) (CTree.leaf 29)) (CTree.split 51 (CTree.leaf 31) (CTree.leaf 0)))))))
private def W5_I7_L2_dbTree : CTree := W5_I7_L2_ct0
private noncomputable def W5_I7_L2_db (i : ℕ) : ℕ := W5_I7_L2_dbTree.get i

private def W5_I7_L2_hp0 : List ℕ := [18446753969322590225, 27584928504602792420071565091187891426035994837964029963, 8873597722966311296871170048038, 9756622547378832596508129649500783861825574, 43980469305383, 24519934499864952473654533742072051790830743694634647590, 10485802, 12582954, 13631530, 28311594, 29360170, 30408746, 1048622, 5242927, 6291504, 23926159700806879616487143577930956850]
private def W5_I7_L2_hints : List ℕ := W5_I7_L2_hp0

private lemma W5_I7_L2_hU : checkValidSubU capC W5_I7_L2_U = true := by decide +kernel
private lemma W5_I7_L2_hGuards : W5_I7_L2_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W5_I7_L2_U gs A0) = true := by decide +kernel
private lemma W5_I7_L2_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W5_I7_L2_U W5_I7_L2_fb capSep2 W5_I7_L2_guards W5_I7_L2_childEdges W5_I7_L2_varOf W5_I7_L2_db 0 36 = true := by decide +kernel
private lemma W5_I7_L2_hEmpty : clauseOf W5_I7_L2_db (52 - 1) = [] := by decide +kernel
private lemma W5_I7_L2_hReplay : checkR W5_I7_L2_db 36 W5_I7_L2_hints = true := by decide +kernel
private lemma W5_I7_L2_hHlen : W5_I7_L2_hints.length = 16 := by decide +kernel
private lemma W5_I7_L2_hCov : checkSubgraphCovers capC capNbrs W5_I7_L2_U W5_I7_L2_fb edges_W5_I7_L2 = true := by decide +kernel
theorem thm_W5_I7_L2 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W5_I7_L2 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W5_I7_L2_U W5_I7_L2_fb edges_W5_I7_L2 (valOfSubForest capC W5_I7_L2_varOf) W5_I7_L2_db 36 52 (by decide) W5_I7_L2_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W5_I7_L2_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W5_I7_L2_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W5_bay_7 par hrim hnoA
      · exact thm_W5_bt_7 par hrim hnoA
      · exact thm_W5_bt_8 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W5_I7_L2_U W5_I7_L2_fb capSep2 W5_I7_L2_guards W5_I7_L2_childEdges W5_I7_L2_varOf W5_I7_L2_db hGrad hNbrs hLeftF hKap hCoordKapBnd W5_I7_L2_hU hSep2 W5_I7_L2_hGuards hrim hnoA hnoExit hCh 36 0 W5_I7_L2_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W5_I7_L2_db W5_I7_L2_hints 36 W5_I7_L2_hReplay h0
    intro j hj; exact hUp j (by rw [W5_I7_L2_hHlen]; omega)
  · exact W5_I7_L2_hEmpty

end Durer.Champions.Tet2116LowAngle

end
