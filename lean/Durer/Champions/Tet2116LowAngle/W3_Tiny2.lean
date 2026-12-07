module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.KapCert
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W3_Tiny1

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private def W3_Q_12_U : List (Fin 531) := [285, 286, 287, 288, 289, 302, 303, 304, 305, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356]
private def W3_Q_12_fb : List (Fin 531 × Fin 531) := [(285, 301), (289, 4), (302, 4), (302, 301), (303, 4), (304, 4), (305, 4), (342, 301), (344, 301), (355, 4), (356, 4)]
private def W3_Q_12_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_Q_12_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_Q_13, edges_W3_bay_12, edges_W3_bt_12]

private def W3_Q_12_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 285 302)) (BitTree.node (some (mkVarP 285 343)) (BitTree.node (some (mkVarP 302 286)) (BitTree.node (some (mkVarP 344 302)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 345 302)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 302 345)) (BitTree.node (some (mkVarD 286 302)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 302 272)) (BitTree.node (some (mkVarP 302 343)) (BitTree.node (some (mkVarP 347 302)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 303 302)) (BitTree.node (some (mkVarD 343 302)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 285 342)) (BitTree.node (some (mkVarP 286 302)) (BitTree.node (some (mkVarP 302 303)) (BitTree.node (some (mkVarP 345 302)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 347 302)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 302 347)) (BitTree.node (some (mkVarD 303 302)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 302 285)) (BitTree.node (some (mkVarP 302 344)) (BitTree.node (some (mkVarD 285 302)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 343 302)) (BitTree.node (some (mkVarD 344 302)) BitTree.empty BitTree.empty) BitTree.empty))))
private def W3_Q_12_varTree : BitTree (Option (SubVar capC)) := W3_Q_12_varTree_s0

private def W3_Q_12_varOf (vid : ℕ) : Option (SubVar capC) := W3_Q_12_varTree.getD vid none

private def W3_Q_12_ct0 : CTree := (CTree.split 32 (CTree.split 16 (CTree.split 8 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 2359299) (CTree.leaf 2490377)) (CTree.split 3 (CTree.leaf 2621467) (CTree.leaf 2752541))) (CTree.split 6 (CTree.split 5 (CTree.leaf 2883615) (CTree.leaf 3014689)) (CTree.split 7 (CTree.leaf 3145763) (CTree.leaf 124616867648590025338348539891941386)))) (CTree.split 12 (CTree.split 10 (CTree.split 9 (CTree.leaf 327683) (CTree.leaf 458755)) (CTree.split 11 (CTree.leaf 983053) (CTree.leaf 1114125))) (CTree.split 14 (CTree.split 13 (CTree.leaf 1507341) (CTree.leaf 1638413)) (CTree.split 15 (CTree.leaf 1245199) (CTree.leaf 1376271))))) (CTree.split 24 (CTree.split 20 (CTree.split 18 (CTree.split 17 (CTree.leaf 1245201) (CTree.leaf 1376273)) (CTree.split 19 (CTree.leaf 1507347) (CTree.leaf 1638419))) (CTree.split 22 (CTree.split 21 (CTree.leaf 1507349) (CTree.leaf 1638421)) (CTree.split 23 (CTree.leaf 36268291102902515952648196) (CTree.leaf 36268291102902515953041410)))) (CTree.split 28 (CTree.split 26 (CTree.split 25 (CTree.leaf 176540628522817109866870514379522056) (CTree.leaf 2818059)) (CTree.split 27 (CTree.leaf 2949131) (CTree.leaf 2555917))) (CTree.split 30 (CTree.split 29 (CTree.leaf 2686989) (CTree.leaf 3080205)) (CTree.split 31 (CTree.leaf 3211277) (CTree.leaf 2818063)))))) (CTree.split 48 (CTree.split 40 (CTree.split 36 (CTree.split 34 (CTree.split 33 (CTree.leaf 2949135) (CTree.leaf 2818065)) (CTree.split 35 (CTree.leaf 2949137) (CTree.leaf 2555923))) (CTree.split 38 (CTree.split 37 (CTree.leaf 2686995) (CTree.leaf 3080211)) (CTree.split 39 (CTree.leaf 3211283) (CTree.leaf 2555925)))) (CTree.split 44 (CTree.split 42 (CTree.split 41 (CTree.leaf 2686997) (CTree.leaf 3080213)) (CTree.split 43 (CTree.leaf 3211285) (CTree.leaf 2818071))) (CTree.split 46 (CTree.split 45 (CTree.leaf 2949143) (CTree.leaf 2424857)) (CTree.split 47 (CTree.leaf 2818073) (CTree.leaf 2949145))))) (CTree.split 56 (CTree.split 52 (CTree.split 50 (CTree.split 49 (CTree.leaf 25) (CTree.leaf 221366558461360209948)) (CTree.split 51 (CTree.leaf 405833999198454546475) (CTree.leaf 5629594024673292))) (CTree.split 54 (CTree.split 53 (CTree.leaf 1441805) (CTree.leaf 1441811)) (CTree.split 55 (CTree.leaf 94490066962) (CTree.leaf 22)))) (CTree.split 60 (CTree.split 58 (CTree.split 57 (CTree.leaf 13) (CTree.leaf 19)) (CTree.split 59 (CTree.leaf 21) (CTree.leaf 43))) (CTree.split 62 (CTree.split 61 (CTree.leaf 45) (CTree.leaf 29)) (CTree.split 63 (CTree.leaf 31) (CTree.leaf 0)))))))
private def W3_Q_12_dbTree : CTree := W3_Q_12_ct0
private noncomputable def W3_Q_12_db (i : ℕ) : ℕ := W3_Q_12_dbTree.get i

private def W3_Q_12_hp0 : List ℕ := [36779900288295094442743841168887514312304379176882798606, 26517205601083195416, 9671445756283374429798449, 11692061881571209689455075245768749201712808460337, 42124927915998379469728842899980034074696990318643897259359321718833, 42124927915998379469728842899990667908804484118868743222383004876849, 44171188414445916750850391172706189784759120448959195331685859160877957169, 60473196150837, 13631544, 19923000, 22020152, 46137400, 47185976, 4194364, 5242941, 63382598920251210541241662963774]
private def W3_Q_12_hints : List ℕ := W3_Q_12_hp0

private lemma W3_Q_12_hU : checkValidSubU capC W3_Q_12_U = true := by decide +kernel
private lemma W3_Q_12_hGuards : W3_Q_12_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_Q_12_U gs A0) = true := by decide +kernel
private lemma W3_Q_12_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_Q_12_U W3_Q_12_fb capSep2 W3_Q_12_guards W3_Q_12_childEdges W3_Q_12_varOf W3_Q_12_db 0 48 = true := by decide +kernel
private lemma W3_Q_12_hEmpty : clauseOf W3_Q_12_db (64 - 1) = [] := by decide +kernel
private lemma W3_Q_12_hReplay : checkR W3_Q_12_db 48 W3_Q_12_hints = true := by decide +kernel
private lemma W3_Q_12_hHlen : W3_Q_12_hints.length = 16 := by decide +kernel
private lemma W3_Q_12_hCov : checkSubgraphCovers capC capNbrs W3_Q_12_U W3_Q_12_fb edges_W3_Q_12 = true := by decide +kernel
theorem thm_W3_Q_12 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_Q_12 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_Q_12_U W3_Q_12_fb edges_W3_Q_12 (valOfSubForest capC W3_Q_12_varOf) W3_Q_12_db 48 64 (by decide) W3_Q_12_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_Q_12_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_Q_12_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_Q_13 par hrim hnoA
      · exact thm_W3_bay_12 par hrim hnoA
      · exact thm_W3_bt_12 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_Q_12_U W3_Q_12_fb capSep2 W3_Q_12_guards W3_Q_12_childEdges W3_Q_12_varOf W3_Q_12_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_Q_12_hU hSep2 W3_Q_12_hGuards hrim hnoA hnoExit hCh 48 0 W3_Q_12_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_Q_12_db W3_Q_12_hints 48 W3_Q_12_hReplay h0
    intro j hj; exact hUp j (by rw [W3_Q_12_hHlen]; omega)
  · exact W3_Q_12_hEmpty

private def W3_bay_11_U : List (Fin 531) := [339, 340, 341]
private def W3_bay_11_fb : List (Fin 531 × Fin 531) := [(339, 300), (340, 301), (341, 300), (341, 301)]
private def W3_bay_11_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_11_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_11_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 339 284)) (BitTree.node (some (mkVarP 339 341)) (BitTree.node (some (mkVarP 341 339)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 340 339)) (BitTree.node (some (mkVarD 341 339)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 339 340)) (BitTree.node (some (mkVarP 340 284)) (BitTree.node (some (mkVarP 341 340)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 340 341)) (BitTree.node (some (mkVarD 341 340)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_11_varTree : BitTree (Option (SubVar capC)) := W3_bay_11_varTree_s0

private def W3_bay_11_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_11_varTree.getD vid none

private def W3_bay_11_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_11_dbTree : CTree := W3_bay_11_ct0
private noncomputable def W3_bay_11_db (i : ℕ) : ℕ := W3_bay_11_dbTree.get i

private def W3_bay_11_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_11_hints : List ℕ := W3_bay_11_hp0

private lemma W3_bay_11_hU : checkValidSubU capC W3_bay_11_U = true := by decide +kernel
private lemma W3_bay_11_hGuards : W3_bay_11_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_11_U gs A0) = true := by decide +kernel
private lemma W3_bay_11_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_11_U W3_bay_11_fb capSep2 W3_bay_11_guards W3_bay_11_childEdges W3_bay_11_varOf W3_bay_11_db 0 11 = true := by decide +kernel
private lemma W3_bay_11_hEmpty : clauseOf W3_bay_11_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_11_hReplay : checkR W3_bay_11_db 11 W3_bay_11_hints = true := by decide +kernel
private lemma W3_bay_11_hHlen : W3_bay_11_hints.length = 8 := by decide +kernel
private lemma W3_bay_11_hCov : checkSubgraphCovers capC capNbrs W3_bay_11_U W3_bay_11_fb edges_W3_bay_11 = true := by decide +kernel
theorem thm_W3_bay_11 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_11 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_11_U W3_bay_11_fb edges_W3_bay_11 (valOfSubForest capC W3_bay_11_varOf) W3_bay_11_db 11 19 (by decide) W3_bay_11_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_11_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_11_U W3_bay_11_fb capSep2 W3_bay_11_guards W3_bay_11_childEdges W3_bay_11_varOf W3_bay_11_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_11_hU hSep2 W3_bay_11_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_11_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_11_db W3_bay_11_hints 11 W3_bay_11_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_11_hHlen]; omega)
  · exact W3_bay_11_hEmpty

private def W3_bt_11_U : List (Fin 531) := [284, 339, 340, 341]
private def W3_bt_11_fb : List (Fin 531 × Fin 531) := [(284, 300), (284, 301), (339, 300), (340, 301), (341, 300), (341, 301)]
private def W3_bt_11_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_11_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_11_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 339 284)) (BitTree.node (some (mkVarP 339 341)) (BitTree.node (some (mkVarP 341 339)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 340 339)) (BitTree.node (some (mkVarD 341 339)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 339 340)) (BitTree.node (some (mkVarP 340 284)) (BitTree.node (some (mkVarP 341 340)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 340 341)) (BitTree.node (some (mkVarD 341 340)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_11_varTree : BitTree (Option (SubVar capC)) := W3_bt_11_varTree_s0

private def W3_bt_11_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_11_varTree.getD vid none

private def W3_bt_11_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_11_dbTree : CTree := W3_bt_11_ct0
private noncomputable def W3_bt_11_db (i : ℕ) : ℕ := W3_bt_11_dbTree.get i

private def W3_bt_11_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_11_hints : List ℕ := W3_bt_11_hp0

private lemma W3_bt_11_hU : checkValidSubU capC W3_bt_11_U = true := by decide +kernel
private lemma W3_bt_11_hGuards : W3_bt_11_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_11_U gs A0) = true := by decide +kernel
private lemma W3_bt_11_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_11_U W3_bt_11_fb capSep2 W3_bt_11_guards W3_bt_11_childEdges W3_bt_11_varOf W3_bt_11_db 0 11 = true := by decide +kernel
private lemma W3_bt_11_hEmpty : clauseOf W3_bt_11_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_11_hReplay : checkR W3_bt_11_db 11 W3_bt_11_hints = true := by decide +kernel
private lemma W3_bt_11_hHlen : W3_bt_11_hints.length = 8 := by decide +kernel
private lemma W3_bt_11_hCov : checkSubgraphCovers capC capNbrs W3_bt_11_U W3_bt_11_fb edges_W3_bt_11 = true := by decide +kernel
theorem thm_W3_bt_11 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_11 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_11_U W3_bt_11_fb edges_W3_bt_11 (valOfSubForest capC W3_bt_11_varOf) W3_bt_11_db 11 19 (by decide) W3_bt_11_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_11_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_11_U W3_bt_11_fb capSep2 W3_bt_11_guards W3_bt_11_childEdges W3_bt_11_varOf W3_bt_11_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_11_hU hSep2 W3_bt_11_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_11_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_11_db W3_bt_11_hints 11 W3_bt_11_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_11_hHlen]; omega)
  · exact W3_bt_11_hEmpty

private def W3_Q_11_U : List (Fin 531) := [284, 285, 286, 287, 288, 289, 301, 302, 303, 304, 305, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356]
private def W3_Q_11_fb : List (Fin 531 × Fin 531) := [(284, 300), (289, 4), (301, 4), (301, 300), (302, 4), (303, 4), (304, 4), (305, 4), (339, 300), (341, 300), (355, 4), (356, 4)]
private def W3_Q_11_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_Q_11_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_Q_12, edges_W3_bay_11, edges_W3_bt_11]

private def W3_Q_11_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 284 301)) (BitTree.node (some (mkVarP 284 340)) (BitTree.node (some (mkVarP 301 285)) (BitTree.node (some (mkVarP 341 301)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 342 301)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 301 342)) (BitTree.node (some (mkVarD 285 301)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 301 272)) (BitTree.node (some (mkVarP 301 340)) (BitTree.node (some (mkVarP 344 301)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 302 301)) (BitTree.node (some (mkVarD 340 301)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 284 339)) (BitTree.node (some (mkVarP 285 301)) (BitTree.node (some (mkVarP 301 302)) (BitTree.node (some (mkVarP 342 301)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 344 301)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 301 344)) (BitTree.node (some (mkVarD 302 301)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 301 284)) (BitTree.node (some (mkVarP 301 341)) (BitTree.node (some (mkVarD 284 301)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 340 301)) (BitTree.node (some (mkVarD 341 301)) BitTree.empty BitTree.empty) BitTree.empty))))
private def W3_Q_11_varTree : BitTree (Option (SubVar capC)) := W3_Q_11_varTree_s0

private def W3_Q_11_varOf (vid : ℕ) : Option (SubVar capC) := W3_Q_11_varTree.getD vid none

private def W3_Q_11_ct0 : CTree := (CTree.split 32 (CTree.split 16 (CTree.split 8 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 2359299) (CTree.leaf 2490377)) (CTree.split 3 (CTree.leaf 2621467) (CTree.leaf 2752541))) (CTree.split 6 (CTree.split 5 (CTree.leaf 2883615) (CTree.leaf 3014689)) (CTree.split 7 (CTree.leaf 3145763) (CTree.leaf 124616867648590025338348539891941386)))) (CTree.split 12 (CTree.split 10 (CTree.split 9 (CTree.leaf 327683) (CTree.leaf 458755)) (CTree.split 11 (CTree.leaf 983053) (CTree.leaf 1114125))) (CTree.split 14 (CTree.split 13 (CTree.leaf 1507341) (CTree.leaf 1638413)) (CTree.split 15 (CTree.leaf 1245199) (CTree.leaf 1376271))))) (CTree.split 24 (CTree.split 20 (CTree.split 18 (CTree.split 17 (CTree.leaf 1245201) (CTree.leaf 1376273)) (CTree.split 19 (CTree.leaf 1507347) (CTree.leaf 1638419))) (CTree.split 22 (CTree.split 21 (CTree.leaf 1507349) (CTree.leaf 1638421)) (CTree.split 23 (CTree.leaf 36268291102902515952648196) (CTree.leaf 36268291102902515953041410)))) (CTree.split 28 (CTree.split 26 (CTree.split 25 (CTree.leaf 176540628522817109866870514379522056) (CTree.leaf 2818059)) (CTree.split 27 (CTree.leaf 2949131) (CTree.leaf 2555917))) (CTree.split 30 (CTree.split 29 (CTree.leaf 2686989) (CTree.leaf 3080205)) (CTree.split 31 (CTree.leaf 3211277) (CTree.leaf 2818063)))))) (CTree.split 48 (CTree.split 40 (CTree.split 36 (CTree.split 34 (CTree.split 33 (CTree.leaf 2949135) (CTree.leaf 2818065)) (CTree.split 35 (CTree.leaf 2949137) (CTree.leaf 2555923))) (CTree.split 38 (CTree.split 37 (CTree.leaf 2686995) (CTree.leaf 3080211)) (CTree.split 39 (CTree.leaf 3211283) (CTree.leaf 2555925)))) (CTree.split 44 (CTree.split 42 (CTree.split 41 (CTree.leaf 2686997) (CTree.leaf 3080213)) (CTree.split 43 (CTree.leaf 3211285) (CTree.leaf 2818071))) (CTree.split 46 (CTree.split 45 (CTree.leaf 2949143) (CTree.leaf 2424857)) (CTree.split 47 (CTree.leaf 2818073) (CTree.leaf 2949145))))) (CTree.split 56 (CTree.split 52 (CTree.split 50 (CTree.split 49 (CTree.leaf 25) (CTree.leaf 221366558461360209948)) (CTree.split 51 (CTree.leaf 405833999198454546475) (CTree.leaf 5629594024673292))) (CTree.split 54 (CTree.split 53 (CTree.leaf 1441805) (CTree.leaf 1441811)) (CTree.split 55 (CTree.leaf 94490066962) (CTree.leaf 22)))) (CTree.split 60 (CTree.split 58 (CTree.split 57 (CTree.leaf 13) (CTree.leaf 19)) (CTree.split 59 (CTree.leaf 21) (CTree.leaf 43))) (CTree.split 62 (CTree.split 61 (CTree.leaf 45) (CTree.leaf 29)) (CTree.split 63 (CTree.leaf 31) (CTree.leaf 0)))))))
private def W3_Q_11_dbTree : CTree := W3_Q_11_ct0
private noncomputable def W3_Q_11_db (i : ℕ) : ℕ := W3_Q_11_dbTree.get i

private def W3_Q_11_hp0 : List ℕ := [36779900288295094442743841168887514312304379176882798606, 26517205601083195416, 9671445756283374429798449, 11692061881571209689455075245768749201712808460337, 42124927915998379469728842899980034074696990318643897259359321718833, 42124927915998379469728842899990667908804484118868743222383004876849, 44171188414445916750850391172706189784759120448959195331685859160877957169, 60473196150837, 13631544, 19923000, 22020152, 46137400, 47185976, 4194364, 5242941, 63382598920251210541241662963774]
private def W3_Q_11_hints : List ℕ := W3_Q_11_hp0

private lemma W3_Q_11_hU : checkValidSubU capC W3_Q_11_U = true := by decide +kernel
private lemma W3_Q_11_hGuards : W3_Q_11_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_Q_11_U gs A0) = true := by decide +kernel
private lemma W3_Q_11_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_Q_11_U W3_Q_11_fb capSep2 W3_Q_11_guards W3_Q_11_childEdges W3_Q_11_varOf W3_Q_11_db 0 48 = true := by decide +kernel
private lemma W3_Q_11_hEmpty : clauseOf W3_Q_11_db (64 - 1) = [] := by decide +kernel
private lemma W3_Q_11_hReplay : checkR W3_Q_11_db 48 W3_Q_11_hints = true := by decide +kernel
private lemma W3_Q_11_hHlen : W3_Q_11_hints.length = 16 := by decide +kernel
private lemma W3_Q_11_hCov : checkSubgraphCovers capC capNbrs W3_Q_11_U W3_Q_11_fb edges_W3_Q_11 = true := by decide +kernel
theorem thm_W3_Q_11 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_Q_11 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_Q_11_U W3_Q_11_fb edges_W3_Q_11 (valOfSubForest capC W3_Q_11_varOf) W3_Q_11_db 48 64 (by decide) W3_Q_11_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_Q_11_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_Q_11_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_Q_12 par hrim hnoA
      · exact thm_W3_bay_11 par hrim hnoA
      · exact thm_W3_bt_11 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_Q_11_U W3_Q_11_fb capSep2 W3_Q_11_guards W3_Q_11_childEdges W3_Q_11_varOf W3_Q_11_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_Q_11_hU hSep2 W3_Q_11_hGuards hrim hnoA hnoExit hCh 48 0 W3_Q_11_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_Q_11_db W3_Q_11_hints 48 W3_Q_11_hReplay h0
    intro j hj; exact hUp j (by rw [W3_Q_11_hHlen]; omega)
  · exact W3_Q_11_hEmpty

private def W3_bay_10_U : List (Fin 531) := [336, 337, 338]
private def W3_bay_10_fb : List (Fin 531 × Fin 531) := [(336, 299), (337, 300), (338, 299), (338, 300)]
private def W3_bay_10_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_10_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_10_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 336 283)) (BitTree.node (some (mkVarP 336 338)) (BitTree.node (some (mkVarP 338 336)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 337 336)) (BitTree.node (some (mkVarD 338 336)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 336 337)) (BitTree.node (some (mkVarP 337 283)) (BitTree.node (some (mkVarP 338 337)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 337 338)) (BitTree.node (some (mkVarD 338 337)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_10_varTree : BitTree (Option (SubVar capC)) := W3_bay_10_varTree_s0

private def W3_bay_10_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_10_varTree.getD vid none

private def W3_bay_10_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_10_dbTree : CTree := W3_bay_10_ct0
private noncomputable def W3_bay_10_db (i : ℕ) : ℕ := W3_bay_10_dbTree.get i

private def W3_bay_10_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_10_hints : List ℕ := W3_bay_10_hp0

private lemma W3_bay_10_hU : checkValidSubU capC W3_bay_10_U = true := by decide +kernel
private lemma W3_bay_10_hGuards : W3_bay_10_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_10_U gs A0) = true := by decide +kernel
private lemma W3_bay_10_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_10_U W3_bay_10_fb capSep2 W3_bay_10_guards W3_bay_10_childEdges W3_bay_10_varOf W3_bay_10_db 0 11 = true := by decide +kernel
private lemma W3_bay_10_hEmpty : clauseOf W3_bay_10_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_10_hReplay : checkR W3_bay_10_db 11 W3_bay_10_hints = true := by decide +kernel
private lemma W3_bay_10_hHlen : W3_bay_10_hints.length = 8 := by decide +kernel
private lemma W3_bay_10_hCov : checkSubgraphCovers capC capNbrs W3_bay_10_U W3_bay_10_fb edges_W3_bay_10 = true := by decide +kernel
theorem thm_W3_bay_10 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_10 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_10_U W3_bay_10_fb edges_W3_bay_10 (valOfSubForest capC W3_bay_10_varOf) W3_bay_10_db 11 19 (by decide) W3_bay_10_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_10_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_10_U W3_bay_10_fb capSep2 W3_bay_10_guards W3_bay_10_childEdges W3_bay_10_varOf W3_bay_10_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_10_hU hSep2 W3_bay_10_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_10_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_10_db W3_bay_10_hints 11 W3_bay_10_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_10_hHlen]; omega)
  · exact W3_bay_10_hEmpty

private def W3_bt_10_U : List (Fin 531) := [283, 336, 337, 338]
private def W3_bt_10_fb : List (Fin 531 × Fin 531) := [(283, 299), (283, 300), (336, 299), (337, 300), (338, 299), (338, 300)]
private def W3_bt_10_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_10_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_10_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 336 283)) (BitTree.node (some (mkVarP 336 338)) (BitTree.node (some (mkVarP 338 336)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 337 336)) (BitTree.node (some (mkVarD 338 336)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 336 337)) (BitTree.node (some (mkVarP 337 283)) (BitTree.node (some (mkVarP 338 337)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 337 338)) (BitTree.node (some (mkVarD 338 337)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_10_varTree : BitTree (Option (SubVar capC)) := W3_bt_10_varTree_s0

private def W3_bt_10_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_10_varTree.getD vid none

private def W3_bt_10_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_10_dbTree : CTree := W3_bt_10_ct0
private noncomputable def W3_bt_10_db (i : ℕ) : ℕ := W3_bt_10_dbTree.get i

private def W3_bt_10_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_10_hints : List ℕ := W3_bt_10_hp0

private lemma W3_bt_10_hU : checkValidSubU capC W3_bt_10_U = true := by decide +kernel
private lemma W3_bt_10_hGuards : W3_bt_10_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_10_U gs A0) = true := by decide +kernel
private lemma W3_bt_10_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_10_U W3_bt_10_fb capSep2 W3_bt_10_guards W3_bt_10_childEdges W3_bt_10_varOf W3_bt_10_db 0 11 = true := by decide +kernel
private lemma W3_bt_10_hEmpty : clauseOf W3_bt_10_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_10_hReplay : checkR W3_bt_10_db 11 W3_bt_10_hints = true := by decide +kernel
private lemma W3_bt_10_hHlen : W3_bt_10_hints.length = 8 := by decide +kernel
private lemma W3_bt_10_hCov : checkSubgraphCovers capC capNbrs W3_bt_10_U W3_bt_10_fb edges_W3_bt_10 = true := by decide +kernel
theorem thm_W3_bt_10 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_10 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_10_U W3_bt_10_fb edges_W3_bt_10 (valOfSubForest capC W3_bt_10_varOf) W3_bt_10_db 11 19 (by decide) W3_bt_10_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_10_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_10_U W3_bt_10_fb capSep2 W3_bt_10_guards W3_bt_10_childEdges W3_bt_10_varOf W3_bt_10_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_10_hU hSep2 W3_bt_10_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_10_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_10_db W3_bt_10_hints 11 W3_bt_10_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_10_hHlen]; omega)
  · exact W3_bt_10_hEmpty

private def W3_Q_10_U : List (Fin 531) := [283, 284, 285, 286, 287, 288, 289, 300, 301, 302, 303, 304, 305, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356]
private def W3_Q_10_fb : List (Fin 531 × Fin 531) := [(283, 299), (289, 4), (300, 4), (300, 299), (301, 4), (302, 4), (303, 4), (304, 4), (305, 4), (336, 299), (338, 299), (355, 4), (356, 4)]
private def W3_Q_10_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_Q_10_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_Q_11, edges_W3_bay_10, edges_W3_bt_10]

private def W3_Q_10_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 283 300)) (BitTree.node (some (mkVarP 283 337)) (BitTree.node (some (mkVarP 300 284)) (BitTree.node (some (mkVarP 338 300)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 338 300)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 300 339)) (BitTree.node (some (mkVarD 284 300)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 300 272)) (BitTree.node (some (mkVarP 300 337)) (BitTree.node (some (mkVarP 341 300)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 341 300)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 301 300)) (BitTree.node (some (mkVarD 301 300)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 283 336)) (BitTree.node (some (mkVarP 284 300)) (BitTree.node (some (mkVarP 300 301)) (BitTree.node (some (mkVarP 339 300)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 339 300)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 300 341)) (BitTree.node (some (mkVarD 300 283)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 300 283)) (BitTree.node (some (mkVarP 300 338)) (BitTree.node (some (mkVarD 283 300)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 337 300)) (BitTree.node (some (mkVarD 337 300)) BitTree.empty BitTree.empty) BitTree.empty))))
private def W3_Q_10_varTree : BitTree (Option (SubVar capC)) := W3_Q_10_varTree_s0

private def W3_Q_10_varOf (vid : ℕ) : Option (SubVar capC) := W3_Q_10_varTree.getD vid none

private def W3_Q_10_ct0 : CTree := (CTree.split 37 (CTree.split 18 (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 2359299) (CTree.leaf 2490377)) (CTree.split 3 (CTree.leaf 2621453) (CTree.leaf 2752539))) (CTree.split 6 (CTree.split 5 (CTree.leaf 2883613) (CTree.leaf 3014687)) (CTree.split 7 (CTree.leaf 3145761) (CTree.split 8 (CTree.leaf 3276835) (CTree.leaf 124616867648590025338348539891941386))))) (CTree.split 13 (CTree.split 11 (CTree.split 10 (CTree.leaf 1245197) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 1245199) (CTree.leaf 1376271))) (CTree.split 15 (CTree.split 14 (CTree.leaf 1245201) (CTree.leaf 1376273)) (CTree.split 16 (CTree.leaf 1507347) (CTree.split 17 (CTree.leaf 1638419) (CTree.leaf 1507349)))))) (CTree.split 27 (CTree.split 22 (CTree.split 20 (CTree.split 19 (CTree.leaf 1638421) (CTree.leaf 36268291102902515952648196)) (CTree.split 21 (CTree.leaf 36268291102902515953041410) (CTree.leaf 176540628522817109866870514379522056))) (CTree.split 24 (CTree.split 23 (CTree.leaf 2686981) (CTree.leaf 2686983)) (CTree.split 25 (CTree.leaf 2424843) (CTree.split 26 (CTree.leaf 2949131) (CTree.leaf 3080203))))) (CTree.split 32 (CTree.split 29 (CTree.split 28 (CTree.leaf 2949133) (CTree.leaf 3080205)) (CTree.split 30 (CTree.leaf 2424847) (CTree.split 31 (CTree.leaf 2949135) (CTree.leaf 3080207)))) (CTree.split 34 (CTree.split 33 (CTree.leaf 2424849) (CTree.leaf 2949137)) (CTree.split 35 (CTree.leaf 3080209) (CTree.split 36 (CTree.leaf 2424851) (CTree.leaf 2555923))))))) (CTree.split 56 (CTree.split 46 (CTree.split 41 (CTree.split 39 (CTree.split 38 (CTree.leaf 2818067) (CTree.leaf 2949139)) (CTree.split 40 (CTree.leaf 3080211) (CTree.leaf 3211283))) (CTree.split 43 (CTree.split 42 (CTree.leaf 3342355) (CTree.leaf 2424853)) (CTree.split 44 (CTree.leaf 2555925) (CTree.split 45 (CTree.leaf 2818069) (CTree.leaf 2949141))))) (CTree.split 51 (CTree.split 48 (CTree.split 47 (CTree.leaf 3080213) (CTree.leaf 3211285)) (CTree.split 49 (CTree.leaf 3342357) (CTree.split 50 (CTree.leaf 2424855) (CTree.leaf 2949143)))) (CTree.split 53 (CTree.split 52 (CTree.leaf 3080215) (CTree.leaf 2424857)) (CTree.split 54 (CTree.leaf 2949145) (CTree.split 55 (CTree.leaf 3080217) (CTree.leaf 103080656915)))))) (CTree.split 65 (CTree.split 60 (CTree.split 58 (CTree.split 57 (CTree.leaf 2418073008602512426008598) (CTree.leaf 36896865975990485015)) (CTree.split 59 (CTree.leaf 221369373254075154454) (CTree.leaf 3377828569677852))) (CTree.split 62 (CTree.split 61 (CTree.leaf 128850853900) (CTree.leaf 1966108)) (CTree.split 63 (CTree.leaf 45) (CTree.split 64 (CTree.leaf 29) (CTree.leaf 30))))) (CTree.split 70 (CTree.split 67 (CTree.split 66 (CTree.leaf 46) (CTree.leaf 11)) (CTree.split 68 (CTree.leaf 13) (CTree.split 69 (CTree.leaf 15) (CTree.leaf 17)))) (CTree.split 72 (CTree.split 71 (CTree.leaf 19) (CTree.leaf 21)) (CTree.split 73 (CTree.leaf 23) (CTree.split 74 (CTree.leaf 25) (CTree.leaf 0))))))))
private def W3_Q_10_dbTree : CTree := W3_Q_10_ct0
private noncomputable def W3_Q_10_db (i : ℕ) : ℕ := W3_Q_10_dbTree.get i

private def W3_Q_10_hp0 : List ℕ := [35352649233672343506070538176851108981782212220168737013104652, 38870648905109037398592240368315670783879096079401503997231724729365168184, 23089763057680, 24211372487482540089, 61866042, 13792537327449468148982045691179101072927832855916052540, 26584590339340528232891690205960994877, 13153590001060961990783271645658528329825456750618, 5242943, 65011776, 6291521, 28311618, 30408770, 33554498, 36700226, 41943106, 49283138, 54526018, 57671746, 13153617877021703202928421006108491452985379913798]
private def W3_Q_10_hints : List ℕ := W3_Q_10_hp0

private lemma W3_Q_10_hU : checkValidSubU capC W3_Q_10_U = true := by decide +kernel
private lemma W3_Q_10_hGuards : W3_Q_10_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_Q_10_U gs A0) = true := by decide +kernel
private lemma W3_Q_10_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_Q_10_U W3_Q_10_fb capSep2 W3_Q_10_guards W3_Q_10_childEdges W3_Q_10_varOf W3_Q_10_db 0 55 = true := by decide +kernel
private lemma W3_Q_10_hEmpty : clauseOf W3_Q_10_db (75 - 1) = [] := by decide +kernel
private lemma W3_Q_10_hReplay : checkR W3_Q_10_db 55 W3_Q_10_hints = true := by decide +kernel
private lemma W3_Q_10_hHlen : W3_Q_10_hints.length = 20 := by decide +kernel
private lemma W3_Q_10_hCov : checkSubgraphCovers capC capNbrs W3_Q_10_U W3_Q_10_fb edges_W3_Q_10 = true := by decide +kernel
theorem thm_W3_Q_10 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_Q_10 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_Q_10_U W3_Q_10_fb edges_W3_Q_10 (valOfSubForest capC W3_Q_10_varOf) W3_Q_10_db 55 75 (by decide) W3_Q_10_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_Q_10_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_Q_10_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_Q_11 par hrim hnoA
      · exact thm_W3_bay_10 par hrim hnoA
      · exact thm_W3_bt_10 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_Q_10_U W3_Q_10_fb capSep2 W3_Q_10_guards W3_Q_10_childEdges W3_Q_10_varOf W3_Q_10_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_Q_10_hU hSep2 W3_Q_10_hGuards hrim hnoA hnoExit hCh 55 0 W3_Q_10_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_Q_10_db W3_Q_10_hints 55 W3_Q_10_hReplay h0
    intro j hj; exact hUp j (by rw [W3_Q_10_hHlen]; omega)
  · exact W3_Q_10_hEmpty

private def W3_bay_9_U : List (Fin 531) := [333, 334, 335]
private def W3_bay_9_fb : List (Fin 531 × Fin 531) := [(333, 298), (334, 299), (335, 4), (335, 298), (335, 299)]
private def W3_bay_9_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_9_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_9_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 333 282)) (BitTree.node (some (mkVarP 333 335)) (BitTree.node (some (mkVarP 335 333)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 334 333)) (BitTree.node (some (mkVarD 335 333)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 333 334)) (BitTree.node (some (mkVarP 334 282)) (BitTree.node (some (mkVarP 335 334)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 334 335)) (BitTree.node (some (mkVarD 335 334)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_9_varTree : BitTree (Option (SubVar capC)) := W3_bay_9_varTree_s0

private def W3_bay_9_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_9_varTree.getD vid none

private def W3_bay_9_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_9_dbTree : CTree := W3_bay_9_ct0
private noncomputable def W3_bay_9_db (i : ℕ) : ℕ := W3_bay_9_dbTree.get i

private def W3_bay_9_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_9_hints : List ℕ := W3_bay_9_hp0

private lemma W3_bay_9_hU : checkValidSubU capC W3_bay_9_U = true := by decide +kernel
private lemma W3_bay_9_hGuards : W3_bay_9_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_9_U gs A0) = true := by decide +kernel
private lemma W3_bay_9_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_9_U W3_bay_9_fb capSep2 W3_bay_9_guards W3_bay_9_childEdges W3_bay_9_varOf W3_bay_9_db 0 11 = true := by decide +kernel
private lemma W3_bay_9_hEmpty : clauseOf W3_bay_9_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_9_hReplay : checkR W3_bay_9_db 11 W3_bay_9_hints = true := by decide +kernel
private lemma W3_bay_9_hHlen : W3_bay_9_hints.length = 8 := by decide +kernel
private lemma W3_bay_9_hCov : checkSubgraphCovers capC capNbrs W3_bay_9_U W3_bay_9_fb edges_W3_bay_9 = true := by decide +kernel
theorem thm_W3_bay_9 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_9 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_9_U W3_bay_9_fb edges_W3_bay_9 (valOfSubForest capC W3_bay_9_varOf) W3_bay_9_db 11 19 (by decide) W3_bay_9_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_9_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_9_U W3_bay_9_fb capSep2 W3_bay_9_guards W3_bay_9_childEdges W3_bay_9_varOf W3_bay_9_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_9_hU hSep2 W3_bay_9_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_9_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_9_db W3_bay_9_hints 11 W3_bay_9_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_9_hHlen]; omega)
  · exact W3_bay_9_hEmpty

private def W3_bt_9_U : List (Fin 531) := [282, 333, 334, 335]
private def W3_bt_9_fb : List (Fin 531 × Fin 531) := [(282, 298), (282, 299), (333, 298), (334, 299), (335, 4), (335, 298), (335, 299)]
private def W3_bt_9_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_9_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_9_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 333 282)) (BitTree.node (some (mkVarP 333 335)) (BitTree.node (some (mkVarP 335 333)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 334 333)) (BitTree.node (some (mkVarD 335 333)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 333 334)) (BitTree.node (some (mkVarP 334 282)) (BitTree.node (some (mkVarP 335 334)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 334 335)) (BitTree.node (some (mkVarD 335 334)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_9_varTree : BitTree (Option (SubVar capC)) := W3_bt_9_varTree_s0

private def W3_bt_9_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_9_varTree.getD vid none

private def W3_bt_9_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_9_dbTree : CTree := W3_bt_9_ct0
private noncomputable def W3_bt_9_db (i : ℕ) : ℕ := W3_bt_9_dbTree.get i

private def W3_bt_9_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_9_hints : List ℕ := W3_bt_9_hp0

private lemma W3_bt_9_hU : checkValidSubU capC W3_bt_9_U = true := by decide +kernel
private lemma W3_bt_9_hGuards : W3_bt_9_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_9_U gs A0) = true := by decide +kernel
private lemma W3_bt_9_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_9_U W3_bt_9_fb capSep2 W3_bt_9_guards W3_bt_9_childEdges W3_bt_9_varOf W3_bt_9_db 0 11 = true := by decide +kernel
private lemma W3_bt_9_hEmpty : clauseOf W3_bt_9_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_9_hReplay : checkR W3_bt_9_db 11 W3_bt_9_hints = true := by decide +kernel
private lemma W3_bt_9_hHlen : W3_bt_9_hints.length = 8 := by decide +kernel
private lemma W3_bt_9_hCov : checkSubgraphCovers capC capNbrs W3_bt_9_U W3_bt_9_fb edges_W3_bt_9 = true := by decide +kernel
theorem thm_W3_bt_9 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_9 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_9_U W3_bt_9_fb edges_W3_bt_9 (valOfSubForest capC W3_bt_9_varOf) W3_bt_9_db 11 19 (by decide) W3_bt_9_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_9_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_9_U W3_bt_9_fb capSep2 W3_bt_9_guards W3_bt_9_childEdges W3_bt_9_varOf W3_bt_9_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_9_hU hSep2 W3_bt_9_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_9_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_9_db W3_bt_9_hints 11 W3_bt_9_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_9_hHlen]; omega)
  · exact W3_bt_9_hEmpty

private def W3_Q_9_U : List (Fin 531) := [282, 283, 284, 285, 286, 287, 288, 289, 299, 300, 301, 302, 303, 304, 305, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356]
private def W3_Q_9_fb : List (Fin 531 × Fin 531) := [(282, 298), (289, 4), (299, 4), (300, 4), (301, 4), (302, 4), (303, 4), (304, 4), (305, 4), (333, 298), (335, 4), (335, 298), (355, 4), (356, 4)]
private def W3_Q_9_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_Q_9_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_Q_10, edges_W3_bay_9, edges_W3_bt_9]

private def W3_Q_9_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 282 299)) (BitTree.node (some (mkVarP 282 334)) (BitTree.node (some (mkVarP 299 283)) (BitTree.node (some (mkVarP 335 299)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 338 299)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 299 336)) (BitTree.node (some (mkVarD 300 299)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 299 272)) (BitTree.node (some (mkVarP 299 334)) (BitTree.node (some (mkVarP 338 299)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 300 299)) (BitTree.node (some (mkVarD 335 299)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 282 333)) (BitTree.node (some (mkVarP 283 299)) (BitTree.node (some (mkVarP 299 300)) (BitTree.node (some (mkVarP 336 299)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 299 338)) (BitTree.node (some (mkVarD 334 299)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 299 282)) (BitTree.node (some (mkVarP 299 335)) (BitTree.node (some (mkVarD 283 299)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 334 299)) (BitTree.node (some (mkVarD 336 299)) BitTree.empty BitTree.empty) BitTree.empty))))
private def W3_Q_9_varTree : BitTree (Option (SubVar capC)) := W3_Q_9_varTree_s0

private def W3_Q_9_varOf (vid : ℕ) : Option (SubVar capC) := W3_Q_9_varTree.getD vid none

private def W3_Q_9_ct0 : CTree := (CTree.split 33 (CTree.split 16 (CTree.split 8 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 2359305) (CTree.leaf 2490395)) (CTree.split 3 (CTree.leaf 2621469) (CTree.leaf 2752543))) (CTree.split 6 (CTree.split 5 (CTree.leaf 2883617) (CTree.leaf 3014691)) (CTree.split 7 (CTree.leaf 124616867648590025338348539891941386) (CTree.leaf 327683)))) (CTree.split 12 (CTree.split 10 (CTree.split 9 (CTree.leaf 458755) (CTree.leaf 983053)) (CTree.split 11 (CTree.leaf 1114125) (CTree.leaf 1507341))) (CTree.split 14 (CTree.split 13 (CTree.leaf 1638413) (CTree.leaf 1245199)) (CTree.split 15 (CTree.leaf 1376271) (CTree.leaf 1245201))))) (CTree.split 24 (CTree.split 20 (CTree.split 18 (CTree.split 17 (CTree.leaf 1376273) (CTree.leaf 1507347)) (CTree.split 19 (CTree.leaf 1638419) (CTree.leaf 1507349))) (CTree.split 22 (CTree.split 21 (CTree.leaf 1638421) (CTree.leaf 36268291102902515952648196)) (CTree.split 23 (CTree.leaf 36268291102902515953041410) (CTree.leaf 176540628522817109866870514379522056)))) (CTree.split 28 (CTree.split 26 (CTree.split 25 (CTree.leaf 2686987) (CTree.leaf 2818059)) (CTree.split 27 (CTree.leaf 2424845) (CTree.leaf 2555917))) (CTree.split 30 (CTree.split 29 (CTree.leaf 2949133) (CTree.leaf 3080205)) (CTree.split 31 (CTree.leaf 2686991) (CTree.split 32 (CTree.leaf 2818063) (CTree.leaf 2686993))))))) (CTree.split 49 (CTree.split 41 (CTree.split 37 (CTree.split 35 (CTree.split 34 (CTree.leaf 2818065) (CTree.leaf 2424851)) (CTree.split 36 (CTree.leaf 2555923) (CTree.leaf 2949139))) (CTree.split 39 (CTree.split 38 (CTree.leaf 3080211) (CTree.leaf 2424853)) (CTree.split 40 (CTree.leaf 2555925) (CTree.leaf 2949141)))) (CTree.split 45 (CTree.split 43 (CTree.split 42 (CTree.leaf 3080213) (CTree.leaf 2686999)) (CTree.split 44 (CTree.leaf 2818071) (CTree.leaf 2687001))) (CTree.split 47 (CTree.split 46 (CTree.leaf 2818073) (CTree.leaf 3080235)) (CTree.split 48 (CTree.leaf 368943325800802549788) (CTree.leaf 8444326612041740))))) (CTree.split 57 (CTree.split 53 (CTree.split 51 (CTree.split 50 (CTree.leaf 47) (CTree.leaf 35)) (CTree.split 52 (CTree.leaf 85900525580) (CTree.leaf 13))) (CTree.split 55 (CTree.split 54 (CTree.leaf 19) (CTree.leaf 20)) (CTree.split 56 (CTree.leaf 15) (CTree.leaf 17)))) (CTree.split 61 (CTree.split 59 (CTree.split 58 (CTree.leaf 23) (CTree.leaf 25)) (CTree.split 60 (CTree.leaf 37) (CTree.leaf 39))) (CTree.split 63 (CTree.split 62 (CTree.leaf 45) (CTree.leaf 9)) (CTree.split 64 (CTree.leaf 27) (CTree.split 65 (CTree.leaf 33) (CTree.leaf 0))))))))
private def W3_Q_9_dbTree : CTree := W3_Q_9_ct0
private noncomputable def W3_Q_9_db (i : ℕ) : ℕ := W3_Q_9_dbTree.get i

private def W3_Q_9_hp0 : List ℕ := [10230575576017252277882021136027785823409858936874, 25364282996963672087, 9756635839671466961340559067742622383603760, 62114884246940706488751205908510, 6291506, 9756637168900730398065587173488412661383217, 40439928035419245979495174175525418083389718296051707807103149146163, 40439928035419245979495185325908651182808780446281745022040022188083, 57174660218934, 15728695, 17825847, 20971575, 22020151, 40894519, 41943095, 42991671, 1048636, 2097213, 5242942, 35076110379641427193269809249950035705615700983872]
private def W3_Q_9_hints : List ℕ := W3_Q_9_hp0

private lemma W3_Q_9_hU : checkValidSubU capC W3_Q_9_U = true := by decide +kernel
private lemma W3_Q_9_hGuards : W3_Q_9_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_Q_9_U gs A0) = true := by decide +kernel
private lemma W3_Q_9_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_Q_9_U W3_Q_9_fb capSep2 W3_Q_9_guards W3_Q_9_childEdges W3_Q_9_varOf W3_Q_9_db 0 46 = true := by decide +kernel
private lemma W3_Q_9_hEmpty : clauseOf W3_Q_9_db (66 - 1) = [] := by decide +kernel
private lemma W3_Q_9_hReplay : checkR W3_Q_9_db 46 W3_Q_9_hints = true := by decide +kernel
private lemma W3_Q_9_hHlen : W3_Q_9_hints.length = 20 := by decide +kernel
private lemma W3_Q_9_hCov : checkSubgraphCovers capC capNbrs W3_Q_9_U W3_Q_9_fb edges_W3_Q_9 = true := by decide +kernel
theorem thm_W3_Q_9 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_Q_9 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_Q_9_U W3_Q_9_fb edges_W3_Q_9 (valOfSubForest capC W3_Q_9_varOf) W3_Q_9_db 46 66 (by decide) W3_Q_9_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_Q_9_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_Q_9_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_Q_10 par hrim hnoA
      · exact thm_W3_bay_9 par hrim hnoA
      · exact thm_W3_bt_9 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_Q_9_U W3_Q_9_fb capSep2 W3_Q_9_guards W3_Q_9_childEdges W3_Q_9_varOf W3_Q_9_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_Q_9_hU hSep2 W3_Q_9_hGuards hrim hnoA hnoExit hCh 46 0 W3_Q_9_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_Q_9_db W3_Q_9_hints 46 W3_Q_9_hReplay h0
    intro j hj; exact hUp j (by rw [W3_Q_9_hHlen]; omega)
  · exact W3_Q_9_hEmpty

private def W3_bay_8_U : List (Fin 531) := [330, 331, 332]
private def W3_bay_8_fb : List (Fin 531 × Fin 531) := [(330, 297), (331, 298), (332, 4), (332, 297), (332, 298)]
private def W3_bay_8_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_8_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_8_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 330 281)) (BitTree.node (some (mkVarP 330 332)) (BitTree.node (some (mkVarP 332 330)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 331 330)) (BitTree.node (some (mkVarD 332 330)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 330 331)) (BitTree.node (some (mkVarP 331 281)) (BitTree.node (some (mkVarP 332 331)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 331 332)) (BitTree.node (some (mkVarD 332 331)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_8_varTree : BitTree (Option (SubVar capC)) := W3_bay_8_varTree_s0

private def W3_bay_8_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_8_varTree.getD vid none

private def W3_bay_8_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_8_dbTree : CTree := W3_bay_8_ct0
private noncomputable def W3_bay_8_db (i : ℕ) : ℕ := W3_bay_8_dbTree.get i

private def W3_bay_8_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_8_hints : List ℕ := W3_bay_8_hp0

private lemma W3_bay_8_hU : checkValidSubU capC W3_bay_8_U = true := by decide +kernel
private lemma W3_bay_8_hGuards : W3_bay_8_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_8_U gs A0) = true := by decide +kernel
private lemma W3_bay_8_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_8_U W3_bay_8_fb capSep2 W3_bay_8_guards W3_bay_8_childEdges W3_bay_8_varOf W3_bay_8_db 0 11 = true := by decide +kernel
private lemma W3_bay_8_hEmpty : clauseOf W3_bay_8_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_8_hReplay : checkR W3_bay_8_db 11 W3_bay_8_hints = true := by decide +kernel
private lemma W3_bay_8_hHlen : W3_bay_8_hints.length = 8 := by decide +kernel
private lemma W3_bay_8_hCov : checkSubgraphCovers capC capNbrs W3_bay_8_U W3_bay_8_fb edges_W3_bay_8 = true := by decide +kernel
theorem thm_W3_bay_8 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_8 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_8_U W3_bay_8_fb edges_W3_bay_8 (valOfSubForest capC W3_bay_8_varOf) W3_bay_8_db 11 19 (by decide) W3_bay_8_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_8_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_8_U W3_bay_8_fb capSep2 W3_bay_8_guards W3_bay_8_childEdges W3_bay_8_varOf W3_bay_8_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_8_hU hSep2 W3_bay_8_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_8_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_8_db W3_bay_8_hints 11 W3_bay_8_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_8_hHlen]; omega)
  · exact W3_bay_8_hEmpty

private def W3_bt_16_U : List (Fin 531) := [289, 354, 355, 356]
private def W3_bt_16_fb : List (Fin 531 × Fin 531) := [(289, 4), (289, 305), (354, 305), (355, 4), (356, 4), (356, 305)]
private def W3_bt_16_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_16_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_16_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 354 289)) (BitTree.node (some (mkVarP 354 356)) (BitTree.node (some (mkVarP 356 354)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 355 354)) (BitTree.node (some (mkVarD 356 354)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 354 355)) (BitTree.node (some (mkVarP 355 289)) (BitTree.node (some (mkVarP 356 355)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 355 356)) (BitTree.node (some (mkVarD 356 355)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_16_varTree : BitTree (Option (SubVar capC)) := W3_bt_16_varTree_s0

private def W3_bt_16_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_16_varTree.getD vid none

private def W3_bt_16_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_16_dbTree : CTree := W3_bt_16_ct0
private noncomputable def W3_bt_16_db (i : ℕ) : ℕ := W3_bt_16_dbTree.get i

private def W3_bt_16_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_16_hints : List ℕ := W3_bt_16_hp0

private lemma W3_bt_16_hU : checkValidSubU capC W3_bt_16_U = true := by decide +kernel
private lemma W3_bt_16_hGuards : W3_bt_16_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_16_U gs A0) = true := by decide +kernel
private lemma W3_bt_16_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_16_U W3_bt_16_fb capSep2 W3_bt_16_guards W3_bt_16_childEdges W3_bt_16_varOf W3_bt_16_db 0 11 = true := by decide +kernel
private lemma W3_bt_16_hEmpty : clauseOf W3_bt_16_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_16_hReplay : checkR W3_bt_16_db 11 W3_bt_16_hints = true := by decide +kernel
private lemma W3_bt_16_hHlen : W3_bt_16_hints.length = 8 := by decide +kernel
private lemma W3_bt_16_hCov : checkSubgraphCovers capC capNbrs W3_bt_16_U W3_bt_16_fb edges_W3_bt_16 = true := by decide +kernel
theorem thm_W3_bt_16 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_16 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_16_U W3_bt_16_fb edges_W3_bt_16 (valOfSubForest capC W3_bt_16_varOf) W3_bt_16_db 11 19 (by decide) W3_bt_16_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_16_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_16_U W3_bt_16_fb capSep2 W3_bt_16_guards W3_bt_16_childEdges W3_bt_16_varOf W3_bt_16_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_16_hU hSep2 W3_bt_16_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_16_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_16_db W3_bt_16_hints 11 W3_bt_16_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_16_hHlen]; omega)
  · exact W3_bt_16_hEmpty

end Durer.Champions.Tet2116LowAngle

end
