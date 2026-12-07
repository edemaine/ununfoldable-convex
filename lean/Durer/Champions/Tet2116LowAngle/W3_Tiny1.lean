module

public import Durer.AsymptoticCapBridge.HierLrat
public import Durer.Champions.Tet2116LowAngle.BaseData
public import Durer.Champions.Tet2116LowAngle.GeomData
public import Durer.Champions.Tet2116LowAngle.KapData
public import Durer.Champions.Tet2116LowAngle.GeomCert
public import Durer.Champions.Tet2116LowAngle.KapCert
public import Durer.Champions.Tet2116LowAngle.EdgeDefs
public import Durer.Champions.Tet2116LowAngle.W3_Tiny0

public section

namespace Durer.Champions.Tet2116LowAngle

open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private def W3_bt_3_U : List (Fin 531) := [276, 315, 316, 317]
private def W3_bt_3_fb : List (Fin 531 × Fin 531) := [(276, 292), (276, 293), (315, 292), (316, 293), (317, 292), (317, 293)]
private def W3_bt_3_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_3_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_3_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 315 276)) (BitTree.node (some (mkVarP 315 317)) (BitTree.node (some (mkVarP 317 315)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 316 315)) (BitTree.node (some (mkVarD 317 315)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 315 316)) (BitTree.node (some (mkVarP 316 276)) (BitTree.node (some (mkVarP 317 316)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 316 317)) (BitTree.node (some (mkVarD 317 316)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_3_varTree : BitTree (Option (SubVar capC)) := W3_bt_3_varTree_s0

private def W3_bt_3_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_3_varTree.getD vid none

private def W3_bt_3_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_3_dbTree : CTree := W3_bt_3_ct0
private noncomputable def W3_bt_3_db (i : ℕ) : ℕ := W3_bt_3_dbTree.get i

private def W3_bt_3_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_3_hints : List ℕ := W3_bt_3_hp0

private lemma W3_bt_3_hU : checkValidSubU capC W3_bt_3_U = true := by decide +kernel
private lemma W3_bt_3_hGuards : W3_bt_3_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_3_U gs A0) = true := by decide +kernel
private lemma W3_bt_3_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_3_U W3_bt_3_fb capSep2 W3_bt_3_guards W3_bt_3_childEdges W3_bt_3_varOf W3_bt_3_db 0 11 = true := by decide +kernel
private lemma W3_bt_3_hEmpty : clauseOf W3_bt_3_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_3_hReplay : checkR W3_bt_3_db 11 W3_bt_3_hints = true := by decide +kernel
private lemma W3_bt_3_hHlen : W3_bt_3_hints.length = 8 := by decide +kernel
private lemma W3_bt_3_hCov : checkSubgraphCovers capC capNbrs W3_bt_3_U W3_bt_3_fb edges_W3_bt_3 = true := by decide +kernel
theorem thm_W3_bt_3 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_3 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_3_U W3_bt_3_fb edges_W3_bt_3 (valOfSubForest capC W3_bt_3_varOf) W3_bt_3_db 11 19 (by decide) W3_bt_3_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_3_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_3_U W3_bt_3_fb capSep2 W3_bt_3_guards W3_bt_3_childEdges W3_bt_3_varOf W3_bt_3_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_3_hU hSep2 W3_bt_3_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_3_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_3_db W3_bt_3_hints 11 W3_bt_3_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_3_hHlen]; omega)
  · exact W3_bt_3_hEmpty

private def W3_P_3_U : List (Fin 531) := [273, 274, 275, 276, 290, 291, 292, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317]
private def W3_P_3_fb : List (Fin 531 × Fin 531) := [(273, 4), (276, 293), (290, 4), (291, 4), (292, 4), (292, 293), (306, 4), (308, 4), (316, 293), (317, 293)]
private def W3_P_3_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_P_3_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_I0_L3, edges_W3_bt_3]

private def W3_P_3_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 275 292)) (BitTree.node (some (mkVarP 291 292)) (BitTree.node (some (mkVarP 292 291)) (BitTree.node (some (mkVarP 316 276)) (BitTree.node (some (mkVarD 316 276)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 276 316)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 292 317)) (BitTree.node (some (mkVarP 317 315)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 292 317)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 292 275)) (BitTree.node (some (mkVarP 292 314)) (BitTree.node (some (mkVarP 316 317)) (BitTree.node (some (mkVarD 317 316)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 291 316)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 314 292)) (BitTree.node (some (mkVarD 275 292)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 314 292)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 276 292)) (BitTree.node (some (mkVarP 292 184)) (BitTree.node (some (mkVarP 292 313)) (BitTree.node (some (mkVarP 316 315)) (BitTree.node (some (mkVarD 317 292)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 291 292)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 313 292)) (BitTree.node (some (mkVarP 317 316)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 313 292)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 292 276)) (BitTree.node (some (mkVarP 292 315)) (BitTree.node (some (mkVarP 317 292)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 292 316)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 315 292)) (BitTree.node (some (mkVarD 276 292)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 315 292)) BitTree.empty BitTree.empty)))))
private def W3_P_3_varTree : BitTree (Option (SubVar capC)) := W3_P_3_varTree_s0

private def W3_P_3_varOf (vid : ℕ) : Option (SubVar capC) := W3_P_3_varTree.getD vid none

private def W3_P_3_ct0 : CTree := (CTree.split 48 (CTree.split 24 (CTree.split 12 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 4128815) (CTree.split 2 (CTree.leaf 2752515) (CTree.leaf 2883589))) (CTree.split 4 (CTree.leaf 3145735) (CTree.split 5 (CTree.leaf 3538967) (CTree.leaf 3670041)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 3801115) (CTree.split 8 (CTree.leaf 3932189) (CTree.leaf 4063263))) (CTree.split 10 (CTree.leaf 4194341) (CTree.split 11 (CTree.leaf 4325417) (CTree.leaf 214751838215))))) (CTree.split 18 (CTree.split 15 (CTree.split 13 (CTree.leaf 3473417) (CTree.split 14 (CTree.leaf 227636281357) (CTree.leaf 227636543503))) (CTree.split 16 (CTree.leaf 114232115472777453019331995833597960) (CTree.split 17 (CTree.leaf 146030985246) (CTree.leaf 171801182244)))) (CTree.split 21 (CTree.split 19 (CTree.leaf 851979) (CTree.split 20 (CTree.leaf 1376267) (CTree.leaf 1507339))) (CTree.split 22 (CTree.leaf 983053) (CTree.split 23 (CTree.leaf 1114125) (CTree.leaf 1245197)))))) (CTree.split 36 (CTree.split 30 (CTree.split 27 (CTree.split 25 (CTree.leaf 1376271) (CTree.split 26 (CTree.leaf 1376273) (CTree.leaf 1507345))) (CTree.split 28 (CTree.leaf 1376275) (CTree.split 29 (CTree.leaf 1507347) (CTree.leaf 43521846021153249544634372)))) (CTree.split 33 (CTree.split 31 (CTree.leaf 135001619819566820590804346736082946) (CTree.split 32 (CTree.leaf 4128773) (CTree.leaf 2818057))) (CTree.split 34 (CTree.leaf 3211273) (CTree.split 35 (CTree.leaf 3735561) (CTree.leaf 3866633))))) (CTree.split 42 (CTree.split 39 (CTree.split 37 (CTree.leaf 2949131) (CTree.split 38 (CTree.leaf 3997707) (CTree.leaf 4259851))) (CTree.split 40 (CTree.leaf 2818061) (CTree.split 41 (CTree.leaf 3211277) (CTree.leaf 3735565)))) (CTree.split 45 (CTree.split 43 (CTree.leaf 3866637) (CTree.split 44 (CTree.leaf 2949135) (CTree.leaf 3997711))) (CTree.split 46 (CTree.leaf 4259855) (CTree.split 47 (CTree.leaf 2949137) (CTree.leaf 3997713))))))) (CTree.split 72 (CTree.split 60 (CTree.split 54 (CTree.split 51 (CTree.split 49 (CTree.leaf 4259857) (CTree.split 50 (CTree.leaf 2949139) (CTree.leaf 3997715))) (CTree.split 52 (CTree.leaf 4259859) (CTree.split 53 (CTree.leaf 2818069) (CTree.leaf 3211285)))) (CTree.split 57 (CTree.split 55 (CTree.leaf 3735573) (CTree.split 56 (CTree.leaf 3866645) (CTree.leaf 4259861))) (CTree.split 58 (CTree.leaf 2818071) (CTree.split 59 (CTree.leaf 3735575) (CTree.leaf 3866647))))) (CTree.split 66 (CTree.split 63 (CTree.split 61 (CTree.leaf 4259863) (CTree.split 62 (CTree.leaf 3342367) (CTree.leaf 223342690335))) (CTree.split 64 (CTree.leaf 4390945) (CTree.split 65 (CTree.leaf 4390947) (CTree.leaf 3604517)))) (CTree.split 69 (CTree.split 67 (CTree.leaf 3604519) (CTree.split 68 (CTree.leaf 4390977) (CTree.leaf 287764250644))) (CTree.split 70 (CTree.leaf 4390933) (CTree.split 71 (CTree.leaf 67) (CTree.leaf 41)))))) (CTree.split 84 (CTree.split 78 (CTree.split 75 (CTree.split 73 (CTree.leaf 55) (CTree.split 74 (CTree.leaf 23) (CTree.leaf 24178848438189570023620657))) (CTree.split 76 (CTree.leaf 24178848438189570023620651) (CTree.split 77 (CTree.leaf 24178848438189570023620665) (CTree.leaf 332045897012299563018)))) (CTree.split 81 (CTree.split 79 (CTree.leaf 1310731) (CTree.split 80 (CTree.leaf 1310735) (CTree.leaf 1310737))) (CTree.split 82 (CTree.leaf 2814835667370000) (CTree.split 83 (CTree.leaf 20) (CTree.leaf 11))))) (CTree.split 90 (CTree.split 87 (CTree.split 85 (CTree.leaf 15) (CTree.split 86 (CTree.leaf 17) (CTree.leaf 19))) (CTree.split 88 (CTree.leaf 43) (CTree.split 89 (CTree.leaf 49) (CTree.leaf 57)))) (CTree.split 93 (CTree.split 91 (CTree.leaf 59) (CTree.split 92 (CTree.leaf 3) (CTree.leaf 7))) (CTree.split 94 (CTree.leaf 25) (CTree.split 95 (CTree.leaf 27) (CTree.leaf 0))))))))
private def W3_P_3_dbTree : CTree := W3_P_3_ct0
private noncomputable def W3_P_3_db (i : ℕ) : ℕ := W3_P_3_dbTree.get i

private def W3_P_3_hp0 : List ℕ := [32592694124259805627029019405327987440619127176826819358790859082803858030664360260987256897, 37576795551465710169378014304257851813971786754896808237139764820229081134395505346120996225823689414075744324, 66215612372811702912707076943923871934684726431646696409108088814028735751264637133970022273646657, 72804835744214841235493086375971595508991474835470042290435823867185531025487337652452102536522105155667099712, 11534407, 20752660750271512648, 5242953, 18446789153721942090, 18446788054209265738, 18446790253234618442, 26960015765541712780950590059308619882698402693098062169000507342922, 43845063057903470455519286717131105684271093776458, 43845063057903470455519295179619913444904149188682, 43845063057903470455519298806400831056604029780042, 45974880841004189436366608068175985291615441121607417930, 94539652438287188047, 20971603, 26214483, 27263059, 29360211, 55574611, 56623187, 57671763, 58720339, 2097240, 4194393, 6291546, 7340123, 45306669230078512920181308343615683436223768035422]
private def W3_P_3_hints : List ℕ := W3_P_3_hp0

private lemma W3_P_3_hU : checkValidSubU capC W3_P_3_U = true := by decide +kernel
private lemma W3_P_3_hGuards : W3_P_3_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_P_3_U gs A0) = true := by decide +kernel
private lemma W3_P_3_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_P_3_U W3_P_3_fb capSep2 W3_P_3_guards W3_P_3_childEdges W3_P_3_varOf W3_P_3_db 0 67 = true := by decide +kernel
private lemma W3_P_3_hEmpty : clauseOf W3_P_3_db (96 - 1) = [] := by decide +kernel
private lemma W3_P_3_hReplay : checkR W3_P_3_db 67 W3_P_3_hints = true := by decide +kernel
private lemma W3_P_3_hHlen : W3_P_3_hints.length = 29 := by decide +kernel
private lemma W3_P_3_hCov : checkSubgraphCovers capC capNbrs W3_P_3_U W3_P_3_fb edges_W3_P_3 = true := by decide +kernel
theorem thm_W3_P_3 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_P_3 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_P_3_U W3_P_3_fb edges_W3_P_3 (valOfSubForest capC W3_P_3_varOf) W3_P_3_db 67 96 (by decide) W3_P_3_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_P_3_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_P_3_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W3_I0_L3 par hrim hnoA
      · exact thm_W3_bt_3 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_P_3_U W3_P_3_fb capSep2 W3_P_3_guards W3_P_3_childEdges W3_P_3_varOf W3_P_3_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_P_3_hU hSep2 W3_P_3_hGuards hrim hnoA hnoExit hCh 67 0 W3_P_3_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_P_3_db W3_P_3_hints 67 W3_P_3_hReplay h0
    intro j hj; exact hUp j (by rw [W3_P_3_hHlen]; omega)
  · exact W3_P_3_hEmpty

private def W3_bt_4_U : List (Fin 531) := [277, 318, 319, 320]
private def W3_bt_4_fb : List (Fin 531 × Fin 531) := [(277, 293), (277, 294), (318, 293), (319, 294), (320, 293), (320, 294)]
private def W3_bt_4_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_4_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_4_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 318 277)) (BitTree.node (some (mkVarP 318 320)) (BitTree.node (some (mkVarP 320 318)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 319 318)) (BitTree.node (some (mkVarD 320 318)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 318 319)) (BitTree.node (some (mkVarP 319 277)) (BitTree.node (some (mkVarP 320 319)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 319 320)) (BitTree.node (some (mkVarD 320 319)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_4_varTree : BitTree (Option (SubVar capC)) := W3_bt_4_varTree_s0

private def W3_bt_4_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_4_varTree.getD vid none

private def W3_bt_4_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_4_dbTree : CTree := W3_bt_4_ct0
private noncomputable def W3_bt_4_db (i : ℕ) : ℕ := W3_bt_4_dbTree.get i

private def W3_bt_4_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_4_hints : List ℕ := W3_bt_4_hp0

private lemma W3_bt_4_hU : checkValidSubU capC W3_bt_4_U = true := by decide +kernel
private lemma W3_bt_4_hGuards : W3_bt_4_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_4_U gs A0) = true := by decide +kernel
private lemma W3_bt_4_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_4_U W3_bt_4_fb capSep2 W3_bt_4_guards W3_bt_4_childEdges W3_bt_4_varOf W3_bt_4_db 0 11 = true := by decide +kernel
private lemma W3_bt_4_hEmpty : clauseOf W3_bt_4_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_4_hReplay : checkR W3_bt_4_db 11 W3_bt_4_hints = true := by decide +kernel
private lemma W3_bt_4_hHlen : W3_bt_4_hints.length = 8 := by decide +kernel
private lemma W3_bt_4_hCov : checkSubgraphCovers capC capNbrs W3_bt_4_U W3_bt_4_fb edges_W3_bt_4 = true := by decide +kernel
theorem thm_W3_bt_4 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_4 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_4_U W3_bt_4_fb edges_W3_bt_4 (valOfSubForest capC W3_bt_4_varOf) W3_bt_4_db 11 19 (by decide) W3_bt_4_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_4_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_4_U W3_bt_4_fb capSep2 W3_bt_4_guards W3_bt_4_childEdges W3_bt_4_varOf W3_bt_4_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_4_hU hSep2 W3_bt_4_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_4_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_4_db W3_bt_4_hints 11 W3_bt_4_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_4_hHlen]; omega)
  · exact W3_bt_4_hEmpty

private def W3_P_4_U : List (Fin 531) := [273, 274, 275, 276, 277, 290, 291, 292, 293, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320]
private def W3_P_4_fb : List (Fin 531 × Fin 531) := [(273, 4), (277, 294), (290, 4), (291, 4), (292, 4), (293, 4), (293, 294), (306, 4), (308, 4), (319, 294), (320, 294)]
private def W3_P_4_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_P_4_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_P_3, edges_W3_bt_4]

private def W3_P_4_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 276 293)) (BitTree.node (some (mkVarP 292 293)) (BitTree.node (some (mkVarP 293 292)) (BitTree.node (some (mkVarP 319 277)) (BitTree.node (some (mkVarD 319 277)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 277 319)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 293 320)) (BitTree.node (some (mkVarP 320 318)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 293 320)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 293 276)) (BitTree.node (some (mkVarP 293 317)) (BitTree.node (some (mkVarP 319 320)) (BitTree.node (some (mkVarD 320 319)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 292 319)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 317 293)) (BitTree.node (some (mkVarD 276 293)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 317 293)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 277 293)) (BitTree.node (some (mkVarP 293 271)) (BitTree.node (some (mkVarP 293 316)) (BitTree.node (some (mkVarP 319 318)) (BitTree.node (some (mkVarD 320 293)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 292 293)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 316 293)) (BitTree.node (some (mkVarP 320 319)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 316 293)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 293 277)) (BitTree.node (some (mkVarP 293 318)) (BitTree.node (some (mkVarP 320 293)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 293 319)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 318 293)) (BitTree.node (some (mkVarD 277 293)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 318 293)) BitTree.empty BitTree.empty)))))
private def W3_P_4_varTree : BitTree (Option (SubVar capC)) := W3_P_4_varTree_s0

private def W3_P_4_varOf (vid : ℕ) : Option (SubVar capC) := W3_P_4_varTree.getD vid none

private def W3_P_4_ct0 : CTree := (CTree.split 48 (CTree.split 24 (CTree.split 12 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 4128815) (CTree.split 2 (CTree.leaf 2752515) (CTree.leaf 2883589))) (CTree.split 4 (CTree.leaf 3145735) (CTree.split 5 (CTree.leaf 3538967) (CTree.leaf 3670041)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 3801115) (CTree.split 8 (CTree.leaf 3932189) (CTree.leaf 4063263))) (CTree.split 10 (CTree.leaf 4194341) (CTree.split 11 (CTree.leaf 4325417) (CTree.leaf 214751838215))))) (CTree.split 18 (CTree.split 15 (CTree.split 13 (CTree.leaf 3473417) (CTree.split 14 (CTree.leaf 227636281357) (CTree.leaf 227636543503))) (CTree.split 16 (CTree.leaf 114232115472777453019331995833597960) (CTree.split 17 (CTree.leaf 146030985246) (CTree.leaf 171801182244)))) (CTree.split 21 (CTree.split 19 (CTree.leaf 851979) (CTree.split 20 (CTree.leaf 1376267) (CTree.leaf 1507339))) (CTree.split 22 (CTree.leaf 983053) (CTree.split 23 (CTree.leaf 1114125) (CTree.leaf 1245197)))))) (CTree.split 36 (CTree.split 30 (CTree.split 27 (CTree.split 25 (CTree.leaf 1376271) (CTree.split 26 (CTree.leaf 1376273) (CTree.leaf 1507345))) (CTree.split 28 (CTree.leaf 1376275) (CTree.split 29 (CTree.leaf 1507347) (CTree.leaf 43521846021153249544634372)))) (CTree.split 33 (CTree.split 31 (CTree.leaf 135001619819566820590804346736082946) (CTree.split 32 (CTree.leaf 4128773) (CTree.leaf 2818057))) (CTree.split 34 (CTree.leaf 3211273) (CTree.split 35 (CTree.leaf 3735561) (CTree.leaf 3866633))))) (CTree.split 42 (CTree.split 39 (CTree.split 37 (CTree.leaf 2949131) (CTree.split 38 (CTree.leaf 3997707) (CTree.leaf 4259851))) (CTree.split 40 (CTree.leaf 2818061) (CTree.split 41 (CTree.leaf 3211277) (CTree.leaf 3735565)))) (CTree.split 45 (CTree.split 43 (CTree.leaf 3866637) (CTree.split 44 (CTree.leaf 2949135) (CTree.leaf 3997711))) (CTree.split 46 (CTree.leaf 4259855) (CTree.split 47 (CTree.leaf 2949137) (CTree.leaf 3997713))))))) (CTree.split 72 (CTree.split 60 (CTree.split 54 (CTree.split 51 (CTree.split 49 (CTree.leaf 4259857) (CTree.split 50 (CTree.leaf 2949139) (CTree.leaf 3997715))) (CTree.split 52 (CTree.leaf 4259859) (CTree.split 53 (CTree.leaf 2818069) (CTree.leaf 3211285)))) (CTree.split 57 (CTree.split 55 (CTree.leaf 3735573) (CTree.split 56 (CTree.leaf 3866645) (CTree.leaf 4259861))) (CTree.split 58 (CTree.leaf 2818071) (CTree.split 59 (CTree.leaf 3735575) (CTree.leaf 3866647))))) (CTree.split 66 (CTree.split 63 (CTree.split 61 (CTree.leaf 4259863) (CTree.split 62 (CTree.leaf 3342367) (CTree.leaf 223342690335))) (CTree.split 64 (CTree.leaf 4390945) (CTree.split 65 (CTree.leaf 4390947) (CTree.leaf 3604517)))) (CTree.split 69 (CTree.split 67 (CTree.leaf 3604519) (CTree.split 68 (CTree.leaf 4390977) (CTree.leaf 287764250644))) (CTree.split 70 (CTree.leaf 4390933) (CTree.split 71 (CTree.leaf 67) (CTree.leaf 41)))))) (CTree.split 84 (CTree.split 78 (CTree.split 75 (CTree.split 73 (CTree.leaf 55) (CTree.split 74 (CTree.leaf 23) (CTree.leaf 24178848438189570023620657))) (CTree.split 76 (CTree.leaf 24178848438189570023620651) (CTree.split 77 (CTree.leaf 24178848438189570023620665) (CTree.leaf 332045897012299563018)))) (CTree.split 81 (CTree.split 79 (CTree.leaf 1310731) (CTree.split 80 (CTree.leaf 1310735) (CTree.leaf 1310737))) (CTree.split 82 (CTree.leaf 2814835667370000) (CTree.split 83 (CTree.leaf 20) (CTree.leaf 11))))) (CTree.split 90 (CTree.split 87 (CTree.split 85 (CTree.leaf 15) (CTree.split 86 (CTree.leaf 17) (CTree.leaf 19))) (CTree.split 88 (CTree.leaf 43) (CTree.split 89 (CTree.leaf 49) (CTree.leaf 57)))) (CTree.split 93 (CTree.split 91 (CTree.leaf 59) (CTree.split 92 (CTree.leaf 3) (CTree.leaf 7))) (CTree.split 94 (CTree.leaf 25) (CTree.split 95 (CTree.leaf 27) (CTree.leaf 0))))))))
private def W3_P_4_dbTree : CTree := W3_P_4_ct0
private noncomputable def W3_P_4_db (i : ℕ) : ℕ := W3_P_4_dbTree.get i

private def W3_P_4_hp0 : List ℕ := [32592694124259805627029019405327987440619127176826819358790859082803858030664360260987256897, 37576795551465710169378014304257851813971786754896808237139764820229081134395505346120996225823689414075744324, 66215612372811702912707076943923871934684726431646696409108088814028735751264637133970022273646657, 72804835744214841235493086375971595508991474835470042290435823867185531025487337652452102536522105155667099712, 11534407, 20752660750271512648, 5242953, 18446789153721942090, 18446788054209265738, 18446790253234618442, 26960015765541712780950590059308619882698402693098062169000507342922, 43845063057903470455519286717131105684271093776458, 43845063057903470455519295179619913444904149188682, 43845063057903470455519298806400831056604029780042, 45974880841004189436366608068175985291615441121607417930, 94539652438287188047, 20971603, 26214483, 27263059, 29360211, 55574611, 56623187, 57671763, 58720339, 2097240, 4194393, 6291546, 7340123, 45306669230078512920181308343615683436223768035422]
private def W3_P_4_hints : List ℕ := W3_P_4_hp0

private lemma W3_P_4_hU : checkValidSubU capC W3_P_4_U = true := by decide +kernel
private lemma W3_P_4_hGuards : W3_P_4_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_P_4_U gs A0) = true := by decide +kernel
private lemma W3_P_4_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_P_4_U W3_P_4_fb capSep2 W3_P_4_guards W3_P_4_childEdges W3_P_4_varOf W3_P_4_db 0 67 = true := by decide +kernel
private lemma W3_P_4_hEmpty : clauseOf W3_P_4_db (96 - 1) = [] := by decide +kernel
private lemma W3_P_4_hReplay : checkR W3_P_4_db 67 W3_P_4_hints = true := by decide +kernel
private lemma W3_P_4_hHlen : W3_P_4_hints.length = 29 := by decide +kernel
private lemma W3_P_4_hCov : checkSubgraphCovers capC capNbrs W3_P_4_U W3_P_4_fb edges_W3_P_4 = true := by decide +kernel
theorem thm_W3_P_4 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_P_4 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_P_4_U W3_P_4_fb edges_W3_P_4 (valOfSubForest capC W3_P_4_varOf) W3_P_4_db 67 96 (by decide) W3_P_4_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_P_4_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_P_4_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W3_P_3 par hrim hnoA
      · exact thm_W3_bt_4 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_P_4_U W3_P_4_fb capSep2 W3_P_4_guards W3_P_4_childEdges W3_P_4_varOf W3_P_4_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_P_4_hU hSep2 W3_P_4_hGuards hrim hnoA hnoExit hCh 67 0 W3_P_4_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_P_4_db W3_P_4_hints 67 W3_P_4_hReplay h0
    intro j hj; exact hUp j (by rw [W3_P_4_hHlen]; omega)
  · exact W3_P_4_hEmpty

private def W3_bt_5_U : List (Fin 531) := [278, 321, 322, 323]
private def W3_bt_5_fb : List (Fin 531 × Fin 531) := [(278, 294), (278, 295), (321, 294), (322, 295), (323, 294), (323, 295)]
private def W3_bt_5_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_5_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_5_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 321 278)) (BitTree.node (some (mkVarP 321 323)) (BitTree.node (some (mkVarP 323 321)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 322 321)) (BitTree.node (some (mkVarD 323 321)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 321 322)) (BitTree.node (some (mkVarP 322 278)) (BitTree.node (some (mkVarP 323 322)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 322 323)) (BitTree.node (some (mkVarD 323 322)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_5_varTree : BitTree (Option (SubVar capC)) := W3_bt_5_varTree_s0

private def W3_bt_5_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_5_varTree.getD vid none

private def W3_bt_5_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_5_dbTree : CTree := W3_bt_5_ct0
private noncomputable def W3_bt_5_db (i : ℕ) : ℕ := W3_bt_5_dbTree.get i

private def W3_bt_5_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_5_hints : List ℕ := W3_bt_5_hp0

private lemma W3_bt_5_hU : checkValidSubU capC W3_bt_5_U = true := by decide +kernel
private lemma W3_bt_5_hGuards : W3_bt_5_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_5_U gs A0) = true := by decide +kernel
private lemma W3_bt_5_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_5_U W3_bt_5_fb capSep2 W3_bt_5_guards W3_bt_5_childEdges W3_bt_5_varOf W3_bt_5_db 0 11 = true := by decide +kernel
private lemma W3_bt_5_hEmpty : clauseOf W3_bt_5_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_5_hReplay : checkR W3_bt_5_db 11 W3_bt_5_hints = true := by decide +kernel
private lemma W3_bt_5_hHlen : W3_bt_5_hints.length = 8 := by decide +kernel
private lemma W3_bt_5_hCov : checkSubgraphCovers capC capNbrs W3_bt_5_U W3_bt_5_fb edges_W3_bt_5 = true := by decide +kernel
theorem thm_W3_bt_5 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_5 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_5_U W3_bt_5_fb edges_W3_bt_5 (valOfSubForest capC W3_bt_5_varOf) W3_bt_5_db 11 19 (by decide) W3_bt_5_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_5_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_5_U W3_bt_5_fb capSep2 W3_bt_5_guards W3_bt_5_childEdges W3_bt_5_varOf W3_bt_5_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_5_hU hSep2 W3_bt_5_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_5_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_5_db W3_bt_5_hints 11 W3_bt_5_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_5_hHlen]; omega)
  · exact W3_bt_5_hEmpty

private def W3_P_5_U : List (Fin 531) := [273, 274, 275, 276, 277, 278, 290, 291, 292, 293, 294, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323]
private def W3_P_5_fb : List (Fin 531 × Fin 531) := [(273, 4), (278, 295), (290, 4), (291, 4), (292, 4), (293, 4), (294, 4), (294, 295), (306, 4), (308, 4), (322, 295), (323, 295)]
private def W3_P_5_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_P_5_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_P_4, edges_W3_bt_5]

private def W3_P_5_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 277 294)) (BitTree.node (some (mkVarP 293 294)) (BitTree.node (some (mkVarP 294 293)) (BitTree.node (some (mkVarP 322 278)) (BitTree.node (some (mkVarD 322 278)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 278 322)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 294 323)) (BitTree.node (some (mkVarP 323 321)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 294 323)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 294 277)) (BitTree.node (some (mkVarP 294 320)) (BitTree.node (some (mkVarP 322 323)) (BitTree.node (some (mkVarD 323 322)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 293 322)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 320 294)) (BitTree.node (some (mkVarD 277 294)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 320 294)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 278 294)) (BitTree.node (some (mkVarP 294 271)) (BitTree.node (some (mkVarP 294 319)) (BitTree.node (some (mkVarP 322 321)) (BitTree.node (some (mkVarD 323 294)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 293 294)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 319 294)) (BitTree.node (some (mkVarP 323 322)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 319 294)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 294 278)) (BitTree.node (some (mkVarP 294 321)) (BitTree.node (some (mkVarP 323 294)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 294 322)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 321 294)) (BitTree.node (some (mkVarD 278 294)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 321 294)) BitTree.empty BitTree.empty)))))
private def W3_P_5_varTree : BitTree (Option (SubVar capC)) := W3_P_5_varTree_s0

private def W3_P_5_varOf (vid : ℕ) : Option (SubVar capC) := W3_P_5_varTree.getD vid none

private def W3_P_5_ct0 : CTree := (CTree.split 48 (CTree.split 24 (CTree.split 12 (CTree.split 6 (CTree.split 3 (CTree.split 1 (CTree.leaf 4128815) (CTree.split 2 (CTree.leaf 2752515) (CTree.leaf 2883589))) (CTree.split 4 (CTree.leaf 3145735) (CTree.split 5 (CTree.leaf 3538967) (CTree.leaf 3670041)))) (CTree.split 9 (CTree.split 7 (CTree.leaf 3801115) (CTree.split 8 (CTree.leaf 3932189) (CTree.leaf 4063263))) (CTree.split 10 (CTree.leaf 4194341) (CTree.split 11 (CTree.leaf 4325417) (CTree.leaf 214751838215))))) (CTree.split 18 (CTree.split 15 (CTree.split 13 (CTree.leaf 3473417) (CTree.split 14 (CTree.leaf 227636281357) (CTree.leaf 227636543503))) (CTree.split 16 (CTree.leaf 114232115472777453019331995833597960) (CTree.split 17 (CTree.leaf 146030985246) (CTree.leaf 171801182244)))) (CTree.split 21 (CTree.split 19 (CTree.leaf 851979) (CTree.split 20 (CTree.leaf 1376267) (CTree.leaf 1507339))) (CTree.split 22 (CTree.leaf 983053) (CTree.split 23 (CTree.leaf 1114125) (CTree.leaf 1245197)))))) (CTree.split 36 (CTree.split 30 (CTree.split 27 (CTree.split 25 (CTree.leaf 1376271) (CTree.split 26 (CTree.leaf 1376273) (CTree.leaf 1507345))) (CTree.split 28 (CTree.leaf 1376275) (CTree.split 29 (CTree.leaf 1507347) (CTree.leaf 43521846021153249544634372)))) (CTree.split 33 (CTree.split 31 (CTree.leaf 135001619819566820590804346736082946) (CTree.split 32 (CTree.leaf 4128773) (CTree.leaf 2818057))) (CTree.split 34 (CTree.leaf 3211273) (CTree.split 35 (CTree.leaf 3735561) (CTree.leaf 3866633))))) (CTree.split 42 (CTree.split 39 (CTree.split 37 (CTree.leaf 2949131) (CTree.split 38 (CTree.leaf 3997707) (CTree.leaf 4259851))) (CTree.split 40 (CTree.leaf 2818061) (CTree.split 41 (CTree.leaf 3211277) (CTree.leaf 3735565)))) (CTree.split 45 (CTree.split 43 (CTree.leaf 3866637) (CTree.split 44 (CTree.leaf 2949135) (CTree.leaf 3997711))) (CTree.split 46 (CTree.leaf 4259855) (CTree.split 47 (CTree.leaf 2949137) (CTree.leaf 3997713))))))) (CTree.split 72 (CTree.split 60 (CTree.split 54 (CTree.split 51 (CTree.split 49 (CTree.leaf 4259857) (CTree.split 50 (CTree.leaf 2949139) (CTree.leaf 3997715))) (CTree.split 52 (CTree.leaf 4259859) (CTree.split 53 (CTree.leaf 2818069) (CTree.leaf 3211285)))) (CTree.split 57 (CTree.split 55 (CTree.leaf 3735573) (CTree.split 56 (CTree.leaf 3866645) (CTree.leaf 4259861))) (CTree.split 58 (CTree.leaf 2818071) (CTree.split 59 (CTree.leaf 3735575) (CTree.leaf 3866647))))) (CTree.split 66 (CTree.split 63 (CTree.split 61 (CTree.leaf 4259863) (CTree.split 62 (CTree.leaf 3342367) (CTree.leaf 223342690335))) (CTree.split 64 (CTree.leaf 4390945) (CTree.split 65 (CTree.leaf 4390947) (CTree.leaf 3604517)))) (CTree.split 69 (CTree.split 67 (CTree.leaf 3604519) (CTree.split 68 (CTree.leaf 4390977) (CTree.leaf 287764250644))) (CTree.split 70 (CTree.leaf 4390933) (CTree.split 71 (CTree.leaf 67) (CTree.leaf 41)))))) (CTree.split 84 (CTree.split 78 (CTree.split 75 (CTree.split 73 (CTree.leaf 55) (CTree.split 74 (CTree.leaf 23) (CTree.leaf 24178848438189570023620657))) (CTree.split 76 (CTree.leaf 24178848438189570023620651) (CTree.split 77 (CTree.leaf 24178848438189570023620665) (CTree.leaf 332045897012299563018)))) (CTree.split 81 (CTree.split 79 (CTree.leaf 1310731) (CTree.split 80 (CTree.leaf 1310735) (CTree.leaf 1310737))) (CTree.split 82 (CTree.leaf 2814835667370000) (CTree.split 83 (CTree.leaf 20) (CTree.leaf 11))))) (CTree.split 90 (CTree.split 87 (CTree.split 85 (CTree.leaf 15) (CTree.split 86 (CTree.leaf 17) (CTree.leaf 19))) (CTree.split 88 (CTree.leaf 43) (CTree.split 89 (CTree.leaf 49) (CTree.leaf 57)))) (CTree.split 93 (CTree.split 91 (CTree.leaf 59) (CTree.split 92 (CTree.leaf 3) (CTree.leaf 7))) (CTree.split 94 (CTree.leaf 25) (CTree.split 95 (CTree.leaf 27) (CTree.leaf 0))))))))
private def W3_P_5_dbTree : CTree := W3_P_5_ct0
private noncomputable def W3_P_5_db (i : ℕ) : ℕ := W3_P_5_dbTree.get i

private def W3_P_5_hp0 : List ℕ := [32592694124259805627029019405327987440619127176826819358790859082803858030664360260987256897, 37576795551465710169378014304257851813971786754896808237139764820229081134395505346120996225823689414075744324, 66215612372811702912707076943923871934684726431646696409108088814028735751264637133970022273646657, 72804835744214841235493086375971595508991474835470042290435823867185531025487337652452102536522105155667099712, 11534407, 20752660750271512648, 5242953, 18446789153721942090, 18446788054209265738, 18446790253234618442, 26960015765541712780950590059308619882698402693098062169000507342922, 43845063057903470455519286717131105684271093776458, 43845063057903470455519295179619913444904149188682, 43845063057903470455519298806400831056604029780042, 45974880841004189436366608068175985291615441121607417930, 94539652438287188047, 20971603, 26214483, 27263059, 29360211, 55574611, 56623187, 57671763, 58720339, 2097240, 4194393, 6291546, 7340123, 45306669230078512920181308343615683436223768035422]
private def W3_P_5_hints : List ℕ := W3_P_5_hp0

private lemma W3_P_5_hU : checkValidSubU capC W3_P_5_U = true := by decide +kernel
private lemma W3_P_5_hGuards : W3_P_5_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_P_5_U gs A0) = true := by decide +kernel
private lemma W3_P_5_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_P_5_U W3_P_5_fb capSep2 W3_P_5_guards W3_P_5_childEdges W3_P_5_varOf W3_P_5_db 0 67 = true := by decide +kernel
private lemma W3_P_5_hEmpty : clauseOf W3_P_5_db (96 - 1) = [] := by decide +kernel
private lemma W3_P_5_hReplay : checkR W3_P_5_db 67 W3_P_5_hints = true := by decide +kernel
private lemma W3_P_5_hHlen : W3_P_5_hints.length = 29 := by decide +kernel
private lemma W3_P_5_hCov : checkSubgraphCovers capC capNbrs W3_P_5_U W3_P_5_fb edges_W3_P_5 = true := by decide +kernel
theorem thm_W3_P_5 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_P_5 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_P_5_U W3_P_5_fb edges_W3_P_5 (valOfSubForest capC W3_P_5_varOf) W3_P_5_db 67 96 (by decide) W3_P_5_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_P_5_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_P_5_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W3_P_4 par hrim hnoA
      · exact thm_W3_bt_5 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_P_5_U W3_P_5_fb capSep2 W3_P_5_guards W3_P_5_childEdges W3_P_5_varOf W3_P_5_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_P_5_hU hSep2 W3_P_5_hGuards hrim hnoA hnoExit hCh 67 0 W3_P_5_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_P_5_db W3_P_5_hints 67 W3_P_5_hReplay h0
    intro j hj; exact hUp j (by rw [W3_P_5_hHlen]; omega)
  · exact W3_P_5_hEmpty

private def W3_bay_6_U : List (Fin 531) := [324, 325, 326]
private def W3_bay_6_fb : List (Fin 531 × Fin 531) := [(324, 295), (325, 296), (326, 295), (326, 296)]
private def W3_bay_6_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_6_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_6_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 324 279)) (BitTree.node (some (mkVarP 324 326)) (BitTree.node (some (mkVarP 326 324)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 325 324)) (BitTree.node (some (mkVarD 326 324)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 324 325)) (BitTree.node (some (mkVarP 325 279)) (BitTree.node (some (mkVarP 326 325)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 325 326)) (BitTree.node (some (mkVarD 326 325)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_6_varTree : BitTree (Option (SubVar capC)) := W3_bay_6_varTree_s0

private def W3_bay_6_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_6_varTree.getD vid none

private def W3_bay_6_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_6_dbTree : CTree := W3_bay_6_ct0
private noncomputable def W3_bay_6_db (i : ℕ) : ℕ := W3_bay_6_dbTree.get i

private def W3_bay_6_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_6_hints : List ℕ := W3_bay_6_hp0

private lemma W3_bay_6_hU : checkValidSubU capC W3_bay_6_U = true := by decide +kernel
private lemma W3_bay_6_hGuards : W3_bay_6_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_6_U gs A0) = true := by decide +kernel
private lemma W3_bay_6_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_6_U W3_bay_6_fb capSep2 W3_bay_6_guards W3_bay_6_childEdges W3_bay_6_varOf W3_bay_6_db 0 11 = true := by decide +kernel
private lemma W3_bay_6_hEmpty : clauseOf W3_bay_6_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_6_hReplay : checkR W3_bay_6_db 11 W3_bay_6_hints = true := by decide +kernel
private lemma W3_bay_6_hHlen : W3_bay_6_hints.length = 8 := by decide +kernel
private lemma W3_bay_6_hCov : checkSubgraphCovers capC capNbrs W3_bay_6_U W3_bay_6_fb edges_W3_bay_6 = true := by decide +kernel
theorem thm_W3_bay_6 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_6 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_6_U W3_bay_6_fb edges_W3_bay_6 (valOfSubForest capC W3_bay_6_varOf) W3_bay_6_db 11 19 (by decide) W3_bay_6_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_6_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_6_U W3_bay_6_fb capSep2 W3_bay_6_guards W3_bay_6_childEdges W3_bay_6_varOf W3_bay_6_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_6_hU hSep2 W3_bay_6_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_6_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_6_db W3_bay_6_hints 11 W3_bay_6_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_6_hHlen]; omega)
  · exact W3_bay_6_hEmpty

private def W3_bt_6_U : List (Fin 531) := [279, 324, 325, 326]
private def W3_bt_6_fb : List (Fin 531 × Fin 531) := [(279, 295), (279, 296), (324, 295), (325, 296), (326, 295), (326, 296)]
private def W3_bt_6_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_6_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_6_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 324 279)) (BitTree.node (some (mkVarP 324 326)) (BitTree.node (some (mkVarP 326 324)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 325 324)) (BitTree.node (some (mkVarD 326 324)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 324 325)) (BitTree.node (some (mkVarP 325 279)) (BitTree.node (some (mkVarP 326 325)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 325 326)) (BitTree.node (some (mkVarD 326 325)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_6_varTree : BitTree (Option (SubVar capC)) := W3_bt_6_varTree_s0

private def W3_bt_6_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_6_varTree.getD vid none

private def W3_bt_6_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_6_dbTree : CTree := W3_bt_6_ct0
private noncomputable def W3_bt_6_db (i : ℕ) : ℕ := W3_bt_6_dbTree.get i

private def W3_bt_6_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_6_hints : List ℕ := W3_bt_6_hp0

private lemma W3_bt_6_hU : checkValidSubU capC W3_bt_6_U = true := by decide +kernel
private lemma W3_bt_6_hGuards : W3_bt_6_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_6_U gs A0) = true := by decide +kernel
private lemma W3_bt_6_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_6_U W3_bt_6_fb capSep2 W3_bt_6_guards W3_bt_6_childEdges W3_bt_6_varOf W3_bt_6_db 0 11 = true := by decide +kernel
private lemma W3_bt_6_hEmpty : clauseOf W3_bt_6_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_6_hReplay : checkR W3_bt_6_db 11 W3_bt_6_hints = true := by decide +kernel
private lemma W3_bt_6_hHlen : W3_bt_6_hints.length = 8 := by decide +kernel
private lemma W3_bt_6_hCov : checkSubgraphCovers capC capNbrs W3_bt_6_U W3_bt_6_fb edges_W3_bt_6 = true := by decide +kernel
theorem thm_W3_bt_6 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_6 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_6_U W3_bt_6_fb edges_W3_bt_6 (valOfSubForest capC W3_bt_6_varOf) W3_bt_6_db 11 19 (by decide) W3_bt_6_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_6_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_6_U W3_bt_6_fb capSep2 W3_bt_6_guards W3_bt_6_childEdges W3_bt_6_varOf W3_bt_6_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_6_hU hSep2 W3_bt_6_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_6_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_6_db W3_bt_6_hints 11 W3_bt_6_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_6_hHlen]; omega)
  · exact W3_bt_6_hEmpty

private def W3_P_6_U : List (Fin 531) := [273, 274, 275, 276, 277, 278, 279, 290, 291, 292, 293, 294, 295, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326]
private def W3_P_6_fb : List (Fin 531 × Fin 531) := [(273, 4), (279, 296), (290, 4), (291, 4), (292, 4), (293, 4), (294, 4), (295, 4), (295, 296), (306, 4), (308, 4), (325, 296), (326, 296)]
private def W3_P_6_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_P_6_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_P_5, edges_W3_bay_6, edges_W3_bt_6]

private def W3_P_6_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 278 295)) (BitTree.node (some (mkVarP 279 324)) (BitTree.node (some (mkVarP 295 278)) (BitTree.node (some (mkVarP 323 295)) (BitTree.node (some (mkVarD 323 295)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 278 295)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 295 323)) (BitTree.node (some (mkVarP 325 326)) (BitTree.node (some (mkVarD 326 325)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 294 325)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 294 295)) (BitTree.node (some (mkVarP 295 294)) (BitTree.node (some (mkVarP 325 279)) (BitTree.node (some (mkVarD 325 279)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 279 325)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 295 326)) (BitTree.node (some (mkVarP 326 324)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 295 326)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 279 295)) (BitTree.node (some (mkVarP 279 325)) (BitTree.node (some (mkVarP 295 279)) (BitTree.node (some (mkVarP 324 295)) (BitTree.node (some (mkVarD 324 295)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 279 295)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 295 324)) (BitTree.node (some (mkVarP 326 295)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 295 325)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 295 271)) (BitTree.node (some (mkVarP 295 322)) (BitTree.node (some (mkVarP 325 324)) (BitTree.node (some (mkVarD 326 295)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 294 295)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 322 295)) (BitTree.node (some (mkVarP 326 325)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 322 295)) BitTree.empty BitTree.empty)))))
private def W3_P_6_varTree : BitTree (Option (SubVar capC)) := W3_P_6_varTree_s0

private def W3_P_6_varOf (vid : ℕ) : Option (SubVar capC) := W3_P_6_varTree.getD vid none

private def W3_P_6_ct0 : CTree := (CTree.split 46 (CTree.split 23 (CTree.split 11 (CTree.split 5 (CTree.split 2 (CTree.split 1 (CTree.leaf 4390963) (CTree.leaf 3014659)) (CTree.split 3 (CTree.leaf 3145733) (CTree.split 4 (CTree.leaf 3276809) (CTree.leaf 3407883)))) (CTree.split 8 (CTree.split 6 (CTree.leaf 3801115) (CTree.split 7 (CTree.leaf 3932189) (CTree.leaf 4063263))) (CTree.split 9 (CTree.leaf 4194337) (CTree.split 10 (CTree.leaf 4325411) (CTree.leaf 4456489))))) (CTree.split 17 (CTree.split 14 (CTree.split 12 (CTree.leaf 4587565) (CTree.split 13 (CTree.leaf 231931969547) (CTree.leaf 3735565))) (CTree.split 15 (CTree.leaf 244816412689) (CTree.split 16 (CTree.leaf 244816674835) (CTree.leaf 135001619824402597657365083950284812)))) (CTree.split 20 (CTree.split 18 (CTree.leaf 163211116578) (CTree.split 19 (CTree.leaf 188981313576) (CTree.leaf 1114127))) (CTree.split 21 (CTree.leaf 1638415) (CTree.split 22 (CTree.leaf 1769487) (CTree.leaf 1245201)))))) (CTree.split 34 (CTree.split 28 (CTree.split 25 (CTree.split 24 (CTree.leaf 1376273) (CTree.leaf 1507345)) (CTree.split 26 (CTree.leaf 1638419) (CTree.split 27 (CTree.leaf 1638421) (CTree.leaf 1769493)))) (CTree.split 31 (CTree.split 29 (CTree.leaf 1638423) (CTree.split 30 (CTree.leaf 1769495) (CTree.leaf 48357623087713978168115206))) (CTree.split 32 (CTree.leaf 48357623087713978168639492) (CTree.split 33 (CTree.leaf 155771124171191965228837434852769794) (CTree.leaf 4390919))))) (CTree.split 40 (CTree.split 37 (CTree.split 35 (CTree.leaf 3211277) (CTree.split 36 (CTree.leaf 4259853) (CTree.leaf 4521997))) (CTree.split 38 (CTree.leaf 3211279) (CTree.split 39 (CTree.leaf 4259855) (CTree.leaf 4521999)))) (CTree.split 43 (CTree.split 41 (CTree.leaf 3080209) (CTree.split 42 (CTree.leaf 3473425) (CTree.leaf 3997713))) (CTree.split 44 (CTree.leaf 4128785) (CTree.split 45 (CTree.leaf 4259857) (CTree.leaf 3211283))))))) (CTree.split 69 (CTree.split 57 (CTree.split 51 (CTree.split 48 (CTree.split 47 (CTree.leaf 4259859) (CTree.leaf 4522003)) (CTree.split 49 (CTree.leaf 3211285) (CTree.split 50 (CTree.leaf 4259861) (CTree.leaf 4522005)))) (CTree.split 54 (CTree.split 52 (CTree.leaf 3211287) (CTree.split 53 (CTree.leaf 4259863) (CTree.leaf 4522007))) (CTree.split 55 (CTree.leaf 3080217) (CTree.split 56 (CTree.leaf 3473433) (CTree.leaf 3997721))))) (CTree.split 63 (CTree.split 60 (CTree.split 58 (CTree.leaf 4128793) (CTree.split 59 (CTree.leaf 4259865) (CTree.leaf 4522009))) (CTree.split 61 (CTree.leaf 3080219) (CTree.split 62 (CTree.leaf 3997723) (CTree.leaf 4128795)))) (CTree.split 66 (CTree.split 64 (CTree.leaf 4259867) (CTree.split 65 (CTree.leaf 4522011) (CTree.leaf 3604515))) (CTree.split 67 (CTree.leaf 240522821667) (CTree.split 68 (CTree.leaf 4653093) (CTree.leaf 4653095)))))) (CTree.split 80 (CTree.split 74 (CTree.split 71 (CTree.split 70 (CTree.leaf 3866665) (CTree.leaf 3866667)) (CTree.split 72 (CTree.leaf 4653125) (CTree.split 73 (CTree.leaf 4653081) (CTree.leaf 4653083)))) (CTree.split 77 (CTree.split 75 (CTree.leaf 71) (CTree.split 76 (CTree.leaf 45) (CTree.leaf 65))) (CTree.split 78 (CTree.leaf 33) (CTree.split 79 (CTree.leaf 7318452474740749) (CTree.leaf 1901502497189996036638827872268))))) (CTree.split 86 (CTree.split 83 (CTree.split 81 (CTree.leaf 31432514038030662959759376) (CTree.split 82 (CTree.leaf 442728050330187333650) (CTree.leaf 111670722579))) (CTree.split 84 (CTree.leaf 111670722581) (CTree.split 85 (CTree.leaf 5066661251514388) (CTree.leaf 1703960)))) (CTree.split 89 (CTree.split 87 (CTree.leaf 25) (CTree.split 88 (CTree.leaf 26) (CTree.leaf 58))) (CTree.split 90 (CTree.leaf 41) (CTree.split 91 (CTree.leaf 43) (CTree.leaf 0))))))))
private def W3_P_6_dbTree : CTree := W3_P_6_ct0
private noncomputable def W3_P_6_db (i : ℕ) : ℕ := W3_P_6_dbTree.get i

private def W3_P_6_hp0 : List ℕ := [34629737871275418640030837448517033295599964487202859839040672941754078895810885921340915781, 70487588481691442080875435887477083588491050664319355804504295264221858190791788021129476382392389, 70487588481691442080875444721720832473387812953793636983483326426447224573139722814556885445771333, 46030786078169260409331932126140792442055753719637121248842349193581073113605625868617167950558522593136098950480860330163437636, 12582987, 24845617037684568250892060593992552915132008628260, 9437261, 40564832505490815414011211808846, 42535309809277537267020988245963964494, 83886159, 53028967720521236538425917767514596859490740253542649031557201, 42535309809277537276244369078918053966, 42535309809277537279703136891274526798, 44601505018573002934228777386514579072221262, 93458576441427, 58305966617671265025541008417366207497477005353934879128530854153958719509, 90177623, 6291544, 73400409, 74448985, 21905592150508175451]
private def W3_P_6_hints : List ℕ := W3_P_6_hp0

private lemma W3_P_6_hU : checkValidSubU capC W3_P_6_U = true := by decide +kernel
private lemma W3_P_6_hGuards : W3_P_6_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_P_6_U gs A0) = true := by decide +kernel
private lemma W3_P_6_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_P_6_U W3_P_6_fb capSep2 W3_P_6_guards W3_P_6_childEdges W3_P_6_varOf W3_P_6_db 0 71 = true := by decide +kernel
private lemma W3_P_6_hEmpty : clauseOf W3_P_6_db (92 - 1) = [] := by decide +kernel
private lemma W3_P_6_hReplay : checkR W3_P_6_db 71 W3_P_6_hints = true := by decide +kernel
private lemma W3_P_6_hHlen : W3_P_6_hints.length = 21 := by decide +kernel
private lemma W3_P_6_hCov : checkSubgraphCovers capC capNbrs W3_P_6_U W3_P_6_fb edges_W3_P_6 = true := by decide +kernel
theorem thm_W3_P_6 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_P_6 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_P_6_U W3_P_6_fb edges_W3_P_6 (valOfSubForest capC W3_P_6_varOf) W3_P_6_db 71 92 (by decide) W3_P_6_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_P_6_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_P_6_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_P_5 par hrim hnoA
      · exact thm_W3_bay_6 par hrim hnoA
      · exact thm_W3_bt_6 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_P_6_U W3_P_6_fb capSep2 W3_P_6_guards W3_P_6_childEdges W3_P_6_varOf W3_P_6_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_P_6_hU hSep2 W3_P_6_hGuards hrim hnoA hnoExit hCh 71 0 W3_P_6_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_P_6_db W3_P_6_hints 71 W3_P_6_hReplay h0
    intro j hj; exact hUp j (by rw [W3_P_6_hHlen]; omega)
  · exact W3_P_6_hEmpty

private def W3_P_7_U : List (Fin 531) := [273, 274, 275, 276, 277, 278, 279, 280, 290, 291, 292, 293, 294, 295, 296, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329]
private def W3_P_7_fb : List (Fin 531 × Fin 531) := [(273, 4), (280, 297), (290, 4), (291, 4), (292, 4), (293, 4), (294, 4), (295, 4), (296, 4), (306, 4), (308, 4), (328, 297), (329, 4), (329, 297)]
private def W3_P_7_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_P_7_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_P_6, edges_W3_bay_7]

private def W3_P_7_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 279 296)) (BitTree.node (some (mkVarP 280 328)) (BitTree.node (some (mkVarP 296 280)) (BitTree.node (some (mkVarP 327 280)) (BitTree.node (some (mkVarD 327 280)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 329 327)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 296 327)) (BitTree.node (some (mkVarP 328 280)) (BitTree.node (some (mkVarD 328 280)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 295 296)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 296 271)) (BitTree.node (some (mkVarP 296 325)) (BitTree.node (some (mkVarP 327 328)) (BitTree.node (some (mkVarD 327 328)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 279 296)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 325 296)) (BitTree.node (some (mkVarP 328 329)) (BitTree.node (some (mkVarD 329 328)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 325 296)) BitTree.empty BitTree.empty)))) (BitTree.node (some (mkVarP 280 327)) (BitTree.node (some (mkVarP 295 296)) (BitTree.node (some (mkVarP 296 295)) (BitTree.node (some (mkVarP 327 296)) (BitTree.node (some (mkVarD 327 296)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 329 328)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 296 329)) (BitTree.node (some (mkVarP 328 327)) (BitTree.node (some (mkVarD 329 296)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 296 328)) BitTree.empty BitTree.empty))) (BitTree.node (some (mkVarP 296 279)) (BitTree.node (some (mkVarP 296 326)) (BitTree.node (some (mkVarP 327 329)) (BitTree.node (some (mkVarD 327 329)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarD 280 328)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 326 296)) (BitTree.node (some (mkVarP 329 296)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 326 296)) BitTree.empty BitTree.empty)))))
private def W3_P_7_varTree : BitTree (Option (SubVar capC)) := W3_P_7_varTree_s0

private def W3_P_7_varOf (vid : ℕ) : Option (SubVar capC) := W3_P_7_varTree.getD vid none

private def W3_P_7_ct0 : CTree := (CTree.split 37 (CTree.split 18 (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 4653109) (CTree.leaf 3276803)) (CTree.split 3 (CTree.leaf 3407879) (CTree.leaf 3538953))) (CTree.split 6 (CTree.split 5 (CTree.leaf 3801115) (CTree.leaf 3932189)) (CTree.split 7 (CTree.leaf 4063263) (CTree.split 8 (CTree.leaf 4194337) (CTree.leaf 4325411))))) (CTree.split 13 (CTree.split 11 (CTree.split 10 (CTree.leaf 4456485) (CTree.leaf 4587559)) (CTree.split 12 (CTree.leaf 4718637) (CTree.leaf 4849713))) (CTree.split 15 (CTree.split 14 (CTree.leaf 283471314975) (CTree.leaf 317831970863)) (CTree.split 16 (CTree.leaf 3735563) (CTree.split 17 (CTree.leaf 244816543759) (CTree.leaf 124616867648590025338348539891941386)))))) (CTree.split 27 (CTree.split 22 (CTree.split 20 (CTree.split 19 (CTree.leaf 10133245192568862) (CTree.leaf 180391247910)) (CTree.split 21 (CTree.leaf 206161444908) (CTree.leaf 1507341))) (CTree.split 24 (CTree.split 23 (CTree.leaf 1638413) (CTree.leaf 1507345)) (CTree.split 25 (CTree.leaf 1638417) (CTree.split 26 (CTree.leaf 1507347) (CTree.leaf 1638419))))) (CTree.split 32 (CTree.split 29 (CTree.split 28 (CTree.leaf 1507349) (CTree.leaf 1638421)) (CTree.split 30 (CTree.leaf 53193326365609536323452932) (CTree.split 31 (CTree.leaf 145386371995379392909820890794426370) (CTree.leaf 4128773)))) (CTree.split 34 (CTree.split 33 (CTree.leaf 4653061) (CTree.leaf 4259851)) (CTree.split 35 (CTree.leaf 4784139) (CTree.split 36 (CTree.leaf 4259853) (CTree.leaf 4784141))))))) (CTree.split 56 (CTree.split 46 (CTree.split 41 (CTree.split 39 (CTree.split 38 (CTree.leaf 4259855) (CTree.leaf 4784143)) (CTree.split 40 (CTree.leaf 4259857) (CTree.leaf 4784145))) (CTree.split 43 (CTree.split 42 (CTree.leaf 4259859) (CTree.leaf 4784147)) (CTree.split 44 (CTree.leaf 4259861) (CTree.split 45 (CTree.leaf 4784149) (CTree.leaf 3342359))))) (CTree.split 51 (CTree.split 48 (CTree.split 47 (CTree.leaf 3604503) (CTree.leaf 3866647)) (CTree.split 49 (CTree.leaf 3997719) (CTree.split 50 (CTree.leaf 4784151) (CTree.leaf 3342361)))) (CTree.split 53 (CTree.split 52 (CTree.leaf 3604505) (CTree.leaf 3866649)) (CTree.split 54 (CTree.leaf 3997721) (CTree.split 55 (CTree.leaf 4784153) (CTree.leaf 240523083815)))))) (CTree.split 65 (CTree.split 60 (CTree.split 58 (CTree.split 57 (CTree.leaf 4915241) (CTree.leaf 4915243)) (CTree.split 59 (CTree.leaf 4522031) (CTree.leaf 4915273))) (CTree.split 62 (CTree.split 61 (CTree.leaf 23) (CTree.leaf 25)) (CTree.split 63 (CTree.leaf 75) (CTree.split 64 (CTree.leaf 49) (CTree.leaf 65))))) (CTree.split 70 (CTree.split 67 (CTree.split 66 (CTree.leaf 33) (CTree.leaf 73)) (CTree.split 68 (CTree.leaf 45) (CTree.split 69 (CTree.leaf 46) (CTree.leaf 67)))) (CTree.split 72 (CTree.split 71 (CTree.leaf 35) (CTree.leaf 31)) (CTree.split 73 (CTree.leaf 69) (CTree.split 74 (CTree.leaf 36) (CTree.leaf 0))))))))
private def W3_P_7_dbTree : CTree := W3_P_7_ct0
private noncomputable def W3_P_7_db (i : ℕ) : ℕ := W3_P_7_dbTree.get i

private def W3_P_7_hp0 : List ℕ := [34968141957189994543866125381529222770293292468132968959858557603312202827159114350650, 54772269118117949094923425561073967624687937156737595719853080922676002838, 54772269118117949094923425561080936614208624293652950767730322070557425687, 46480606161180033576690746441647605239089242726527152993468674230317127134104222821819439442066057530711272875138139291710, 13631551, 26307090799061376113409002627132130660658774540350, 8388673, 26307092192859280250836385698142628446971645395006, 12582979, 23089811292228, 16492740476997, 9437254, 45974870610526179252465427486469658094708933586235424838, 61866053, 21905586652924870728, 10995192823882]
private def W3_P_7_hints : List ℕ := W3_P_7_hp0

private lemma W3_P_7_hU : checkValidSubU capC W3_P_7_U = true := by decide +kernel
private lemma W3_P_7_hGuards : W3_P_7_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_P_7_U gs A0) = true := by decide +kernel
private lemma W3_P_7_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_P_7_U W3_P_7_fb capSep2 W3_P_7_guards W3_P_7_childEdges W3_P_7_varOf W3_P_7_db 0 59 = true := by decide +kernel
private lemma W3_P_7_hEmpty : clauseOf W3_P_7_db (75 - 1) = [] := by decide +kernel
private lemma W3_P_7_hReplay : checkR W3_P_7_db 59 W3_P_7_hints = true := by decide +kernel
private lemma W3_P_7_hHlen : W3_P_7_hints.length = 16 := by decide +kernel
private lemma W3_P_7_hCov : checkSubgraphCovers capC capNbrs W3_P_7_U W3_P_7_fb edges_W3_P_7 = true := by decide +kernel
theorem thm_W3_P_7 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_P_7 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_P_7_U W3_P_7_fb edges_W3_P_7 (valOfSubForest capC W3_P_7_varOf) W3_P_7_db 59 75 (by decide) W3_P_7_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_P_7_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_P_7_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl
      · exact thm_W3_P_6 par hrim hnoA
      · exact thm_W3_bay_7 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_P_7_U W3_P_7_fb capSep2 W3_P_7_guards W3_P_7_childEdges W3_P_7_varOf W3_P_7_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_P_7_hU hSep2 W3_P_7_hGuards hrim hnoA hnoExit hCh 59 0 W3_P_7_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_P_7_db W3_P_7_hints 59 W3_P_7_hReplay h0
    intro j hj; exact hUp j (by rw [W3_P_7_hHlen]; omega)
  · exact W3_P_7_hEmpty

private def W3_bay_13_U : List (Fin 531) := [345, 346, 347]
private def W3_bay_13_fb : List (Fin 531 × Fin 531) := [(345, 302), (346, 303), (347, 302), (347, 303)]
private def W3_bay_13_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_13_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_13_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 345 286)) (BitTree.node (some (mkVarP 345 347)) (BitTree.node (some (mkVarP 347 345)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 346 345)) (BitTree.node (some (mkVarD 347 345)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 345 346)) (BitTree.node (some (mkVarP 346 286)) (BitTree.node (some (mkVarP 347 346)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 346 347)) (BitTree.node (some (mkVarD 347 346)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_13_varTree : BitTree (Option (SubVar capC)) := W3_bay_13_varTree_s0

private def W3_bay_13_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_13_varTree.getD vid none

private def W3_bay_13_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_13_dbTree : CTree := W3_bay_13_ct0
private noncomputable def W3_bay_13_db (i : ℕ) : ℕ := W3_bay_13_dbTree.get i

private def W3_bay_13_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_13_hints : List ℕ := W3_bay_13_hp0

private lemma W3_bay_13_hU : checkValidSubU capC W3_bay_13_U = true := by decide +kernel
private lemma W3_bay_13_hGuards : W3_bay_13_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_13_U gs A0) = true := by decide +kernel
private lemma W3_bay_13_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_13_U W3_bay_13_fb capSep2 W3_bay_13_guards W3_bay_13_childEdges W3_bay_13_varOf W3_bay_13_db 0 11 = true := by decide +kernel
private lemma W3_bay_13_hEmpty : clauseOf W3_bay_13_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_13_hReplay : checkR W3_bay_13_db 11 W3_bay_13_hints = true := by decide +kernel
private lemma W3_bay_13_hHlen : W3_bay_13_hints.length = 8 := by decide +kernel
private lemma W3_bay_13_hCov : checkSubgraphCovers capC capNbrs W3_bay_13_U W3_bay_13_fb edges_W3_bay_13 = true := by decide +kernel
theorem thm_W3_bay_13 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_13 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_13_U W3_bay_13_fb edges_W3_bay_13 (valOfSubForest capC W3_bay_13_varOf) W3_bay_13_db 11 19 (by decide) W3_bay_13_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_13_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_13_U W3_bay_13_fb capSep2 W3_bay_13_guards W3_bay_13_childEdges W3_bay_13_varOf W3_bay_13_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_13_hU hSep2 W3_bay_13_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_13_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_13_db W3_bay_13_hints 11 W3_bay_13_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_13_hHlen]; omega)
  · exact W3_bay_13_hEmpty

private def W3_bt_13_U : List (Fin 531) := [286, 345, 346, 347]
private def W3_bt_13_fb : List (Fin 531 × Fin 531) := [(286, 302), (286, 303), (345, 302), (346, 303), (347, 302), (347, 303)]
private def W3_bt_13_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_13_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_13_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 345 286)) (BitTree.node (some (mkVarP 345 347)) (BitTree.node (some (mkVarP 347 345)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 346 345)) (BitTree.node (some (mkVarD 347 345)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 345 346)) (BitTree.node (some (mkVarP 346 286)) (BitTree.node (some (mkVarP 347 346)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 346 347)) (BitTree.node (some (mkVarD 347 346)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_13_varTree : BitTree (Option (SubVar capC)) := W3_bt_13_varTree_s0

private def W3_bt_13_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_13_varTree.getD vid none

private def W3_bt_13_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_13_dbTree : CTree := W3_bt_13_ct0
private noncomputable def W3_bt_13_db (i : ℕ) : ℕ := W3_bt_13_dbTree.get i

private def W3_bt_13_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_13_hints : List ℕ := W3_bt_13_hp0

private lemma W3_bt_13_hU : checkValidSubU capC W3_bt_13_U = true := by decide +kernel
private lemma W3_bt_13_hGuards : W3_bt_13_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_13_U gs A0) = true := by decide +kernel
private lemma W3_bt_13_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_13_U W3_bt_13_fb capSep2 W3_bt_13_guards W3_bt_13_childEdges W3_bt_13_varOf W3_bt_13_db 0 11 = true := by decide +kernel
private lemma W3_bt_13_hEmpty : clauseOf W3_bt_13_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_13_hReplay : checkR W3_bt_13_db 11 W3_bt_13_hints = true := by decide +kernel
private lemma W3_bt_13_hHlen : W3_bt_13_hints.length = 8 := by decide +kernel
private lemma W3_bt_13_hCov : checkSubgraphCovers capC capNbrs W3_bt_13_U W3_bt_13_fb edges_W3_bt_13 = true := by decide +kernel
theorem thm_W3_bt_13 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_13 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_13_U W3_bt_13_fb edges_W3_bt_13 (valOfSubForest capC W3_bt_13_varOf) W3_bt_13_db 11 19 (by decide) W3_bt_13_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_13_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_13_U W3_bt_13_fb capSep2 W3_bt_13_guards W3_bt_13_childEdges W3_bt_13_varOf W3_bt_13_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_13_hU hSep2 W3_bt_13_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_13_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_13_db W3_bt_13_hints 11 W3_bt_13_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_13_hHlen]; omega)
  · exact W3_bt_13_hEmpty

private def W3_Q_13_U : List (Fin 531) := [286, 287, 288, 289, 303, 304, 305, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356]
private def W3_Q_13_fb : List (Fin 531 × Fin 531) := [(286, 302), (289, 4), (303, 4), (303, 302), (304, 4), (305, 4), (345, 302), (347, 302), (355, 4), (356, 4)]
private def W3_Q_13_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_Q_13_childEdges : List (List (Fin 531 × Fin 531)) := [edges_W3_I14_L3, edges_W3_bay_13, edges_W3_bt_13]

private def W3_Q_13_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 286 303)) (BitTree.node (some (mkVarP 286 346)) (BitTree.node (some (mkVarP 303 287)) (BitTree.node (some (mkVarP 347 303)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 348 303)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 303 348)) (BitTree.node (some (mkVarD 287 303)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 303 7)) (BitTree.node (some (mkVarP 303 346)) (BitTree.node (some (mkVarP 350 303)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 304 303)) (BitTree.node (some (mkVarD 346 303)) BitTree.empty BitTree.empty) BitTree.empty))) (BitTree.node (some (mkVarP 286 345)) (BitTree.node (some (mkVarP 287 303)) (BitTree.node (some (mkVarP 303 304)) (BitTree.node (some (mkVarP 348 303)) BitTree.empty BitTree.empty) (BitTree.node (some (mkVarD 350 303)) BitTree.empty BitTree.empty)) (BitTree.node (some (mkVarP 303 350)) (BitTree.node (some (mkVarD 304 303)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 303 286)) (BitTree.node (some (mkVarP 303 347)) (BitTree.node (some (mkVarD 286 303)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 346 303)) (BitTree.node (some (mkVarD 347 303)) BitTree.empty BitTree.empty) BitTree.empty))))
private def W3_Q_13_varTree : BitTree (Option (SubVar capC)) := W3_Q_13_varTree_s0

private def W3_Q_13_varOf (vid : ℕ) : Option (SubVar capC) := W3_Q_13_varTree.getD vid none

private def W3_Q_13_ct0 : CTree := (CTree.split 32 (CTree.split 16 (CTree.split 8 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 2359299) (CTree.leaf 2490377)) (CTree.split 3 (CTree.leaf 2621467) (CTree.leaf 2752541))) (CTree.split 6 (CTree.split 5 (CTree.leaf 2883615) (CTree.leaf 3014689)) (CTree.split 7 (CTree.leaf 3145763) (CTree.leaf 124616867648590025338348539891941386)))) (CTree.split 12 (CTree.split 10 (CTree.split 9 (CTree.leaf 327683) (CTree.leaf 458755)) (CTree.split 11 (CTree.leaf 983053) (CTree.leaf 1114125))) (CTree.split 14 (CTree.split 13 (CTree.leaf 1507341) (CTree.leaf 1638413)) (CTree.split 15 (CTree.leaf 1245199) (CTree.leaf 1376271))))) (CTree.split 24 (CTree.split 20 (CTree.split 18 (CTree.split 17 (CTree.leaf 1245201) (CTree.leaf 1376273)) (CTree.split 19 (CTree.leaf 1507347) (CTree.leaf 1638419))) (CTree.split 22 (CTree.split 21 (CTree.leaf 1507349) (CTree.leaf 1638421)) (CTree.split 23 (CTree.leaf 36268291102902515952648196) (CTree.leaf 36268291102902515953041410)))) (CTree.split 28 (CTree.split 26 (CTree.split 25 (CTree.leaf 176540628522817109866870514379522056) (CTree.leaf 2818059)) (CTree.split 27 (CTree.leaf 2949131) (CTree.leaf 2555917))) (CTree.split 30 (CTree.split 29 (CTree.leaf 2686989) (CTree.leaf 3080205)) (CTree.split 31 (CTree.leaf 3211277) (CTree.leaf 2818063)))))) (CTree.split 48 (CTree.split 40 (CTree.split 36 (CTree.split 34 (CTree.split 33 (CTree.leaf 2949135) (CTree.leaf 2818065)) (CTree.split 35 (CTree.leaf 2949137) (CTree.leaf 2555923))) (CTree.split 38 (CTree.split 37 (CTree.leaf 2686995) (CTree.leaf 3080211)) (CTree.split 39 (CTree.leaf 3211283) (CTree.leaf 2555925)))) (CTree.split 44 (CTree.split 42 (CTree.split 41 (CTree.leaf 2686997) (CTree.leaf 3080213)) (CTree.split 43 (CTree.leaf 3211285) (CTree.leaf 2818071))) (CTree.split 46 (CTree.split 45 (CTree.leaf 2949143) (CTree.leaf 2424857)) (CTree.split 47 (CTree.leaf 2818073) (CTree.leaf 2949145))))) (CTree.split 56 (CTree.split 52 (CTree.split 50 (CTree.split 49 (CTree.leaf 103080656915) (CTree.leaf 25)) (CTree.split 51 (CTree.leaf 221366558461360209948) (CTree.leaf 6192535387766827))) (CTree.split 54 (CTree.split 53 (CTree.leaf 94490591244) (CTree.leaf 1441805)) (CTree.split 55 (CTree.leaf 1441804) (CTree.leaf 22)))) (CTree.split 60 (CTree.split 58 (CTree.split 57 (CTree.leaf 13) (CTree.leaf 19)) (CTree.split 59 (CTree.leaf 21) (CTree.leaf 43))) (CTree.split 62 (CTree.split 61 (CTree.leaf 45) (CTree.leaf 29)) (CTree.split 63 (CTree.leaf 31) (CTree.leaf 0)))))))
private def W3_Q_13_dbTree : CTree := W3_Q_13_ct0
private noncomputable def W3_Q_13_db (i : ℕ) : ℕ := W3_Q_13_dbTree.get i

private def W3_Q_13_hp0 : List ℕ := [40173461833952311963776438617697399052433475607746833059676175, 36779900288295094442743841168887514312304379176882798606, 26517205601083195416, 10141245905340595626100338458674, 12260015479530412771330044980908420888754825572792664114, 42124927915998379469728842899980034074696990318643897259359321718834, 44171188414445916750850391172706189784759120448959195331685859160879005746, 57671734, 13631544, 19923000, 22020152, 46137400, 47185976, 4194364, 5242941, 64650249520479439942738366169150]
private def W3_Q_13_hints : List ℕ := W3_Q_13_hp0

private lemma W3_Q_13_hU : checkValidSubU capC W3_Q_13_U = true := by decide +kernel
private lemma W3_Q_13_hGuards : W3_Q_13_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_Q_13_U gs A0) = true := by decide +kernel
private lemma W3_Q_13_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_Q_13_U W3_Q_13_fb capSep2 W3_Q_13_guards W3_Q_13_childEdges W3_Q_13_varOf W3_Q_13_db 0 48 = true := by decide +kernel
private lemma W3_Q_13_hEmpty : clauseOf W3_Q_13_db (64 - 1) = [] := by decide +kernel
private lemma W3_Q_13_hReplay : checkR W3_Q_13_db 48 W3_Q_13_hints = true := by decide +kernel
private lemma W3_Q_13_hHlen : W3_Q_13_hints.length = 16 := by decide +kernel
private lemma W3_Q_13_hCov : checkSubgraphCovers capC capNbrs W3_Q_13_U W3_Q_13_fb edges_W3_Q_13 = true := by decide +kernel
theorem thm_W3_Q_13 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_Q_13 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_Q_13_U W3_Q_13_fb edges_W3_Q_13 (valOfSubForest capC W3_Q_13_varOf) W3_Q_13_db 48 64 (by decide) W3_Q_13_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_Q_13_childEdges, SubgraphDisj par ce := by
      intro ce hce; simp only [W3_Q_13_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce
      rcases hce with rfl | rfl | rfl
      · exact thm_W3_I14_L3 par hrim hnoA
      · exact thm_W3_bay_13 par hrim hnoA
      · exact thm_W3_bt_13 par hrim hnoA
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_Q_13_U W3_Q_13_fb capSep2 W3_Q_13_guards W3_Q_13_childEdges W3_Q_13_varOf W3_Q_13_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_Q_13_hU hSep2 W3_Q_13_hGuards hrim hnoA hnoExit hCh 48 0 W3_Q_13_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_Q_13_db W3_Q_13_hints 48 W3_Q_13_hReplay h0
    intro j hj; exact hUp j (by rw [W3_Q_13_hHlen]; omega)
  · exact W3_Q_13_hEmpty

private def W3_bay_12_U : List (Fin 531) := [342, 343, 344]
private def W3_bay_12_fb : List (Fin 531 × Fin 531) := [(342, 301), (343, 302), (344, 301), (344, 302)]
private def W3_bay_12_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bay_12_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bay_12_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 342 285)) (BitTree.node (some (mkVarP 342 344)) (BitTree.node (some (mkVarP 344 342)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 343 342)) (BitTree.node (some (mkVarD 344 342)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 342 343)) (BitTree.node (some (mkVarP 343 285)) (BitTree.node (some (mkVarP 344 343)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 343 344)) (BitTree.node (some (mkVarD 344 343)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bay_12_varTree : BitTree (Option (SubVar capC)) := W3_bay_12_varTree_s0

private def W3_bay_12_varOf (vid : ℕ) : Option (SubVar capC) := W3_bay_12_varTree.getD vid none

private def W3_bay_12_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bay_12_dbTree : CTree := W3_bay_12_ct0
private noncomputable def W3_bay_12_db (i : ℕ) : ℕ := W3_bay_12_dbTree.get i

private def W3_bay_12_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458782106025459729]
private def W3_bay_12_hints : List ℕ := W3_bay_12_hp0

private lemma W3_bay_12_hU : checkValidSubU capC W3_bay_12_U = true := by decide +kernel
private lemma W3_bay_12_hGuards : W3_bay_12_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bay_12_U gs A0) = true := by decide +kernel
private lemma W3_bay_12_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bay_12_U W3_bay_12_fb capSep2 W3_bay_12_guards W3_bay_12_childEdges W3_bay_12_varOf W3_bay_12_db 0 11 = true := by decide +kernel
private lemma W3_bay_12_hEmpty : clauseOf W3_bay_12_db (19 - 1) = [] := by decide +kernel
private lemma W3_bay_12_hReplay : checkR W3_bay_12_db 11 W3_bay_12_hints = true := by decide +kernel
private lemma W3_bay_12_hHlen : W3_bay_12_hints.length = 8 := by decide +kernel
private lemma W3_bay_12_hCov : checkSubgraphCovers capC capNbrs W3_bay_12_U W3_bay_12_fb edges_W3_bay_12 = true := by decide +kernel
theorem thm_W3_bay_12 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bay_12 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bay_12_U W3_bay_12_fb edges_W3_bay_12 (valOfSubForest capC W3_bay_12_varOf) W3_bay_12_db 11 19 (by decide) W3_bay_12_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bay_12_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bay_12_U W3_bay_12_fb capSep2 W3_bay_12_guards W3_bay_12_childEdges W3_bay_12_varOf W3_bay_12_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bay_12_hU hSep2 W3_bay_12_hGuards hrim hnoA hnoExit hCh 11 0 W3_bay_12_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bay_12_db W3_bay_12_hints 11 W3_bay_12_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bay_12_hHlen]; omega)
  · exact W3_bay_12_hEmpty

private def W3_bt_12_U : List (Fin 531) := [285, 342, 343, 344]
private def W3_bt_12_fb : List (Fin 531 × Fin 531) := [(285, 301), (285, 302), (342, 301), (343, 302), (344, 301), (344, 302)]
private def W3_bt_12_guards : List (List (Fin 531) × List (Fin 531)) := []
private def W3_bt_12_childEdges : List (List (Fin 531 × Fin 531)) := []

private def W3_bt_12_varTree_s0 : BitTree (Option (SubVar capC)) := (BitTree.node (none) (BitTree.node (some (mkVarP 342 285)) (BitTree.node (some (mkVarP 342 344)) (BitTree.node (some (mkVarP 344 342)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 343 342)) (BitTree.node (some (mkVarD 344 342)) BitTree.empty BitTree.empty) BitTree.empty)) (BitTree.node (some (mkVarP 342 343)) (BitTree.node (some (mkVarP 343 285)) (BitTree.node (some (mkVarP 344 343)) BitTree.empty BitTree.empty) BitTree.empty) (BitTree.node (some (mkVarP 343 344)) (BitTree.node (some (mkVarD 344 343)) BitTree.empty BitTree.empty) BitTree.empty)))
private def W3_bt_12_varTree : BitTree (Option (SubVar capC)) := W3_bt_12_varTree_s0

private def W3_bt_12_varOf (vid : ℕ) : Option (SubVar capC) := W3_bt_12_varTree.getD vid none

private def W3_bt_12_ct0 : CTree := (CTree.split 9 (CTree.split 4 (CTree.split 2 (CTree.split 1 (CTree.leaf 1179663) (CTree.leaf 1310737)) (CTree.split 3 (CTree.leaf 25770065922) (CTree.leaf 51540262920))) (CTree.split 6 (CTree.split 5 (CTree.leaf 1048590) (CTree.leaf 1245187)) (CTree.split 7 (CTree.leaf 1245189) (CTree.split 8 (CTree.leaf 1245191) (CTree.leaf 1376265))))) (CTree.split 14 (CTree.split 11 (CTree.split 10 (CTree.leaf 1376267) (CTree.leaf 1376269)) (CTree.split 12 (CTree.leaf 21) (CTree.split 13 (CTree.leaf 17) (CTree.leaf 14)))) (CTree.split 16 (CTree.split 15 (CTree.leaf 18) (CTree.leaf 3)) (CTree.split 17 (CTree.leaf 5) (CTree.split 18 (CTree.leaf 7) (CTree.leaf 0))))))
private def W3_bt_12_dbTree : CTree := W3_bt_12_ct0
private noncomputable def W3_bt_12_db (i : ℕ) : ℕ := W3_bt_12_dbTree.get i

private def W3_bt_12_hp0 : List ℕ := [4611698113065779209, 2097164, 5242893, 1048590, 6291471, 7340047, 8388623, 3458784305047666704]
private def W3_bt_12_hints : List ℕ := W3_bt_12_hp0

private lemma W3_bt_12_hU : checkValidSubU capC W3_bt_12_U = true := by decide +kernel
private lemma W3_bt_12_hGuards : W3_bt_12_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs W3_bt_12_U gs A0) = true := by decide +kernel
private lemma W3_bt_12_hOrig : checkSubOrigRange 2 6 capC capNbrs capPx capPy capKap W3_bt_12_U W3_bt_12_fb capSep2 W3_bt_12_guards W3_bt_12_childEdges W3_bt_12_varOf W3_bt_12_db 0 11 = true := by decide +kernel
private lemma W3_bt_12_hEmpty : clauseOf W3_bt_12_db (19 - 1) = [] := by decide +kernel
private lemma W3_bt_12_hReplay : checkR W3_bt_12_db 11 W3_bt_12_hints = true := by decide +kernel
private lemma W3_bt_12_hHlen : W3_bt_12_hints.length = 8 := by decide +kernel
private lemma W3_bt_12_hCov : checkSubgraphCovers capC capNbrs W3_bt_12_U W3_bt_12_fb edges_W3_bt_12 = true := by decide +kernel
theorem thm_W3_bt_12 : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_W3_bt_12 := by
  apply subgraph_disj_of_chunked_lrat capAC capNbrs W3_bt_12_U W3_bt_12_fb edges_W3_bt_12 (valOfSubForest capC W3_bt_12_varOf) W3_bt_12_db 11 19 (by decide) W3_bt_12_hCov
  · intro par hrim hnoA hnoExit j hj
    have hCh : ∀ ce ∈ W3_bt_12_childEdges, SubgraphDisj par ce := by intro ce hce; cases hce
    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap W3_bt_12_U W3_bt_12_fb capSep2 W3_bt_12_guards W3_bt_12_childEdges W3_bt_12_varOf W3_bt_12_db hGrad hNbrs hLeftF hKap hCoordKapBnd W3_bt_12_hU hSep2 W3_bt_12_hGuards hrim hnoA hnoExit hCh 11 0 W3_bt_12_hOrig j (Nat.zero_le j) (by omega)
  · intro ν h0
    have hUp := checkR_sound (ν := ν) W3_bt_12_db W3_bt_12_hints 11 W3_bt_12_hReplay h0
    intro j hj; exact hUp j (by rw [W3_bt_12_hHlen]; omega)
  · exact W3_bt_12_hEmpty

end Durer.Champions.Tet2116LowAngle

end
