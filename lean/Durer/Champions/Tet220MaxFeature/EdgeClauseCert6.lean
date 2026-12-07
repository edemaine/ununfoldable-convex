module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_300 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(104, 5, ⟨17, 3, [22], [6], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (197810665340115165145407063741214134) (0)⟩)]

private theorem hEC_300 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7457 ecItem_300 = true := by
  decide +kernel

@[expose] def ecItem_301 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(152, 5, ⟨33, 4, [38], [7], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (197810665340115165145407063741214134) (0)⟩)]

private theorem hEC_301 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7458 ecItem_301 = true := by
  decide +kernel

@[expose] def ecItem_302 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 5, ⟨49, 5, [54], [8], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (197810665340115165145407063741214134) (0)⟩)]

private theorem hEC_302 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7459 ecItem_302 = true := by
  decide +kernel

@[expose] def ecItem_303 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(115, 1, ⟨20, 19, [21], [3, 6, 18], [20, 21], false, true, false, none, .direct (308319933281475527246800890227430806) (1686705166064626394198490255)⟩)]

private theorem hEC_303 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7460 ecItem_303 = true := by
  decide +kernel

@[expose] def ecItem_304 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(211, 1, ⟨52, 51, [53], [5, 8, 50], [52, 53], false, true, false, none, .direct (308319933281475527246800890227430806) (1686705166064626394198490255)⟩)]

private theorem hEC_304 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7461 ecItem_304 = true := by
  decide +kernel

@[expose] def ecItem_305 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [14], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_305 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7462 ecItem_305 = true := by
  decide +kernel

@[expose] def ecItem_306 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [30], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_306 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7463 ecItem_306 = true := by
  decide +kernel

@[expose] def ecItem_307 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [46], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(8, 157990289644848670608274906677248), (41, 10122556343592142344182415092613120), (42, 12679454658110402718037487908814848), (43, 8862410843946629715171036782133248), (45, 8641273502041743418761223277117440), (47, 12580193273520718315840967335215104), (48, 11590681337138095880564259319447552), (51, 10837347722277007786656549465751552), (53, 11160778986138820717334256492216320), (55, 16478004819946660369095550436376576), (56, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_307 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7464 ecItem_307 = true := by
  decide +kernel

@[expose] def ecItem_308 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [4], [3], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 57788629040743606226152372414971904), (41, 4374917830656460181669901745631789056), (42, 3234867579194907134786589979211464704), (43, 3702357457669552425523892104628011008), (45, 3653318760548871897031129506957492224), (47, 3414167190598044264498928978025775104), (48, 3405028049902086290833207115118542848), (49, 4124065749433274030105776831483346944), (50, 3180324337884089935558123779740663808), (51, 3548119586860017366014620013820903424), (53, 3606745094917298416999500718823964672), (55, 3518401908285863527035002074597163008), (56, 3511090627420767805089038124212813824)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_308 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7465 ecItem_308 = true := by
  decide +kernel

@[expose] def ecItem_309 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [5], [4], [3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 57788629040743606226152372414971904), (9, 4374917830656460181669901745631789056), (10, 3234867579194907134786589979211464704), (11, 3702357457669552425523892104628011008), (13, 3653318760548871897031129506957492224), (15, 3414167190598044264498928978025775104), (16, 3405028049902086290833207115118542848), (17, 4124065749433274030105776831483346944), (18, 3180324337884089935558123779740663808), (19, 3548119586860017366014620013820903424), (21, 3606745094917298416999500718823964672), (23, 3518401908285863527035002074597163008), (24, 3511090627420767805089038124212813824)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_309 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7466 ecItem_309 = true := by
  decide +kernel

@[expose] def ecItem_310 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [3], [5], [3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 57736297035762193424167113177694208), (25, 4375173586213247822511445416215576576), (26, 3235123335110446464077826650917568512), (27, 3702613213631729255904139033758924800), (29, 3653574516515758107386418189777764352), (31, 3414422946561127789243886879037718528), (32, 3405283805868967188526202569587949568), (33, 4124318265630491427182336325135106048), (34, 3180275718052881485575081683786399744), (35, 3548372157502979936867080507320434688), (37, 3606997665567744167839878523870248960), (39, 3518353288161604492886811633967431680), (40, 3511042007575845602839742578557976576)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_310 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7467 ecItem_310 = true := by
  decide +kernel

@[expose] def ecItem_311 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 4, ⟨10, 9, [6], [3], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (57013408644269181431375638944263588406) (13610564913309968965912473283217174)⟩)]

private theorem hEC_311 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7468 ecItem_311 = true := by
  decide +kernel

@[expose] def ecItem_312 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(133, 4, ⟨26, 25, [7], [4], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (57013408644269181431375638944263588406) (13610564913309968965912473283217174)⟩)]

private theorem hEC_312 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7469 ecItem_312 = true := by
  decide +kernel

@[expose] def ecItem_313 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(182, 4, ⟨42, 41, [8], [5], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57013408644269181431375638944263588406) (13610564913309968965912473283217174)⟩)]

private theorem hEC_313 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7470 ecItem_313 = true := by
  decide +kernel

@[expose] def ecItem_314 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 0, ⟨22, 17, [23], [3, 18], [22, 23, 24], false, true, false, none, .direct (2885209792330203730463445726338753646) (228680589418326825156422919199)⟩)]

private theorem hEC_314 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7471 ecItem_314 = true := by
  decide +kernel

@[expose] def ecItem_315 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [28], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 385145840922754884725017352863744), (25, 10591865235082322786527438232879104), (26, 12412504166547370825600291336880128), (27, 9253520966618310778043598572093440), (29, 9053832027945234697126118871269376), (31, 12969974221404751074918186946134016), (32, 11851699091210472174460112572776448), (33, 13650877195732156855871724540919808), (34, 17210599907678770480173599126716416), (35, 11214109240975776001362142393532416), (37, 11353439536264823830207111324762112), (39, 15804414321920272605593726022057984), (40, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_315 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7472 ecItem_315 = true := by
  decide +kernel

@[expose] def ecItem_316 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [44], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 385145840922754884725017352863744), (41, 10591865235082322786527438232879104), (42, 12412504166547370825600291336880128), (43, 9253520966618310778043598572093440), (45, 9053832027945234697126118871269376), (47, 12969974221404751074918186946134016), (48, 11851699091210472174460112572776448), (49, 13650877195732156855871724540919808), (50, 17210599907678770480173599126716416), (51, 11214109240975776001362142393532416), (53, 11353439536264823830207111324762112), (55, 15804414321920272605593726022057984), (56, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_316 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7473 ecItem_316 = true := by
  decide +kernel

@[expose] def ecItem_317 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [12], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 385145840922754884725017352863744), (9, 10591865235082322786527438232879104), (10, 12412504166547370825600291336880128), (11, 9253520966618310778043598572093440), (13, 9053832027945234697126118871269376), (15, 12969974221404751074918186946134016), (16, 11851699091210472174460112572776448), (17, 13650877195732156855871724540919808), (18, 17210599907678770480173599126716416), (19, 11214109240975776001362142393532416), (21, 11353439536264823830207111324762112), (23, 15804414321920272605593726022057984), (24, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_317 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7474 ecItem_317 = true := by
  decide +kernel

@[expose] def ecItem_318 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 47, 51], [3, 4, 8, 41, 42, 49, 50, 52, 54], [5, 43, 44, 45, 46, 47, 48, 51, 53, 55], false, true, false, none, .direct (702458319859837069432020125186194) (192983085498359254407803408152102)⟩)]

private theorem hEC_318 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7475 ecItem_318 = true := by
  decide +kernel

@[expose] def ecItem_319 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15, 19], [4, 5, 6, 9, 10, 17, 18, 20, 22], [3, 11, 12, 13, 14, 15, 16, 19, 21, 23], false, true, false, none, .direct (702458319859837069432020125186194) (192983085498359254407803408152102)⟩)]

private theorem hEC_319 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7476 ecItem_319 = true := by
  decide +kernel

@[expose] def ecItem_320 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31, 35], [3, 5, 7, 25, 26, 33, 34, 36, 38], [4, 27, 28, 29, 30, 31, 32, 35, 37, 39], false, true, false, none, .direct (702458319859837069432020125186194) (192983085498359254407803408152102)⟩)]

private theorem hEC_320 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7477 ecItem_320 = true := by
  decide +kernel

@[expose] def ecItem_321 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(137, 6, ⟨26, 32, [29], [4, 7], [25, 26, 27, 28, 29, 30, 31], false, true, false, some ⟨[25, 28, 29, 30], [(25, 4507510356769179463925880586240), (28, 128977408826822753141731920707584), (29, 140381031686761559981487042854912), (30, 116176362740416926347403915689984)]⟩, .direct (2233735004828669302860620486571900) (0)⟩)]

private theorem hEC_321 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7478 ecItem_321 = true := by
  decide +kernel

@[expose] def ecItem_322 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(186, 6, ⟨42, 48, [45], [5, 8], [41, 42, 43, 44, 45, 46, 47], false, true, false, some ⟨[41, 44, 45, 46], [(41, 4507510356769179463925880586240), (44, 128977408826822753141731920707584), (45, 140381031686761559981487042854912), (46, 116176362740416926347403915689984)]⟩, .direct (2233735004828669302860620486571900) (0)⟩)]

private theorem hEC_322 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7479 ecItem_322 = true := by
  decide +kernel

@[expose] def ecItem_323 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 6, ⟨10, 16, [13], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, some ⟨[9, 12, 13, 14], [(9, 4507510356769179463925880586240), (12, 128977408826822753141731920707584), (13, 140381031686761559981487042854912), (14, 116176362740416926347403915689984)]⟩, .direct (2233735004828669302860620486571900) (0)⟩)]

private theorem hEC_323 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7480 ecItem_323 = true := by
  decide +kernel

@[expose] def ecItem_324 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 2, ⟨32, 30, [26], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .direct (21243158998965957999174440490588600609) (0)⟩)]

private theorem hEC_324 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7481 ecItem_324 = true := by
  decide +kernel

@[expose] def ecItem_325 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 2, ⟨48, 46, [42], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .direct (21243158998965957999174440490588600609) (0)⟩)]

private theorem hEC_325 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7482 ecItem_325 = true := by
  decide +kernel

@[expose] def ecItem_326 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(103, 2, ⟨16, 14, [10], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .direct (21243158998965957999174440490588600609) (0)⟩)]

private theorem hEC_326 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7483 ecItem_326 = true := by
  decide +kernel

@[expose] def ecItem_327 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [25], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 356271929127085400218522219446272), (25, 10286383181433474250145995289526272), (27, 9054407915331222523869389727465472), (29, 9387250890994273731524924599697408), (31, 12354056374672352945736890688995328), (32, 11416963350206119279545536569409536), (33, 12989177565844469363110976516259840), (34, 16769702008842159760701386032939008), (35, 10775037436783009458724410306330624), (37, 10611837641825341475082937711984640), (39, 16956513371019837869374059965317120), (40, 16198600594621090268942662826459136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_327 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7484 ecItem_327 = true := by
  decide +kernel

@[expose] def ecItem_328 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [41], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 356271929127085400218522219446272), (41, 10286383181433474250145995289526272), (43, 9054407915331222523869389727465472), (45, 9387250890994273731524924599697408), (47, 12354056374672352945736890688995328), (48, 11416963350206119279545536569409536), (49, 12989177565844469363110976516259840), (50, 16769702008842159760701386032939008), (51, 10775037436783009458724410306330624), (53, 10611837641825341475082937711984640), (55, 16956513371019837869374059965317120), (56, 16198600594621090268942662826459136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_328 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7485 ecItem_328 = true := by
  decide +kernel

@[expose] def ecItem_329 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [9], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 356271929127085400218522219446272), (9, 10286383181433474250145995289526272), (11, 9054407915331222523869389727465472), (13, 9387250890994273731524924599697408), (15, 12354056374672352945736890688995328), (16, 11416963350206119279545536569409536), (17, 12989177565844469363110976516259840), (18, 16769702008842159760701386032939008), (19, 10775037436783009458724410306330624), (21, 10611837641825341475082937711984640), (23, 16956513371019837869374059965317120), (24, 16198600594621090268942662826459136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_329 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7486 ecItem_329 = true := by
  decide +kernel

@[expose] def ecItem_330 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (133965847057943457432605943143084303135) (3527642120064147377254445742451404637)⟩)]

private theorem hEC_330 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7487 ecItem_330 = true := by
  decide +kernel

@[expose] def ecItem_331 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (133965847057943457432605943143084303135) (3527642120064147377254445742451404637)⟩)]

private theorem hEC_331 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7488 ecItem_331 = true := by
  decide +kernel

@[expose] def ecItem_332 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (133965847057943457432605943143084303135) (3527642120064147377254445742451404637)⟩)]

private theorem hEC_332 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7489 ecItem_332 = true := by
  decide +kernel

@[expose] def ecItem_333 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [42], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (111395785199413165206910884347430623) (0)⟩)]

private theorem hEC_333 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7490 ecItem_333 = true := by
  decide +kernel

@[expose] def ecItem_334 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [10], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (111395785199413165206910884347430623) (0)⟩)]

private theorem hEC_334 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7491 ecItem_334 = true := by
  decide +kernel

@[expose] def ecItem_335 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [26], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (111395785199413165206910884347430623) (0)⟩)]

private theorem hEC_335 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7492 ecItem_335 = true := by
  decide +kernel

@[expose] def ecItem_336 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(111, 1, ⟨18, 24, [21], [3, 6], [17, 18, 19, 20, 21, 22, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_336 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7493 ecItem_336 = true := by
  decide +kernel

@[expose] def ecItem_337 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(160, 1, ⟨34, 40, [37], [4, 7], [33, 34, 35, 36, 37, 38, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_337 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7494 ecItem_337 = true := by
  decide +kernel

@[expose] def ecItem_338 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(207, 1, ⟨50, 56, [53], [5, 8], [49, 50, 51, 52, 53, 54, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_338 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7495 ecItem_338 = true := by
  decide +kernel

@[expose] def ecItem_339 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 5, ⟨34, 36, [40], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (4135680179616317659561195436126423) (0)⟩)]

private theorem hEC_339 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7496 ecItem_339 = true := by
  decide +kernel

@[expose] def ecItem_340 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 5, ⟨50, 52, [56], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (4135680179616317659561195436126423) (0)⟩)]

private theorem hEC_340 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7497 ecItem_340 = true := by
  decide +kernel

@[expose] def ecItem_341 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 5, ⟨18, 20, [24], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (4135680179616317659561195436126423) (0)⟩)]

private theorem hEC_341 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7498 ecItem_341 = true := by
  decide +kernel

@[expose] def ecItem_342 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨42, 45, [48], [5, 8], [41, 42, 43, 44, 46, 47, 48], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_342 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7499 ecItem_342 = true := by
  decide +kernel

@[expose] def ecItem_343 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨10, 13, [16], [3, 6], [9, 10, 11, 12, 14, 15, 16], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_343 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7500 ecItem_343 = true := by
  decide +kernel

@[expose] def ecItem_344 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 1, ⟨26, 29, [32], [4, 7], [25, 26, 27, 28, 30, 31, 32], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_344 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7501 ecItem_344 = true := by
  decide +kernel

@[expose] def ecItem_345 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(193, 2, ⟨45, 44, [42], [5, 8], [41, 42, 43, 45, 46, 47, 48], false, true, false, none, .direct (21227537570468670261561877263924333462) (0)⟩)]

private theorem hEC_345 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7502 ecItem_345 = true := by
  decide +kernel

@[expose] def ecItem_346 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [14], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 385145840922754884725017352863744), (9, 10591865235082322786527438232879104), (10, 12412504166547370825600291336880128), (11, 9253520966618310778043598572093440), (13, 9053832027945234697126118871269376), (15, 12969974221404751074918186946134016), (16, 11851699091210472174460112572776448), (17, 13650877195732156855871724540919808), (18, 17210599907678770480173599126716416), (19, 11214109240975776001362142393532416), (21, 11353439536264823830207111324762112), (23, 15804414321920272605593726022057984), (24, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_346 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7503 ecItem_346 = true := by
  decide +kernel

@[expose] def ecItem_347 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [30], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 385145840922754884725017352863744), (25, 10591865235082322786527438232879104), (26, 12412504166547370825600291336880128), (27, 9253520966618310778043598572093440), (29, 9053832027945234697126118871269376), (31, 12969974221404751074918186946134016), (32, 11851699091210472174460112572776448), (33, 13650877195732156855871724540919808), (34, 17210599907678770480173599126716416), (35, 11214109240975776001362142393532416), (37, 11353439536264823830207111324762112), (39, 15804414321920272605593726022057984), (40, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_347 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7504 ecItem_347 = true := by
  decide +kernel

@[expose] def ecItem_348 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [46], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 385145840922754884725017352863744), (41, 10591865235082322786527438232879104), (42, 12412504166547370825600291336880128), (43, 9253520966618310778043598572093440), (45, 9053832027945234697126118871269376), (47, 12969974221404751074918186946134016), (48, 11851699091210472174460112572776448), (49, 13650877195732156855871724540919808), (50, 17210599907678770480173599126716416), (51, 11214109240975776001362142393532416), (53, 11353439536264823830207111324762112), (55, 15804414321920272605593726022057984), (56, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_348 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7505 ecItem_348 = true := by
  decide +kernel

@[expose] def ecItem_349 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 4, ⟨10, 9, [12], [3, 6], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (1227015478407139136053150092333722977) (0)⟩)]

private theorem hEC_349 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7506 ecItem_349 = true := by
  decide +kernel

theorem hEdgeClauseChunk_6
    {φ : Finset E3 → E3 → E2} {par : Fin cap0.n → Fin cap0.n} {Tstar : Finset cap0.EdgeIdx}
    (hdev : IsDevelopment (cap0.faceFinsets pts0) φ)
    (hno : ¬ Overlaps (cap0.faceFinsets pts0) φ)
    (hrim : cap0.IsRimForest par)
    (hTconn : cap0.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (cap0.faceFinset pts0 (cap0.face1 k)) (cap0.faceFinset pts0 (cap0.face2 k)))
    (hcompl : ∀ k : cap0.EdgeIdx, k ∉ Tstar ↔ par cap0.intEdges[k].1 = cap0.intEdges[k].2 ∨ par cap0.intEdges[k].2 = cap0.intEdges[k].1)
    (hdual : ∀ (u : Fin cap0.n), cap0.nRim ≤ u.val → ∀ (k₀ : cap0.EdgeIdx),
      (cap0.intEdges[k₀] = (u, par u) ∨ cap0.intEdges[k₀] = (par u, u)) →
      ∀ (P : List cap0.EdgeIdx), cap0.dualGraph.IsTrail Tstar (cap0.face1 k₀) (cap0.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].2))) :
    ∀ j, 7457 ≤ j → j < 7507 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7457 + (j - 7457) := by omega
  have hlt : j - 7457 < 50 := by omega
  rw [hsub]
  exact match j - 7457, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7457 ecItem_300 hEC_300 7457 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7458 ecItem_301 hEC_301 7458 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7459 ecItem_302 hEC_302 7459 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7460 ecItem_303 hEC_303 7460 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7461 ecItem_304 hEC_304 7461 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7462 ecItem_305 hEC_305 7462 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7463 ecItem_306 hEC_306 7463 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7464 ecItem_307 hEC_307 7464 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7465 ecItem_308 hEC_308 7465 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7466 ecItem_309 hEC_309 7466 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7467 ecItem_310 hEC_310 7467 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7468 ecItem_311 hEC_311 7468 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7469 ecItem_312 hEC_312 7469 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7470 ecItem_313 hEC_313 7470 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7471 ecItem_314 hEC_314 7471 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7472 ecItem_315 hEC_315 7472 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7473 ecItem_316 hEC_316 7473 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7474 ecItem_317 hEC_317 7474 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7475 ecItem_318 hEC_318 7475 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7476 ecItem_319 hEC_319 7476 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7477 ecItem_320 hEC_320 7477 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7478 ecItem_321 hEC_321 7478 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7479 ecItem_322 hEC_322 7479 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7480 ecItem_323 hEC_323 7480 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7481 ecItem_324 hEC_324 7481 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7482 ecItem_325 hEC_325 7482 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7483 ecItem_326 hEC_326 7483 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7484 ecItem_327 hEC_327 7484 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7485 ecItem_328 hEC_328 7485 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7486 ecItem_329 hEC_329 7486 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7487 ecItem_330 hEC_330 7487 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7488 ecItem_331 hEC_331 7488 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7489 ecItem_332 hEC_332 7489 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7490 ecItem_333 hEC_333 7490 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7491 ecItem_334 hEC_334 7491 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7492 ecItem_335 hEC_335 7492 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7493 ecItem_336 hEC_336 7493 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7494 ecItem_337 hEC_337 7494 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7495 ecItem_338 hEC_338 7495 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7496 ecItem_339 hEC_339 7496 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7497 ecItem_340 hEC_340 7497 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7498 ecItem_341 hEC_341 7498 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7499 ecItem_342 hEC_342 7499 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7500 ecItem_343 hEC_343 7500 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7501 ecItem_344 hEC_344 7501 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7502 ecItem_345 hEC_345 7502 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7503 ecItem_346 hEC_346 7503 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7504 ecItem_347 hEC_347 7504 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7505 ecItem_348 hEC_348 7505 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7506 ecItem_349 hEC_349 7506 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
