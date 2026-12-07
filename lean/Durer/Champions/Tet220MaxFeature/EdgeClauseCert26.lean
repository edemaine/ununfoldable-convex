module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1300 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 23], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 20, 22], [3, 11, 12, 13, 16, 21, 23], false, true, false, none, .direct (340806202193489639979246095080393) (93490025888278591110408505671717)⟩)]

private theorem hEC_1300 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8457 ecItem_1300 = true := by
  decide +kernel

@[expose] def ecItem_1301 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 39], [3, 5, 7, 25, 26, 30, 31, 33, 34, 35, 36, 38], [4, 27, 28, 29, 32, 37, 39], false, true, false, none, .direct (340806202193489639979246095080393) (93490025888278591110408505671717)⟩)]

private theorem hEC_1301 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8458 ecItem_1301 = true := by
  decide +kernel

@[expose] def ecItem_1302 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 55], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 52, 54], [5, 43, 44, 45, 48, 53, 55], false, true, false, none, .direct (340806202193489639979246095080393) (93490025888278591110408505671717)⟩)]

private theorem hEC_1302 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8459 ecItem_1302 = true := by
  decide +kernel

@[expose] def ecItem_1303 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [20, 23], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 19, 22], [3, 13, 16, 20, 21, 23], false, true, false, none, .direct (262896360584685381036405048445339) (72041272281229206754509020985205)⟩)]

private theorem hEC_1303 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8460 ecItem_1303 = true := by
  decide +kernel

@[expose] def ecItem_1304 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [36, 39], [3, 5, 7, 25, 26, 27, 28, 30, 31, 33, 34, 35, 38], [4, 29, 32, 36, 37, 39], false, true, false, none, .direct (262896360584685381036405048445339) (72041272281229206754509020985205)⟩)]

private theorem hEC_1304 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8461 ecItem_1304 = true := by
  decide +kernel

@[expose] def ecItem_1305 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [52, 55], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50, 51, 54], [5, 45, 48, 52, 53, 55], false, true, false, none, .direct (262896360584685381036405048445339) (72041272281229206754509020985205)⟩)]

private theorem hEC_1305 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8462 ecItem_1305 = true := by
  decide +kernel

@[expose] def ecItem_1306 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 20, 23], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 19, 22], [3, 12, 13, 16, 20, 21, 23], false, true, false, none, .direct (336582858892078892957036974819931) (92291234151585647147932754985240)⟩)]

private theorem hEC_1306 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8463 ecItem_1306 = true := by
  decide +kernel

@[expose] def ecItem_1307 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 36, 39], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34, 35, 38], [4, 28, 29, 32, 36, 37, 39], false, true, false, none, .direct (336582858892078892957036974819931) (92291234151585647147932754985240)⟩)]

private theorem hEC_1307 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8464 ecItem_1307 = true := by
  decide +kernel

@[expose] def ecItem_1308 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 52, 55], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 51, 54], [5, 44, 45, 48, 52, 53, 55], false, true, false, none, .direct (336582858892078892957036974819931) (92291234151585647147932754985240)⟩)]

private theorem hEC_1308 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8465 ecItem_1308 = true := by
  decide +kernel

@[expose] def ecItem_1309 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 20, 23], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 22], [3, 11, 13, 16, 20, 21, 23], false, true, false, none, .direct (406875335491095438008533330056856) (111578086566035565985326955070300)⟩)]

private theorem hEC_1309 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8466 ecItem_1309 = true := by
  decide +kernel

@[expose] def ecItem_1310 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 36, 39], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35, 38], [4, 27, 29, 32, 36, 37, 39], false, true, false, none, .direct (406875335491095438008533330056856) (111578086566035565985326955070300)⟩)]

private theorem hEC_1310 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8467 ecItem_1310 = true := by
  decide +kernel

@[expose] def ecItem_1311 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 52, 55], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51, 54], [5, 43, 45, 48, 52, 53, 55], false, true, false, none, .direct (406875335491095438008533330056856) (111578086566035565985326955070300)⟩)]

private theorem hEC_1311 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8468 ecItem_1311 = true := by
  decide +kernel

@[expose] def ecItem_1312 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 20], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 22], [3, 11, 12, 13, 16, 20, 21, 23], false, true, false, none, .direct (419748839388225742848400408992442) (115184434465221643843612720862490)⟩)]

private theorem hEC_1312 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8469 ecItem_1312 = true := by
  decide +kernel

@[expose] def ecItem_1313 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 36], [3, 5, 7, 25, 26, 30, 31, 33, 34, 35, 38], [4, 27, 28, 29, 32, 36, 37, 39], false, true, false, none, .direct (419748839388225742848400408992442) (115184434465221643843612720862490)⟩)]

private theorem hEC_1313 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8470 ecItem_1313 = true := by
  decide +kernel

@[expose] def ecItem_1314 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 52], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 54], [5, 43, 44, 45, 48, 52, 53, 55], false, true, false, none, .direct (419748839388225742848400408992442) (115184434465221643843612720862490)⟩)]

private theorem hEC_1314 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8471 ecItem_1314 = true := by
  decide +kernel

@[expose] def ecItem_1315 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(215, 2, ⟨55, 54, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (136127649971717646740801132188222866767) (38827244538907867645669108698829990)⟩)]

private theorem hEC_1315 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8472 ecItem_1315 = true := by
  decide +kernel

@[expose] def ecItem_1316 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 2, ⟨23, 22, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (136127649976539471207389138124798459809) (38827245957362204194728773483673725)⟩)]

private theorem hEC_1316 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8473 ecItem_1316 = true := by
  decide +kernel

@[expose] def ecItem_1317 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 2, ⟨39, 38, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (136127649971717646740801132188222866767) (38827244538907867645669108698829990)⟩)]

private theorem hEC_1317 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8474 ecItem_1317 = true := by
  decide +kernel

@[expose] def ecItem_1318 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [23], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 251701630624982318308955583938560), (10, 13069535711321038528351967874383872), (11, 9101128750793929775503933572120576), (13, 9307831927020611593494722536013824), (16, 11058689809139309272062437273632768), (17, 13109891106506884251506587128037376), (18, 15976488784736730683417203245580288), (19, 10884123314073613450327388630024192), (21, 10589790529913861621111645351706624), (23, 16601777015938526127910051037315072), (24, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1318 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8475 ecItem_1318 = true := by
  decide +kernel

@[expose] def ecItem_1319 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [39], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 251701630624982318308955583938560), (26, 13069535711321038528351967874383872), (27, 9101128750793929775503933572120576), (29, 9307831927020611593494722536013824), (32, 11058689809139309272062437273632768), (33, 13109891106506884251506587128037376), (34, 15976488784736730683417203245580288), (35, 10884123314073613450327388630024192), (37, 10589790529913861621111645351706624), (39, 16601777015938526127910051037315072), (40, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1319 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8476 ecItem_1319 = true := by
  decide +kernel

@[expose] def ecItem_1320 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [55], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 251701630624982318308955583938560), (42, 13069535711321038528351967874383872), (43, 9101128750793929775503933572120576), (45, 9307831927020611593494722536013824), (48, 11058689809139309272062437273632768), (49, 13109891106506884251506587128037376), (50, 15976488784736730683417203245580288), (51, 10884123314073613450327388630024192), (53, 10589790529913861621111645351706624), (55, 16601777015938526127910051037315072), (56, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1320 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8477 ecItem_1320 = true := by
  decide +kernel

@[expose] def ecItem_1321 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 2, ⟨7, 26, [27], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1321 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8478 ecItem_1321 = true := by
  decide +kernel

@[expose] def ecItem_1322 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨8, 42, [43], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1322 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8479 ecItem_1322 = true := by
  decide +kernel

@[expose] def ecItem_1323 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 3, ⟨6, 10, [11], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1323 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8480 ecItem_1323 = true := by
  decide +kernel

@[expose] def ecItem_1324 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [27], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (10729114662574821333643933337732762) (0)⟩)]

private theorem hEC_1324 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8481 ecItem_1324 = true := by
  decide +kernel

@[expose] def ecItem_1325 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [43], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (10729114662574821333643933337732762) (0)⟩)]

private theorem hEC_1325 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8482 ecItem_1325 = true := by
  decide +kernel

@[expose] def ecItem_1326 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [11], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (10729114662574821333643933337732762) (0)⟩)]

private theorem hEC_1326 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8483 ecItem_1326 = true := by
  decide +kernel

@[expose] def ecItem_1327 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 19], [4, 5, 6, 9, 10, 12, 14, 15, 17, 20], [3, 11, 16, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (1069924701734033343554955970335928) (0)⟩)]

private theorem hEC_1327 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8484 ecItem_1327 = true := by
  decide +kernel

@[expose] def ecItem_1328 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 35], [3, 5, 7, 25, 26, 28, 30, 31, 33, 36], [4, 27, 32, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (1069924701734033343554955970335928) (0)⟩)]

private theorem hEC_1328 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8485 ecItem_1328 = true := by
  decide +kernel

@[expose] def ecItem_1329 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 51], [3, 4, 8, 41, 42, 44, 46, 47, 49, 52], [5, 43, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (1069924701734033343554955970335928) (0)⟩)]

private theorem hEC_1329 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8486 ecItem_1329 = true := by
  decide +kernel

@[expose] def ecItem_1330 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47, 51, 52], [3, 4, 8, 41, 42, 43, 49, 50, 54], [5, 44, 45, 46, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (698234991232764698798770971718780) (191784294599687207154909889730188)⟩)]

private theorem hEC_1330 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8487 ecItem_1330 = true := by
  decide +kernel

@[expose] def ecItem_1331 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 11, 17, 18, 22], [3, 12, 13, 14, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (698234991232764698798770971718780) (191784294599687207154909889730188)⟩)]

private theorem hEC_1331 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8488 ecItem_1331 = true := by
  decide +kernel

@[expose] def ecItem_1332 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31, 35, 36], [3, 5, 7, 25, 26, 27, 33, 34, 38], [4, 28, 29, 30, 31, 32, 35, 36, 37, 39], false, true, false, none, .direct (698234991232764698798770971718780) (191784294599687207154909889730188)⟩)]

private theorem hEC_1332 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8489 ecItem_1332 = true := by
  decide +kernel

@[expose] def ecItem_1333 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51, 52], [5, 43, 46, 48, 53, 54, 55, 56], false, true, false, none, .direct (383893476678356235590349196659215) (97238711519795851922222612206334)⟩)]

private theorem hEC_1333 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8490 ecItem_1333 = true := by
  decide +kernel

@[expose] def ecItem_1334 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 20], [3, 11, 14, 16, 21, 22, 23, 24], false, true, false, none, .direct (383893476678356235590349196659215) (97238711519795851922222612206334)⟩)]

private theorem hEC_1334 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8491 ecItem_1334 = true := by
  decide +kernel

@[expose] def ecItem_1335 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 38], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35, 36], [4, 27, 30, 32, 37, 38, 39, 40], false, true, false, none, .direct (383893476678356235590349196659215) (97238711519795851922222612206334)⟩)]

private theorem hEC_1335 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8492 ecItem_1335 = true := by
  decide +kernel

@[expose] def ecItem_1336 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 52, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51], [5, 43, 46, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (508769978344465217739196959746593) (128861922216477502158423988824301)⟩)]

private theorem hEC_1336 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8493 ecItem_1336 = true := by
  decide +kernel

@[expose] def ecItem_1337 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 20, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19], [3, 11, 14, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (508769978344465217739196959746593) (128861922216477502158423988824301)⟩)]

private theorem hEC_1337 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8494 ecItem_1337 = true := by
  decide +kernel

@[expose] def ecItem_1338 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 36, 38], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35], [4, 27, 30, 32, 36, 37, 38, 39, 40], false, true, false, none, .direct (508769978344465217739196959746593) (128861922216477502158423988824301)⟩)]

private theorem hEC_1338 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8495 ecItem_1338 = true := by
  decide +kernel

@[expose] def ecItem_1339 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 19], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 20, 22], [3, 12, 13, 16, 19, 21, 23], false, true, false, none, .direct (356226198341543654745076979457705) (97770200700834823495105922848246)⟩)]

private theorem hEC_1339 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8496 ecItem_1339 = true := by
  decide +kernel

@[expose] def ecItem_1340 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 35], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34, 36, 38], [4, 28, 29, 32, 35, 37, 39], false, true, false, none, .direct (356226198341543654745076979457705) (97770200700834823495105922848246)⟩)]

private theorem hEC_1340 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8497 ecItem_1340 = true := by
  decide +kernel

@[expose] def ecItem_1341 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 51], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 52, 54], [5, 44, 45, 48, 51, 53, 55], false, true, false, none, .direct (356226198341543654745076979457705) (97770200700834823495105922848246)⟩)]

private theorem hEC_1341 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8498 ecItem_1341 = true := by
  decide +kernel

@[expose] def ecItem_1342 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 19, 20], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 22], [3, 12, 13, 16, 19, 20, 21, 23], false, true, false, none, .direct (495981598114814721546775594972512) (136108210244852010391598786527054)⟩)]

private theorem hEC_1342 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8499 ecItem_1342 = true := by
  decide +kernel

@[expose] def ecItem_1343 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 35, 36], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34, 38], [4, 28, 29, 32, 35, 36, 37, 39], false, true, false, none, .direct (495981598114814721546775594972512) (136108210244852010391598786527054)⟩)]

private theorem hEC_1343 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8500 ecItem_1343 = true := by
  decide +kernel

@[expose] def ecItem_1344 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 51, 52], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 54], [5, 44, 45, 48, 51, 52, 53, 55], false, true, false, none, .direct (495981598114814721546775594972512) (136108210244852010391598786527054)⟩)]

private theorem hEC_1344 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8501 ecItem_1344 = true := by
  decide +kernel

@[expose] def ecItem_1345 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 19, 22], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 20], [3, 12, 13, 16, 19, 21, 22, 23], false, true, false, none, .direct (483296911707536715048395046960477) (132574098008525811801311499971336)⟩)]

private theorem hEC_1345 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8502 ecItem_1345 = true := by
  decide +kernel

@[expose] def ecItem_1346 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 35, 38], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34, 36], [4, 28, 29, 32, 35, 37, 38, 39], false, true, false, none, .direct (483296911707536715048395046960477) (132574098008525811801311499971336)⟩)]

private theorem hEC_1346 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8503 ecItem_1346 = true := by
  decide +kernel

@[expose] def ecItem_1347 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 51, 54], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 52], [5, 44, 45, 48, 51, 53, 54, 55], false, true, false, none, .direct (483296911707536715048395046960477) (132574098008525811801311499971336)⟩)]

private theorem hEC_1347 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8504 ecItem_1347 = true := by
  decide +kernel

@[expose] def ecItem_1348 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 19, 20, 22], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18], [3, 12, 13, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (623051978684141585608955547972374) (170912088916181314876740803009879)⟩)]

private theorem hEC_1348 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8505 ecItem_1348 = true := by
  decide +kernel

@[expose] def ecItem_1349 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 35, 36, 38], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34], [4, 28, 29, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (623051978684141585608955547972374) (170912088916181314876740803009879)⟩)]

private theorem hEC_1349 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8506 ecItem_1349 = true := by
  decide +kernel

theorem hEdgeClauseChunk_26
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
    ∀ j, 8457 ≤ j → j < 8507 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8457 + (j - 8457) := by omega
  have hlt : j - 8457 < 50 := by omega
  rw [hsub]
  exact match j - 8457, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8457 ecItem_1300 hEC_1300 8457 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8458 ecItem_1301 hEC_1301 8458 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8459 ecItem_1302 hEC_1302 8459 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8460 ecItem_1303 hEC_1303 8460 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8461 ecItem_1304 hEC_1304 8461 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8462 ecItem_1305 hEC_1305 8462 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8463 ecItem_1306 hEC_1306 8463 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8464 ecItem_1307 hEC_1307 8464 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8465 ecItem_1308 hEC_1308 8465 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8466 ecItem_1309 hEC_1309 8466 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8467 ecItem_1310 hEC_1310 8467 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8468 ecItem_1311 hEC_1311 8468 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8469 ecItem_1312 hEC_1312 8469 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8470 ecItem_1313 hEC_1313 8470 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8471 ecItem_1314 hEC_1314 8471 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8472 ecItem_1315 hEC_1315 8472 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8473 ecItem_1316 hEC_1316 8473 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8474 ecItem_1317 hEC_1317 8474 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8475 ecItem_1318 hEC_1318 8475 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8476 ecItem_1319 hEC_1319 8476 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8477 ecItem_1320 hEC_1320 8477 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8478 ecItem_1321 hEC_1321 8478 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8479 ecItem_1322 hEC_1322 8479 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8480 ecItem_1323 hEC_1323 8480 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8481 ecItem_1324 hEC_1324 8481 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8482 ecItem_1325 hEC_1325 8482 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8483 ecItem_1326 hEC_1326 8483 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8484 ecItem_1327 hEC_1327 8484 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8485 ecItem_1328 hEC_1328 8485 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8486 ecItem_1329 hEC_1329 8486 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8487 ecItem_1330 hEC_1330 8487 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8488 ecItem_1331 hEC_1331 8488 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8489 ecItem_1332 hEC_1332 8489 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8490 ecItem_1333 hEC_1333 8490 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8491 ecItem_1334 hEC_1334 8491 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8492 ecItem_1335 hEC_1335 8492 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8493 ecItem_1336 hEC_1336 8493 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8494 ecItem_1337 hEC_1337 8494 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8495 ecItem_1338 hEC_1338 8495 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8496 ecItem_1339 hEC_1339 8496 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8497 ecItem_1340 hEC_1340 8497 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8498 ecItem_1341 hEC_1341 8498 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8499 ecItem_1342 hEC_1342 8499 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8500 ecItem_1343 hEC_1343 8500 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8501 ecItem_1344 hEC_1344 8501 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8502 ecItem_1345 hEC_1345 8502 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8503 ecItem_1346 hEC_1346 8503 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8504 ecItem_1347 hEC_1347 8504 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8505 ecItem_1348 hEC_1348 8505 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8506 ecItem_1349 hEC_1349 8506 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
