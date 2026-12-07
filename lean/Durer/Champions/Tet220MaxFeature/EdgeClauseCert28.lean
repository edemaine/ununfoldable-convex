module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1400 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 20, 22], [4, 5, 6, 9, 10, 11, 12, 15, 17, 18, 19], [3, 13, 14, 16, 20, 21, 22, 23], false, true, false, none, .direct (422696636992407788269839566739016) (115939696328360485529629922586815)⟩)]

private theorem hEC_1400 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8557 ecItem_1400 = true := by
  decide +kernel

@[expose] def ecItem_1401 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 36, 38], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35], [4, 27, 29, 30, 32, 36, 37, 38, 39], false, true, false, none, .direct (566675195288909799479468297688505) (155476487256832140616704529211957)⟩)]

private theorem hEC_1401 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8558 ecItem_1401 = true := by
  decide +kernel

@[expose] def ecItem_1402 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 52, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51], [5, 43, 45, 46, 48, 52, 53, 54, 55], false, true, false, none, .direct (566675195288909799479468297688505) (155476487256832140616704529211957)⟩)]

private theorem hEC_1402 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8559 ecItem_1402 = true := by
  decide +kernel

@[expose] def ecItem_1403 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 20, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19], [3, 11, 13, 14, 16, 20, 21, 22, 23], false, true, false, none, .direct (566675195288909799479468297688505) (155476487256832140616704529211957)⟩)]

private theorem hEC_1403 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8560 ecItem_1403 = true := by
  decide +kernel

@[expose] def ecItem_1404 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [55], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1404 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8561 ecItem_1404 = true := by
  decide +kernel

@[expose] def ecItem_1405 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46], [3, 4, 8, 41, 42, 47, 49, 50, 51, 52, 54], [5, 43, 44, 46, 48, 53, 55, 56], false, true, false, none, .direct (342607322275449045711909716018999) (86858152547416732315519656322203)⟩)]

private theorem hEC_1405 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8562 ecItem_1405 = true := by
  decide +kernel

@[expose] def ecItem_1406 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14], [4, 5, 6, 9, 10, 15, 17, 18, 19, 20, 22], [3, 11, 12, 14, 16, 21, 23, 24], false, true, false, none, .direct (342607322275449045711909716018999) (86858152547416732315519656322203)⟩)]

private theorem hEC_1406 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8563 ecItem_1406 = true := by
  decide +kernel

@[expose] def ecItem_1407 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31, 35], [3, 5, 7, 25, 26, 27, 33, 34, 36, 38], [4, 28, 29, 30, 31, 32, 35, 37, 39], false, true, false, none, .direct (558480110247305208173877125084228) (153446314149102137272268836161017)⟩)]

private theorem hEC_1407 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8564 ecItem_1407 = true := by
  decide +kernel

@[expose] def ecItem_1408 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47, 51], [3, 4, 8, 41, 42, 43, 49, 50, 52, 54], [5, 44, 45, 46, 47, 48, 51, 53, 55], false, true, false, none, .direct (558480110247305208173877125084228) (153446314149102137272268836161017)⟩)]

private theorem hEC_1408 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8565 ecItem_1408 = true := by
  decide +kernel

@[expose] def ecItem_1409 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15, 19], [4, 5, 6, 9, 10, 11, 17, 18, 20, 22], [3, 12, 13, 14, 15, 16, 19, 21, 23], false, true, false, none, .direct (558480110247305208173877125084228) (153446314149102137272268836161017)⟩)]

private theorem hEC_1409 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8566 ecItem_1409 = true := by
  decide +kernel

@[expose] def ecItem_1410 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 35, 36], [3, 5, 7, 25, 26, 30, 31, 33, 34, 38], [4, 27, 28, 29, 32, 35, 36, 37, 39], false, true, false, none, .direct (639959974859280975616866119767396) (175644990989431989150602573845175)⟩)]

private theorem hEC_1410 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8567 ecItem_1410 = true := by
  decide +kernel

@[expose] def ecItem_1411 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 51, 52], [3, 4, 8, 41, 42, 46, 47, 49, 50, 54], [5, 43, 44, 45, 48, 51, 52, 53, 55], false, true, false, none, .direct (639959974859280975616866119767396) (175644990989431989150602573845175)⟩)]

private theorem hEC_1411 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8568 ecItem_1411 = true := by
  decide +kernel

@[expose] def ecItem_1412 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 19, 20], [4, 5, 6, 9, 10, 14, 15, 17, 18, 22], [3, 11, 12, 13, 16, 19, 20, 21, 23], false, true, false, none, .direct (639959974859280975616866119767396) (175644990989431989150602573845175)⟩)]

private theorem hEC_1412 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8569 ecItem_1412 = true := by
  decide +kernel

@[expose] def ecItem_1413 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 39], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35, 36, 38], [4, 28, 29, 31, 32, 37, 39], false, true, false, none, .direct (305539271999195079027979931236973) (83891223098013168317429137700932)⟩)]

private theorem hEC_1413 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8570 ecItem_1413 = true := by
  decide +kernel

@[expose] def ecItem_1414 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 55], [3, 4, 8, 41, 42, 43, 46, 49, 50, 51, 52, 54], [5, 44, 45, 47, 48, 53, 55], false, true, false, none, .direct (305539271999195079027979931236973) (83891223098013168317429137700932)⟩)]

private theorem hEC_1414 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8571 ecItem_1414 = true := by
  decide +kernel

@[expose] def ecItem_1415 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 23], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19, 20, 22], [3, 12, 13, 15, 16, 21, 23], false, true, false, none, .direct (305539271999195079027979931236973) (83891223098013168317429137700932)⟩)]

private theorem hEC_1415 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8572 ecItem_1415 = true := by
  decide +kernel

@[expose] def ecItem_1416 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 7, ⟨7, 36, [27], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1416 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8573 ecItem_1416 = true := by
  decide +kernel

@[expose] def ecItem_1417 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 7, ⟨8, 52, [43], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1417 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8574 ecItem_1417 = true := by
  decide +kernel

@[expose] def ecItem_1418 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 8, ⟨6, 20, [11], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1418 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8575 ecItem_1418 = true := by
  decide +kernel

@[expose] def ecItem_1419 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 38, 39], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35, 36], [4, 28, 29, 31, 32, 37, 38, 39], false, true, false, none, .direct (432610101094843188111687623280753) (118695126882887320631614502880553)⟩)]

private theorem hEC_1419 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8576 ecItem_1419 = true := by
  decide +kernel

@[expose] def ecItem_1420 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 54, 55], [3, 4, 8, 41, 42, 43, 46, 49, 50, 51, 52], [5, 44, 45, 47, 48, 53, 54, 55], false, true, false, none, .direct (432610101094843188111687623280753) (118695126882887320631614502880553)⟩)]

private theorem hEC_1420 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8577 ecItem_1420 = true := by
  decide +kernel

@[expose] def ecItem_1421 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 22, 23], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19, 20], [3, 12, 13, 15, 16, 21, 22, 23], false, true, false, none, .direct (432610101094843188111687623280753) (118695126882887320631614502880553)⟩)]

private theorem hEC_1421 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8578 ecItem_1421 = true := by
  decide +kernel

@[expose] def ecItem_1422 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 36, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35], [4, 28, 29, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (511552598889593674999552508899980) (140389527643935770408820772859538)⟩)]

private theorem hEC_1422 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8579 ecItem_1422 = true := by
  decide +kernel

@[expose] def ecItem_1423 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 52, 54], [3, 4, 8, 41, 42, 43, 46, 49, 50, 51], [5, 44, 45, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (511552598889593674999552508899980) (140389527643935770408820772859538)⟩)]

private theorem hEC_1423 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8580 ecItem_1423 = true := by
  decide +kernel

@[expose] def ecItem_1424 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 20, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19], [3, 12, 13, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (511552598889593674999552508899980) (140389527643935770408820772859538)⟩)]

private theorem hEC_1424 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8581 ecItem_1424 = true := by
  decide +kernel

@[expose] def ecItem_1425 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 35, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34, 36], [4, 28, 29, 31, 32, 35, 37, 38, 39], false, true, false, none, .direct (592008544230162353606460773352048) (162512086367163742211402123544871)⟩)]

private theorem hEC_1425 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8582 ecItem_1425 = true := by
  decide +kernel

@[expose] def ecItem_1426 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 51, 54], [3, 4, 8, 41, 42, 43, 46, 49, 50, 52], [5, 44, 45, 47, 48, 51, 53, 54, 55], false, true, false, none, .direct (592008544230162353606460773352048) (162512086367163742211402123544871)⟩)]

private theorem hEC_1426 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8583 ecItem_1426 = true := by
  decide +kernel

@[expose] def ecItem_1427 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 19, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18, 20], [3, 12, 13, 15, 16, 19, 21, 22, 23], false, true, false, none, .direct (592008544230162353606460773352048) (162512086367163742211402123544871)⟩)]

private theorem hEC_1427 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8584 ecItem_1427 = true := by
  decide +kernel

@[expose] def ecItem_1428 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 35, 38], [3, 5, 7, 25, 26, 30, 33, 34, 36], [4, 27, 28, 29, 31, 32, 35, 37, 38, 39], false, true, false, none, .direct (735986657056783896035895019267537) (202048852312103295542014089800433)⟩)]

private theorem hEC_1428 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8585 ecItem_1428 = true := by
  decide +kernel

@[expose] def ecItem_1429 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 51, 54], [3, 4, 8, 41, 42, 46, 49, 50, 52], [5, 43, 44, 45, 47, 48, 51, 53, 54, 55], false, true, false, none, .direct (735986657056783896035895019267537) (202048852312103295542014089800433)⟩)]

private theorem hEC_1429 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8586 ecItem_1429 = true := by
  decide +kernel

@[expose] def ecItem_1430 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 19, 22], [4, 5, 6, 9, 10, 14, 17, 18, 20], [3, 11, 12, 13, 15, 16, 19, 21, 22, 23], false, true, false, none, .direct (735986657056783896035895019267537) (202048852312103295542014089800433)⟩)]

private theorem hEC_1430 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8587 ecItem_1430 = true := by
  decide +kernel

@[expose] def ecItem_1431 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (725410530486134331913544159386163) (183796027285981066682070995341372)⟩)]

private theorem hEC_1431 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8588 ecItem_1431 = true := by
  decide +kernel

@[expose] def ecItem_1432 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (725410530486134331913544159386163) (183796027285981066682070995341372)⟩)]

private theorem hEC_1432 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8589 ecItem_1432 = true := by
  decide +kernel

@[expose] def ecItem_1433 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 35, 36, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34], [4, 27, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (725410530486134331913544159386163) (183796027285981066682070995341372)⟩)]

private theorem hEC_1433 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8590 ecItem_1433 = true := by
  decide +kernel

@[expose] def ecItem_1434 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 51], [3, 4, 8, 41, 44, 46, 49, 52], [5, 42, 43, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (1533630651222526368525179155917530) (0)⟩)]

private theorem hEC_1434 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8591 ecItem_1434 = true := by
  decide +kernel

@[expose] def ecItem_1435 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 19], [4, 5, 6, 9, 12, 14, 17, 20], [3, 10, 11, 15, 16, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (1533630651222526368525179155917530) (0)⟩)]

private theorem hEC_1435 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8592 ecItem_1435 = true := by
  decide +kernel

@[expose] def ecItem_1436 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 35], [3, 5, 7, 25, 28, 30, 33, 36], [4, 26, 27, 31, 32, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (1533630651222526368525179155917530) (0)⟩)]

private theorem hEC_1436 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8593 ecItem_1436 = true := by
  decide +kernel

@[expose] def ecItem_1437 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 51, 54], [3, 4, 8, 41, 42, 44, 49, 50, 52], [5, 43, 46, 47, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (689525931641659281579555650860113) (174773253051074451620742452416929)⟩)]

private theorem hEC_1437 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8594 ecItem_1437 = true := by
  decide +kernel

@[expose] def ecItem_1438 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 19, 22], [4, 5, 6, 9, 10, 12, 17, 18, 20], [3, 11, 14, 15, 16, 19, 21, 22, 23, 24], false, true, false, none, .direct (689525931641659281579555650860113) (174773253051074451620742452416929)⟩)]

private theorem hEC_1438 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8595 ecItem_1438 = true := by
  decide +kernel

@[expose] def ecItem_1439 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 35, 38], [3, 5, 7, 25, 26, 28, 33, 34, 36], [4, 27, 30, 31, 32, 35, 37, 38, 39, 40], false, true, false, none, .direct (689525931641659281579555650860113) (174773253051074451620742452416929)⟩)]

private theorem hEC_1439 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8596 ecItem_1439 = true := by
  decide +kernel

@[expose] def ecItem_1440 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50], [5, 43, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (814401668791075896840612279888938) (206396427938089077870967717759148)⟩)]

private theorem hEC_1440 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8597 ecItem_1440 = true := by
  decide +kernel

@[expose] def ecItem_1441 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18], [3, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (814401668791075896840612279888938) (206396427938089077870967717759148)⟩)]

private theorem hEC_1441 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8598 ecItem_1441 = true := by
  decide +kernel

@[expose] def ecItem_1442 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 35, 36, 38], [3, 5, 7, 25, 26, 28, 33, 34], [4, 27, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (814401668791075896840612279888938) (206396427938089077870967717759148)⟩)]

private theorem hEC_1442 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8599 ecItem_1442 = true := by
  decide +kernel

@[expose] def ecItem_1443 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [50, 51], [3, 4, 8, 41, 42, 44, 49, 52], [5, 43, 46, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2063051331922677686372469756662155) (522179662974116720674629376594657)⟩)]

private theorem hEC_1443 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8600 ecItem_1443 = true := by
  decide +kernel

@[expose] def ecItem_1444 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 50, 51, 52], [3, 4, 8, 41, 42, 44, 49], [5, 43, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2298166376490913792723985579659733) (581769472744598704148565487896010)⟩)]

private theorem hEC_1444 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8601 ecItem_1444 = true := by
  decide +kernel

@[expose] def ecItem_1445 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 18, 19, 20], [4, 5, 6, 9, 10, 12, 17], [3, 11, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2298166376490913792723985579659733) (581769472744598704148565487896010)⟩)]

private theorem hEC_1445 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8602 ecItem_1445 = true := by
  decide +kernel

@[expose] def ecItem_1446 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 34, 35, 36], [3, 5, 7, 25, 26, 28, 33], [4, 27, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2298166376490913792723985579659733) (581769472744598704148565487896010)⟩)]

private theorem hEC_1446 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8603 ecItem_1446 = true := by
  decide +kernel

@[expose] def ecItem_1447 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 51, 54], [3, 4, 8, 41, 42, 46, 49, 50, 52], [5, 43, 44, 47, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (668931812047417206292305453774038) (169524403593426408998065838289505)⟩)]

private theorem hEC_1447 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8604 ecItem_1447 = true := by
  decide +kernel

@[expose] def ecItem_1448 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 19, 22], [4, 5, 6, 9, 10, 14, 17, 18, 20], [3, 11, 12, 15, 16, 19, 21, 22, 23, 24], false, true, false, none, .direct (668931812047417206292305453774038) (169524403593426408998065838289505)⟩)]

private theorem hEC_1448 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8605 ecItem_1448 = true := by
  decide +kernel

@[expose] def ecItem_1449 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47, 51, 54], [3, 4, 8, 41, 42, 49, 50, 52], [5, 43, 44, 46, 47, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (757923052350825725533599793370819) (192124809021881958644453923909514)⟩)]

private theorem hEC_1449 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8606 ecItem_1449 = true := by
  decide +kernel

theorem hEdgeClauseChunk_28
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
    ∀ j, 8557 ≤ j → j < 8607 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8557 + (j - 8557) := by omega
  have hlt : j - 8557 < 50 := by omega
  rw [hsub]
  exact match j - 8557, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8557 ecItem_1400 hEC_1400 8557 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8558 ecItem_1401 hEC_1401 8558 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8559 ecItem_1402 hEC_1402 8559 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8560 ecItem_1403 hEC_1403 8560 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8561 ecItem_1404 hEC_1404 8561 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8562 ecItem_1405 hEC_1405 8562 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8563 ecItem_1406 hEC_1406 8563 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8564 ecItem_1407 hEC_1407 8564 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8565 ecItem_1408 hEC_1408 8565 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8566 ecItem_1409 hEC_1409 8566 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8567 ecItem_1410 hEC_1410 8567 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8568 ecItem_1411 hEC_1411 8568 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8569 ecItem_1412 hEC_1412 8569 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8570 ecItem_1413 hEC_1413 8570 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8571 ecItem_1414 hEC_1414 8571 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8572 ecItem_1415 hEC_1415 8572 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8573 ecItem_1416 hEC_1416 8573 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8574 ecItem_1417 hEC_1417 8574 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8575 ecItem_1418 hEC_1418 8575 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8576 ecItem_1419 hEC_1419 8576 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8577 ecItem_1420 hEC_1420 8577 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8578 ecItem_1421 hEC_1421 8578 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8579 ecItem_1422 hEC_1422 8579 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8580 ecItem_1423 hEC_1423 8580 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8581 ecItem_1424 hEC_1424 8581 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8582 ecItem_1425 hEC_1425 8582 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8583 ecItem_1426 hEC_1426 8583 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8584 ecItem_1427 hEC_1427 8584 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8585 ecItem_1428 hEC_1428 8585 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8586 ecItem_1429 hEC_1429 8586 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8587 ecItem_1430 hEC_1430 8587 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8588 ecItem_1431 hEC_1431 8588 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8589 ecItem_1432 hEC_1432 8589 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8590 ecItem_1433 hEC_1433 8590 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8591 ecItem_1434 hEC_1434 8591 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8592 ecItem_1435 hEC_1435 8592 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8593 ecItem_1436 hEC_1436 8593 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8594 ecItem_1437 hEC_1437 8594 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8595 ecItem_1438 hEC_1438 8595 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8596 ecItem_1439 hEC_1439 8596 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8597 ecItem_1440 hEC_1440 8597 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8598 ecItem_1441 hEC_1441 8598 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8599 ecItem_1442 hEC_1442 8599 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8600 ecItem_1443 hEC_1443 8600 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8601 ecItem_1444 hEC_1444 8601 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8602 ecItem_1445 hEC_1445 8602 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8603 ecItem_1446 hEC_1446 8603 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8604 ecItem_1447 hEC_1447 8604 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8605 ecItem_1448 hEC_1448 8605 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8606 ecItem_1449 hEC_1449 8606 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
