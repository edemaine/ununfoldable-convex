module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1200 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 15, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19], [3, 11, 13, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (581844851081214420731155210144294) (159676367478150892620411255411629)⟩)]

private theorem hEC_1200 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8357 ecItem_1200 = true := by
  decide +kernel

@[expose] def ecItem_1201 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 31, 36, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35], [4, 27, 29, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (581844851081214420731155210144294) (159676367478150892620411255411629)⟩)]

private theorem hEC_1201 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8358 ecItem_1201 = true := by
  decide +kernel

@[expose] def ecItem_1202 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 47, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 52], [5, 43, 45, 47, 48, 53, 54, 55], false, true, false, none, .direct (442089675928055120725335852751320) (121338370520273317513258675438619)⟩)]

private theorem hEC_1202 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8359 ecItem_1202 = true := by
  decide +kernel

@[expose] def ecItem_1203 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 15, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 20], [3, 11, 13, 15, 16, 21, 22, 23], false, true, false, none, .direct (442089675928055120725335852751320) (121338370520273317513258675438619)⟩)]

private theorem hEC_1203 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8360 ecItem_1203 = true := by
  decide +kernel

@[expose] def ecItem_1204 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 31, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 36], [4, 27, 29, 31, 32, 37, 38, 39], false, true, false, none, .direct (442089675928055120725335852751320) (121338370520273317513258675438619)⟩)]

private theorem hEC_1204 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8361 ecItem_1204 = true := by
  decide +kernel

@[expose] def ecItem_1205 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 47, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 54], [5, 43, 45, 47, 48, 52, 53, 55], false, true, false, none, .direct (454774369012902593326261629784636) (124872483132944499868956337288337)⟩)]

private theorem hEC_1205 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8362 ecItem_1205 = true := by
  decide +kernel

@[expose] def ecItem_1206 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 15, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 22], [3, 11, 13, 15, 16, 20, 21, 23], false, true, false, none, .direct (454774369012902593326261629784636) (124872483132944499868956337288337)⟩)]

private theorem hEC_1206 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8363 ecItem_1206 = true := by
  decide +kernel

@[expose] def ecItem_1207 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 31, 36], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 38], [4, 27, 29, 31, 32, 36, 37, 39], false, true, false, none, .direct (454774369012902593326261629784636) (124872483132944499868956337288337)⟩)]

private theorem hEC_1207 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8364 ecItem_1207 = true := by
  decide +kernel

@[expose] def ecItem_1208 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [42], [3, 4, 8, 41, 49, 52], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 53, 54, 55], false, true, false, none, .direct (1953585398185412173372201890227385) (0)⟩)]

private theorem hEC_1208 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8365 ecItem_1208 = true := by
  decide +kernel

@[expose] def ecItem_1209 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [10], [4, 5, 6, 9, 17, 20], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 21, 22, 23], false, true, false, none, .direct (1953585398185412173372201890227385) (0)⟩)]

private theorem hEC_1209 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8366 ecItem_1209 = true := by
  decide +kernel

@[expose] def ecItem_1210 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [26], [3, 5, 7, 25, 33, 36], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 37, 38, 39], false, true, false, none, .direct (1953585398185412173372201890227385) (0)⟩)]

private theorem hEC_1210 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8367 ecItem_1210 = true := by
  decide +kernel

@[expose] def ecItem_1211 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [19, 20], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 22], [3, 13, 16, 19, 20, 23, 24], false, true, false, none, .direct (523277328783797228137813698551123) (0)⟩)]

private theorem hEC_1211 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8368 ecItem_1211 = true := by
  decide +kernel

@[expose] def ecItem_1212 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [51, 52], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50, 54], [5, 45, 48, 51, 52, 55, 56], false, true, false, none, .direct (523277328783797228137813698551123) (0)⟩)]

private theorem hEC_1212 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8369 ecItem_1212 = true := by
  decide +kernel

@[expose] def ecItem_1213 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 1, ⟨26, 29, [28], [4, 7], [25, 26, 27, 28, 30, 31, 32], false, true, false, none, .direct (811715785439026164252485515010388695) (0)⟩)]

private theorem hEC_1213 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8370 ecItem_1213 = true := by
  decide +kernel

@[expose] def ecItem_1214 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨42, 45, [44], [5, 8], [41, 42, 43, 44, 46, 47, 48], false, true, false, none, .direct (811715785439026164252485515010388695) (0)⟩)]

private theorem hEC_1214 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8371 ecItem_1214 = true := by
  decide +kernel

@[expose] def ecItem_1215 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨10, 13, [12], [3, 6], [9, 10, 11, 12, 14, 15, 16], false, true, false, none, .direct (811715785439026164252485515010388695) (0)⟩)]

private theorem hEC_1215 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8372 ecItem_1215 = true := by
  decide +kernel

@[expose] def ecItem_1216 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 19, 20], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 22], [3, 12, 13, 16, 19, 20, 23, 24], false, true, false, none, .direct (502059101544291115231429863092082) (71728269023391326183636800007183)⟩)]

private theorem hEC_1216 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8373 ecItem_1216 = true := by
  decide +kernel

@[expose] def ecItem_1217 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 51, 52], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 54], [5, 44, 45, 48, 51, 52, 55, 56], false, true, false, none, .direct (502059101544291115231429863092082) (71728269023391326183636800007183)⟩)]

private theorem hEC_1217 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8374 ecItem_1217 = true := by
  decide +kernel

@[expose] def ecItem_1218 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 19, 20, 22], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18], [3, 12, 13, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (626945574164377627905433160470350) (89540044075103618844833373652618)⟩)]

private theorem hEC_1218 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8375 ecItem_1218 = true := by
  decide +kernel

@[expose] def ecItem_1219 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 51, 52, 54], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50], [5, 44, 45, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (626945574164377627905433160470350) (89540044075103618844833373652618)⟩)]

private theorem hEC_1219 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8376 ecItem_1219 = true := by
  decide +kernel

@[expose] def ecItem_1220 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18], [3, 12, 13, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (742276320099921015508225086498724) (106063845585495409249078310398483)⟩)]

private theorem hEC_1220 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8377 ecItem_1220 = true := by
  decide +kernel

@[expose] def ecItem_1221 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 46, 49, 50], [5, 44, 45, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (742276320099921015508225086498724) (106063845585495409249078310398483)⟩)]

private theorem hEC_1221 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8378 ecItem_1221 = true := by
  decide +kernel

@[expose] def ecItem_1222 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18], [3, 13, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (666278074380284098726692860503007) (95193082788878275051004504556660)⟩)]

private theorem hEC_1222 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8379 ecItem_1222 = true := by
  decide +kernel

@[expose] def ecItem_1223 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50], [5, 45, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (666278074380284098726692860503007) (95193082788878275051004504556660)⟩)]

private theorem hEC_1223 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8380 ecItem_1223 = true := by
  decide +kernel

@[expose] def ecItem_1224 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 13, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (813215094315954489643577864306581) (116197826423882301415108801806380)⟩)]

private theorem hEC_1224 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8381 ecItem_1224 = true := by
  decide +kernel

@[expose] def ecItem_1225 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 45, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (813215094315954489643577864306581) (116197826423882301415108801806380)⟩)]

private theorem hEC_1225 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8382 ecItem_1225 = true := by
  decide +kernel

@[expose] def ecItem_1226 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 19, 20, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18], [3, 11, 12, 13, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (773882694026759378388159648246236) (110544788911401534978862165188031)⟩)]

private theorem hEC_1226 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8383 ecItem_1226 = true := by
  decide +kernel

@[expose] def ecItem_1227 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 51, 52, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50], [5, 43, 44, 45, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (773882694026759378388159648246236) (110544788911401534978862165188031)⟩)]

private theorem hEC_1227 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8384 ecItem_1227 = true := by
  decide +kernel

@[expose] def ecItem_1228 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18], [3, 11, 12, 13, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (889213156361929930643659999588375) (127068587018309409255984448418089)⟩)]

private theorem hEC_1228 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8385 ecItem_1228 = true := by
  decide +kernel

@[expose] def ecItem_1229 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 47, 51, 52, 54], [3, 4, 8, 41, 42, 46, 49, 50], [5, 43, 44, 45, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (889213156361929930643659999588375) (127068587018309409255984448418089)⟩)]

private theorem hEC_1229 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8386 ecItem_1229 = true := by
  decide +kernel

@[expose] def ecItem_1230 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 17, 18], [3, 13, 14, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (764371309770167025169710446626359) (109237877680623604474723879001030)⟩)]

private theorem hEC_1230 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8387 ecItem_1230 = true := by
  decide +kernel

@[expose] def ecItem_1231 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 49, 50], [5, 45, 46, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (764371309770167025169710446626359) (109237877680623604474723879001030)⟩)]

private theorem hEC_1231 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8388 ecItem_1231 = true := by
  decide +kernel

@[expose] def ecItem_1232 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 19, 20, 22], [4, 5, 6, 9, 10, 11, 15, 17, 18], [3, 12, 13, 14, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (725038876436570951565856378516833) (103584839771686233719416175551632)⟩)]

private theorem hEC_1232 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8389 ecItem_1232 = true := by
  decide +kernel

@[expose] def ecItem_1233 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 51, 52, 54], [3, 4, 8, 41, 42, 43, 47, 49, 50], [5, 44, 45, 46, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (725038876436570951565856378516833) (103584839771686233719416175551632)⟩)]

private theorem hEC_1233 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8390 ecItem_1233 = true := by
  decide +kernel

@[expose] def ecItem_1234 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 17, 18], [3, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (840369432532750378472906914528542) (120108639001647493686159032025012)⟩)]

private theorem hEC_1234 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8391 ecItem_1234 = true := by
  decide +kernel

@[expose] def ecItem_1235 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 49, 50], [5, 44, 45, 46, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (840369432532750378472906914528542) (120108639001647493686159032025012)⟩)]

private theorem hEC_1235 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8392 ecItem_1235 = true := by
  decide +kernel

@[expose] def ecItem_1236 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18], [3, 11, 13, 14, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (911308091362552129788289413602309) (130242618456344919696970710267130)⟩)]

private theorem hEC_1236 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8393 ecItem_1236 = true := by
  decide +kernel

@[expose] def ecItem_1237 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50], [5, 43, 45, 46, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (911308091362552129788289413602309) (130242618456344919696970710267130)⟩)]

private theorem hEC_1237 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8394 ecItem_1237 = true := by
  decide +kernel

@[expose] def ecItem_1238 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [20], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 228883634149377304857250992488448), (11, 8898565508679564090773917866655744), (13, 9240753709798476220283776604831744), (15, 12238436086319680896908383574032384), (16, 11297259385020952048452471070130176), (17, 12712124375448082712442430132584448), (18, 16507590775836611203127895425810432), (19, 10596772965524389983483268551409664), (21, 10425536834358539857279409604001792), (23, 16682328924637125092863117646364672), (24, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1238 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8395 ecItem_1238 = true := by
  decide +kernel

@[expose] def ecItem_1239 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [36], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 228883634149377304857250992488448), (27, 8898565508679564090773917866655744), (29, 9240753709798476220283776604831744), (31, 12238436086319680896908383574032384), (32, 11297259385020952048452471070130176), (33, 12712124375448082712442430132584448), (34, 16507590775836611203127895425810432), (35, 10596772965524389983483268551409664), (37, 10425536834358539857279409604001792), (39, 16682328924637125092863117646364672), (40, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1239 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8396 ecItem_1239 = true := by
  decide +kernel

@[expose] def ecItem_1240 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [52], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 228883634149377304857250992488448), (43, 8898565508679564090773917866655744), (45, 9240753709798476220283776604831744), (47, 12238436086319680896908383574032384), (48, 11297259385020952048452471070130176), (49, 12712124375448082712442430132584448), (50, 16507590775836611203127895425810432), (51, 10596772965524389983483268551409664), (53, 10425536834358539857279409604001792), (55, 16682328924637125092863117646364672), (56, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1240 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8397 ecItem_1240 = true := by
  decide +kernel

@[expose] def ecItem_1241 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [56], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1241 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8398 ecItem_1241 = true := by
  decide +kernel

@[expose] def ecItem_1242 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [24], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1242 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8399 ecItem_1242 = true := by
  decide +kernel

@[expose] def ecItem_1243 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [40], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1243 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8400 ecItem_1243 = true := by
  decide +kernel

@[expose] def ecItem_1244 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 20], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19, 22], [3, 12, 13, 15, 16, 20, 21, 23], false, true, false, none, .direct (384481952142231850525734700033709) (105585634076166895863454746174970)⟩)]

private theorem hEC_1244 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8401 ecItem_1244 = true := by
  decide +kernel

@[expose] def ecItem_1245 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 36], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35, 38], [4, 28, 29, 31, 32, 36, 37, 39], false, true, false, none, .direct (384481952142231850525734700033709) (105585634076166895863454746174970)⟩)]

private theorem hEC_1245 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8402 ecItem_1245 = true := by
  decide +kernel

@[expose] def ecItem_1246 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 52], [3, 4, 8, 41, 42, 43, 46, 49, 50, 51, 54], [5, 44, 45, 47, 48, 52, 53, 55], false, true, false, none, .direct (384481952142231850525734700033709) (105585634076166895863454746174970)⟩)]

private theorem hEC_1246 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8403 ecItem_1246 = true := by
  decide +kernel

@[expose] def ecItem_1247 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 20], [4, 5, 6, 9, 10, 14, 17, 18, 19, 22], [3, 11, 12, 13, 15, 16, 20, 21, 23], false, true, false, none, .direct (528460616795116612368498851304062) (145122430945642758028557698624441)⟩)]

private theorem hEC_1247 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8404 ecItem_1247 = true := by
  decide +kernel

@[expose] def ecItem_1248 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 36], [3, 5, 7, 25, 26, 30, 33, 34, 35, 38], [4, 27, 28, 29, 31, 32, 36, 37, 39], false, true, false, none, .direct (528460616795116612368498851304062) (145122430945642758028557698624441)⟩)]

private theorem hEC_1248 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8405 ecItem_1248 = true := by
  decide +kernel

@[expose] def ecItem_1249 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 52], [3, 4, 8, 41, 42, 46, 49, 50, 51, 54], [5, 43, 44, 45, 47, 48, 52, 53, 55], false, true, false, none, .direct (528460616795116612368498851304062) (145122430945642758028557698624441)⟩)]

private theorem hEC_1249 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8406 ecItem_1249 = true := by
  decide +kernel

theorem hEdgeClauseChunk_24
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
    ∀ j, 8357 ≤ j → j < 8407 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8357 + (j - 8357) := by omega
  have hlt : j - 8357 < 50 := by omega
  rw [hsub]
  exact match j - 8357, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8357 ecItem_1200 hEC_1200 8357 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8358 ecItem_1201 hEC_1201 8358 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8359 ecItem_1202 hEC_1202 8359 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8360 ecItem_1203 hEC_1203 8360 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8361 ecItem_1204 hEC_1204 8361 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8362 ecItem_1205 hEC_1205 8362 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8363 ecItem_1206 hEC_1206 8363 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8364 ecItem_1207 hEC_1207 8364 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8365 ecItem_1208 hEC_1208 8365 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8366 ecItem_1209 hEC_1209 8366 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8367 ecItem_1210 hEC_1210 8367 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8368 ecItem_1211 hEC_1211 8368 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8369 ecItem_1212 hEC_1212 8369 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8370 ecItem_1213 hEC_1213 8370 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8371 ecItem_1214 hEC_1214 8371 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8372 ecItem_1215 hEC_1215 8372 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8373 ecItem_1216 hEC_1216 8373 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8374 ecItem_1217 hEC_1217 8374 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8375 ecItem_1218 hEC_1218 8375 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8376 ecItem_1219 hEC_1219 8376 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8377 ecItem_1220 hEC_1220 8377 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8378 ecItem_1221 hEC_1221 8378 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8379 ecItem_1222 hEC_1222 8379 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8380 ecItem_1223 hEC_1223 8380 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8381 ecItem_1224 hEC_1224 8381 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8382 ecItem_1225 hEC_1225 8382 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8383 ecItem_1226 hEC_1226 8383 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8384 ecItem_1227 hEC_1227 8384 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8385 ecItem_1228 hEC_1228 8385 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8386 ecItem_1229 hEC_1229 8386 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8387 ecItem_1230 hEC_1230 8387 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8388 ecItem_1231 hEC_1231 8388 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8389 ecItem_1232 hEC_1232 8389 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8390 ecItem_1233 hEC_1233 8390 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8391 ecItem_1234 hEC_1234 8391 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8392 ecItem_1235 hEC_1235 8392 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8393 ecItem_1236 hEC_1236 8393 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8394 ecItem_1237 hEC_1237 8394 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8395 ecItem_1238 hEC_1238 8395 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8396 ecItem_1239 hEC_1239 8396 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8397 ecItem_1240 hEC_1240 8397 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8398 ecItem_1241 hEC_1241 8398 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8399 ecItem_1242 hEC_1242 8399 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8400 ecItem_1243 hEC_1243 8400 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8401 ecItem_1244 hEC_1244 8401 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8402 ecItem_1245 hEC_1245 8402 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8403 ecItem_1246 hEC_1246 8403 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8404 ecItem_1247 hEC_1247 8404 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8405 ecItem_1248 hEC_1248 8405 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8406 ecItem_1249 hEC_1249 8406 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
