module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_450 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_450 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7607 ecItem_450 = true := by
  decide +kernel

@[expose] def ecItem_451 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [30], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_451 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7608 ecItem_451 = true := by
  decide +kernel

@[expose] def ecItem_452 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [46], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_452 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7609 ecItem_452 = true := by
  decide +kernel

@[expose] def ecItem_453 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [23], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 253324836836871689124400943071232), (10, 13056413733199598534189059946840064), (11, 9113615870087281410862120043544576), (13, 9308964729981349454052803947266048), (15, 12396373672263022930471542948102144), (16, 11093280137255596464231768129536000), (17, 13136611327196097844391484174893056), (18, 15925352345827179659044175386509312), (19, 10903609024341545473309108363853824), (21, 10620724152617842045361619914981376), (23, 16587367881515020931918635143790592), (24, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_453 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7610 ecItem_453 = true := by
  decide +kernel

@[expose] def ecItem_454 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [39], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 253324836836871689124400943071232), (26, 13056413733199598534189059946840064), (27, 9113615870087281410862120043544576), (29, 9308964729981349454052803947266048), (31, 12396373672263022930471542948102144), (32, 11093280137255596464231768129536000), (33, 13136611327196097844391484174893056), (34, 15925352345827179659044175386509312), (35, 10903609024341545473309108363853824), (37, 10620724152617842045361619914981376), (39, 16587367881515020931918635143790592), (40, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_454 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7611 ecItem_454 = true := by
  decide +kernel

@[expose] def ecItem_455 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [55], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 253324836836871689124400943071232), (42, 13056413733199598534189059946840064), (43, 9113615870087281410862120043544576), (45, 9308964729981349454052803947266048), (47, 12396373672263022930471542948102144), (48, 11093280137255596464231768129536000), (49, 13136611327196097844391484174893056), (50, 15925352345827179659044175386509312), (51, 10903609024341545473309108363853824), (53, 10620724152617842045361619914981376), (55, 16587367881515020931918635143790592), (56, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_455 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7612 ecItem_455 = true := by
  decide +kernel

@[expose] def ecItem_456 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [55], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 377741050892141821991507927760896), (42, 376344136464524196031372275482624), (43, 333439174924105193987344510746624), (45, 340085037948514760964160136151040), (47, 412541366742554049559675004780544), (48, 386877957411491111878140176105472), (49, 312669643975340225944447443009536), (50, 414645521363730788888861130883072), (51, 344570509636342447410581279342592), (53, 339097817405278510604651029594112), (55, 396562797128130332925485740195840), (56, 386170909533073572958127089778688)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_456 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7613 ecItem_456 = true := by
  decide +kernel

@[expose] def ecItem_457 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [11], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 369471417873006574053086164156416), (9, 10129968132654493109834912570015744), (10, 13259983524380224359159123650019328), (11, 8766011068422003223696464534306816), (13, 9221147617364517182624006158680064), (15, 12435717174207198204967047338655744), (16, 11587296687171305150473783239245824), (17, 12884935467468376551678971891154944), (18, 17163293024641443564980603344388096), (19, 10515911642968741691201922799763456), (21, 11011095729013566023628467464044544), (23, 16863203792387431029076197690572800), (24, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_457 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7614 ecItem_457 = true := by
  decide +kernel

@[expose] def ecItem_458 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [43], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 369471417873006574053086164156416), (41, 10129968132654493109834912570015744), (42, 13259983524380224359159123650019328), (43, 8766011068422003223696464534306816), (45, 9221147617364517182624006158680064), (47, 12435717174207198204967047338655744), (48, 11587296687171305150473783239245824), (49, 12884935467468376551678971891154944), (50, 17163293024641443564980603344388096), (51, 10515911642968741691201922799763456), (53, 11011095729013566023628467464044544), (55, 16863203792387431029076197690572800), (56, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_458 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7615 ecItem_458 = true := by
  decide +kernel

@[expose] def ecItem_459 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(80, 5, ⟨9, 6, [14], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (417410803888842025985708697077458801) (0)⟩)]

private theorem hEC_459 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7616 ecItem_459 = true := by
  decide +kernel

@[expose] def ecItem_460 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(128, 5, ⟨25, 7, [30], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (417410803888842025985708697077458801) (0)⟩)]

private theorem hEC_460 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7617 ecItem_460 = true := by
  decide +kernel

@[expose] def ecItem_461 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 5, ⟨41, 8, [46], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (417410803888842025985708697077458801) (0)⟩)]

private theorem hEC_461 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7618 ecItem_461 = true := by
  decide +kernel

@[expose] def ecItem_462 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(84, 3, ⟨10, 6, [12], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (259290453946612693375457004392621808) (0)⟩)]

private theorem hEC_462 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7619 ecItem_462 = true := by
  decide +kernel

@[expose] def ecItem_463 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(132, 3, ⟨26, 7, [28], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (259290453946612693375457004392621808) (0)⟩)]

private theorem hEC_463 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7620 ecItem_463 = true := by
  decide +kernel

@[expose] def ecItem_464 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(181, 3, ⟨42, 8, [44], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (259290453946612693375457004392621808) (0)⟩)]

private theorem hEC_464 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7621 ecItem_464 = true := by
  decide +kernel

@[expose] def ecItem_465 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(113, 2, ⟨19, 20, [18], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (31369378197005681409812174713784110772) (0)⟩)]

private theorem hEC_465 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7622 ecItem_465 = true := by
  decide +kernel

@[expose] def ecItem_466 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(162, 2, ⟨35, 36, [34], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (31369378197005681409812174713784110772) (0)⟩)]

private theorem hEC_466 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7623 ecItem_466 = true := by
  decide +kernel

@[expose] def ecItem_467 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(209, 2, ⟨51, 52, [50], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (31369378197005681409812174713784110772) (0)⟩)]

private theorem hEC_467 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7624 ecItem_467 = true := by
  decide +kernel

@[expose] def ecItem_468 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_468 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7625 ecItem_468 = true := by
  decide +kernel

@[expose] def ecItem_469 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [30], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_469 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7626 ecItem_469 = true := by
  decide +kernel

@[expose] def ecItem_470 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_470 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7627 ecItem_470 = true := by
  decide +kernel

@[expose] def ecItem_471 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_471 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7628 ecItem_471 = true := by
  decide +kernel

@[expose] def ecItem_472 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [46], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_472 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7629 ecItem_472 = true := by
  decide +kernel

@[expose] def ecItem_473 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [14], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 24], [(6, 193542447847234983012477517692928), (9, 10286809642589579507623545291145216), (10, 12264011540246977127888950506029056), (11, 9093643045743871632836308672446464), (13, 8862019467383562393679575853826048), (15, 12713690630257130057115543384621056), (16, 11623851292038131664499402912825344), (18, 17098770569112283214112440759353344), (19, 11059145359029467422850957008961536), (21, 11232967205768738410661448163262464), (24, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_473 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7630 ecItem_473 = true := by
  decide +kernel

@[expose] def ecItem_474 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [30], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 40], [(7, 193542447847234983012477517692928), (25, 10286809642589579507623545291145216), (26, 12264011540246977127888950506029056), (27, 9093643045743871632836308672446464), (29, 8862019467383562393679575853826048), (31, 12713690630257130057115543384621056), (32, 11623851292038131664499402912825344), (34, 17098770569112283214112440759353344), (35, 11059145359029467422850957008961536), (37, 11232967205768738410661448163262464), (40, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_474 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7631 ecItem_474 = true := by
  decide +kernel

@[expose] def ecItem_475 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [46], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 56], [(8, 193542447847234983012477517692928), (41, 10286809642589579507623545291145216), (42, 12264011540246977127888950506029056), (43, 9093643045743871632836308672446464), (45, 8862019467383562393679575853826048), (47, 12713690630257130057115543384621056), (48, 11623851292038131664499402912825344), (50, 17098770569112283214112440759353344), (51, 11059145359029467422850957008961536), (53, 11232967205768738410661448163262464), (56, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_475 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7632 ecItem_475 = true := by
  decide +kernel

@[expose] def ecItem_476 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_476 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7633 ecItem_476 = true := by
  decide +kernel

@[expose] def ecItem_477 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_477 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7634 ecItem_477 = true := by
  decide +kernel

@[expose] def ecItem_478 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_478 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7635 ecItem_478 = true := by
  decide +kernel

@[expose] def ecItem_479 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 0, ⟨16, 3, [15], [9, 10, 14], [15, 16], false, true, false, none, .direct (355901681648999908572809782747294911) (97205421227943847940323742490)⟩)]

private theorem hEC_479 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7636 ecItem_479 = true := by
  decide +kernel

@[expose] def ecItem_480 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [51], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 385145840922754884725017352863744), (41, 10591865235082322786527438232879104), (42, 12412504166547370825600291336880128), (43, 9253520966618310778043598572093440), (45, 9053832027945234697126118871269376), (47, 12969974221404751074918186946134016), (48, 11851699091210472174460112572776448), (49, 13650877195732156855871724540919808), (50, 17210599907678770480173599126716416), (51, 11214109240975776001362142393532416), (53, 11353439536264823830207111324762112), (55, 15804414321920272605593726022057984), (56, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_480 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7637 ecItem_480 = true := by
  decide +kernel

@[expose] def ecItem_481 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [19], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 385145840922754884725017352863744), (9, 10591865235082322786527438232879104), (10, 12412504166547370825600291336880128), (11, 9253520966618310778043598572093440), (13, 9053832027945234697126118871269376), (15, 12969974221404751074918186946134016), (16, 11851699091210472174460112572776448), (17, 13650877195732156855871724540919808), (18, 17210599907678770480173599126716416), (19, 11214109240975776001362142393532416), (21, 11353439536264823830207111324762112), (23, 15804414321920272605593726022057984), (24, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_481 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7638 ecItem_481 = true := by
  decide +kernel

@[expose] def ecItem_482 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [35], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 385145840922754884725017352863744), (25, 10591865235082322786527438232879104), (26, 12412504166547370825600291336880128), (27, 9253520966618310778043598572093440), (29, 9053832027945234697126118871269376), (31, 12969974221404751074918186946134016), (32, 11851699091210472174460112572776448), (33, 13650877195732156855871724540919808), (34, 17210599907678770480173599126716416), (35, 11214109240975776001362142393532416), (37, 11353439536264823830207111324762112), (39, 15804414321920272605593726022057984), (40, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_482 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7639 ecItem_482 = true := by
  decide +kernel

@[expose] def ecItem_483 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [13], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(9, 389882425006763372627368419000320), (10, 390457987561429274876327432814592), (11, 322031633974317305995310133149696), (13, 324596138509178423428851584466944), (15, 401917333251851089703199051874304), (16, 379991328417146657675292958523392), (17, 324295342511944055665464535154688), (18, 397439112446181029149785257410560), (21, 334083414407594818927150585872384), (23, 396456342593467098224457305554944), (24, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_483 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7640 ecItem_483 = true := by
  decide +kernel

@[expose] def ecItem_484 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [29], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(25, 389882425006763372627368419000320), (26, 390457987561429274876327432814592), (27, 322031633974317305995310133149696), (29, 324596138509178423428851584466944), (31, 401917333251851089703199051874304), (32, 379991328417146657675292958523392), (33, 324295342511944055665464535154688), (34, 397439112446181029149785257410560), (37, 334083414407594818927150585872384), (39, 396456342593467098224457305554944), (40, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_484 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7641 ecItem_484 = true := by
  decide +kernel

@[expose] def ecItem_485 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [45], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(41, 389882425006763372627368419000320), (42, 390457987561429274876327432814592), (43, 322031633974317305995310133149696), (45, 324596138509178423428851584466944), (47, 401917333251851089703199051874304), (48, 379991328417146657675292958523392), (49, 324295342511944055665464535154688), (50, 397439112446181029149785257410560), (53, 334083414407594818927150585872384), (55, 396456342593467098224457305554944), (56, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_485 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7642 ecItem_485 = true := by
  decide +kernel

@[expose] def ecItem_486 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(131, 2, ⟨25, 31, [7], [4], [7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (16890732028678896705971232819455556468) (10965319251238994050854423301598844)⟩)]

private theorem hEC_486 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7643 ecItem_486 = true := by
  decide +kernel

@[expose] def ecItem_487 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 2, ⟨41, 47, [8], [5], [8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (16890732028678896705971232819455556468) (10965319251238994050854423301598844)⟩)]

private theorem hEC_487 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7644 ecItem_487 = true := by
  decide +kernel

@[expose] def ecItem_488 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 2, ⟨9, 15, [6], [3], [6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (16890732028678896705971232819455556468) (10965319251238994050854423301598844)⟩)]

private theorem hEC_488 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7645 ecItem_488 = true := by
  decide +kernel

@[expose] def ecItem_489 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(197, 1, ⟨47, 48, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (170812240747512690488520867166540286470) (3792874395076941483283382423540848)⟩)]

private theorem hEC_489 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7646 ecItem_489 = true := by
  decide +kernel

@[expose] def ecItem_490 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(100, 1, ⟨15, 16, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (170812240719699137250510574304797568870) (3792874195171531790830583517823580)⟩)]

private theorem hEC_490 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7647 ecItem_490 = true := by
  decide +kernel

@[expose] def ecItem_491 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [47], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_491 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7648 ecItem_491 = true := by
  decide +kernel

@[expose] def ecItem_492 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(84, 3, ⟨10, 6, [13], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (2162339975412384867772338225419344) (0)⟩)]

private theorem hEC_492 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7649 ecItem_492 = true := by
  decide +kernel

@[expose] def ecItem_493 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(132, 3, ⟨26, 7, [29], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (2162339975412384867772338225419344) (0)⟩)]

private theorem hEC_493 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7650 ecItem_493 = true := by
  decide +kernel

@[expose] def ecItem_494 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(181, 3, ⟨42, 8, [45], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (2162339975412384867772338225419344) (0)⟩)]

private theorem hEC_494 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7651 ecItem_494 = true := by
  decide +kernel

@[expose] def ecItem_495 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨45, 5, [42], [8, 41], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (9056986256378652488609929863217343465) (22673713225316984411910074428240)⟩)]

private theorem hEC_495 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7652 ecItem_495 = true := by
  decide +kernel

@[expose] def ecItem_496 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(158, 6, ⟨34, 37, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (170035455783429351420135450826527672973) (200126186505190523267917345838692291)⟩)]

private theorem hEC_496 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7653 ecItem_496 = true := by
  decide +kernel

@[expose] def ecItem_497 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 6, ⟨50, 53, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (170035455783429351420135450826527672973) (200126186505190523267917345838692291)⟩)]

private theorem hEC_497 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7654 ecItem_497 = true := by
  decide +kernel

@[expose] def ecItem_498 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 6, ⟨18, 21, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (170035455783429351420135450826527672973) (200126186505190523267917345838692291)⟩)]

private theorem hEC_498 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7655 ecItem_498 = true := by
  decide +kernel

@[expose] def ecItem_499 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(71, 1, ⟨8, 41, [44], [5, 49, 50, 52], [8, 42, 43, 44, 45, 46, 47, 48, 51, 53], false, true, false, none, .direct (3845662694287636644156848973357926) (0)⟩)]

private theorem hEC_499 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7656 ecItem_499 = true := by
  decide +kernel

theorem hEdgeClauseChunk_9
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
    ∀ j, 7607 ≤ j → j < 7657 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7607 + (j - 7607) := by omega
  have hlt : j - 7607 < 50 := by omega
  rw [hsub]
  exact match j - 7607, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7607 ecItem_450 hEC_450 7607 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7608 ecItem_451 hEC_451 7608 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7609 ecItem_452 hEC_452 7609 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7610 ecItem_453 hEC_453 7610 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7611 ecItem_454 hEC_454 7611 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7612 ecItem_455 hEC_455 7612 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7613 ecItem_456 hEC_456 7613 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7614 ecItem_457 hEC_457 7614 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7615 ecItem_458 hEC_458 7615 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7616 ecItem_459 hEC_459 7616 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7617 ecItem_460 hEC_460 7617 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7618 ecItem_461 hEC_461 7618 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7619 ecItem_462 hEC_462 7619 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7620 ecItem_463 hEC_463 7620 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7621 ecItem_464 hEC_464 7621 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7622 ecItem_465 hEC_465 7622 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7623 ecItem_466 hEC_466 7623 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7624 ecItem_467 hEC_467 7624 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7625 ecItem_468 hEC_468 7625 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7626 ecItem_469 hEC_469 7626 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7627 ecItem_470 hEC_470 7627 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7628 ecItem_471 hEC_471 7628 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7629 ecItem_472 hEC_472 7629 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7630 ecItem_473 hEC_473 7630 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7631 ecItem_474 hEC_474 7631 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7632 ecItem_475 hEC_475 7632 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7633 ecItem_476 hEC_476 7633 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7634 ecItem_477 hEC_477 7634 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7635 ecItem_478 hEC_478 7635 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7636 ecItem_479 hEC_479 7636 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7637 ecItem_480 hEC_480 7637 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7638 ecItem_481 hEC_481 7638 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7639 ecItem_482 hEC_482 7639 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7640 ecItem_483 hEC_483 7640 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7641 ecItem_484 hEC_484 7641 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7642 ecItem_485 hEC_485 7642 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7643 ecItem_486 hEC_486 7643 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7644 ecItem_487 hEC_487 7644 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7645 ecItem_488 hEC_488 7645 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7646 ecItem_489 hEC_489 7646 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7647 ecItem_490 hEC_490 7647 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7648 ecItem_491 hEC_491 7648 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7649 ecItem_492 hEC_492 7649 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7650 ecItem_493 hEC_493 7650 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7651 ecItem_494 hEC_494 7651 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7652 ecItem_495 hEC_495 7652 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7653 ecItem_496 hEC_496 7653 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7654 ecItem_497 hEC_497 7654 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7655 ecItem_498 hEC_498 7655 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7656 ecItem_499 hEC_499 7656 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
