module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_350 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(191, 2, ⟨39, 38, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (135189550638507715038982616001656886085) (1041620648227540052657471301956193450)⟩)]

private theorem hEC_350 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11829 ecItem_350 = true := by
  decide +kernel

@[expose] def ecItem_351 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [15], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_351 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11830 ecItem_351 = true := by
  decide +kernel

@[expose] def ecItem_352 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [31], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_352 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11831 ecItem_352 = true := by
  decide +kernel

@[expose] def ecItem_353 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [30], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_353 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11832 ecItem_353 = true := by
  decide +kernel

@[expose] def ecItem_354 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [46], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_354 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11833 ecItem_354 = true := by
  decide +kernel

@[expose] def ecItem_355 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_355 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11834 ecItem_355 = true := by
  decide +kernel

@[expose] def ecItem_356 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [51], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 6356983806437683169537987000139776), (43, 113555237684906877865217476565925888), (45, 115483320975738421240105314849652736), (47, 179619759947721936596550851846209536), (48, 164771922920514625958668442148012032), (49, 213320522864112598627671000932679680), (50, 283118568098993441084987705693044736), (51, 172258886437063683393561130583457792), (53, 179044573994267210747487595924553728), (55, 281987288294997845843681496254119936), (56, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_356 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11835 ecItem_356 = true := by
  decide +kernel

@[expose] def ecItem_357 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [19], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 6356983806437683169537987000139776), (11, 113555237684906877865217476565925888), (13, 115483320975738421240105314849652736), (15, 179619759947721936596550851846209536), (16, 164771922920514625958668442148012032), (17, 213320522864112598627671000932679680), (18, 283118568098993441084987705693044736), (19, 172258886437063683393561130583457792), (21, 179044573994267210747487595924553728), (23, 281987288294997845843681496254119936), (24, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_357 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11836 ecItem_357 = true := by
  decide +kernel

@[expose] def ecItem_358 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [35], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 6356983806437683169537987000139776), (27, 113555237684906877865217476565925888), (29, 115483320975738421240105314849652736), (31, 179619759947721936596550851846209536), (32, 164771922920514625958668442148012032), (33, 213320522864112598627671000932679680), (34, 283118568098993441084987705693044736), (35, 172258886437063683393561130583457792), (37, 179044573994267210747487595924553728), (39, 281987288294997845843681496254119936), (40, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_358 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11837 ecItem_358 = true := by
  decide +kernel

@[expose] def ecItem_359 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1704052233927394182752754818933202012) (0)⟩)]

private theorem hEC_359 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11838 ecItem_359 = true := by
  decide +kernel

@[expose] def ecItem_360 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 10, ⟨7, 1, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1704052233927394182752754818933202012) (0)⟩)]

private theorem hEC_360 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11839 ecItem_360 = true := by
  decide +kernel

@[expose] def ecItem_361 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 10, ⟨8, 2, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1704052233927394182752754818933202012) (0)⟩)]

private theorem hEC_361 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11840 ecItem_361 = true := by
  decide +kernel

@[expose] def ecItem_362 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 1, ⟨10, 13, [14], [3, 6], [9, 10, 11, 12, 14, 15, 16], false, true, false, none, .direct (816192288320119228313828505624020095) (0)⟩)]

private theorem hEC_362 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11841 ecItem_362 = true := by
  decide +kernel

@[expose] def ecItem_363 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨26, 29, [30], [4, 7], [25, 26, 27, 28, 30, 31, 32], false, true, false, none, .direct (816192288320119228313828505624020095) (0)⟩)]

private theorem hEC_363 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11842 ecItem_363 = true := by
  decide +kernel

@[expose] def ecItem_364 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 1, ⟨42, 45, [46], [5, 8], [41, 42, 43, 44, 46, 47, 48], false, true, false, none, .direct (816192288320119228313828505624020095) (0)⟩)]

private theorem hEC_364 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11843 ecItem_364 = true := by
  decide +kernel

@[expose] def ecItem_365 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(100, 2, ⟨13, 12, [10], [3, 6], [9, 10, 11, 13, 14, 15, 16], false, true, false, none, .direct (30737915277096870613116370603960687213) (0)⟩)]

private theorem hEC_365 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11844 ecItem_365 = true := by
  decide +kernel

@[expose] def ecItem_366 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(158, 2, ⟨29, 28, [26], [4, 7], [25, 26, 27, 29, 30, 31, 32], false, true, false, none, .direct (30737915277096870613116370603960687213) (0)⟩)]

private theorem hEC_366 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11845 ecItem_366 = true := by
  decide +kernel

@[expose] def ecItem_367 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(216, 2, ⟨45, 44, [42], [5, 8], [41, 42, 43, 45, 46, 47, 48], false, true, false, none, .direct (30737915277096870613116370603960687213) (0)⟩)]

private theorem hEC_367 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11846 ecItem_367 = true := by
  decide +kernel

@[expose] def ecItem_368 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(113, 4, ⟨17, 23, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], false, true, false, none, .direct (144391911458110724833084843005249639072) (85318621263238921220664904283144637529)⟩)]

private theorem hEC_368 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11847 ecItem_368 = true := by
  decide +kernel

@[expose] def ecItem_369 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨33, 39, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, none, .direct (144391911458110724833084843005249639072) (85318621263238921220664904283144637529)⟩)]

private theorem hEC_369 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11848 ecItem_369 = true := by
  decide +kernel

@[expose] def ecItem_370 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 3, ⟨24, 18, [3], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_370 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11849 ecItem_370 = true := by
  decide +kernel

@[expose] def ecItem_371 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 3, ⟨40, 34, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_371 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11850 ecItem_371 = true := by
  decide +kernel

@[expose] def ecItem_372 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(250, 3, ⟨56, 50, [5], [3], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_372 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11851 ecItem_372 = true := by
  decide +kernel

@[expose] def ecItem_373 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(143, 3, ⟨26, 7, [25], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (58597129230601360885584469049170927323) (759046839586669856827505243508199287)⟩)]

private theorem hEC_373 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11852 ecItem_373 = true := by
  decide +kernel

@[expose] def ecItem_374 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(202, 3, ⟨42, 8, [41], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (58597129230601360885584469049170927323) (759046839586669856827505243508199287)⟩)]

private theorem hEC_374 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11853 ecItem_374 = true := by
  decide +kernel

@[expose] def ecItem_375 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(86, 3, ⟨10, 6, [9], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (58597129230601360885584469049170927323) (759046839586669856827505243508199287)⟩)]

private theorem hEC_375 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11854 ecItem_375 = true := by
  decide +kernel

@[expose] def ecItem_376 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 1, ⟨34, 40, [36], [4, 7], [33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (2991686531263883044435768372539268147) (0)⟩)]

private theorem hEC_376 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11855 ecItem_376 = true := by
  decide +kernel

@[expose] def ecItem_377 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(234, 1, ⟨50, 56, [52], [5, 8], [49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (2991686531263883044435768372539268147) (0)⟩)]

private theorem hEC_377 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11856 ecItem_377 = true := by
  decide +kernel

@[expose] def ecItem_378 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 1, ⟨18, 24, [20], [3, 6], [17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (2991686531263883044435768372539268147) (0)⟩)]

private theorem hEC_378 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11857 ecItem_378 = true := by
  decide +kernel

@[expose] def ecItem_379 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [28], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11951665509689880884385112154701824), (26, 19566041986179358861987165193109504), (27, 18777541771064767531555818708140032), (29, 18144816178054134438041463853940736), (31, 18006812783153161356549153334755328), (32, 17475434146328519563002921193832448), (33, 30329288308111280970687427083501568), (34, 31163709024556714398889475160670208), (35, 22826081476303624516479207096713216), (37, 23670083393574228662487439158280192), (39, 32894916535178839473737557860155392), (40, 31848578758155788675250679925702656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_379 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11858 ecItem_379 = true := by
  decide +kernel

@[expose] def ecItem_380 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [44], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11951665509689880884385112154701824), (42, 19566041986179358861987165193109504), (43, 18777541771064767531555818708140032), (45, 18144816178054134438041463853940736), (47, 18006812783153161356549153334755328), (48, 17475434146328519563002921193832448), (49, 30329288308111280970687427083501568), (50, 31163709024556714398889475160670208), (51, 22826081476303624516479207096713216), (53, 23670083393574228662487439158280192), (55, 32894916535178839473737557860155392), (56, 31848578758155788675250679925702656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_380 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11859 ecItem_380 = true := by
  decide +kernel

@[expose] def ecItem_381 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [12], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11951665509689880884385112154701824), (10, 19566041986179358861987165193109504), (11, 18777541771064767531555818708140032), (13, 18144816178054134438041463853940736), (15, 18006812783153161356549153334755328), (16, 17475434146328519563002921193832448), (17, 30329288308111280970687427083501568), (18, 31163709024556714398889475160670208), (19, 22826081476303624516479207096713216), (21, 23670083393574228662487439158280192), (23, 32894916535178839473737557860155392), (24, 31848578758155788675250679925702656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_381 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11860 ecItem_381 = true := by
  decide +kernel

@[expose] def ecItem_382 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [41], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 19248798239176044655226147575955456), (41, 179151738531250384345230871390846976), (43, 127966952683462929887726545569579008), (45, 129356670134020376304405396039139328), (47, 190671458026256676498879453203529728), (48, 176038066983735555480233261580419072), (49, 241105753952581204929842075697938432), (50, 310811372221464522805381475420078080), (51, 192134890445601817850927657573679104), (53, 199420002687479420088683042864889856), (55, 309626417815348151935637604446240768), (56, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_382 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11861 ecItem_382 = true := by
  decide +kernel

@[expose] def ecItem_383 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [9], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 19248798239176044655226147575955456), (9, 179151738531250384345230871390846976), (11, 127966952683462929887726545569579008), (13, 129356670134020376304405396039139328), (15, 190671458026256676498879453203529728), (16, 176038066983735555480233261580419072), (17, 241105753952581204929842075697938432), (18, 310811372221464522805381475420078080), (19, 192134890445601817850927657573679104), (21, 199420002687479420088683042864889856), (23, 309626417815348151935637604446240768), (24, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_383 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11862 ecItem_383 = true := by
  decide +kernel

@[expose] def ecItem_384 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [25], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 19248798239176044655226147575955456), (25, 179151738531250384345230871390846976), (27, 127966952683462929887726545569579008), (29, 129356670134020376304405396039139328), (31, 190671458026256676498879453203529728), (32, 176038066983735555480233261580419072), (33, 241105753952581204929842075697938432), (34, 310811372221464522805381475420078080), (35, 192134890445601817850927657573679104), (37, 199420002687479420088683042864889856), (39, 309626417815348151935637604446240768), (40, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_384 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11863 ecItem_384 = true := by
  decide +kernel

@[expose] def ecItem_385 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 10, ⟨8, 2, [52], [5, 41, 42], [8, 43, 44, 45, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3550264650455288862886368645648817) (0)⟩)]

private theorem hEC_385 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11864 ecItem_385 = true := by
  decide +kernel

@[expose] def ecItem_386 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [20], [3, 9, 10], [6, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3550264650455288862886368645648817) (0)⟩)]

private theorem hEC_386 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11865 ecItem_386 = true := by
  decide +kernel

@[expose] def ecItem_387 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 1, ⟨14, 15, [16], [3, 9, 10], [14, 16], false, true, false, none, .direct (320570224140244095295916867666386631) (335666188605889849551616710217)⟩)]

private theorem hEC_387 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11866 ecItem_387 = true := by
  decide +kernel

@[expose] def ecItem_388 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(218, 1, ⟨46, 47, [48], [5, 41, 42], [46, 48], false, true, false, none, .direct (320570224140244095295916867666386631) (335666188605889849551616710217)⟩)]

private theorem hEC_388 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11867 ecItem_388 = true := by
  decide +kernel

@[expose] def ecItem_389 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(113, 4, ⟨17, 23, [3, 4], [5, 6], [3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, true, some ⟨[3, 18, 22], [(3, 3936956671539175185744331351986798592), (18, 13648111924003537621640454334551425024), (22, 14196621287963513410826407030422503424)]⟩, .direct (70331557098265637306949488952548533372) (235441503453299066164098337392068280518)⟩)]

private theorem hEC_389 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11868 ecItem_389 = true := by
  decide +kernel

@[expose] def ecItem_390 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨33, 39, [4, 5], [3, 7], [4, 5, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, some ⟨[4, 34, 38], [(4, 3936188498060190485490598603363713024), (34, 13658467677860628765325132793236160512), (38, 14206977222448801481148684482356707328)]⟩, .direct (70228501175922960564073177327840937296) (235595125416605871112792193076125313280)⟩)]

private theorem hEC_390 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11869 ecItem_390 = true := by
  decide +kernel

@[expose] def ecItem_391 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 3, ⟨24, 18, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_391 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11870 ecItem_391 = true := by
  decide +kernel

@[expose] def ecItem_392 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 3, ⟨40, 34, [5], [3], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_392 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11871 ecItem_392 = true := by
  decide +kernel

@[expose] def ecItem_393 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(250, 3, ⟨56, 50, [3], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_393 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11872 ecItem_393 = true := by
  decide +kernel

@[expose] def ecItem_394 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 1, ⟨34, 40, [37], [4, 7, 33], [34, 35, 36, 37, 38, 39], false, true, false, none, .direct (68655368795189972665983634135836936) (0)⟩)]

private theorem hEC_394 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11873 ecItem_394 = true := by
  decide +kernel

@[expose] def ecItem_395 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(234, 1, ⟨50, 56, [53], [5, 8, 49], [50, 51, 52, 53, 54, 55], false, true, false, none, .direct (68655368795189972665983634135836936) (0)⟩)]

private theorem hEC_395 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11874 ecItem_395 = true := by
  decide +kernel

@[expose] def ecItem_396 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 1, ⟨18, 24, [21], [3, 6, 17], [18, 19, 20, 21, 22, 23], false, true, false, none, .direct (68655368795189972665983634135836936) (0)⟩)]

private theorem hEC_396 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11875 ecItem_396 = true := by
  decide +kernel

@[expose] def ecItem_397 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1270086032369677599783932221172728713) (185688165303197823839750160840842461)⟩)]

private theorem hEC_397 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11876 ecItem_397 = true := by
  decide +kernel

@[expose] def ecItem_398 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1270086032369677599783932221172728713) (185688165303197823839750160840842461)⟩)]

private theorem hEC_398 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11877 ecItem_398 = true := by
  decide +kernel

@[expose] def ecItem_399 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1270086032369677599783932221172728713) (185688165303197823839750160840842461)⟩)]

private theorem hEC_399 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11878 ecItem_399 = true := by
  decide +kernel

theorem hEdgeClauseChunk_7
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
    ∀ j, 11829 ≤ j → j < 11879 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11829 + (j - 11829) := by omega
  have hlt : j - 11829 < 50 := by omega
  rw [hsub]
  exact match j - 11829, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11829 ecItem_350 hEC_350 11829 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11830 ecItem_351 hEC_351 11830 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11831 ecItem_352 hEC_352 11831 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11832 ecItem_353 hEC_353 11832 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11833 ecItem_354 hEC_354 11833 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11834 ecItem_355 hEC_355 11834 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11835 ecItem_356 hEC_356 11835 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11836 ecItem_357 hEC_357 11836 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11837 ecItem_358 hEC_358 11837 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11838 ecItem_359 hEC_359 11838 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11839 ecItem_360 hEC_360 11839 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11840 ecItem_361 hEC_361 11840 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11841 ecItem_362 hEC_362 11841 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11842 ecItem_363 hEC_363 11842 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11843 ecItem_364 hEC_364 11843 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11844 ecItem_365 hEC_365 11844 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11845 ecItem_366 hEC_366 11845 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11846 ecItem_367 hEC_367 11846 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11847 ecItem_368 hEC_368 11847 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11848 ecItem_369 hEC_369 11848 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11849 ecItem_370 hEC_370 11849 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11850 ecItem_371 hEC_371 11850 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11851 ecItem_372 hEC_372 11851 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11852 ecItem_373 hEC_373 11852 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11853 ecItem_374 hEC_374 11853 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11854 ecItem_375 hEC_375 11854 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11855 ecItem_376 hEC_376 11855 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11856 ecItem_377 hEC_377 11856 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11857 ecItem_378 hEC_378 11857 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11858 ecItem_379 hEC_379 11858 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11859 ecItem_380 hEC_380 11859 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11860 ecItem_381 hEC_381 11860 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11861 ecItem_382 hEC_382 11861 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11862 ecItem_383 hEC_383 11862 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11863 ecItem_384 hEC_384 11863 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11864 ecItem_385 hEC_385 11864 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11865 ecItem_386 hEC_386 11865 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11866 ecItem_387 hEC_387 11866 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11867 ecItem_388 hEC_388 11867 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11868 ecItem_389 hEC_389 11868 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11869 ecItem_390 hEC_390 11869 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11870 ecItem_391 hEC_391 11870 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11871 ecItem_392 hEC_392 11871 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11872 ecItem_393 hEC_393 11872 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11873 ecItem_394 hEC_394 11873 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11874 ecItem_395 hEC_395 11874 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11875 ecItem_396 hEC_396 11875 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11876 ecItem_397 hEC_397 11876 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11877 ecItem_398 hEC_398 11877 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11878 ecItem_399 hEC_399 11878 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
