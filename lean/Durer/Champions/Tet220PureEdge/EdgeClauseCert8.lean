module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_400 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [48], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_400 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11879 ecItem_400 = true := by
  decide +kernel

@[expose] def ecItem_401 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [16], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_401 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11880 ecItem_401 = true := by
  decide +kernel

@[expose] def ecItem_402 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [32], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_402 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11881 ecItem_402 = true := by
  decide +kernel

@[expose] def ecItem_403 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(94, 3, ⟨11, 13, [12], [3, 6, 10], [11, 12], false, true, false, none, .direct (170139911304593462362590860847655177777) (3281227234979018722512738835019794)⟩)]

private theorem hEC_403 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11882 ecItem_403 = true := by
  decide +kernel

@[expose] def ecItem_404 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(115, 3, ⟨18, 17, [24], [3, 6], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (29121468206085987565773811812443161) (0)⟩)]

private theorem hEC_404 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11883 ecItem_404 = true := by
  decide +kernel

@[expose] def ecItem_405 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨34, 33, [40], [4, 7], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (29121468206085987565773811812443161) (0)⟩)]

private theorem hEC_405 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11884 ecItem_405 = true := by
  decide +kernel

@[expose] def ecItem_406 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(230, 3, ⟨50, 49, [56], [5, 8], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (29121468206085987565773811812443161) (0)⟩)]

private theorem hEC_406 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11885 ecItem_406 = true := by
  decide +kernel

@[expose] def ecItem_407 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(181, 1, ⟨35, 37, [7], [4, 25, 33], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 36], [(7, 4144081749029354403430293280129024), (36, 180666280232892431312430263368155136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_407 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11886 ecItem_407 = true := by
  decide +kernel

@[expose] def ecItem_408 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(237, 1, ⟨51, 53, [8], [5, 41, 49], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 52], [(8, 4144081749029354403430293280129024), (52, 180666280232892431312430263368155136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_408 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11887 ecItem_408 = true := by
  decide +kernel

@[expose] def ecItem_409 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 1, ⟨19, 21, [6], [3, 9, 17], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 20], [(6, 4144081749029354403430293280129024), (20, 180666280232892431312430263368155136)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_409 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11888 ecItem_409 = true := by
  decide +kernel

@[expose] def ecItem_410 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 9, ⟨8, 49, [50], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (657320120097386635124867247351910284) (2722501169550807956148283725062864)⟩)]

private theorem hEC_410 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11889 ecItem_410 = true := by
  decide +kernel

@[expose] def ecItem_411 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 10, ⟨6, 17, [18], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (657320120097386635124867247351910284) (2722501169550807956148283725062864)⟩)]

private theorem hEC_411 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11890 ecItem_411 = true := by
  decide +kernel

@[expose] def ecItem_412 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(151, 2, ⟨27, 28, [7], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 29], [(7, 19295731206558392175772106345152512), (29, 121159600944858111314222509302218752)]⟩, .direct (41245978717194148180706683178235950336) (0)⟩)]

private theorem hEC_412 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11891 ecItem_412 = true := by
  decide +kernel

@[expose] def ecItem_413 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(209, 2, ⟨43, 44, [8], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 45], [(8, 19295731206558392175772106345152512), (45, 121159600944858111314222509302218752)]⟩, .direct (41245978717194148180706683178235950336) (0)⟩)]

private theorem hEC_413 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11892 ecItem_413 = true := by
  decide +kernel

@[expose] def ecItem_414 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(93, 2, ⟨11, 12, [6], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 13], [(6, 19295731206558392175772106345152512), (13, 121159600944858111314222509302218752)]⟩, .direct (41245978717194148180706683178235950336) (0)⟩)]

private theorem hEC_414 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11893 ecItem_414 = true := by
  decide +kernel

@[expose] def ecItem_415 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(231, 5, ⟨50, 52, [53], [5, 8, 49], [50, 51, 53, 54, 55, 56], false, true, false, none, .direct (210277818357533105531622825660903694) (0)⟩)]

private theorem hEC_415 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11894 ecItem_415 = true := by
  decide +kernel

@[expose] def ecItem_416 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 5, ⟨18, 20, [21], [3, 6, 17], [18, 19, 21, 22, 23, 24], false, true, false, none, .direct (210277818357533105531622825660903694) (0)⟩)]

private theorem hEC_416 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11895 ecItem_416 = true := by
  decide +kernel

@[expose] def ecItem_417 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 5, ⟨34, 36, [37], [4, 7, 33], [34, 35, 37, 38, 39, 40], false, true, false, none, .direct (210277818357533105531622825660903694) (0)⟩)]

private theorem hEC_417 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11896 ecItem_417 = true := by
  decide +kernel

@[expose] def ecItem_418 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3260586230160686877100184766335623426) (287560488554935861626563577678428154)⟩)]

private theorem hEC_418 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11897 ecItem_418 = true := by
  decide +kernel

@[expose] def ecItem_419 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3260586230160686877100184766335623426) (287560488554935861626563577678428154)⟩)]

private theorem hEC_419 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11898 ecItem_419 = true := by
  decide +kernel

@[expose] def ecItem_420 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3260586230160686877100184766335623426) (287560488554935861626563577678428154)⟩)]

private theorem hEC_420 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11899 ecItem_420 = true := by
  decide +kernel

@[expose] def ecItem_421 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [11], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_421 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11900 ecItem_421 = true := by
  decide +kernel

@[expose] def ecItem_422 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 6, ⟨7, 35, [27], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_422 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11901 ecItem_422 = true := by
  decide +kernel

@[expose] def ecItem_423 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 2, ⟨26, 28, [25], [4, 7], [25, 26, 27, 29, 30, 31, 32], false, true, false, none, .direct (136614236997305576456042002369710668529) (277338982026450726370976346098031310)⟩)]

private theorem hEC_423 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11902 ecItem_423 = true := by
  decide +kernel

@[expose] def ecItem_424 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 2, ⟨42, 44, [41], [5, 8], [41, 42, 43, 45, 46, 47, 48], false, true, false, none, .direct (136614236997305576456042002369710668529) (277338982026450726370976346098031310)⟩)]

private theorem hEC_424 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11903 ecItem_424 = true := by
  decide +kernel

@[expose] def ecItem_425 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨10, 12, [9], [3, 6], [9, 10, 11, 13, 14, 15, 16], false, true, false, none, .direct (136614236997305576456042002369710668529) (277338982026450726370976346098031310)⟩)]

private theorem hEC_425 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11904 ecItem_425 = true := by
  decide +kernel

@[expose] def ecItem_426 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 0, ⟨12, 6, [9], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (53034578127089811270825907978839441900) (79430180464425554560480899532766893)⟩)]

private theorem hEC_426 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11905 ecItem_426 = true := by
  decide +kernel

@[expose] def ecItem_427 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 0, ⟨16, 3, [15], [9, 10, 14], [15, 16], false, true, false, none, .direct (258464108009345078520398177085328454) (34026937875965734529805762459146)⟩)]

private theorem hEC_427 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11906 ecItem_427 = true := by
  decide +kernel

@[expose] def ecItem_428 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(207, 6, ⟨42, 48, [45], [5, 8, 41], [42, 43, 44, 45, 46, 47], false, true, false, none, .direct (13505830514156574886063727504670537) (0)⟩)]

private theorem hEC_428 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11907 ecItem_428 = true := by
  decide +kernel

@[expose] def ecItem_429 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(91, 6, ⟨10, 16, [13], [3, 6, 9], [10, 11, 12, 13, 14, 15], false, true, false, none, .direct (13505830514156574886063727504670537) (0)⟩)]

private theorem hEC_429 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11908 ecItem_429 = true := by
  decide +kernel

@[expose] def ecItem_430 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 6, ⟨26, 32, [29], [4, 7, 25], [26, 27, 28, 29, 30, 31], false, true, false, none, .direct (13505830514156574886063727504670537) (0)⟩)]

private theorem hEC_430 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11909 ecItem_430 = true := by
  decide +kernel

@[expose] def ecItem_431 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(231, 5, ⟨50, 52, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (169903170899193095509281099441252439453) (3771607508812983809454750872708277739)⟩)]

private theorem hEC_431 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11910 ecItem_431 = true := by
  decide +kernel

@[expose] def ecItem_432 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 5, ⟨18, 20, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (169903170899193095509281099441252439453) (3771607508812983809454750872708277739)⟩)]

private theorem hEC_432 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11911 ecItem_432 = true := by
  decide +kernel

@[expose] def ecItem_433 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 5, ⟨34, 36, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (169903170899193095509281099441252439453) (3771607508812983809454750872708277739)⟩)]

private theorem hEC_433 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11912 ecItem_433 = true := by
  decide +kernel

@[expose] def ecItem_434 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(240, 2, ⟨52, 53, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (10447278219320967355592393939418483366) (0)⟩)]

private theorem hEC_434 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11913 ecItem_434 = true := by
  decide +kernel

@[expose] def ecItem_435 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(125, 2, ⟨20, 21, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (10447278219320967355592393939418483366) (0)⟩)]

private theorem hEC_435 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11914 ecItem_435 = true := by
  decide +kernel

@[expose] def ecItem_436 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 2, ⟨36, 37, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (10447278219320967355592393939418483366) (0)⟩)]

private theorem hEC_436 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11915 ecItem_436 = true := by
  decide +kernel

@[expose] def ecItem_437 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [14], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_437 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11916 ecItem_437 = true := by
  decide +kernel

@[expose] def ecItem_438 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [30], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_438 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11917 ecItem_438 = true := by
  decide +kernel

@[expose] def ecItem_439 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [46], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_439 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11918 ecItem_439 = true := by
  decide +kernel

@[expose] def ecItem_440 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [33], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 21061775213383957088986373541593088), (25, 179376350555245914457873720574738432), (26, 195961347744006490310008797074030592), (29, 134152368312439914897818073243320320), (31, 188825028988765216358899413764014080), (32, 173896059190986579398176625462870016), (33, 248119416923563295462819084231507968), (34, 314958405223124140482036544183468032), (35, 196488653161214223852410790679150592), (37, 202909846058977172049602673907859456), (39, 311390794998314897601231111625637888), (40, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_440 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11919 ecItem_440 = true := by
  decide +kernel

@[expose] def ecItem_441 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [49], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 21061775213383957088986373541593088), (41, 179376350555245914457873720574738432), (42, 195961347744006490310008797074030592), (45, 134152368312439914897818073243320320), (47, 188825028988765216358899413764014080), (48, 173896059190986579398176625462870016), (49, 248119416923563295462819084231507968), (50, 314958405223124140482036544183468032), (51, 196488653161214223852410790679150592), (53, 202909846058977172049602673907859456), (55, 311390794998314897601231111625637888), (56, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_441 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11920 ecItem_441 = true := by
  decide +kernel

@[expose] def ecItem_442 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [17], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 21061775213383957088986373541593088), (9, 179376350555245914457873720574738432), (10, 195961347744006490310008797074030592), (13, 134152368312439914897818073243320320), (15, 188825028988765216358899413764014080), (16, 173896059190986579398176625462870016), (17, 248119416923563295462819084231507968), (18, 314958405223124140482036544183468032), (19, 196488653161214223852410790679150592), (21, 202909846058977172049602673907859456), (23, 311390794998314897601231111625637888), (24, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_442 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11921 ecItem_442 = true := by
  decide +kernel

@[expose] def ecItem_443 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 56], [(8, 18486111573420520562790246293438464), (41, 158344408484594022359551473126211584), (42, 188094697284015541019706484397703168), (43, 121728018360848392898135126190325760), (45, 125087895466819717928215211038212096), (47, 176910786990212733582776591573843968), (48, 166330311160217982317300558304641024), (49, 267769627856524916077304818106892288), (51, 201733202017456939695194996335443968), (53, 206324871715648730443636905017868288), (55, 311498878905732014252888344101912576), (56, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_443 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11922 ecItem_443 = true := by
  decide +kernel

@[expose] def ecItem_444 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 24], [(6, 18486111573420520562790246293438464), (9, 158344408484594022359551473126211584), (10, 188094697284015541019706484397703168), (11, 121728018360848392898135126190325760), (13, 125087895466819717928215211038212096), (15, 176910786990212733582776591573843968), (16, 166330311160217982317300558304641024), (17, 267769627856524916077304818106892288), (19, 201733202017456939695194996335443968), (21, 206324871715648730443636905017868288), (23, 311498878905732014252888344101912576), (24, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_444 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11923 ecItem_444 = true := by
  decide +kernel

@[expose] def ecItem_445 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 35, 37, 39, 40], [(7, 18486111573420520562790246293438464), (25, 158344408484594022359551473126211584), (26, 188094697284015541019706484397703168), (27, 121728018360848392898135126190325760), (29, 125087895466819717928215211038212096), (31, 176910786990212733582776591573843968), (32, 166330311160217982317300558304641024), (33, 267769627856524916077304818106892288), (35, 201733202017456939695194996335443968), (37, 206324871715648730443636905017868288), (39, 311498878905732014252888344101912576), (40, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_445 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11924 ecItem_445 = true := by
  decide +kernel

@[expose] def ecItem_446 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 2, ⟨7, 26, [35], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 27, 28, 33, 34, 35, 36], [(25, 9689267303810152772611060176781312), (27, 18496167588103910498189462718119936), (28, 17552568360233643982118531278831616), (33, 26904644323224608782356330034757632), (34, 30221322332074717524370787485614080), (35, 22646143093150699863298265917161472), (36, 23402558582347858496220524045139968)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_446 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11925 ecItem_446 = true := by
  decide +kernel

@[expose] def ecItem_447 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 2, ⟨8, 42, [51], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 43, 44, 49, 50, 51, 52], [(41, 9689267303810152772611060176781312), (43, 18496167588103910498189462718119936), (44, 17552568360233643982118531278831616), (49, 26904644323224608782356330034757632), (50, 30221322332074717524370787485614080), (51, 22646143093150699863298265917161472), (52, 23402558582347858496220524045139968)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_447 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11926 ecItem_447 = true := by
  decide +kernel

@[expose] def ecItem_448 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 3, ⟨6, 10, [19], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 11, 12, 17, 18, 19, 20], [(9, 9689267303810152772611060176781312), (11, 18496167588103910498189462718119936), (12, 17552568360233643982118531278831616), (17, 26904644323224608782356330034757632), (18, 30221322332074717524370787485614080), (19, 22646143093150699863298265917161472), (20, 23402558582347858496220524045139968)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_448 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11927 ecItem_448 = true := by
  decide +kernel

@[expose] def ecItem_449 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(93, 2, ⟨11, 12, [10], [3, 6], [9, 10, 11, 13, 14, 15, 16], false, true, false, none, .direct (30021274719978039091539985078034470971) (0)⟩)]

private theorem hEC_449 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11928 ecItem_449 = true := by
  decide +kernel

theorem hEdgeClauseChunk_8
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
    ∀ j, 11879 ≤ j → j < 11929 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11879 + (j - 11879) := by omega
  have hlt : j - 11879 < 50 := by omega
  rw [hsub]
  exact match j - 11879, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11879 ecItem_400 hEC_400 11879 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11880 ecItem_401 hEC_401 11880 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11881 ecItem_402 hEC_402 11881 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11882 ecItem_403 hEC_403 11882 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11883 ecItem_404 hEC_404 11883 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11884 ecItem_405 hEC_405 11884 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11885 ecItem_406 hEC_406 11885 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11886 ecItem_407 hEC_407 11886 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11887 ecItem_408 hEC_408 11887 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11888 ecItem_409 hEC_409 11888 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11889 ecItem_410 hEC_410 11889 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11890 ecItem_411 hEC_411 11890 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11891 ecItem_412 hEC_412 11891 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11892 ecItem_413 hEC_413 11892 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11893 ecItem_414 hEC_414 11893 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11894 ecItem_415 hEC_415 11894 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11895 ecItem_416 hEC_416 11895 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11896 ecItem_417 hEC_417 11896 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11897 ecItem_418 hEC_418 11897 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11898 ecItem_419 hEC_419 11898 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11899 ecItem_420 hEC_420 11899 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11900 ecItem_421 hEC_421 11900 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11901 ecItem_422 hEC_422 11901 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11902 ecItem_423 hEC_423 11902 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11903 ecItem_424 hEC_424 11903 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11904 ecItem_425 hEC_425 11904 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11905 ecItem_426 hEC_426 11905 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11906 ecItem_427 hEC_427 11906 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11907 ecItem_428 hEC_428 11907 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11908 ecItem_429 hEC_429 11908 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11909 ecItem_430 hEC_430 11909 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11910 ecItem_431 hEC_431 11910 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11911 ecItem_432 hEC_432 11911 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11912 ecItem_433 hEC_433 11912 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11913 ecItem_434 hEC_434 11913 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11914 ecItem_435 hEC_435 11914 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11915 ecItem_436 hEC_436 11915 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11916 ecItem_437 hEC_437 11916 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11917 ecItem_438 hEC_438 11917 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11918 ecItem_439 hEC_439 11918 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11919 ecItem_440 hEC_440 11919 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11920 ecItem_441 hEC_441 11920 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11921 ecItem_442 hEC_442 11921 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11922 ecItem_443 hEC_443 11922 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11923 ecItem_444 hEC_444 11923 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11924 ecItem_445 hEC_445 11924 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11925 ecItem_446 hEC_446 11925 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11926 ecItem_447 hEC_447 11926 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11927 ecItem_448 hEC_448 11927 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11928 ecItem_449 hEC_449 11928 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
