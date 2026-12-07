module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_50 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [19], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11955100033046349057630694384074752), (10, 19840189865401846703547901810835456), (11, 18869020153547478366494834298978304), (13, 18446425236658210878418588652273664), (15, 17547517813160152289278004098498560), (16, 17497841134859060256031221412265984), (17, 29633242583461734968476766662819840), (18, 31925279608146265725537831442448384), (19, 23358004250764215741387615311495168), (21, 23827801619690074427364736269025280), (23, 32257332716012412615903063694114816), (24, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_50 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11529 ecItem_50 = true := by
  decide +kernel

@[expose] def ecItem_51 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [42], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 8228035871068923067443978168172544), (42, 173354503061213660904400233592520704), (43, 115479827971451150608322700171542528), (45, 116395619238643907421166100954480640), (47, 170754967718449235908645117149315072), (48, 156219226276343221498012075437326336), (49, 220300775761304042612271490520842240), (50, 280258183738416315521016567601037312), (51, 177792009901110981044883637007286272), (53, 175660242240885027034632303323119616), (55, 284023965467726313871504784865886208), (56, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_51 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11530 ecItem_51 = true := by
  decide +kernel

@[expose] def ecItem_52 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [10], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 8228035871068923067443978168172544), (10, 173354503061213660904400233592520704), (11, 115479827971451150608322700171542528), (13, 116395619238643907421166100954480640), (15, 170754967718449235908645117149315072), (16, 156219226276343221498012075437326336), (17, 220300775761304042612271490520842240), (18, 280258183738416315521016567601037312), (19, 177792009901110981044883637007286272), (21, 175660242240885027034632303323119616), (23, 284023965467726313871504784865886208), (24, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_52 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11531 ecItem_52 = true := by
  decide +kernel

@[expose] def ecItem_53 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [26], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 8228035871068923067443978168172544), (26, 173354503061213660904400233592520704), (27, 115479827971451150608322700171542528), (29, 116395619238643907421166100954480640), (31, 170754967718449235908645117149315072), (32, 156219226276343221498012075437326336), (33, 220300775761304042612271490520842240), (34, 280258183738416315521016567601037312), (35, 177792009901110981044883637007286272), (37, 175660242240885027034632303323119616), (39, 284023965467726313871504784865886208), (40, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_53 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11532 ecItem_53 = true := by
  decide +kernel

@[expose] def ecItem_54 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 10, ⟨6, 17, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_54 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11533 ecItem_54 = true := by
  decide +kernel

@[expose] def ecItem_55 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 9, ⟨7, 33, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_55 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11534 ecItem_55 = true := by
  decide +kernel

@[expose] def ecItem_56 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 9, ⟨8, 49, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_56 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11535 ecItem_56 = true := by
  decide +kernel

@[expose] def ecItem_57 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(92, 1, ⟨11, 6, [12], [3, 10], [11, 12, 13], false, true, false, none, .direct (1835257814117423007900757761253127375) (4299756500345344096213036741765)⟩)]

private theorem hEC_57 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11536 ecItem_57 = true := by
  decide +kernel

@[expose] def ecItem_58 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 1, ⟨27, 7, [28], [4, 26], [27, 28, 29], false, true, false, none, .direct (1835257814117423007900757761253127375) (4299756500345344096213036741765)⟩)]

private theorem hEC_58 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11537 ecItem_58 = true := by
  decide +kernel

@[expose] def ecItem_59 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(245, 3, ⟨54, 55, [56], [5, 49, 50], [54, 56], false, true, false, none, .direct (466685395335660658687656157275623091) (7788531997371192119225279174571)⟩)]

private theorem hEC_59 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11538 ecItem_59 = true := by
  decide +kernel

@[expose] def ecItem_60 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 5, ⟨41, 8, [5], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_60 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11539 ecItem_60 = true := by
  decide +kernel

@[expose] def ecItem_61 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 5, ⟨25, 7, [4], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_61 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11540 ecItem_61 = true := by
  decide +kernel

@[expose] def ecItem_62 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(105, 3, ⟨15, 9, [14], [3, 10], [14, 15, 16], false, true, false, none, .direct (858214956230247854839127808910185956) (19367029611443693409157326132892)⟩)]

private theorem hEC_62 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11541 ecItem_62 = true := by
  decide +kernel

@[expose] def ecItem_63 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(162, 3, ⟨31, 25, [30], [4, 26], [30, 31, 32], false, true, false, none, .direct (858214956230247854839127808910185956) (19367029611443693409157326132892)⟩)]

private theorem hEC_63 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11542 ecItem_63 = true := by
  decide +kernel

@[expose] def ecItem_64 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [14], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11951665509689880884385112154701824), (10, 19566041986179358861987165193109504), (11, 18777541771064767531555818708140032), (13, 18144816178054134438041463853940736), (15, 18006812783153161356549153334755328), (16, 17475434146328519563002921193832448), (17, 30329288308111280970687427083501568), (18, 31163709024556714398889475160670208), (19, 22826081476303624516479207096713216), (21, 23670083393574228662487439158280192), (23, 32894916535178839473737557860155392), (24, 31848578758155788675250679925702656)]⟩, .direct (39377980782786465487320788718315165) (0)⟩)]

private theorem hEC_64 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11543 ecItem_64 = true := by
  decide +kernel

@[expose] def ecItem_65 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [30], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11951665509689880884385112154701824), (26, 19566041986179358861987165193109504), (27, 18777541771064767531555818708140032), (29, 18144816178054134438041463853940736), (31, 18006812783153161356549153334755328), (32, 17475434146328519563002921193832448), (33, 30329288308111280970687427083501568), (34, 31163709024556714398889475160670208), (35, 22826081476303624516479207096713216), (37, 23670083393574228662487439158280192), (39, 32894916535178839473737557860155392), (40, 31848578758155788675250679925702656)]⟩, .direct (39377980782786465487320788718315165) (0)⟩)]

private theorem hEC_65 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11544 ecItem_65 = true := by
  decide +kernel

@[expose] def ecItem_66 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [46], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11951665509689880884385112154701824), (42, 19566041986179358861987165193109504), (43, 18777541771064767531555818708140032), (45, 18144816178054134438041463853940736), (47, 18006812783153161356549153334755328), (48, 17475434146328519563002921193832448), (49, 30329288308111280970687427083501568), (50, 31163709024556714398889475160670208), (51, 22826081476303624516479207096713216), (53, 23670083393574228662487439158280192), (55, 32894916535178839473737557860155392), (56, 31848578758155788675250679925702656)]⟩, .direct (39377980782786465487320788718315165) (0)⟩)]

private theorem hEC_66 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11545 ecItem_66 = true := by
  decide +kernel

@[expose] def ecItem_67 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 10, ⟨8, 2, [49], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (170224323007772055761666441339120650) (10352549405908990827309332763115492)⟩)]

private theorem hEC_67 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11546 ecItem_67 = true := by
  decide +kernel

@[expose] def ecItem_68 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 4, ⟨10, 9, [12], [3, 6], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (1840016814773794220634793594104550575) (0)⟩)]

private theorem hEC_68 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11547 ecItem_68 = true := by
  decide +kernel

@[expose] def ecItem_69 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(144, 4, ⟨26, 25, [28], [4, 7], [26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (1840016814773794220634793594104550575) (0)⟩)]

private theorem hEC_69 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11548 ecItem_69 = true := by
  decide +kernel

@[expose] def ecItem_70 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 4, ⟨42, 41, [44], [5, 8], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (1840016814773794220634793594104550575) (0)⟩)]

private theorem hEC_70 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11549 ecItem_70 = true := by
  decide +kernel

@[expose] def ecItem_71 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(99, 3, ⟨13, 10, [12], [3, 6], [11, 12, 13], false, true, false, none, .direct (2020160313982725597855916695435795949) (0)⟩)]

private theorem hEC_71 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11550 ecItem_71 = true := by
  decide +kernel

@[expose] def ecItem_72 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 3, ⟨29, 26, [28], [4, 7], [27, 28, 29], false, true, false, none, .direct (2020160313982725597855916695435795949) (0)⟩)]

private theorem hEC_72 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11551 ecItem_72 = true := by
  decide +kernel

@[expose] def ecItem_73 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(215, 3, ⟨45, 42, [44], [5, 8], [43, 44, 45], false, true, false, none, .direct (2020160313982725597855916695435795949) (0)⟩)]

private theorem hEC_73 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11552 ecItem_73 = true := by
  decide +kernel

@[expose] def ecItem_74 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(170, 2, ⟨33, 34, [38], [4, 7], [33, 38, 39, 40], false, true, false, none, .direct (1699179664191128176706676876480206917) (49464204215592162115716102223131)⟩)]

private theorem hEC_74 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11553 ecItem_74 = true := by
  decide +kernel

@[expose] def ecItem_75 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(117, 6, ⟨18, 21, [17], [3, 6], [17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (59866804673641250838331630894001797580) (30106211093154541671724791424336780)⟩)]

private theorem hEC_75 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11554 ecItem_75 = true := by
  decide +kernel

@[expose] def ecItem_76 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(175, 6, ⟨34, 37, [33], [4, 7], [33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (59866804673641250838331630894001797580) (30106211093154541671724791424336780)⟩)]

private theorem hEC_76 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11555 ecItem_76 = true := by
  decide +kernel

@[expose] def ecItem_77 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(232, 6, ⟨50, 53, [49], [5, 8], [49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (59866804673641250838331630894001797580) (30106211093154541671724791424336780)⟩)]

private theorem hEC_77 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11556 ecItem_77 = true := by
  decide +kernel

@[expose] def ecItem_78 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(131, 1, ⟨23, 17, [22], [3, 18], [22, 23, 24], false, true, false, none, .direct (2249040811743009033557494969224612166) (1495104161740408603258049275464)⟩)]

private theorem hEC_78 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11557 ecItem_78 = true := by
  decide +kernel

@[expose] def ecItem_79 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(190, 1, ⟨39, 33, [38], [4, 34], [38, 39, 40], false, true, false, none, .direct (2249040811743009033557494969224612166) (1495104161740408603258049275464)⟩)]

private theorem hEC_79 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11558 ecItem_79 = true := by
  decide +kernel

@[expose] def ecItem_80 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(246, 1, ⟨55, 49, [54], [5, 50], [54, 55, 56], false, true, false, none, .direct (2249040811743009033557494969224612166) (1495104161740408603258049275464)⟩)]

private theorem hEC_80 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11559 ecItem_80 = true := by
  decide +kernel

@[expose] def ecItem_81 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(162, 3, ⟨31, 25, [32], [4, 26], [30, 31, 32], false, true, false, none, .direct (1337870352010338159953292143303297) (0)⟩)]

private theorem hEC_81 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11560 ecItem_81 = true := by
  decide +kernel

@[expose] def ecItem_82 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(220, 3, ⟨47, 41, [48], [5, 42], [46, 47, 48], false, true, false, none, .direct (1337870352010338159953292143303297) (0)⟩)]

private theorem hEC_82 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11561 ecItem_82 = true := by
  decide +kernel

@[expose] def ecItem_83 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(105, 3, ⟨15, 9, [16], [3, 10], [14, 15, 16], false, true, false, none, .direct (1337870352010338159953292143303297) (0)⟩)]

private theorem hEC_83 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11562 ecItem_83 = true := by
  decide +kernel

@[expose] def ecItem_84 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 5, ⟨34, 36, [33], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (55340786708125185672106885278376208820) (20125954171583778111265049180815124)⟩)]

private theorem hEC_84 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11563 ecItem_84 = true := by
  decide +kernel

@[expose] def ecItem_85 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(231, 5, ⟨50, 52, [49], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (55340786708125185672106885278376208820) (20125954171583778111265049180815124)⟩)]

private theorem hEC_85 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11564 ecItem_85 = true := by
  decide +kernel

@[expose] def ecItem_86 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 5, ⟨18, 20, [17], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (55340786708125185672106885278376208820) (20125954171583778111265049180815124)⟩)]

private theorem hEC_86 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11565 ecItem_86 = true := by
  decide +kernel

@[expose] def ecItem_87 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(206, 5, ⟨42, 46, [44], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .direct (840412483426053802975038145338628713) (0)⟩)]

private theorem hEC_87 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11566 ecItem_87 = true := by
  decide +kernel

@[expose] def ecItem_88 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(90, 5, ⟨10, 14, [12], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .direct (840412483426053802975038145338628713) (0)⟩)]

private theorem hEC_88 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11567 ecItem_88 = true := by
  decide +kernel

@[expose] def ecItem_89 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 5, ⟨26, 30, [28], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .direct (840412483426053802975038145338628713) (0)⟩)]

private theorem hEC_89 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11568 ecItem_89 = true := by
  decide +kernel

@[expose] def ecItem_90 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(223, 0, ⟨48, 5, [42], [8, 41], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (5393365785929103438442409334637738837) (9592235290037039203106376034084524)⟩)]

private theorem hEC_90 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11569 ecItem_90 = true := by
  decide +kernel

@[expose] def ecItem_91 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 0, ⟨16, 3, [10], [6, 9], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (5393365785929103438442409334637738837) (9592235290037039203106376034084524)⟩)]

private theorem hEC_91 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11570 ecItem_91 = true := by
  decide +kernel

@[expose] def ecItem_92 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(165, 0, ⟨32, 4, [26], [7, 25], [26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (5393365785929103438442409334637738837) (9592235290037039203106376034084524)⟩)]

private theorem hEC_92 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11571 ecItem_92 = true := by
  decide +kernel

@[expose] def ecItem_93 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(230, 3, ⟨50, 49, [52], [5, 8], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (5528210478887963097250145312165665706) (6310758755874159608974861560281478)⟩)]

private theorem hEC_93 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11572 ecItem_93 = true := by
  decide +kernel

@[expose] def ecItem_94 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(115, 3, ⟨18, 17, [20], [3, 6], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (5528210478887963097250145312165665706) (6310758755874159608974861560281478)⟩)]

private theorem hEC_94 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11573 ecItem_94 = true := by
  decide +kernel

@[expose] def ecItem_95 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨34, 33, [36], [4, 7], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (5528210478887963097250145312165665706) (6310758755874159608974861560281478)⟩)]

private theorem hEC_95 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11574 ecItem_95 = true := by
  decide +kernel

@[expose] def ecItem_96 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 24], [(6, 18486111573420520562790246293438464), (9, 158344408484594022359551473126211584), (10, 188094697284015541019706484397703168), (11, 121728018360848392898135126190325760), (13, 125087895466819717928215211038212096), (15, 176910786990212733582776591573843968), (16, 166330311160217982317300558304641024), (17, 267769627856524916077304818106892288), (19, 201733202017456939695194996335443968), (21, 206324871715648730443636905017868288), (23, 311498878905732014252888344101912576), (24, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_96 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11575 ecItem_96 = true := by
  decide +kernel

@[expose] def ecItem_97 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 35, 37, 39, 40], [(7, 18486111573420520562790246293438464), (25, 158344408484594022359551473126211584), (26, 188094697284015541019706484397703168), (27, 121728018360848392898135126190325760), (29, 125087895466819717928215211038212096), (31, 176910786990212733582776591573843968), (32, 166330311160217982317300558304641024), (33, 267769627856524916077304818106892288), (35, 201733202017456939695194996335443968), (37, 206324871715648730443636905017868288), (39, 311498878905732014252888344101912576), (40, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_97 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11576 ecItem_97 = true := by
  decide +kernel

@[expose] def ecItem_98 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 56], [(8, 18486111573420520562790246293438464), (41, 158344408484594022359551473126211584), (42, 188094697284015541019706484397703168), (43, 121728018360848392898135126190325760), (45, 125087895466819717928215211038212096), (47, 176910786990212733582776591573843968), (48, 166330311160217982317300558304641024), (49, 267769627856524916077304818106892288), (51, 201733202017456939695194996335443968), (53, 206324871715648730443636905017868288), (55, 311498878905732014252888344101912576), (56, 302347454133395971842206651494957056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_98 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11577 ecItem_98 = true := by
  decide +kernel

@[expose] def ecItem_99 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [4], [3], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 2885743638423761235682586583510286336), (8, 9179646616319185224022521821863608320), (41, 9060694132181747837008070282810753024), (42, 8119358880904130029748044976904732672), (43, 8527105063027366857786384430124761088), (45, 8507326847133222432030118555798208512), (47, 8215166724093326580554211722814029824), (48, 8274610569148754406842626307755343872), (49, 8980650260697149238104779516771565568), (50, 7914581924769519187247263883445927936), (51, 8198452405455954210311309914967900160), (53, 8272226913082922725027023048046280704), (55, 8274999025176510568611418135360176128), (56, 8255567683250973163087352579565289472)]⟩, .direct (3708186535279463345137982615149518530) (0)⟩)]

private theorem hEC_99 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11578 ecItem_99 = true := by
  decide +kernel

theorem hEdgeClauseChunk_1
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
    ∀ j, 11529 ≤ j → j < 11579 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11529 + (j - 11529) := by omega
  have hlt : j - 11529 < 50 := by omega
  rw [hsub]
  exact match j - 11529, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11529 ecItem_50 hEC_50 11529 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11530 ecItem_51 hEC_51 11530 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11531 ecItem_52 hEC_52 11531 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11532 ecItem_53 hEC_53 11532 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11533 ecItem_54 hEC_54 11533 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11534 ecItem_55 hEC_55 11534 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11535 ecItem_56 hEC_56 11535 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11536 ecItem_57 hEC_57 11536 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11537 ecItem_58 hEC_58 11537 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11538 ecItem_59 hEC_59 11538 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11539 ecItem_60 hEC_60 11539 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11540 ecItem_61 hEC_61 11540 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11541 ecItem_62 hEC_62 11541 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11542 ecItem_63 hEC_63 11542 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11543 ecItem_64 hEC_64 11543 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11544 ecItem_65 hEC_65 11544 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11545 ecItem_66 hEC_66 11545 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11546 ecItem_67 hEC_67 11546 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11547 ecItem_68 hEC_68 11547 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11548 ecItem_69 hEC_69 11548 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11549 ecItem_70 hEC_70 11549 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11550 ecItem_71 hEC_71 11550 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11551 ecItem_72 hEC_72 11551 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11552 ecItem_73 hEC_73 11552 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11553 ecItem_74 hEC_74 11553 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11554 ecItem_75 hEC_75 11554 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11555 ecItem_76 hEC_76 11555 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11556 ecItem_77 hEC_77 11556 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11557 ecItem_78 hEC_78 11557 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11558 ecItem_79 hEC_79 11558 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11559 ecItem_80 hEC_80 11559 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11560 ecItem_81 hEC_81 11560 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11561 ecItem_82 hEC_82 11561 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11562 ecItem_83 hEC_83 11562 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11563 ecItem_84 hEC_84 11563 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11564 ecItem_85 hEC_85 11564 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11565 ecItem_86 hEC_86 11565 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11566 ecItem_87 hEC_87 11566 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11567 ecItem_88 hEC_88 11567 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11568 ecItem_89 hEC_89 11568 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11569 ecItem_90 hEC_90 11569 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11570 ecItem_91 hEC_91 11570 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11571 ecItem_92 hEC_92 11571 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11572 ecItem_93 hEC_93 11572 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11573 ecItem_94 hEC_94 11573 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11574 ecItem_95 hEC_95 11574 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11575 ecItem_96 hEC_96 11575 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11576 ecItem_97 hEC_97 11576 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11577 ecItem_98 hEC_98 11577 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11578 ecItem_99 hEC_99 11578 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
