module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_950 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [49], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 8228035871068923067443978168172544), (42, 173354503061213660904400233592520704), (43, 115479827971451150608322700171542528), (45, 116395619238643907421166100954480640), (47, 170754967718449235908645117149315072), (48, 156219226276343221498012075437326336), (49, 220300775761304042612271490520842240), (50, 280258183738416315521016567601037312), (51, 177792009901110981044883637007286272), (53, 175660242240885027034632303323119616), (55, 284023965467726313871504784865886208), (56, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_950 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12429 ecItem_950 = true := by
  decide +kernel

@[expose] def ecItem_951 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [22], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_951 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12430 ecItem_951 = true := by
  decide +kernel

@[expose] def ecItem_952 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5, 41, 49], [8], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 1326374444508246683384318179577692160), (6, 6741961859016529865002286097652252672), (9, 6747425959191800234352777802515742720), (10, 5846175819704704481579115504021274624), (11, 6176249116925103216080116456263516160), (13, 6165783349008188230162670026861051904), (15, 5971097545417775667219980564811481088), (16, 6008931582146440002907949137322311680), (17, 6468354871859076767260625858193260544), (18, 5572989909060667006736318371062611968), (19, 5863873125684682576916056062182817792), (21, 5920260185084855769559848601161564160), (23, 5855788888365254935208795808328581120), (24, 5851280586457813857481372569322913792)]⟩, .direct (3720855876768272253687988380430380755) (0)⟩)]

private theorem hEC_952 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12431 ecItem_952 = true := by
  decide +kernel

@[expose] def ecItem_953 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3, 9, 17], [6], [3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 1326164464216887689835381596369190912), (7, 6742753448623670257021182663794360320), (25, 6748376726675574651815314864639836160), (26, 5846966365823456535097468440587272192), (27, 6177020869555332064834043302092210176), (29, 6166574100656512143102165630717001728), (31, 5971892019677665306349128879037218816), (32, 6009726058845989169684247822557249536), (33, 6468140391774337563318270333863067648), (34, 5572775419777241936728388109087014912), (35, 5864594808391249687395904066385084416), (37, 5920981869923126264014330955286183936), (39, 5855574395156372171048438701758611456), (40, 5851066093169333245069006157853491200)]⟩, .direct (3733101452408483294507220890977880025) (0)⟩)]

private theorem hEC_953 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12432 ecItem_953 = true := by
  decide +kernel

@[expose] def ecItem_954 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4, 25, 33], [7], [4, 5, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 1326374444508246683384318179577692160), (8, 6741961859016528684410665380240949248), (41, 6747425959191800234352777802515742720), (42, 5846175819704704481579115504021274624), (43, 6176249116925103216080116456263516160), (45, 6165783349008188230162670026861051904), (47, 5971097545417775667219980564811481088), (48, 6008931582146440002907949137322311680), (49, 6468354871859076767260625858193260544), (50, 5572989909060665826144697653651308544), (51, 5863873125684682576916056062182817792), (53, 5920260185084855769559848601161564160), (55, 5855788888365254935208795808328581120), (56, 5851280586457813857481372569322913792)]⟩, .direct (3720855876768272473743606519525999516) (0)⟩)]

private theorem hEC_954 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12433 ecItem_954 = true := by
  decide +kernel

@[expose] def ecItem_955 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [53], [3, 4, 8, 41, 49, 55], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53], [(42, 1431128137085309739457205562769408), (43, 2109905808268371152320129493106688), (45, 2077885208845383836536959144034304), (47, 2681861580732912824454233314033664), (48, 2472532296415166349033847113383936), (50, 2898446569220155868595626516152320), (51, 1876845449214581909138262554836992), (53, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_955 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12434 ecItem_955 = true := by
  decide +kernel

@[expose] def ecItem_956 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [21], [4, 5, 6, 9, 17, 23], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21], [(10, 1431128137085309739457205562769408), (11, 2109905808268371152320129493106688), (13, 2077885208845383836536959144034304), (15, 2681861580732912824454233314033664), (16, 2472532296415166349033847113383936), (18, 2898446569220155868595626516152320), (19, 1876845449214581909138262554836992), (21, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_956 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12435 ecItem_956 = true := by
  decide +kernel

@[expose] def ecItem_957 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [37], [3, 5, 7, 25, 33, 39], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37], [(26, 1431128137085309739457205562769408), (27, 2109905808268371152320129493106688), (29, 2077885208845383836536959144034304), (31, 2681861580732912824454233314033664), (32, 2472532296415166349033847113383936), (34, 2898446569220155868595626516152320), (35, 1876845449214581909138262554836992), (37, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_957 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12436 ecItem_957 = true := by
  decide +kernel

@[expose] def ecItem_958 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [13], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_958 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12437 ecItem_958 = true := by
  decide +kernel

@[expose] def ecItem_959 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [29], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_959 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12438 ecItem_959 = true := by
  decide +kernel

@[expose] def ecItem_960 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [45], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_960 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12439 ecItem_960 = true := by
  decide +kernel

@[expose] def ecItem_961 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 8, ⟨6, 20, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 12, 17, 18, 19], [(10, 5601675591444045882692250397310976), (11, 5633675974347333566025278754390016), (12, 6030806300106703531542191343140864), (17, 4390650882341121295452127782502400), (18, 5556177363431246892874045170122752), (19, 4720498359126279024756727966859264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_961 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12440 ecItem_961 = true := by
  decide +kernel

@[expose] def ecItem_962 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 7, ⟨7, 36, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 28, 33, 34, 35], [(26, 5601675591444045882692250397310976), (27, 5633675974347333566025278754390016), (28, 6030806300106703531542191343140864), (33, 4390650882341121295452127782502400), (34, 5556177363431246892874045170122752), (35, 4720498359126279024756727966859264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_962 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12441 ecItem_962 = true := by
  decide +kernel

@[expose] def ecItem_963 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(80, 7, ⟨8, 52, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 44, 49, 50, 51], [(42, 5601675591444045882692250397310976), (43, 5633675974347333566025278754390016), (44, 6030806300106703531542191343140864), (49, 4390650882341121295452127782502400), (50, 5556177363431246892874045170122752), (51, 4720498359126279024756727966859264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_963 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12442 ecItem_963 = true := by
  decide +kernel

@[expose] def ecItem_964 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 22], [3, 11, 12, 13, 16, 20, 21, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_964 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12443 ecItem_964 = true := by
  decide +kernel

@[expose] def ecItem_965 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28], [3, 5, 7, 25, 26, 30, 31, 33, 34, 35, 38], [4, 27, 28, 29, 32, 36, 37, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_965 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12444 ecItem_965 = true := by
  decide +kernel

@[expose] def ecItem_966 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 54], [5, 43, 44, 45, 48, 52, 53, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_966 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12445 ecItem_966 = true := by
  decide +kernel

@[expose] def ecItem_967 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46], [3, 4, 8, 41, 42, 47, 49, 50], [5, 43, 44, 45, 46, 48, 51, 52, 53, 54, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_967 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12446 ecItem_967 = true := by
  decide +kernel

@[expose] def ecItem_968 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14], [4, 5, 6, 9, 10, 15, 17, 18], [3, 11, 12, 13, 14, 16, 19, 20, 21, 22, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_968 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12447 ecItem_968 = true := by
  decide +kernel

@[expose] def ecItem_969 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30], [3, 5, 7, 25, 26, 31, 33, 34], [4, 27, 28, 29, 30, 32, 35, 36, 37, 38, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_969 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12448 ecItem_969 = true := by
  decide +kernel

@[expose] def ecItem_970 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46], [3, 4, 8, 41, 42, 44, 47, 49, 50, 54], [5, 43, 45, 46, 48, 51, 52, 53, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_970 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12449 ecItem_970 = true := by
  decide +kernel

@[expose] def ecItem_971 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14], [4, 5, 6, 9, 10, 12, 15, 17, 18, 22], [3, 11, 13, 14, 16, 19, 20, 21, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_971 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12450 ecItem_971 = true := by
  decide +kernel

@[expose] def ecItem_972 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30], [3, 5, 7, 25, 26, 28, 31, 33, 34, 38], [4, 27, 29, 30, 32, 35, 36, 37, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_972 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12451 ecItem_972 = true := by
  decide +kernel

@[expose] def ecItem_973 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [19], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 13, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_973 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12452 ecItem_973 = true := by
  decide +kernel

@[expose] def ecItem_974 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 51], [3, 4, 8, 41, 46, 49], [5, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55], [(42, 1856031652743988844761890510864384), (43, 2513091177191899826694244435755008), (45, 2495195961071662665588369791123456), (47, 3145066295577633161437408516898816), (48, 2951135413093272973619167487852544), (50, 3106800451885755035208606743003136), (51, 2210318339848002785993129977708544), (53, 2375220476932915367009403873001472), (55, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_974 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12453 ecItem_974 = true := by
  decide +kernel

@[expose] def ecItem_975 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 19], [4, 5, 6, 9, 14, 17], [3, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23], [(10, 1856031652743988844761890510864384), (11, 2513091177191899826694244435755008), (13, 2495195961071662665588369791123456), (15, 3145066295577633161437408516898816), (16, 2951135413093272973619167487852544), (18, 3106800451885755035208606743003136), (19, 2210318339848002785993129977708544), (21, 2375220476932915367009403873001472), (23, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_975 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12454 ecItem_975 = true := by
  decide +kernel

@[expose] def ecItem_976 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 35], [3, 5, 7, 25, 30, 33], [4, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39], [(26, 1856031652743988844761890510864384), (27, 2513091177191899826694244435755008), (29, 2495195961071662665588369791123456), (31, 3145066295577633161437408516898816), (32, 2951135413093272973619167487852544), (34, 3106800451885755035208606743003136), (35, 2210318339848002785993129977708544), (37, 2375220476932915367009403873001472), (39, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_976 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12455 ecItem_976 = true := by
  decide +kernel

@[expose] def ecItem_977 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [55], [3, 4, 8, 44, 46, 52, 54], [5, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(41, 11524988351478920071258389256077312), (42, 19616741914766840477793148343418880), (43, 18680692967985663870917901700562944), (45, 18052012133043841168998210736226304), (47, 17807392505558540774109649964105728), (48, 17350314757930922364541796993728512), (49, 30823808273121818105344794109673472), (50, 30346126109499955160473925532516352), (51, 22512803863596437161798837576138752), (53, 23403535331040735846570175496192000), (55, 33085401783332002708139037448732672)]⟩, .base⟩)]

private theorem hEC_977 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12456 ecItem_977 = true := by
  decide +kernel

@[expose] def ecItem_978 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [23], [4, 5, 6, 12, 14, 20, 22], [3, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(9, 11524988351478920071258389256077312), (10, 19616741914766840477793148343418880), (11, 18680692967985663870917901700562944), (13, 18052012133043841168998210736226304), (15, 17807392505558540774109649964105728), (16, 17350314757930922364541796993728512), (17, 30823808273121818105344794109673472), (18, 30346126109499955160473925532516352), (19, 22512803863596437161798837576138752), (21, 23403535331040735846570175496192000), (23, 33085401783332002708139037448732672)]⟩, .base⟩)]

private theorem hEC_978 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12457 ecItem_978 = true := by
  decide +kernel

@[expose] def ecItem_979 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [39], [3, 5, 7, 28, 30, 36, 38], [4, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(25, 11524988351478920071258389256077312), (26, 19616741914766840477793148343418880), (27, 18680692967985663870917901700562944), (29, 18052012133043841168998210736226304), (31, 17807392505558540774109649964105728), (32, 17350314757930922364541796993728512), (33, 30823808273121818105344794109673472), (34, 30346126109499955160473925532516352), (35, 22512803863596437161798837576138752), (37, 23403535331040735846570175496192000), (39, 33085401783332002708139037448732672)]⟩, .base⟩)]

private theorem hEC_979 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12458 ecItem_979 = true := by
  decide +kernel

@[expose] def ecItem_980 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [39], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_980 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12459 ecItem_980 = true := by
  decide +kernel

@[expose] def ecItem_981 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [55], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_981 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12460 ecItem_981 = true := by
  decide +kernel

@[expose] def ecItem_982 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [23], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_982 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12461 ecItem_982 = true := by
  decide +kernel

@[expose] def ecItem_983 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [40], [3, 5, 7, 25, 26, 33], [4, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_983 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12462 ecItem_983 = true := by
  decide +kernel

@[expose] def ecItem_984 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [56], [3, 4, 8, 41, 42, 49], [5, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_984 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12463 ecItem_984 = true := by
  decide +kernel

@[expose] def ecItem_985 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [24], [4, 5, 6, 9, 10, 17], [3, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_985 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12464 ecItem_985 = true := by
  decide +kernel

@[expose] def ecItem_986 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [39], [3, 5, 7, 27], [4, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 12243442225551621577069310364352512), (26, 20023557506631393785777476127948800), (31, 18078375342052746885460390125240320), (32, 17823160774452132268902873397460992), (33, 31143483368332276993665087542657024), (34, 31855564108335241720576972437848064), (35, 23457097053893796637211868354576384), (37, 23765485461112806581142025603645440), (39, 32171938389494755837185046674931712), (40, 31052713431308367588417820864544768)]⟩, .base⟩)]

private theorem hEC_986 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12465 ecItem_986 = true := by
  decide +kernel

@[expose] def ecItem_987 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [55], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12243442225551621577069310364352512), (42, 20023557506631393785777476127948800), (47, 18078375342052746885460390125240320), (48, 17823160774452132268902873397460992), (49, 31143483368332276993665087542657024), (50, 31855564108335241720576972437848064), (51, 23457097053893796637211868354576384), (53, 23765485461112806581142025603645440), (55, 32171938389494755837185046674931712), (56, 31052713431308367588417820864544768)]⟩, .base⟩)]

private theorem hEC_987 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12466 ecItem_987 = true := by
  decide +kernel

@[expose] def ecItem_988 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [23], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 12243442225551621577069310364352512), (10, 20023557506631393785777476127948800), (15, 18078375342052746885460390125240320), (16, 17823160774452132268902873397460992), (17, 31143483368332276993665087542657024), (18, 31855564108335241720576972437848064), (19, 23457097053893796637211868354576384), (21, 23765485461112806581142025603645440), (23, 32171938389494755837185046674931712), (24, 31052713431308367588417820864544768)]⟩, .base⟩)]

private theorem hEC_988 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12467 ecItem_988 = true := by
  decide +kernel

@[expose] def ecItem_989 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [55], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_989 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12468 ecItem_989 = true := by
  decide +kernel

@[expose] def ecItem_990 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [23], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_990 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12469 ecItem_990 = true := by
  decide +kernel

@[expose] def ecItem_991 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [39], [3, 5, 7, 25, 31], [4, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_991 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12470 ecItem_991 = true := by
  decide +kernel

@[expose] def ecItem_992 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [55], [3, 4, 8, 41, 47], [5, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_992 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12471 ecItem_992 = true := by
  decide +kernel

@[expose] def ecItem_993 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [23], [4, 5, 6, 9, 15], [3, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_993 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12472 ecItem_993 = true := by
  decide +kernel

@[expose] def ecItem_994 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [31], [3, 5, 7, 25, 28, 30, 33], [4, 26, 27, 29, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 34, 35, 37, 39, 40], [(26, 1562069146372085773418018528821248), (27, 2342020737816017061763382656368640), (29, 2316740993322942414096990809882624), (31, 2958649528803675842563940590551040), (34, 2627213120024519519359108504354816), (35, 2013362309977207988145017195593728), (37, 2172629217063682940732423933001728), (39, 3451805546056520537996157459103744), (40, 3240333495800197926670574838349824)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_994 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12473 ecItem_994 = true := by
  decide +kernel

@[expose] def ecItem_995 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [47], [3, 4, 8, 41, 44, 46, 49], [5, 42, 43, 45, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 50, 51, 53, 55, 56], [(42, 1562069146372085773418018528821248), (43, 2342020737816017061763382656368640), (45, 2316740993322942414096990809882624), (47, 2958649528803675842563940590551040), (50, 2627213120024519519359108504354816), (51, 2013362309977207988145017195593728), (53, 2172629217063682940732423933001728), (55, 3451805546056520537996157459103744), (56, 3240333495800197926670574838349824)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_995 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12474 ecItem_995 = true := by
  decide +kernel

@[expose] def ecItem_996 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [15], [4, 5, 6, 9, 12, 14, 17], [3, 10, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 18, 19, 21, 23, 24], [(10, 1562069146372085773418018528821248), (11, 2342020737816017061763382656368640), (13, 2316740993322942414096990809882624), (15, 2958649528803675842563940590551040), (18, 2627213120024519519359108504354816), (19, 2013362309977207988145017195593728), (21, 2172629217063682940732423933001728), (23, 3451805546056520537996157459103744), (24, 3240333495800197926670574838349824)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_996 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12475 ecItem_996 = true := by
  decide +kernel

@[expose] def ecItem_997 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [39], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 39, 40], [(25, 9826388665674942710347418113671168), (26, 18874071876272679535172753733713920), (27, 17465396673132663188849502902550528), (29, 16778618322781340459970014054711296), (31, 16420633777322323047234647856513024), (32, 16165152275316080895960775028375552), (33, 30314603960157041045075372279857152), (39, 32358788938584619890621146762051584), (40, 31314341999168032575550048167788544)]⟩, .base⟩)]

private theorem hEC_997 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12476 ecItem_997 = true := by
  decide +kernel

@[expose] def ecItem_998 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [55], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 55, 56], [(41, 9826388665674942710347418113671168), (42, 18874071876272679535172753733713920), (43, 17465396673132663188849502902550528), (45, 16778618322781340459970014054711296), (47, 16420633777322323047234647856513024), (48, 16165152275316080895960775028375552), (49, 30314603960157041045075372279857152), (55, 32358788938584619890621146762051584), (56, 31314341999168032575550048167788544)]⟩, .base⟩)]

private theorem hEC_998 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12477 ecItem_998 = true := by
  decide +kernel

@[expose] def ecItem_999 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [23], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 23, 24], [(9, 9826388665674942710347418113671168), (10, 18874071876272679535172753733713920), (11, 17465396673132663188849502902550528), (13, 16778618322781340459970014054711296), (15, 16420633777322323047234647856513024), (16, 16165152275316080895960775028375552), (17, 30314603960157041045075372279857152), (23, 32358788938584619890621146762051584), (24, 31314341999168032575550048167788544)]⟩, .base⟩)]

private theorem hEC_999 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12478 ecItem_999 = true := by
  decide +kernel

theorem hEdgeClauseChunk_19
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
    ∀ j, 12429 ≤ j → j < 12479 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12429 + (j - 12429) := by omega
  have hlt : j - 12429 < 50 := by omega
  rw [hsub]
  exact match j - 12429, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12429 ecItem_950 hEC_950 12429 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12430 ecItem_951 hEC_951 12430 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12431 ecItem_952 hEC_952 12431 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12432 ecItem_953 hEC_953 12432 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12433 ecItem_954 hEC_954 12433 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12434 ecItem_955 hEC_955 12434 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12435 ecItem_956 hEC_956 12435 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12436 ecItem_957 hEC_957 12436 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12437 ecItem_958 hEC_958 12437 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12438 ecItem_959 hEC_959 12438 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12439 ecItem_960 hEC_960 12439 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12440 ecItem_961 hEC_961 12440 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12441 ecItem_962 hEC_962 12441 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12442 ecItem_963 hEC_963 12442 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12443 ecItem_964 hEC_964 12443 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12444 ecItem_965 hEC_965 12444 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12445 ecItem_966 hEC_966 12445 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12446 ecItem_967 hEC_967 12446 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12447 ecItem_968 hEC_968 12447 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12448 ecItem_969 hEC_969 12448 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12449 ecItem_970 hEC_970 12449 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12450 ecItem_971 hEC_971 12450 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12451 ecItem_972 hEC_972 12451 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12452 ecItem_973 hEC_973 12452 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12453 ecItem_974 hEC_974 12453 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12454 ecItem_975 hEC_975 12454 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12455 ecItem_976 hEC_976 12455 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12456 ecItem_977 hEC_977 12456 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12457 ecItem_978 hEC_978 12457 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12458 ecItem_979 hEC_979 12458 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12459 ecItem_980 hEC_980 12459 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12460 ecItem_981 hEC_981 12460 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12461 ecItem_982 hEC_982 12461 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12462 ecItem_983 hEC_983 12462 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12463 ecItem_984 hEC_984 12463 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12464 ecItem_985 hEC_985 12464 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12465 ecItem_986 hEC_986 12465 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12466 ecItem_987 hEC_987 12466 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12467 ecItem_988 hEC_988 12467 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12468 ecItem_989 hEC_989 12468 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12469 ecItem_990 hEC_990 12469 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12470 ecItem_991 hEC_991 12470 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12471 ecItem_992 hEC_992 12471 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12472 ecItem_993 hEC_993 12472 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12473 ecItem_994 hEC_994 12473 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12474 ecItem_995 hEC_995 12474 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12475 ecItem_996 hEC_996 12475 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12476 ecItem_997 hEC_997 12476 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12477 ecItem_998 hEC_998 12477 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12478 ecItem_999 hEC_999 12478 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
