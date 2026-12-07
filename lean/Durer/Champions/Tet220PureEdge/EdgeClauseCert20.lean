module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1000 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [39], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 12244419952375418061118227011862528), (26, 20041269160022165552046523199520768), (29, 18137175859701301354469232253861888), (31, 18092184000684368622339416005804032), (32, 17820494251851575818943973333925888), (33, 31194248463376329645925687025991680), (34, 31778940184304153591441720625594368), (35, 23387251765993100748336924234612736), (37, 23678306266791372299230490837123072), (39, 32310679652085318607089264721133568), (40, 31192967552718992287080868818714624)]⟩, .base⟩)]

private theorem hEC_1000 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12479 ecItem_1000 = true := by
  decide +kernel

@[expose] def ecItem_1001 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [55], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12244419952375418061118227011862528), (42, 20041269160022165552046523199520768), (45, 18137175859701301354469232253861888), (47, 18092184000684368622339416005804032), (48, 17820494251851575818943973333925888), (49, 31194248463376329645925687025991680), (50, 31778940184304153591441720625594368), (51, 23387251765993100748336924234612736), (53, 23678306266791372299230490837123072), (55, 32310679652085318607089264721133568), (56, 31192967552718992287080868818714624)]⟩, .base⟩)]

private theorem hEC_1001 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12480 ecItem_1001 = true := by
  decide +kernel

@[expose] def ecItem_1002 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [31], [3, 5, 7, 25, 28, 30, 33], [4, 26, 27, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 31, 32, 34, 35, 37, 39, 40], [(26, 1662660499953289920197309356834816), (27, 2440367362254016218682324609400832), (31, 2891925343141453601594795406393344), (32, 2705320712118980539963385348882432), (34, 2793471373489360512826962159337472), (35, 2130760442811291916695619952967680), (37, 2290212756378274601868181278556160), (39, 3600803599286874525424052653260800), (40, 3382325909945708814225716077920256)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1002 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12481 ecItem_1002 = true := by
  decide +kernel

@[expose] def ecItem_1003 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [47], [3, 4, 8, 41, 44, 46, 49], [5, 42, 43, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 47, 48, 50, 51, 53, 55, 56], [(42, 1662660499953289920197309356834816), (43, 2440367362254016218682324609400832), (47, 2891925343141453601594795406393344), (48, 2705320712118980539963385348882432), (50, 2793471373489360512826962159337472), (51, 2130760442811291916695619952967680), (53, 2290212756378274601868181278556160), (55, 3600803599286874525424052653260800), (56, 3382325909945708814225716077920256)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1003 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12482 ecItem_1003 = true := by
  decide +kernel

@[expose] def ecItem_1004 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31], [3, 5, 7, 25, 30, 33], [4, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39], [(26, 1856031652743988844761890510864384), (27, 2513091177191899826694244435755008), (29, 2495195961071662665588369791123456), (31, 3145066295577633161437408516898816), (32, 2951135413093272973619167487852544), (34, 3106800451885755035208606743003136), (35, 2210318339848002785993129977708544), (37, 2375220476932915367009403873001472), (39, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1004 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12483 ecItem_1004 = true := by
  decide +kernel

@[expose] def ecItem_1005 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47], [3, 4, 8, 41, 46, 49], [5, 42, 43, 44, 45, 47, 48, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55], [(42, 1856031652743988844761890510864384), (43, 2513091177191899826694244435755008), (45, 2495195961071662665588369791123456), (47, 3145066295577633161437408516898816), (48, 2951135413093272973619167487852544), (50, 3106800451885755035208606743003136), (51, 2210318339848002785993129977708544), (53, 2375220476932915367009403873001472), (55, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1005 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12484 ecItem_1005 = true := by
  decide +kernel

@[expose] def ecItem_1006 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15], [4, 5, 6, 9, 14, 17], [3, 10, 11, 12, 13, 15, 16, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23], [(10, 1856031652743988844761890510864384), (11, 2513091177191899826694244435755008), (13, 2495195961071662665588369791123456), (15, 3145066295577633161437408516898816), (16, 2951135413093272973619167487852544), (18, 3106800451885755035208606743003136), (19, 2210318339848002785993129977708544), (21, 2375220476932915367009403873001472), (23, 4046235892558551485841074166956032)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1006 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12485 ecItem_1006 = true := by
  decide +kernel

@[expose] def ecItem_1007 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [19], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1007 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12486 ecItem_1007 = true := by
  decide +kernel

@[expose] def ecItem_1008 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [35], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1008 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12487 ecItem_1008 = true := by
  decide +kernel

@[expose] def ecItem_1009 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [51], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1009 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12488 ecItem_1009 = true := by
  decide +kernel

@[expose] def ecItem_1010 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [22], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 12244419952375418061118227011862528), (10, 20041269160022165552046523199520768), (13, 18137175859701301354469232253861888), (15, 18092184000684368622339416005804032), (16, 17820494251851575818943973333925888), (17, 31194248463376329645925687025991680), (18, 31778940184304153591441720625594368), (19, 23387251765993100748336924234612736), (21, 23678306266791372299230490837123072), (23, 32310679652085318607089264721133568), (24, 31192967552718992287080868818714624)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1010 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12489 ecItem_1010 = true := by
  decide +kernel

@[expose] def ecItem_1011 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [38], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 12244419952375418061118227011862528), (26, 20041269160022165552046523199520768), (29, 18137175859701301354469232253861888), (31, 18092184000684368622339416005804032), (32, 17820494251851575818943973333925888), (33, 31194248463376329645925687025991680), (34, 31778940184304153591441720625594368), (35, 23387251765993100748336924234612736), (37, 23678306266791372299230490837123072), (39, 32310679652085318607089264721133568), (40, 31192967552718992287080868818714624)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1011 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12490 ecItem_1011 = true := by
  decide +kernel

@[expose] def ecItem_1012 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [54], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12244419952375418061118227011862528), (42, 20041269160022165552046523199520768), (45, 18137175859701301354469232253861888), (47, 18092184000684368622339416005804032), (48, 17820494251851575818943973333925888), (49, 31194248463376329645925687025991680), (50, 31778940184304153591441720625594368), (51, 23387251765993100748336924234612736), (53, 23678306266791372299230490837123072), (55, 32310679652085318607089264721133568), (56, 31192967552718992287080868818714624)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1012 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12491 ecItem_1012 = true := by
  decide +kernel

@[expose] def ecItem_1013 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 21054977402212389326682851377152000), (9, 182772967398543925727633857188986880), (10, 189468393034888602932345717875802112), (11, 129892641683481617778688960252346368), (13, 130428175086879998129923844558815232), (16, 167138054946272892388379417791954944), (17, 246444838365792775994510356896546816), (18, 309069625649563157608315068421767168), (19, 196934323607037002579003272230600704), (21, 197153594761911338029106553560236032), (23, 312140556766209481137665784091246592), (24, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1013 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12492 ecItem_1013 = true := by
  decide +kernel

@[expose] def ecItem_1014 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 21054977402212389326682851377152000), (25, 182772967398543925727633857188986880), (26, 189468393034888602932345717875802112), (27, 129892641683481617778688960252346368), (29, 130428175086879998129923844558815232), (32, 167138054946272892388379417791954944), (33, 246444838365792775994510356896546816), (34, 309069625649563157608315068421767168), (35, 196934323607037002579003272230600704), (37, 197153594761911338029106553560236032), (39, 312140556766209481137665784091246592), (40, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1014 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12493 ecItem_1014 = true := by
  decide +kernel

@[expose] def ecItem_1015 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 21054977402212389326682851377152000), (41, 182772967398543925727633857188986880), (42, 189468393034888602932345717875802112), (43, 129892641683481617778688960252346368), (45, 130428175086879998129923844558815232), (48, 167138054946272892388379417791954944), (49, 246444838365792775994510356896546816), (50, 309069625649563157608315068421767168), (51, 196934323607037002579003272230600704), (53, 197153594761911338029106553560236032), (55, 312140556766209481137665784091246592), (56, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1015 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12494 ecItem_1015 = true := by
  decide +kernel

@[expose] def ecItem_1016 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [29], [3, 5, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1513855102909149019019673566445568), (27, 2169390370422803320639961325109248), (29, 2170228861084117773869130830577664), (31, 2738062077854477375658671707521024), (32, 2512321838108785439183228882649088), (34, 2982147964709859426722364442804224), (35, 2097149137833794717122911163908096), (37, 2283430099414731088076135399948288), (39, 3836675092278733675929881517490176), (40, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_1016 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12495 ecItem_1016 = true := by
  decide +kernel

@[expose] def ecItem_1017 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [45], [3, 4, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1513855102909149019019673566445568), (43, 2169390370422803320639961325109248), (45, 2170228861084117773869130830577664), (47, 2738062077854477375658671707521024), (48, 2512321838108785439183228882649088), (50, 2982147964709859426722364442804224), (51, 2097149137833794717122911163908096), (53, 2283430099414731088076135399948288), (55, 3836675092278733675929881517490176), (56, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_1017 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12496 ecItem_1017 = true := by
  decide +kernel

@[expose] def ecItem_1018 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [13], [4, 5, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1513855102909149019019673566445568), (11, 2169390370422803320639961325109248), (13, 2170228861084117773869130830577664), (15, 2738062077854477375658671707521024), (16, 2512321838108785439183228882649088), (18, 2982147964709859426722364442804224), (19, 2097149137833794717122911163908096), (21, 2283430099414731088076135399948288), (23, 3836675092278733675929881517490176), (24, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_1018 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12497 ecItem_1018 = true := by
  decide +kernel

@[expose] def ecItem_1019 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 4, ⟨41, 42, [8], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (37039894175913248933726507726194624531) (4979208513097110639888681426705193803)⟩)]

private theorem hEC_1019 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12498 ecItem_1019 = true := by
  decide +kernel

@[expose] def ecItem_1020 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 4, ⟨9, 10, [6], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (37039894175913248933726507726194624531) (4979208513097110639888681426705193803)⟩)]

private theorem hEC_1020 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12499 ecItem_1020 = true := by
  decide +kernel

@[expose] def ecItem_1021 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 4, ⟨25, 26, [7], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (37039894175913248933726507726194624531) (4979208513097110639888681426705193803)⟩)]

private theorem hEC_1021 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12500 ecItem_1021 = true := by
  decide +kernel

@[expose] def ecItem_1022 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [29], [3, 5, 7, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1409639529369893439153466062667776), (27, 2177604434144939463567447676682240), (29, 2117301972260966787506653131440128), (31, 2569954213962090408379358090625024), (32, 2451773385386188057012619890917376), (34, 2808170243018262253183207420723200), (35, 1951142419683185956911902281957376), (37, 2136797072919918236451599034613760), (39, 3620509652367837753610987263492096), (40, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1022 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12501 ecItem_1022 = true := by
  decide +kernel

@[expose] def ecItem_1023 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [45], [3, 4, 8, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1409639529369893439153466062667776), (43, 2177604434144939463567447676682240), (45, 2117301972260966787506653131440128), (47, 2569954213962090408379358090625024), (48, 2451773385386188057012619890917376), (50, 2808170243018262253183207420723200), (51, 1951142419683185956911902281957376), (53, 2136797072919918236451599034613760), (55, 3620509652367837753610987263492096), (56, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1023 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12502 ecItem_1023 = true := by
  decide +kernel

@[expose] def ecItem_1024 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [13], [4, 5, 6, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1409639529369893439153466062667776), (11, 2177604434144939463567447676682240), (13, 2117301972260966787506653131440128), (15, 2569954213962090408379358090625024), (16, 2451773385386188057012619890917376), (18, 2808170243018262253183207420723200), (19, 1951142419683185956911902281957376), (21, 2136797072919918236451599034613760), (23, 3620509652367837753610987263492096), (24, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1024 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12503 ecItem_1024 = true := by
  decide +kernel

@[expose] def ecItem_1025 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [29], [3, 5, 7, 25, 33, 34, 35], [4, 26, 27, 28, 29, 30, 31, 32, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1025 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12504 ecItem_1025 = true := by
  decide +kernel

@[expose] def ecItem_1026 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [45], [3, 4, 8, 41, 49, 50, 51], [5, 42, 43, 44, 45, 46, 47, 48, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1026 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12505 ecItem_1026 = true := by
  decide +kernel

@[expose] def ecItem_1027 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [13], [4, 5, 6, 9, 17, 18, 19], [3, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1027 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12506 ecItem_1027 = true := by
  decide +kernel

@[expose] def ecItem_1028 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [40], [3, 5, 7, 25, 26, 27, 33], [4, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1028 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12507 ecItem_1028 = true := by
  decide +kernel

@[expose] def ecItem_1029 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [56], [3, 4, 8, 41, 42, 43, 49], [5, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1029 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12508 ecItem_1029 = true := by
  decide +kernel

@[expose] def ecItem_1030 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [24], [4, 5, 6, 9, 10, 11, 17], [3, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1030 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12509 ecItem_1030 = true := by
  decide +kernel

@[expose] def ecItem_1031 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 20421397390591863726905929559441408), (41, 158182347371054859839965087945195520), (42, 188331117716203991599459195800256512), (43, 123608403288794160543988491223040000), (45, 125298778257750186078898265618644992), (47, 181110325276715433506457318632456192), (48, 169875568646718758088302939326119936), (49, 270725005425423819819893350658473984), (50, 316664680400789432814255415882678272), (51, 204692667218535144621153928672706560), (53, 208349283741092024782830750723473408), (55, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1031 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12510 ecItem_1031 = true := by
  decide +kernel

@[expose] def ecItem_1032 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(6, 20421397390591863726905929559441408), (9, 158182347371054859839965087945195520), (10, 188331117716203991599459195800256512), (11, 123608403288794160543988491223040000), (13, 125298778257750186078898265618644992), (15, 181110325276715433506457318632456192), (16, 169875568646718758088302939326119936), (17, 270725005425423819819893350658473984), (18, 316664680400789432814255415882678272), (19, 204692667218535144621153928672706560), (21, 208349283741092024782830750723473408), (23, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1032 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12511 ecItem_1032 = true := by
  decide +kernel

@[expose] def ecItem_1033 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(7, 20421397390591863726905929559441408), (25, 158182347371054859839965087945195520), (26, 188331117716203991599459195800256512), (27, 123608403288794160543988491223040000), (29, 125298778257750186078898265618644992), (31, 181110325276715433506457318632456192), (32, 169875568646718758088302939326119936), (33, 270725005425423819819893350658473984), (34, 316664680400789432814255415882678272), (35, 204692667218535144621153928672706560), (37, 208349283741092024782830750723473408), (39, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1033 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12512 ecItem_1033 = true := by
  decide +kernel

@[expose] def ecItem_1034 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [29], [3, 5, 7, 25, 26, 33], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1034 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12513 ecItem_1034 = true := by
  decide +kernel

@[expose] def ecItem_1035 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [45], [3, 4, 8, 41, 42, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1035 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12514 ecItem_1035 = true := by
  decide +kernel

@[expose] def ecItem_1036 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [13], [4, 5, 6, 9, 10, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1036 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12515 ecItem_1036 = true := by
  decide +kernel

@[expose] def ecItem_1037 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 4, ⟨8, 43, [44], [5, 41], [8, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1037 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12516 ecItem_1037 = true := by
  decide +kernel

@[expose] def ecItem_1038 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 5, ⟨6, 11, [12], [3, 9], [6, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1038 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12517 ecItem_1038 = true := by
  decide +kernel

@[expose] def ecItem_1039 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 4, ⟨7, 27, [28], [4, 25], [7, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1039 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12518 ecItem_1039 = true := by
  decide +kernel

@[expose] def ecItem_1040 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [20], [4, 5, 6, 9, 15], [3, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1040 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12519 ecItem_1040 = true := by
  decide +kernel

@[expose] def ecItem_1041 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [37], [3, 5, 7, 25, 31, 33], [4, 26, 27, 28, 29, 30, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 34, 35, 37, 39, 40], [(26, 1337792430264196063448881118052352), (27, 2077272455636170789876529866211328), (29, 2039023290204618972171909914951680), (34, 2563064285235126089908076243058688), (35, 1816621520135387117690546699632640), (37, 1986023421009657595536675463757824), (39, 3376820844363183269119003243577344), (40, 3154525236185484473133429577220096)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1041 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12520 ecItem_1041 = true := by
  decide +kernel

@[expose] def ecItem_1042 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [53], [3, 4, 8, 41, 47, 49], [5, 42, 43, 44, 45, 46, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 50, 51, 53, 55, 56], [(42, 1337792430264196063448881118052352), (43, 2077272455636170789876529866211328), (45, 2039023290204618972171909914951680), (50, 2563064285235126089908076243058688), (51, 1816621520135387117690546699632640), (53, 1986023421009657595536675463757824), (55, 3376820844363183269119003243577344), (56, 3154525236185484473133429577220096)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1042 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12521 ecItem_1042 = true := by
  decide +kernel

@[expose] def ecItem_1043 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [21], [4, 5, 6, 9, 15, 17], [3, 10, 11, 12, 13, 14, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 18, 19, 21, 23, 24], [(10, 1337792430264196063448881118052352), (11, 2077272455636170789876529866211328), (13, 2039023290204618972171909914951680), (18, 2563064285235126089908076243058688), (19, 1816621520135387117690546699632640), (21, 1986023421009657595536675463757824), (23, 3376820844363183269119003243577344), (24, 3154525236185484473133429577220096)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1043 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12522 ecItem_1043 = true := by
  decide +kernel

@[expose] def ecItem_1044 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [20], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (184465493738786940453986266860180939) (0)⟩)]

private theorem hEC_1044 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12523 ecItem_1044 = true := by
  decide +kernel

@[expose] def ecItem_1045 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 6, ⟨7, 35, [36], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (184465493738786940453986266860180939) (0)⟩)]

private theorem hEC_1045 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12524 ecItem_1045 = true := by
  decide +kernel

@[expose] def ecItem_1046 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [29], [3, 5, 7, 25, 33, 39], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37], [(26, 1431128137085309739457205562769408), (27, 2109905808268371152320129493106688), (29, 2077885208845383836536959144034304), (31, 2681861580732912824454233314033664), (32, 2472532296415166349033847113383936), (34, 2898446569220155868595626516152320), (35, 1876845449214581909138262554836992), (37, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_1046 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12525 ecItem_1046 = true := by
  decide +kernel

@[expose] def ecItem_1047 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [45], [3, 4, 8, 41, 49, 55], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53], [(42, 1431128137085309739457205562769408), (43, 2109905808268371152320129493106688), (45, 2077885208845383836536959144034304), (47, 2681861580732912824454233314033664), (48, 2472532296415166349033847113383936), (50, 2898446569220155868595626516152320), (51, 1876845449214581909138262554836992), (53, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_1047 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12526 ecItem_1047 = true := by
  decide +kernel

@[expose] def ecItem_1048 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [13], [4, 5, 6, 9, 17, 23], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21], [(10, 1431128137085309739457205562769408), (11, 2109905808268371152320129493106688), (13, 2077885208845383836536959144034304), (15, 2681861580732912824454233314033664), (16, 2472532296415166349033847113383936), (18, 2898446569220155868595626516152320), (19, 1876845449214581909138262554836992), (21, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_1048 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12527 ecItem_1048 = true := by
  decide +kernel

@[expose] def ecItem_1049 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 2, ⟨42, 44, [8], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (175745146147948515898716852179158441836) (5857805728175423720573116530752835546)⟩)]

private theorem hEC_1049 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12528 ecItem_1049 = true := by
  decide +kernel

theorem hEdgeClauseChunk_20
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
    ∀ j, 12479 ≤ j → j < 12529 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12479 + (j - 12479) := by omega
  have hlt : j - 12479 < 50 := by omega
  rw [hsub]
  exact match j - 12479, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12479 ecItem_1000 hEC_1000 12479 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12480 ecItem_1001 hEC_1001 12480 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12481 ecItem_1002 hEC_1002 12481 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12482 ecItem_1003 hEC_1003 12482 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12483 ecItem_1004 hEC_1004 12483 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12484 ecItem_1005 hEC_1005 12484 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12485 ecItem_1006 hEC_1006 12485 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12486 ecItem_1007 hEC_1007 12486 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12487 ecItem_1008 hEC_1008 12487 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12488 ecItem_1009 hEC_1009 12488 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12489 ecItem_1010 hEC_1010 12489 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12490 ecItem_1011 hEC_1011 12490 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12491 ecItem_1012 hEC_1012 12491 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12492 ecItem_1013 hEC_1013 12492 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12493 ecItem_1014 hEC_1014 12493 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12494 ecItem_1015 hEC_1015 12494 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12495 ecItem_1016 hEC_1016 12495 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12496 ecItem_1017 hEC_1017 12496 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12497 ecItem_1018 hEC_1018 12497 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12498 ecItem_1019 hEC_1019 12498 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12499 ecItem_1020 hEC_1020 12499 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12500 ecItem_1021 hEC_1021 12500 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12501 ecItem_1022 hEC_1022 12501 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12502 ecItem_1023 hEC_1023 12502 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12503 ecItem_1024 hEC_1024 12503 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12504 ecItem_1025 hEC_1025 12504 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12505 ecItem_1026 hEC_1026 12505 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12506 ecItem_1027 hEC_1027 12506 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12507 ecItem_1028 hEC_1028 12507 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12508 ecItem_1029 hEC_1029 12508 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12509 ecItem_1030 hEC_1030 12509 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12510 ecItem_1031 hEC_1031 12510 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12511 ecItem_1032 hEC_1032 12511 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12512 ecItem_1033 hEC_1033 12512 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12513 ecItem_1034 hEC_1034 12513 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12514 ecItem_1035 hEC_1035 12514 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12515 ecItem_1036 hEC_1036 12515 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12516 ecItem_1037 hEC_1037 12516 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12517 ecItem_1038 hEC_1038 12517 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12518 ecItem_1039 hEC_1039 12518 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12519 ecItem_1040 hEC_1040 12519 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12520 ecItem_1041 hEC_1041 12520 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12521 ecItem_1042 hEC_1042 12521 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12522 ecItem_1043 hEC_1043 12522 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12523 ecItem_1044 hEC_1044 12523 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12524 ecItem_1045 hEC_1045 12524 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12525 ecItem_1046 hEC_1046 12525 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12526 ecItem_1047 hEC_1047 12526 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12527 ecItem_1048 hEC_1048 12527 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12528 ecItem_1049 hEC_1049 12528 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
