module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_950 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [52], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_950 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8107 ecItem_950 = true := by
  decide +kernel

@[expose] def ecItem_951 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [53], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 393231171672116431563689585278976), (42, 391404273057984373730700098011136), (43, 322132628539141843976836177985536), (45, 325155134776527586084475157610496), (47, 403068332110510649924577455505408), (48, 381035451031811204497408075497472), (49, 326502535655111692558725864751104), (50, 399387231112978017566349114474496), (51, 335237689192648022407353234096128), (53, 333845180200278626277966575828992), (55, 398062179696552523367064696520704), (56, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_951 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8108 ecItem_951 = true := by
  decide +kernel

@[expose] def ecItem_952 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [29], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 393231171672116431563689585278976), (26, 391404273057984373730700098011136), (27, 322132628539141843976836177985536), (29, 325155134776527586084475157610496), (31, 403068332110510649924577455505408), (32, 381035451031811204497408075497472), (33, 326502535655111692558725864751104), (34, 399387231112978017566349114474496), (35, 335237689192648022407353234096128), (37, 333845180200278626277966575828992), (39, 398062179696552523367064696520704), (40, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_952 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8109 ecItem_952 = true := by
  decide +kernel

@[expose] def ecItem_953 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [13], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 393231171672116431563689585278976), (10, 391404273057984373730700098011136), (11, 322132628539141843976836177985536), (13, 325155134776527586084475157610496), (15, 403068332110510649924577455505408), (16, 381035451031811204497408075497472), (17, 326502535655111692558725864751104), (18, 399387231112978017566349114474496), (19, 335237689192648022407353234096128), (21, 333845180200278626277966575828992), (23, 398062179696552523367064696520704), (24, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_953 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8110 ecItem_953 = true := by
  decide +kernel

@[expose] def ecItem_954 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [54], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 395141790488336949929361027366912), (42, 393066692394171809597690109493248), (47, 400416491690899873939156551860224), (48, 382524489665432837765975534206976), (49, 327762035625958753063896568823808), (50, 403387746921373656979167969804288), (51, 335277191518289743978030310621184), (53, 333103074945719045061400728698880), (55, 397066430943247925034168879153152), (56, 381117898331572173543312281567232)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_954 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8111 ecItem_954 = true := by
  decide +kernel

@[expose] def ecItem_955 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [17], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (17396759041782468318444330454637342) (0)⟩)]

private theorem hEC_955 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8112 ecItem_955 = true := by
  decide +kernel

@[expose] def ecItem_956 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [33], [3, 5, 7], [4, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (17396759041782468318444330454637342) (0)⟩)]

private theorem hEC_956 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8113 ecItem_956 = true := by
  decide +kernel

@[expose] def ecItem_957 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [49], [3, 4, 8], [5, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (17396759041782468318444330454637342) (0)⟩)]

private theorem hEC_957 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8114 ecItem_957 = true := by
  decide +kernel

@[expose] def ecItem_958 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [27], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_958 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8115 ecItem_958 = true := by
  decide +kernel

@[expose] def ecItem_959 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [43], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(8, 157990289644848670608274906677248), (41, 10122556343592142344182415092613120), (42, 12679454658110402718037487908814848), (43, 8862410843946629715171036782133248), (45, 8641273502041743418761223277117440), (47, 12580193273520718315840967335215104), (48, 11590681337138095880564259319447552), (51, 10837347722277007786656549465751552), (53, 11160778986138820717334256492216320), (55, 16478004819946660369095550436376576), (56, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_959 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8116 ecItem_959 = true := by
  decide +kernel

@[expose] def ecItem_960 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [11], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_960 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8117 ecItem_960 = true := by
  decide +kernel

@[expose] def ecItem_961 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 47, 51, 52], [3, 4, 8, 41, 42, 49, 50, 54], [5, 43, 44, 45, 46, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (842212840905185585380698830501264) (231321045777625918554361814734658)⟩)]

private theorem hEC_961 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8118 ecItem_961 = true := by
  decide +kernel

@[expose] def ecItem_962 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 17, 18, 22], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (842212840905185585380698830501264) (231321045777625918554361814734658)⟩)]

private theorem hEC_962 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8119 ecItem_962 = true := by
  decide +kernel

@[expose] def ecItem_963 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31, 35, 36], [3, 5, 7, 25, 26, 33, 34, 38], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 39], false, true, false, none, .direct (842212840905185585380698830501264) (231321045777625918554361814734658)⟩)]

private theorem hEC_963 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8120 ecItem_963 = true := by
  decide +kernel

@[expose] def ecItem_964 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [32], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_964 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8121 ecItem_964 = true := by
  decide +kernel

@[expose] def ecItem_965 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [48], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_965 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8122 ecItem_965 = true := by
  decide +kernel

@[expose] def ecItem_966 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [16], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_966 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8123 ecItem_966 = true := by
  decide +kernel

@[expose] def ecItem_967 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [15, 19], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 20], [3, 13, 15, 19, 21, 22, 23, 24], false, true, false, none, .direct (433714608959198845560899364532793) (76530254786428185023958844930306)⟩)]

private theorem hEC_967 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8124 ecItem_967 = true := by
  decide +kernel

@[expose] def ecItem_968 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [31, 35], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 36], [4, 29, 31, 35, 37, 38, 39, 40], false, true, false, none, .direct (433714608959198845560899364532793) (76530254786428185023958844930306)⟩)]

private theorem hEC_968 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8125 ecItem_968 = true := by
  decide +kernel

@[expose] def ecItem_969 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [47, 51], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 52], [5, 45, 47, 51, 53, 54, 55, 56], false, true, false, none, .direct (433714608959198845560899364532793) (76530254786428185023958844930306)⟩)]

private theorem hEC_969 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8126 ecItem_969 = true := by
  decide +kernel

@[expose] def ecItem_970 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [11], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (19749456610334588418771751405698175) (0)⟩)]

private theorem hEC_970 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8127 ecItem_970 = true := by
  decide +kernel

@[expose] def ecItem_971 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [27], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (19749456610334588418771751405698175) (0)⟩)]

private theorem hEC_971 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8128 ecItem_971 = true := by
  decide +kernel

@[expose] def ecItem_972 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [43], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (19749456610334588418771751405698175) (0)⟩)]

private theorem hEC_972 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8129 ecItem_972 = true := by
  decide +kernel

@[expose] def ecItem_973 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43], [3, 4, 44, 46, 52, 54], [5, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 383774980268973561688539602616320), (41, 10564387366493438080840810660626432), (42, 12603037053360987113603585575747584), (43, 9188703843091776283028531661766656), (45, 8935765544075537931222948539006976), (47, 12951906166531528703947728704503808), (48, 11869776092708434987634756985815040), (49, 13921030279759041631236442652934144), (50, 17279503440889027256072808962195456), (51, 11156560913556247430386261518450688), (53, 11353597791801998373180629300805632), (55, 16167253562301535132674331265466368)]⟩, .base⟩)]

private theorem hEC_973 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8130 ecItem_973 = true := by
  decide +kernel

@[expose] def ecItem_974 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (9772870767340813678494597591359851) (0)⟩)]

private theorem hEC_974 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8131 ecItem_974 = true := by
  decide +kernel

@[expose] def ecItem_975 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (9772870767340813678494597591359851) (0)⟩)]

private theorem hEC_975 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8132 ecItem_975 = true := by
  decide +kernel

@[expose] def ecItem_976 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (9772870767340813678494597591359851) (0)⟩)]

private theorem hEC_976 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8133 ecItem_976 = true := by
  decide +kernel

@[expose] def ecItem_977 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 47], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52, 54], [5, 43, 45, 46, 47, 48, 53, 55], false, true, false, none, .direct (408561137654930891849380607541629) (112272592479603326714897192986480)⟩)]

private theorem hEC_977 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8134 ecItem_977 = true := by
  decide +kernel

@[expose] def ecItem_978 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 15], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20, 22], [3, 11, 13, 14, 15, 16, 21, 23], false, true, false, none, .direct (408561137654930891849380607541629) (112272592479603326714897192986480)⟩)]

private theorem hEC_978 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8135 ecItem_978 = true := by
  decide +kernel

@[expose] def ecItem_979 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 31], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36, 38], [4, 27, 29, 30, 31, 32, 37, 39], false, true, false, none, .direct (408561137654930891849380607541629) (112272592479603326714897192986480)⟩)]

private theorem hEC_979 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8136 ecItem_979 = true := by
  decide +kernel

@[expose] def ecItem_980 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (1426641039513033312210311463680853750) (0)⟩)]

private theorem hEC_980 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8137 ecItem_980 = true := by
  decide +kernel

@[expose] def ecItem_981 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (1426641039513033312210311463680853750) (0)⟩)]

private theorem hEC_981 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8138 ecItem_981 = true := by
  decide +kernel

@[expose] def ecItem_982 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (1426641039513033312210311463680853750) (0)⟩)]

private theorem hEC_982 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8139 ecItem_982 = true := by
  decide +kernel

@[expose] def ecItem_983 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (3265109465702123967527651202262537289) (0)⟩)]

private theorem hEC_983 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8140 ecItem_983 = true := by
  decide +kernel

@[expose] def ecItem_984 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (3265109465702123967527651202262537289) (0)⟩)]

private theorem hEC_984 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8141 ecItem_984 = true := by
  decide +kernel

@[expose] def ecItem_985 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (3265109465702123967527651202262537289) (0)⟩)]

private theorem hEC_985 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8142 ecItem_985 = true := by
  decide +kernel

@[expose] def ecItem_986 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1336263555486981013098305739546753422) (0)⟩)]

private theorem hEC_986 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8143 ecItem_986 = true := by
  decide +kernel

@[expose] def ecItem_987 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1336263555486981013098305739546753422) (0)⟩)]

private theorem hEC_987 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8144 ecItem_987 = true := by
  decide +kernel

@[expose] def ecItem_988 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1336263555486981013098305739546753422) (0)⟩)]

private theorem hEC_988 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8145 ecItem_988 = true := by
  decide +kernel

@[expose] def ecItem_989 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 23], [4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20, 22], [3, 13, 14, 15, 16, 21, 23], false, true, false, none, .direct (325395146027473296577978973202247) (89379391554511447405957209296681)⟩)]

private theorem hEC_989 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8146 ecItem_989 = true := by
  decide +kernel

@[expose] def ecItem_990 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 39], [3, 5, 7, 25, 26, 27, 28, 33, 34, 35, 36, 38], [4, 29, 30, 31, 32, 37, 39], false, true, false, none, .direct (325395146027473296577978973202247) (89379391554511447405957209296681)⟩)]

private theorem hEC_990 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8147 ecItem_990 = true := by
  decide +kernel

@[expose] def ecItem_991 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 55], [3, 4, 8, 41, 42, 43, 44, 49, 50, 51, 52, 54], [5, 45, 46, 47, 48, 53, 55], false, true, false, none, .direct (325395146027473296577978973202247) (89379391554511447405957209296681)⟩)]

private theorem hEC_991 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8148 ecItem_991 = true := by
  decide +kernel

@[expose] def ecItem_992 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 31, 36], [3, 5, 7, 25, 26, 28, 33, 34, 35, 38], [4, 27, 29, 30, 31, 32, 36, 37, 39], false, true, false, none, .direct (548316407960266764948058312471175) (150610594748507573212208022327024)⟩)]

private theorem hEC_992 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8149 ecItem_992 = true := by
  decide +kernel

@[expose] def ecItem_993 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 47, 52], [3, 4, 8, 41, 42, 44, 49, 50, 51, 54], [5, 43, 45, 46, 47, 48, 52, 53, 55], false, true, false, none, .direct (548316407960266764948058312471175) (150610594748507573212208022327024)⟩)]

private theorem hEC_993 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8150 ecItem_993 = true := by
  decide +kernel

@[expose] def ecItem_994 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 15, 20], [4, 5, 6, 9, 10, 12, 17, 18, 19, 22], [3, 11, 13, 14, 15, 16, 20, 21, 23], false, true, false, none, .direct (548316407960266764948058312471175) (150610594748507573212208022327024)⟩)]

private theorem hEC_994 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8151 ecItem_994 = true := by
  decide +kernel

@[expose] def ecItem_995 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [32], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_995 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8152 ecItem_995 = true := by
  decide +kernel

@[expose] def ecItem_996 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [48], [3, 4, 8, 41], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_996 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8153 ecItem_996 = true := by
  decide +kernel

@[expose] def ecItem_997 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [16], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_997 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8154 ecItem_997 = true := by
  decide +kernel

@[expose] def ecItem_998 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20], [3, 11, 14, 15, 16, 21, 22, 23, 24], false, true, false, none, .direct (489096975439209933718880301046538) (123975858422546517220713115740574)⟩)]

private theorem hEC_998 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8155 ecItem_998 = true := by
  decide +kernel

@[expose] def ecItem_999 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36], [4, 27, 30, 31, 32, 37, 38, 39, 40], false, true, false, none, .direct (489096975439209933718880301046538) (123975858422546517220713115740574)⟩)]

private theorem hEC_999 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8156 ecItem_999 = true := by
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
    ∀ j, 8107 ≤ j → j < 8157 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8107 + (j - 8107) := by omega
  have hlt : j - 8107 < 50 := by omega
  rw [hsub]
  exact match j - 8107, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8107 ecItem_950 hEC_950 8107 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8108 ecItem_951 hEC_951 8108 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8109 ecItem_952 hEC_952 8109 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8110 ecItem_953 hEC_953 8110 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8111 ecItem_954 hEC_954 8111 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8112 ecItem_955 hEC_955 8112 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8113 ecItem_956 hEC_956 8113 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8114 ecItem_957 hEC_957 8114 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8115 ecItem_958 hEC_958 8115 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8116 ecItem_959 hEC_959 8116 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8117 ecItem_960 hEC_960 8117 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8118 ecItem_961 hEC_961 8118 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8119 ecItem_962 hEC_962 8119 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8120 ecItem_963 hEC_963 8120 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8121 ecItem_964 hEC_964 8121 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8122 ecItem_965 hEC_965 8122 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8123 ecItem_966 hEC_966 8123 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8124 ecItem_967 hEC_967 8124 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8125 ecItem_968 hEC_968 8125 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8126 ecItem_969 hEC_969 8126 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8127 ecItem_970 hEC_970 8127 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8128 ecItem_971 hEC_971 8128 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8129 ecItem_972 hEC_972 8129 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8130 ecItem_973 hEC_973 8130 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8131 ecItem_974 hEC_974 8131 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8132 ecItem_975 hEC_975 8132 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8133 ecItem_976 hEC_976 8133 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8134 ecItem_977 hEC_977 8134 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8135 ecItem_978 hEC_978 8135 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8136 ecItem_979 hEC_979 8136 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8137 ecItem_980 hEC_980 8137 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8138 ecItem_981 hEC_981 8138 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8139 ecItem_982 hEC_982 8139 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8140 ecItem_983 hEC_983 8140 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8141 ecItem_984 hEC_984 8141 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8142 ecItem_985 hEC_985 8142 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8143 ecItem_986 hEC_986 8143 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8144 ecItem_987 hEC_987 8144 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8145 ecItem_988 hEC_988 8145 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8146 ecItem_989 hEC_989 8146 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8147 ecItem_990 hEC_990 8147 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8148 ecItem_991 hEC_991 8148 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8149 ecItem_992 hEC_992 8149 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8150 ecItem_993 hEC_993 8150 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8151 ecItem_994 hEC_994 8151 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8152 ecItem_995 hEC_995 8152 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8153 ecItem_996 hEC_996 8153 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8154 ecItem_997 hEC_997 8154 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8155 ecItem_998 hEC_998 8155 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8156 ecItem_999 hEC_999 8156 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
