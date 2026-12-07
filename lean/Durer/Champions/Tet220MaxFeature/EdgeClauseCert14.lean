module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_700 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (1253256083931881076142400897545791980) (346565112613843115796838128400766085)⟩)]

private theorem hEC_700 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7857 ecItem_700 = true := by
  decide +kernel

@[expose] def ecItem_701 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(106, 4, ⟨18, 6, [24], [3], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_701 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7858 ecItem_701 = true := by
  decide +kernel

@[expose] def ecItem_702 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(155, 4, ⟨34, 7, [40], [4], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_702 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7859 ecItem_702 = true := by
  decide +kernel

@[expose] def ecItem_703 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(202, 4, ⟨50, 8, [56], [5], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_703 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7860 ecItem_703 = true := by
  decide +kernel

@[expose] def ecItem_704 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [18], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .base⟩)]

private theorem hEC_704 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7861 ecItem_704 = true := by
  decide +kernel

@[expose] def ecItem_705 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [34], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .base⟩)]

private theorem hEC_705 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7862 ecItem_705 = true := by
  decide +kernel

@[expose] def ecItem_706 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [50], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .base⟩)]

private theorem hEC_706 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7863 ecItem_706 = true := by
  decide +kernel

@[expose] def ecItem_707 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [10], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (290242103729026011377420965670651101) (0)⟩)]

private theorem hEC_707 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7864 ecItem_707 = true := by
  decide +kernel

@[expose] def ecItem_708 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [26], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (290242103729026011377420965670651101) (0)⟩)]

private theorem hEC_708 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7865 ecItem_708 = true := by
  decide +kernel

@[expose] def ecItem_709 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [42], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (290242103729026011377420965670651101) (0)⟩)]

private theorem hEC_709 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7866 ecItem_709 = true := by
  decide +kernel

@[expose] def ecItem_710 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 2, ⟨21, 20, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (105996410630098376518903281542318894924) (1585665387483970660766158629503236)⟩)]

private theorem hEC_710 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7867 ecItem_710 = true := by
  decide +kernel

@[expose] def ecItem_711 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(169, 2, ⟨37, 36, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (105996466062082374183732890113169217808) (1585666219247787045819475190384061)⟩)]

private theorem hEC_711 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7868 ecItem_711 = true := by
  decide +kernel

@[expose] def ecItem_712 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [32], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 393231171672116431563689585278976), (26, 391404273057984373730700098011136), (27, 322132628539141843976836177985536), (29, 325155134776527586084475157610496), (31, 403068332110510649924577455505408), (32, 381035451031811204497408075497472), (33, 326502535655111692558725864751104), (34, 399387231112978017566349114474496), (35, 335237689192648022407353234096128), (37, 333845180200278626277966575828992), (39, 398062179696552523367064696520704), (40, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_712 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7869 ecItem_712 = true := by
  decide +kernel

@[expose] def ecItem_713 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [48], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 393231171672116431563689585278976), (42, 391404273057984373730700098011136), (43, 322132628539141843976836177985536), (45, 325155134776527586084475157610496), (47, 403068332110510649924577455505408), (48, 381035451031811204497408075497472), (49, 326502535655111692558725864751104), (50, 399387231112978017566349114474496), (51, 335237689192648022407353234096128), (53, 333845180200278626277966575828992), (55, 398062179696552523367064696520704), (56, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_713 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7870 ecItem_713 = true := by
  decide +kernel

@[expose] def ecItem_714 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [16], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 393231171672116431563689585278976), (10, 391404273057984373730700098011136), (11, 322132628539141843976836177985536), (13, 325155134776527586084475157610496), (15, 403068332110510649924577455505408), (16, 381035451031811204497408075497472), (17, 326502535655111692558725864751104), (18, 399387231112978017566349114474496), (19, 335237689192648022407353234096128), (21, 333845180200278626277966575828992), (23, 398062179696552523367064696520704), (24, 382513754305707557271653935218688)]⟩, .base⟩)]

private theorem hEC_714 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7871 ecItem_714 = true := by
  decide +kernel

@[expose] def ecItem_715 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [28], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_715 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7872 ecItem_715 = true := by
  decide +kernel

@[expose] def ecItem_716 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [12], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_716 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7873 ecItem_716 = true := by
  decide +kernel

@[expose] def ecItem_717 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(158, 6, ⟨34, 37, [36], [4, 7], [33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (1379030178962146119805780619569733032) (0)⟩)]

private theorem hEC_717 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7874 ecItem_717 = true := by
  decide +kernel

@[expose] def ecItem_718 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 6, ⟨50, 53, [52], [5, 8], [49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (1379030178962146119805780619569733032) (0)⟩)]

private theorem hEC_718 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7875 ecItem_718 = true := by
  decide +kernel

@[expose] def ecItem_719 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 6, ⟨18, 21, [20], [3, 6], [17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (1379030178962146119805780619569733032) (0)⟩)]

private theorem hEC_719 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7876 ecItem_719 = true := by
  decide +kernel

@[expose] def ecItem_720 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [19], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_720 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7877 ecItem_720 = true := by
  decide +kernel

@[expose] def ecItem_721 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [35], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_721 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7878 ecItem_721 = true := by
  decide +kernel

@[expose] def ecItem_722 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [51], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_722 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7879 ecItem_722 = true := by
  decide +kernel

@[expose] def ecItem_723 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [23], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_723 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7880 ecItem_723 = true := by
  decide +kernel

@[expose] def ecItem_724 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [39], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_724 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7881 ecItem_724 = true := by
  decide +kernel

@[expose] def ecItem_725 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [55], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_725 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7882 ecItem_725 = true := by
  decide +kernel

@[expose] def ecItem_726 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_726 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7883 ecItem_726 = true := by
  decide +kernel

@[expose] def ecItem_727 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_727 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7884 ecItem_727 = true := by
  decide +kernel

@[expose] def ecItem_728 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_728 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7885 ecItem_728 = true := by
  decide +kernel

@[expose] def ecItem_729 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [51], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 56], [(8, 193542447847234983012477517692928), (41, 10286809642589579507623545291145216), (42, 12264011540246977127888950506029056), (43, 9093643045743871632836308672446464), (45, 8862019467383562393679575853826048), (47, 12713690630257130057115543384621056), (48, 11623851292038131664499402912825344), (50, 17098770569112283214112440759353344), (51, 11059145359029467422850957008961536), (53, 11232967205768738410661448163262464), (56, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_729 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7886 ecItem_729 = true := by
  decide +kernel

@[expose] def ecItem_730 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [19], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 24], [(6, 193542447847234983012477517692928), (9, 10286809642589579507623545291145216), (10, 12264011540246977127888950506029056), (11, 9093643045743871632836308672446464), (13, 8862019467383562393679575853826048), (15, 12713690630257130057115543384621056), (16, 11623851292038131664499402912825344), (18, 17098770569112283214112440759353344), (19, 11059145359029467422850957008961536), (21, 11232967205768738410661448163262464), (24, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_730 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7887 ecItem_730 = true := by
  decide +kernel

@[expose] def ecItem_731 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [35], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 40], [(7, 193542447847234983012477517692928), (25, 10286809642589579507623545291145216), (26, 12264011540246977127888950506029056), (27, 9093643045743871632836308672446464), (29, 8862019467383562393679575853826048), (31, 12713690630257130057115543384621056), (32, 11623851292038131664499402912825344), (34, 17098770569112283214112440759353344), (35, 11059145359029467422850957008961536), (37, 11232967205768738410661448163262464), (40, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_731 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7888 ecItem_731 = true := by
  decide +kernel

@[expose] def ecItem_732 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [21], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 391570216866112081180411715125248), (10, 390684827011590227252780562644992), (13, 325069522157842352700695024500736), (15, 401383592235158782020952277385216), (16, 379666623091841596858814018093056), (17, 325076056141546509098511113388032), (18, 398481307508105510496733705011200), (19, 334419446691140261973329096736768), (21, 332994101357119972332790251257856), (23, 396275114399629403133283261218816), (24, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_732 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7889 ecItem_732 = true := by
  decide +kernel

@[expose] def ecItem_733 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [37], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 391570216866112081180411715125248), (26, 390684827011590227252780562644992), (29, 325069522157842352700695024500736), (31, 401383592235158782020952277385216), (32, 379666623091841596858814018093056), (33, 325076056141546509098511113388032), (34, 398481307508105510496733705011200), (35, 334419446691140261973329096736768), (37, 332994101357119972332790251257856), (39, 396275114399629403133283261218816), (40, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_733 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7890 ecItem_733 = true := by
  decide +kernel

@[expose] def ecItem_734 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [53], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 391570216866112081180411715125248), (42, 390684827011590227252780562644992), (45, 325069522157842352700695024500736), (47, 401383592235158782020952277385216), (48, 379666623091841596858814018093056), (49, 325076056141546509098511113388032), (50, 398481307508105510496733705011200), (51, 334419446691140261973329096736768), (53, 332994101357119972332790251257856), (55, 396275114399629403133283261218816), (56, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_734 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7891 ecItem_734 = true := by
  decide +kernel

@[expose] def ecItem_735 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [35], [3, 5, 7, 36], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_735 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7892 ecItem_735 = true := by
  decide +kernel

@[expose] def ecItem_736 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [51], [3, 4, 8, 52], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_736 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7893 ecItem_736 = true := by
  decide +kernel

@[expose] def ecItem_737 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [19], [4, 5, 6, 20], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_737 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7894 ecItem_737 = true := by
  decide +kernel

@[expose] def ecItem_738 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [44], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 56], [(8, 193542447847234983012477517692928), (41, 10286809642589579507623545291145216), (42, 12264011540246977127888950506029056), (43, 9093643045743871632836308672446464), (45, 8862019467383562393679575853826048), (47, 12713690630257130057115543384621056), (48, 11623851292038131664499402912825344), (50, 17098770569112283214112440759353344), (51, 11059145359029467422850957008961536), (53, 11232967205768738410661448163262464), (56, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_738 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7895 ecItem_738 = true := by
  decide +kernel

@[expose] def ecItem_739 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [12], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 24], [(6, 193542447847234983012477517692928), (9, 10286809642589579507623545291145216), (10, 12264011540246977127888950506029056), (11, 9093643045743871632836308672446464), (13, 8862019467383562393679575853826048), (15, 12713690630257130057115543384621056), (16, 11623851292038131664499402912825344), (18, 17098770569112283214112440759353344), (19, 11059145359029467422850957008961536), (21, 11232967205768738410661448163262464), (24, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_739 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7896 ecItem_739 = true := by
  decide +kernel

@[expose] def ecItem_740 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [28], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 40], [(7, 193542447847234983012477517692928), (25, 10286809642589579507623545291145216), (26, 12264011540246977127888950506029056), (27, 9093643045743871632836308672446464), (29, 8862019467383562393679575853826048), (31, 12713690630257130057115543384621056), (32, 11623851292038131664499402912825344), (34, 17098770569112283214112440759353344), (35, 11059145359029467422850957008961536), (37, 11232967205768738410661448163262464), (40, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_740 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7897 ecItem_740 = true := by
  decide +kernel

@[expose] def ecItem_741 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [50], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_741 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7898 ecItem_741 = true := by
  decide +kernel

@[expose] def ecItem_742 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [18], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_742 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7899 ecItem_742 = true := by
  decide +kernel

@[expose] def ecItem_743 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [34], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_743 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7900 ecItem_743 = true := by
  decide +kernel

@[expose] def ecItem_744 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [51], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 253324836836871689124400943071232), (42, 13056413733199598534189059946840064), (43, 9113615870087281410862120043544576), (45, 9308964729981349454052803947266048), (47, 12396373672263022930471542948102144), (48, 11093280137255596464231768129536000), (49, 13136611327196097844391484174893056), (50, 15925352345827179659044175386509312), (51, 10903609024341545473309108363853824), (53, 10620724152617842045361619914981376), (55, 16587367881515020931918635143790592), (56, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_744 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7901 ecItem_744 = true := by
  decide +kernel

@[expose] def ecItem_745 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [19], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 253324836836871689124400943071232), (10, 13056413733199598534189059946840064), (11, 9113615870087281410862120043544576), (13, 9308964729981349454052803947266048), (15, 12396373672263022930471542948102144), (16, 11093280137255596464231768129536000), (17, 13136611327196097844391484174893056), (18, 15925352345827179659044175386509312), (19, 10903609024341545473309108363853824), (21, 10620724152617842045361619914981376), (23, 16587367881515020931918635143790592), (24, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_745 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7902 ecItem_745 = true := by
  decide +kernel

@[expose] def ecItem_746 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [35], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 253324836836871689124400943071232), (26, 13056413733199598534189059946840064), (27, 9113615870087281410862120043544576), (29, 9308964729981349454052803947266048), (31, 12396373672263022930471542948102144), (32, 11093280137255596464231768129536000), (33, 13136611327196097844391484174893056), (34, 15925352345827179659044175386509312), (35, 10903609024341545473309108363853824), (37, 10620724152617842045361619914981376), (39, 16587367881515020931918635143790592), (40, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_746 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7903 ecItem_746 = true := by
  decide +kernel

@[expose] def ecItem_747 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [44], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 253324836836871689124400943071232), (42, 13056413733199598534189059946840064), (43, 9113615870087281410862120043544576), (45, 9308964729981349454052803947266048), (47, 12396373672263022930471542948102144), (48, 11093280137255596464231768129536000), (49, 13136611327196097844391484174893056), (50, 15925352345827179659044175386509312), (51, 10903609024341545473309108363853824), (53, 10620724152617842045361619914981376), (55, 16587367881515020931918635143790592), (56, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_747 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7904 ecItem_747 = true := by
  decide +kernel

@[expose] def ecItem_748 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [12], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 253324836836871689124400943071232), (10, 13056413733199598534189059946840064), (11, 9113615870087281410862120043544576), (13, 9308964729981349454052803947266048), (15, 12396373672263022930471542948102144), (16, 11093280137255596464231768129536000), (17, 13136611327196097844391484174893056), (18, 15925352345827179659044175386509312), (19, 10903609024341545473309108363853824), (21, 10620724152617842045361619914981376), (23, 16587367881515020931918635143790592), (24, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_748 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7905 ecItem_748 = true := by
  decide +kernel

@[expose] def ecItem_749 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [28], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 253324836836871689124400943071232), (26, 13056413733199598534189059946840064), (27, 9113615870087281410862120043544576), (29, 9308964729981349454052803947266048), (31, 12396373672263022930471542948102144), (32, 11093280137255596464231768129536000), (33, 13136611327196097844391484174893056), (34, 15925352345827179659044175386509312), (35, 10903609024341545473309108363853824), (37, 10620724152617842045361619914981376), (39, 16587367881515020931918635143790592), (40, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_749 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7906 ecItem_749 = true := by
  decide +kernel

theorem hEdgeClauseChunk_14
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
    ∀ j, 7857 ≤ j → j < 7907 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7857 + (j - 7857) := by omega
  have hlt : j - 7857 < 50 := by omega
  rw [hsub]
  exact match j - 7857, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7857 ecItem_700 hEC_700 7857 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7858 ecItem_701 hEC_701 7858 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7859 ecItem_702 hEC_702 7859 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7860 ecItem_703 hEC_703 7860 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7861 ecItem_704 hEC_704 7861 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7862 ecItem_705 hEC_705 7862 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7863 ecItem_706 hEC_706 7863 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7864 ecItem_707 hEC_707 7864 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7865 ecItem_708 hEC_708 7865 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7866 ecItem_709 hEC_709 7866 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7867 ecItem_710 hEC_710 7867 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7868 ecItem_711 hEC_711 7868 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7869 ecItem_712 hEC_712 7869 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7870 ecItem_713 hEC_713 7870 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7871 ecItem_714 hEC_714 7871 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7872 ecItem_715 hEC_715 7872 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7873 ecItem_716 hEC_716 7873 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7874 ecItem_717 hEC_717 7874 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7875 ecItem_718 hEC_718 7875 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7876 ecItem_719 hEC_719 7876 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7877 ecItem_720 hEC_720 7877 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7878 ecItem_721 hEC_721 7878 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7879 ecItem_722 hEC_722 7879 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7880 ecItem_723 hEC_723 7880 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7881 ecItem_724 hEC_724 7881 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7882 ecItem_725 hEC_725 7882 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7883 ecItem_726 hEC_726 7883 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7884 ecItem_727 hEC_727 7884 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7885 ecItem_728 hEC_728 7885 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7886 ecItem_729 hEC_729 7886 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7887 ecItem_730 hEC_730 7887 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7888 ecItem_731 hEC_731 7888 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7889 ecItem_732 hEC_732 7889 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7890 ecItem_733 hEC_733 7890 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7891 ecItem_734 hEC_734 7891 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7892 ecItem_735 hEC_735 7892 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7893 ecItem_736 hEC_736 7893 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7894 ecItem_737 hEC_737 7894 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7895 ecItem_738 hEC_738 7895 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7896 ecItem_739 hEC_739 7896 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7897 ecItem_740 hEC_740 7897 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7898 ecItem_741 hEC_741 7898 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7899 ecItem_742 hEC_742 7899 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7900 ecItem_743 hEC_743 7900 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7901 ecItem_744 hEC_744 7901 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7902 ecItem_745 hEC_745 7902 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7903 ecItem_746 hEC_746 7903 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7904 ecItem_747 hEC_747 7904 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7905 ecItem_748 hEC_748 7905 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7906 ecItem_749 hEC_749 7906 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
