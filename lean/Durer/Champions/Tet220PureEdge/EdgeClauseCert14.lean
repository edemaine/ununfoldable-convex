module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_700 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(233, 2, ⟨50, 54, [56], [5, 8, 49], [50, 51, 52, 53, 55, 56], false, true, false, none, .direct (95596089316075098819887292280116161) (0)⟩)]

private theorem hEC_700 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12179 ecItem_700 = true := by
  decide +kernel

@[expose] def ecItem_701 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [28], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_701 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12180 ecItem_701 = true := by
  decide +kernel

@[expose] def ecItem_702 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [44], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_702 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12181 ecItem_702 = true := by
  decide +kernel

@[expose] def ecItem_703 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [19], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_703 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12182 ecItem_703 = true := by
  decide +kernel

@[expose] def ecItem_704 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [35], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_704 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12183 ecItem_704 = true := by
  decide +kernel

@[expose] def ecItem_705 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [51], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_705 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12184 ecItem_705 = true := by
  decide +kernel

@[expose] def ecItem_706 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [6], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (11513815150665376956334282693947662633) (7205390220858631387313287848375943380)⟩)]

private theorem hEC_706 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12185 ecItem_706 = true := by
  decide +kernel

@[expose] def ecItem_707 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [7], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (11513815150665376956334282693947662633) (7205390220858631387313287848375943380)⟩)]

private theorem hEC_707 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12186 ecItem_707 = true := by
  decide +kernel

@[expose] def ecItem_708 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [8], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (11513815150665376956334282693947662633) (7205390220858631387313287848375943380)⟩)]

private theorem hEC_708 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12187 ecItem_708 = true := by
  decide +kernel

@[expose] def ecItem_709 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [51], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_709 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12188 ecItem_709 = true := by
  decide +kernel

@[expose] def ecItem_710 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [19], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_710 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12189 ecItem_710 = true := by
  decide +kernel

@[expose] def ecItem_711 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [35], [3, 5, 7, 27], [4, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_711 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12190 ecItem_711 = true := by
  decide +kernel

@[expose] def ecItem_712 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [20], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_712 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12191 ecItem_712 = true := by
  decide +kernel

@[expose] def ecItem_713 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [52], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[43, 47, 48, 51, 53, 55, 56], [(43, 536397496177022029582836965572608), (47, 684812485532857797862936687935488), (48, 666383867097798403297227241947136), (51, 472939213030524718924548464967680), (53, 484295672208508939209309182492672), (55, 773549412057858354873367284154368), (56, 733847360591590508082948875485184)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_713 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12192 ecItem_713 = true := by
  decide +kernel

@[expose] def ecItem_714 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [20], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[11, 15, 16, 19, 21, 23, 24], [(11, 536397496177022029582836965572608), (15, 684812485532857797862936687935488), (16, 666383867097798403297227241947136), (19, 472939213030524718924548464967680), (21, 484295672208508939209309182492672), (23, 773549412057858354873367284154368), (24, 733847360591590508082948875485184)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_714 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12193 ecItem_714 = true := by
  decide +kernel

@[expose] def ecItem_715 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [36], [3, 5, 7, 25, 26, 28, 30, 33, 34], [4, 27, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[27, 31, 32, 35, 37, 39, 40], [(27, 536397496177022029582836965572608), (31, 684812485532857797862936687935488), (32, 666383867097798403297227241947136), (35, 472939213030524718924548464967680), (37, 484295672208508939209309182492672), (39, 773549412057858354873367284154368), (40, 733847360591590508082948875485184)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_715 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12194 ecItem_715 = true := by
  decide +kernel

@[expose] def ecItem_716 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51], [5, 43, 46, 48, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_716 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12195 ecItem_716 = true := by
  decide +kernel

@[expose] def ecItem_717 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19], [3, 11, 14, 16, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_717 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12196 ecItem_717 = true := by
  decide +kernel

@[expose] def ecItem_718 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35], [4, 27, 30, 32, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_718 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12197 ecItem_718 = true := by
  decide +kernel

@[expose] def ecItem_719 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [20], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_719 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12198 ecItem_719 = true := by
  decide +kernel

@[expose] def ecItem_720 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [52], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_720 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12199 ecItem_720 = true := by
  decide +kernel

@[expose] def ecItem_721 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [20], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_721 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12200 ecItem_721 = true := by
  decide +kernel

@[expose] def ecItem_722 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [48], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 56], [(42, 1432630710608363190683952736108544), (43, 2109393912143914500095469437321216), (45, 2074229201618997921511485141417984), (47, 2685425220304394389598009175310336), (48, 2479047876205303238394145490862080), (50, 2902946336221594870664699058323456), (51, 1876918541091743255176912843046912), (53, 2053207569416515378564116032520192), (56, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_722 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12201 ecItem_722 = true := by
  decide +kernel

@[expose] def ecItem_723 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [16], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 24], [(10, 1432630710608363190683952736108544), (11, 2109393912143914500095469437321216), (13, 2074229201618997921511485141417984), (15, 2685425220304394389598009175310336), (16, 2479047876205303238394145490862080), (18, 2902946336221594870664699058323456), (19, 1876918541091743255176912843046912), (21, 2053207569416515378564116032520192), (24, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_723 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12202 ecItem_723 = true := by
  decide +kernel

@[expose] def ecItem_724 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [32], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 40], [(26, 1432630710608363190683952736108544), (27, 2109393912143914500095469437321216), (29, 2074229201618997921511485141417984), (31, 2685425220304394389598009175310336), (32, 2479047876205303238394145490862080), (34, 2902946336221594870664699058323456), (35, 1876918541091743255176912843046912), (37, 2053207569416515378564116032520192), (40, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_724 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12203 ecItem_724 = true := by
  decide +kernel

@[expose] def ecItem_725 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [29], [5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_725 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12204 ecItem_725 = true := by
  decide +kernel

@[expose] def ecItem_726 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [45], [3, 8, 41, 42, 49, 50], [5, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_726 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12205 ecItem_726 = true := by
  decide +kernel

@[expose] def ecItem_727 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [13], [4, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_727 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12206 ecItem_727 = true := by
  decide +kernel

@[expose] def ecItem_728 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [44], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_728 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12207 ecItem_728 = true := by
  decide +kernel

@[expose] def ecItem_729 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_729 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12208 ecItem_729 = true := by
  decide +kernel

@[expose] def ecItem_730 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [28], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_730 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12209 ecItem_730 = true := by
  decide +kernel

@[expose] def ecItem_731 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [32], [5, 7, 25, 26, 33], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[27, 29, 31, 32, 34, 35, 37, 39, 40], [(27, 1408175799171371038943381660106752), (29, 1423613021424655131836041951969280), (31, 1945672165900572784344493641957376), (32, 1849127184642045872799237344854016), (34, 933354017456814507078894739259392), (35, 1051236760002379903761358677606400), (37, 1056357196162240956908497516101632), (39, 1356696615391190587953067793055744), (40, 1256771797263531233631433870278656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_731 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12210 ecItem_731 = true := by
  decide +kernel

@[expose] def ecItem_732 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [48], [3, 8, 41, 42, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[43, 45, 47, 48, 50, 51, 53, 55, 56], [(43, 1408175799171371038943381660106752), (45, 1423613021424655131836041951969280), (47, 1945672165900572784344493641957376), (48, 1849127184642045872799237344854016), (50, 933354017456814507078894739259392), (51, 1051236760002379903761358677606400), (53, 1056357196162240956908497516101632), (55, 1356696615391190587953067793055744), (56, 1256771797263531233631433870278656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_732 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12211 ecItem_732 = true := by
  decide +kernel

@[expose] def ecItem_733 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [16], [4, 6, 9, 10, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[11, 13, 15, 16, 18, 19, 21, 23, 24], [(11, 1408175799171371038943381660106752), (13, 1423613021424655131836041951969280), (15, 1945672165900572784344493641957376), (16, 1849127184642045872799237344854016), (18, 933354017456814507078894739259392), (19, 1051236760002379903761358677606400), (21, 1056357196162240956908497516101632), (23, 1356696615391190587953067793055744), (24, 1256771797263531233631433870278656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_733 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12212 ecItem_733 = true := by
  decide +kernel

@[expose] def ecItem_734 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_734 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12213 ecItem_734 = true := by
  decide +kernel

@[expose] def ecItem_735 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [30], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_735 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12214 ecItem_735 = true := by
  decide +kernel

@[expose] def ecItem_736 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(114, 4, ⟨18, 6, [21], [3, 17], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (66077571173989003900918207909139684) (0)⟩)]

private theorem hEC_736 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12215 ecItem_736 = true := by
  decide +kernel

@[expose] def ecItem_737 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 4, ⟨34, 7, [37], [4, 33], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (66077571173989003900918207909139684) (0)⟩)]

private theorem hEC_737 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12216 ecItem_737 = true := by
  decide +kernel

@[expose] def ecItem_738 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(229, 4, ⟨50, 8, [53], [5, 49], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (66077571173989003900918207909139684) (0)⟩)]

private theorem hEC_738 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12217 ecItem_738 = true := by
  decide +kernel

@[expose] def ecItem_739 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [33], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 19248798239176044655226147575955456), (25, 179151738531250384345230871390846976), (27, 127966952683462929887726545569579008), (29, 129356670134020376304405396039139328), (31, 190671458026256676498879453203529728), (32, 176038066983735555480233261580419072), (33, 241105753952581204929842075697938432), (34, 310811372221464522805381475420078080), (35, 192134890445601817850927657573679104), (37, 199420002687479420088683042864889856), (39, 309626417815348151935637604446240768), (40, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_739 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12218 ecItem_739 = true := by
  decide +kernel

@[expose] def ecItem_740 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [49], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 19248798239176044655226147575955456), (41, 179151738531250384345230871390846976), (43, 127966952683462929887726545569579008), (45, 129356670134020376304405396039139328), (47, 190671458026256676498879453203529728), (48, 176038066983735555480233261580419072), (49, 241105753952581204929842075697938432), (50, 310811372221464522805381475420078080), (51, 192134890445601817850927657573679104), (53, 199420002687479420088683042864889856), (55, 309626417815348151935637604446240768), (56, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_740 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12219 ecItem_740 = true := by
  decide +kernel

@[expose] def ecItem_741 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [17], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 19248798239176044655226147575955456), (9, 179151738531250384345230871390846976), (11, 127966952683462929887726545569579008), (13, 129356670134020376304405396039139328), (15, 190671458026256676498879453203529728), (16, 176038066983735555480233261580419072), (17, 241105753952581204929842075697938432), (18, 310811372221464522805381475420078080), (19, 192134890445601817850927657573679104), (21, 199420002687479420088683042864889856), (23, 309626417815348151935637604446240768), (24, 299176874009294662357490996195885056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_741 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12220 ecItem_741 = true := by
  decide +kernel

@[expose] def ecItem_742 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [27], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_742 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12221 ecItem_742 = true := by
  decide +kernel

@[expose] def ecItem_743 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [43], [3, 4, 8, 41], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_743 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12222 ecItem_743 = true := by
  decide +kernel

@[expose] def ecItem_744 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [11], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_744 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12223 ecItem_744 = true := by
  decide +kernel

@[expose] def ecItem_745 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [28], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 6356983806437683169537987000139776), (27, 113555237684906877865217476565925888), (29, 115483320975738421240105314849652736), (31, 179619759947721936596550851846209536), (32, 164771922920514625958668442148012032), (33, 213320522864112598627671000932679680), (34, 283118568098993441084987705693044736), (35, 172258886437063683393561130583457792), (37, 179044573994267210747487595924553728), (39, 281987288294997845843681496254119936), (40, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_745 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12224 ecItem_745 = true := by
  decide +kernel

@[expose] def ecItem_746 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [44], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 6356983806437683169537987000139776), (43, 113555237684906877865217476565925888), (45, 115483320975738421240105314849652736), (47, 179619759947721936596550851846209536), (48, 164771922920514625958668442148012032), (49, 213320522864112598627671000932679680), (50, 283118568098993441084987705693044736), (51, 172258886437063683393561130583457792), (53, 179044573994267210747487595924553728), (55, 281987288294997845843681496254119936), (56, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_746 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12225 ecItem_746 = true := by
  decide +kernel

@[expose] def ecItem_747 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [38], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_747 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12226 ecItem_747 = true := by
  decide +kernel

@[expose] def ecItem_748 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [54], [3, 4, 8, 41], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_748 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12227 ecItem_748 = true := by
  decide +kernel

@[expose] def ecItem_749 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [22], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_749 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12228 ecItem_749 = true := by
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
    ∀ j, 12179 ≤ j → j < 12229 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12179 + (j - 12179) := by omega
  have hlt : j - 12179 < 50 := by omega
  rw [hsub]
  exact match j - 12179, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12179 ecItem_700 hEC_700 12179 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12180 ecItem_701 hEC_701 12180 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12181 ecItem_702 hEC_702 12181 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12182 ecItem_703 hEC_703 12182 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12183 ecItem_704 hEC_704 12183 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12184 ecItem_705 hEC_705 12184 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12185 ecItem_706 hEC_706 12185 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12186 ecItem_707 hEC_707 12186 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12187 ecItem_708 hEC_708 12187 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12188 ecItem_709 hEC_709 12188 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12189 ecItem_710 hEC_710 12189 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12190 ecItem_711 hEC_711 12190 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12191 ecItem_712 hEC_712 12191 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12192 ecItem_713 hEC_713 12192 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12193 ecItem_714 hEC_714 12193 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12194 ecItem_715 hEC_715 12194 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12195 ecItem_716 hEC_716 12195 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12196 ecItem_717 hEC_717 12196 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12197 ecItem_718 hEC_718 12197 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12198 ecItem_719 hEC_719 12198 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12199 ecItem_720 hEC_720 12199 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12200 ecItem_721 hEC_721 12200 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12201 ecItem_722 hEC_722 12201 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12202 ecItem_723 hEC_723 12202 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12203 ecItem_724 hEC_724 12203 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12204 ecItem_725 hEC_725 12204 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12205 ecItem_726 hEC_726 12205 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12206 ecItem_727 hEC_727 12206 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12207 ecItem_728 hEC_728 12207 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12208 ecItem_729 hEC_729 12208 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12209 ecItem_730 hEC_730 12209 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12210 ecItem_731 hEC_731 12210 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12211 ecItem_732 hEC_732 12211 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12212 ecItem_733 hEC_733 12212 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12213 ecItem_734 hEC_734 12213 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12214 ecItem_735 hEC_735 12214 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12215 ecItem_736 hEC_736 12215 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12216 ecItem_737 hEC_737 12216 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12217 ecItem_738 hEC_738 12217 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12218 ecItem_739 hEC_739 12218 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12219 ecItem_740 hEC_740 12219 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12220 ecItem_741 hEC_741 12220 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12221 ecItem_742 hEC_742 12221 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12222 ecItem_743 hEC_743 12222 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12223 ecItem_744 hEC_744 12223 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12224 ecItem_745 hEC_745 12224 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12225 ecItem_746 hEC_746 12225 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12226 ecItem_747 hEC_747 12226 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12227 ecItem_748 hEC_748 12227 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12228 ecItem_749 hEC_749 12228 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
