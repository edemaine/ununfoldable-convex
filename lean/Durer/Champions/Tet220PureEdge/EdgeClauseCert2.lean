module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_100 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [5], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 2885743638423760055090965866098982912), (6, 9179646616319185224022521821863608320), (9, 9060694132181747837008070282810753024), (10, 8119358880904130029748044976904732672), (11, 8527105063027366857786384430124761088), (13, 8507326847133222432030118555798208512), (15, 8215166724093326580554211722814029824), (16, 8274610569148754406842626307755343872), (17, 8980650260697149238104779516771565568), (18, 7914581924769519187247263883445927936), (19, 8198452405455954210311309914967900160), (21, 8272226913082922725027023048046280704), (23, 8274999025176510568611418135360176128), (24, 8255567683250973163087352579565289472)]⟩, .direct (3708186535279463494146124486048280125) (0)⟩)]

private theorem hEC_100 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11579 ecItem_100 = true := by
  decide +kernel

@[expose] def ecItem_101 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [3], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 2882937470778430680888582940393472000), (7, 9189069373001679169303121973122957312), (25, 9070146613189409550637628481668644864), (26, 8128813265230600328028067335107510272), (27, 8536559781220344848237244967452409856), (29, 8516781577960667634990778554221854720), (31, 8224621425835749672086106937600507904), (32, 8284065299913730965376265921880915968), (33, 8989904770279370453728084079040004096), (34, 7912688009209686333861257714841157632), (35, 8207741552750772208333377635537125376), (37, 8281516087805717492204277134283243520), (39, 8273100142680219531732374176898482176), (40, 8253673721254097774930801838415413248)]⟩, .direct (3708720837709546031703958048395824476) (0)⟩)]

private theorem hEC_101 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11580 ecItem_101 = true := by
  decide +kernel

@[expose] def ecItem_102 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 8, ⟨8, 50, [42], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (670745076484045298978543312077449139) (0)⟩)]

private theorem hEC_102 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11581 ecItem_102 = true := by
  decide +kernel

@[expose] def ecItem_103 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 9, ⟨6, 18, [10], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (670745076484045298978543312077449139) (0)⟩)]

private theorem hEC_103 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11582 ecItem_103 = true := by
  decide +kernel

@[expose] def ecItem_104 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 8, ⟨7, 34, [26], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (670745076484045298978543312077449139) (0)⟩)]

private theorem hEC_104 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11583 ecItem_104 = true := by
  decide +kernel

@[expose] def ecItem_105 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 2, ⟨9, 15, [14], [3, 6], [9, 10, 11, 12, 13, 14, 16], false, true, false, none, .direct (2244233468683589472767636302499192978) (0)⟩)]

private theorem hEC_105 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11584 ecItem_105 = true := by
  decide +kernel

@[expose] def ecItem_106 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨25, 31, [30], [4, 7], [25, 26, 27, 28, 29, 30, 32], false, true, false, none, .direct (2244233468683589472767636302499192978) (0)⟩)]

private theorem hEC_106 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11585 ecItem_106 = true := by
  decide +kernel

@[expose] def ecItem_107 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 2, ⟨41, 47, [46], [5, 8], [41, 42, 43, 44, 45, 46, 48], false, true, false, none, .direct (2244233468683589472767636302499192978) (0)⟩)]

private theorem hEC_107 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11586 ecItem_107 = true := by
  decide +kernel

@[expose] def ecItem_108 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 3, ⟨19, 6, [21], [3, 18], [19, 20, 21], false, true, false, none, .direct (619965342743902265863705433698659) (0)⟩)]

private theorem hEC_108 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11587 ecItem_108 = true := by
  decide +kernel

@[expose] def ecItem_109 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(179, 3, ⟨35, 7, [37], [4, 34], [35, 36, 37], false, true, false, none, .direct (619965342743902265863705433698659) (0)⟩)]

private theorem hEC_109 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11588 ecItem_109 = true := by
  decide +kernel

@[expose] def ecItem_110 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(235, 3, ⟨51, 8, [53], [5, 50], [51, 52, 53], false, true, false, none, .direct (619965342743902265863705433698659) (0)⟩)]

private theorem hEC_110 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11589 ecItem_110 = true := by
  decide +kernel

@[expose] def ecItem_111 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(235, 3, ⟨51, 8, [52], [5, 50], [51, 52, 53], false, true, false, none, .direct (432429365724745462820142139183705963) (9783672988089809331430595560192)⟩)]

private theorem hEC_111 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11590 ecItem_111 = true := by
  decide +kernel

@[expose] def ecItem_112 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(202, 3, ⟨42, 8, [44], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (448457868728568458305143548436599658) (0)⟩)]

private theorem hEC_112 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11591 ecItem_112 = true := by
  decide +kernel

@[expose] def ecItem_113 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(86, 3, ⟨10, 6, [12], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (448457868728568458305143548436599658) (0)⟩)]

private theorem hEC_113 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11592 ecItem_113 = true := by
  decide +kernel

@[expose] def ecItem_114 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(143, 3, ⟨26, 7, [28], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (448457868728568458305143548436599658) (0)⟩)]

private theorem hEC_114 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11593 ecItem_114 = true := by
  decide +kernel

@[expose] def ecItem_115 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(208, 1, ⟨43, 8, [45], [5, 42], [43, 44, 45], false, true, false, none, .direct (4767657817357541927172146838258893) (0)⟩)]

private theorem hEC_115 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11594 ecItem_115 = true := by
  decide +kernel

@[expose] def ecItem_116 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(92, 1, ⟨11, 6, [13], [3, 10], [11, 12, 13], false, true, false, none, .direct (4767657817357541927172146838258893) (0)⟩)]

private theorem hEC_116 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11595 ecItem_116 = true := by
  decide +kernel

@[expose] def ecItem_117 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 1, ⟨27, 7, [29], [4, 26], [27, 28, 29], false, true, false, none, .direct (4767657817357541927172146838258893) (0)⟩)]

private theorem hEC_117 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11596 ecItem_117 = true := by
  decide +kernel

@[expose] def ecItem_118 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(230, 3, ⟨50, 49, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (135774675137692946453931329731104612254) (12405765801750249050636684049604717358)⟩)]

private theorem hEC_118 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11597 ecItem_118 = true := by
  decide +kernel

@[expose] def ecItem_119 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(115, 3, ⟨18, 17, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (135774675137692946453931329731104612254) (12405765801750249050636684049604717358)⟩)]

private theorem hEC_119 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11598 ecItem_119 = true := by
  decide +kernel

@[expose] def ecItem_120 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨34, 33, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (135774675137692946453931329731104612254) (12405765801750249050636684049604717358)⟩)]

private theorem hEC_120 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11599 ecItem_120 = true := by
  decide +kernel

@[expose] def ecItem_121 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(7, 20814807460022736133337644015812608), (25, 164170749718878734248797086072963072), (26, 190874686397670722812524328510291968), (27, 125644106276408076865483579370504192), (29, 128221657171528353023295249008558080), (31, 175272224180997635929636710069043200), (32, 165444647548045836263666415571042304), (33, 265974063346971502759603587298361344), (34, 322056520290075356349827737832128512), (35, 200335527227937718281582125724467200), (39, 316061454545093424143695726289879040), (40, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_121 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11600 ecItem_121 = true := by
  decide +kernel

@[expose] def ecItem_122 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 55, 56], [(8, 20814807460022736133337644015812608), (41, 164170749718878734248797086072963072), (42, 190874686397670722812524328510291968), (43, 125644106276408076865483579370504192), (45, 128221657171528353023295249008558080), (47, 175272224180997635929636710069043200), (48, 165444647548045836263666415571042304), (49, 265974063346971502759603587298361344), (50, 322056520290075356349827737832128512), (51, 200335527227937718281582125724467200), (55, 316061454545093424143695726289879040), (56, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_122 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11601 ecItem_122 = true := by
  decide +kernel

@[expose] def ecItem_123 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 23, 24], [(6, 20814807460022736133337644015812608), (9, 164170749718878734248797086072963072), (10, 190874686397670722812524328510291968), (11, 125644106276408076865483579370504192), (13, 128221657171528353023295249008558080), (15, 175272224180997635929636710069043200), (16, 165444647548045836263666415571042304), (17, 265974063346971502759603587298361344), (18, 322056520290075356349827737832128512), (19, 200335527227937718281582125724467200), (23, 316061454545093424143695726289879040), (24, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_123 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11602 ecItem_123 = true := by
  decide +kernel

@[expose] def ecItem_124 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 1, ⟨6, 2, [9], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (317664379112866586012535312503316709) (0)⟩)]

private theorem hEC_124 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11603 ecItem_124 = true := by
  decide +kernel

@[expose] def ecItem_125 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 0, ⟨7, 0, [25], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (317664379112866586012535312503316709) (0)⟩)]

private theorem hEC_125 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11604 ecItem_125 = true := by
  decide +kernel

@[expose] def ecItem_126 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(71, 0, ⟨8, 1, [41], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (317664379112866586012535312503316709) (0)⟩)]

private theorem hEC_126 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11605 ecItem_126 = true := by
  decide +kernel

@[expose] def ecItem_127 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 4, ⟨8, 43, [52], [5, 41], [8, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (371724603818644616459756432361057650) (0)⟩)]

private theorem hEC_127 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11606 ecItem_127 = true := by
  decide +kernel

@[expose] def ecItem_128 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 5, ⟨6, 11, [20], [3, 9], [6, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (371724603818644616459756432361057650) (0)⟩)]

private theorem hEC_128 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11607 ecItem_128 = true := by
  decide +kernel

@[expose] def ecItem_129 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 4, ⟨7, 27, [36], [4, 25], [7, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (371724603818644616459756432361057650) (0)⟩)]

private theorem hEC_129 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11608 ecItem_129 = true := by
  decide +kernel

@[expose] def ecItem_130 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(82, 5, ⟨9, 6, [10], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (12847734698542582443401172876902686134) (2269515500945891065285550294153610)⟩)]

private theorem hEC_130 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11609 ecItem_130 = true := by
  decide +kernel

@[expose] def ecItem_131 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 5, ⟨25, 7, [26], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (12847734698542582443401172876902686134) (2269515500945891065285550294153610)⟩)]

private theorem hEC_131 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11610 ecItem_131 = true := by
  decide +kernel

@[expose] def ecItem_132 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 5, ⟨41, 8, [42], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (12847734698542582443401172876902686134) (2269515500945891065285550294153610)⟩)]

private theorem hEC_132 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11611 ecItem_132 = true := by
  decide +kernel

@[expose] def ecItem_133 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 4, ⟨10, 9, [14], [3, 6], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (3885755012626090786377926254101451245) (0)⟩)]

private theorem hEC_133 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11612 ecItem_133 = true := by
  decide +kernel

@[expose] def ecItem_134 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(144, 4, ⟨26, 25, [30], [4, 7], [26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (3885755012626090786377926254101451245) (0)⟩)]

private theorem hEC_134 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11613 ecItem_134 = true := by
  decide +kernel

@[expose] def ecItem_135 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 4, ⟨42, 41, [46], [5, 8], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (3885755012626090786377926254101451245) (0)⟩)]

private theorem hEC_135 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11614 ecItem_135 = true := by
  decide +kernel

@[expose] def ecItem_136 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(161, 2, ⟨30, 32, [25], [4, 7], [25, 26, 27, 28, 29, 30, 31], false, true, false, none, .direct (82695679387366182021501486979231755481) (154610532583481626236595316569557897)⟩)]

private theorem hEC_136 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11615 ecItem_136 = true := by
  decide +kernel

@[expose] def ecItem_137 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(219, 2, ⟨46, 48, [41], [5, 8], [41, 42, 43, 44, 45, 46, 47], false, true, false, none, .direct (82695679387366182021501486979231755481) (154610532583481626236595316569557897)⟩)]

private theorem hEC_137 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11616 ecItem_137 = true := by
  decide +kernel

@[expose] def ecItem_138 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(103, 2, ⟨14, 16, [9], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (82695679387366182021501486979231755481) (154610532583481626236595316569557897)⟩)]

private theorem hEC_138 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11617 ecItem_138 = true := by
  decide +kernel

@[expose] def ecItem_139 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(163, 2, ⟨31, 30, [25], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .direct (36092948583104684365918340964321467101) (394578762573813289879900059550674288)⟩)]

private theorem hEC_139 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11618 ecItem_139 = true := by
  decide +kernel

@[expose] def ecItem_140 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(221, 2, ⟨47, 46, [41], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .direct (36092948583104684365918340964321467101) (394578762573813289879900059550674288)⟩)]

private theorem hEC_140 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11619 ecItem_140 = true := by
  decide +kernel

@[expose] def ecItem_141 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(106, 2, ⟨15, 14, [9], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .direct (36092948583104684365918340964321467101) (394578762573813289879900059550674288)⟩)]

private theorem hEC_141 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11620 ecItem_141 = true := by
  decide +kernel

@[expose] def ecItem_142 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(187, 3, ⟨37, 35, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 34, 36], [(4, 1329014070789794521619220663747215360), (34, 5313948513954741232881111084885344256), (36, 5709444820825364241908564231838498816)]⟩, .direct (274197442482942012974572085513240507238) (25098004834372565268010907462056917165)⟩)]

private theorem hEC_142 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11621 ecItem_142 = true := by
  decide +kernel

@[expose] def ecItem_143 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(243, 3, ⟨53, 51, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 50, 52], [(5, 1329014070789794521619220663747215360), (50, 5313948513954741232881111084885344256), (52, 5709444820825364241908564231838498816)]⟩, .direct (274197442482942012974572085513240507238) (25098004834372565268010907462056917165)⟩)]

private theorem hEC_143 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11622 ecItem_143 = true := by
  decide +kernel

@[expose] def ecItem_144 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(128, 3, ⟨21, 19, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 18, 20], [(3, 1329013742200070500601273451490050048), (18, 5313948942012374853058105958740262912), (20, 5709445248889831126386271482317635584)]⟩, .direct (274197443254806057257732245104719238406) (25098004541230858900881142650405712996)⟩)]

private theorem hEC_144 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11623 ecItem_144 = true := by
  decide +kernel

@[expose] def ecItem_145 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(206, 5, ⟨42, 46, [8], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (134198185427903934674937607389720734850) (2127625016782665827192829447315429021)⟩)]

private theorem hEC_145 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11624 ecItem_145 = true := by
  decide +kernel

@[expose] def ecItem_146 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(90, 5, ⟨10, 14, [6], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (134198185427903934674937607389720734850) (2127625016782665827192829447315429021)⟩)]

private theorem hEC_146 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11625 ecItem_146 = true := by
  decide +kernel

@[expose] def ecItem_147 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 5, ⟨26, 30, [7], [4], [7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (134198185427903934674937607389720734850) (2127625016782665827192829447315429021)⟩)]

private theorem hEC_147 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11626 ecItem_147 = true := by
  decide +kernel

@[expose] def ecItem_148 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(210, 3, ⟨43, 45, [8], [5, 41], [8, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 44], [(8, 8488008657729012934295169823408128), (44, 113592667154531707049321525898379264)]⟩, .direct (7285085746902278041028888313448843244) (0)⟩)]

private theorem hEC_148 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11627 ecItem_148 = true := by
  decide +kernel

@[expose] def ecItem_149 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(94, 3, ⟨11, 13, [6], [3, 9], [6, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 12], [(6, 8488008657729012934295169823408128), (12, 113592667154531707049321525898379264)]⟩, .direct (7285085746902278041028888313448843244) (0)⟩)]

private theorem hEC_149 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11628 ecItem_149 = true := by
  decide +kernel

theorem hEdgeClauseChunk_2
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
    ∀ j, 11579 ≤ j → j < 11629 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11579 + (j - 11579) := by omega
  have hlt : j - 11579 < 50 := by omega
  rw [hsub]
  exact match j - 11579, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11579 ecItem_100 hEC_100 11579 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11580 ecItem_101 hEC_101 11580 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11581 ecItem_102 hEC_102 11581 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11582 ecItem_103 hEC_103 11582 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11583 ecItem_104 hEC_104 11583 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11584 ecItem_105 hEC_105 11584 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11585 ecItem_106 hEC_106 11585 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11586 ecItem_107 hEC_107 11586 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11587 ecItem_108 hEC_108 11587 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11588 ecItem_109 hEC_109 11588 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11589 ecItem_110 hEC_110 11589 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11590 ecItem_111 hEC_111 11590 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11591 ecItem_112 hEC_112 11591 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11592 ecItem_113 hEC_113 11592 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11593 ecItem_114 hEC_114 11593 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11594 ecItem_115 hEC_115 11594 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11595 ecItem_116 hEC_116 11595 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11596 ecItem_117 hEC_117 11596 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11597 ecItem_118 hEC_118 11597 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11598 ecItem_119 hEC_119 11598 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11599 ecItem_120 hEC_120 11599 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11600 ecItem_121 hEC_121 11600 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11601 ecItem_122 hEC_122 11601 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11602 ecItem_123 hEC_123 11602 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11603 ecItem_124 hEC_124 11603 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11604 ecItem_125 hEC_125 11604 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11605 ecItem_126 hEC_126 11605 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11606 ecItem_127 hEC_127 11606 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11607 ecItem_128 hEC_128 11607 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11608 ecItem_129 hEC_129 11608 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11609 ecItem_130 hEC_130 11609 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11610 ecItem_131 hEC_131 11610 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11611 ecItem_132 hEC_132 11611 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11612 ecItem_133 hEC_133 11612 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11613 ecItem_134 hEC_134 11613 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11614 ecItem_135 hEC_135 11614 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11615 ecItem_136 hEC_136 11615 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11616 ecItem_137 hEC_137 11616 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11617 ecItem_138 hEC_138 11617 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11618 ecItem_139 hEC_139 11618 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11619 ecItem_140 hEC_140 11619 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11620 ecItem_141 hEC_141 11620 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11621 ecItem_142 hEC_142 11621 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11622 ecItem_143 hEC_143 11622 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11623 ecItem_144 hEC_144 11623 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11624 ecItem_145 hEC_145 11624 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11625 ecItem_146 hEC_146 11625 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11626 ecItem_147 hEC_147 11626 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11627 ecItem_148 hEC_148 11627 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11628 ecItem_149 hEC_149 11628 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
