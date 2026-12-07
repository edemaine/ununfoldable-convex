module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1650 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 22], [4, 5, 6, 9, 10, 14, 17, 18, 19, 20], [3, 11, 12, 13, 15, 16, 21, 22, 23], false, true, false, none, .direct (515775934885708457290902851209923) (141588318963436995765235597927533)⟩)]

private theorem hEC_1650 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8807 ecItem_1650 = true := by
  decide +kernel

@[expose] def ecItem_1651 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 38], [3, 5, 7, 25, 26, 30, 33, 34, 35, 36], [4, 27, 28, 29, 31, 32, 37, 38, 39], false, true, false, none, .direct (515775934885708457290902851209923) (141588318963436995765235597927533)⟩)]

private theorem hEC_1651 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8808 ecItem_1651 = true := by
  decide +kernel

@[expose] def ecItem_1652 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 54], [3, 4, 8, 41, 42, 46, 49, 50, 51, 52], [5, 43, 44, 45, 47, 48, 53, 54, 55], false, true, false, none, .direct (515775934885708457290902851209923) (141588318963436995765235597927533)⟩)]

private theorem hEC_1652 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8809 ecItem_1652 = true := by
  decide +kernel

@[expose] def ecItem_1653 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 19], [4, 5, 6, 9, 10, 14, 17, 20, 22], [3, 11, 12, 15, 16, 18, 19, 21, 23, 24], false, true, false, some ⟨[11, 15, 16, 18, 19, 21, 23, 24], [(11, 22045645934619218684217405734912), (15, 36643713501986108908892204302336), (16, 33638555183473178643654651150336), (18, 6134782433353032217167700951040), (19, 17690848237728278744958083530752), (21, 16905914853876374624036043358208), (23, 16017707179706314209906021892096), (24, 14007403391505327091332493082624)]⟩, .direct (1045898485148909531619616989812820) (0)⟩)]

private theorem hEC_1653 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8810 ecItem_1653 = true := by
  decide +kernel

@[expose] def ecItem_1654 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 51], [3, 4, 8, 41, 42, 46, 49, 52, 54], [5, 43, 44, 47, 48, 50, 51, 53, 55, 56], false, true, false, some ⟨[43, 47, 48, 50, 51, 53, 55, 56], [(43, 22045645934619218684217405734912), (47, 36643713501986108908892204302336), (48, 33638555183473178643654651150336), (50, 6134782433353032217167700951040), (51, 17690848237728278744958083530752), (53, 16905914853876374624036043358208), (55, 16017707179706314209906021892096), (56, 14007403391505327091332493082624)]⟩, .direct (1045898485148909531619616989812820) (0)⟩)]

private theorem hEC_1654 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8811 ecItem_1654 = true := by
  decide +kernel

@[expose] def ecItem_1655 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 20, 22, 23], [3, 11, 12, 16, 21, 24], false, true, false, none, .direct (201871524485143408438110177892650) (51183980448548013081070306354923)⟩)]

private theorem hEC_1655 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8812 ecItem_1655 = true := by
  decide +kernel

@[expose] def ecItem_1656 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 52, 54, 55], [5, 43, 44, 48, 53, 56], false, true, false, none, .direct (201871524485143408438110177892650) (51183980448548013081070306354923)⟩)]

private theorem hEC_1656 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8813 ecItem_1656 = true := by
  decide +kernel

@[expose] def ecItem_1657 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 23], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 20, 22], [3, 11, 12, 16, 21, 23, 24], false, true, false, none, .direct (305359117505528229720176804845339) (77331442460398793137938460607432)⟩)]

private theorem hEC_1657 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8814 ecItem_1657 = true := by
  decide +kernel

@[expose] def ecItem_1658 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 55], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 52, 54], [5, 43, 44, 48, 53, 55, 56], false, true, false, none, .direct (305359117505528229720176804845339) (77331442460398793137938460607432)⟩)]

private theorem hEC_1658 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8815 ecItem_1658 = true := by
  decide +kernel

@[expose] def ecItem_1659 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15], [4, 5, 6, 9, 10, 14, 17, 18, 19, 20, 22, 23], [3, 11, 12, 15, 16, 21, 24], false, true, false, none, .direct (307075419609594948398960396899849) (77921145924524198753418384792726)⟩)]

private theorem hEC_1659 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8816 ecItem_1659 = true := by
  decide +kernel

@[expose] def ecItem_1660 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47], [3, 4, 8, 41, 42, 46, 49, 50, 51, 52, 54, 55], [5, 43, 44, 47, 48, 53, 56], false, true, false, none, .direct (307075419609594948398960396899849) (77921145924524198753418384792726)⟩)]

private theorem hEC_1660 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8817 ecItem_1660 = true := by
  decide +kernel

@[expose] def ecItem_1661 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 23], [4, 5, 6, 9, 10, 14, 17, 19, 20, 22], [3, 11, 12, 15, 16, 18, 21, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1661 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8818 ecItem_1661 = true := by
  decide +kernel

@[expose] def ecItem_1662 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 55], [3, 4, 8, 41, 42, 46, 49, 51, 52, 54], [5, 43, 44, 47, 48, 50, 53, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1662 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8819 ecItem_1662 = true := by
  decide +kernel

@[expose] def ecItem_1663 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 22], [3, 11, 15, 16, 20, 21, 23, 24], false, true, false, none, .direct (415298222723876917792747603995659) (105266514094117448761698804603411)⟩)]

private theorem hEC_1663 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8820 ecItem_1663 = true := by
  decide +kernel

@[expose] def ecItem_1664 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 36], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 38], [4, 27, 31, 32, 36, 37, 39, 40], false, true, false, none, .direct (415298222723876917792747603995659) (105266514094117448761698804603411)⟩)]

private theorem hEC_1664 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8821 ecItem_1664 = true := by
  decide +kernel

@[expose] def ecItem_1665 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 54], [5, 43, 47, 48, 52, 53, 55, 56], false, true, false, none, .direct (415298222723876917792747603995659) (105266514094117448761698804603411)⟩)]

private theorem hEC_1665 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8822 ecItem_1665 = true := by
  decide +kernel

@[expose] def ecItem_1666 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 18, 20], [4, 5, 6, 9, 10, 14, 17, 19], [3, 11, 12, 15, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2129750927874596744170632390122147) (539092077233361623581249796968898)⟩)]

private theorem hEC_1666 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8823 ecItem_1666 = true := by
  decide +kernel

@[expose] def ecItem_1667 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 50, 52], [3, 4, 8, 41, 42, 46, 49, 51], [5, 43, 44, 47, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2129750927874596744170632390122147) (539092077233361623581249796968898)⟩)]

private theorem hEC_1667 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8824 ecItem_1667 = true := by
  decide +kernel

@[expose] def ecItem_1668 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [30, 31, 34, 35, 36], [3, 5, 7, 25, 26, 27, 28, 33], [4, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2293151694433107635192459676680185) (404266262733894393316537549611134)⟩)]

private theorem hEC_1668 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8825 ecItem_1668 = true := by
  decide +kernel

@[expose] def ecItem_1669 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [46, 47, 50, 51, 52], [3, 4, 8, 41, 42, 43, 44, 49], [5, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2293151694433107635192459676680185) (404266262733894393316537549611134)⟩)]

private theorem hEC_1669 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8826 ecItem_1669 = true := by
  decide +kernel

@[expose] def ecItem_1670 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [14, 15, 18, 19, 20], [4, 5, 6, 9, 10, 11, 12, 17], [3, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2293151694433107635192459676680185) (404266262733894393316537549611134)⟩)]

private theorem hEC_1670 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8827 ecItem_1670 = true := by
  decide +kernel

@[expose] def ecItem_1671 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [18, 20], [4, 5, 6, 9, 10, 12, 14, 17], [3, 11, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2043217889412613603021520045142848) (517103980940942407031435688558245)⟩)]

private theorem hEC_1671 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8828 ecItem_1671 = true := by
  decide +kernel

@[expose] def ecItem_1672 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [34, 36], [3, 5, 7, 25, 26, 28, 30, 33], [4, 27, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2043217889412613603021520045142848) (517103980940942407031435688558245)⟩)]

private theorem hEC_1672 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8829 ecItem_1672 = true := by
  decide +kernel

@[expose] def ecItem_1673 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [50, 52], [3, 4, 8, 41, 42, 44, 46, 49], [5, 43, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2043217889412613603021520045142848) (517103980940942407031435688558245)⟩)]

private theorem hEC_1673 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8830 ecItem_1673 = true := by
  decide +kernel

@[expose] def ecItem_1674 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [12, 18, 20], [4, 5, 6, 9, 10, 14, 15, 17, 19], [3, 11, 12, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (1958801825261655296602753668379211) (495688408629875620570874292818569)⟩)]

private theorem hEC_1674 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8831 ecItem_1674 = true := by
  decide +kernel

@[expose] def ecItem_1675 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [44, 50, 52], [3, 4, 8, 41, 42, 46, 47, 49, 51], [5, 43, 44, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (1958801825261655296602753668379211) (495688408629875620570874292818569)⟩)]

private theorem hEC_1675 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8832 ecItem_1675 = true := by
  decide +kernel

@[expose] def ecItem_1676 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 35, 36, 38], [3, 5, 7, 25, 26, 28, 33, 34], [4, 27, 29, 30, 31, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (852497453703685618284182741931871) (150420535448224430077560386288868)⟩)]

private theorem hEC_1676 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8833 ecItem_1676 = true := by
  decide +kernel

@[expose] def ecItem_1677 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50], [5, 43, 45, 46, 47, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (852497453703685618284182741931871) (150420535448224430077560386288868)⟩)]

private theorem hEC_1677 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8834 ecItem_1677 = true := by
  decide +kernel

@[expose] def ecItem_1678 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18], [3, 11, 13, 14, 15, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (852497453703685618284182741931871) (150420535448224430077560386288868)⟩)]

private theorem hEC_1678 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8835 ecItem_1678 = true := by
  decide +kernel

@[expose] def ecItem_1679 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 47, 51, 52], [3, 4, 8, 41, 42, 46, 49, 50, 54], [5, 43, 44, 45, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (764327264717207942444660677246624) (109256818925201257577579664664397)⟩)]

private theorem hEC_1679 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8836 ecItem_1679 = true := by
  decide +kernel

@[expose] def ecItem_1680 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 15, 19, 20], [4, 5, 6, 9, 10, 14, 17, 18, 22], [3, 11, 12, 13, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (764327264717207942444660677246624) (109256818925201257577579664664397)⟩)]

private theorem hEC_1680 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8837 ecItem_1680 = true := by
  decide +kernel

@[expose] def ecItem_1681 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 34, 35, 36], [3, 5, 7, 25, 26, 28, 33], [4, 27, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2374282346783456881224356061017747) (418564486121811939522623426407427)⟩)]

private theorem hEC_1681 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8838 ecItem_1681 = true := by
  decide +kernel

@[expose] def ecItem_1682 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 50, 51, 52], [3, 4, 8, 41, 42, 44, 49], [5, 43, 45, 46, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2374282346783456881224356061017747) (418564486121811939522623426407427)⟩)]

private theorem hEC_1682 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8839 ecItem_1682 = true := by
  decide +kernel

@[expose] def ecItem_1683 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 18, 19, 20], [4, 5, 6, 9, 10, 12, 17], [3, 11, 13, 14, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2374282346783456881224356061017747) (418564486121811939522623426407427)⟩)]

private theorem hEC_1683 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8840 ecItem_1683 = true := by
  decide +kernel

@[expose] def ecItem_1684 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [42], [3, 4, 8, 41, 46, 49], [5, 42, 43, 44, 45, 47, 48, 50, 51, 52, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1684 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8841 ecItem_1684 = true := by
  decide +kernel

@[expose] def ecItem_1685 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [10], [4, 5, 6, 9, 14, 17], [3, 10, 11, 12, 13, 15, 16, 18, 19, 20, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1685 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8842 ecItem_1685 = true := by
  decide +kernel

@[expose] def ecItem_1686 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [26], [3, 5, 7, 25, 30, 33], [4, 26, 27, 28, 29, 31, 32, 34, 35, 36, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1686 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8843 ecItem_1686 = true := by
  decide +kernel

@[expose] def ecItem_1687 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 20, 22], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19], [3, 11, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (419778310823555541152598725996980) (106261496751805157979834581319687)⟩)]

private theorem hEC_1687 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8844 ecItem_1687 = true := by
  decide +kernel

@[expose] def ecItem_1688 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 36, 38], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35], [4, 27, 32, 36, 37, 38, 39, 40], false, true, false, none, .direct (419778310823555541152598725996980) (106261496751805157979834581319687)⟩)]

private theorem hEC_1688 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8845 ecItem_1688 = true := by
  decide +kernel

@[expose] def ecItem_1689 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 52, 54], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51], [5, 43, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (419778310823555541152598725996980) (106261496751805157979834581319687)⟩)]

private theorem hEC_1689 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8846 ecItem_1689 = true := by
  decide +kernel

@[expose] def ecItem_1690 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 20], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 22], [3, 11, 12, 16, 20, 21, 23, 24], false, true, false, none, .direct (378492193969814987439463662093900) (95880939528670608713620295144634)⟩)]

private theorem hEC_1690 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8847 ecItem_1690 = true := by
  decide +kernel

@[expose] def ecItem_1691 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 52], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 54], [5, 43, 44, 48, 52, 53, 55, 56], false, true, false, none, .direct (378492193969814987439463662093900) (95880939528670608713620295144634)⟩)]

private theorem hEC_1691 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8848 ecItem_1691 = true := by
  decide +kernel

@[expose] def ecItem_1692 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 20, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19], [3, 11, 12, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (488175786310980511466162133745198) (123613069356882410425326948853610)⟩)]

private theorem hEC_1692 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8849 ecItem_1692 = true := by
  decide +kernel

@[expose] def ecItem_1693 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 52, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51], [5, 43, 44, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (488175786310980511466162133745198) (123613069356882410425326948853610)⟩)]

private theorem hEC_1693 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8850 ecItem_1693 = true := by
  decide +kernel

@[expose] def ecItem_1694 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19], [3, 11, 15, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (524981729680645487880189011368285) (132998639917489199799947621413835)⟩)]

private theorem hEC_1694 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8851 ecItem_1694 = true := by
  decide +kernel

@[expose] def ecItem_1695 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 36, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35], [4, 27, 31, 32, 36, 37, 38, 39, 40], false, true, false, none, .direct (524981729680645487880189011368285) (132998639917489199799947621413835)⟩)]

private theorem hEC_1695 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8852 ecItem_1695 = true := by
  decide +kernel

@[expose] def ecItem_1696 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 52, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51], [5, 43, 47, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (524981729680645487880189011368285) (132998639917489199799947621413835)⟩)]

private theorem hEC_1696 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8853 ecItem_1696 = true := by
  decide +kernel

@[expose] def ecItem_1697 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 20], [4, 5, 6, 9, 10, 14, 17, 18, 19, 22], [3, 11, 12, 15, 16, 20, 21, 23, 24], false, true, false, none, .direct (483695714867163432107500917814610) (122618087468274605226798265521105)⟩)]

private theorem hEC_1697 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8854 ecItem_1697 = true := by
  decide +kernel

@[expose] def ecItem_1698 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 52], [3, 4, 8, 41, 42, 46, 49, 50, 51, 54], [5, 43, 44, 47, 48, 52, 53, 55, 56], false, true, false, none, .direct (483695714867163432107500917814610) (122618087468274605226798265521105)⟩)]

private theorem hEC_1698 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8855 ecItem_1698 = true := by
  decide +kernel

@[expose] def ecItem_1699 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18, 19], [3, 11, 12, 15, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (593379067389668889981049951451739) (150350206061241809048226088829385)⟩)]

private theorem hEC_1699 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8856 ecItem_1699 = true := by
  decide +kernel

theorem hEdgeClauseChunk_33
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
    ∀ j, 8807 ≤ j → j < 8857 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8807 + (j - 8807) := by omega
  have hlt : j - 8807 < 50 := by omega
  rw [hsub]
  exact match j - 8807, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8807 ecItem_1650 hEC_1650 8807 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8808 ecItem_1651 hEC_1651 8808 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8809 ecItem_1652 hEC_1652 8809 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8810 ecItem_1653 hEC_1653 8810 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8811 ecItem_1654 hEC_1654 8811 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8812 ecItem_1655 hEC_1655 8812 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8813 ecItem_1656 hEC_1656 8813 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8814 ecItem_1657 hEC_1657 8814 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8815 ecItem_1658 hEC_1658 8815 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8816 ecItem_1659 hEC_1659 8816 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8817 ecItem_1660 hEC_1660 8817 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8818 ecItem_1661 hEC_1661 8818 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8819 ecItem_1662 hEC_1662 8819 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8820 ecItem_1663 hEC_1663 8820 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8821 ecItem_1664 hEC_1664 8821 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8822 ecItem_1665 hEC_1665 8822 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8823 ecItem_1666 hEC_1666 8823 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8824 ecItem_1667 hEC_1667 8824 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8825 ecItem_1668 hEC_1668 8825 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8826 ecItem_1669 hEC_1669 8826 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8827 ecItem_1670 hEC_1670 8827 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8828 ecItem_1671 hEC_1671 8828 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8829 ecItem_1672 hEC_1672 8829 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8830 ecItem_1673 hEC_1673 8830 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8831 ecItem_1674 hEC_1674 8831 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8832 ecItem_1675 hEC_1675 8832 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8833 ecItem_1676 hEC_1676 8833 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8834 ecItem_1677 hEC_1677 8834 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8835 ecItem_1678 hEC_1678 8835 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8836 ecItem_1679 hEC_1679 8836 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8837 ecItem_1680 hEC_1680 8837 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8838 ecItem_1681 hEC_1681 8838 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8839 ecItem_1682 hEC_1682 8839 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8840 ecItem_1683 hEC_1683 8840 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8841 ecItem_1684 hEC_1684 8841 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8842 ecItem_1685 hEC_1685 8842 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8843 ecItem_1686 hEC_1686 8843 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8844 ecItem_1687 hEC_1687 8844 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8845 ecItem_1688 hEC_1688 8845 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8846 ecItem_1689 hEC_1689 8846 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8847 ecItem_1690 hEC_1690 8847 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8848 ecItem_1691 hEC_1691 8848 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8849 ecItem_1692 hEC_1692 8849 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8850 ecItem_1693 hEC_1693 8850 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8851 ecItem_1694 hEC_1694 8851 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8852 ecItem_1695 hEC_1695 8852 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8853 ecItem_1696 hEC_1696 8853 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8854 ecItem_1697 hEC_1697 8854 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8855 ecItem_1698 hEC_1698 8855 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8856 ecItem_1699 hEC_1699 8856 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
