module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1600 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 51, 52], [3, 4, 8, 41, 42, 43, 46, 49, 50, 54], [5, 44, 45, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (604693213361253843485059799083540) (166046197628454688315537471421722)⟩)]

private theorem hEC_1600 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8757 ecItem_1600 = true := by
  decide +kernel

@[expose] def ecItem_1601 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 19, 20], [4, 5, 6, 9, 10, 11, 14, 17, 18, 22], [3, 12, 13, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (604693213361253843485059799083540) (166046197628454688315537471421722)⟩)]

private theorem hEC_1601 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8758 ecItem_1601 = true := by
  decide +kernel

@[expose] def ecItem_1602 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 35, 36], [3, 5, 7, 25, 26, 30, 33, 34, 38], [4, 27, 28, 29, 31, 32, 35, 36, 37, 39], false, true, false, none, .direct (748671304440080909415233683034918) (205582962346637836110684454485835)⟩)]

private theorem hEC_1602 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8759 ecItem_1602 = true := by
  decide +kernel

@[expose] def ecItem_1603 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 51, 52], [3, 4, 8, 41, 42, 46, 49, 50, 54], [5, 43, 44, 45, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (748671304440080909415233683034918) (205582962346637836110684454485835)⟩)]

private theorem hEC_1603 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8760 ecItem_1603 = true := by
  decide +kernel

@[expose] def ecItem_1604 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 19, 20], [4, 5, 6, 9, 10, 14, 17, 18, 22], [3, 11, 12, 13, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (748671304440080909415233683034918) (205582962346637836110684454485835)⟩)]

private theorem hEC_1604 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8761 ecItem_1604 = true := by
  decide +kernel

@[expose] def ecItem_1605 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 35, 38], [3, 5, 7, 25, 26, 30, 31, 33, 34, 36], [4, 27, 28, 29, 32, 35, 37, 38, 39], false, true, false, none, .direct (627275310199857733157621737605820) (172110879979862912849907214854897)⟩)]

private theorem hEC_1605 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8762 ecItem_1605 = true := by
  decide +kernel

@[expose] def ecItem_1606 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 51, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50, 52], [5, 43, 44, 45, 48, 51, 53, 54, 55], false, true, false, none, .direct (627275310199857733157621737605820) (172110879979862912849907214854897)⟩)]

private theorem hEC_1606 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8763 ecItem_1606 = true := by
  decide +kernel

@[expose] def ecItem_1607 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 19, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18, 20], [3, 11, 12, 13, 16, 19, 21, 22, 23], false, true, false, none, .direct (627275310199857733157621737605820) (172110879979862912849907214854897)⟩)]

private theorem hEC_1607 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8764 ecItem_1607 = true := by
  decide +kernel

@[expose] def ecItem_1608 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 31, 35, 36, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34], [4, 28, 29, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (731763330063893125172787772289594) (200850061506727448137360220100791)⟩)]

private theorem hEC_1608 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8765 ecItem_1608 = true := by
  decide +kernel

@[expose] def ecItem_1609 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 46, 49, 50], [5, 44, 45, 47, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (731763330063893125172787772289594) (200850061506727448137360220100791)⟩)]

private theorem hEC_1609 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8766 ecItem_1609 = true := by
  decide +kernel

@[expose] def ecItem_1610 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18], [3, 12, 13, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (731763330063893125172787772289594) (200850061506727448137360220100791)⟩)]

private theorem hEC_1610 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8767 ecItem_1610 = true := by
  decide +kernel

@[expose] def ecItem_1611 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 35, 36, 38], [3, 5, 7, 25, 26, 30, 31, 33, 34], [4, 27, 28, 29, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (767030017235582610079454240604419) (210448850716190879525364567828116)⟩)]

private theorem hEC_1611 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8768 ecItem_1611 = true := by
  decide +kernel

@[expose] def ecItem_1612 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 51, 52, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50], [5, 43, 44, 45, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (767030017235582610079454240604419) (210448850716190879525364567828116)⟩)]

private theorem hEC_1612 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8769 ecItem_1612 = true := by
  decide +kernel

@[expose] def ecItem_1613 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 19, 20, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18], [3, 11, 12, 13, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (767030017235582610079454240604419) (210448850716190879525364567828116)⟩)]

private theorem hEC_1613 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8770 ecItem_1613 = true := by
  decide +kernel

@[expose] def ecItem_1614 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 35, 36, 38], [3, 5, 7, 25, 26, 30, 33, 34], [4, 27, 28, 29, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (875741082950813222994915042821448) (240386807280353449106803164704725)⟩)]

private theorem hEC_1614 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8771 ecItem_1614 = true := by
  decide +kernel

@[expose] def ecItem_1615 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 51, 52, 54], [3, 4, 8, 41, 42, 46, 49, 50], [5, 43, 44, 45, 47, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (875741082950813222994915042821448) (240386807280353449106803164704725)⟩)]

private theorem hEC_1615 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8772 ecItem_1615 = true := by
  decide +kernel

@[expose] def ecItem_1616 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18], [3, 11, 12, 13, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (875741082950813222994915042821448) (240386807280353449106803164704725)⟩)]

private theorem hEC_1616 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8773 ecItem_1616 = true := by
  decide +kernel

@[expose] def ecItem_1617 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 22, 23], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 20], [3, 11, 13, 16, 21, 22, 23], false, true, false, none, .direct (394190635059412762530678090118212) (108043973538254985472500651642881)⟩)]

private theorem hEC_1617 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8774 ecItem_1617 = true := by
  decide +kernel

@[expose] def ecItem_1618 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 38, 39], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35, 36], [4, 27, 29, 32, 37, 38, 39], false, true, false, none, .direct (394190635059412762530678090118212) (108043973538254985472500651642881)⟩)]

private theorem hEC_1618 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8775 ecItem_1618 = true := by
  decide +kernel

@[expose] def ecItem_1619 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 54, 55], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51, 52], [5, 43, 45, 48, 53, 54, 55], false, true, false, none, .direct (394190635059412762530678090118212) (108043973538254985472500651642881)⟩)]

private theorem hEC_1619 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8776 ecItem_1619 = true := by
  decide +kernel

@[expose] def ecItem_1620 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 19], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 20], [3, 11, 13, 16, 19, 21, 22, 23], false, true, false, none, .direct (512131102389541300270408741738583) (0)⟩)]

private theorem hEC_1620 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8777 ecItem_1620 = true := by
  decide +kernel

@[expose] def ecItem_1621 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 35], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 36], [4, 27, 29, 32, 35, 37, 38, 39], false, true, false, none, .direct (512131102389541300270408741738583) (0)⟩)]

private theorem hEC_1621 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8778 ecItem_1621 = true := by
  decide +kernel

@[expose] def ecItem_1622 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 51], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 52], [5, 43, 45, 48, 51, 53, 54, 55], false, true, false, none, .direct (512131102389541300270408741738583) (0)⟩)]

private theorem hEC_1622 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8779 ecItem_1622 = true := by
  decide +kernel

@[expose] def ecItem_1623 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 20, 22], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19], [3, 11, 13, 16, 20, 21, 22, 23], false, true, false, none, .direct (473133190972415228265256170552375) (129738377566073750265640075640403)⟩)]

private theorem hEC_1623 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8780 ecItem_1623 = true := by
  decide +kernel

@[expose] def ecItem_1624 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 36, 38], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35], [4, 27, 29, 32, 36, 37, 38, 39], false, true, false, none, .direct (473133190972415228265256170552375) (129738377566073750265640075640403)⟩)]

private theorem hEC_1624 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8781 ecItem_1624 = true := by
  decide +kernel

@[expose] def ecItem_1625 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 52, 54], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51], [5, 43, 45, 48, 52, 53, 54, 55], false, true, false, none, .direct (473133190972415228265256170552375) (129738377566073750265640075640403)⟩)]

private theorem hEC_1625 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8782 ecItem_1625 = true := by
  decide +kernel

@[expose] def ecItem_1626 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 19, 20, 22], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18], [3, 11, 13, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (693344090696458657469525193896872) (190198920901198754390544234075797)⟩)]

private theorem hEC_1626 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8783 ecItem_1626 = true := by
  decide +kernel

@[expose] def ecItem_1627 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 35, 36, 38], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34], [4, 27, 29, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (693344090696458657469525193896872) (190198920901198754390544234075797)⟩)]

private theorem hEC_1627 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8784 ecItem_1627 = true := by
  decide +kernel

@[expose] def ecItem_1628 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 51, 52, 54], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50], [5, 43, 45, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (693344090696458657469525193896872) (190198920901198754390544234075797)⟩)]

private theorem hEC_1628 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8785 ecItem_1628 = true := by
  decide +kernel

@[expose] def ecItem_1629 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [22, 23], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 19, 20], [3, 13, 16, 21, 22, 23], false, true, false, none, .direct (250211638405023431452855272427230) (68507158026690023822086601855752)⟩)]

private theorem hEC_1629 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8786 ecItem_1629 = true := by
  decide +kernel

@[expose] def ecItem_1630 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [38, 39], [3, 5, 7, 25, 26, 27, 28, 30, 31, 33, 34, 35, 36], [4, 29, 32, 37, 38, 39], false, true, false, none, .direct (250211638405023431452855272427230) (68507158026690023822086601855752)⟩)]

private theorem hEC_1630 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8787 ecItem_1630 = true := by
  decide +kernel

@[expose] def ecItem_1631 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [54, 55], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50, 51, 52], [5, 45, 48, 53, 54, 55], false, true, false, none, .direct (250211638405023431452855272427230) (68507158026690023822086601855752)⟩)]

private theorem hEC_1631 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8788 ecItem_1631 = true := by
  decide +kernel

@[expose] def ecItem_1632 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [19, 22], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 20], [3, 13, 15, 16, 19, 21, 22, 23], false, true, false, none, .direct (487962613673787068772075269235470) (0)⟩)]

private theorem hEC_1632 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8789 ecItem_1632 = true := by
  decide +kernel

@[expose] def ecItem_1633 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [35, 38], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 36], [4, 29, 31, 32, 35, 37, 38, 39], false, true, false, none, .direct (487962613673787068772075269235470) (0)⟩)]

private theorem hEC_1633 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8790 ecItem_1633 = true := by
  decide +kernel

@[expose] def ecItem_1634 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [51, 54], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 52], [5, 45, 47, 48, 51, 53, 54, 55], false, true, false, none, .direct (487962613673787068772075269235470) (0)⟩)]

private theorem hEC_1634 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8791 ecItem_1634 = true := by
  decide +kernel

@[expose] def ecItem_1635 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [15, 22, 23], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 19, 20], [3, 13, 15, 16, 21, 22, 23], false, true, false, none, .direct (358923738182143790695913443120858) (98445172606796275795820763575254)⟩)]

private theorem hEC_1635 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8792 ecItem_1635 = true := by
  decide +kernel

@[expose] def ecItem_1636 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [31, 38, 39], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 35, 36], [4, 29, 31, 32, 37, 38, 39], false, true, false, none, .direct (358923738182143790695913443120858) (98445172606796275795820763575254)⟩)]

private theorem hEC_1636 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8793 ecItem_1636 = true := by
  decide +kernel

@[expose] def ecItem_1637 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [47, 54, 55], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 51, 52], [5, 45, 47, 48, 53, 54, 55], false, true, false, none, .direct (358923738182143790695913443120858) (98445172606796275795820763575254)⟩)]

private theorem hEC_1637 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8794 ecItem_1637 = true := by
  decide +kernel

@[expose] def ecItem_1638 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [20, 22, 23], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 19], [3, 13, 16, 20, 21, 22, 23], false, true, false, none, .direct (389967294267210096009490395215313) (106845181944840319669430366795148)⟩)]

private theorem hEC_1638 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8795 ecItem_1638 = true := by
  decide +kernel

@[expose] def ecItem_1639 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [36, 38, 39], [3, 5, 7, 25, 26, 27, 28, 30, 31, 33, 34, 35], [4, 29, 32, 36, 37, 38, 39], false, true, false, none, .direct (389967294267210096009490395215313) (106845181944840319669430366795148)⟩)]

private theorem hEC_1639 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8796 ecItem_1639 = true := by
  decide +kernel

@[expose] def ecItem_1640 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [52, 54, 55], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50, 51], [5, 45, 48, 52, 53, 54, 55], false, true, false, none, .direct (389967294267210096009490395215313) (106845181944840319669430366795148)⟩)]

private theorem hEC_1640 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8797 ecItem_1640 = true := by
  decide +kernel

@[expose] def ecItem_1641 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18], [3, 13, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (549365864566530146384701467897839) (150662148583762590624710772047399)⟩)]

private theorem hEC_1641 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8798 ecItem_1641 = true := by
  decide +kernel

@[expose] def ecItem_1642 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [35, 36, 38], [3, 5, 7, 25, 26, 27, 28, 30, 31, 33, 34], [4, 29, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (549365864566530146384701467897839) (150662148583762590624710772047399)⟩)]

private theorem hEC_1642 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8799 ecItem_1642 = true := by
  decide +kernel

@[expose] def ecItem_1643 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50], [5, 45, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (549365864566530146384701467897839) (150662148583762590624710772047399)⟩)]

private theorem hEC_1643 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8800 ecItem_1643 = true := by
  decide +kernel

@[expose] def ecItem_1644 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [15, 20, 22, 23], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 19], [3, 13, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (498679112899521224779816155706229) (136783180756831811648452610861293)⟩)]

private theorem hEC_1644 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8801 ecItem_1644 = true := by
  decide +kernel

@[expose] def ecItem_1645 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [31, 36, 38, 39], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 35], [4, 29, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (498679112899521224779816155706229) (136783180756831811648452610861293)⟩)]

private theorem hEC_1645 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8802 ecItem_1645 = true := by
  decide +kernel

@[expose] def ecItem_1646 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [47, 52, 54, 55], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 51], [5, 45, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (498679112899521224779816155706229) (136783180756831811648452610861293)⟩)]

private theorem hEC_1646 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8803 ecItem_1646 = true := by
  decide +kernel

@[expose] def ecItem_1647 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18], [3, 13, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (658077362515171102593307916923726) (180600129399024777788867340489523)⟩)]

private theorem hEC_1647 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8804 ecItem_1647 = true := by
  decide +kernel

@[expose] def ecItem_1648 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [31, 35, 36, 38], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34], [4, 29, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (658077362515171102593307916923726) (180600129399024777788867340489523)⟩)]

private theorem hEC_1648 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8805 ecItem_1648 = true := by
  decide +kernel

@[expose] def ecItem_1649 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50], [5, 45, 47, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (658077362515171102593307916923726) (180600129399024777788867340489523)⟩)]

private theorem hEC_1649 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8806 ecItem_1649 = true := by
  decide +kernel

theorem hEdgeClauseChunk_32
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
    ∀ j, 8757 ≤ j → j < 8807 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8757 + (j - 8757) := by omega
  have hlt : j - 8757 < 50 := by omega
  rw [hsub]
  exact match j - 8757, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8757 ecItem_1600 hEC_1600 8757 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8758 ecItem_1601 hEC_1601 8758 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8759 ecItem_1602 hEC_1602 8759 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8760 ecItem_1603 hEC_1603 8760 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8761 ecItem_1604 hEC_1604 8761 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8762 ecItem_1605 hEC_1605 8762 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8763 ecItem_1606 hEC_1606 8763 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8764 ecItem_1607 hEC_1607 8764 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8765 ecItem_1608 hEC_1608 8765 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8766 ecItem_1609 hEC_1609 8766 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8767 ecItem_1610 hEC_1610 8767 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8768 ecItem_1611 hEC_1611 8768 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8769 ecItem_1612 hEC_1612 8769 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8770 ecItem_1613 hEC_1613 8770 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8771 ecItem_1614 hEC_1614 8771 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8772 ecItem_1615 hEC_1615 8772 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8773 ecItem_1616 hEC_1616 8773 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8774 ecItem_1617 hEC_1617 8774 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8775 ecItem_1618 hEC_1618 8775 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8776 ecItem_1619 hEC_1619 8776 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8777 ecItem_1620 hEC_1620 8777 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8778 ecItem_1621 hEC_1621 8778 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8779 ecItem_1622 hEC_1622 8779 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8780 ecItem_1623 hEC_1623 8780 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8781 ecItem_1624 hEC_1624 8781 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8782 ecItem_1625 hEC_1625 8782 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8783 ecItem_1626 hEC_1626 8783 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8784 ecItem_1627 hEC_1627 8784 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8785 ecItem_1628 hEC_1628 8785 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8786 ecItem_1629 hEC_1629 8786 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8787 ecItem_1630 hEC_1630 8787 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8788 ecItem_1631 hEC_1631 8788 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8789 ecItem_1632 hEC_1632 8789 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8790 ecItem_1633 hEC_1633 8790 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8791 ecItem_1634 hEC_1634 8791 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8792 ecItem_1635 hEC_1635 8792 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8793 ecItem_1636 hEC_1636 8793 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8794 ecItem_1637 hEC_1637 8794 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8795 ecItem_1638 hEC_1638 8795 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8796 ecItem_1639 hEC_1639 8796 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8797 ecItem_1640 hEC_1640 8797 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8798 ecItem_1641 hEC_1641 8798 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8799 ecItem_1642 hEC_1642 8799 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8800 ecItem_1643 hEC_1643 8800 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8801 ecItem_1644 hEC_1644 8801 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8802 ecItem_1645 hEC_1645 8802 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8803 ecItem_1646 hEC_1646 8803 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8804 ecItem_1647 hEC_1647 8804 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8805 ecItem_1648 hEC_1648 8805 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8806 ecItem_1649 hEC_1649 8806 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
