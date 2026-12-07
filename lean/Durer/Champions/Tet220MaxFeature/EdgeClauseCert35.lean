module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1750 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (969282396251975108964942703786846) (266124878203006018542708948049867)⟩)]

private theorem hEC_1750 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8907 ecItem_1750 = true := by
  decide +kernel

@[expose] def ecItem_1751 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31, 35, 36, 38], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (969282396251975108964942703786846) (266124878203006018542708948049867)⟩)]

private theorem hEC_1751 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8908 ecItem_1751 = true := by
  decide +kernel

@[expose] def ecItem_1752 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 36], [4, 27, 31, 32, 37, 38, 39, 40], false, true, false, none, .direct (400105269923565879557250894459937) (101375431187561574881748567157823)⟩)]

private theorem hEC_1752 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8909 ecItem_1752 = true := by
  decide +kernel

@[expose] def ecItem_1753 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 52], [5, 43, 47, 48, 53, 54, 55, 56], false, true, false, none, .direct (400105269923565879557250894459937) (101375431187561574881748567157823)⟩)]

private theorem hEC_1753 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8910 ecItem_1753 = true := by
  decide +kernel

@[expose] def ecItem_1754 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 20], [3, 11, 15, 16, 21, 22, 23, 24], false, true, false, none, .direct (400105269923565879557250894459937) (101375431187561574881748567157823)⟩)]

private theorem hEC_1754 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8911 ecItem_1754 = true := by
  decide +kernel

@[expose] def ecItem_1755 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 31, 34, 36], [3, 5, 7, 25, 26, 30, 33, 35], [4, 27, 28, 29, 31, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2198193727326496203892188712834014) (387496578596883793629254311549362)⟩)]

private theorem hEC_1755 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8912 ecItem_1755 = true := by
  decide +kernel

@[expose] def ecItem_1756 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 47, 50, 52], [3, 4, 8, 41, 42, 46, 49, 51], [5, 43, 44, 45, 47, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2198193727326496203892188712834014) (387496578596883793629254311549362)⟩)]

private theorem hEC_1756 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8913 ecItem_1756 = true := by
  decide +kernel

@[expose] def ecItem_1757 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 15, 18, 20], [4, 5, 6, 9, 10, 14, 17, 19], [3, 11, 12, 13, 15, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2198193727326496203892188712834014) (387496578596883793629254311549362)⟩)]

private theorem hEC_1757 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8914 ecItem_1757 = true := by
  decide +kernel

@[expose] def ecItem_1758 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [15], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1758 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8915 ecItem_1758 = true := by
  decide +kernel

@[expose] def ecItem_1759 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [31], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1759 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8916 ecItem_1759 = true := by
  decide +kernel

@[expose] def ecItem_1760 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [47], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1760 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8917 ecItem_1760 = true := by
  decide +kernel

@[expose] def ecItem_1761 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(81, 4, ⟨9, 10, [14], [3, 6], [9, 14, 15, 16], false, true, false, none, .direct (722916794653090334714851646153695623) (70918253052199688460527029596377)⟩)]

private theorem hEC_1761 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8918 ecItem_1761 = true := by
  decide +kernel

@[expose] def ecItem_1762 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 4, ⟨25, 26, [30], [4, 7], [25, 30, 31, 32], false, true, false, none, .direct (722916794653090334714851646153695623) (70918253052199688460527029596377)⟩)]

private theorem hEC_1762 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8919 ecItem_1762 = true := by
  decide +kernel

@[expose] def ecItem_1763 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(178, 4, ⟨41, 42, [46], [5, 8], [41, 46, 47, 48], false, true, false, none, .direct (722916794653090334714851646153695623) (70918253052199688460527029596377)⟩)]

private theorem hEC_1763 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8920 ecItem_1763 = true := by
  decide +kernel

@[expose] def ecItem_1764 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [13], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 391570216866112081180411715125248), (10, 390684827011590227252780562644992), (13, 325069522157842352700695024500736), (15, 401383592235158782020952277385216), (16, 379666623091841596858814018093056), (17, 325076056141546509098511113388032), (18, 398481307508105510496733705011200), (19, 334419446691140261973329096736768), (21, 332994101357119972332790251257856), (23, 396275114399629403133283261218816), (24, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1764 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8921 ecItem_1764 = true := by
  decide +kernel

@[expose] def ecItem_1765 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [29], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 391570216866112081180411715125248), (26, 390684827011590227252780562644992), (29, 325069522157842352700695024500736), (31, 401383592235158782020952277385216), (32, 379666623091841596858814018093056), (33, 325076056141546509098511113388032), (34, 398481307508105510496733705011200), (35, 334419446691140261973329096736768), (37, 332994101357119972332790251257856), (39, 396275114399629403133283261218816), (40, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1765 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8922 ecItem_1765 = true := by
  decide +kernel

@[expose] def ecItem_1766 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [45], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 391570216866112081180411715125248), (42, 390684827011590227252780562644992), (45, 325069522157842352700695024500736), (47, 401383592235158782020952277385216), (48, 379666623091841596858814018093056), (49, 325076056141546509098511113388032), (50, 398481307508105510496733705011200), (51, 334419446691140261973329096736768), (53, 332994101357119972332790251257856), (55, 396275114399629403133283261218816), (56, 380791616301784091383114456104960)]⟩, .base⟩)]

private theorem hEC_1766 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8923 ecItem_1766 = true := by
  decide +kernel

@[expose] def ecItem_1767 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 54, 55], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51, 52], [5, 43, 48, 53, 54, 55, 56], false, true, false, none, .direct (346645303616864990999432045560287) (87712002921415460709720313633931)⟩)]

private theorem hEC_1767 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8924 ecItem_1767 = true := by
  decide +kernel

@[expose] def ecItem_1768 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 22, 23], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 20], [3, 11, 16, 21, 22, 23, 24], false, true, false, none, .direct (346645303616864990999432045560287) (87712002921415460709720313633931)⟩)]

private theorem hEC_1768 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8925 ecItem_1768 = true := by
  decide +kernel

@[expose] def ecItem_1769 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 38, 39], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35, 36], [4, 27, 32, 37, 38, 39, 40], false, true, false, none, .direct (346645303616864990999432045560287) (87712002921415460709720313633931)⟩)]

private theorem hEC_1769 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8926 ecItem_1769 = true := by
  decide +kernel

@[expose] def ecItem_1770 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [10], [4, 5, 6, 9, 14, 17], [3, 10, 11, 12, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1915086427450707025101631112027841) (0)⟩)]

private theorem hEC_1770 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8927 ecItem_1770 = true := by
  decide +kernel

@[expose] def ecItem_1771 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 50, 52], [3, 4, 8, 41, 42, 44, 47, 49, 51], [5, 43, 46, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2045144673231770078869849006870177) (517603926184801323405475156726355)⟩)]

private theorem hEC_1771 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8928 ecItem_1771 = true := by
  decide +kernel

@[expose] def ecItem_1772 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 18, 20], [4, 5, 6, 9, 10, 12, 15, 17, 19], [3, 11, 14, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2045144673231770078869849006870177) (517603926184801323405475156726355)⟩)]

private theorem hEC_1772 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8929 ecItem_1772 = true := by
  decide +kernel

@[expose] def ecItem_1773 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 34, 36], [3, 5, 7, 25, 26, 28, 31, 33, 35], [4, 27, 30, 32, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2045144673231770078869849006870177) (517603926184801323405475156726355)⟩)]

private theorem hEC_1773 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8930 ecItem_1773 = true := by
  decide +kernel

@[expose] def ecItem_1774 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 50, 52], [3, 4, 8, 41, 42, 47, 49, 51], [5, 43, 44, 46, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2113539765065985239220445210668956) (534955387151935260172486537201953)⟩)]

private theorem hEC_1774 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8931 ecItem_1774 = true := by
  decide +kernel

@[expose] def ecItem_1775 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 18, 20], [4, 5, 6, 9, 10, 15, 17, 19], [3, 11, 12, 14, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2113539765065985239220445210668956) (534955387151935260172486537201953)⟩)]

private theorem hEC_1775 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8932 ecItem_1775 = true := by
  decide +kernel

@[expose] def ecItem_1776 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 54], [3, 4, 8, 41, 42, 47, 49, 50, 51, 52], [5, 43, 44, 46, 48, 53, 54, 55, 56], false, true, false, none, .direct (452291003629175084100324050028819) (114590286530264591693163991911087)⟩)]

private theorem hEC_1776 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8933 ecItem_1776 = true := by
  decide +kernel

@[expose] def ecItem_1777 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 22], [4, 5, 6, 9, 10, 15, 17, 18, 19, 20], [3, 11, 12, 14, 16, 21, 22, 23, 24], false, true, false, none, .direct (452291003629175084100324050028819) (114590286530264591693163991911087)⟩)]

private theorem hEC_1777 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8934 ecItem_1777 = true := by
  decide +kernel

@[expose] def ecItem_1778 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 52, 54], [3, 4, 8, 41, 42, 47, 49, 50, 51], [5, 43, 44, 46, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (577167338346043282279401043842804) (146213489406993093628470412611155)⟩)]

private theorem hEC_1778 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8935 ecItem_1778 = true := by
  decide +kernel

@[expose] def ecItem_1779 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 20, 22], [4, 5, 6, 9, 10, 15, 17, 18, 19], [3, 11, 12, 14, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (577167338346043282279401043842804) (146213489406993093628470412611155)⟩)]

private theorem hEC_1779 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8936 ecItem_1779 = true := by
  decide +kernel

@[expose] def ecItem_1780 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 52], [3, 4, 8, 41, 42, 47, 49, 50, 51, 54], [5, 43, 44, 46, 48, 52, 53, 55, 56], false, true, false, none, .direct (467483947169168851014383624860930) (118481369000727856057709998512270)⟩)]

private theorem hEC_1780 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8937 ecItem_1780 = true := by
  decide +kernel

@[expose] def ecItem_1781 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 20], [4, 5, 6, 9, 10, 15, 17, 18, 19, 22], [3, 11, 12, 14, 16, 20, 21, 23, 24], false, true, false, none, .direct (467483947169168851014383624860930) (118481369000727856057709998512270)⟩)]

private theorem hEC_1781 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8938 ecItem_1781 = true := by
  decide +kernel

@[expose] def ecItem_1782 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 55], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51, 52, 54], [5, 43, 46, 48, 53, 55, 56], false, true, false, none, .direct (325953384428668610406865188068481) (82580298833274704478370397034839)⟩)]

private theorem hEC_1782 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8939 ecItem_1782 = true := by
  decide +kernel

@[expose] def ecItem_1783 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 23], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 20, 22], [3, 11, 14, 16, 21, 23, 24], false, true, false, none, .direct (325953384428668610406865188068481) (82580298833274704478370397034839)⟩)]

private theorem hEC_1783 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8940 ecItem_1783 = true := by
  decide +kernel

@[expose] def ecItem_1784 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 39], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35, 36, 38], [4, 27, 30, 32, 37, 39, 40], false, true, false, none, .direct (325953384428668610406865188068481) (82580298833274704478370397034839)⟩)]

private theorem hEC_1784 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8941 ecItem_1784 = true := by
  decide +kernel

@[expose] def ecItem_1785 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 52], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51, 54], [5, 43, 46, 48, 52, 53, 55, 56], false, true, false, none, .direct (399086432733241790550147145274859) (101129794579806959286221018102412)⟩)]

private theorem hEC_1785 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8942 ecItem_1785 = true := by
  decide +kernel

@[expose] def ecItem_1786 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 20], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 22], [3, 11, 14, 16, 20, 21, 23, 24], false, true, false, none, .direct (399086432733241790550147145274859) (101129794579806959286221018102412)⟩)]

private theorem hEC_1786 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8943 ecItem_1786 = true := by
  decide +kernel

@[expose] def ecItem_1787 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 36], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35, 38], [4, 27, 30, 32, 36, 37, 39, 40], false, true, false, none, .direct (399086432733241790550147145274859) (101129794579806959286221018102412)⟩)]

private theorem hEC_1787 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8944 ecItem_1787 = true := by
  decide +kernel

@[expose] def ecItem_1788 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [34], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (544507535663879027559531610524371619) (0)⟩)]

private theorem hEC_1788 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8945 ecItem_1788 = true := by
  decide +kernel

@[expose] def ecItem_1789 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [50], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (544507535663879027559531610524371619) (0)⟩)]

private theorem hEC_1789 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8946 ecItem_1789 = true := by
  decide +kernel

@[expose] def ecItem_1790 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [18], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (544507535663879027559531610524371619) (0)⟩)]

private theorem hEC_1790 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8947 ecItem_1790 = true := by
  decide +kernel

@[expose] def ecItem_1791 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20, 22], [3, 11, 14, 15, 16, 21, 23, 24], false, true, false, none, .direct (379413379469992689646191275028697) (96243728444539694811569104692516)⟩)]

private theorem hEC_1791 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8948 ecItem_1791 = true := by
  decide +kernel

@[expose] def ecItem_1792 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36, 38], [4, 27, 30, 31, 32, 37, 39, 40], false, true, false, none, .direct (379413379469992689646191275028697) (96243728444539694811569104692516)⟩)]

private theorem hEC_1792 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8949 ecItem_1792 = true := by
  decide +kernel

@[expose] def ecItem_1793 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52, 54], [5, 43, 46, 47, 48, 53, 55, 56], false, true, false, none, .direct (379413379469992689646191275028697) (96243728444539694811569104692516)⟩)]

private theorem hEC_1793 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8950 ecItem_1793 = true := by
  decide +kernel

@[expose] def ecItem_1794 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [4], [3, 8, 41, 42, 49], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 43, 47, 48, 50, 51, 53, 55, 56], [(4, 70781747322472591235635715774611456), (43, 3756506618407978637018063320165384192), (47, 3388053902944530614225862517151760384), (48, 3471555611629211786573106866097750016), (50, 3193846100656562599649381118998740992), (51, 3584146984400800653384939461150769152), (53, 3637283010877241233269841858951905280), (55, 3519717330652081694515862373312495616), (56, 3516699597904760840254996501265121280)]⟩, .direct (2968996356361149546284646946350486751) (1229197059482088284532366367731198226)⟩)]

private theorem hEC_1794 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8951 ecItem_1794 = true := by
  decide +kernel

@[expose] def ecItem_1795 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [44, 50, 51, 52], [3, 4, 8, 41, 42, 43, 46, 49], [5, 44, 45, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2213303547270330983213694733808008) (390139064995187371984556627442581)⟩)]

private theorem hEC_1795 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8952 ecItem_1795 = true := by
  decide +kernel

@[expose] def ecItem_1796 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 18, 19, 20], [4, 5, 6, 9, 10, 11, 14, 17], [3, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2213303547270330983213694733808008) (390139064995187371984556627442581)⟩)]

private theorem hEC_1796 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8953 ecItem_1796 = true := by
  decide +kernel

@[expose] def ecItem_1797 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 34, 35, 36], [3, 5, 7, 25, 26, 27, 30, 33], [4, 28, 29, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2213303547270330983213694733808008) (390139064995187371984556627442581)⟩)]

private theorem hEC_1797 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8954 ecItem_1797 = true := by
  decide +kernel

@[expose] def ecItem_1798 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 31, 35, 36], [3, 5, 7, 25, 26, 28, 30, 33, 34, 38], [4, 27, 31, 32, 35, 36, 37, 39, 40], false, true, false, none, .direct (615727490067699751800840307219550) (156063923297051684342644179056456)⟩)]

private theorem hEC_1798 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8955 ecItem_1798 = true := by
  decide +kernel

@[expose] def ecItem_1799 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 47, 51, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 54], [5, 43, 47, 48, 51, 52, 53, 55, 56], false, true, false, none, .direct (615727490067699751800840307219550) (156063923297051684342644179056456)⟩)]

private theorem hEC_1799 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8956 ecItem_1799 = true := by
  decide +kernel

theorem hEdgeClauseChunk_35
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
    ∀ j, 8907 ≤ j → j < 8957 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8907 + (j - 8907) := by omega
  have hlt : j - 8907 < 50 := by omega
  rw [hsub]
  exact match j - 8907, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8907 ecItem_1750 hEC_1750 8907 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8908 ecItem_1751 hEC_1751 8908 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8909 ecItem_1752 hEC_1752 8909 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8910 ecItem_1753 hEC_1753 8910 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8911 ecItem_1754 hEC_1754 8911 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8912 ecItem_1755 hEC_1755 8912 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8913 ecItem_1756 hEC_1756 8913 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8914 ecItem_1757 hEC_1757 8914 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8915 ecItem_1758 hEC_1758 8915 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8916 ecItem_1759 hEC_1759 8916 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8917 ecItem_1760 hEC_1760 8917 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8918 ecItem_1761 hEC_1761 8918 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8919 ecItem_1762 hEC_1762 8919 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8920 ecItem_1763 hEC_1763 8920 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8921 ecItem_1764 hEC_1764 8921 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8922 ecItem_1765 hEC_1765 8922 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8923 ecItem_1766 hEC_1766 8923 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8924 ecItem_1767 hEC_1767 8924 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8925 ecItem_1768 hEC_1768 8925 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8926 ecItem_1769 hEC_1769 8926 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8927 ecItem_1770 hEC_1770 8927 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8928 ecItem_1771 hEC_1771 8928 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8929 ecItem_1772 hEC_1772 8929 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8930 ecItem_1773 hEC_1773 8930 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8931 ecItem_1774 hEC_1774 8931 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8932 ecItem_1775 hEC_1775 8932 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8933 ecItem_1776 hEC_1776 8933 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8934 ecItem_1777 hEC_1777 8934 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8935 ecItem_1778 hEC_1778 8935 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8936 ecItem_1779 hEC_1779 8936 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8937 ecItem_1780 hEC_1780 8937 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8938 ecItem_1781 hEC_1781 8938 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8939 ecItem_1782 hEC_1782 8939 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8940 ecItem_1783 hEC_1783 8940 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8941 ecItem_1784 hEC_1784 8941 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8942 ecItem_1785 hEC_1785 8942 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8943 ecItem_1786 hEC_1786 8943 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8944 ecItem_1787 hEC_1787 8944 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8945 ecItem_1788 hEC_1788 8945 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8946 ecItem_1789 hEC_1789 8946 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8947 ecItem_1790 hEC_1790 8947 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8948 ecItem_1791 hEC_1791 8948 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8949 ecItem_1792 hEC_1792 8949 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8950 ecItem_1793 hEC_1793 8950 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8951 ecItem_1794 hEC_1794 8951 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8952 ecItem_1795 hEC_1795 8952 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8953 ecItem_1796 hEC_1796 8953 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8954 ecItem_1797 hEC_1797 8954 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8955 ecItem_1798 hEC_1798 8955 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8956 ecItem_1799 hEC_1799 8956 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
