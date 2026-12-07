module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1800 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 15, 19, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 22], [3, 11, 15, 16, 19, 20, 21, 23, 24], false, true, false, none, .direct (615727490067699751800840307219550) (156063923297051684342644179056456)⟩)]

private theorem hEC_1800 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8957 ecItem_1800 = true := by
  decide +kernel

@[expose] def ecItem_1801 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 35], [3, 5, 7, 25, 26, 28, 31, 33, 34, 36, 38], [4, 27, 30, 32, 35, 37, 39, 40], false, true, false, none, .direct (474639480742713992910028081832565) (120304006324649326928692243469110)⟩)]

private theorem hEC_1801 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8958 ecItem_1801 = true := by
  decide +kernel

@[expose] def ecItem_1802 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 51], [3, 4, 8, 41, 42, 44, 47, 49, 50, 52, 54], [5, 43, 46, 48, 51, 53, 55, 56], false, true, false, none, .direct (474639480742713992910028081832565) (120304006324649326928692243469110)⟩)]

private theorem hEC_1802 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8959 ecItem_1802 = true := by
  decide +kernel

@[expose] def ecItem_1803 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 19], [4, 5, 6, 9, 10, 12, 15, 17, 18, 20, 22], [3, 11, 14, 16, 19, 21, 23, 24], false, true, false, none, .direct (474639480742713992910028081832565) (120304006324649326928692243469110)⟩)]

private theorem hEC_1803 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8960 ecItem_1803 = true := by
  decide +kernel

@[expose] def ecItem_1804 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 35, 36], [3, 5, 7, 25, 26, 28, 33, 34, 38], [4, 27, 30, 31, 32, 35, 36, 37, 39, 40], false, true, false, none, .direct (704718829535350732800620185608607) (178664333371092304991640768984966)⟩)]

private theorem hEC_1804 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8961 ecItem_1804 = true := by
  decide +kernel

@[expose] def ecItem_1805 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 51, 52], [3, 4, 8, 41, 42, 44, 49, 50, 54], [5, 43, 46, 47, 48, 51, 52, 53, 55, 56], false, true, false, none, .direct (704718829535350732800620185608607) (178664333371092304991640768984966)⟩)]

private theorem hEC_1805 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8962 ecItem_1805 = true := by
  decide +kernel

@[expose] def ecItem_1806 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 19, 20], [4, 5, 6, 9, 10, 12, 17, 18, 22], [3, 11, 14, 15, 16, 19, 20, 21, 23, 24], false, true, false, none, .direct (704718829535350732800620185608607) (178664333371092304991640768984966)⟩)]

private theorem hEC_1806 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8963 ecItem_1806 = true := by
  decide +kernel

@[expose] def ecItem_1807 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 35, 38], [3, 5, 7, 25, 26, 28, 31, 33, 34, 36], [4, 27, 30, 32, 35, 37, 38, 39, 40], false, true, false, none, .direct (584322849990881911603152656392649) (148036125703446248444802482588150)⟩)]

private theorem hEC_1807 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8964 ecItem_1807 = true := by
  decide +kernel

@[expose] def ecItem_1808 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 51, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50, 52], [5, 43, 46, 48, 51, 53, 54, 55, 56], false, true, false, none, .direct (584322849990881911603152656392649) (148036125703446248444802482588150)⟩)]

private theorem hEC_1808 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8965 ecItem_1808 = true := by
  decide +kernel

@[expose] def ecItem_1809 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 19, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18, 20], [3, 11, 14, 16, 19, 21, 22, 23, 24], false, true, false, none, .direct (584322849990881911603152656392649) (148036125703446248444802482588150)⟩)]

private theorem hEC_1809 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8966 ecItem_1809 = true := by
  decide +kernel

@[expose] def ecItem_1810 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 36], [3, 5, 7, 25, 26, 28, 33, 34, 35, 38], [4, 27, 30, 31, 32, 36, 37, 39, 40], false, true, false, none, .direct (504289911918495055274379534081498) (127866940560130906242966283445380)⟩)]

private theorem hEC_1810 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8967 ecItem_1810 = true := by
  decide +kernel

@[expose] def ecItem_1811 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 52], [3, 4, 8, 41, 42, 44, 49, 50, 51, 54], [5, 43, 46, 47, 48, 52, 53, 55, 56], false, true, false, none, .direct (504289911918495055274379534081498) (127866940560130906242966283445380)⟩)]

private theorem hEC_1811 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8968 ecItem_1811 = true := by
  decide +kernel

@[expose] def ecItem_1812 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 20], [4, 5, 6, 9, 10, 12, 17, 18, 19, 22], [3, 11, 14, 15, 16, 20, 21, 23, 24], false, true, false, none, .direct (504289911918495055274379534081498) (127866940560130906242966283445380)⟩)]

private theorem hEC_1812 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8969 ecItem_1812 = true := by
  decide +kernel

@[expose] def ecItem_1813 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 36, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35], [4, 27, 30, 31, 32, 36, 37, 38, 39, 40], false, true, false, none, .direct (613973217711217176209689328999829) (155599056961558252756100874421757)⟩)]

private theorem hEC_1813 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8970 ecItem_1813 = true := by
  decide +kernel

@[expose] def ecItem_1814 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51], [5, 43, 46, 47, 48, 52, 53, 54, 55, 56], false, true, false, none, .direct (613973217711217176209689328999829) (155599056961558252756100874421757)⟩)]

private theorem hEC_1814 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8971 ecItem_1814 = true := by
  decide +kernel

@[expose] def ecItem_1815 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19], [3, 11, 14, 15, 16, 20, 21, 22, 23, 24], false, true, false, none, .direct (613973217711217176209689328999829) (155599056961558252756100874421757)⟩)]

private theorem hEC_1815 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8972 ecItem_1815 = true := by
  decide +kernel

@[expose] def ecItem_1816 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 34, 36], [3, 5, 7, 25, 26, 28, 33, 35], [4, 27, 30, 31, 32, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2150344392112560068364326525172570) (544340895946019817358942905734202)⟩)]

private theorem hEC_1816 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8973 ecItem_1816 = true := by
  decide +kernel

@[expose] def ecItem_1817 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 50, 52], [3, 4, 8, 41, 42, 44, 49, 51], [5, 43, 46, 47, 48, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2150344392112560068364326525172570) (544340895946019817358942905734202)⟩)]

private theorem hEC_1817 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8974 ecItem_1817 = true := by
  decide +kernel

@[expose] def ecItem_1818 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 18, 20], [4, 5, 6, 9, 10, 12, 17, 19], [3, 11, 14, 15, 16, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2150344392112560068364326525172570) (544340895946019817358942905734202)⟩)]

private theorem hEC_1818 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8975 ecItem_1818 = true := by
  decide +kernel

@[expose] def ecItem_1819 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 31, 34, 36], [3, 5, 7, 25, 26, 27, 30, 33, 35], [4, 28, 29, 31, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2060222284812784562601545582513326) (363147395383197739416590079436082)⟩)]

private theorem hEC_1819 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8976 ecItem_1819 = true := by
  decide +kernel

@[expose] def ecItem_1820 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [44, 47, 50, 52], [3, 4, 8, 41, 42, 43, 46, 49, 51], [5, 44, 45, 47, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2060222284812784562601545582513326) (363147395383197739416590079436082)⟩)]

private theorem hEC_1820 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8977 ecItem_1820 = true := by
  decide +kernel

@[expose] def ecItem_1821 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 15, 18, 20], [4, 5, 6, 9, 10, 11, 14, 17, 19], [3, 12, 13, 15, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2060222284812784562601545582513326) (363147395383197739416590079436082)⟩)]

private theorem hEC_1821 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8978 ecItem_1821 = true := by
  decide +kernel

@[expose] def ecItem_1822 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 54], [3, 4, 8, 41, 42, 46, 49, 50, 51, 52], [5, 43, 44, 47, 48, 53, 54, 55, 56], false, true, false, none, .direct (468502774581738567921880937314702) (118727005151266524691479574397632)⟩)]

private theorem hEC_1822 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8979 ecItem_1822 = true := by
  decide +kernel

@[expose] def ecItem_1823 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 22], [4, 5, 6, 9, 10, 14, 17, 18, 19, 20], [3, 11, 12, 15, 16, 21, 22, 23, 24], false, true, false, none, .direct (468502774581738567921880937314702) (118727005151266524691479574397632)⟩)]

private theorem hEC_1823 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8980 ecItem_1823 = true := by
  decide +kernel

@[expose] def ecItem_1824 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 54, 55], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 52], [5, 43, 44, 48, 53, 54, 55, 56], false, true, false, none, .direct (415042872095519580087518405457252) (105063579884506370235668613319906)⟩)]

private theorem hEC_1824 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8981 ecItem_1824 = true := by
  decide +kernel

@[expose] def ecItem_1825 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 22, 23], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 20], [3, 11, 12, 16, 21, 22, 23, 24], false, true, false, none, .direct (415042872095519580087518405457252) (105063579884506370235668613319906)⟩)]

private theorem hEC_1825 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8982 ecItem_1825 = true := by
  decide +kernel

@[expose] def ecItem_1826 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 54], [3, 4, 8, 41, 42, 46, 47, 49, 50, 51, 52, 55], [5, 43, 44, 48, 53, 54, 56], false, true, false, none, .direct (311555534933093761107981955191233) (78916129834046106756289387380319)⟩)]

private theorem hEC_1826 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8983 ecItem_1826 = true := by
  decide +kernel

@[expose] def ecItem_1827 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 22], [4, 5, 6, 9, 10, 14, 15, 17, 18, 19, 20, 23], [3, 11, 12, 16, 21, 22, 24], false, true, false, none, .direct (311555534933093761107981955191233) (78916129834046106756289387380319)⟩)]

private theorem hEC_1827 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8984 ecItem_1827 = true := by
  decide +kernel

@[expose] def ecItem_1828 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [40], [3, 5, 7], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1828 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8985 ecItem_1828 = true := by
  decide +kernel

@[expose] def ecItem_1829 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [56], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1829 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8986 ecItem_1829 = true := by
  decide +kernel

@[expose] def ecItem_1830 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [24], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1830 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8987 ecItem_1830 = true := by
  decide +kernel

@[expose] def ecItem_1831 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 51, 52], [3, 4, 8, 41, 42, 46, 49, 50, 54], [5, 43, 44, 47, 48, 51, 52, 53, 55, 56], false, true, false, none, .direct (684124713747228187737552086361544) (173415484092867775123961931657387)⟩)]

private theorem hEC_1831 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8988 ecItem_1831 = true := by
  decide +kernel

@[expose] def ecItem_1832 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 19, 20], [4, 5, 6, 9, 10, 14, 17, 18, 22], [3, 11, 12, 15, 16, 19, 20, 21, 23, 24], false, true, false, none, .direct (684124713747228187737552086361544) (173415484092867775123961931657387)⟩)]

private theorem hEC_1832 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8989 ecItem_1832 = true := by
  decide +kernel

@[expose] def ecItem_1833 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 47, 51, 52, 54], [3, 4, 8, 41, 42, 46, 49, 50], [5, 43, 44, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (793807599732425443545539601130126) (201147580851401658453595017545987)⟩)]

private theorem hEC_1833 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8990 ecItem_1833 = true := by
  decide +kernel

@[expose] def ecItem_1834 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18], [3, 11, 12, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (793807599732425443545539601130126) (201147580851401658453595017545987)⟩)]

private theorem hEC_1834 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8991 ecItem_1834 = true := by
  decide +kernel

@[expose] def ecItem_1835 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 15], [4, 5, 6, 9, 10, 17, 18, 19, 20, 22], [3, 11, 12, 14, 15, 16, 21, 23, 24], false, true, false, none, .direct (447810923076698109938076722004715) (113595304224088558299808150389068)⟩)]

private theorem hEC_1835 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8992 ecItem_1835 = true := by
  decide +kernel

@[expose] def ecItem_1836 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 47], [3, 4, 8, 41, 42, 49, 50, 51, 52, 54], [5, 43, 44, 46, 47, 48, 53, 55, 56], false, true, false, none, .direct (447810923076698109938076722004715) (113595304224088558299808150389068)⟩)]

private theorem hEC_1836 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8993 ecItem_1836 = true := by
  decide +kernel

@[expose] def ecItem_1837 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 15, 19, 22], [4, 5, 6, 9, 10, 14, 17, 18, 20], [3, 11, 12, 13, 15, 19, 21, 22, 23, 24], false, true, false, none, .direct (699913712053585218070474534396478) (123494707716007567244687186905256)⟩)]

private theorem hEC_1837 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8994 ecItem_1837 = true := by
  decide +kernel

@[expose] def ecItem_1838 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 31, 35, 38], [3, 5, 7, 25, 26, 30, 33, 34, 36], [4, 27, 28, 29, 31, 35, 37, 38, 39, 40], false, true, false, none, .direct (699913712053585218070474534396478) (123494707716007567244687186905256)⟩)]

private theorem hEC_1838 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8995 ecItem_1838 = true := by
  decide +kernel

@[expose] def ecItem_1839 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 51, 54], [3, 4, 8, 41, 42, 44, 49, 50, 52], [5, 43, 45, 46, 47, 51, 53, 54, 55, 56], false, true, false, none, .direct (722922193474374553561151153063858) (127570968275640643850189979700688)⟩)]

private theorem hEC_1839 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8996 ecItem_1839 = true := by
  decide +kernel

@[expose] def ecItem_1840 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 19, 22], [4, 5, 6, 9, 10, 12, 17, 18, 20], [3, 11, 13, 14, 15, 19, 21, 22, 23, 24], false, true, false, none, .direct (722922193474374553561151153063858) (127570968275640643850189979700688)⟩)]

private theorem hEC_1840 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8997 ecItem_1840 = true := by
  decide +kernel

@[expose] def ecItem_1841 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 35, 38], [3, 5, 7, 25, 26, 28, 33, 34, 36], [4, 27, 29, 30, 31, 35, 37, 38, 39, 40], false, true, false, none, .direct (722922193474374553561151153063858) (127570968275640643850189979700688)⟩)]

private theorem hEC_1841 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8998 ecItem_1841 = true := by
  decide +kernel

@[expose] def ecItem_1842 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52], [5, 43, 45, 46, 47, 53, 54, 55, 56], false, true, false, none, .direct (512993850349576153008119939242830) (90528212394254143657418020142282)⟩)]

private theorem hEC_1842 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8999 ecItem_1842 = true := by
  decide +kernel

@[expose] def ecItem_1843 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20], [3, 11, 13, 14, 15, 21, 22, 23, 24], false, true, false, none, .direct (512993850349576153008119939242830) (90528212394254143657418020142282)⟩)]

private theorem hEC_1843 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9000 ecItem_1843 = true := by
  decide +kernel

@[expose] def ecItem_1844 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36], [4, 27, 29, 30, 31, 37, 38, 39, 40], false, true, false, none, .direct (512993850349576153008119939242830) (90528212394254143657418020142282)⟩)]

private theorem hEC_1844 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9001 ecItem_1844 = true := by
  decide +kernel

@[expose] def ecItem_1845 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51], [5, 43, 45, 46, 47, 52, 53, 54, 55, 56], false, true, false, none, .direct (642569615246047356857309345189039) (113377789715090637495306690265767)⟩)]

private theorem hEC_1845 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9002 ecItem_1845 = true := by
  decide +kernel

@[expose] def ecItem_1846 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19], [3, 11, 13, 14, 15, 20, 21, 22, 23, 24], false, true, false, none, .direct (642569615246047356857309345189039) (113377789715090637495306690265767)⟩)]

private theorem hEC_1846 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9003 ecItem_1846 = true := by
  decide +kernel

@[expose] def ecItem_1847 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 36, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35], [4, 27, 29, 30, 31, 36, 37, 38, 39, 40], false, true, false, none, .direct (642569615246047356857309345189039) (113377789715090637495306690265767)⟩)]

private theorem hEC_1847 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9004 ecItem_1847 = true := by
  decide +kernel

@[expose] def ecItem_1848 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 15, 22], [4, 5, 6, 9, 10, 17, 18, 19, 20], [3, 11, 12, 13, 14, 15, 21, 22, 23, 24], false, true, false, none, .direct (585342328949134021034055193414930) (103302800601600125806074153463389)⟩)]

private theorem hEC_1848 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9005 ecItem_1848 = true := by
  decide +kernel

@[expose] def ecItem_1849 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 31, 38], [3, 5, 7, 25, 26, 33, 34, 35, 36], [4, 27, 28, 29, 30, 31, 37, 38, 39, 40], false, true, false, none, .direct (585342328949134021034055193414930) (103302800601600125806074153463389)⟩)]

private theorem hEC_1849 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9006 ecItem_1849 = true := by
  decide +kernel

theorem hEdgeClauseChunk_36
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
    ∀ j, 8957 ≤ j → j < 9007 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8957 + (j - 8957) := by omega
  have hlt : j - 8957 < 50 := by omega
  rw [hsub]
  exact match j - 8957, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8957 ecItem_1800 hEC_1800 8957 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8958 ecItem_1801 hEC_1801 8958 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8959 ecItem_1802 hEC_1802 8959 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8960 ecItem_1803 hEC_1803 8960 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8961 ecItem_1804 hEC_1804 8961 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8962 ecItem_1805 hEC_1805 8962 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8963 ecItem_1806 hEC_1806 8963 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8964 ecItem_1807 hEC_1807 8964 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8965 ecItem_1808 hEC_1808 8965 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8966 ecItem_1809 hEC_1809 8966 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8967 ecItem_1810 hEC_1810 8967 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8968 ecItem_1811 hEC_1811 8968 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8969 ecItem_1812 hEC_1812 8969 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8970 ecItem_1813 hEC_1813 8970 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8971 ecItem_1814 hEC_1814 8971 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8972 ecItem_1815 hEC_1815 8972 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8973 ecItem_1816 hEC_1816 8973 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8974 ecItem_1817 hEC_1817 8974 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8975 ecItem_1818 hEC_1818 8975 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8976 ecItem_1819 hEC_1819 8976 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8977 ecItem_1820 hEC_1820 8977 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8978 ecItem_1821 hEC_1821 8978 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8979 ecItem_1822 hEC_1822 8979 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8980 ecItem_1823 hEC_1823 8980 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8981 ecItem_1824 hEC_1824 8981 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8982 ecItem_1825 hEC_1825 8982 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8983 ecItem_1826 hEC_1826 8983 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8984 ecItem_1827 hEC_1827 8984 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8985 ecItem_1828 hEC_1828 8985 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8986 ecItem_1829 hEC_1829 8986 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8987 ecItem_1830 hEC_1830 8987 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8988 ecItem_1831 hEC_1831 8988 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8989 ecItem_1832 hEC_1832 8989 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8990 ecItem_1833 hEC_1833 8990 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8991 ecItem_1834 hEC_1834 8991 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8992 ecItem_1835 hEC_1835 8992 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8993 ecItem_1836 hEC_1836 8993 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8994 ecItem_1837 hEC_1837 8994 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8995 ecItem_1838 hEC_1838 8995 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8996 ecItem_1839 hEC_1839 8996 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8997 ecItem_1840 hEC_1840 8997 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8998 ecItem_1841 hEC_1841 8998 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8999 ecItem_1842 hEC_1842 8999 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9000 ecItem_1843 hEC_1843 9000 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9001 ecItem_1844 hEC_1844 9001 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9002 ecItem_1845 hEC_1845 9002 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9003 ecItem_1846 hEC_1846 9003 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9004 ecItem_1847 hEC_1847 9004 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9005 ecItem_1848 hEC_1848 9005 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9006 ecItem_1849 hEC_1849 9006 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
