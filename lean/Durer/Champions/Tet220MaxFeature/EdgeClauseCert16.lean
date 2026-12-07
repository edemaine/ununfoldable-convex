module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_800 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 19, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 22], [3, 11, 13, 15, 19, 20, 21, 23, 24], false, true, false, none, .direct (645391394211546145549086990778809) (113888509922013690838899395132797)⟩)]

private theorem hEC_800 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7957 ecItem_800 = true := by
  decide +kernel

@[expose] def ecItem_801 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 35, 36], [3, 5, 7, 25, 26, 28, 30, 33, 34, 38], [4, 27, 29, 31, 35, 36, 37, 39, 40], false, true, false, none, .direct (645391394211546145549086990778809) (113888509922013690838899395132797)⟩)]

private theorem hEC_801 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7958 ecItem_801 = true := by
  decide +kernel

@[expose] def ecItem_802 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 51, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 54], [5, 43, 45, 47, 51, 52, 53, 55, 56], false, true, false, none, .direct (645391394211546145549086990778809) (113888509922013690838899395132797)⟩)]

private theorem hEC_802 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7959 ecItem_802 = true := by
  decide +kernel

@[expose] def ecItem_803 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 20], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 22], [3, 11, 13, 15, 20, 21, 23, 24], false, true, false, none, .direct (435462738285867956048582708844308) (76845747747833519980901199268943)⟩)]

private theorem hEC_803 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7960 ecItem_803 = true := by
  decide +kernel

@[expose] def ecItem_804 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 36], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 38], [4, 27, 29, 31, 36, 37, 39, 40], false, true, false, none, .direct (435462738285867956048582708844308) (76845747747833519980901199268943)⟩)]

private theorem hEC_804 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7961 ecItem_804 = true := by
  decide +kernel

@[expose] def ecItem_805 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 52], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 54], [5, 43, 45, 47, 52, 53, 55, 56], false, true, false, none, .direct (435462738285867956048582708844308) (76845747747833519980901199268943)⟩)]

private theorem hEC_805 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7962 ecItem_805 = true := by
  decide +kernel

@[expose] def ecItem_806 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19, 20], [3, 11, 13, 15, 21, 22, 23, 24], false, true, false, none, .direct (417636688073180336788105893178449) (73677359551622327070747304179753)⟩)]

private theorem hEC_806 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7963 ecItem_806 = true := by
  decide +kernel

@[expose] def ecItem_807 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35, 36], [4, 27, 29, 31, 37, 38, 39, 40], false, true, false, none, .direct (417636688073180336788105893178449) (73677359551622327070747304179753)⟩)]

private theorem hEC_807 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7964 ecItem_807 = true := by
  decide +kernel

@[expose] def ecItem_808 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51, 52], [5, 43, 45, 47, 53, 54, 55, 56], false, true, false, none, .direct (417636688073180336788105893178449) (73677359551622327070747304179753)⟩)]

private theorem hEC_808 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7965 ecItem_808 = true := by
  decide +kernel

@[expose] def ecItem_809 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18, 19], [3, 11, 13, 15, 20, 21, 22, 23, 24], false, true, false, none, .direct (547212672906873205342025981544495) (96526941299082685096267697798852)⟩)]

private theorem hEC_809 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7966 ecItem_809 = true := by
  decide +kernel

@[expose] def ecItem_810 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 36, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34, 35], [4, 27, 29, 31, 36, 37, 38, 39, 40], false, true, false, none, .direct (547212672906873205342025981544495) (96526941299082685096267697798852)⟩)]

private theorem hEC_810 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7967 ecItem_810 = true := by
  decide +kernel

@[expose] def ecItem_811 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 52, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50, 51], [5, 43, 45, 47, 52, 53, 54, 55, 56], false, true, false, none, .direct (547212672906873205342025981544495) (96526941299082685096267697798852)⟩)]

private theorem hEC_811 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7968 ecItem_811 = true := by
  decide +kernel

@[expose] def ecItem_812 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 19], [4, 5, 6, 9, 12, 14, 17, 20], [3, 10, 11, 13, 15, 18, 19, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_812 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7969 ecItem_812 = true := by
  decide +kernel

@[expose] def ecItem_813 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 35], [3, 5, 7, 25, 28, 30, 33, 36], [4, 26, 27, 29, 31, 34, 35, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_813 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7970 ecItem_813 = true := by
  decide +kernel

@[expose] def ecItem_814 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 51], [3, 4, 8, 41, 44, 46, 49, 52], [5, 42, 43, 45, 47, 50, 51, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_814 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7971 ecItem_814 = true := by
  decide +kernel

@[expose] def ecItem_815 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 15, 19, 20, 22], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 13, 15, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (757140866647180152891241233383093) (133569694185430342258121995235862)⟩)]

private theorem hEC_815 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7972 ecItem_815 = true := by
  decide +kernel

@[expose] def ecItem_816 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 31, 35, 36, 38], [3, 5, 7, 25, 26, 28, 30, 33, 34], [4, 27, 29, 31, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (757140866647180152891241233383093) (133569694185430342258121995235862)⟩)]

private theorem hEC_816 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7973 ecItem_816 = true := by
  decide +kernel

@[expose] def ecItem_817 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 47, 51, 52, 54], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 45, 47, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (757140866647180152891241233383093) (133569694185430342258121995235862)⟩)]

private theorem hEC_817 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7974 ecItem_817 = true := by
  decide +kernel

@[expose] def ecItem_818 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20, 22], [3, 11, 13, 14, 15, 21, 23, 24], false, true, false, none, .direct (482041713880502716529408665391344) (0)⟩)]

private theorem hEC_818 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7975 ecItem_818 = true := by
  decide +kernel

@[expose] def ecItem_819 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36, 38], [4, 27, 29, 30, 31, 37, 39, 40], false, true, false, none, .direct (482041713880502716529408665391344) (0)⟩)]

private theorem hEC_819 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7976 ecItem_819 = true := by
  decide +kernel

@[expose] def ecItem_820 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52, 54], [5, 43, 45, 46, 47, 53, 55, 56], false, true, false, none, .direct (482041713880502716529408665391344) (0)⟩)]

private theorem hEC_820 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7977 ecItem_820 = true := by
  decide +kernel

@[expose] def ecItem_821 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 20], [4, 5, 6, 9, 10, 12, 17, 18, 19, 22], [3, 11, 13, 14, 15, 20, 21, 23, 24], false, true, false, none, .direct (530819882529968483945869977370664) (93696600225169557733991134928351)⟩)]

private theorem hEC_821 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7978 ecItem_821 = true := by
  decide +kernel

@[expose] def ecItem_822 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 36], [3, 5, 7, 25, 26, 28, 33, 34, 35, 38], [4, 27, 29, 30, 31, 36, 37, 39, 40], false, true, false, none, .direct (530819882529968483945869977370664) (93696600225169557733991134928351)⟩)]

private theorem hEC_822 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7979 ecItem_822 = true := by
  decide +kernel

@[expose] def ecItem_823 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 52], [3, 4, 8, 41, 42, 44, 49, 50, 51, 54], [5, 43, 45, 46, 47, 52, 53, 55, 56], false, true, false, none, .direct (530819882529968483945869977370664) (93696600225169557733991134928351)⟩)]

private theorem hEC_823 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7980 ecItem_823 = true := by
  decide +kernel

@[expose] def ecItem_824 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 19], [4, 5, 6, 9, 10, 12, 17, 18, 20, 22], [3, 11, 13, 14, 15, 19, 21, 23, 24], false, true, false, none, .direct (611172636902094392138762232782984) (107889782327662553910059558201788)⟩)]

private theorem hEC_824 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7981 ecItem_824 = true := by
  decide +kernel

@[expose] def ecItem_825 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 35], [3, 5, 7, 25, 26, 28, 33, 34, 36, 38], [4, 27, 29, 30, 31, 35, 37, 39, 40], false, true, false, none, .direct (611172636902094392138762232782984) (107889782327662553910059558201788)⟩)]

private theorem hEC_825 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7982 ecItem_825 = true := by
  decide +kernel

@[expose] def ecItem_826 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 51], [3, 4, 8, 41, 42, 44, 49, 50, 52, 54], [5, 43, 45, 46, 47, 51, 53, 55, 56], false, true, false, none, .direct (611172636902094392138762232782984) (107889782327662553910059558201788)⟩)]

private theorem hEC_826 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7983 ecItem_826 = true := by
  decide +kernel

@[expose] def ecItem_827 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 14, 15, 19, 20], [4, 5, 6, 9, 10, 12, 17, 18, 22], [3, 11, 13, 14, 15, 19, 20, 21, 23, 24], false, true, false, none, .direct (740748183171659107178095678473453) (130739355246133053381787929814188)⟩)]

private theorem hEC_827 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7984 ecItem_827 = true := by
  decide +kernel

@[expose] def ecItem_828 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 30, 31, 35, 36], [3, 5, 7, 25, 26, 28, 33, 34, 38], [4, 27, 29, 30, 31, 35, 36, 37, 39, 40], false, true, false, none, .direct (740748183171659107178095678473453) (130739355246133053381787929814188)⟩)]

private theorem hEC_828 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7985 ecItem_828 = true := by
  decide +kernel

@[expose] def ecItem_829 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 46, 47, 51, 52], [3, 4, 8, 41, 42, 44, 49, 50, 54], [5, 43, 45, 46, 47, 51, 52, 53, 55, 56], false, true, false, none, .direct (740748183171659107178095678473453) (130739355246133053381787929814188)⟩)]

private theorem hEC_829 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7986 ecItem_829 = true := by
  decide +kernel

@[expose] def ecItem_830 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [5], [4, 8], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(5, 49284880947714096417024493492371456), (6, 4637049269690731166377085255637008384), (9, 4318773125864987787462504168200077312), (10, 3306604459989101066997744748755681280), (11, 3722316538548092205588781672362409984), (13, 3698063303056306318786748013602668544), (15, 3465563209239450163710932895360090112), (17, 3952912760923443683460012368862380032), (18, 3079647196800148405139798355005669376), (19, 3539798608579524963395137687022206976), (21, 3573412540386450846461265075228377088), (23, 3357284708942426604530940986144063488), (24, 3368320037025056325812440418368880640)]⟩, .direct (5003608146702428410744942252116291885) (1470001469290432379045459959962273899)⟩)]

private theorem hEC_830 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7987 ecItem_830 = true := by
  decide +kernel

@[expose] def ecItem_831 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [34], [3, 5, 7, 36], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_831 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7988 ecItem_831 = true := by
  decide +kernel

@[expose] def ecItem_832 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [50], [3, 4, 8, 52], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_832 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7989 ecItem_832 = true := by
  decide +kernel

@[expose] def ecItem_833 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [18], [4, 5, 6, 20], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_833 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7990 ecItem_833 = true := by
  decide +kernel

@[expose] def ecItem_834 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27, 30, 31, 34, 36], [3, 5, 7, 25, 26, 28, 33, 35], [4, 27, 29, 30, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2427280328056458754676104131178733) (346545292461364054043598599113888)⟩)]

private theorem hEC_834 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7991 ecItem_834 = true := by
  decide +kernel

@[expose] def ecItem_835 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 47, 50, 52], [3, 4, 8, 41, 42, 44, 49, 51], [5, 43, 45, 46, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2427280328056458754676104131178733) (346545292461364054043598599113888)⟩)]

private theorem hEC_835 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7992 ecItem_835 = true := by
  decide +kernel

@[expose] def ecItem_836 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 15, 18, 20], [4, 5, 6, 9, 10, 12, 17, 19], [3, 11, 13, 14, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2427280328056458754676104131178733) (346545292461364054043598599113888)⟩)]

private theorem hEC_836 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7993 ecItem_836 = true := by
  decide +kernel

@[expose] def ecItem_837 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [30, 31, 34, 36], [3, 5, 7, 25, 26, 27, 28, 33, 35], [4, 29, 30, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2280347726296679899614160374384043) (325540601734180756967664750215768)⟩)]

private theorem hEC_837 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7994 ecItem_837 = true := by
  decide +kernel

@[expose] def ecItem_838 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46, 47, 50, 52], [3, 4, 8, 41, 42, 43, 44, 49, 51], [5, 45, 46, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2280347726296679899614160374384043) (325540601734180756967664750215768)⟩)]

private theorem hEC_838 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7995 ecItem_838 = true := by
  decide +kernel

@[expose] def ecItem_839 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14, 15, 18, 20], [4, 5, 6, 9, 10, 11, 12, 17, 19], [3, 13, 14, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2280347726296679899614160374384043) (325540601734180756967664750215768)⟩)]

private theorem hEC_839 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7996 ecItem_839 = true := by
  decide +kernel

@[expose] def ecItem_840 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [16], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .base⟩)]

private theorem hEC_840 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7997 ecItem_840 = true := by
  decide +kernel

@[expose] def ecItem_841 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [32], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .base⟩)]

private theorem hEC_841 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7998 ecItem_841 = true := by
  decide +kernel

@[expose] def ecItem_842 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [48], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .base⟩)]

private theorem hEC_842 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7999 ecItem_842 = true := by
  decide +kernel

@[expose] def ecItem_843 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [13], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .base⟩)]

private theorem hEC_843 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8000 ecItem_843 = true := by
  decide +kernel

@[expose] def ecItem_844 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [29], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .base⟩)]

private theorem hEC_844 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8001 ecItem_844 = true := by
  decide +kernel

@[expose] def ecItem_845 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [45], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .base⟩)]

private theorem hEC_845 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8002 ecItem_845 = true := by
  decide +kernel

@[expose] def ecItem_846 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [21], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(10, 209838581929721571035816017264640), (11, 173055866062331448705803008081920), (13, 191886268334331070703240004763648), (15, 292170075078803992312469077884928), (16, 270195838142836987849893922996224), (17, 50374455918040769628783067004928), (18, 147815689997936878149770533666816), (19, 156845639961407720131370502062080), (21, 137825189691571791100943873867776), (23, 117652617682058786557915893334016), (24, 111808947591584828396819200344064)]⟩, .base⟩)]

private theorem hEC_846 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8003 ecItem_846 = true := by
  decide +kernel

@[expose] def ecItem_847 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [37], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(26, 209838581929721571035816017264640), (27, 173055866062331448705803008081920), (29, 191886268334331070703240004763648), (31, 292170075078803992312469077884928), (32, 270195838142836987849893922996224), (33, 50374455918040769628783067004928), (34, 147815689997936878149770533666816), (35, 156845639961407720131370502062080), (37, 137825189691571791100943873867776), (39, 117652617682058786557915893334016), (40, 111808947591584828396819200344064)]⟩, .base⟩)]

private theorem hEC_847 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8004 ecItem_847 = true := by
  decide +kernel

@[expose] def ecItem_848 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [53], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(42, 209838581929721571035816017264640), (43, 173055866062331448705803008081920), (45, 191886268334331070703240004763648), (47, 292170075078803992312469077884928), (48, 270195838142836987849893922996224), (49, 50374455918040769628783067004928), (50, 147815689997936878149770533666816), (51, 156845639961407720131370502062080), (53, 137825189691571791100943873867776), (55, 117652617682058786557915893334016), (56, 111808947591584828396819200344064)]⟩, .base⟩)]

private theorem hEC_848 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8005 ecItem_848 = true := by
  decide +kernel

@[expose] def ecItem_849 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [37], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 387903604625353909535348910718976), (26, 386843044311781144192071136968704), (27, 317053582863459800675294084333568), (29, 319983425815232767614128754786304), (31, 398584814499528390524604946317312), (32, 376513891378823250060949753692160), (33, 321779121971581231887416228315136), (34, 396963487627533041865894802751488), (35, 330570284391885269209398921658368), (37, 329139279738801333452588380585984), (39, 393166638787222362887866422394880), (40, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_849 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8006 ecItem_849 = true := by
  decide +kernel

theorem hEdgeClauseChunk_16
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
    ∀ j, 7957 ≤ j → j < 8007 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7957 + (j - 7957) := by omega
  have hlt : j - 7957 < 50 := by omega
  rw [hsub]
  exact match j - 7957, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7957 ecItem_800 hEC_800 7957 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7958 ecItem_801 hEC_801 7958 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7959 ecItem_802 hEC_802 7959 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7960 ecItem_803 hEC_803 7960 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7961 ecItem_804 hEC_804 7961 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7962 ecItem_805 hEC_805 7962 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7963 ecItem_806 hEC_806 7963 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7964 ecItem_807 hEC_807 7964 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7965 ecItem_808 hEC_808 7965 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7966 ecItem_809 hEC_809 7966 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7967 ecItem_810 hEC_810 7967 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7968 ecItem_811 hEC_811 7968 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7969 ecItem_812 hEC_812 7969 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7970 ecItem_813 hEC_813 7970 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7971 ecItem_814 hEC_814 7971 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7972 ecItem_815 hEC_815 7972 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7973 ecItem_816 hEC_816 7973 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7974 ecItem_817 hEC_817 7974 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7975 ecItem_818 hEC_818 7975 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7976 ecItem_819 hEC_819 7976 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7977 ecItem_820 hEC_820 7977 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7978 ecItem_821 hEC_821 7978 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7979 ecItem_822 hEC_822 7979 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7980 ecItem_823 hEC_823 7980 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7981 ecItem_824 hEC_824 7981 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7982 ecItem_825 hEC_825 7982 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7983 ecItem_826 hEC_826 7983 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7984 ecItem_827 hEC_827 7984 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7985 ecItem_828 hEC_828 7985 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7986 ecItem_829 hEC_829 7986 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7987 ecItem_830 hEC_830 7987 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7988 ecItem_831 hEC_831 7988 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7989 ecItem_832 hEC_832 7989 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7990 ecItem_833 hEC_833 7990 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7991 ecItem_834 hEC_834 7991 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7992 ecItem_835 hEC_835 7992 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7993 ecItem_836 hEC_836 7993 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7994 ecItem_837 hEC_837 7994 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7995 ecItem_838 hEC_838 7995 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7996 ecItem_839 hEC_839 7996 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7997 ecItem_840 hEC_840 7997 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7998 ecItem_841 hEC_841 7998 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7999 ecItem_842 hEC_842 7999 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8000 ecItem_843 hEC_843 8000 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8001 ecItem_844 hEC_844 8001 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8002 ecItem_845 hEC_845 8002 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8003 ecItem_846 hEC_846 8003 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8004 ecItem_847 hEC_847 8004 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8005 ecItem_848 hEC_848 8005 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8006 ecItem_849 hEC_849 8006 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
