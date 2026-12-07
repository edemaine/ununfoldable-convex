module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1000 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52], [5, 43, 46, 47, 48, 53, 54, 55, 56], false, true, false, none, .direct (489096975439209933718880301046538) (123975858422546517220713115740574)⟩)]

private theorem hEC_1000 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8157 ecItem_1000 = true := by
  decide +kernel

@[expose] def ecItem_1001 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [29], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1001 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8158 ecItem_1001 = true := by
  decide +kernel

@[expose] def ecItem_1002 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [13], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1002 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8159 ecItem_1002 = true := by
  decide +kernel

@[expose] def ecItem_1003 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [52], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (41247156217898942071254371015224134) (0)⟩)]

private theorem hEC_1003 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8160 ecItem_1003 = true := by
  decide +kernel

@[expose] def ecItem_1004 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [20], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (41247156217898942071254371015224134) (0)⟩)]

private theorem hEC_1004 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8161 ecItem_1004 = true := by
  decide +kernel

@[expose] def ecItem_1005 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [36], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (41247156217898942071254371015224134) (0)⟩)]

private theorem hEC_1005 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8162 ecItem_1005 = true := by
  decide +kernel

@[expose] def ecItem_1006 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [52], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (23419952420413256429032793512243380) (0)⟩)]

private theorem hEC_1006 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8163 ecItem_1006 = true := by
  decide +kernel

@[expose] def ecItem_1007 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [20], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (23419952420413256429032793512243380) (0)⟩)]

private theorem hEC_1007 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8164 ecItem_1007 = true := by
  decide +kernel

@[expose] def ecItem_1008 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [36], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (23419952420413256429032793512243380) (0)⟩)]

private theorem hEC_1008 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8165 ecItem_1008 = true := by
  decide +kernel

@[expose] def ecItem_1009 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [26], [3, 5, 7, 25, 33, 36], [4, 26, 27, 28, 30, 31, 32, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (1955700463333902228658772371398620) (0)⟩)]

private theorem hEC_1009 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8166 ecItem_1009 = true := by
  decide +kernel

@[expose] def ecItem_1010 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [42], [3, 4, 8, 41, 49, 52], [5, 42, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (1955700463333902228658772371398620) (0)⟩)]

private theorem hEC_1010 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8167 ecItem_1010 = true := by
  decide +kernel

@[expose] def ecItem_1011 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [26], [3, 5, 7, 25, 28, 33, 34], [4, 26, 27, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1735838887910446165443132949298916) (440405415924332550209105124302059)⟩)]

private theorem hEC_1011 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8168 ecItem_1011 = true := by
  decide +kernel

@[expose] def ecItem_1012 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [42], [3, 4, 8, 41, 44, 49, 50], [5, 42, 43, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1735838887910446165443132949298916) (440405415924332550209105124302059)⟩)]

private theorem hEC_1012 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8169 ecItem_1012 = true := by
  decide +kernel

@[expose] def ecItem_1013 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [10], [4, 5, 6, 9, 12, 17, 18], [3, 10, 11, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1735838887910446165443132949298916) (440405415924332550209105124302059)⟩)]

private theorem hEC_1013 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8170 ecItem_1013 = true := by
  decide +kernel

@[expose] def ecItem_1014 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [26], [3, 5, 7, 25, 30, 33], [4, 26, 27, 28, 29, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3483718054131663850853223768340268) (0)⟩)]

private theorem hEC_1014 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8171 ecItem_1014 = true := by
  decide +kernel

@[expose] def ecItem_1015 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [20], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 24], [(6, 193542447847234983012477517692928), (9, 10286809642589579507623545291145216), (10, 12264011540246977127888950506029056), (11, 9093643045743871632836308672446464), (13, 8862019467383562393679575853826048), (15, 12713690630257130057115543384621056), (16, 11623851292038131664499402912825344), (18, 17098770569112283214112440759353344), (19, 11059145359029467422850957008961536), (21, 11232967205768738410661448163262464), (24, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_1015 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8172 ecItem_1015 = true := by
  decide +kernel

@[expose] def ecItem_1016 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [36], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 40], [(7, 193542447847234983012477517692928), (25, 10286809642589579507623545291145216), (26, 12264011540246977127888950506029056), (27, 9093643045743871632836308672446464), (29, 8862019467383562393679575853826048), (31, 12713690630257130057115543384621056), (32, 11623851292038131664499402912825344), (34, 17098770569112283214112440759353344), (35, 11059145359029467422850957008961536), (37, 11232967205768738410661448163262464), (40, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_1016 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8173 ecItem_1016 = true := by
  decide +kernel

@[expose] def ecItem_1017 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [52], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 56], [(8, 193542447847234983012477517692928), (41, 10286809642589579507623545291145216), (42, 12264011540246977127888950506029056), (43, 9093643045743871632836308672446464), (45, 8862019467383562393679575853826048), (47, 12713690630257130057115543384621056), (48, 11623851292038131664499402912825344), (50, 17098770569112283214112440759353344), (51, 11059145359029467422850957008961536), (53, 11232967205768738410661448163262464), (56, 15325279842373645128726561844887552)]⟩, .base⟩)]

private theorem hEC_1017 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8174 ecItem_1017 = true := by
  decide +kernel

@[expose] def ecItem_1018 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [32], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(25, 389882425006763372627368419000320), (26, 390457987561429274876327432814592), (27, 322031633974317305995310133149696), (29, 324596138509178423428851584466944), (31, 401917333251851089703199051874304), (32, 379991328417146657675292958523392), (33, 324295342511944055665464535154688), (34, 397439112446181029149785257410560), (37, 334083414407594818927150585872384), (39, 396456342593467098224457305554944), (40, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_1018 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8175 ecItem_1018 = true := by
  decide +kernel

@[expose] def ecItem_1019 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [48], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(41, 389882425006763372627368419000320), (42, 390457987561429274876327432814592), (43, 322031633974317305995310133149696), (45, 324596138509178423428851584466944), (47, 401917333251851089703199051874304), (48, 379991328417146657675292958523392), (49, 324295342511944055665464535154688), (50, 397439112446181029149785257410560), (53, 334083414407594818927150585872384), (55, 396456342593467098224457305554944), (56, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_1019 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8176 ecItem_1019 = true := by
  decide +kernel

@[expose] def ecItem_1020 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [16], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(9, 389882425006763372627368419000320), (10, 390457987561429274876327432814592), (11, 322031633974317305995310133149696), (13, 324596138509178423428851584466944), (15, 401917333251851089703199051874304), (16, 379991328417146657675292958523392), (17, 324295342511944055665464535154688), (18, 397439112446181029149785257410560), (21, 334083414407594818927150585872384), (23, 396456342593467098224457305554944), (24, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_1020 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8177 ecItem_1020 = true := by
  decide +kernel

@[expose] def ecItem_1021 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [20], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (16512794802138428673670328803649153) (0)⟩)]

private theorem hEC_1021 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8178 ecItem_1021 = true := by
  decide +kernel

@[expose] def ecItem_1022 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [36], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (16512794802138428673670328803649153) (0)⟩)]

private theorem hEC_1022 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8179 ecItem_1022 = true := by
  decide +kernel

@[expose] def ecItem_1023 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [48], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1023 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8180 ecItem_1023 = true := by
  decide +kernel

@[expose] def ecItem_1024 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [16], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1024 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8181 ecItem_1024 = true := by
  decide +kernel

@[expose] def ecItem_1025 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [32], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1025 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8182 ecItem_1025 = true := by
  decide +kernel

@[expose] def ecItem_1026 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [11], [3, 9, 10], [6, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (401134282183860616376404849467391) (0)⟩)]

private theorem hEC_1026 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8183 ecItem_1026 = true := by
  decide +kernel

@[expose] def ecItem_1027 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [45], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1027 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8184 ecItem_1027 = true := by
  decide +kernel

@[expose] def ecItem_1028 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [13], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1028 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8185 ecItem_1028 = true := by
  decide +kernel

@[expose] def ecItem_1029 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [29], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1029 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8186 ecItem_1029 = true := by
  decide +kernel

@[expose] def ecItem_1030 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [21], [4, 5, 6, 17, 23], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_1030 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8187 ecItem_1030 = true := by
  decide +kernel

@[expose] def ecItem_1031 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [37], [3, 5, 7, 33, 39], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .base⟩)]

private theorem hEC_1031 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8188 ecItem_1031 = true := by
  decide +kernel

@[expose] def ecItem_1032 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [53], [3, 4, 8, 49, 55], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .base⟩)]

private theorem hEC_1032 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8189 ecItem_1032 = true := by
  decide +kernel

@[expose] def ecItem_1033 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [23], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1033 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8190 ecItem_1033 = true := by
  decide +kernel

@[expose] def ecItem_1034 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [39], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1034 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8191 ecItem_1034 = true := by
  decide +kernel

@[expose] def ecItem_1035 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [55], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1035 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8192 ecItem_1035 = true := by
  decide +kernel

@[expose] def ecItem_1036 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [24], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1036 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8193 ecItem_1036 = true := by
  decide +kernel

@[expose] def ecItem_1037 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [56], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1037 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8194 ecItem_1037 = true := by
  decide +kernel

@[expose] def ecItem_1038 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [34, 36], [3, 5, 7, 25, 26, 30, 33, 35, 38], [4, 27, 28, 29, 31, 32, 34, 36, 37, 39], false, true, false, none, .direct (2180838949600719847528991271264073) (597879746669696101637294236921635)⟩)]

private theorem hEC_1038 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8195 ecItem_1038 = true := by
  decide +kernel

@[expose] def ecItem_1039 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [50, 52], [3, 4, 8, 41, 42, 46, 49, 51, 54], [5, 43, 44, 45, 47, 48, 50, 52, 53, 55], false, true, false, none, .direct (2180838949600719847528991271264073) (597879746669696101637294236921635)⟩)]

private theorem hEC_1039 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8196 ecItem_1039 = true := by
  decide +kernel

@[expose] def ecItem_1040 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [18, 20], [4, 5, 6, 9, 10, 14, 17, 19, 22], [3, 11, 12, 13, 15, 16, 18, 20, 21, 23], false, true, false, none, .direct (2180838949600719847528991271264073) (597879746669696101637294236921635)⟩)]

private theorem hEC_1040 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8197 ecItem_1040 = true := by
  decide +kernel

@[expose] def ecItem_1041 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 1, ⟨9, 3, [15], [6], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (274440232129896749014687635294864957) (0)⟩)]

private theorem hEC_1041 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8198 ecItem_1041 = true := by
  decide +kernel

@[expose] def ecItem_1042 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 1, ⟨25, 4, [31], [7], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (274440232129896749014687635294864957) (0)⟩)]

private theorem hEC_1042 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8199 ecItem_1042 = true := by
  decide +kernel

@[expose] def ecItem_1043 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 1, ⟨41, 5, [47], [8], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (274440232129896749014687635294864957) (0)⟩)]

private theorem hEC_1043 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8200 ecItem_1043 = true := by
  decide +kernel

@[expose] def ecItem_1044 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [34], [3, 5, 7, 25, 30, 33, 36], [4, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39], false, true, false, none, .direct (2741172272344322128293263593782664) (0)⟩)]

private theorem hEC_1044 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8201 ecItem_1044 = true := by
  decide +kernel

@[expose] def ecItem_1045 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [50], [3, 4, 8, 41, 46, 49, 52], [5, 42, 43, 44, 45, 47, 48, 50, 51, 53, 54, 55], false, true, false, none, .direct (2741172272344322128293263593782664) (0)⟩)]

private theorem hEC_1045 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8202 ecItem_1045 = true := by
  decide +kernel

@[expose] def ecItem_1046 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [18], [4, 5, 6, 9, 14, 17, 20], [3, 10, 11, 12, 13, 15, 16, 18, 19, 21, 22, 23], false, true, false, none, .direct (2741172272344322128293263593782664) (0)⟩)]

private theorem hEC_1046 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8203 ecItem_1046 = true := by
  decide +kernel

@[expose] def ecItem_1047 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 10, ⟨7, 1, [35, 36], [4, 25, 30, 32], [7, 26, 27, 28, 29, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (416860963842091444603335027655887) (0)⟩)]

private theorem hEC_1047 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8204 ecItem_1047 = true := by
  decide +kernel

@[expose] def ecItem_1048 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [19, 20], [3, 9, 14, 16], [6, 10, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (416860963842091444603335027655887) (0)⟩)]

private theorem hEC_1048 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8205 ecItem_1048 = true := by
  decide +kernel

@[expose] def ecItem_1049 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 34, 35, 36], [3, 5, 7, 25, 26, 27, 33, 38], [4, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39], false, true, false, none, .direct (2459435961772124424624375207223328) (674434432451174980627565071312546)⟩)]

private theorem hEC_1049 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8206 ecItem_1049 = true := by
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
    ∀ j, 8157 ≤ j → j < 8207 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8157 + (j - 8157) := by omega
  have hlt : j - 8157 < 50 := by omega
  rw [hsub]
  exact match j - 8157, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8157 ecItem_1000 hEC_1000 8157 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8158 ecItem_1001 hEC_1001 8158 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8159 ecItem_1002 hEC_1002 8159 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8160 ecItem_1003 hEC_1003 8160 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8161 ecItem_1004 hEC_1004 8161 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8162 ecItem_1005 hEC_1005 8162 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8163 ecItem_1006 hEC_1006 8163 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8164 ecItem_1007 hEC_1007 8164 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8165 ecItem_1008 hEC_1008 8165 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8166 ecItem_1009 hEC_1009 8166 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8167 ecItem_1010 hEC_1010 8167 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8168 ecItem_1011 hEC_1011 8168 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8169 ecItem_1012 hEC_1012 8169 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8170 ecItem_1013 hEC_1013 8170 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8171 ecItem_1014 hEC_1014 8171 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8172 ecItem_1015 hEC_1015 8172 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8173 ecItem_1016 hEC_1016 8173 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8174 ecItem_1017 hEC_1017 8174 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8175 ecItem_1018 hEC_1018 8175 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8176 ecItem_1019 hEC_1019 8176 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8177 ecItem_1020 hEC_1020 8177 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8178 ecItem_1021 hEC_1021 8178 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8179 ecItem_1022 hEC_1022 8179 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8180 ecItem_1023 hEC_1023 8180 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8181 ecItem_1024 hEC_1024 8181 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8182 ecItem_1025 hEC_1025 8182 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8183 ecItem_1026 hEC_1026 8183 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8184 ecItem_1027 hEC_1027 8184 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8185 ecItem_1028 hEC_1028 8185 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8186 ecItem_1029 hEC_1029 8186 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8187 ecItem_1030 hEC_1030 8187 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8188 ecItem_1031 hEC_1031 8188 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8189 ecItem_1032 hEC_1032 8189 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8190 ecItem_1033 hEC_1033 8190 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8191 ecItem_1034 hEC_1034 8191 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8192 ecItem_1035 hEC_1035 8192 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8193 ecItem_1036 hEC_1036 8193 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8194 ecItem_1037 hEC_1037 8194 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8195 ecItem_1038 hEC_1038 8195 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8196 ecItem_1039 hEC_1039 8196 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8197 ecItem_1040 hEC_1040 8197 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8198 ecItem_1041 hEC_1041 8198 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8199 ecItem_1042 hEC_1042 8199 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8200 ecItem_1043 hEC_1043 8200 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8201 ecItem_1044 hEC_1044 8201 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8202 ecItem_1045 hEC_1045 8202 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8203 ecItem_1046 hEC_1046 8203 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8204 ecItem_1047 hEC_1047 8204 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8205 ecItem_1048 hEC_1048 8205 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8206 ecItem_1049 hEC_1049 8206 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
