module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1050 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 50, 51, 52], [3, 4, 8, 41, 42, 43, 49, 54], [5, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55], false, true, false, none, .direct (2459435961772124424624375207223328) (674434432451174980627565071312546)⟩)]

private theorem hEC_1050 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8207 ecItem_1050 = true := by
  decide +kernel

@[expose] def ecItem_1051 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 18, 19, 20], [4, 5, 6, 9, 10, 11, 17, 22], [3, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23], false, true, false, none, .direct (2459435961772124424624375207223328) (674434432451174980627565071312546)⟩)]

private theorem hEC_1051 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8208 ecItem_1051 = true := by
  decide +kernel

@[expose] def ecItem_1052 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 34, 35, 36], [3, 5, 7, 25, 26, 33, 38], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 39], false, true, false, none, .direct (2603408860751939543292011323604467) (713970906249206555993629859545158)⟩)]

private theorem hEC_1052 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8209 ecItem_1052 = true := by
  decide +kernel

@[expose] def ecItem_1053 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 50, 51, 52], [3, 4, 8, 41, 42, 49, 54], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 55], false, true, false, none, .direct (2603408860751939543292011323604467) (713970906249206555993629859545158)⟩)]

private theorem hEC_1053 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8210 ecItem_1053 = true := by
  decide +kernel

@[expose] def ecItem_1054 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 18, 19, 20], [4, 5, 6, 9, 10, 17, 22], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 23], false, true, false, none, .direct (2603408860751939543292011323604467) (713970906249206555993629859545158)⟩)]

private theorem hEC_1054 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8211 ecItem_1054 = true := by
  decide +kernel

@[expose] def ecItem_1055 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31], [3, 5, 7, 25, 26, 27, 33, 34, 35, 36, 38], [4, 28, 29, 30, 31, 32, 37, 39], false, true, false, none, .direct (338268663072556898701277218920572) (92985740195048745293993745163869)⟩)]

private theorem hEC_1055 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8212 ecItem_1055 = true := by
  decide +kernel

@[expose] def ecItem_1056 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47], [3, 4, 8, 41, 42, 43, 49, 50, 51, 52, 54], [5, 44, 45, 46, 47, 48, 53, 55], false, true, false, none, .direct (338268663072556898701277218920572) (92985740195048745293993745163869)⟩)]

private theorem hEC_1056 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8213 ecItem_1056 = true := by
  decide +kernel

@[expose] def ecItem_1057 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15], [4, 5, 6, 9, 10, 11, 17, 18, 19, 20, 22], [3, 12, 13, 14, 15, 16, 21, 23], false, true, false, none, .direct (338268663072556898701277218920572) (92985740195048745293993745163869)⟩)]

private theorem hEC_1057 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8214 ecItem_1057 = true := by
  decide +kernel

@[expose] def ecItem_1058 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31], [3, 5, 7, 25, 26, 33, 34, 35, 36, 38], [4, 27, 28, 29, 30, 31, 32, 37, 39], false, true, false, none, .direct (482247446259921525543699882002820) (132522543695607766986636325813107)⟩)]

private theorem hEC_1058 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8215 ecItem_1058 = true := by
  decide +kernel

@[expose] def ecItem_1059 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 47], [3, 4, 8, 41, 42, 49, 50, 51, 52, 54], [5, 43, 44, 45, 46, 47, 48, 53, 55], false, true, false, none, .direct (482247446259921525543699882002820) (132522543695607766986636325813107)⟩)]

private theorem hEC_1059 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8216 ecItem_1059 = true := by
  decide +kernel

@[expose] def ecItem_1060 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15], [4, 5, 6, 9, 10, 17, 18, 19, 20, 22], [3, 11, 12, 13, 14, 15, 16, 21, 23], false, true, false, none, .direct (482247446259921525543699882002820) (132522543695607766986636325813107)⟩)]

private theorem hEC_1060 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8217 ecItem_1060 = true := by
  decide +kernel

@[expose] def ecItem_1061 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 38, 39], [3, 5, 7, 25, 26, 27, 28, 31, 33, 34, 35, 36], [4, 29, 30, 32, 37, 38, 39], false, true, false, none, .direct (343754014231115303857907459325183) (94245288556506425785835913694424)⟩)]

private theorem hEC_1061 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8218 ecItem_1061 = true := by
  decide +kernel

@[expose] def ecItem_1062 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 54, 55], [3, 4, 8, 41, 42, 43, 44, 47, 49, 50, 51, 52], [5, 45, 46, 48, 53, 54, 55], false, true, false, none, .direct (343754014231115303857907459325183) (94245288556506425785835913694424)⟩)]

private theorem hEC_1062 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8219 ecItem_1062 = true := by
  decide +kernel

@[expose] def ecItem_1063 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 22, 23], [4, 5, 6, 9, 10, 11, 12, 15, 17, 18, 19, 20], [3, 13, 14, 16, 21, 22, 23], false, true, false, none, .direct (343754014231115303857907459325183) (94245288556506425785835913694424)⟩)]

private theorem hEC_1063 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8220 ecItem_1063 = true := by
  decide +kernel

@[expose] def ecItem_1064 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 38, 39], [3, 5, 7, 25, 26, 27, 28, 33, 34, 35, 36], [4, 29, 30, 31, 32, 37, 38, 39], false, true, false, none, .direct (452465925471978688662480631288353) (124183292553044070858432411309702)⟩)]

private theorem hEC_1064 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8221 ecItem_1064 = true := by
  decide +kernel

@[expose] def ecItem_1065 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 54, 55], [3, 4, 8, 41, 42, 43, 44, 49, 50, 51, 52], [5, 45, 46, 47, 48, 53, 54, 55], false, true, false, none, .direct (452465925471978688662480631288353) (124183292553044070858432411309702)⟩)]

private theorem hEC_1065 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8222 ecItem_1065 = true := by
  decide +kernel

@[expose] def ecItem_1066 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 22, 23], [4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 20], [3, 13, 14, 15, 16, 21, 22, 23], false, true, false, none, .direct (452465925471978688662480631288353) (124183292553044070858432411309702)⟩)]

private theorem hEC_1066 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8223 ecItem_1066 = true := by
  decide +kernel

@[expose] def ecItem_1067 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 38], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35, 36], [4, 27, 29, 30, 32, 37, 38, 39], false, true, false, none, .direct (426919976636355587338321980476885) (117138487856185790770239437498066)⟩)]

private theorem hEC_1067 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8224 ecItem_1067 = true := by
  decide +kernel

@[expose] def ecItem_1068 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51, 52], [5, 43, 45, 46, 48, 53, 54, 55], false, true, false, none, .direct (426919976636355587338321980476885) (117138487856185790770239437498066)⟩)]

private theorem hEC_1068 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8225 ecItem_1068 = true := by
  decide +kernel

@[expose] def ecItem_1069 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 20], [3, 11, 13, 14, 16, 21, 22, 23], false, true, false, none, .direct (426919976636355587338321980476885) (117138487856185790770239437498066)⟩)]

private theorem hEC_1069 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8226 ecItem_1069 = true := by
  decide +kernel

@[expose] def ecItem_1070 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 31, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35, 36], [4, 27, 29, 30, 31, 32, 37, 38, 39], false, true, false, none, .direct (535631729353495224960251130468414) (147076482952806573653489732472337)⟩)]

private theorem hEC_1070 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8227 ecItem_1070 = true := by
  decide +kernel

@[expose] def ecItem_1071 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 47, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51, 52], [5, 43, 45, 46, 47, 48, 53, 54, 55], false, true, false, none, .direct (535631729353495224960251130468414) (147076482952806573653489732472337)⟩)]

private theorem hEC_1071 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8228 ecItem_1071 = true := by
  decide +kernel

@[expose] def ecItem_1072 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 15, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19, 20], [3, 11, 13, 14, 15, 16, 21, 22, 23], false, true, false, none, .direct (535631729353495224960251130468414) (147076482952806573653489732472337)⟩)]

private theorem hEC_1072 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8229 ecItem_1072 = true := by
  decide +kernel

@[expose] def ecItem_1073 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 36], [3, 5, 7, 25, 26, 27, 28, 33, 34, 35, 38], [4, 29, 30, 31, 32, 36, 37, 39], false, true, false, none, .direct (404337797136058717585536855130752) (111073800901858547630519819746643)⟩)]

private theorem hEC_1073 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8230 ecItem_1073 = true := by
  decide +kernel

@[expose] def ecItem_1074 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 52], [3, 4, 8, 41, 42, 43, 44, 49, 50, 51, 54], [5, 45, 46, 47, 48, 52, 53, 55], false, true, false, none, .direct (404337797136058717585536855130752) (111073800901858547630519819746643)⟩)]

private theorem hEC_1074 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8231 ecItem_1074 = true := by
  decide +kernel

@[expose] def ecItem_1075 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 20], [4, 5, 6, 9, 10, 11, 12, 17, 18, 19, 22], [3, 13, 14, 15, 16, 20, 21, 23], false, true, false, none, .direct (404337797136058717585536855130752) (111073800901858547630519819746643)⟩)]

private theorem hEC_1075 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8232 ecItem_1075 = true := by
  decide +kernel

@[expose] def ecItem_1076 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 36, 38], [3, 5, 7, 25, 26, 27, 28, 33, 34, 35], [4, 29, 30, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (531408394232391889621829968393116) (145877691683287247012950868689583)⟩)]

private theorem hEC_1076 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8233 ecItem_1076 = true := by
  decide +kernel

@[expose] def ecItem_1077 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 52, 54], [3, 4, 8, 41, 42, 43, 44, 49, 50, 51], [5, 45, 46, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (531408394232391889621829968393116) (145877691683287247012950868689583)⟩)]

private theorem hEC_1077 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8234 ecItem_1077 = true := by
  decide +kernel

@[expose] def ecItem_1078 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 20, 22], [4, 5, 6, 9, 10, 11, 12, 17, 18, 19], [3, 13, 14, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (531408394232391889621829968393116) (145877691683287247012950868689583)⟩)]

private theorem hEC_1078 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8235 ecItem_1078 = true := by
  decide +kernel

@[expose] def ecItem_1079 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 31, 36, 38], [3, 5, 7, 25, 26, 28, 33, 34, 35], [4, 27, 29, 30, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (675386666862667325624547936732202) (185414466585355099792312495783876)⟩)]

private theorem hEC_1079 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8236 ecItem_1079 = true := by
  decide +kernel

@[expose] def ecItem_1080 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 47, 52, 54], [3, 4, 8, 41, 42, 44, 49, 50, 51], [5, 43, 45, 46, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (675386666862667325624547936732202) (185414466585355099792312495783876)⟩)]

private theorem hEC_1080 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8237 ecItem_1080 = true := by
  decide +kernel

@[expose] def ecItem_1081 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 15, 20, 22], [4, 5, 6, 9, 10, 12, 17, 18, 19], [3, 11, 13, 14, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (675386666862667325624547936732202) (185414466585355099792312495783876)⟩)]

private theorem hEC_1081 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8238 ecItem_1081 = true := by
  decide +kernel

@[expose] def ecItem_1082 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 35], [3, 5, 7, 25, 26, 27, 28, 33, 34, 36, 38], [4, 29, 30, 31, 32, 35, 37, 39], false, true, false, none, .direct (484793908361280306003180985853502) (133196368916078819031278004294597)⟩)]

private theorem hEC_1082 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8239 ecItem_1082 = true := by
  decide +kernel

@[expose] def ecItem_1083 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 51], [3, 4, 8, 41, 42, 43, 44, 49, 50, 52, 54], [5, 45, 46, 47, 48, 51, 53, 55], false, true, false, none, .direct (484793908361280306003180985853502) (133196368916078819031278004294597)⟩)]

private theorem hEC_1083 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8240 ecItem_1083 = true := by
  decide +kernel

@[expose] def ecItem_1084 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 19], [4, 5, 6, 9, 10, 11, 12, 17, 18, 20, 22], [3, 13, 14, 15, 16, 19, 21, 23], false, true, false, none, .direct (484793908361280306003180985853502) (133196368916078819031278004294597)⟩)]

private theorem hEC_1084 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8241 ecItem_1084 = true := by
  decide +kernel

@[expose] def ecItem_1085 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 30, 31, 35], [3, 5, 7, 25, 26, 28, 33, 34, 36, 38], [4, 27, 29, 30, 31, 32, 35, 37, 39], false, true, false, none, .direct (628772305552666172580750438133538) (172733150782766879161137796886868)⟩)]

private theorem hEC_1085 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8242 ecItem_1085 = true := by
  decide +kernel

@[expose] def ecItem_1086 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 46, 47, 51], [3, 4, 8, 41, 42, 44, 49, 50, 52, 54], [5, 43, 45, 46, 47, 48, 51, 53, 55], false, true, false, none, .direct (628772305552666172580750438133538) (172733150782766879161137796886868)⟩)]

private theorem hEC_1086 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8243 ecItem_1086 = true := by
  decide +kernel

@[expose] def ecItem_1087 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 14, 15, 19], [4, 5, 6, 9, 10, 12, 17, 18, 20, 22], [3, 11, 13, 14, 15, 16, 19, 21, 23], false, true, false, none, .direct (628772305552666172580750438133538) (172733150782766879161137796886868)⟩)]

private theorem hEC_1087 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8244 ecItem_1087 = true := by
  decide +kernel

@[expose] def ecItem_1088 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 35, 38], [3, 5, 7, 25, 26, 27, 28, 33, 34, 36], [4, 29, 30, 31, 32, 35, 37, 38, 39], false, true, false, none, .direct (611864308208577438682964139839122) (168000248644361465874997589333185)⟩)]

private theorem hEC_1088 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8245 ecItem_1088 = true := by
  decide +kernel

@[expose] def ecItem_1089 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 51, 54], [3, 4, 8, 41, 42, 43, 44, 49, 50, 52], [5, 45, 46, 47, 48, 51, 53, 54, 55], false, true, false, none, .direct (611864308208577438682964139839122) (168000248644361465874997589333185)⟩)]

private theorem hEC_1089 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8246 ecItem_1089 = true := by
  decide +kernel

@[expose] def ecItem_1090 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 19, 22], [4, 5, 6, 9, 10, 11, 12, 17, 18, 20], [3, 13, 14, 15, 16, 19, 21, 22, 23], false, true, false, none, .direct (611864308208577438682964139839122) (168000248644361465874997589333185)⟩)]

private theorem hEC_1090 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8247 ecItem_1090 = true := by
  decide +kernel

@[expose] def ecItem_1091 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 35, 36], [3, 5, 7, 25, 26, 27, 28, 33, 34, 38], [4, 29, 30, 31, 32, 35, 36, 37, 39], false, true, false, none, .direct (624548974037039152837149668280015) (171534359719147730605202599167092)⟩)]

private theorem hEC_1091 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8248 ecItem_1091 = true := by
  decide +kernel

@[expose] def ecItem_1092 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 51, 52], [3, 4, 8, 41, 42, 43, 44, 49, 50, 54], [5, 45, 46, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (624548974037039152837149668280015) (171534359719147730605202599167092)⟩)]

private theorem hEC_1092 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8249 ecItem_1092 = true := by
  decide +kernel

@[expose] def ecItem_1093 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 19, 20], [4, 5, 6, 9, 10, 11, 12, 17, 18, 22], [3, 13, 14, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (624548974037039152837149668280015) (171534359719147730605202599167092)⟩)]

private theorem hEC_1093 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8250 ecItem_1093 = true := by
  decide +kernel

@[expose] def ecItem_1094 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31, 35, 36, 38], [3, 5, 7, 25, 26, 27, 28, 33, 34], [4, 29, 30, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (751619041088985984074915613012349) (206338220811084304996387466960802)⟩)]

private theorem hEC_1094 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8251 ecItem_1094 = true := by
  decide +kernel

@[expose] def ecItem_1095 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 49, 50], [5, 45, 46, 47, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (751619041088985984074915613012349) (206338220811084304996387466960802)⟩)]

private theorem hEC_1095 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8252 ecItem_1095 = true := by
  decide +kernel

@[expose] def ecItem_1096 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 17, 18], [3, 13, 14, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (751619041088985984074915613012349) (206338220811084304996387466960802)⟩)]

private theorem hEC_1096 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8253 ecItem_1096 = true := by
  decide +kernel

@[expose] def ecItem_1097 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 35, 38], [3, 5, 7, 25, 26, 27, 28, 31, 33, 34, 36], [4, 29, 30, 32, 35, 37, 38, 39], false, true, false, none, .direct (503152717651821227397732252438759) (138062262644558308766327124896706)⟩)]

private theorem hEC_1097 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8254 ecItem_1097 = true := by
  decide +kernel

@[expose] def ecItem_1098 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 51, 54], [3, 4, 8, 41, 42, 43, 44, 47, 49, 50, 52], [5, 45, 46, 48, 51, 53, 54, 55], false, true, false, none, .direct (503152717651821227397732252438759) (138062262644558308766327124896706)⟩)]

private theorem hEC_1098 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8255 ecItem_1098 = true := by
  decide +kernel

@[expose] def ecItem_1099 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 19, 22], [4, 5, 6, 9, 10, 11, 12, 15, 17, 18, 20], [3, 13, 14, 16, 19, 21, 22, 23], false, true, false, none, .direct (503152717651821227397732252438759) (138062262644558308766327124896706)⟩)]

private theorem hEC_1099 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8256 ecItem_1099 = true := by
  decide +kernel

theorem hEdgeClauseChunk_21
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
    ∀ j, 8207 ≤ j → j < 8257 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8207 + (j - 8207) := by omega
  have hlt : j - 8207 < 50 := by omega
  rw [hsub]
  exact match j - 8207, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8207 ecItem_1050 hEC_1050 8207 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8208 ecItem_1051 hEC_1051 8208 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8209 ecItem_1052 hEC_1052 8209 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8210 ecItem_1053 hEC_1053 8210 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8211 ecItem_1054 hEC_1054 8211 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8212 ecItem_1055 hEC_1055 8212 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8213 ecItem_1056 hEC_1056 8213 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8214 ecItem_1057 hEC_1057 8214 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8215 ecItem_1058 hEC_1058 8215 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8216 ecItem_1059 hEC_1059 8216 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8217 ecItem_1060 hEC_1060 8217 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8218 ecItem_1061 hEC_1061 8218 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8219 ecItem_1062 hEC_1062 8219 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8220 ecItem_1063 hEC_1063 8220 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8221 ecItem_1064 hEC_1064 8221 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8222 ecItem_1065 hEC_1065 8222 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8223 ecItem_1066 hEC_1066 8223 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8224 ecItem_1067 hEC_1067 8224 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8225 ecItem_1068 hEC_1068 8225 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8226 ecItem_1069 hEC_1069 8226 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8227 ecItem_1070 hEC_1070 8227 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8228 ecItem_1071 hEC_1071 8228 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8229 ecItem_1072 hEC_1072 8229 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8230 ecItem_1073 hEC_1073 8230 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8231 ecItem_1074 hEC_1074 8231 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8232 ecItem_1075 hEC_1075 8232 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8233 ecItem_1076 hEC_1076 8233 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8234 ecItem_1077 hEC_1077 8234 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8235 ecItem_1078 hEC_1078 8235 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8236 ecItem_1079 hEC_1079 8236 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8237 ecItem_1080 hEC_1080 8237 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8238 ecItem_1081 hEC_1081 8238 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8239 ecItem_1082 hEC_1082 8239 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8240 ecItem_1083 hEC_1083 8240 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8241 ecItem_1084 hEC_1084 8241 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8242 ecItem_1085 hEC_1085 8242 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8243 ecItem_1086 hEC_1086 8243 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8244 ecItem_1087 hEC_1087 8244 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8245 ecItem_1088 hEC_1088 8245 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8246 ecItem_1089 hEC_1089 8246 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8247 ecItem_1090 hEC_1090 8247 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8248 ecItem_1091 hEC_1091 8248 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8249 ecItem_1092 hEC_1092 8249 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8250 ecItem_1093 hEC_1093 8250 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8251 ecItem_1094 hEC_1094 8251 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8252 ecItem_1095 hEC_1095 8252 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8253 ecItem_1096 hEC_1096 8253 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8254 ecItem_1097 hEC_1097 8254 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8255 ecItem_1098 hEC_1098 8255 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8256 ecItem_1099 hEC_1099 8256 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
