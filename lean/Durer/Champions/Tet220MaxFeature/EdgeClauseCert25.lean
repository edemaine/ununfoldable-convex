module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1250 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 56], [(8, 391309988697214913129777350049792), (41, 10592411394329449195405215279349760), (42, 12469911582019220613818119108952064), (43, 9244733683737839860486117800280064), (45, 9031245525939300094435246819246080), (47, 12973553784816601172274140160196608), (48, 11864362164700074095007303691403264), (49, 13964230435090503772078533152604160), (50, 17236639275512217572233206619439104), (51, 11207712014234538096839868526100480), (53, 11362003443891403169761197266305024), (56, 15413368807808958715881067198283776)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1250 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8407 ecItem_1250 = true := by
  decide +kernel

@[expose] def ecItem_1251 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 24], [(6, 391309988697214913129777350049792), (9, 10592411394329449195405215279349760), (10, 12469911582019220613818119108952064), (11, 9244733683737839860486117800280064), (13, 9031245525939300094435246819246080), (15, 12973553784816601172274140160196608), (16, 11864362164700074095007303691403264), (17, 13964230435090503772078533152604160), (18, 17236639275512217572233206619439104), (19, 11207712014234538096839868526100480), (21, 11362003443891403169761197266305024), (24, 15413368807808958715881067198283776)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1251 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8408 ecItem_1251 = true := by
  decide +kernel

@[expose] def ecItem_1252 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 40], [(7, 391309988697214913129777350049792), (25, 10592411394329449195405215279349760), (26, 12469911582019220613818119108952064), (27, 9244733683737839860486117800280064), (29, 9031245525939300094435246819246080), (31, 12973553784816601172274140160196608), (32, 11864362164700074095007303691403264), (33, 13964230435090503772078533152604160), (34, 17236639275512217572233206619439104), (35, 11207712014234538096839868526100480), (37, 11362003443891403169761197266305024), (40, 15413368807808958715881067198283776)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1252 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8409 ecItem_1252 = true := by
  decide +kernel

@[expose] def ecItem_1253 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [53], [3, 4, 8, 41], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1253 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8410 ecItem_1253 = true := by
  decide +kernel

@[expose] def ecItem_1254 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [21], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1254 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8411 ecItem_1254 = true := by
  decide +kernel

@[expose] def ecItem_1255 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [37], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1255 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8412 ecItem_1255 = true := by
  decide +kernel

@[expose] def ecItem_1256 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [56], [3, 4, 8, 41], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1256 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8413 ecItem_1256 = true := by
  decide +kernel

@[expose] def ecItem_1257 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [24], [4, 5, 6, 9], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1257 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8414 ecItem_1257 = true := by
  decide +kernel

@[expose] def ecItem_1258 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [40], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1258 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8415 ecItem_1258 = true := by
  decide +kernel

@[expose] def ecItem_1259 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 2, ⟨7, 26, [35], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (32607205753520921148819797523952080) (0)⟩)]

private theorem hEC_1259 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8416 ecItem_1259 = true := by
  decide +kernel

@[expose] def ecItem_1260 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨8, 42, [51], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (32607205753520921148819797523952080) (0)⟩)]

private theorem hEC_1260 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8417 ecItem_1260 = true := by
  decide +kernel

@[expose] def ecItem_1261 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 3, ⟨6, 10, [19], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (32607205753520921148819797523952080) (0)⟩)]

private theorem hEC_1261 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8418 ecItem_1261 = true := by
  decide +kernel

@[expose] def ecItem_1262 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨7, 28, [35], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (29555003501931441341002632584229745) (0)⟩)]

private theorem hEC_1262 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8419 ecItem_1262 = true := by
  decide +kernel

@[expose] def ecItem_1263 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 3, ⟨8, 44, [51], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (29555003501931441341002632584229745) (0)⟩)]

private theorem hEC_1263 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8420 ecItem_1263 = true := by
  decide +kernel

@[expose] def ecItem_1264 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 4, ⟨6, 12, [19], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (29555003501931441341002632584229745) (0)⟩)]

private theorem hEC_1264 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8421 ecItem_1264 = true := by
  decide +kernel

@[expose] def ecItem_1265 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [5], [4, 6, 11, 17, 18], [3, 5, 8, 9, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 9, 13, 15, 16, 19, 21, 23, 24], [(5, 71967073428832816198934646686220288), (9, 4301541397679153162921495511047340032), (13, 3754126698203345457046840511446384640), (15, 3470861565722193480364864103021281280), (16, 3546318542606716326668262106472644608), (19, 3609921387541962127640933190007259136), (21, 3654691484691938690612384194499706880), (23, 3487686867833190728230178175066308608), (24, 3491677787145771030806786818487353344)]⟩, .direct (3927359091353535165877338554169089878) (1003081870888072891824546534064799068)⟩)]

private theorem hEC_1265 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8422 ecItem_1265 = true := by
  decide +kernel

@[expose] def ecItem_1266 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨7, 28, [27], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (8389741206690084440840108360956309) (0)⟩)]

private theorem hEC_1266 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8423 ecItem_1266 = true := by
  decide +kernel

@[expose] def ecItem_1267 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 3, ⟨8, 44, [43], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (8389741206690084440840108360956309) (0)⟩)]

private theorem hEC_1267 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8424 ecItem_1267 = true := by
  decide +kernel

@[expose] def ecItem_1268 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 4, ⟨6, 12, [11], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (8389741206690084440840108360956309) (0)⟩)]

private theorem hEC_1268 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8425 ecItem_1268 = true := by
  decide +kernel

@[expose] def ecItem_1269 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [34, 36], [3, 5, 7, 25, 26, 28, 30, 33, 35], [4, 27, 29, 31, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (2000021214684080637024236968643837) (352496488772373163469944460715681)⟩)]

private theorem hEC_1269 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8426 ecItem_1269 = true := by
  decide +kernel

@[expose] def ecItem_1270 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [50, 52], [3, 4, 8, 41, 42, 44, 46, 49, 51], [5, 43, 45, 47, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (2000021214684080637024236968643837) (352496488772373163469944460715681)⟩)]

private theorem hEC_1270 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8427 ecItem_1270 = true := by
  decide +kernel

@[expose] def ecItem_1271 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [18, 20], [4, 5, 6, 9, 10, 12, 14, 17, 19], [3, 11, 13, 15, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (2000021214684080637024236968643837) (352496488772373163469944460715681)⟩)]

private theorem hEC_1271 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8428 ecItem_1271 = true := by
  decide +kernel

@[expose] def ecItem_1272 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 35, 36], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 38], [4, 27, 29, 32, 35, 36, 37, 39], false, true, false, none, .direct (566273874805636955894425125970337) (155395051452425471026183040361302)⟩)]

private theorem hEC_1272 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8429 ecItem_1272 = true := by
  decide +kernel

@[expose] def ecItem_1273 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 51, 52], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 54], [5, 43, 45, 48, 51, 52, 53, 55], false, true, false, none, .direct (566273874805636955894425125970337) (155395051452425471026183040361302)⟩)]

private theorem hEC_1273 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8430 ecItem_1273 = true := by
  decide +kernel

@[expose] def ecItem_1274 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 19, 20], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 22], [3, 11, 13, 16, 19, 20, 21, 23], false, true, false, none, .direct (566273874805636955894425125970337) (155395051452425471026183040361302)⟩)]

private theorem hEC_1274 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8431 ecItem_1274 = true := by
  decide +kernel

@[expose] def ecItem_1275 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [35, 36], [3, 5, 7, 25, 26, 27, 28, 30, 31, 33, 34, 38], [4, 29, 32, 35, 36, 37, 39], false, true, false, none, .direct (422295310481956230419786658482732) (115858260190410269377399505319610)⟩)]

private theorem hEC_1275 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8432 ecItem_1275 = true := by
  decide +kernel

@[expose] def ecItem_1276 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [51, 52], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50, 54], [5, 45, 48, 51, 52, 53, 55], false, true, false, none, .direct (422295310481956230419786658482732) (115858260190410269377399505319610)⟩)]

private theorem hEC_1276 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8433 ecItem_1276 = true := by
  decide +kernel

@[expose] def ecItem_1277 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [19, 20], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18, 22], [3, 13, 16, 19, 20, 21, 23], false, true, false, none, .direct (422295310481956230419786658482732) (115858260190410269377399505319610)⟩)]

private theorem hEC_1277 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8434 ecItem_1277 = true := by
  decide +kernel

@[expose] def ecItem_1278 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [31, 35, 36], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 38], [4, 29, 31, 32, 35, 36, 37, 39], false, true, false, none, .direct (531007072297859096252602927782264) (145796255798735815538896163781906)⟩)]

private theorem hEC_1278 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8435 ecItem_1278 = true := by
  decide +kernel

@[expose] def ecItem_1279 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [47, 51, 52], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 54], [5, 45, 47, 48, 51, 52, 53, 55], false, true, false, none, .direct (531007072297859096252602927782264) (145796255798735815538896163781906)⟩)]

private theorem hEC_1279 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8436 ecItem_1279 = true := by
  decide +kernel

@[expose] def ecItem_1280 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [15, 19, 20], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 22], [3, 13, 15, 16, 19, 20, 21, 23], false, true, false, none, .direct (531007072297859096252602927782264) (145796255798735815538896163781906)⟩)]

private theorem hEC_1280 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8437 ecItem_1280 = true := by
  decide +kernel

@[expose] def ecItem_1281 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [53], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1281 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8438 ecItem_1281 = true := by
  decide +kernel

@[expose] def ecItem_1282 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [21], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1282 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8439 ecItem_1282 = true := by
  decide +kernel

@[expose] def ecItem_1283 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [37], [3, 5, 7], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1283 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8440 ecItem_1283 = true := by
  decide +kernel

@[expose] def ecItem_1284 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 4, ⟨25, 26, [4], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (128009576910525344148732174496767244564) (74907238133719369322757202278656862057)⟩)]

private theorem hEC_1284 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8441 ecItem_1284 = true := by
  decide +kernel

@[expose] def ecItem_1285 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [47, 52, 55], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 51, 54], [5, 45, 47, 48, 52, 53, 55], false, true, false, none, .direct (371608443085519944225349469566415) (101979285886299025856575979543212)⟩)]

private theorem hEC_1285 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8442 ecItem_1285 = true := by
  decide +kernel

@[expose] def ecItem_1286 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [15, 20, 23], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 19, 22], [3, 13, 15, 16, 20, 21, 23], false, true, false, none, .direct (371608443085519944225349469566415) (101979285886299025856575979543212)⟩)]

private theorem hEC_1286 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8443 ecItem_1286 = true := by
  decide +kernel

@[expose] def ecItem_1287 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [31, 36, 39], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 35, 38], [4, 29, 31, 32, 36, 37, 39], false, true, false, none, .direct (371608443085519944225349469566415) (101979285886299025856575979543212)⟩)]

private theorem hEC_1287 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8444 ecItem_1287 = true := by
  decide +kernel

@[expose] def ecItem_1288 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [56], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1288 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8445 ecItem_1288 = true := by
  decide +kernel

@[expose] def ecItem_1289 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [24], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1289 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8446 ecItem_1289 = true := by
  decide +kernel

@[expose] def ecItem_1290 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [40], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1290 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8447 ecItem_1290 = true := by
  decide +kernel

@[expose] def ecItem_1291 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [55], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1291 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8448 ecItem_1291 = true := by
  decide +kernel

@[expose] def ecItem_1292 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [23], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1292 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8449 ecItem_1292 = true := by
  decide +kernel

@[expose] def ecItem_1293 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [39], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1293 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8450 ecItem_1293 = true := by
  decide +kernel

@[expose] def ecItem_1294 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [23], [4, 5, 12, 14, 20, 22], [3, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(6, 383774980268973561688539602616320), (9, 10564387366493438080840810660626432), (10, 12603037053360987113603585575747584), (11, 9188703843091776283028531661766656), (13, 8935765544075537931222948539006976), (15, 12951906166531528703947728704503808), (16, 11869776092708434987634756985815040), (17, 13921030279759041631236442652934144), (18, 17279503440889027256072808962195456), (19, 11156560913556247430386261518450688), (21, 11353597791801998373180629300805632), (23, 16167253562301535132674331265466368)]⟩, .base⟩)]

private theorem hEC_1294 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8451 ecItem_1294 = true := by
  decide +kernel

@[expose] def ecItem_1295 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [39], [3, 5, 28, 30, 36, 38], [4, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(7, 383774980268973561688539602616320), (25, 10564387366493438080840810660626432), (26, 12603037053360987113603585575747584), (27, 9188703843091776283028531661766656), (29, 8935765544075537931222948539006976), (31, 12951906166531528703947728704503808), (32, 11869776092708434987634756985815040), (33, 13921030279759041631236442652934144), (34, 17279503440889027256072808962195456), (35, 11156560913556247430386261518450688), (37, 11353597791801998373180629300805632), (39, 16167253562301535132674331265466368)]⟩, .base⟩)]

private theorem hEC_1295 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8452 ecItem_1295 = true := by
  decide +kernel

@[expose] def ecItem_1296 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [55], [3, 4, 44, 46, 52, 54], [5, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 383774980268973561688539602616320), (41, 10564387366493438080840810660626432), (42, 12603037053360987113603585575747584), (43, 9188703843091776283028531661766656), (45, 8935765544075537931222948539006976), (47, 12951906166531528703947728704503808), (48, 11869776092708434987634756985815040), (49, 13921030279759041631236442652934144), (50, 17279503440889027256072808962195456), (51, 11156560913556247430386261518450688), (53, 11353597791801998373180629300805632), (55, 16167253562301535132674331265466368)]⟩, .base⟩)]

private theorem hEC_1296 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8453 ecItem_1296 = true := by
  decide +kernel

@[expose] def ecItem_1297 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 23], [4, 5, 6, 9, 10, 11, 14, 15, 17, 18, 19, 20, 22], [3, 12, 13, 16, 21, 23], false, true, false, none, .direct (196827054923205461002291859802720) (53953201949553721697985783343782)⟩)]

private theorem hEC_1297 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8454 ecItem_1297 = true := by
  decide +kernel

@[expose] def ecItem_1298 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 39], [3, 5, 7, 25, 26, 27, 30, 31, 33, 34, 35, 36, 38], [4, 28, 29, 32, 37, 39], false, true, false, none, .direct (196827054923205461002291859802720) (53953201949553721697985783343782)⟩)]

private theorem hEC_1298 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8455 ecItem_1298 = true := by
  decide +kernel

@[expose] def ecItem_1299 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 55], [3, 4, 8, 41, 42, 43, 46, 47, 49, 50, 51, 52, 54], [5, 44, 45, 48, 53, 55], false, true, false, none, .direct (196827054923205461002291859802720) (53953201949553721697985783343782)⟩)]

private theorem hEC_1299 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8456 ecItem_1299 = true := by
  decide +kernel

theorem hEdgeClauseChunk_25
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
    ∀ j, 8407 ≤ j → j < 8457 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8407 + (j - 8407) := by omega
  have hlt : j - 8407 < 50 := by omega
  rw [hsub]
  exact match j - 8407, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8407 ecItem_1250 hEC_1250 8407 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8408 ecItem_1251 hEC_1251 8408 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8409 ecItem_1252 hEC_1252 8409 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8410 ecItem_1253 hEC_1253 8410 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8411 ecItem_1254 hEC_1254 8411 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8412 ecItem_1255 hEC_1255 8412 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8413 ecItem_1256 hEC_1256 8413 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8414 ecItem_1257 hEC_1257 8414 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8415 ecItem_1258 hEC_1258 8415 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8416 ecItem_1259 hEC_1259 8416 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8417 ecItem_1260 hEC_1260 8417 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8418 ecItem_1261 hEC_1261 8418 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8419 ecItem_1262 hEC_1262 8419 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8420 ecItem_1263 hEC_1263 8420 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8421 ecItem_1264 hEC_1264 8421 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8422 ecItem_1265 hEC_1265 8422 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8423 ecItem_1266 hEC_1266 8423 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8424 ecItem_1267 hEC_1267 8424 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8425 ecItem_1268 hEC_1268 8425 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8426 ecItem_1269 hEC_1269 8426 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8427 ecItem_1270 hEC_1270 8427 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8428 ecItem_1271 hEC_1271 8428 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8429 ecItem_1272 hEC_1272 8429 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8430 ecItem_1273 hEC_1273 8430 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8431 ecItem_1274 hEC_1274 8431 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8432 ecItem_1275 hEC_1275 8432 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8433 ecItem_1276 hEC_1276 8433 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8434 ecItem_1277 hEC_1277 8434 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8435 ecItem_1278 hEC_1278 8435 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8436 ecItem_1279 hEC_1279 8436 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8437 ecItem_1280 hEC_1280 8437 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8438 ecItem_1281 hEC_1281 8438 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8439 ecItem_1282 hEC_1282 8439 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8440 ecItem_1283 hEC_1283 8440 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8441 ecItem_1284 hEC_1284 8441 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8442 ecItem_1285 hEC_1285 8442 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8443 ecItem_1286 hEC_1286 8443 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8444 ecItem_1287 hEC_1287 8444 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8445 ecItem_1288 hEC_1288 8445 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8446 ecItem_1289 hEC_1289 8446 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8447 ecItem_1290 hEC_1290 8447 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8448 ecItem_1291 hEC_1291 8448 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8449 ecItem_1292 hEC_1292 8449 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8450 ecItem_1293 hEC_1293 8450 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8451 ecItem_1294 hEC_1294 8451 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8452 ecItem_1295 hEC_1295 8452 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8453 ecItem_1296 hEC_1296 8453 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8454 ecItem_1297 hEC_1297 8454 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8455 ecItem_1298 hEC_1298 8455 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8456 ecItem_1299 hEC_1299 8456 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
