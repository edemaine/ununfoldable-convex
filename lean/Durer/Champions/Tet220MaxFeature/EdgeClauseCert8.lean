module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_400 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 40], [(7, 391309988697214913129777350049792), (25, 10592411394329449195405215279349760), (26, 12469911582019220613818119108952064), (27, 9244733683737839860486117800280064), (29, 9031245525939300094435246819246080), (31, 12973553784816601172274140160196608), (32, 11864362164700074095007303691403264), (33, 13964230435090503772078533152604160), (34, 17236639275512217572233206619439104), (35, 11207712014234538096839868526100480), (37, 11362003443891403169761197266305024), (40, 15413368807808958715881067198283776)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_400 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7557 ecItem_400 = true := by
  decide +kernel

@[expose] def ecItem_401 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 56], [(8, 391309988697214913129777350049792), (41, 10592411394329449195405215279349760), (42, 12469911582019220613818119108952064), (43, 9244733683737839860486117800280064), (45, 9031245525939300094435246819246080), (47, 12973553784816601172274140160196608), (48, 11864362164700074095007303691403264), (49, 13964230435090503772078533152604160), (50, 17236639275512217572233206619439104), (51, 11207712014234538096839868526100480), (53, 11362003443891403169761197266305024), (56, 15413368807808958715881067198283776)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_401 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7558 ecItem_401 = true := by
  decide +kernel

@[expose] def ecItem_402 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 8, ⟨7, 34, [35], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (21037923374962130965448153400921498) (0)⟩)]

private theorem hEC_402 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7559 ecItem_402 = true := by
  decide +kernel

@[expose] def ecItem_403 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 2, ⟨9, 15, [14], [3, 6], [9, 10, 11, 12, 13, 14, 16], false, true, false, none, .direct (1120013733070872786415027181137365595) (0)⟩)]

private theorem hEC_403 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7560 ecItem_403 = true := by
  decide +kernel

@[expose] def ecItem_404 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(131, 2, ⟨25, 31, [30], [4, 7], [25, 26, 27, 28, 29, 30, 32], false, true, false, none, .direct (1120013733070872786415027181137365595) (0)⟩)]

private theorem hEC_404 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7561 ecItem_404 = true := by
  decide +kernel

@[expose] def ecItem_405 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 2, ⟨41, 47, [46], [5, 8], [41, 42, 43, 44, 45, 46, 48], false, true, false, none, .direct (1120013733070872786415027181137365595) (0)⟩)]

private theorem hEC_405 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7562 ecItem_405 = true := by
  decide +kernel

@[expose] def ecItem_406 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨39, 40, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (169316308679334976950974378803790704742) (778803486502391156280523259517571894)⟩)]

private theorem hEC_406 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7563 ecItem_406 = true := by
  decide +kernel

@[expose] def ecItem_407 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(216, 3, ⟨55, 56, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (169316308679334976950974378803790704742) (778803486502391156280523259517571894)⟩)]

private theorem hEC_407 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7564 ecItem_407 = true := by
  decide +kernel

@[expose] def ecItem_408 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 3, ⟨23, 24, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (169316308654062416205394331451600379557) (778803518028527243971240165734238417)⟩)]

private theorem hEC_408 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7565 ecItem_408 = true := by
  decide +kernel

@[expose] def ecItem_409 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(6, 394942988229275857473133093060608), (9, 10577187031525607658410215791919104), (10, 12611855276594346134692261884067840), (11, 9196891926043038484909770256941056), (13, 8944042925768606098666209562066944), (15, 12961829417578423597658533252825088), (16, 11879148475003498464816698782384128), (17, 13931316712047994278265078247587840), (18, 17288668997404290888722766066876416), (19, 11164568527305256105143866824327168), (21, 11361443803812381734024591112667136), (23, 16176751644977790035755367401521152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_409 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7566 ecItem_409 = true := by
  decide +kernel

@[expose] def ecItem_410 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(7, 394942988229275857473133093060608), (25, 10577187031525607658410215791919104), (26, 12611855276594346134692261884067840), (27, 9196891926043038484909770256941056), (29, 8944042925768606098666209562066944), (31, 12961829417578423597658533252825088), (32, 11879148475003498464816698782384128), (33, 13931316712047994278265078247587840), (34, 17288668997404290888722766066876416), (35, 11164568527305256105143866824327168), (37, 11361443803812381734024591112667136), (39, 16176751644977790035755367401521152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_410 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7567 ecItem_410 = true := by
  decide +kernel

@[expose] def ecItem_411 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 394942988229275857473133093060608), (41, 10577187031525607658410215791919104), (42, 12611855276594346134692261884067840), (43, 9196891926043038484909770256941056), (45, 8944042925768606098666209562066944), (47, 12961829417578423597658533252825088), (48, 11879148475003498464816698782384128), (49, 13931316712047994278265078247587840), (50, 17288668997404290888722766066876416), (51, 11164568527305256105143866824327168), (53, 11361443803812381734024591112667136), (55, 16176751644977790035755367401521152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_411 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7568 ecItem_411 = true := by
  decide +kernel

@[expose] def ecItem_412 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [50], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_412 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7569 ecItem_412 = true := by
  decide +kernel

@[expose] def ecItem_413 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [18], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_413 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7570 ecItem_413 = true := by
  decide +kernel

@[expose] def ecItem_414 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [41], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376516062253913589444182389293056), (41, 10491105074343786196333135591899136), (42, 13413543872154111008657600717783040), (45, 9372065791465309850379108602609664), (47, 12616924911129102139547949121667072), (48, 11762441897203921395715909728862208), (49, 12878117266987237658116180431339520), (50, 17129753857848090114837440028999680), (51, 10459292211702982324073949898473472), (53, 10974872706100055791551255557439488), (55, 16898604723035612935874957870628864), (56, 16212691701059540758731998279761920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_414 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7571 ecItem_414 = true := by
  decide +kernel

@[expose] def ecItem_415 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [9], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 376516062253913589444182389293056), (9, 10491105074343786196333135591899136), (10, 13413543872154111008657600717783040), (13, 9372065791465309850379108602609664), (15, 12616924911129102139547949121667072), (16, 11762441897203921395715909728862208), (17, 12878117266987237658116180431339520), (18, 17129753857848090114837440028999680), (19, 10459292211702982324073949898473472), (21, 10974872706100055791551255557439488), (23, 16898604723035612935874957870628864), (24, 16212691701059540758731998279761920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_415 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7572 ecItem_415 = true := by
  decide +kernel

@[expose] def ecItem_416 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [19], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (21989972417160213348113473484369804) (0)⟩)]

private theorem hEC_416 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7573 ecItem_416 = true := by
  decide +kernel

@[expose] def ecItem_417 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [35], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (21989972417160213348113473484369804) (0)⟩)]

private theorem hEC_417 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7574 ecItem_417 = true := by
  decide +kernel

@[expose] def ecItem_418 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [51], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (21989972417160213348113473484369804) (0)⟩)]

private theorem hEC_418 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7575 ecItem_418 = true := by
  decide +kernel

@[expose] def ecItem_419 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(100, 1, ⟨15, 16, [9], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (4723341244149479138184955238915222518) (0)⟩)]

private theorem hEC_419 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7576 ecItem_419 = true := by
  decide +kernel

@[expose] def ecItem_420 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [28], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_420 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7577 ecItem_420 = true := by
  decide +kernel

@[expose] def ecItem_421 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [44], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(8, 157990289644848670608274906677248), (41, 10122556343592142344182415092613120), (42, 12679454658110402718037487908814848), (43, 8862410843946629715171036782133248), (45, 8641273502041743418761223277117440), (47, 12580193273520718315840967335215104), (48, 11590681337138095880564259319447552), (51, 10837347722277007786656549465751552), (53, 11160778986138820717334256492216320), (55, 16478004819946660369095550436376576), (56, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_421 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7578 ecItem_421 = true := by
  decide +kernel

@[expose] def ecItem_422 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [12], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_422 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7579 ecItem_422 = true := by
  decide +kernel

@[expose] def ecItem_423 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 2, ⟨7, 26, [4], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 25, 27, 28, 33, 34, 35, 36], [(4, 1210644269174165835890089212772352), (25, 4773323482046699205943329830417203200), (27, 3813845113134983986137328828404465664), (28, 3867133514362355300537299461235277824), (33, 3701773183579496376144752769866137600), (34, 3001376003916703094351364777876389888), (35, 3611326627909311907835623133784571904), (36, 3612267508846564557181072656427909120)]⟩, .direct (180269604622975907134093605495420123267) (10590933583430435753453900118819894993)⟩)]

private theorem hEC_423 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7580 ecItem_423 = true := by
  decide +kernel

@[expose] def ecItem_424 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨8, 42, [5], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 41, 43, 44, 49, 50, 51, 52], [(5, 1210644269174165835890089212772352), (41, 4773323482046699205943329830417203200), (43, 3813845113134983986137328828404465664), (44, 3867133514362355300537299461235277824), (49, 3701773183579496376144752769866137600), (50, 3001376003916703094351364777876389888), (51, 3611326627909311907835623133784571904), (52, 3612267508846564557181072656427909120)]⟩, .direct (180269604622975907134093605495420123267) (10590933583430435753453900118819894993)⟩)]

private theorem hEC_424 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7581 ecItem_424 = true := by
  decide +kernel

@[expose] def ecItem_425 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 3, ⟨6, 10, [3], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 9, 11, 12, 17, 18, 19, 20], [(3, 1210644269174165835890089212772352), (9, 4773323482046699205943329830417203200), (11, 3813845113134983986137328828404465664), (12, 3867133514362355300537299461235277824), (17, 3701773183579496376144752769866137600), (18, 3001376003916703094351364777876389888), (19, 3611326627909311907835623133784571904), (20, 3612267508846564557181072656427909120)]⟩, .direct (180269604622975907134093605495420123267) (10590933583430435753453900118819894993)⟩)]

private theorem hEC_425 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7582 ecItem_425 = true := by
  decide +kernel

@[expose] def ecItem_426 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(81, 4, ⟨9, 10, [15], [3, 6], [9, 14, 15, 16], false, true, false, none, .direct (758147640200456844990008545086974686) (74336296308735195215792927385656)⟩)]

private theorem hEC_426 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7583 ecItem_426 = true := by
  decide +kernel

@[expose] def ecItem_427 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 4, ⟨25, 26, [31], [4, 7], [25, 30, 31, 32], false, true, false, none, .direct (758147640200456844990008545086974686) (74336296308735195215792927385656)⟩)]

private theorem hEC_427 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7584 ecItem_427 = true := by
  decide +kernel

@[expose] def ecItem_428 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(178, 4, ⟨41, 42, [47], [5, 8], [41, 46, 47, 48], false, true, false, none, .direct (758147640200456844990008545086974686) (74336296308735195215792927385656)⟩)]

private theorem hEC_428 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7585 ecItem_428 = true := by
  decide +kernel

@[expose] def ecItem_429 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨10, 13, [9], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2645179408053250702550342601158579364) (0)⟩)]

private theorem hEC_429 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7586 ecItem_429 = true := by
  decide +kernel

@[expose] def ecItem_430 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 1, ⟨26, 29, [25], [4], [7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2645179408053250702550342601158579364) (0)⟩)]

private theorem hEC_430 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7587 ecItem_430 = true := by
  decide +kernel

@[expose] def ecItem_431 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨42, 45, [41], [5], [8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2645179408053250702550342601158579364) (0)⟩)]

private theorem hEC_431 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7588 ecItem_431 = true := by
  decide +kernel

@[expose] def ecItem_432 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 0, ⟨44, 8, [41], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (45751575460289151604029790324995365393) (421853090141274133582018835112664)⟩)]

private theorem hEC_432 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7589 ecItem_432 = true := by
  decide +kernel

@[expose] def ecItem_433 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(207, 1, ⟨50, 56, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (170279019293603046019342474692029725702) (3448408616032246718019336660119818)⟩)]

private theorem hEC_433 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7590 ecItem_433 = true := by
  decide +kernel

@[expose] def ecItem_434 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(111, 1, ⟨18, 24, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (170279019293603046019342474692029725702) (3448408616032246718019336660119818)⟩)]

private theorem hEC_434 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7591 ecItem_434 = true := by
  decide +kernel

@[expose] def ecItem_435 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(160, 1, ⟨34, 40, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (170279019293603046019342474692029725702) (3448408616032246718019336660119818)⟩)]

private theorem hEC_435 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7592 ecItem_435 = true := by
  decide +kernel

@[expose] def ecItem_436 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(214, 1, ⟨55, 49, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (204347098758797200447231161946536042391) (45996493436366845382959444835621393)⟩)]

private theorem hEC_436 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7593 ecItem_436 = true := by
  decide +kernel

@[expose] def ecItem_437 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28], [3, 5, 33, 39], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37], [(7, 193558612950221330627748612276224), (25, 10264047503330978778254729535291392), (26, 12401887157411501934361215292669952), (27, 9043130246952888107475089236164608), (29, 8772105186062163262837521767202816), (31, 12698703638999383573564011493457920), (32, 11635554805462137138949955476520960), (34, 17148391078312862479107135088099328), (35, 11012677753018699560965451731173376), (37, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_437 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7594 ecItem_437 = true := by
  decide +kernel

@[expose] def ecItem_438 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44], [3, 4, 49, 55], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53], [(8, 193558612950221330627748612276224), (41, 10264047503330978778254729535291392), (42, 12401887157411501934361215292669952), (43, 9043130246952888107475089236164608), (45, 8772105186062163262837521767202816), (47, 12698703638999383573564011493457920), (48, 11635554805462137138949955476520960), (50, 17148391078312862479107135088099328), (51, 11012677753018699560965451731173376), (53, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_438 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7595 ecItem_438 = true := by
  decide +kernel

@[expose] def ecItem_439 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(185, 5, ⟨42, 46, [45], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_439 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7596 ecItem_439 = true := by
  decide +kernel

@[expose] def ecItem_440 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 5, ⟨10, 14, [13], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_440 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7597 ecItem_440 = true := by
  decide +kernel

@[expose] def ecItem_441 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(136, 5, ⟨26, 30, [29], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_441 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7598 ecItem_441 = true := by
  decide +kernel

@[expose] def ecItem_442 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11], [4, 5, 17, 23], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21], [(6, 193558612950221330627748612276224), (9, 10264047503330978778254729535291392), (10, 12401887157411501934361215292669952), (11, 9043130246952888107475089236164608), (13, 8772105186062163262837521767202816), (15, 12698703638999383573564011493457920), (16, 11635554805462137138949955476520960), (18, 17148391078312862479107135088099328), (19, 11012677753018699560965451731173376), (21, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_442 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7599 ecItem_442 = true := by
  decide +kernel

@[expose] def ecItem_443 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27], [3, 5, 33, 39], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37], [(7, 193558612950221330627748612276224), (25, 10264047503330978778254729535291392), (26, 12401887157411501934361215292669952), (27, 9043130246952888107475089236164608), (29, 8772105186062163262837521767202816), (31, 12698703638999383573564011493457920), (32, 11635554805462137138949955476520960), (34, 17148391078312862479107135088099328), (35, 11012677753018699560965451731173376), (37, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_443 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7600 ecItem_443 = true := by
  decide +kernel

@[expose] def ecItem_444 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43], [3, 4, 49, 55], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53], [(8, 193558612950221330627748612276224), (41, 10264047503330978778254729535291392), (42, 12401887157411501934361215292669952), (43, 9043130246952888107475089236164608), (45, 8772105186062163262837521767202816), (47, 12698703638999383573564011493457920), (48, 11635554805462137138949955476520960), (50, 17148391078312862479107135088099328), (51, 11012677753018699560965451731173376), (53, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_444 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7601 ecItem_444 = true := by
  decide +kernel

@[expose] def ecItem_445 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14], [4, 5, 17, 23], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21], [(6, 193558612950221330627748612276224), (9, 10264047503330978778254729535291392), (10, 12401887157411501934361215292669952), (11, 9043130246952888107475089236164608), (13, 8772105186062163262837521767202816), (15, 12698703638999383573564011493457920), (16, 11635554805462137138949955476520960), (18, 17148391078312862479107135088099328), (19, 11012677753018699560965451731173376), (21, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_445 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7602 ecItem_445 = true := by
  decide +kernel

@[expose] def ecItem_446 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30], [3, 5, 33, 39], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37], [(7, 193558612950221330627748612276224), (25, 10264047503330978778254729535291392), (26, 12401887157411501934361215292669952), (27, 9043130246952888107475089236164608), (29, 8772105186062163262837521767202816), (31, 12698703638999383573564011493457920), (32, 11635554805462137138949955476520960), (34, 17148391078312862479107135088099328), (35, 11012677753018699560965451731173376), (37, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_446 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7603 ecItem_446 = true := by
  decide +kernel

@[expose] def ecItem_447 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46], [3, 4, 49, 55], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53], [(8, 193558612950221330627748612276224), (41, 10264047503330978778254729535291392), (42, 12401887157411501934361215292669952), (43, 9043130246952888107475089236164608), (45, 8772105186062163262837521767202816), (47, 12698703638999383573564011493457920), (48, 11635554805462137138949955476520960), (50, 17148391078312862479107135088099328), (51, 11012677753018699560965451731173376), (53, 11229153758846692810285640404959232)]⟩, .base⟩)]

private theorem hEC_447 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7604 ecItem_447 = true := by
  decide +kernel

@[expose] def ecItem_448 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [14], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 369471417873006574053086164156416), (9, 10129968132654493109834912570015744), (10, 13259983524380224359159123650019328), (11, 8766011068422003223696464534306816), (13, 9221147617364517182624006158680064), (15, 12435717174207198204967047338655744), (16, 11587296687171305150473783239245824), (17, 12884935467468376551678971891154944), (18, 17163293024641443564980603344388096), (19, 10515911642968741691201922799763456), (21, 11011095729013566023628467464044544), (23, 16863203792387431029076197690572800), (24, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_448 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7605 ecItem_448 = true := by
  decide +kernel

@[expose] def ecItem_449 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [46], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 369471417873006574053086164156416), (41, 10129968132654493109834912570015744), (42, 13259983524380224359159123650019328), (43, 8766011068422003223696464534306816), (45, 9221147617364517182624006158680064), (47, 12435717174207198204967047338655744), (48, 11587296687171305150473783239245824), (49, 12884935467468376551678971891154944), (50, 17163293024641443564980603344388096), (51, 10515911642968741691201922799763456), (53, 11011095729013566023628467464044544), (55, 16863203792387431029076197690572800), (56, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_449 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7606 ecItem_449 = true := by
  decide +kernel

theorem hEdgeClauseChunk_8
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
    ∀ j, 7557 ≤ j → j < 7607 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7557 + (j - 7557) := by omega
  have hlt : j - 7557 < 50 := by omega
  rw [hsub]
  exact match j - 7557, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7557 ecItem_400 hEC_400 7557 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7558 ecItem_401 hEC_401 7558 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7559 ecItem_402 hEC_402 7559 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7560 ecItem_403 hEC_403 7560 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7561 ecItem_404 hEC_404 7561 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7562 ecItem_405 hEC_405 7562 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7563 ecItem_406 hEC_406 7563 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7564 ecItem_407 hEC_407 7564 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7565 ecItem_408 hEC_408 7565 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7566 ecItem_409 hEC_409 7566 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7567 ecItem_410 hEC_410 7567 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7568 ecItem_411 hEC_411 7568 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7569 ecItem_412 hEC_412 7569 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7570 ecItem_413 hEC_413 7570 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7571 ecItem_414 hEC_414 7571 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7572 ecItem_415 hEC_415 7572 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7573 ecItem_416 hEC_416 7573 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7574 ecItem_417 hEC_417 7574 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7575 ecItem_418 hEC_418 7575 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7576 ecItem_419 hEC_419 7576 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7577 ecItem_420 hEC_420 7577 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7578 ecItem_421 hEC_421 7578 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7579 ecItem_422 hEC_422 7579 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7580 ecItem_423 hEC_423 7580 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7581 ecItem_424 hEC_424 7581 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7582 ecItem_425 hEC_425 7582 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7583 ecItem_426 hEC_426 7583 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7584 ecItem_427 hEC_427 7584 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7585 ecItem_428 hEC_428 7585 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7586 ecItem_429 hEC_429 7586 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7587 ecItem_430 hEC_430 7587 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7588 ecItem_431 hEC_431 7588 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7589 ecItem_432 hEC_432 7589 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7590 ecItem_433 hEC_433 7590 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7591 ecItem_434 hEC_434 7591 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7592 ecItem_435 hEC_435 7592 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7593 ecItem_436 hEC_436 7593 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7594 ecItem_437 hEC_437 7594 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7595 ecItem_438 hEC_438 7595 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7596 ecItem_439 hEC_439 7596 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7597 ecItem_440 hEC_440 7597 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7598 ecItem_441 hEC_441 7598 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7599 ecItem_442 hEC_442 7599 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7600 ecItem_443 hEC_443 7600 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7601 ecItem_444 hEC_444 7601 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7602 ecItem_445 hEC_445 7602 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7603 ecItem_446 hEC_446 7603 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7604 ecItem_447 hEC_447 7604 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7605 ecItem_448 hEC_448 7605 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7606 ecItem_449 hEC_449 7606 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
