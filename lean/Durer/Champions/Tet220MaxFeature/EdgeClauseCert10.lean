module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_500 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(107, 3, ⟨18, 17, [20], [3, 6], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3261754303634081025157908538189400331) (0)⟩)]

private theorem hEC_500 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7657 ecItem_500 = true := by
  decide +kernel

@[expose] def ecItem_501 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 3, ⟨34, 33, [36], [4, 7], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3261754303634081025157908538189400331) (0)⟩)]

private theorem hEC_501 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7658 ecItem_501 = true := by
  decide +kernel

@[expose] def ecItem_502 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 3, ⟨50, 49, [52], [5, 8], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3261754303634081025157908538189400331) (0)⟩)]

private theorem hEC_502 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7659 ecItem_502 = true := by
  decide +kernel

@[expose] def ecItem_503 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [5], [4, 8], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(5, 47562687593867395683345036637896704), (6, 4490856178498971954511989480508882944), (9, 4311342388705696555050898039668473856), (10, 3166218627155506655339011361413791744), (11, 3626073857631505080660726751288098816), (13, 3577112262695423981791229394389303296), (15, 3359424397468915381693245753749667840), (16, 3340545836851333317752789608412741632), (17, 4055306089729910218422531750637862912), (18, 3122319901962814665166837673942319104), (21, 3535773529120546231451190330298204160), (23, 3457852376334892399704768702337515520), (24, 3449909183593526645731817694269800448)]⟩, .direct (8533844183167842518129708296107610190) (0)⟩)]

private theorem hEC_503 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7660 ecItem_503 = true := by
  decide +kernel

@[expose] def ecItem_504 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [33], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 376516062253913589444182389293056), (25, 10491105074343786196333135591899136), (26, 13413543872154111008657600717783040), (29, 9372065791465309850379108602609664), (31, 12616924911129102139547949121667072), (32, 11762441897203921395715909728862208), (33, 12878117266987237658116180431339520), (34, 17129753857848090114837440028999680), (35, 10459292211702982324073949898473472), (37, 10974872706100055791551255557439488), (39, 16898604723035612935874957870628864), (40, 16212691701059540758731998279761920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_504 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7661 ecItem_504 = true := by
  decide +kernel

@[expose] def ecItem_505 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [49], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376516062253913589444182389293056), (41, 10491105074343786196333135591899136), (42, 13413543872154111008657600717783040), (45, 9372065791465309850379108602609664), (47, 12616924911129102139547949121667072), (48, 11762441897203921395715909728862208), (49, 12878117266987237658116180431339520), (50, 17129753857848090114837440028999680), (51, 10459292211702982324073949898473472), (53, 10974872706100055791551255557439488), (55, 16898604723035612935874957870628864), (56, 16212691701059540758731998279761920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_505 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7662 ecItem_505 = true := by
  decide +kernel

@[expose] def ecItem_506 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [17], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 376516062253913589444182389293056), (9, 10491105074343786196333135591899136), (10, 13413543872154111008657600717783040), (13, 9372065791465309850379108602609664), (15, 12616924911129102139547949121667072), (16, 11762441897203921395715909728862208), (17, 12878117266987237658116180431339520), (18, 17129753857848090114837440028999680), (19, 10459292211702982324073949898473472), (21, 10974872706100055791551255557439488), (23, 16898604723035612935874957870628864), (24, 16212691701059540758731998279761920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_506 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7663 ecItem_506 = true := by
  decide +kernel

@[expose] def ecItem_507 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 5, ⟨41, 8, [47], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (211287631637295892059960353591583329) (0)⟩)]

private theorem hEC_507 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7664 ecItem_507 = true := by
  decide +kernel

@[expose] def ecItem_508 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(80, 5, ⟨9, 6, [15], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (211287631637295892059960353591583329) (0)⟩)]

private theorem hEC_508 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7665 ecItem_508 = true := by
  decide +kernel

@[expose] def ecItem_509 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(128, 5, ⟨25, 7, [31], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (211287631637295892059960353591583329) (0)⟩)]

private theorem hEC_509 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7666 ecItem_509 = true := by
  decide +kernel

@[expose] def ecItem_510 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [5], [4, 6], [3, 5, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(5, 57434132387442158769744450250866688), (9, 4384146390162888299617010523991703552), (10, 3227842243890723323799509921425260544), (11, 3696654102069736973791363789209206784), (13, 3646738971583428316198270014335221760), (15, 3422545191253540574954244313100320768), (16, 3405367226007258203823093339123613696), (17, 4125364626418721085144820989600727040), (18, 3179516285480600591713500358124765184), (21, 3603006462531190342130766120526807040), (23, 3519602821488696246793809773268566016), (24, 3511569796910581814692455713886699520)]⟩, .direct (7192280007374111419724261101863953166) (0)⟩)]

private theorem hEC_510 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7667 ecItem_510 = true := by
  decide +kernel

@[expose] def ecItem_511 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [3], [5, 7], [3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(3, 57378874079576020454615488361660416), (25, 4384399755137399225224575863159259136), (26, 3228095609220634828541361889730363392), (27, 3696907467445851521905802007579459584), (29, 3646992336964205610918731648648347648), (31, 3422798556630553553292048481472479232), (32, 3405620591388030185881261745085874176), (33, 4125614739054600520743552885968601088), (34, 3179643077609842592401039805934206976), (37, 3603256629814441701153811747492069376), (39, 3519551237569464847413722870727049216), (40, 3511518213218064146605216173586907136)]⟩, .direct (7175738424150690512794467808606626483) (0)⟩)]

private theorem hEC_511 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7668 ecItem_511 = true := by
  decide +kernel

@[expose] def ecItem_512 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [4], [3, 8], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(4, 57434132387442158769744450250866688), (41, 4384146390162888299617010523991703552), (42, 3227842243890723323799509921425260544), (43, 3696654102069736973791363789209206784), (45, 3646738971583428316198270014335221760), (47, 3422545191253540574954244313100320768), (48, 3405367226007258203823093339123613696), (49, 4125364626418721085144820989600727040), (50, 3179516285480600591713500358124765184), (53, 3603006462531190342130766120526807040), (55, 3519602821488696246793809773268566016), (56, 3511569796910581814692455713886699520)]⟩, .direct (7192280007374111419724261101863953166) (0)⟩)]

private theorem hEC_512 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7669 ecItem_512 = true := by
  decide +kernel

@[expose] def ecItem_513 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [22], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_513 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7670 ecItem_513 = true := by
  decide +kernel

@[expose] def ecItem_514 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 2, ⟨7, 26, [34], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (397380367274583550720255202718320903) (0)⟩)]

private theorem hEC_514 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7671 ecItem_514 = true := by
  decide +kernel

@[expose] def ecItem_515 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨8, 42, [50], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (397380367274583550720255202718320903) (0)⟩)]

private theorem hEC_515 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7672 ecItem_515 = true := by
  decide +kernel

@[expose] def ecItem_516 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 3, ⟨6, 10, [18], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (397380367274583550720255202718320903) (0)⟩)]

private theorem hEC_516 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7673 ecItem_516 = true := by
  decide +kernel

@[expose] def ecItem_517 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 2, ⟨23, 22, [18], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (32448243480517783213845710060365067103) (0)⟩)]

private theorem hEC_517 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7674 ecItem_517 = true := by
  decide +kernel

@[expose] def ecItem_518 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 2, ⟨39, 38, [34], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (32448243480517783213845710060365067103) (0)⟩)]

private theorem hEC_518 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7675 ecItem_518 = true := by
  decide +kernel

@[expose] def ecItem_519 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(215, 2, ⟨55, 54, [50], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (32448243480517783213845710060365067103) (0)⟩)]

private theorem hEC_519 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7676 ecItem_519 = true := by
  decide +kernel

@[expose] def ecItem_520 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨42, 45, [8], [5], [8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (170277896660352587569410899425335443333) (7475103752973739139103342945586677)⟩)]

private theorem hEC_520 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7677 ecItem_520 = true := by
  decide +kernel

@[expose] def ecItem_521 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨10, 13, [6], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (170277896660352587569410899425335443333) (7475103752973739139103342945586677)⟩)]

private theorem hEC_521 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7678 ecItem_521 = true := by
  decide +kernel

@[expose] def ecItem_522 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 1, ⟨26, 29, [7], [4], [7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (170277896660352587569410899425335443333) (7475103752973739139103342945586677)⟩)]

private theorem hEC_522 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7679 ecItem_522 = true := by
  decide +kernel

@[expose] def ecItem_523 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [30], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(7, 195565112559927554523925611282432), (25, 10295200999391642305063928866013184), (26, 12218022357056771300073311286853632), (27, 9109668913716488893042716275900416), (29, 8891040340506264676386458614890496), (31, 12718065735842761430337811006881792), (32, 11619623168421185776997121518469120), (34, 17079630515973819828582405348786176), (35, 11073188462778082225351851493031936), (37, 11232910099782649060906349856030720), (39, 15730484437823001849097659921465344), (40, 15273903718122045064717715401342976)]⟩, .base⟩)]

private theorem hEC_523 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7680 ecItem_523 = true := by
  decide +kernel

@[expose] def ecItem_524 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [46], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(8, 195565112559927554523925611282432), (41, 10295200999391642305063928866013184), (42, 12218022357056771300073311286853632), (43, 9109668913716488893042716275900416), (45, 8891040340506264676386458614890496), (47, 12718065735842761430337811006881792), (48, 11619623168421185776997121518469120), (50, 17079630515973819828582405348786176), (51, 11073188462778082225351851493031936), (53, 11232910099782649060906349856030720), (55, 15730484437823001849097659921465344), (56, 15273903718122045064717715401342976)]⟩, .base⟩)]

private theorem hEC_524 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7681 ecItem_524 = true := by
  decide +kernel

@[expose] def ecItem_525 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [14], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(6, 195565112559927554523925611282432), (9, 10295200999391642305063928866013184), (10, 12218022357056771300073311286853632), (11, 9109668913716488893042716275900416), (13, 8891040340506264676386458614890496), (15, 12718065735842761430337811006881792), (16, 11619623168421185776997121518469120), (18, 17079630515973819828582405348786176), (19, 11073188462778082225351851493031936), (21, 11232910099782649060906349856030720), (23, 15730484437823001849097659921465344), (24, 15273903718122045064717715401342976)]⟩, .base⟩)]

private theorem hEC_525 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7682 ecItem_525 = true := by
  decide +kernel

@[expose] def ecItem_526 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [27], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_526 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7683 ecItem_526 = true := by
  decide +kernel

@[expose] def ecItem_527 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [43], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_527 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7684 ecItem_527 = true := by
  decide +kernel

@[expose] def ecItem_528 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [13], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 377741050892141821991507927760896), (10, 376344136464524196031372275482624), (11, 333439174924105193987344510746624), (13, 340085037948514760964160136151040), (15, 412541366742554049559675004780544), (16, 386877957411491111878140176105472), (17, 312669643975340225944447443009536), (18, 414645521363730788888861130883072), (19, 344570509636342447410581279342592), (21, 339097817405278510604651029594112), (23, 396562797128130332925485740195840), (24, 386170909533073572958127089778688)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_528 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7685 ecItem_528 = true := by
  decide +kernel

@[expose] def ecItem_529 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [29], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 377741050892141821991507927760896), (26, 376344136464524196031372275482624), (27, 333439174924105193987344510746624), (29, 340085037948514760964160136151040), (31, 412541366742554049559675004780544), (32, 386877957411491111878140176105472), (33, 312669643975340225944447443009536), (34, 414645521363730788888861130883072), (35, 344570509636342447410581279342592), (37, 339097817405278510604651029594112), (39, 396562797128130332925485740195840), (40, 386170909533073572958127089778688)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_529 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7686 ecItem_529 = true := by
  decide +kernel

@[expose] def ecItem_530 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [45], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 377741050892141821991507927760896), (42, 376344136464524196031372275482624), (43, 333439174924105193987344510746624), (45, 340085037948514760964160136151040), (47, 412541366742554049559675004780544), (48, 386877957411491111878140176105472), (49, 312669643975340225944447443009536), (50, 414645521363730788888861130883072), (51, 344570509636342447410581279342592), (53, 339097817405278510604651029594112), (55, 396562797128130332925485740195840), (56, 386170909533073572958127089778688)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_530 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7687 ecItem_530 = true := by
  decide +kernel

@[expose] def ecItem_531 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [31], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 385145840922754884725017352863744), (25, 10591865235082322786527438232879104), (26, 12412504166547370825600291336880128), (27, 9253520966618310778043598572093440), (29, 9053832027945234697126118871269376), (31, 12969974221404751074918186946134016), (32, 11851699091210472174460112572776448), (33, 13650877195732156855871724540919808), (34, 17210599907678770480173599126716416), (35, 11214109240975776001362142393532416), (37, 11353439536264823830207111324762112), (39, 15804414321920272605593726022057984), (40, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_531 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7688 ecItem_531 = true := by
  decide +kernel

@[expose] def ecItem_532 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [47], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 385145840922754884725017352863744), (41, 10591865235082322786527438232879104), (42, 12412504166547370825600291336880128), (43, 9253520966618310778043598572093440), (45, 9053832027945234697126118871269376), (47, 12969974221404751074918186946134016), (48, 11851699091210472174460112572776448), (49, 13650877195732156855871724540919808), (50, 17210599907678770480173599126716416), (51, 11214109240975776001362142393532416), (53, 11353439536264823830207111324762112), (55, 15804414321920272605593726022057984), (56, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_532 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7689 ecItem_532 = true := by
  decide +kernel

@[expose] def ecItem_533 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [19], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 251701630624982318308955583938560), (10, 13069535711321038528351967874383872), (11, 9101128750793929775503933572120576), (13, 9307831927020611593494722536013824), (16, 11058689809139309272062437273632768), (17, 13109891106506884251506587128037376), (18, 15976488784736730683417203245580288), (19, 10884123314073613450327388630024192), (21, 10589790529913861621111645351706624), (23, 16601777015938526127910051037315072), (24, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_533 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7690 ecItem_533 = true := by
  decide +kernel

@[expose] def ecItem_534 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [35], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 251701630624982318308955583938560), (26, 13069535711321038528351967874383872), (27, 9101128750793929775503933572120576), (29, 9307831927020611593494722536013824), (32, 11058689809139309272062437273632768), (33, 13109891106506884251506587128037376), (34, 15976488784736730683417203245580288), (35, 10884123314073613450327388630024192), (37, 10589790529913861621111645351706624), (39, 16601777015938526127910051037315072), (40, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_534 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7691 ecItem_534 = true := by
  decide +kernel

@[expose] def ecItem_535 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [51], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 251701630624982318308955583938560), (42, 13069535711321038528351967874383872), (43, 9101128750793929775503933572120576), (45, 9307831927020611593494722536013824), (48, 11058689809139309272062437273632768), (49, 13109891106506884251506587128037376), (50, 15976488784736730683417203245580288), (51, 10884123314073613450327388630024192), (53, 10589790529913861621111645351706624), (55, 16601777015938526127910051037315072), (56, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_535 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7692 ecItem_535 = true := by
  decide +kernel

@[expose] def ecItem_536 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [21], [4, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(10, 223018931459489797393906619383808), (11, 173056838622863855748932576477184), (13, 192721094069520312492493763510272), (15, 298311346335893634606821957173248), (16, 274861338771620103203089543069696), (17, 52920465473914342895774303518720), (18, 153771511414117740282638170587136), (19, 165170011303927207288312128602112), (21, 146370920622786112968268825231360), (23, 112741912555790642642877058908160), (24, 114114186795209472948068472061952)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_536 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7693 ecItem_536 = true := by
  decide +kernel

@[expose] def ecItem_537 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(106, 4, ⟨18, 6, [20], [3], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (503395318030576430400246016687596575) (0)⟩)]

private theorem hEC_537 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7694 ecItem_537 = true := by
  decide +kernel

@[expose] def ecItem_538 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(155, 4, ⟨34, 7, [36], [4], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (503395318030576430400246016687596575) (0)⟩)]

private theorem hEC_538 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7695 ecItem_538 = true := by
  decide +kernel

@[expose] def ecItem_539 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(202, 4, ⟨50, 8, [52], [5], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (503395318030576430400246016687596575) (0)⟩)]

private theorem hEC_539 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7696 ecItem_539 = true := by
  decide +kernel

@[expose] def ecItem_540 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 3, ⟨47, 41, [48], [5, 42], [46, 47, 48], false, true, false, none, .direct (596352753609438711355196451449522) (0)⟩)]

private theorem hEC_540 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7697 ecItem_540 = true := by
  decide +kernel

@[expose] def ecItem_541 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 3, ⟨15, 9, [16], [3, 10], [14, 15, 16], false, true, false, none, .direct (596352753609438711355196451449522) (0)⟩)]

private theorem hEC_541 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7698 ecItem_541 = true := by
  decide +kernel

@[expose] def ecItem_542 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 3, ⟨31, 25, [32], [4, 26], [30, 31, 32], false, true, false, none, .direct (596352753609438711355196451449522) (0)⟩)]

private theorem hEC_542 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7699 ecItem_542 = true := by
  decide +kernel

@[expose] def ecItem_543 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 395141790488336949929361027366912), (42, 393066692394171809597690109493248), (47, 400416491690899873939156551860224), (48, 382524489665432837765975534206976), (49, 327762035625958753063896568823808), (50, 403387746921373656979167969804288), (51, 335277191518289743978030310621184), (53, 333103074945719045061400728698880), (55, 397066430943247925034168879153152), (56, 381117898331572173543312281567232)]⟩, .base⟩)]

private theorem hEC_543 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7700 ecItem_543 = true := by
  decide +kernel

@[expose] def ecItem_544 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 395141790488336949929361027366912), (10, 393066692394171809597690109493248), (15, 400416491690899873939156551860224), (16, 382524489665432837765975534206976), (17, 327762035625958753063896568823808), (18, 403387746921373656979167969804288), (19, 335277191518289743978030310621184), (21, 333103074945719045061400728698880), (23, 397066430943247925034168879153152), (24, 381117898331572173543312281567232)]⟩, .base⟩)]

private theorem hEC_544 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7701 ecItem_544 = true := by
  decide +kernel

@[expose] def ecItem_545 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30], [3, 5, 7, 27], [4, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 395141790488336949929361027366912), (26, 393066692394171809597690109493248), (31, 400416491690899873939156551860224), (32, 382524489665432837765975534206976), (33, 327762035625958753063896568823808), (34, 403387746921373656979167969804288), (35, 335277191518289743978030310621184), (37, 333103074945719045061400728698880), (39, 397066430943247925034168879153152), (40, 381117898331572173543312281567232)]⟩, .base⟩)]

private theorem hEC_545 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7702 ecItem_545 = true := by
  decide +kernel

@[expose] def ecItem_546 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(133, 4, ⟨26, 25, [29], [4, 7], [26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (10428609979423356216322173266446668) (0)⟩)]

private theorem hEC_546 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7703 ecItem_546 = true := by
  decide +kernel

@[expose] def ecItem_547 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(182, 4, ⟨42, 41, [45], [5, 8], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (10428609979423356216322173266446668) (0)⟩)]

private theorem hEC_547 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7704 ecItem_547 = true := by
  decide +kernel

@[expose] def ecItem_548 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 4, ⟨10, 9, [13], [3, 6], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (10428609979423356216322173266446668) (0)⟩)]

private theorem hEC_548 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7705 ecItem_548 = true := by
  decide +kernel

@[expose] def ecItem_549 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 5, ⟨34, 36, [37], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (11194356232120187841823828713228672) (0)⟩)]

private theorem hEC_549 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7706 ecItem_549 = true := by
  decide +kernel

theorem hEdgeClauseChunk_10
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
    ∀ j, 7657 ≤ j → j < 7707 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7657 + (j - 7657) := by omega
  have hlt : j - 7657 < 50 := by omega
  rw [hsub]
  exact match j - 7657, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7657 ecItem_500 hEC_500 7657 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7658 ecItem_501 hEC_501 7658 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7659 ecItem_502 hEC_502 7659 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7660 ecItem_503 hEC_503 7660 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7661 ecItem_504 hEC_504 7661 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7662 ecItem_505 hEC_505 7662 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7663 ecItem_506 hEC_506 7663 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7664 ecItem_507 hEC_507 7664 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7665 ecItem_508 hEC_508 7665 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7666 ecItem_509 hEC_509 7666 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7667 ecItem_510 hEC_510 7667 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7668 ecItem_511 hEC_511 7668 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7669 ecItem_512 hEC_512 7669 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7670 ecItem_513 hEC_513 7670 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7671 ecItem_514 hEC_514 7671 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7672 ecItem_515 hEC_515 7672 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7673 ecItem_516 hEC_516 7673 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7674 ecItem_517 hEC_517 7674 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7675 ecItem_518 hEC_518 7675 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7676 ecItem_519 hEC_519 7676 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7677 ecItem_520 hEC_520 7677 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7678 ecItem_521 hEC_521 7678 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7679 ecItem_522 hEC_522 7679 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7680 ecItem_523 hEC_523 7680 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7681 ecItem_524 hEC_524 7681 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7682 ecItem_525 hEC_525 7682 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7683 ecItem_526 hEC_526 7683 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7684 ecItem_527 hEC_527 7684 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7685 ecItem_528 hEC_528 7685 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7686 ecItem_529 hEC_529 7686 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7687 ecItem_530 hEC_530 7687 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7688 ecItem_531 hEC_531 7688 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7689 ecItem_532 hEC_532 7689 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7690 ecItem_533 hEC_533 7690 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7691 ecItem_534 hEC_534 7691 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7692 ecItem_535 hEC_535 7692 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7693 ecItem_536 hEC_536 7693 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7694 ecItem_537 hEC_537 7694 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7695 ecItem_538 hEC_538 7695 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7696 ecItem_539 hEC_539 7696 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7697 ecItem_540 hEC_540 7697 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7698 ecItem_541 hEC_541 7698 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7699 ecItem_542 hEC_542 7699 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7700 ecItem_543 hEC_543 7700 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7701 ecItem_544 hEC_544 7701 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7702 ecItem_545 hEC_545 7702 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7703 ecItem_546 hEC_546 7703 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7704 ecItem_547 hEC_547 7704 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7705 ecItem_548 hEC_548 7705 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7706 ecItem_549 hEC_549 7706 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
