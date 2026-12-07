module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_400 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [44], [3, 4], [5, 8, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2833259651070849515968790528), (37, 5190325750538063701804417453916160), (40, 4978200734291770741925969796268032), (41, 3129561782916482898259475263651840), (43, 3131522014592755816507685189189632), (44, 7045281763003543139212541225336832), (45, 7005531093553946128326405444861952), (47, 6993278871124275058008766264901632), (48, 3837403035350043032623528045182976), (50, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_400 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11283 ecItem_400 = true := by
  decide +kernel

@[expose] def ecItem_401 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(175, 2, ⟨38, 40, [37], [5, 8], [37, 38, 39, 41, 42, 43], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_401 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11284 ecItem_401 = true := by
  decide +kernel

@[expose] def ecItem_402 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 0, ⟨40, 5, [37], [8, 42], [37, 38, 39, 40, 41, 43], false, true, false, none, .direct (2514422176234339916658256867617447401) (0)⟩)]

private theorem hEC_402 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11285 ecItem_402 = true := by
  decide +kernel

@[expose] def ecItem_403 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(71, 1, ⟨9, 11, [14], [3, 6], [9, 10, 12, 13, 14, 15], false, true, false, none, .direct (44442574654538176866453358190724826415) (387195267277177957857811463)⟩)]

private theorem hEC_403 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11286 ecItem_403 = true := by
  decide +kernel

@[expose] def ecItem_404 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 20, 22], [(6, 5033452400574564211116474368), (9, 4861782453879553574129754041221120), (10, 4686326556670264102302230255763456), (12, 4648560462545240624810840127700992), (13, 2957892247252705719208375163551744), (15, 2948665592873412017343517964632064), (16, 6729992107098019160921540317413376), (17, 7503600761182758273817655598120960), (20, 3655124127450381001704189535977472), (22, 3658487959060352836217452479119360)]⟩, .direct (35412660802818664943035601666142026) (35430205262272665450148010323436446)⟩)]

private theorem hEC_404 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11287 ecItem_404 = true := by
  decide +kernel

@[expose] def ecItem_405 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(135, 2, ⟨26, 25, [23], [4, 7], [23, 24, 26, 27, 28, 29], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_405 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11288 ecItem_405 = true := by
  decide +kernel

@[expose] def ecItem_406 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [28], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_406 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11289 ecItem_406 = true := by
  decide +kernel

@[expose] def ecItem_407 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(167, 6, ⟨37, 8, [42], [5], [37, 38, 39, 40, 41, 42, 43], false, true, false, none, .direct (4957652085967076234500884389601557019) (21757428388138502418060781107)⟩)]

private theorem hEC_407 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11290 ecItem_407 = true := by
  decide +kernel

@[expose] def ecItem_408 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [28], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2688257432288601008351739904), (23, 4888803330835131647282052654432256), (24, 4659398266207606211057811137232896), (26, 4621442320231446891085864693137408), (27, 2973310260641550056568852062404608), (29, 2964459488873542764602050434039808), (30, 6762351441865592518530356847050752), (31, 6842122021194721348233867802181632), (33, 6829747361799097302210380828770304), (34, 3673097126706487711633145056985088), (36, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_408 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11291 ecItem_408 = true := by
  decide +kernel

@[expose] def ecItem_409 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 3, ⟨5, 2, [49], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2836759772546392513415479296), (37, 5195097958181914531526704860495872), (38, 5007625273088177991648505826902016), (40, 4977458541119278497625369965756416), (41, 3133524917667030838967751168491520), (43, 3135032486668726856198294398304256), (44, 7057127547334588151344265343008768), (45, 7022320054544147995397447282065408), (47, 7010021125792656741644812989497344), (48, 3843421805014565975158829074087936), (50, 3842500078733941536598106805633024)]⟩, .base⟩)]

private theorem hEC_409 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11292 ecItem_409 = true := by
  decide +kernel

@[expose] def ecItem_410 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 0, ⟨16, 0, [20], [3, 6], [16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (40485362149289754492574638552271690) (0)⟩)]

private theorem hEC_410 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11293 ecItem_410 = true := by
  decide +kernel

@[expose] def ecItem_411 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨9, 12, [11], [3, 6], [9, 10, 11, 13, 14, 15], false, true, false, none, .direct (265640862941429438336594341683526074) (0)⟩)]

private theorem hEC_411 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11294 ecItem_411 = true := by
  decide +kernel

@[expose] def ecItem_412 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [18], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_412 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11295 ecItem_412 = true := by
  decide +kernel

@[expose] def ecItem_413 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 0, ⟨6, 0, [14], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (53398659040088555292441628198) (0)⟩)]

private theorem hEC_413 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11296 ecItem_413 = true := by
  decide +kernel

@[expose] def ecItem_414 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [42], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 47, 48, 50], [(8, 2674607135707070072839208960), (37, 4862563242238098338961589404696576), (38, 4685573210785995068359687924613120), (40, 4647801603541040118939990263595008), (41, 2958337343698023164765233376919552), (43, 2949121345996545845411430912753664), (44, 6730930401455103057198065758765056), (47, 6802454831512964832139291549237248), (48, 3655644000103658599566919612760064), (50, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_414 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11297 ecItem_414 = true := by
  decide +kernel

@[expose] def ecItem_415 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [30], [3, 5], [4, 7, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2833259651070849515968790528), (23, 5190325750538063701804417453916160), (26, 4978200734291770741925969796268032), (27, 3129561782916482898259475263651840), (29, 3131522014592755816507685189189632), (30, 7045281763003543139212541225336832), (31, 7005531093553946128326405444861952), (33, 6993278871124275058008766264901632), (34, 3837403035350043032623528045182976), (36, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_415 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11298 ecItem_415 = true := by
  decide +kernel

@[expose] def ecItem_416 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 3, ⟨7, 27, [35], [4], [7, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (2361995409559601097172117681243) (0)⟩)]

private theorem hEC_416 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11299 ecItem_416 = true := by
  decide +kernel

@[expose] def ecItem_417 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 5, ⟨30, 33, [34], [4, 7], [30, 31, 32, 34, 35, 36], false, true, false, none, .direct (2333311641531691306034318506115209099) (0)⟩)]

private theorem hEC_417 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11300 ecItem_417 = true := by
  decide +kernel

@[expose] def ecItem_418 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 3, ⟨10, 11, [9], [3, 6], [9, 10, 12, 13, 14, 15], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_418 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11301 ecItem_418 = true := by
  decide +kernel

@[expose] def ecItem_419 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [17], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_419 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11302 ecItem_419 = true := by
  decide +kernel

@[expose] def ecItem_420 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [41], [3], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2688257432288601008351739904), (37, 4888803330835131647282052654432256), (38, 4659398266207606211057811137232896), (40, 4621442320231446891085864693137408), (41, 2973310260641550056568852062404608), (43, 2964459488873542764602050434039808), (44, 6762351441865592518530356847050752), (45, 6842122021194721348233867802181632), (47, 6829747361799097302210380828770304), (48, 3673097126706487711633145056985088), (50, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_420 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11303 ecItem_420 = true := by
  decide +kernel

@[expose] def ecItem_421 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [17], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_421 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11304 ecItem_421 = true := by
  decide +kernel

@[expose] def ecItem_422 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 6, ⟨9, 6, [14], [3], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (4957652085967076234500884389601557019) (21757428388138502418060781107)⟩)]

private theorem hEC_422 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11305 ecItem_422 = true := by
  decide +kernel

@[expose] def ecItem_423 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [21], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_423 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11306 ecItem_423 = true := by
  decide +kernel

@[expose] def ecItem_424 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [26], [3, 5, 7, 23], [4, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_424 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11307 ecItem_424 = true := by
  decide +kernel

@[expose] def ecItem_425 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [30], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_425 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11308 ecItem_425 = true := by
  decide +kernel

@[expose] def ecItem_426 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(208, 2, ⟨47, 46, [44], [5, 8], [44, 45, 47, 48, 49, 50], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_426 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11309 ecItem_426 = true := by
  decide +kernel

@[expose] def ecItem_427 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(170, 5, ⟨37, 42, [43], [5, 8], [37, 38, 39, 40, 41, 43], false, true, false, none, .direct (3255094876147380874594622253895) (0)⟩)]

private theorem hEC_427 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11310 ecItem_427 = true := by
  decide +kernel

@[expose] def ecItem_428 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨30, 7, [31], [4], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (54967917057947785002790015382) (0)⟩)]

private theorem hEC_428 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11311 ecItem_428 = true := by
  decide +kernel

@[expose] def ecItem_429 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [48], [3], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2688257432288601008351739904), (37, 4888803330835131647282052654432256), (38, 4659398266207606211057811137232896), (40, 4621442320231446891085864693137408), (41, 2973310260641550056568852062404608), (43, 2964459488873542764602050434039808), (44, 6762351441865592518530356847050752), (45, 6842122021194721348233867802181632), (47, 6829747361799097302210380828770304), (48, 3673097126706487711633145056985088), (50, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_429 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11312 ecItem_429 = true := by
  decide +kernel

@[expose] def ecItem_430 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [13], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_430 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11313 ecItem_430 = true := by
  decide +kernel

@[expose] def ecItem_431 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [30], [3, 5, 31], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 34, 36], [(7, 2674192429025636135055917056), (23, 4861780094533163397808592594665472), (24, 4686324197323856632158499706503168), (26, 4648558103198833731127861881864192), (27, 2957889887906234838381891237707776), (29, 2948663233526941136517034038788096), (30, 6729989747751672219156801627619328), (34, 3655121768103940096836825388154880), (36, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_431 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11314 ecItem_431 = true := by
  decide +kernel

@[expose] def ecItem_432 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 5, ⟨23, 28, [25], [4, 7], [23, 24, 25, 26, 27, 29], false, true, false, none, .direct (38168968172545574409271534986305426) (0)⟩)]

private theorem hEC_432 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11315 ecItem_432 = true := by
  decide +kernel

@[expose] def ecItem_433 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [49], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_433 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11316 ecItem_433 = true := by
  decide +kernel

@[expose] def ecItem_434 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [30], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2688257432288601008351739904), (23, 4888803330835131647282052654432256), (24, 4659398266207606211057811137232896), (26, 4621442320231446891085864693137408), (27, 2973310260641550056568852062404608), (29, 2964459488873542764602050434039808), (30, 6762351441865592518530356847050752), (31, 6842122021194721348233867802181632), (33, 6829747361799097302210380828770304), (34, 3673097126706487711633145056985088), (36, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_434 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11317 ecItem_434 = true := by
  decide +kernel

@[expose] def ecItem_435 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 5, ⟨23, 28, [24], [4, 7], [23, 24, 25, 26, 27, 29], false, true, false, none, .direct (580801757479471226665175948634535) (0)⟩)]

private theorem hEC_435 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11318 ecItem_435 = true := by
  decide +kernel

@[expose] def ecItem_436 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [35], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2688257432288601008351739904), (23, 4888803330835131647282052654432256), (24, 4659398266207606211057811137232896), (26, 4621442320231446891085864693137408), (27, 2973310260641550056568852062404608), (29, 2964459488873542764602050434039808), (30, 6762351441865592518530356847050752), (31, 6842122021194721348233867802181632), (33, 6829747361799097302210380828770304), (34, 3673097126706487711633145056985088), (36, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_436 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11319 ecItem_436 = true := by
  decide +kernel

@[expose] def ecItem_437 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [49], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 47, 48, 50], [(8, 2674607135707070072839208960), (37, 4862563242238098338961589404696576), (38, 4685573210785995068359687924613120), (40, 4647801603541040118939990263595008), (41, 2958337343698023164765233376919552), (43, 2949121345996545845411430912753664), (44, 6730930401455103057198065758765056), (47, 6802454831512964832139291549237248), (48, 3655644000103658599566919612760064), (50, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_437 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11320 ecItem_437 = true := by
  decide +kernel

@[expose] def ecItem_438 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [27], [3, 5, 31], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 34, 36], [(7, 2674192429025636135055917056), (23, 4861780094533163397808592594665472), (24, 4686324197323856632158499706503168), (26, 4648558103198833731127861881864192), (27, 2957889887906234838381891237707776), (29, 2948663233526941136517034038788096), (30, 6729989747751672219156801627619328), (34, 3655121768103940096836825388154880), (36, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_438 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11321 ecItem_438 = true := by
  decide +kernel

@[expose] def ecItem_439 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [27], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 33, 34, 36], [(7, 2674607135707070072839208960), (23, 4862563242238098338961589404696576), (24, 4685573210785995068359687924613120), (26, 4647801603541040118939990263595008), (27, 2958337343698023164765233376919552), (29, 2949121345996545845411430912753664), (30, 6730930401455103057198065758765056), (33, 6802454831512964832139291549237248), (34, 3655644000103658599566919612760064), (36, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_439 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11322 ecItem_439 = true := by
  decide +kernel

@[expose] def ecItem_440 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [27], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_440 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11323 ecItem_440 = true := by
  decide +kernel

@[expose] def ecItem_441 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [27], [3, 5, 30], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34], [(7, 1716713280969510100240695296), (23, 4852800883813577647539726810349568), (24, 4785606202003134770988000028393472), (26, 4748704692801332250838687824216064), (27, 2906813991459083973603875694313472), (29, 2916697761384482293020366961901568), (31, 7445636478684037791792269459718144), (33, 7434571991456535362115317343977472), (34, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_441 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11324 ecItem_441 = true := by
  decide +kernel

@[expose] def ecItem_442 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [24], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_442 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11325 ecItem_442 = true := by
  decide +kernel

@[expose] def ecItem_443 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 3, ⟨45, 5, [44], [8, 49, 50], [44, 45, 46, 47], false, true, false, none, .direct (602782002665251232707199637892182139) (4907377850861632403640134548)⟩)]

private theorem hEC_443 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11326 ecItem_443 = true := by
  decide +kernel

@[expose] def ecItem_444 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [29], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_444 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11327 ecItem_444 = true := by
  decide +kernel

@[expose] def ecItem_445 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 6, ⟨44, 46, [47], [5, 8], [44, 45, 47, 48, 49, 50], false, true, false, none, .direct (29852047047077768146838461070) (0)⟩)]

private theorem hEC_445 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11328 ecItem_445 = true := by
  decide +kernel

@[expose] def ecItem_446 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 3, ⟨45, 5, [44], [8, 48, 49], [44, 45, 46, 47, 50], false, true, false, none, .direct (602781998557379681073406042798767684) (4907377817743055816737314667)⟩)]

private theorem hEC_446 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11329 ecItem_446 = true := by
  decide +kernel

@[expose] def ecItem_447 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨7, 30, [28], [4], [7, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36], false, true, false, none, .direct (3102925838709356551169795297408) (0)⟩)]

private theorem hEC_447 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11330 ecItem_447 = true := by
  decide +kernel

@[expose] def ecItem_448 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [44], [3, 4, 42], [5, 8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 48, 50], [(8, 3066036538759832511342182400), (37, 4861780528274279154784557303070720), (38, 4686324634672035466710327159160832), (40, 4648558542102546365371045646434304), (41, 2957890398762805509388506595590144), (43, 2948663745417598233886154834313216), (44, 6729990104543643142063157969682432), (45, 7503598726764470360370364891004928), (48, 3655122251545807122802191166865408), (50, 3658486083017226039038573971243008)]⟩, .base⟩)]

private theorem hEC_448 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11331 ecItem_448 = true := by
  decide +kernel

@[expose] def ecItem_449 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [44], [3, 4, 42], [5, 8, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 41, 43, 44, 45, 47, 48, 50], [(8, 3216228530160741034873585664), (37, 5189062496134747897170601669820416), (38, 5533717737978113921050080501039104), (41, 3128558992372576488575071225380864), (43, 3130619776889926731421930739466240), (44, 7042373473738522867083390406885376), (45, 7001525475461454883386199749165056), (47, 6989284115239060618219808691847168), (48, 3835915585868834479315528250818560), (50, 3834774435273296296492190421483520)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_449 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11332 ecItem_449 = true := by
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
    ∀ j, 11283 ≤ j → j < 11333 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11283 + (j - 11283) := by omega
  have hlt : j - 11283 < 50 := by omega
  rw [hsub]
  exact match j - 11283, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11283 ecItem_400 hEC_400 11283 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11284 ecItem_401 hEC_401 11284 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11285 ecItem_402 hEC_402 11285 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11286 ecItem_403 hEC_403 11286 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11287 ecItem_404 hEC_404 11287 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11288 ecItem_405 hEC_405 11288 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11289 ecItem_406 hEC_406 11289 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11290 ecItem_407 hEC_407 11290 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11291 ecItem_408 hEC_408 11291 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11292 ecItem_409 hEC_409 11292 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11293 ecItem_410 hEC_410 11293 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11294 ecItem_411 hEC_411 11294 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11295 ecItem_412 hEC_412 11295 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11296 ecItem_413 hEC_413 11296 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11297 ecItem_414 hEC_414 11297 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11298 ecItem_415 hEC_415 11298 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11299 ecItem_416 hEC_416 11299 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11300 ecItem_417 hEC_417 11300 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11301 ecItem_418 hEC_418 11301 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11302 ecItem_419 hEC_419 11302 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11303 ecItem_420 hEC_420 11303 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11304 ecItem_421 hEC_421 11304 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11305 ecItem_422 hEC_422 11305 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11306 ecItem_423 hEC_423 11306 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11307 ecItem_424 hEC_424 11307 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11308 ecItem_425 hEC_425 11308 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11309 ecItem_426 hEC_426 11309 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11310 ecItem_427 hEC_427 11310 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11311 ecItem_428 hEC_428 11311 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11312 ecItem_429 hEC_429 11312 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11313 ecItem_430 hEC_430 11313 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11314 ecItem_431 hEC_431 11314 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11315 ecItem_432 hEC_432 11315 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11316 ecItem_433 hEC_433 11316 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11317 ecItem_434 hEC_434 11317 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11318 ecItem_435 hEC_435 11318 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11319 ecItem_436 hEC_436 11319 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11320 ecItem_437 hEC_437 11320 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11321 ecItem_438 hEC_438 11321 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11322 ecItem_439 hEC_439 11322 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11323 ecItem_440 hEC_440 11323 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11324 ecItem_441 hEC_441 11324 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11325 ecItem_442 hEC_442 11325 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11326 ecItem_443 hEC_443 11326 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11327 ecItem_444 hEC_444 11327 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11328 ecItem_445 hEC_445 11328 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11329 ecItem_446 hEC_446 11329 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11330 ecItem_447 hEC_447 11330 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11331 ecItem_448 hEC_448 11331 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11332 ecItem_449 hEC_449 11332 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
