module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_500 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [20], [4, 5, 10], [3, 6, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 13, 15, 16, 17, 19, 20, 22], [(6, 2832376090301015991747870720), (9, 5189062067985793735020311918673920), (13, 3128558481705813014254137995427840), (15, 3130619265124968630474828345769984), (16, 7042373121916503708474981239226368), (17, 7001525121954919408219295567577088), (19, 6989283761228437885279671234330624), (20, 3835915101978635479539716315938816), (22, 3834773951336003335556950304751616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_500 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11383 ecItem_500 = true := by
  decide +kernel

@[expose] def ecItem_501 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [48], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 47, 48, 50], [(8, 2674607135707070072839208960), (37, 4862563242238098338961589404696576), (38, 4685573210785995068359687924613120), (40, 4647801603541040118939990263595008), (41, 2958337343698023164765233376919552), (43, 2949121345996545845411430912753664), (44, 6730930401455103057198065758765056), (47, 6802454831512964832139291549237248), (48, 3655644000103658599566919612760064), (50, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_501 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11384 ecItem_501 = true := by
  decide +kernel

@[expose] def ecItem_502 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [39], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 47, 48, 50], [(8, 2674607135707070072839208960), (37, 4862563242238098338961589404696576), (38, 4685573210785995068359687924613120), (40, 4647801603541040118939990263595008), (41, 2958337343698023164765233376919552), (43, 2949121345996545845411430912753664), (44, 6730930401455103057198065758765056), (47, 6802454831512964832139291549237248), (48, 3655644000103658599566919612760064), (50, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_502 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11385 ecItem_502 = true := by
  decide +kernel

@[expose] def ecItem_503 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 1, ⟨7, 23, [35], [4], [7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (1425336800755612832593045147069) (0)⟩)]

private theorem hEC_503 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11386 ecItem_503 = true := by
  decide +kernel

@[expose] def ecItem_504 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [38], [3, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_504 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11387 ecItem_504 = true := by
  decide +kernel

@[expose] def ecItem_505 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 0, ⟨9, 2, [15], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (154742374300562514348178991400) (0)⟩)]

private theorem hEC_505 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11388 ecItem_505 = true := by
  decide +kernel

@[expose] def ecItem_506 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [47], [5, 8], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (289500446156995336784019668) (0)⟩)]

private theorem hEC_506 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11389 ecItem_506 = true := by
  decide +kernel

@[expose] def ecItem_507 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 0, ⟨30, 1, [33], [4, 7], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (289500446156995336784019668) (0)⟩)]

private theorem hEC_507 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11390 ecItem_507 = true := by
  decide +kernel

@[expose] def ecItem_508 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 2, ⟨10, 12, [9], [3, 6], [9, 10, 11, 13, 14, 15], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_508 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11391 ecItem_508 = true := by
  decide +kernel

@[expose] def ecItem_509 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 4, ⟨8, 5, [49], [], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (573498709921330055820123666804) (0)⟩)]

private theorem hEC_509 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11392 ecItem_509 = true := by
  decide +kernel

@[expose] def ecItem_510 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 0, ⟨12, 3, [9], [6, 14], [9, 10, 11, 12, 13, 15], false, true, false, none, .direct (2514422176234339916658256867617447401) (0)⟩)]

private theorem hEC_510 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11393 ecItem_510 = true := by
  decide +kernel

@[expose] def ecItem_511 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [27], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2708960283133169790481334272), (23, 4982703369706666360251063126196224), (24, 4885521862977260732774282480844800), (26, 4849910684555840714648576256376832), (27, 2989913817332030957585233178787840), (29, 2997848510865109672084617176285184), (30, 6691962454965443756649177673629696), (31, 6587478591087690317869754555039744), (33, 6576188508707386006005626653638656), (34, 3650729856326198143228069172740096), (36, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_511 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11394 ecItem_511 = true := by
  decide +kernel

@[expose] def ecItem_512 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 0, ⟨16, 0, [18], [3, 6], [16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (315856612791441167303367538420373) (0)⟩)]

private theorem hEC_512 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11395 ecItem_512 = true := by
  decide +kernel

@[expose] def ecItem_513 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨4, 1, [28], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2836759772546392513415479296), (23, 5195097958181914531526704860495872), (24, 5007625273088177991648505826902016), (26, 4977458541119278497625369965756416), (27, 3133524917667030838967751168491520), (29, 3135032486668726856198294398304256), (30, 7057127547334588151344265343008768), (31, 7022320054544147995397447282065408), (33, 7010021125792656741644812989497344), (34, 3843421805014565975158829074087936), (36, 3842500078733941536598106805633024)]⟩, .base⟩)]

private theorem hEC_513 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11396 ecItem_513 = true := by
  decide +kernel

@[expose] def ecItem_514 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [13], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2833259651070849515968790528), (9, 5190325750538063701804417453916160), (12, 4978200734291770741925969796268032), (13, 3129561782916482898259475263651840), (15, 3131522014592755816507685189189632), (16, 7045281763003543139212541225336832), (17, 7005531093553946128326405444861952), (19, 6993278871124275058008766264901632), (20, 3837403035350043032623528045182976), (22, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_514 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11397 ecItem_514 = true := by
  decide +kernel

@[expose] def ecItem_515 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(86, 0, ⟨13, 3, [9], [6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (20859809749945037148172958339919398560) (65021184395486574381407240836)⟩)]

private theorem hEC_515 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11398 ecItem_515 = true := by
  decide +kernel

@[expose] def ecItem_516 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [9], [4, 5, 21], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20], [(6, 4433089548509610180511531008), (9, 4852802955457284997729202724667392), (10, 4785608320427243795458485926232064), (12, 4748706813771609619236660319354880), (13, 2906816332112985433969288395358208), (15, 2916700103436494192073603268214784), (16, 7282252968619950010735708273115136), (17, 7445638202651069664706062094172160), (19, 7434573715030064749213251643899904), (20, 3573079144665234868396363605868544)]⟩, .base⟩)]

private theorem hEC_516 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11399 ecItem_516 = true := by
  decide +kernel

@[expose] def ecItem_517 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨30, 7, [36], [4], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_517 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11400 ecItem_517 = true := by
  decide +kernel

@[expose] def ecItem_518 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [16], [4, 5, 14], [3, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 20, 22], [(6, 3066036538759832511342182400), (9, 4861780528274279154784557303070720), (10, 4686324634672035466710327159160832), (12, 4648558542102546365371045646434304), (13, 2957890398762805509388506595590144), (15, 2948663745417598233886154834313216), (16, 6729990104543643142063157969682432), (17, 7503598726764470360370364891004928), (20, 3655122251545807122802191166865408), (22, 3658486083017226039038573971243008)]⟩, .base⟩)]

private theorem hEC_518 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11401 ecItem_518 = true := by
  decide +kernel

@[expose] def ecItem_519 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [39], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_519 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11402 ecItem_519 = true := by
  decide +kernel

@[expose] def ecItem_520 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 3, ⟨30, 36, [31], [4, 7], [30, 31, 32, 33, 34, 35], false, true, false, none, .direct (101249457852609091679020104133) (0)⟩)]

private theorem hEC_520 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11403 ecItem_520 = true := by
  decide +kernel

@[expose] def ecItem_521 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [45], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_521 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11404 ecItem_521 = true := by
  decide +kernel

@[expose] def ecItem_522 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [7], [3, 5], [4, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (26430347652056005573167703818255999) (19746290915106335035033145261869026)⟩)]

private theorem hEC_522 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11405 ecItem_522 = true := by
  decide +kernel

@[expose] def ecItem_523 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [10], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_523 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11406 ecItem_523 = true := by
  decide +kernel

@[expose] def ecItem_524 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [30], [3, 5], [4, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 1248586409281363758918139904), (24, 5598575654961342805159118330920960), (26, 5562070911101163068317956202037248), (27, 3116134685264998522193907596394496), (29, 3119195548493085135297347850338304), (30, 7007930737259068647063736423546880), (31, 6956183049535228689509728988954624), (33, 6944059396890576763019532557090816), (34, 3818114632494728037101804854444032), (36, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_524 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11407 ecItem_524 = true := by
  decide +kernel

@[expose] def ecItem_525 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(167, 6, ⟨37, 8, [43], [5], [37, 38, 39, 40, 41, 42, 43], false, true, false, none, .direct (1145303227540562394537216861826) (0)⟩)]

private theorem hEC_525 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11408 ecItem_525 = true := by
  decide +kernel

@[expose] def ecItem_526 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [25], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_526 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11409 ecItem_526 = true := by
  decide +kernel

@[expose] def ecItem_527 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [41], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_527 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11410 ecItem_527 = true := by
  decide +kernel

@[expose] def ecItem_528 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [16], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_528 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11411 ecItem_528 = true := by
  decide +kernel

@[expose] def ecItem_529 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [48], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_529 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11412 ecItem_529 = true := by
  decide +kernel

@[expose] def ecItem_530 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [38], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_530 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11413 ecItem_530 = true := by
  decide +kernel

@[expose] def ecItem_531 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [40], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_531 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11414 ecItem_531 = true := by
  decide +kernel

@[expose] def ecItem_532 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(149, 2, ⟨30, 35, [34], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36], false, true, false, some ⟨[7, 32, 33, 36], [(7, 1687446924952973004425396224), (32, 6616056884887864158181566716051456), (33, 6628162759026602550626058476978176), (36, 3566118785442050855318349322125312)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_532 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11415 ecItem_532 = true := by
  decide +kernel

@[expose] def ecItem_533 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [18], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_533 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11416 ecItem_533 = true := by
  decide +kernel

@[expose] def ecItem_534 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 5, ⟨30, 33, [32], [4, 7], [30, 31, 32, 34, 35, 36], false, true, false, none, .direct (32476114553887595979854929724645990) (0)⟩)]

private theorem hEC_534 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11417 ecItem_534 = true := by
  decide +kernel

@[expose] def ecItem_535 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 2, ⟨23, 26, [27], [4, 7], [23, 24, 25, 27, 28, 29], false, true, false, none, .direct (31416408550604815487606433636848036474) (0)⟩)]

private theorem hEC_535 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11418 ecItem_535 = true := by
  decide +kernel

@[expose] def ecItem_536 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [35], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_536 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11419 ecItem_536 = true := by
  decide +kernel

@[expose] def ecItem_537 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [49], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_537 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11420 ecItem_537 = true := by
  decide +kernel

@[expose] def ecItem_538 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [9, 14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 20, 22], [(9, 2393008259423834007282909184), (10, 2551454876529110726687588352), (12, 2546975840734073118485643264), (13, 3113739232454625397242331136), (15, 3117508546202374314546692096), (16, 2842610508212059466203398144), (17, 3374683417584733011572686848), (20, 2859890884212644333192478720), (22, 2861014043036790004415201280)]⟩, .base⟩)]

private theorem hEC_538 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11421 ecItem_538 = true := by
  decide +kernel

@[expose] def ecItem_539 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [29], [3, 5, 7, 30], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, none, .base⟩)]

private theorem hEC_539 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11422 ecItem_539 = true := by
  decide +kernel

@[expose] def ecItem_540 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 3, ⟨24, 25, [23], [4, 7], [23, 24, 26, 27, 28, 29], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_540 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11423 ecItem_540 = true := by
  decide +kernel

@[expose] def ecItem_541 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [21], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 20, 22], [(6, 2674192429025636135055917056), (9, 4861780094533163397808592594665472), (10, 4686324197323856632158499706503168), (12, 4648558103198833731127861881864192), (13, 2957889887906234838381891237707776), (15, 2948663233526941136517034038788096), (16, 6729989747751672219156801627619328), (20, 3655121768103940096836825388154880), (22, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_541 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11424 ecItem_541 = true := by
  decide +kernel

@[expose] def ecItem_542 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [37], [3, 4], [5, 8, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2833259651070849515968790528), (37, 5190325750538063701804417453916160), (40, 4978200734291770741925969796268032), (41, 3129561782916482898259475263651840), (43, 3131522014592755816507685189189632), (44, 7045281763003543139212541225336832), (45, 7005531093553946128326405444861952), (47, 6993278871124275058008766264901632), (48, 3837403035350043032623528045182976), (50, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_542 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11425 ecItem_542 = true := by
  decide +kernel

@[expose] def ecItem_543 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 6, ⟨9, 6, [11], [3], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (13506243219224489654541746788369694) (0)⟩)]

private theorem hEC_543 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11426 ecItem_543 = true := by
  decide +kernel

@[expose] def ecItem_544 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [13], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 17, 19, 20, 22], [(6, 1709593161692909819362541568), (9, 4830783593467082881513794790490112), (10, 4768128106026230283745186195439616), (12, 4731051807532710093965662210752512), (13, 2902036708395062766413461585920000), (15, 2903002770285855674425173648343040), (17, 7458783231801947929190936581505024), (19, 7447650014255023919232212004765696), (20, 3589683907876772862654462612733952), (22, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_544 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11427 ecItem_544 = true := by
  decide +kernel

@[expose] def ecItem_545 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [42], [3, 4], [5, 8, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2833259651070849515968790528), (37, 5190325750538063701804417453916160), (40, 4978200734291770741925969796268032), (41, 3129561782916482898259475263651840), (43, 3131522014592755816507685189189632), (44, 7045281763003543139212541225336832), (45, 7005531093553946128326405444861952), (47, 6993278871124275058008766264901632), (48, 3837403035350043032623528045182976), (50, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_545 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11428 ecItem_545 = true := by
  decide +kernel

@[expose] def ecItem_546 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [38], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_546 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11429 ecItem_546 = true := by
  decide +kernel

@[expose] def ecItem_547 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [38], [3, 4, 8, 45], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_547 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11430 ecItem_547 = true := by
  decide +kernel

@[expose] def ecItem_548 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [14], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2688257432288601008351739904), (9, 4888803330835131647282052654432256), (10, 4659398266207606211057811137232896), (12, 4621442320231446891085864693137408), (13, 2973310260641550056568852062404608), (15, 2964459488873542764602050434039808), (16, 6762351441865592518530356847050752), (17, 6842122021194721348233867802181632), (19, 6829747361799097302210380828770304), (20, 3673097126706487711633145056985088), (22, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_548 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11431 ecItem_548 = true := by
  decide +kernel

@[expose] def ecItem_549 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [13], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2688257432288601008351739904), (9, 4888803330835131647282052654432256), (10, 4659398266207606211057811137232896), (12, 4621442320231446891085864693137408), (13, 2973310260641550056568852062404608), (15, 2964459488873542764602050434039808), (16, 6762351441865592518530356847050752), (17, 6842122021194721348233867802181632), (19, 6829747361799097302210380828770304), (20, 3673097126706487711633145056985088), (22, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_549 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11432 ecItem_549 = true := by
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
    ∀ j, 11383 ≤ j → j < 11433 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11383 + (j - 11383) := by omega
  have hlt : j - 11383 < 50 := by omega
  rw [hsub]
  exact match j - 11383, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11383 ecItem_500 hEC_500 11383 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11384 ecItem_501 hEC_501 11384 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11385 ecItem_502 hEC_502 11385 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11386 ecItem_503 hEC_503 11386 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11387 ecItem_504 hEC_504 11387 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11388 ecItem_505 hEC_505 11388 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11389 ecItem_506 hEC_506 11389 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11390 ecItem_507 hEC_507 11390 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11391 ecItem_508 hEC_508 11391 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11392 ecItem_509 hEC_509 11392 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11393 ecItem_510 hEC_510 11393 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11394 ecItem_511 hEC_511 11394 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11395 ecItem_512 hEC_512 11395 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11396 ecItem_513 hEC_513 11396 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11397 ecItem_514 hEC_514 11397 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11398 ecItem_515 hEC_515 11398 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11399 ecItem_516 hEC_516 11399 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11400 ecItem_517 hEC_517 11400 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11401 ecItem_518 hEC_518 11401 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11402 ecItem_519 hEC_519 11402 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11403 ecItem_520 hEC_520 11403 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11404 ecItem_521 hEC_521 11404 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11405 ecItem_522 hEC_522 11405 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11406 ecItem_523 hEC_523 11406 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11407 ecItem_524 hEC_524 11407 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11408 ecItem_525 hEC_525 11408 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11409 ecItem_526 hEC_526 11409 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11410 ecItem_527 hEC_527 11410 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11411 ecItem_528 hEC_528 11411 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11412 ecItem_529 hEC_529 11412 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11413 ecItem_530 hEC_530 11413 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11414 ecItem_531 hEC_531 11414 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11415 ecItem_532 hEC_532 11415 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11416 ecItem_533 hEC_533 11416 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11417 ecItem_534 hEC_534 11417 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11418 ecItem_535 hEC_535 11418 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11419 ecItem_536 hEC_536 11419 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11420 ecItem_537 hEC_537 11420 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11421 ecItem_538 hEC_538 11421 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11422 ecItem_539 hEC_539 11422 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11423 ecItem_540 hEC_540 11423 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11424 ecItem_541 hEC_541 11424 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11425 ecItem_542 hEC_542 11425 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11426 ecItem_543 hEC_543 11426 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11427 ecItem_544 hEC_544 11427 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11428 ecItem_545 hEC_545 11428 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11429 ecItem_546 hEC_546 11429 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11430 ecItem_547 hEC_547 11430 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11431 ecItem_548 hEC_548 11431 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11432 ecItem_549 hEC_549 11432 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
