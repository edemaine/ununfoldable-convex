module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_600 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [17], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_600 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11483 ecItem_600 = true := by
  decide +kernel

@[expose] def ecItem_601 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 6, ⟨23, 7, [29], [4], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (1145303227540562394537216861826) (0)⟩)]

private theorem hEC_601 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11484 ecItem_601 = true := by
  decide +kernel

@[expose] def ecItem_602 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [31], [5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_602 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11485 ecItem_602 = true := by
  decide +kernel

@[expose] def ecItem_603 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [4], [], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[4, 6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(4, 169026690585266226071762075297775616), (6, 138093081772392481072247558097676009472), (9, 84758323098379475076305657623916576768), (10, 88110018086058898634996965038463385600), (12, 88304417260490620266749987296007684096), (13, 105657461014222720476965884668535635968), (15, 105754028059013174144840697271677878272), (16, 64316841626996364484305931023130034176), (17, 65092881249565044638432605883609382912), (19, 65205363317094098820652339035237253120), (20, 98022381388989284707802708779837947904), (22, 97987327802280235642897411796478459904)]⟩, .direct (82617858926008997672593848710496060573) (130715873431624200054274724541694587)⟩)]

private theorem hEC_603 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11486 ecItem_603 = true := by
  decide +kernel

@[expose] def ecItem_604 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [50], [3, 4, 8], [5, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 40, 41, 43, 44, 45, 47, 48, 50], [(37, 413289062656174178799976448), (40, 542631776119344608416104448), (41, 1194140131014217143538417664), (43, 1192739978695508875731271680), (44, 860922436825084633366396928), (45, 886946722570854711993303040), (47, 881852540456439827904069632), (48, 911151219525807598320222208), (50, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_604 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11487 ecItem_604 = true := by
  decide +kernel

@[expose] def ecItem_605 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [50], [3, 4, 8, 38], [5, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 41, 43, 44, 45, 47, 48, 50], [(37, 413035470494256798418075648), (41, 1193783379247775976020508672), (43, 1192337057216139178325049344), (44, 860271264258869687012556800), (45, 885857862963200148360921088), (47, 880761288104938727467384832), (48, 910979923182841356871532544), (50, 911329190223414022771834880)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_605 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11488 ecItem_605 = true := by
  decide +kernel

@[expose] def ecItem_606 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [39], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2708960283133169790481334272), (37, 4982703369706666360251063126196224), (38, 4885521862977260732774282480844800), (40, 4849910684555840714648576256376832), (41, 2989913817332030957585233178787840), (43, 2997848510865109672084617176285184), (44, 6691962454965443756649177673629696), (45, 6587478591087690317869754555039744), (47, 6576188508707386006005626653638656), (48, 3650729856326198143228069172740096), (50, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_606 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11489 ecItem_606 = true := by
  decide +kernel

@[expose] def ecItem_607 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [43], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_607 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11490 ecItem_607 = true := by
  decide +kernel

@[expose] def ecItem_608 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [29], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_608 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11491 ecItem_608 = true := by
  decide +kernel

@[expose] def ecItem_609 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 5, ⟨9, 14, [15], [3, 6], [9, 10, 11, 12, 13, 15], false, true, false, none, .direct (3255094876147380874594622253895) (0)⟩)]

private theorem hEC_609 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11492 ecItem_609 = true := by
  decide +kernel

@[expose] def ecItem_610 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_610 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11493 ecItem_610 = true := by
  decide +kernel

@[expose] def ecItem_611 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 6, ⟨16, 18, [19], [3, 6], [16, 17, 19, 20, 21, 22], false, true, false, none, .direct (29852047047077768146838461070) (0)⟩)]

private theorem hEC_611 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11494 ecItem_611 = true := by
  decide +kernel

@[expose] def ecItem_612 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [41, 42, 44], [3, 4, 8, 37, 48, 49], [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47], false, true, false, some ⟨[38, 40, 41, 43, 44, 45, 47], [(38, 1618527507353451183795601408), (40, 1618283993977987843261202432), (41, 1718652680934476177599365120), (43, 1719703300735325018706149376), (44, 1376528475040854879424741376), (45, 1427747111103720373656485888), (47, 1426516441685989999375286272)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_612 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11495 ecItem_612 = true := by
  decide +kernel

@[expose] def ecItem_613 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 1, ⟨23, 25, [24], [4, 7], [23, 24, 26, 27, 28, 29], false, true, false, none, .direct (5303362089866801108372152875580244) (0)⟩)]

private theorem hEC_613 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11496 ecItem_613 = true := by
  decide +kernel

@[expose] def ecItem_614 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(149, 2, ⟨30, 35, [36], [4, 7], [30, 31, 32, 33, 34, 36], false, true, false, none, .direct (22021155092751586543055759509) (0)⟩)]

private theorem hEC_614 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11497 ecItem_614 = true := by
  decide +kernel

@[expose] def ecItem_615 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 3, ⟨6, 14, [16], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (54210906261854409362666231163529) (0)⟩)]

private theorem hEC_615 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11498 ecItem_615 = true := by
  decide +kernel

@[expose] def ecItem_616 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [30], [3, 5, 28], [4, 7, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 27, 29, 30, 31, 33, 34, 36], [(7, 3216228530160741034873585664), (23, 5189062496134747897170601669820416), (24, 5533717737978113921050080501039104), (27, 3128558992372576488575071225380864), (29, 3130619776889926731421930739466240), (30, 7042373473738522867083390406885376), (31, 7001525475461454883386199749165056), (33, 6989284115239060618219808691847168), (34, 3835915585868834479315528250818560), (36, 3834774435273296296492190421483520)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_616 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11499 ecItem_616 = true := by
  decide +kernel

@[expose] def ecItem_617 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 3, ⟨6, 14, [13], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (3788321038864785451073253193457) (0)⟩)]

private theorem hEC_617 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11500 ecItem_617 = true := by
  decide +kernel

@[expose] def ecItem_618 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [24], [3, 5, 7], [4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_618 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11501 ecItem_618 = true := by
  decide +kernel

@[expose] def ecItem_619 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [31], [3, 5, 7], [4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_619 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11502 ecItem_619 = true := by
  decide +kernel

@[expose] def ecItem_620 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [14], [4, 5, 10], [3, 6, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 13, 15, 16, 17, 19, 20, 22], [(6, 2832376090301015991747870720), (9, 5189062067985793735020311918673920), (13, 3128558481705813014254137995427840), (15, 3130619265124968630474828345769984), (16, 7042373121916503708474981239226368), (17, 7001525121954919408219295567577088), (19, 6989283761228437885279671234330624), (20, 3835915101978635479539716315938816), (22, 3834773951336003335556950304751616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_620 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11503 ecItem_620 = true := by
  decide +kernel

@[expose] def ecItem_621 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [34], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2708960283133169790481334272), (23, 4982703369706666360251063126196224), (24, 4885521862977260732774282480844800), (26, 4849910684555840714648576256376832), (27, 2989913817332030957585233178787840), (29, 2997848510865109672084617176285184), (30, 6691962454965443756649177673629696), (31, 6587478591087690317869754555039744), (33, 6576188508707386006005626653638656), (34, 3650729856326198143228069172740096), (36, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_621 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11504 ecItem_621 = true := by
  decide +kernel

@[expose] def ecItem_622 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨4, 1, [34], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2836759772546392513415479296), (23, 5195097958181914531526704860495872), (24, 5007625273088177991648505826902016), (26, 4977458541119278497625369965756416), (27, 3133524917667030838967751168491520), (29, 3135032486668726856198294398304256), (30, 7057127547334588151344265343008768), (31, 7022320054544147995397447282065408), (33, 7010021125792656741644812989497344), (34, 3843421805014565975158829074087936), (36, 3842500078733941536598106805633024)]⟩, .base⟩)]

private theorem hEC_622 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11505 ecItem_622 = true := by
  decide +kernel

@[expose] def ecItem_623 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [36], [3, 5, 7], [4, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 26, 27, 29, 30, 31, 33, 34, 36], [(23, 413289062656174178799976448), (26, 542631776119344608416104448), (27, 1194140131014217143538417664), (29, 1192739978695508875731271680), (30, 860922436825084633366396928), (31, 886946722570854711993303040), (33, 881852540456439827904069632), (34, 911151219525807598320222208), (36, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_623 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11506 ecItem_623 = true := by
  decide +kernel

@[expose] def ecItem_624 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [29], [3, 5, 7], [4, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_624 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11507 ecItem_624 = true := by
  decide +kernel

@[expose] def ecItem_625 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [6], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (26430347652056005573167703818255999) (19746290915106335035033145261869026)⟩)]

private theorem hEC_625 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11508 ecItem_625 = true := by
  decide +kernel

@[expose] def ecItem_626 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [40], [3, 4, 8, 45], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_626 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11509 ecItem_626 = true := by
  decide +kernel

@[expose] def ecItem_627 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [41], [3, 4, 45], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 48, 50], [(8, 2674192429025636135055917056), (37, 4861780094533163397808592594665472), (38, 4686324197323856632158499706503168), (40, 4648558103198833731127861881864192), (41, 2957889887906234838381891237707776), (43, 2948663233526941136517034038788096), (44, 6729989747751672219156801627619328), (48, 3655121768103940096836825388154880), (50, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_627 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11510 ecItem_627 = true := by
  decide +kernel

@[expose] def ecItem_628 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 5, ⟨8, 48, [44], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .direct (44212384063727140741517610764123) (0)⟩)]

private theorem hEC_628 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11511 ecItem_628 = true := by
  decide +kernel

@[expose] def ecItem_629 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨13, 14, [9], [3, 6], [9, 10, 11, 12, 13, 15], false, true, false, none, .direct (204169420539094887023571781405419086424) (21040823535076338228660841)⟩)]

private theorem hEC_629 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11512 ecItem_629 = true := by
  decide +kernel

@[expose] def ecItem_630 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [31], [3, 5, 7, 24], [4, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_630 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11513 ecItem_630 = true := by
  decide +kernel

@[expose] def ecItem_631 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [36], [3, 5, 7, 23], [4, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_631 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11514 ecItem_631 = true := by
  decide +kernel

@[expose] def ecItem_632 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [45], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_632 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11515 ecItem_632 = true := by
  decide +kernel

@[expose] def ecItem_633 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_633 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11516 ecItem_633 = true := by
  decide +kernel

@[expose] def ecItem_634 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 4, ⟨6, 13, [21], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (2361995409559601097172117681243) (0)⟩)]

private theorem hEC_634 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11517 ecItem_634 = true := by
  decide +kernel

@[expose] def ecItem_635 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [48], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2708960283133169790481334272), (37, 4982703369706666360251063126196224), (38, 4885521862977260732774282480844800), (40, 4849910684555840714648576256376832), (41, 2989913817332030957585233178787840), (43, 2997848510865109672084617176285184), (44, 6691962454965443756649177673629696), (45, 6587478591087690317869754555039744), (47, 6576188508707386006005626653638656), (48, 3650729856326198143228069172740096), (50, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_635 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11518 ecItem_635 = true := by
  decide +kernel

@[expose] def ecItem_636 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 4, ⟨6, 13, [20], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (639558824367224476429678313446) (0)⟩)]

private theorem hEC_636 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11519 ecItem_636 = true := by
  decide +kernel

@[expose] def ecItem_637 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [46], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_637 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11520 ecItem_637 = true := by
  decide +kernel

@[expose] def ecItem_638 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [45], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_638 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11521 ecItem_638 = true := by
  decide +kernel

@[expose] def ecItem_639 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [45], [3, 4, 8, 44], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, none, .base⟩)]

private theorem hEC_639 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11522 ecItem_639 = true := by
  decide +kernel

@[expose] def ecItem_640 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 8, ⟨3, 15, [10], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_640 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11523 ecItem_640 = true := by
  decide +kernel

@[expose] def ecItem_641 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [38], [3, 4, 8, 37, 39, 41, 43, 46, 49], [5, 38, 44, 45, 47, 48, 50], false, true, false, some ⟨[38, 44, 45, 47, 48, 50], [(38, 421708713379833289709191168), (44, 9848585460980312541495296), (45, 50885399317661631125651456), (47, 50437022381908608533135360), (48, 453560788279938597605343232), (50, 453754658244692551053344768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_641 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11524 ecItem_641 = true := by
  decide +kernel

@[expose] def ecItem_642 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [50], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 43, 44, 45, 47, 48, 50], [(37, 477323335325346431579979776), (38, 642484615385598599922450432), (40, 637774228097577904072818688), (43, 1250804602989910440649162752), (44, 1004156170030071143764852736), (45, 1101258117346857009197088768), (47, 1096766669347144520479801344), (48, 1334919529370423457151451136), (50, 1338129959361419433283158016)]⟩, .base⟩)]

private theorem hEC_642 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11525 ecItem_642 = true := by
  decide +kernel

@[expose] def ecItem_643 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [15], [4, 5, 6], [3, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_643 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11526 ecItem_643 = true := by
  decide +kernel

@[expose] def ecItem_644 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(99, 5, ⟨16, 19, [18], [3, 6], [16, 17, 18, 20, 21, 22], false, true, false, none, .direct (32476114553887595979854929724645990) (0)⟩)]

private theorem hEC_644 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11527 ecItem_644 = true := by
  decide +kernel

@[expose] def ecItem_645 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [15], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_645 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11528 ecItem_645 = true := by
  decide +kernel

@[expose] def ecItem_646 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [40], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_646 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11529 ecItem_646 = true := by
  decide +kernel

@[expose] def ecItem_647 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [25], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_647 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11530 ecItem_647 = true := by
  decide +kernel

@[expose] def ecItem_648 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [34], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_648 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11531 ecItem_648 = true := by
  decide +kernel

@[expose] def ecItem_649 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [34], [3, 5, 24], [4, 7, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 27, 29, 30, 31, 33, 34, 36], [(7, 2832376090301015991747870720), (23, 5189062067985793735020311918673920), (27, 3128558481705813014254137995427840), (29, 3130619265124968630474828345769984), (30, 7042373121916503708474981239226368), (31, 7001525121954919408219295567577088), (33, 6989283761228437885279671234330624), (34, 3835915101978635479539716315938816), (36, 3834773951336003335556950304751616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_649 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11532 ecItem_649 = true := by
  decide +kernel

theorem hEdgeClauseChunk_12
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
    ∀ j, 11483 ≤ j → j < 11533 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11483 + (j - 11483) := by omega
  have hlt : j - 11483 < 50 := by omega
  rw [hsub]
  exact match j - 11483, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11483 ecItem_600 hEC_600 11483 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11484 ecItem_601 hEC_601 11484 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11485 ecItem_602 hEC_602 11485 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11486 ecItem_603 hEC_603 11486 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11487 ecItem_604 hEC_604 11487 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11488 ecItem_605 hEC_605 11488 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11489 ecItem_606 hEC_606 11489 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11490 ecItem_607 hEC_607 11490 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11491 ecItem_608 hEC_608 11491 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11492 ecItem_609 hEC_609 11492 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11493 ecItem_610 hEC_610 11493 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11494 ecItem_611 hEC_611 11494 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11495 ecItem_612 hEC_612 11495 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11496 ecItem_613 hEC_613 11496 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11497 ecItem_614 hEC_614 11497 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11498 ecItem_615 hEC_615 11498 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11499 ecItem_616 hEC_616 11499 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11500 ecItem_617 hEC_617 11500 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11501 ecItem_618 hEC_618 11501 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11502 ecItem_619 hEC_619 11502 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11503 ecItem_620 hEC_620 11503 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11504 ecItem_621 hEC_621 11504 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11505 ecItem_622 hEC_622 11505 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11506 ecItem_623 hEC_623 11506 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11507 ecItem_624 hEC_624 11507 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11508 ecItem_625 hEC_625 11508 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11509 ecItem_626 hEC_626 11509 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11510 ecItem_627 hEC_627 11510 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11511 ecItem_628 hEC_628 11511 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11512 ecItem_629 hEC_629 11512 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11513 ecItem_630 hEC_630 11513 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11514 ecItem_631 hEC_631 11514 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11515 ecItem_632 hEC_632 11515 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11516 ecItem_633 hEC_633 11516 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11517 ecItem_634 hEC_634 11517 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11518 ecItem_635 hEC_635 11518 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11519 ecItem_636 hEC_636 11519 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11520 ecItem_637 hEC_637 11520 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11521 ecItem_638 hEC_638 11521 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11522 ecItem_639 hEC_639 11522 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11523 ecItem_640 hEC_640 11523 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11524 ecItem_641 hEC_641 11524 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11525 ecItem_642 hEC_642 11525 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11526 ecItem_643 hEC_643 11526 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11527 ecItem_644 hEC_644 11527 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11528 ecItem_645 hEC_645 11528 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11529 ecItem_646 hEC_646 11529 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11530 ecItem_647 hEC_647 11530 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11531 ecItem_648 hEC_648 11531 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11532 ecItem_649 hEC_649 11532 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
