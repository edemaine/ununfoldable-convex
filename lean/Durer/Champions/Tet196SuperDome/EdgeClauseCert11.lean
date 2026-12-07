module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_550 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [15], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_550 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11433 ecItem_550 = true := by
  decide +kernel

@[expose] def ecItem_551 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [13], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2708960283133169790481334272), (9, 4982703369706666360251063126196224), (10, 4885521862977260732774282480844800), (12, 4849910684555840714648576256376832), (13, 2989913817332030957585233178787840), (15, 2997848510865109672084617176285184), (16, 6691962454965443756649177673629696), (17, 6587478591087690317869754555039744), (19, 6576188508707386006005626653638656), (20, 3650729856326198143228069172740096), (22, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_551 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11434 ecItem_551 = true := by
  decide +kernel

@[expose] def ecItem_552 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [13], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_552 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11435 ecItem_552 = true := by
  decide +kernel

@[expose] def ecItem_553 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [13], [4, 5, 14, 21], [3, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 20, 22], [(6, 2536913805536686334738956288), (9, 4861780025891596226446926312112128), (10, 4686324132777702994068798286331904), (12, 4648558040635223159773011598376960), (13, 2957889903063626990000841234055168), (15, 2948663249614098765075643531001856), (16, 6729989582113071036220115274170368), (17, 7503598195586984864509381182488576), (20, 3655121763577535105644453651546112), (22, 3658485595163032722457922447081472)]⟩, .base⟩)]

private theorem hEC_553 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11436 ecItem_553 = true := by
  decide +kernel

@[expose] def ecItem_554 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [16], [4, 5, 14], [3, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20], [(6, 3122309825858425279681134592), (9, 4852801660231837763371234358198272), (10, 4785607027209715430151765398388736), (12, 4748705521656772850884827961884672), (13, 2906815107120158376378270364991488), (15, 2916698879588861182704804821991424), (16, 7282251597803014094781557795454976), (17, 7445636826951851288585773693009920), (19, 7434572339661477743419600997974016), (20, 3573077884998890773093809119035392)]⟩, .base⟩)]

private theorem hEC_554 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11437 ecItem_554 = true := by
  decide +kernel

@[expose] def ecItem_555 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [24], [5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_555 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11438 ecItem_555 = true := by
  decide +kernel

@[expose] def ecItem_556 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [8], [3, 4], [5, 8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 43, 44, 45, 47, 48, 50], [(8, 5375951966871163682712190976), (37, 5696567347982777831893409105707008), (38, 5626455014809110613520066149351424), (40, 5589668672149479031885648105570304), (43, 3953531591031114797071126186950656), (44, 6988237282505398876333773177225216), (45, 6931368982019227937396108122128384), (47, 6919306841444638886243187344539648), (48, 3807842160413768403812602836156416), (50, 3806118344327369293881065217196032)]⟩, .direct (22454793597212375571144902446038295) (16750649154221849364961235778359841)⟩)]

private theorem hEC_556 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11439 ecItem_556 = true := by
  decide +kernel

@[expose] def ecItem_557 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [32], [5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_557 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11440 ecItem_557 = true := by
  decide +kernel

@[expose] def ecItem_558 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [29], [5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_558 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11441 ecItem_558 = true := by
  decide +kernel

@[expose] def ecItem_559 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 1, ⟨44, 8, [45], [5], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (54967917057947785002790015382) (0)⟩)]

private theorem hEC_559 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11442 ecItem_559 = true := by
  decide +kernel

@[expose] def ecItem_560 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [26], [5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_560 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11443 ecItem_560 = true := by
  decide +kernel

@[expose] def ecItem_561 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 5, ⟨23, 28, [29], [4, 7], [23, 24, 25, 26, 27, 29], false, true, false, none, .direct (3255094876147380874594622253895) (0)⟩)]

private theorem hEC_561 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11444 ecItem_561 = true := by
  decide +kernel

@[expose] def ecItem_562 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 8, ⟨8, 2, [49], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (27865007755960254486528003045) (0)⟩)]

private theorem hEC_562 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11445 ecItem_562 = true := by
  decide +kernel

@[expose] def ecItem_563 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [42], [3, 4, 45], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 48, 50], [(8, 2674192429025636135055917056), (37, 4861780094533163397808592594665472), (38, 4686324197323856632158499706503168), (40, 4648558103198833731127861881864192), (41, 2957889887906234838381891237707776), (43, 2948663233526941136517034038788096), (44, 6729989747751672219156801627619328), (48, 3655121768103940096836825388154880), (50, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_563 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11446 ecItem_563 = true := by
  decide +kernel

@[expose] def ecItem_564 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [39], [3, 4, 44], [5, 8, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 45, 47, 48], [(8, 1716713280969510100240695296), (37, 4852800883813577647539726810349568), (38, 4785606202003134770988000028393472), (40, 4748704692801332250838687824216064), (41, 2906813991459083973603875694313472), (43, 2916697761384482293020366961901568), (45, 7445636478684037791792269459718144), (47, 7434571991456535362115317343977472), (48, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_564 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11447 ecItem_564 = true := by
  decide +kernel

@[expose] def ecItem_565 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 2, ⟨6, 9, [13], [3], [6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (2315775310541521422476358125679) (0)⟩)]

private theorem hEC_565 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11448 ecItem_565 = true := by
  decide +kernel

@[expose] def ecItem_566 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 4, ⟨9, 15, [6], [3], [6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (170607041432262860662693890011068326736) (31460606988881721336267079611989118)⟩)]

private theorem hEC_566 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11449 ecItem_566 = true := by
  decide +kernel

@[expose] def ecItem_567 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [32], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_567 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11450 ecItem_567 = true := by
  decide +kernel

@[expose] def ecItem_568 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [20], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2708960283133169790481334272), (9, 4982703369706666360251063126196224), (10, 4885521862977260732774282480844800), (12, 4849910684555840714648576256376832), (13, 2989913817332030957585233178787840), (15, 2997848510865109672084617176285184), (16, 6691962454965443756649177673629696), (17, 6587478591087690317869754555039744), (19, 6576188508707386006005626653638656), (20, 3650729856326198143228069172740096), (22, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_568 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11451 ecItem_568 = true := by
  decide +kernel

@[expose] def ecItem_569 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [37], [3, 4, 8, 41], [5, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 44, 45, 47, 48, 50], [(37, 2228686682748388414677057536), (38, 2405955162260144180797898752), (40, 2401184468650810995474694144), (44, 2693354532969515593418932224), (45, 2781577257881806384972955648), (47, 2777052044332937852680667136), (48, 2973176112160871431637303296), (50, 2975875148014762392320737280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_569 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11452 ecItem_569 = true := by
  decide +kernel

@[expose] def ecItem_570 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [31], [3, 5, 7, 30], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, none, .base⟩)]

private theorem hEC_570 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11453 ecItem_570 = true := by
  decide +kernel

@[expose] def ecItem_571 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [19], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_571 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11454 ecItem_571 = true := by
  decide +kernel

@[expose] def ecItem_572 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [37], [3], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2688257432288601008351739904), (37, 4888803330835131647282052654432256), (38, 4659398266207606211057811137232896), (40, 4621442320231446891085864693137408), (41, 2973310260641550056568852062404608), (43, 2964459488873542764602050434039808), (44, 6762351441865592518530356847050752), (45, 6842122021194721348233867802181632), (47, 6829747361799097302210380828770304), (48, 3673097126706487711633145056985088), (50, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_572 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11455 ecItem_572 = true := by
  decide +kernel

@[expose] def ecItem_573 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [27], [3, 5, 28, 35], [4, 7, 23, 24, 25, 27, 29, 30, 31, 32, 33, 34, 36], false, true, false, some ⟨[7, 23, 24, 27, 29, 30, 31, 33, 34, 36], [(7, 2685257937204232610750922752), (23, 5189061993163494505505909173649408), (24, 5533717218748046147388121976668160), (27, 3128558496755110704365663839846400), (29, 3130619281295760914359875427893248), (30, 7042372949812542394474990772682752), (31, 7001524951997329000915779979313152), (33, 6989283591913342962377440901464064), (34, 3835915097983969991947820776554496), (36, 3834773947507991498534469888901120)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_573 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11456 ecItem_573 = true := by
  decide +kernel

@[expose] def ecItem_574 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [40], [3, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_574 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11457 ecItem_574 = true := by
  decide +kernel

@[expose] def ecItem_575 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [21], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_575 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11458 ecItem_575 = true := by
  decide +kernel

@[expose] def ecItem_576 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(182, 2, ⟨40, 39, [37], [5, 8], [37, 38, 40, 41, 42, 43], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_576 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11459 ecItem_576 = true := by
  decide +kernel

@[expose] def ecItem_577 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [43], [3, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_577 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11460 ecItem_577 = true := by
  decide +kernel

@[expose] def ecItem_578 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [20], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_578 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11461 ecItem_578 = true := by
  decide +kernel

@[expose] def ecItem_579 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨37, 43, [42], [5, 8], [37, 38, 39, 40, 41, 42], false, true, false, none, .direct (16680946960456998414816422031559993955) (544068111747902798512096819)⟩)]

private theorem hEC_579 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11462 ecItem_579 = true := by
  decide +kernel

@[expose] def ecItem_580 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [50], [3, 8, 37, 44], [5, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_580 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11463 ecItem_580 = true := by
  decide +kernel

@[expose] def ecItem_581 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [50], [3, 4, 8, 37], [5, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_581 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11464 ecItem_581 = true := by
  decide +kernel

@[expose] def ecItem_582 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [19], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(9, 520768363009527091040354304), (10, 684418524219560264462237696), (12, 678936924968658068001783808), (13, 1252237341363939291701444608), (15, 1250680334461640093590355968), (16, 1102406218317304389890473984), (17, 1202854830058415492335403008), (19, 1198100562595451139751149568), (20, 1388910440483044002491269120), (22, 1392369669389716614646071296)]⟩, .base⟩)]

private theorem hEC_582 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11465 ecItem_582 = true := by
  decide +kernel

@[expose] def ecItem_583 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(71, 1, ⟨9, 11, [15], [3, 6], [9, 10, 12, 13, 14, 15], false, true, false, none, .direct (10197439127358364061833510814716) (0)⟩)]

private theorem hEC_583 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11466 ecItem_583 = true := by
  decide +kernel

@[expose] def ecItem_584 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [23], [3, 5, 35], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34], [(7, 4433089548509610180511531008), (23, 4852802955457284997729202724667392), (24, 4785608320427243795458485926232064), (26, 4748706813771609619236660319354880), (27, 2906816332112985433969288395358208), (29, 2916700103436494192073603268214784), (30, 7282252968619950010735708273115136), (31, 7445638202651069664706062094172160), (33, 7434573715030064749213251643899904), (34, 3573079144665234868396363605868544)]⟩, .base⟩)]

private theorem hEC_584 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11467 ecItem_584 = true := by
  decide +kernel

@[expose] def ecItem_585 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [27, 28, 30], [3, 5, 7, 23, 34, 35], [4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33], false, true, false, some ⟨[24, 26, 27, 29, 30, 31, 33], [(24, 1618527507353451183795601408), (26, 1618283993977987843261202432), (27, 1718652680934476177599365120), (29, 1719703300735325018706149376), (30, 1376528475040854879424741376), (31, 1427747111103720373656485888), (33, 1426516441685989999375286272)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_585 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11468 ecItem_585 = true := by
  decide +kernel

@[expose] def ecItem_586 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [28, 30], [3, 5, 7, 23, 27, 34, 35], [4, 24, 25, 26, 28, 29, 30, 31, 32, 33], false, true, false, some ⟨[24, 26, 29, 30, 31, 33], [(24, 1395386353187999481065373696), (26, 1395974761643370132520566784), (29, 1538358039651878775629545472), (30, 1096676037394812427667767296), (31, 1144211255369043717589565440), (33, 1143230027966821935284748288)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_586 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11469 ecItem_586 = true := by
  decide +kernel

@[expose] def ecItem_587 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 3, ⟨44, 50, [49], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], false, true, false, some ⟨[8, 46, 47, 49], [(8, 1729810258360843715435560960), (46, 6607918502707566303764597193048064), (47, 6620013029234770866258151601078272), (49, 3566905417787424294127866403094528)]⟩, .direct (1897479518653170941241269086340) (0)⟩)]

private theorem hEC_587 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11470 ecItem_587 = true := by
  decide +kernel

@[expose] def ecItem_588 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 3, ⟨5, 2, [39], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_588 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11471 ecItem_588 = true := by
  decide +kernel

@[expose] def ecItem_589 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(117, 1, ⟨22, 16, [21], [3, 6], [20, 21, 22], false, true, false, none, .direct (1938510504354028363363191219994905) (10304348586740925675538)⟩)]

private theorem hEC_589 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11472 ecItem_589 = true := by
  decide +kernel

@[expose] def ecItem_590 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 4, ⟨8, 5, [42], [], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (1700394337858964804408465149070) (0)⟩)]

private theorem hEC_590 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11473 ecItem_590 = true := by
  decide +kernel

@[expose] def ecItem_591 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [34], [3, 5, 31], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 34, 36], [(7, 2674192429025636135055917056), (23, 4861780094533163397808592594665472), (24, 4686324197323856632158499706503168), (26, 4648558103198833731127861881864192), (27, 2957889887906234838381891237707776), (29, 2948663233526941136517034038788096), (30, 6729989747751672219156801627619328), (34, 3655121768103940096836825388154880), (36, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_591 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11474 ecItem_591 = true := by
  decide +kernel

@[expose] def ecItem_592 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [26], [3, 5, 7, 31], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_592 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11475 ecItem_592 = true := by
  decide +kernel

@[expose] def ecItem_593 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [31], [3, 5, 7], [4, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_593 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11476 ecItem_593 = true := by
  decide +kernel

@[expose] def ecItem_594 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [34], [3, 5], [4, 7, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2833259651070849515968790528), (23, 5190325750538063701804417453916160), (26, 4978200734291770741925969796268032), (27, 3129561782916482898259475263651840), (29, 3131522014592755816507685189189632), (30, 7045281763003543139212541225336832), (31, 7005531093553946128326405444861952), (33, 6993278871124275058008766264901632), (34, 3837403035350043032623528045182976), (36, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_594 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11477 ecItem_594 = true := by
  decide +kernel

@[expose] def ecItem_595 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [27], [3, 5, 23], [4, 7, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 24, 26, 27, 30, 31, 33, 34, 36], [(7, 1245761619513197050026000384), (24, 5622276555723533039537274532921344), (26, 5585532811012401803193737774366720), (27, 3109943356469401710368539176599552), (30, 6991409206760789287698557057368064), (31, 6935327930618551452587351290675200), (33, 6923256076810993952647440561602560), (34, 3809498643888374023702671549005824), (36, 3807803476003678079304957241065472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_595 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11478 ecItem_595 = true := by
  decide +kernel

@[expose] def ecItem_596 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨37, 43, [39], [5, 8], [37, 38, 39, 40, 41, 42], false, true, false, none, .direct (33405340830892453037308737100248328) (0)⟩)]

private theorem hEC_596 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11479 ecItem_596 = true := by
  decide +kernel

@[expose] def ecItem_597 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [48], [3, 4], [5, 8, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2833259651070849515968790528), (37, 5190325750538063701804417453916160), (40, 4978200734291770741925969796268032), (41, 3129561782916482898259475263651840), (43, 3131522014592755816507685189189632), (44, 7045281763003543139212541225336832), (45, 7005531093553946128326405444861952), (47, 6993278871124275058008766264901632), (48, 3837403035350043032623528045182976), (50, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_597 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11480 ecItem_597 = true := by
  decide +kernel

@[expose] def ecItem_598 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [48], [3, 4, 45], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 48, 50], [(8, 2674192429025636135055917056), (37, 4861780094533163397808592594665472), (38, 4686324197323856632158499706503168), (40, 4648558103198833731127861881864192), (41, 2957889887906234838381891237707776), (43, 2948663233526941136517034038788096), (44, 6729989747751672219156801627619328), (48, 3655121768103940096836825388154880), (50, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_598 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11481 ecItem_598 = true := by
  decide +kernel

@[expose] def ecItem_599 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 4, ⟨9, 15, [10], [3, 6], [9, 10, 11, 12, 13, 14], false, true, false, none, .direct (504362378294267303982539199716653) (0)⟩)]

private theorem hEC_599 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11482 ecItem_599 = true := by
  decide +kernel

theorem hEdgeClauseChunk_11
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
    ∀ j, 11433 ≤ j → j < 11483 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11433 + (j - 11433) := by omega
  have hlt : j - 11433 < 50 := by omega
  rw [hsub]
  exact match j - 11433, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11433 ecItem_550 hEC_550 11433 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11434 ecItem_551 hEC_551 11434 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11435 ecItem_552 hEC_552 11435 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11436 ecItem_553 hEC_553 11436 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11437 ecItem_554 hEC_554 11437 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11438 ecItem_555 hEC_555 11438 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11439 ecItem_556 hEC_556 11439 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11440 ecItem_557 hEC_557 11440 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11441 ecItem_558 hEC_558 11441 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11442 ecItem_559 hEC_559 11442 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11443 ecItem_560 hEC_560 11443 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11444 ecItem_561 hEC_561 11444 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11445 ecItem_562 hEC_562 11445 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11446 ecItem_563 hEC_563 11446 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11447 ecItem_564 hEC_564 11447 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11448 ecItem_565 hEC_565 11448 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11449 ecItem_566 hEC_566 11449 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11450 ecItem_567 hEC_567 11450 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11451 ecItem_568 hEC_568 11451 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11452 ecItem_569 hEC_569 11452 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11453 ecItem_570 hEC_570 11453 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11454 ecItem_571 hEC_571 11454 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11455 ecItem_572 hEC_572 11455 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11456 ecItem_573 hEC_573 11456 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11457 ecItem_574 hEC_574 11457 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11458 ecItem_575 hEC_575 11458 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11459 ecItem_576 hEC_576 11459 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11460 ecItem_577 hEC_577 11460 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11461 ecItem_578 hEC_578 11461 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11462 ecItem_579 hEC_579 11462 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11463 ecItem_580 hEC_580 11463 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11464 ecItem_581 hEC_581 11464 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11465 ecItem_582 hEC_582 11465 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11466 ecItem_583 hEC_583 11466 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11467 ecItem_584 hEC_584 11467 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11468 ecItem_585 hEC_585 11468 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11469 ecItem_586 hEC_586 11469 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11470 ecItem_587 hEC_587 11470 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11471 ecItem_588 hEC_588 11471 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11472 ecItem_589 hEC_589 11472 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11473 ecItem_590 hEC_590 11473 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11474 ecItem_591 hEC_591 11474 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11475 ecItem_592 hEC_592 11475 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11476 ecItem_593 hEC_593 11476 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11477 ecItem_594 hEC_594 11477 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11478 ecItem_595 hEC_595 11478 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11479 ecItem_596 hEC_596 11479 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11480 ecItem_597 hEC_597 11480 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11481 ecItem_598 hEC_598 11481 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11482 ecItem_599 hEC_599 11482 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
