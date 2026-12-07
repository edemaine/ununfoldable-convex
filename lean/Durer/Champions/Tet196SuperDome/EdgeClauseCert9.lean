module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_450 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [37, 44], [3, 4], [5, 8, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 41, 43, 44, 45, 47, 48, 50], [(8, 5191259635883456166587531264), (37, 5189064426917595644127860406353920), (38, 5533719713748852868393330850922496), (41, 3128560840649186796503425406205952), (43, 3130621624068111828423194387152896), (44, 7042375480856817060590289774706688), (45, 7001527480897273431397758222204928), (47, 6989286120170672004621654776872960), (48, 3835917460917303036207198577360896), (50, 3834776310274763702405553417355264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_450 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11333 ecItem_450 = true := by
  decide +kernel

@[expose] def ecItem_451 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 0, ⟨40, 5, [38], [37, 39], [38, 40], false, true, false, none, .direct (373306075746973445808711767707090357) (27792283431954911326931)⟩)]

private theorem hEC_451 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11334 ecItem_451 = true := by
  decide +kernel

@[expose] def ecItem_452 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 0, ⟨23, 0, [29], [4, 7], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (154742374300562514348178991400) (0)⟩)]

private theorem hEC_452 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11335 ecItem_452 = true := by
  decide +kernel

@[expose] def ecItem_453 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 0, ⟨30, 1, [34], [4, 7], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (40485362149289754492574638552271690) (0)⟩)]

private theorem hEC_453 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11336 ecItem_453 = true := by
  decide +kernel

@[expose] def ecItem_454 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [16], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2688257432288601008351739904), (9, 4888803330835131647282052654432256), (10, 4659398266207606211057811137232896), (12, 4621442320231446891085864693137408), (13, 2973310260641550056568852062404608), (15, 2964459488873542764602050434039808), (16, 6762351441865592518530356847050752), (17, 6842122021194721348233867802181632), (19, 6829747361799097302210380828770304), (20, 3673097126706487711633145056985088), (22, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_454 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11337 ecItem_454 = true := by
  decide +kernel

@[expose] def ecItem_455 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [3], [], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[3, 8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(3, 168605834100354302919394077043589120), (8, 138090153977733301822133396608062062592), (37, 84756804058210344904832018599771111424), (38, 88108597168230418156640284079464382464), (40, 88302962481556740084136683569533681664), (41, 105654723807591564572913905692993126400), (43, 105751307844875430281351484860927049728), (44, 64316197518208983156012721146171490304), (45, 65092040483743714440557128586471931904), (47, 65204516771697501959327877838546141184), (48, 98020000526170711788964450479193980928), (50, 97984940003444390852616287437696532480)]⟩, .direct (82596028241475911555118684559058677794) (130749977065029446336420771649753081)⟩)]

private theorem hEC_455 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11338 ecItem_455 = true := by
  decide +kernel

@[expose] def ecItem_456 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [44], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_456 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11339 ecItem_456 = true := by
  decide +kernel

@[expose] def ecItem_457 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [44], [3, 4, 8, 37, 41, 43], [5, 38, 39, 40, 44, 45, 46, 47, 48, 49], false, true, false, some ⟨[38, 40, 44, 45, 47, 48], [(38, 697073152147204320889143296), (40, 698651268190421767350648832), (44, 328317876705257150346166272), (45, 371471064182991141390516224), (47, 370786589007152115464798208), (48, 799054054116654972080750592)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_457 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11340 ecItem_457 = true := by
  decide +kernel

@[expose] def ecItem_458 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [44], [3, 4, 42], [5, 8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48], [(8, 3122309825858425279681134592), (37, 4852801660231837763371234358198272), (38, 4785607027209715430151765398388736), (40, 4748705521656772850884827961884672), (41, 2906815107120158376378270364991488), (43, 2916698879588861182704804821991424), (44, 7282251597803014094781557795454976), (45, 7445636826951851288585773693009920), (47, 7434572339661477743419600997974016), (48, 3573077884998890773093809119035392)]⟩, .base⟩)]

private theorem hEC_458 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11341 ecItem_458 = true := by
  decide +kernel

@[expose] def ecItem_459 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 1, ⟨8, 37, [48], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (694768692397925651801923085991) (0)⟩)]

private theorem hEC_459 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11342 ecItem_459 = true := by
  decide +kernel

@[expose] def ecItem_460 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 3, ⟨16, 22, [17], [3, 6], [16, 17, 18, 19, 20, 21], false, true, false, none, .direct (101249457852609091679020104133) (0)⟩)]

private theorem hEC_460 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11343 ecItem_460 = true := by
  decide +kernel

@[expose] def ecItem_461 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [13], [4, 5, 16], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 17, 19, 20], [(6, 1716713280969510100240695296), (9, 4852800883813577647539726810349568), (10, 4785606202003134770988000028393472), (12, 4748704692801332250838687824216064), (13, 2906813991459083973603875694313472), (15, 2916697761384482293020366961901568), (17, 7445636478684037791792269459718144), (19, 7434571991456535362115317343977472), (20, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_461 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11344 ecItem_461 = true := by
  decide +kernel

@[expose] def ecItem_462 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 3, ⟨16, 22, [21], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], false, true, false, some ⟨[6, 18, 19, 21], [(6, 1729810258360843715435560960), (18, 6607918502707566303764597193048064), (19, 6620013029234770866258151601078272), (21, 3566905417787424294127866403094528)]⟩, .direct (1897479518653170941241269086340) (0)⟩)]

private theorem hEC_462 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11345 ecItem_462 = true := by
  decide +kernel

@[expose] def ecItem_463 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [13], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 19, 20, 22], [(6, 2674607135707070072839208960), (9, 4862563242238098338961589404696576), (10, 4685573210785995068359687924613120), (12, 4647801603541040118939990263595008), (13, 2958337343698023164765233376919552), (15, 2949121345996545845411430912753664), (16, 6730930401455103057198065758765056), (19, 6802454831512964832139291549237248), (20, 3655644000103658599566919612760064), (22, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_463 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11346 ecItem_463 = true := by
  decide +kernel

@[expose] def ecItem_464 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 5, ⟨6, 3, [16], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (13180884840926457051569699834820) (0)⟩)]

private theorem hEC_464 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11347 ecItem_464 = true := by
  decide +kernel

@[expose] def ecItem_465 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 4, ⟨23, 29, [24], [4, 7], [23, 24, 25, 26, 27, 28], false, true, false, none, .direct (504362378294267303982539199716653) (0)⟩)]

private theorem hEC_465 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11348 ecItem_465 = true := by
  decide +kernel

@[expose] def ecItem_466 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [34], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2688257432288601008351739904), (23, 4888803330835131647282052654432256), (24, 4659398266207606211057811137232896), (26, 4621442320231446891085864693137408), (27, 2973310260641550056568852062404608), (29, 2964459488873542764602050434039808), (30, 6762351441865592518530356847050752), (31, 6842122021194721348233867802181632), (33, 6829747361799097302210380828770304), (34, 3673097126706487711633145056985088), (36, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_466 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11349 ecItem_466 = true := by
  decide +kernel

@[expose] def ecItem_467 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [37], [3, 4, 49], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48], [(8, 4433089548509610180511531008), (37, 4852802955457284997729202724667392), (38, 4785608320427243795458485926232064), (40, 4748706813771609619236660319354880), (41, 2906816332112985433969288395358208), (43, 2916700103436494192073603268214784), (44, 7282252968619950010735708273115136), (45, 7445638202651069664706062094172160), (47, 7434573715030064749213251643899904), (48, 3573079144665234868396363605868544)]⟩, .base⟩)]

private theorem hEC_467 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11350 ecItem_467 = true := by
  decide +kernel

@[expose] def ecItem_468 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 6, ⟨6, 20, [16], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .direct (44212384063727140741517610764123) (0)⟩)]

private theorem hEC_468 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11351 ecItem_468 = true := by
  decide +kernel

@[expose] def ecItem_469 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 1, ⟨45, 46, [44], [5, 8], [44, 45, 47, 48, 49, 50], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_469 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11352 ecItem_469 = true := by
  decide +kernel

@[expose] def ecItem_470 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [23, 28], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 34, 36], [(23, 2393008259423834007282909184), (24, 2551454876529110726687588352), (26, 2546975840734073118485643264), (27, 3113739232454625397242331136), (29, 3117508546202374314546692096), (30, 2842610508212059466203398144), (31, 3374683417584733011572686848), (34, 2859890884212644333192478720), (36, 2861014043036790004415201280)]⟩, .base⟩)]

private theorem hEC_470 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11353 ecItem_470 = true := by
  decide +kernel

@[expose] def ecItem_471 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 6, ⟨44, 46, [48], [5, 8], [44, 45, 47, 48, 49, 50], false, true, false, none, .direct (3915665283597722282318485024774567297) (0)⟩)]

private theorem hEC_471 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11354 ecItem_471 = true := by
  decide +kernel

@[expose] def ecItem_472 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(196, 5, ⟨44, 47, [48], [5, 8], [44, 45, 46, 48, 49, 50], false, true, false, none, .direct (2333311641531691306034318506115209099) (0)⟩)]

private theorem hEC_472 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11355 ecItem_472 = true := by
  decide +kernel

@[expose] def ecItem_473 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [27], [3, 5], [4, 7, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2833259651070849515968790528), (23, 5190325750538063701804417453916160), (26, 4978200734291770741925969796268032), (27, 3129561782916482898259475263651840), (29, 3131522014592755816507685189189632), (30, 7045281763003543139212541225336832), (31, 7005531093553946128326405444861952), (33, 6993278871124275058008766264901632), (34, 3837403035350043032623528045182976), (36, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_473 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11356 ecItem_473 = true := by
  decide +kernel

@[expose] def ecItem_474 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [48], [3, 4, 37], [5, 8, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 44, 45, 47, 48, 50], [(8, 1245761619513197050026000384), (38, 5622276555723533039537274532921344), (40, 5585532811012401803193737774366720), (41, 3109943356469401710368539176599552), (44, 6991409206760789287698557057368064), (45, 6935327930618551452587351290675200), (47, 6923256076810993952647440561602560), (48, 3809498643888374023702671549005824), (50, 3807803476003678079304957241065472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_474 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11357 ecItem_474 = true := by
  decide +kernel

@[expose] def ecItem_475 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [35], [3, 5], [4, 7, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2833259651070849515968790528), (23, 5190325750538063701804417453916160), (26, 4978200734291770741925969796268032), (27, 3129561782916482898259475263651840), (29, 3131522014592755816507685189189632), (30, 7045281763003543139212541225336832), (31, 7005531093553946128326405444861952), (33, 6993278871124275058008766264901632), (34, 3837403035350043032623528045182976), (36, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_475 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11358 ecItem_475 = true := by
  decide +kernel

@[expose] def ecItem_476 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [39], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_476 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11359 ecItem_476 = true := by
  decide +kernel

@[expose] def ecItem_477 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [27], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2688257432288601008351739904), (23, 4888803330835131647282052654432256), (24, 4659398266207606211057811137232896), (26, 4621442320231446891085864693137408), (27, 2973310260641550056568852062404608), (29, 2964459488873542764602050434039808), (30, 6762351441865592518530356847050752), (31, 6842122021194721348233867802181632), (33, 6829747361799097302210380828770304), (34, 3673097126706487711633145056985088), (36, 3676309936381676839235329600782336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_477 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11360 ecItem_477 = true := by
  decide +kernel

@[expose] def ecItem_478 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 7, ⟨8, 44, [5], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[5, 37, 41, 42, 48, 49], [(5, 5842818118504130665854795776), (37, 78198487137661201515505468403993280512), (41, 98981070025431188253606430827360550912), (42, 98775269682464060549891403594757832704), (48, 91972925775624741774217588310900998144), (49, 92061787812346676220920179615065964544)]⟩, .direct (155001475277393292840766269143701950256) (95469316384944177687268195592259467494)⟩)]

private theorem hEC_478 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11361 ecItem_478 = true := by
  decide +kernel

@[expose] def ecItem_479 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [48], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_479 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11362 ecItem_479 = true := by
  decide +kernel

@[expose] def ecItem_480 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [21], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2836759772546392513415479296), (9, 5195097958181914531526704860495872), (10, 5007625273088177991648505826902016), (12, 4977458541119278497625369965756416), (13, 3133524917667030838967751168491520), (15, 3135032486668726856198294398304256), (16, 7057127547334588151344265343008768), (17, 7022320054544147995397447282065408), (19, 7010021125792656741644812989497344), (20, 3843421805014565975158829074087936), (22, 3842500078733941536598106805633024)]⟩, .base⟩)]

private theorem hEC_480 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11363 ecItem_480 = true := by
  decide +kernel

@[expose] def ecItem_481 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [28], [3, 5, 24], [4, 7, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 27, 29, 30, 31, 33, 34, 36], [(7, 2832376090301015991747870720), (23, 5189062067985793735020311918673920), (27, 3128558481705813014254137995427840), (29, 3130619265124968630474828345769984), (30, 7042373121916503708474981239226368), (31, 7001525121954919408219295567577088), (33, 6989283761228437885279671234330624), (34, 3835915101978635479539716315938816), (36, 3834773951336003335556950304751616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_481 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11364 ecItem_481 = true := by
  decide +kernel

@[expose] def ecItem_482 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 7, ⟨8, 44, [37], [5], [8, 37, 38, 39, 40, 41, 42, 43, 48, 49, 50], false, true, false, none, .direct (20521482957059718392466981542266) (841443984574911131767913403064)⟩)]

private theorem hEC_482 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11365 ecItem_482 = true := by
  decide +kernel

@[expose] def ecItem_483 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [30], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_483 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11366 ecItem_483 = true := by
  decide +kernel

@[expose] def ecItem_484 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [25], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_484 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11367 ecItem_484 = true := by
  decide +kernel

@[expose] def ecItem_485 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 1, ⟨37, 39, [43], [5, 8], [37, 38, 40, 41, 42, 43], false, true, false, none, .direct (10197439127358364061833510814716) (0)⟩)]

private theorem hEC_485 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11368 ecItem_485 = true := by
  decide +kernel

@[expose] def ecItem_486 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [46], [3, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_486 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11369 ecItem_486 = true := by
  decide +kernel

@[expose] def ecItem_487 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(169, 2, ⟨37, 40, [39], [5, 8], [37, 38, 39, 41, 42, 43], false, true, false, none, .direct (265640862941429438336594341683526074) (0)⟩)]

private theorem hEC_487 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11370 ecItem_487 = true := by
  decide +kernel

@[expose] def ecItem_488 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 1, ⟨5, 4, [45], [3, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_488 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11371 ecItem_488 = true := by
  decide +kernel

@[expose] def ecItem_489 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 2, ⟨7, 28, [27], [4], [7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (3788321038864785451073253193457) (0)⟩)]

private theorem hEC_489 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11372 ecItem_489 = true := by
  decide +kernel

@[expose] def ecItem_490 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(76, 1, ⟨10, 3, [9], [6, 14], [9, 10, 11, 12, 13, 15], false, true, false, none, .direct (1987843834088589836258088340749366281) (0)⟩)]

private theorem hEC_490 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11373 ecItem_490 = true := by
  decide +kernel

@[expose] def ecItem_491 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 1, ⟨7, 23, [27], [4], [7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (2315775310541521422476358125679) (0)⟩)]

private theorem hEC_491 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11374 ecItem_491 = true := by
  decide +kernel

@[expose] def ecItem_492 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 4, ⟨7, 4, [27], [], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (931086190035610755649448823485) (0)⟩)]

private theorem hEC_492 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11375 ecItem_492 = true := by
  decide +kernel

@[expose] def ecItem_493 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 5, ⟨7, 34, [27], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .direct (3122661696003456742892835330939) (0)⟩)]

private theorem hEC_493 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11376 ecItem_493 = true := by
  decide +kernel

@[expose] def ecItem_494 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨7, 30, [27], [4], [7, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36], false, true, false, none, .direct (1699438961344663554740864707272) (0)⟩)]

private theorem hEC_494 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11377 ecItem_494 = true := by
  decide +kernel

@[expose] def ecItem_495 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 3, ⟨30, 36, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], false, true, false, none, .direct (169267616907257989325805650124339843660) (2132268886114445022995709860898965699)⟩)]

private theorem hEC_495 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11378 ecItem_495 = true := by
  decide +kernel

@[expose] def ecItem_496 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 6, ⟨7, 35, [27], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36], false, true, false, none, .direct (5545910983927959537414584263545) (0)⟩)]

private theorem hEC_496 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11379 ecItem_496 = true := by
  decide +kernel

@[expose] def ecItem_497 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 8, ⟨7, 1, [27], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (36018845769179899314536578206) (0)⟩)]

private theorem hEC_497 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11380 ecItem_497 = true := by
  decide +kernel

@[expose] def ecItem_498 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 2, ⟨7, 28, [30], [4], [7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (54210906261854409362666231163529) (0)⟩)]

private theorem hEC_498 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11381 ecItem_498 = true := by
  decide +kernel

@[expose] def ecItem_499 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [11], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_499 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11382 ecItem_499 = true := by
  decide +kernel

theorem hEdgeClauseChunk_9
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
    ∀ j, 11333 ≤ j → j < 11383 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11333 + (j - 11333) := by omega
  have hlt : j - 11333 < 50 := by omega
  rw [hsub]
  exact match j - 11333, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11333 ecItem_450 hEC_450 11333 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11334 ecItem_451 hEC_451 11334 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11335 ecItem_452 hEC_452 11335 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11336 ecItem_453 hEC_453 11336 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11337 ecItem_454 hEC_454 11337 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11338 ecItem_455 hEC_455 11338 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11339 ecItem_456 hEC_456 11339 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11340 ecItem_457 hEC_457 11340 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11341 ecItem_458 hEC_458 11341 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11342 ecItem_459 hEC_459 11342 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11343 ecItem_460 hEC_460 11343 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11344 ecItem_461 hEC_461 11344 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11345 ecItem_462 hEC_462 11345 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11346 ecItem_463 hEC_463 11346 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11347 ecItem_464 hEC_464 11347 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11348 ecItem_465 hEC_465 11348 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11349 ecItem_466 hEC_466 11349 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11350 ecItem_467 hEC_467 11350 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11351 ecItem_468 hEC_468 11351 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11352 ecItem_469 hEC_469 11352 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11353 ecItem_470 hEC_470 11353 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11354 ecItem_471 hEC_471 11354 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11355 ecItem_472 hEC_472 11355 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11356 ecItem_473 hEC_473 11356 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11357 ecItem_474 hEC_474 11357 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11358 ecItem_475 hEC_475 11358 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11359 ecItem_476 hEC_476 11359 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11360 ecItem_477 hEC_477 11360 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11361 ecItem_478 hEC_478 11361 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11362 ecItem_479 hEC_479 11362 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11363 ecItem_480 hEC_480 11363 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11364 ecItem_481 hEC_481 11364 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11365 ecItem_482 hEC_482 11365 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11366 ecItem_483 hEC_483 11366 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11367 ecItem_484 hEC_484 11367 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11368 ecItem_485 hEC_485 11368 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11369 ecItem_486 hEC_486 11369 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11370 ecItem_487 hEC_487 11370 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11371 ecItem_488 hEC_488 11371 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11372 ecItem_489 hEC_489 11372 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11373 ecItem_490 hEC_490 11373 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11374 ecItem_491 hEC_491 11374 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11375 ecItem_492 hEC_492 11375 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11376 ecItem_493 hEC_493 11376 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11377 ecItem_494 hEC_494 11377 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11378 ecItem_495 hEC_495 11378 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11379 ecItem_496 hEC_496 11379 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11380 ecItem_497 hEC_497 11380 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11381 ecItem_498 hEC_498 11381 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11382 ecItem_499 hEC_499 11382 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
