module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_650 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [32], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 387903604625353909535348910718976), (26, 386843044311781144192071136968704), (27, 317053582863459800675294084333568), (29, 319983425815232767614128754786304), (31, 398584814499528390524604946317312), (32, 376513891378823250060949753692160), (33, 321779121971581231887416228315136), (34, 396963487627533041865894802751488), (35, 330570284391885269209398921658368), (37, 329139279738801333452588380585984), (39, 393166638787222362887866422394880), (40, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_650 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7807 ecItem_650 = true := by
  decide +kernel

@[expose] def ecItem_651 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [48], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 387903604625353909535348910718976), (42, 386843044311781144192071136968704), (43, 317053582863459800675294084333568), (45, 319983425815232767614128754786304), (47, 398584814499528390524604946317312), (48, 376513891378823250060949753692160), (49, 321779121971581231887416228315136), (50, 396963487627533041865894802751488), (51, 330570284391885269209398921658368), (53, 329139279738801333452588380585984), (55, 393166638787222362887866422394880), (56, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_651 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7808 ecItem_651 = true := by
  decide +kernel

@[expose] def ecItem_652 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [16], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 387903604625353909535348910718976), (10, 386843044311781144192071136968704), (11, 317053582863459800675294084333568), (13, 319983425815232767614128754786304), (15, 398584814499528390524604946317312), (16, 376513891378823250060949753692160), (17, 321779121971581231887416228315136), (18, 396963487627533041865894802751488), (19, 330570284391885269209398921658368), (21, 329139279738801333452588380585984), (23, 393166638787222362887866422394880), (24, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_652 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7809 ecItem_652 = true := by
  decide +kernel

@[expose] def ecItem_653 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(110, 2, ⟨18, 22, [24], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (32902095964705449723847515762809513) (0)⟩)]

private theorem hEC_653 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7810 ecItem_653 = true := by
  decide +kernel

@[expose] def ecItem_654 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(159, 2, ⟨34, 38, [40], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (32902095964705449723847515762809513) (0)⟩)]

private theorem hEC_654 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7811 ecItem_654 = true := by
  decide +kernel

@[expose] def ecItem_655 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(206, 2, ⟨50, 54, [56], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (32902095964705449723847515762809513) (0)⟩)]

private theorem hEC_655 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7812 ecItem_655 = true := by
  decide +kernel

@[expose] def ecItem_656 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [32], [3, 5, 7], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_656 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7813 ecItem_656 = true := by
  decide +kernel

@[expose] def ecItem_657 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [48], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_657 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7814 ecItem_657 = true := by
  decide +kernel

@[expose] def ecItem_658 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [16], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_658 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7815 ecItem_658 = true := by
  decide +kernel

@[expose] def ecItem_659 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [40], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_659 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7816 ecItem_659 = true := by
  decide +kernel

@[expose] def ecItem_660 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [56], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_660 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7817 ecItem_660 = true := by
  decide +kernel

@[expose] def ecItem_661 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [24], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_661 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7818 ecItem_661 = true := by
  decide +kernel

@[expose] def ecItem_662 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [20], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 251701630624982318308955583938560), (10, 13069535711321038528351967874383872), (11, 9101128750793929775503933572120576), (13, 9307831927020611593494722536013824), (16, 11058689809139309272062437273632768), (17, 13109891106506884251506587128037376), (18, 15976488784736730683417203245580288), (19, 10884123314073613450327388630024192), (21, 10589790529913861621111645351706624), (23, 16601777015938526127910051037315072), (24, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_662 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7819 ecItem_662 = true := by
  decide +kernel

@[expose] def ecItem_663 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [36], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 251701630624982318308955583938560), (26, 13069535711321038528351967874383872), (27, 9101128750793929775503933572120576), (29, 9307831927020611593494722536013824), (32, 11058689809139309272062437273632768), (33, 13109891106506884251506587128037376), (34, 15976488784736730683417203245580288), (35, 10884123314073613450327388630024192), (37, 10589790529913861621111645351706624), (39, 16601777015938526127910051037315072), (40, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_663 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7820 ecItem_663 = true := by
  decide +kernel

@[expose] def ecItem_664 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [52], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 251701630624982318308955583938560), (42, 13069535711321038528351967874383872), (43, 9101128750793929775503933572120576), (45, 9307831927020611593494722536013824), (48, 11058689809139309272062437273632768), (49, 13109891106506884251506587128037376), (50, 15976488784736730683417203245580288), (51, 10884123314073613450327388630024192), (53, 10589790529913861621111645351706624), (55, 16601777015938526127910051037315072), (56, 15786856731691069290464012501254144)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_664 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7821 ecItem_664 = true := by
  decide +kernel

@[expose] def ecItem_665 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(105, 4, ⟨17, 23, [22], [3, 6], [17, 18, 19, 20, 21, 22, 24], false, true, false, none, .direct (1341815075313402732968526211997670733) (0)⟩)]

private theorem hEC_665 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7822 ecItem_665 = true := by
  decide +kernel

@[expose] def ecItem_666 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(154, 4, ⟨33, 39, [38], [4, 7], [33, 34, 35, 36, 37, 38, 40], false, true, false, none, .direct (1341815075313402732968526211997670733) (0)⟩)]

private theorem hEC_666 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7823 ecItem_666 = true := by
  decide +kernel

@[expose] def ecItem_667 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [21], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_667 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7824 ecItem_667 = true := by
  decide +kernel

@[expose] def ecItem_668 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [37], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_668 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7825 ecItem_668 = true := by
  decide +kernel

@[expose] def ecItem_669 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [53], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_669 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7826 ecItem_669 = true := by
  decide +kernel

@[expose] def ecItem_670 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 2, ⟨33, 34, [38], [4, 7], [33, 38, 39, 40], false, true, false, none, .direct (1003338156028727106482117324305079334) (867349535610241840845626954882)⟩)]

private theorem hEC_670 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7827 ecItem_670 = true := by
  decide +kernel

@[expose] def ecItem_671 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [24], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_671 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7828 ecItem_671 = true := by
  decide +kernel

@[expose] def ecItem_672 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [40], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_672 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7829 ecItem_672 = true := by
  decide +kernel

@[expose] def ecItem_673 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [56], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_673 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7830 ecItem_673 = true := by
  decide +kernel

@[expose] def ecItem_674 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 383455050278901806813611900796928), (9, 10654910113323183230102165063204864), (10, 13239998580206461699522755739779072), (11, 9261768398431208709856323191177216), (13, 9458755343507729193642779515813888), (16, 11178243709423294823153216811696128), (17, 13382702117819969911292038603603968), (18, 16244278795509289588037271743889408), (19, 11067389467301084082995124838072320), (21, 10782662979232630898266219984453632), (23, 16877731733443028379604756281163776), (24, 16052728690140964819076115727384576)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_674 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7831 ecItem_674 = true := by
  decide +kernel

@[expose] def ecItem_675 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 383455050278901806813611900796928), (25, 10654910113323183230102165063204864), (26, 13239998580206461699522755739779072), (27, 9261768398431208709856323191177216), (29, 9458755343507729193642779515813888), (32, 11178243709423294823153216811696128), (33, 13382702117819969911292038603603968), (34, 16244278795509289588037271743889408), (35, 11067389467301084082995124838072320), (37, 10782662979232630898266219984453632), (39, 16877731733443028379604756281163776), (40, 16052728690140964819076115727384576)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_675 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7832 ecItem_675 = true := by
  decide +kernel

@[expose] def ecItem_676 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 383455050278901806813611900796928), (41, 10654910113323183230102165063204864), (42, 13239998580206461699522755739779072), (43, 9261768398431208709856323191177216), (45, 9458755343507729193642779515813888), (48, 11178243709423294823153216811696128), (49, 13382702117819969911292038603603968), (50, 16244278795509289588037271743889408), (51, 11067389467301084082995124838072320), (53, 10782662979232630898266219984453632), (55, 16877731733443028379604756281163776), (56, 16052728690140964819076115727384576)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_676 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7833 ecItem_676 = true := by
  decide +kernel

@[expose] def ecItem_677 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [23], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 228883634149377304857250992488448), (11, 8898565508679564090773917866655744), (13, 9240753709798476220283776604831744), (15, 12238436086319680896908383574032384), (16, 11297259385020952048452471070130176), (17, 12712124375448082712442430132584448), (18, 16507590775836611203127895425810432), (19, 10596772965524389983483268551409664), (21, 10425536834358539857279409604001792), (23, 16682328924637125092863117646364672), (24, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_677 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7834 ecItem_677 = true := by
  decide +kernel

@[expose] def ecItem_678 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [39], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 228883634149377304857250992488448), (27, 8898565508679564090773917866655744), (29, 9240753709798476220283776604831744), (31, 12238436086319680896908383574032384), (32, 11297259385020952048452471070130176), (33, 12712124375448082712442430132584448), (34, 16507590775836611203127895425810432), (35, 10596772965524389983483268551409664), (37, 10425536834358539857279409604001792), (39, 16682328924637125092863117646364672), (40, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_678 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7835 ecItem_678 = true := by
  decide +kernel

@[expose] def ecItem_679 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [55], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 228883634149377304857250992488448), (43, 8898565508679564090773917866655744), (45, 9240753709798476220283776604831744), (47, 12238436086319680896908383574032384), (48, 11297259385020952048452471070130176), (49, 12712124375448082712442430132584448), (50, 16507590775836611203127895425810432), (51, 10596772965524389983483268551409664), (53, 10425536834358539857279409604001792), (55, 16682328924637125092863117646364672), (56, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_679 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7836 ecItem_679 = true := by
  decide +kernel

@[expose] def ecItem_680 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(7, 385738382912516149574831089647616), (25, 10271148560141502217634402766159872), (26, 13173471023516847286682868877623296), (27, 8740900674056764124917015991287808), (29, 9106867938637106867805991653605376), (31, 12638278129156325772491801084559360), (32, 11726976414370368881093115694284800), (33, 13476234788814607038349503495143424), (34, 17387762369032674998521128646868992), (35, 10700556681805173772180482120744960), (39, 16937137930055944801743145571188736), (40, 16291440176650027553965508470505472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_680 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7837 ecItem_680 = true := by
  decide +kernel

@[expose] def ecItem_681 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 55, 56], [(8, 385738382912516149574831089647616), (41, 10271148560141502217634402766159872), (42, 13173471023516847286682868877623296), (43, 8740900674056764124917015991287808), (45, 9106867938637106867805991653605376), (47, 12638278129156325772491801084559360), (48, 11726976414370368881093115694284800), (49, 13476234788814607038349503495143424), (50, 17387762369032674998521128646868992), (51, 10700556681805173772180482120744960), (55, 16937137930055944801743145571188736), (56, 16291440176650027553965508470505472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_681 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7838 ecItem_681 = true := by
  decide +kernel

@[expose] def ecItem_682 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 23, 24], [(6, 385738382912516149574831089647616), (9, 10271148560141502217634402766159872), (10, 13173471023516847286682868877623296), (11, 8740900674056764124917015991287808), (13, 9106867938637106867805991653605376), (15, 12638278129156325772491801084559360), (16, 11726976414370368881093115694284800), (17, 13476234788814607038349503495143424), (18, 17387762369032674998521128646868992), (19, 10700556681805173772180482120744960), (23, 16937137930055944801743145571188736), (24, 16291440176650027553965508470505472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_682 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7839 ecItem_682 = true := by
  decide +kernel

@[expose] def ecItem_683 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 35, 37, 39, 40], [(7, 353083174216045355879146908024832), (25, 10435352596782782080453877342142464), (26, 12886267686077472551496076713000960), (27, 9010333038010507562571139934846976), (29, 8806888835913057846515249360928768), (31, 12835787556923639170809448640806912), (32, 11826786132918626354135500534579200), (33, 13761015838666495305527417603358720), (35, 10985748662263577639816414223138816), (37, 11290007382659496605160773934645248), (39, 16562356719798099495898160922886144), (40, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_683 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7840 ecItem_683 = true := by
  decide +kernel

@[expose] def ecItem_684 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 56], [(8, 353083174216045355879146908024832), (41, 10435352596782782080453877342142464), (42, 12886267686077472551496076713000960), (43, 9010333038010507562571139934846976), (45, 8806888835913057846515249360928768), (47, 12835787556923639170809448640806912), (48, 11826786132918626354135500534579200), (49, 13761015838666495305527417603358720), (51, 10985748662263577639816414223138816), (53, 11290007382659496605160773934645248), (55, 16562356719798099495898160922886144), (56, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_684 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7841 ecItem_684 = true := by
  decide +kernel

@[expose] def ecItem_685 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 24], [(6, 353083174216045355879146908024832), (9, 10435352596782782080453877342142464), (10, 12886267686077472551496076713000960), (11, 9010333038010507562571139934846976), (13, 8806888835913057846515249360928768), (15, 12835787556923639170809448640806912), (16, 11826786132918626354135500534579200), (17, 13761015838666495305527417603358720), (19, 10985748662263577639816414223138816), (21, 11290007382659496605160773934645248), (23, 16562356719798099495898160922886144), (24, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_685 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7842 ecItem_685 = true := by
  decide +kernel

@[expose] def ecItem_686 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(152, 5, ⟨33, 4, [39], [7], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (203477507343924052908457154957104167) (0)⟩)]

private theorem hEC_686 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7843 ecItem_686 = true := by
  decide +kernel

@[expose] def ecItem_687 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 5, ⟨49, 5, [55], [8], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (203477507343924052908457154957104167) (0)⟩)]

private theorem hEC_687 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7844 ecItem_687 = true := by
  decide +kernel

@[expose] def ecItem_688 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(104, 5, ⟨17, 3, [23], [6], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (203477507343924052908457154957104167) (0)⟩)]

private theorem hEC_688 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7845 ecItem_688 = true := by
  decide +kernel

@[expose] def ecItem_689 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [42], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_689 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7846 ecItem_689 = true := by
  decide +kernel

@[expose] def ecItem_690 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [10], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_690 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7847 ecItem_690 = true := by
  decide +kernel

@[expose] def ecItem_691 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [26], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_691 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7848 ecItem_691 = true := by
  decide +kernel

@[expose] def ecItem_692 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [19], [4, 5, 9, 15], [3, 6, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 17, 18, 19, 21, 23, 24], [(6, 253786209129608549257852206710784), (10, 13119539443067849644793822751752192), (11, 9047309111745867320040152199331840), (13, 9301331287886723047035866389151744), (17, 12997256640144276312404533243281408), (18, 16189393228930077077418190395408384), (19, 10801037052892374319041635128705024), (21, 10458850176705073382374717872144384), (23, 16660129731062430618733161673129984), (24, 15867955116863944478549989541281792)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_692 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7849 ecItem_692 = true := by
  decide +kernel

@[expose] def ecItem_693 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [35], [3, 5, 25, 31], [4, 7, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 33, 34, 35, 37, 39, 40], [(7, 253786209129608549257852206710784), (26, 13119539443067849644793822751752192), (27, 9047309111745867320040152199331840), (29, 9301331287886723047035866389151744), (33, 12997256640144276312404533243281408), (34, 16189393228930077077418190395408384), (35, 10801037052892374319041635128705024), (37, 10458850176705073382374717872144384), (39, 16660129731062430618733161673129984), (40, 15867955116863944478549989541281792)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_693 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7850 ecItem_693 = true := by
  decide +kernel

@[expose] def ecItem_694 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [51], [3, 4, 41, 47], [5, 8, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 49, 50, 51, 53, 55, 56], [(8, 253786209129608549257852206710784), (42, 13119539443067849644793822751752192), (43, 9047309111745867320040152199331840), (45, 9301331287886723047035866389151744), (49, 12997256640144276312404533243281408), (50, 16189393228930077077418190395408384), (51, 10801037052892374319041635128705024), (53, 10458850176705073382374717872144384), (55, 16660129731062430618733161673129984), (56, 15867955116863944478549989541281792)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_694 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7851 ecItem_694 = true := by
  decide +kernel

@[expose] def ecItem_695 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 31, 34, 35, 36], [3, 5, 7, 25, 26, 30, 33], [4, 27, 28, 29, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2408114841300088062152033833061894) (424539189152679484749888438236839)⟩)]

private theorem hEC_695 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7852 ecItem_695 = true := by
  decide +kernel

@[expose] def ecItem_696 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 47, 50, 51, 52], [3, 4, 8, 41, 42, 46, 49], [5, 43, 44, 45, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2408114841300088062152033833061894) (424539189152679484749888438236839)⟩)]

private theorem hEC_696 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7853 ecItem_696 = true := by
  decide +kernel

@[expose] def ecItem_697 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 15, 18, 19, 20], [4, 5, 6, 9, 10, 14, 17], [3, 11, 12, 13, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2408114841300088062152033833061894) (424539189152679484749888438236839)⟩)]

private theorem hEC_697 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7854 ecItem_697 = true := by
  decide +kernel

@[expose] def ecItem_698 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (1253256083931881076142400897545791980) (346565112613843115796838128400766085)⟩)]

private theorem hEC_698 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7855 ecItem_698 = true := by
  decide +kernel

@[expose] def ecItem_699 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (1253256083931881076142400897545791980) (346565112613843115796838128400766085)⟩)]

private theorem hEC_699 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7856 ecItem_699 = true := by
  decide +kernel

theorem hEdgeClauseChunk_13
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
    ∀ j, 7807 ≤ j → j < 7857 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7807 + (j - 7807) := by omega
  have hlt : j - 7807 < 50 := by omega
  rw [hsub]
  exact match j - 7807, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7807 ecItem_650 hEC_650 7807 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7808 ecItem_651 hEC_651 7808 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7809 ecItem_652 hEC_652 7809 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7810 ecItem_653 hEC_653 7810 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7811 ecItem_654 hEC_654 7811 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7812 ecItem_655 hEC_655 7812 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7813 ecItem_656 hEC_656 7813 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7814 ecItem_657 hEC_657 7814 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7815 ecItem_658 hEC_658 7815 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7816 ecItem_659 hEC_659 7816 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7817 ecItem_660 hEC_660 7817 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7818 ecItem_661 hEC_661 7818 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7819 ecItem_662 hEC_662 7819 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7820 ecItem_663 hEC_663 7820 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7821 ecItem_664 hEC_664 7821 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7822 ecItem_665 hEC_665 7822 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7823 ecItem_666 hEC_666 7823 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7824 ecItem_667 hEC_667 7824 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7825 ecItem_668 hEC_668 7825 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7826 ecItem_669 hEC_669 7826 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7827 ecItem_670 hEC_670 7827 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7828 ecItem_671 hEC_671 7828 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7829 ecItem_672 hEC_672 7829 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7830 ecItem_673 hEC_673 7830 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7831 ecItem_674 hEC_674 7831 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7832 ecItem_675 hEC_675 7832 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7833 ecItem_676 hEC_676 7833 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7834 ecItem_677 hEC_677 7834 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7835 ecItem_678 hEC_678 7835 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7836 ecItem_679 hEC_679 7836 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7837 ecItem_680 hEC_680 7837 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7838 ecItem_681 hEC_681 7838 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7839 ecItem_682 hEC_682 7839 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7840 ecItem_683 hEC_683 7840 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7841 ecItem_684 hEC_684 7841 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7842 ecItem_685 hEC_685 7842 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7843 ecItem_686 hEC_686 7843 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7844 ecItem_687 hEC_687 7844 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7845 ecItem_688 hEC_688 7845 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7846 ecItem_689 hEC_689 7846 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7847 ecItem_690 hEC_690 7847 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7848 ecItem_691 hEC_691 7848 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7849 ecItem_692 hEC_692 7849 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7850 ecItem_693 hEC_693 7850 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7851 ecItem_694 hEC_694 7851 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7852 ecItem_695 hEC_695 7852 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7853 ecItem_696 hEC_696 7853 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7854 ecItem_697 hEC_697 7854 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7855 ecItem_698 hEC_698 7855 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7856 ecItem_699 hEC_699 7856 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
