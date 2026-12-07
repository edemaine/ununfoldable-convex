module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_650 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(185, 2, ⟨41, 42, [8], [5], [8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (56931692810103743534032862367075840784) (43442334680348208390317923947336)⟩)]

private theorem hEC_650 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11533 ecItem_650 = true := by
  decide +kernel

@[expose] def ecItem_651 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [24], [3, 5, 7, 30], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, none, .base⟩)]

private theorem hEC_651 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11534 ecItem_651 = true := by
  decide +kernel

@[expose] def ecItem_652 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [33], [3, 5, 7, 30], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, some ⟨[23, 24, 26, 27, 29, 31, 33, 34], [(23, 142409166073863977717202944), (24, 255883452936515979063590912), (26, 248333294153132520048164864), (27, 605056537581540254150557696), (29, 601735845548184024779849728), (31, 1171666365128876909175767040), (33, 1167430077680366910867243008), (34, 443734874392038415443951616)]⟩, .base⟩)]

private theorem hEC_652 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11535 ecItem_652 = true := by
  decide +kernel

@[expose] def ecItem_653 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 4, ⟨9, 15, [14], [3, 6], [9, 10, 11, 12, 13, 14], false, true, false, none, .direct (16680946960456998414816422031559993955) (544068111747902798512096819)⟩)]

private theorem hEC_653 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11536 ecItem_653 = true := by
  decide +kernel

@[expose] def ecItem_654 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [38], [3, 4, 8, 37], [5, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_654 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11537 ecItem_654 = true := by
  decide +kernel

@[expose] def ecItem_655 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [47], [3, 4, 8, 37], [5, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_655 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11538 ecItem_655 = true := by
  decide +kernel

@[expose] def ecItem_656 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [25], [3, 5, 30], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34], [(7, 1716713280969510100240695296), (23, 4852800883813577647539726810349568), (24, 4785606202003134770988000028393472), (26, 4748704692801332250838687824216064), (27, 2906813991459083973603875694313472), (29, 2916697761384482293020366961901568), (31, 7445636478684037791792269459718144), (33, 7434571991456535362115317343977472), (34, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_656 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11539 ecItem_656 = true := by
  decide +kernel

@[expose] def ecItem_657 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨4, 1, [25], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_657 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11540 ecItem_657 = true := by
  decide +kernel

@[expose] def ecItem_658 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [25], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 33, 34, 36], [(7, 2674607135707070072839208960), (23, 4862563242238098338961589404696576), (24, 4685573210785995068359687924613120), (26, 4647801603541040118939990263595008), (27, 2958337343698023164765233376919552), (29, 2949121345996545845411430912753664), (30, 6730930401455103057198065758765056), (33, 6802454831512964832139291549237248), (34, 3655644000103658599566919612760064), (36, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_658 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11541 ecItem_658 = true := by
  decide +kernel

@[expose] def ecItem_659 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [33], [3, 5, 7, 24], [4, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 27, 29, 30, 31, 33, 34, 36], [(23, 413035470494256798418075648), (27, 1193783379247775976020508672), (29, 1192337057216139178325049344), (30, 860271264258869687012556800), (31, 885857862963200148360921088), (33, 880761288104938727467384832), (34, 910979923182841356871532544), (36, 911329190223414022771834880)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_659 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11542 ecItem_659 = true := by
  decide +kernel

@[expose] def ecItem_660 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [36], [3, 5, 7, 24], [4, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 27, 29, 30, 31, 33, 34, 36], [(23, 413035470494256798418075648), (27, 1193783379247775976020508672), (29, 1192337057216139178325049344), (30, 860271264258869687012556800), (31, 885857862963200148360921088), (33, 880761288104938727467384832), (34, 910979923182841356871532544), (36, 911329190223414022771834880)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_660 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11543 ecItem_660 = true := by
  decide +kernel

@[expose] def ecItem_661 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [40], [3, 4, 8, 37], [5, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_661 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11544 ecItem_661 = true := by
  decide +kernel

@[expose] def ecItem_662 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(110, 2, ⟨20, 21, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22], false, true, false, none, .direct (56745270893244382660865171630516921560) (5661980727562767218998646296795190236)⟩)]

private theorem hEC_662 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11545 ecItem_662 = true := by
  decide +kernel

@[expose] def ecItem_663 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 1, ⟨37, 39, [38], [5, 8], [37, 38, 40, 41, 42, 43], false, true, false, none, .direct (5303362089866801108372152875580244) (0)⟩)]

private theorem hEC_663 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11546 ecItem_663 = true := by
  decide +kernel

@[expose] def ecItem_664 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 6, ⟨9, 6, [15], [3], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (1145303227540562394537216861826) (0)⟩)]

private theorem hEC_664 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11547 ecItem_664 = true := by
  decide +kernel

@[expose] def ecItem_665 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [22], [4, 6, 9, 16], [3, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_665 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11548 ecItem_665 = true := by
  decide +kernel

@[expose] def ecItem_666 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [40], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_666 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11549 ecItem_666 = true := by
  decide +kernel

@[expose] def ecItem_667 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [9], [4, 5, 14], [3, 6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 20, 22], [(6, 3066036538759832511342182400), (9, 4861780528274279154784557303070720), (10, 4686324634672035466710327159160832), (12, 4648558542102546365371045646434304), (13, 2957890398762805509388506595590144), (15, 2948663745417598233886154834313216), (16, 6729990104543643142063157969682432), (17, 7503598726764470360370364891004928), (20, 3655122251545807122802191166865408), (22, 3658486083017226039038573971243008)]⟩, .base⟩)]

private theorem hEC_667 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11550 ecItem_667 = true := by
  decide +kernel

@[expose] def ecItem_668 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [33], [3, 5, 7], [4, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 26, 27, 29, 30, 31, 33, 34, 36], [(23, 413289062656174178799976448), (26, 542631776119344608416104448), (27, 1194140131014217143538417664), (29, 1192739978695508875731271680), (30, 860922436825084633366396928), (31, 886946722570854711993303040), (33, 881852540456439827904069632), (34, 911151219525807598320222208), (36, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_668 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11551 ecItem_668 = true := by
  decide +kernel

@[expose] def ecItem_669 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [43], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_669 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11552 ecItem_669 = true := by
  decide +kernel

@[expose] def ecItem_670 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 3, ⟨5, 2, [43], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_670 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11553 ecItem_670 = true := by
  decide +kernel

@[expose] def ecItem_671 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 3, ⟨5, 2, [40], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(37, 414361506407587885982154752), (38, 541769316121748091013431296), (40, 544438161902270111046172672), (41, 1195556406311977312489308160), (43, 1194364170995657297274863616), (44, 863723691499882300120760320), (45, 891713507873557088084951040), (47, 886630864564236167189364736), (48, 911774895530229907983433728), (50, 912040073675082465319845888)]⟩, .base⟩)]

private theorem hEC_671 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11554 ecItem_671 = true := by
  decide +kernel

@[expose] def ecItem_672 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [40], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_672 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11555 ecItem_672 = true := by
  decide +kernel

@[expose] def ecItem_673 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [40], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_673 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11556 ecItem_673 = true := by
  decide +kernel

@[expose] def ecItem_674 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [40], [3, 4, 8, 44], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, none, .base⟩)]

private theorem hEC_674 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11557 ecItem_674 = true := by
  decide +kernel

@[expose] def ecItem_675 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [24], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_675 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11558 ecItem_675 = true := by
  decide +kernel

@[expose] def ecItem_676 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [41], [3, 4, 42, 49], [5, 8, 37, 38, 39, 41, 43, 44, 45, 46, 47, 48, 50], false, true, false, some ⟨[8, 37, 38, 41, 43, 44, 45, 47, 48, 50], [(8, 2685257937204232610750922752), (37, 5189061993163494505505909173649408), (38, 5533717218748046147388121976668160), (41, 3128558496755110704365663839846400), (43, 3130619281295760914359875427893248), (44, 7042372949812542394474990772682752), (45, 7001524951997329000915779979313152), (47, 6989283591913342962377440901464064), (48, 3835915097983969991947820776554496), (50, 3834773947507991498534469888901120)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_676 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11559 ecItem_676 = true := by
  decide +kernel

@[expose] def ecItem_677 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [26], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_677 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11560 ecItem_677 = true := by
  decide +kernel

@[expose] def ecItem_678 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [24], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_678 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11561 ecItem_678 = true := by
  decide +kernel

@[expose] def ecItem_679 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [29], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_679 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11562 ecItem_679 = true := by
  decide +kernel

@[expose] def ecItem_680 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [26], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_680 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11563 ecItem_680 = true := by
  decide +kernel

@[expose] def ecItem_681 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 8, ⟨7, 1, [35], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (27865007755960254486528003045) (0)⟩)]

private theorem hEC_681 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11564 ecItem_681 = true := by
  decide +kernel

@[expose] def ecItem_682 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 4, ⟨7, 4, [34], [], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (304342257948888303378906369986) (0)⟩)]

private theorem hEC_682 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11565 ecItem_682 = true := by
  decide +kernel

@[expose] def ecItem_683 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 3, ⟨7, 27, [34], [4], [7, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (639558824367224476429678313446) (0)⟩)]

private theorem hEC_683 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11566 ecItem_683 = true := by
  decide +kernel

@[expose] def ecItem_684 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [10], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_684 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11567 ecItem_684 = true := by
  decide +kernel

@[expose] def ecItem_685 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_685 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11568 ecItem_685 = true := by
  decide +kernel

@[expose] def ecItem_686 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_686 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11569 ecItem_686 = true := by
  decide +kernel

@[expose] def ecItem_687 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [10], [4, 5, 6, 16], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, none, .base⟩)]

private theorem hEC_687 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11570 ecItem_687 = true := by
  decide +kernel

@[expose] def ecItem_688 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [10], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_688 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11571 ecItem_688 = true := by
  decide +kernel

@[expose] def ecItem_689 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [10], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_689 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11572 ecItem_689 = true := by
  decide +kernel

@[expose] def ecItem_690 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 13, ⟨3, 5, [12], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_690 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11573 ecItem_690 = true := by
  decide +kernel

@[expose] def ecItem_691 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [41], [3, 4, 42, 49], [5, 8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 48, 50], [(8, 2536913805536686334738956288), (37, 4861780025891596226446926312112128), (38, 4686324132777702994068798286331904), (40, 4648558040635223159773011598376960), (41, 2957889903063626990000841234055168), (43, 2948663249614098765075643531001856), (44, 6729989582113071036220115274170368), (45, 7503598195586984864509381182488576), (48, 3655121763577535105644453651546112), (50, 3658485595163032722457922447081472)]⟩, .base⟩)]

private theorem hEC_691 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11574 ecItem_691 = true := by
  decide +kernel

@[expose] def ecItem_692 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [41, 48, 49], [3, 4, 8, 37, 38, 40, 42, 44], [5, 41, 43, 45, 46, 48, 49, 50], false, true, false, some ⟨[41, 43, 45, 48, 50], [(41, 257454566026824838738345984), (43, 258153409727877982883676160), (45, 404984363897154895825862656), (48, 263287241623861086977523712), (50, 263279783858600199071989760)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_692 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11575 ecItem_692 = true := by
  decide +kernel

@[expose] def ecItem_693 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [26], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_693 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11576 ecItem_693 = true := by
  decide +kernel

@[expose] def ecItem_694 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [26], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_694 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11577 ecItem_694 = true := by
  decide +kernel

@[expose] def ecItem_695 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [26], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_695 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11578 ecItem_695 = true := by
  decide +kernel

@[expose] def ecItem_696 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [23], [3, 5, 7, 27], [4, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 30, 31, 33, 34, 36], [(23, 2228686682748388414677057536), (24, 2405955162260144180797898752), (26, 2401184468650810995474694144), (30, 2693354532969515593418932224), (31, 2781577257881806384972955648), (33, 2777052044332937852680667136), (34, 2973176112160871431637303296), (36, 2975875148014762392320737280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_696 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11579 ecItem_696 = true := by
  decide +kernel

@[expose] def ecItem_697 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [47], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 43, 44, 45, 47, 48, 50], [(37, 477323335325346431579979776), (38, 642484615385598599922450432), (40, 637774228097577904072818688), (43, 1250804602989910440649162752), (44, 1004156170030071143764852736), (45, 1101258117346857009197088768), (47, 1096766669347144520479801344), (48, 1334919529370423457151451136), (50, 1338129959361419433283158016)]⟩, .base⟩)]

private theorem hEC_697 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11580 ecItem_697 = true := by
  decide +kernel

@[expose] def ecItem_698 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 14, ⟨4, 24, [3], [5, 6], [3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[3, 7, 23, 26, 27, 29, 30, 31, 33, 34, 36], [(3, 25967106826278706945346806021619712), (7, 140618687227503045592487617283470917632), (23, 84000663960963089519278676474194821120), (26, 86314808446112095503308621385639657472), (27, 106482238984205929031635231369668329472), (29, 106460854143083802258387388679388659712), (30, 63764330474114411444428381169855234048), (31, 64197984167398360786200161570711928832), (33, 64331647722825421774577300662711746560), (34, 98760157852048258487352130790655787008), (36, 98772172074217532357673861614298726400)]⟩, .direct (2943579365426155601984474010561718519) (2919870480302221488256867444307280452)⟩)]

private theorem hEC_698 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11581 ecItem_698 = true := by
  decide +kernel

@[expose] def ecItem_699 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [43], [3, 4, 8, 44], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, none, .base⟩)]

private theorem hEC_699 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11582 ecItem_699 = true := by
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
    ∀ j, 11533 ≤ j → j < 11583 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11533 + (j - 11533) := by omega
  have hlt : j - 11533 < 50 := by omega
  rw [hsub]
  exact match j - 11533, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11533 ecItem_650 hEC_650 11533 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11534 ecItem_651 hEC_651 11534 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11535 ecItem_652 hEC_652 11535 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11536 ecItem_653 hEC_653 11536 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11537 ecItem_654 hEC_654 11537 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11538 ecItem_655 hEC_655 11538 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11539 ecItem_656 hEC_656 11539 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11540 ecItem_657 hEC_657 11540 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11541 ecItem_658 hEC_658 11541 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11542 ecItem_659 hEC_659 11542 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11543 ecItem_660 hEC_660 11543 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11544 ecItem_661 hEC_661 11544 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11545 ecItem_662 hEC_662 11545 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11546 ecItem_663 hEC_663 11546 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11547 ecItem_664 hEC_664 11547 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11548 ecItem_665 hEC_665 11548 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11549 ecItem_666 hEC_666 11549 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11550 ecItem_667 hEC_667 11550 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11551 ecItem_668 hEC_668 11551 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11552 ecItem_669 hEC_669 11552 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11553 ecItem_670 hEC_670 11553 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11554 ecItem_671 hEC_671 11554 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11555 ecItem_672 hEC_672 11555 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11556 ecItem_673 hEC_673 11556 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11557 ecItem_674 hEC_674 11557 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11558 ecItem_675 hEC_675 11558 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11559 ecItem_676 hEC_676 11559 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11560 ecItem_677 hEC_677 11560 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11561 ecItem_678 hEC_678 11561 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11562 ecItem_679 hEC_679 11562 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11563 ecItem_680 hEC_680 11563 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11564 ecItem_681 hEC_681 11564 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11565 ecItem_682 hEC_682 11565 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11566 ecItem_683 hEC_683 11566 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11567 ecItem_684 hEC_684 11567 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11568 ecItem_685 hEC_685 11568 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11569 ecItem_686 hEC_686 11569 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11570 ecItem_687 hEC_687 11570 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11571 ecItem_688 hEC_688 11571 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11572 ecItem_689 hEC_689 11572 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11573 ecItem_690 hEC_690 11573 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11574 ecItem_691 hEC_691 11574 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11575 ecItem_692 hEC_692 11575 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11576 ecItem_693 hEC_693 11576 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11577 ecItem_694 hEC_694 11577 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11578 ecItem_695 hEC_695 11578 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11579 ecItem_696 hEC_696 11579 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11580 ecItem_697 hEC_697 11580 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11581 ecItem_698 hEC_698 11581 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11582 ecItem_699 hEC_699 11582 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
