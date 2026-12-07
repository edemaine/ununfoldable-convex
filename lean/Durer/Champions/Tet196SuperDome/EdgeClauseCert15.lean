module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_750 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_750 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11633 ecItem_750 = true := by
  decide +kernel

@[expose] def ecItem_751 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [15], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_751 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11634 ecItem_751 = true := by
  decide +kernel

@[expose] def ecItem_752 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [23], [3, 5, 28], [4, 7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 34, 36], [(7, 3066036538759832511342182400), (23, 4861780528274279154784557303070720), (24, 4686324634672035466710327159160832), (26, 4648558542102546365371045646434304), (27, 2957890398762805509388506595590144), (29, 2948663745417598233886154834313216), (30, 6729990104543643142063157969682432), (31, 7503598726764470360370364891004928), (34, 3655122251545807122802191166865408), (36, 3658486083017226039038573971243008)]⟩, .base⟩)]

private theorem hEC_752 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11635 ecItem_752 = true := by
  decide +kernel

@[expose] def ecItem_753 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [20], [4, 5, 9, 13, 14, 16, 21], [3, 6, 10, 11, 12, 15, 17, 18, 20, 22], false, true, false, some ⟨[6, 10, 12, 15, 17, 20, 22], [(6, 32653039037857677872988160), (10, 4686323655701189958474881803747328), (12, 4648557565918839018897954761080832), (15, 2948662125271029099903957883420672), (17, 7503597046670585449478515721240576), (20, 3655120914921998135392033002487808), (22, 3658484745442420525181421223936000)]⟩, .base⟩)]

private theorem hEC_753 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11636 ecItem_753 = true := by
  decide +kernel

@[expose] def ecItem_754 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [15], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_754 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11637 ecItem_754 = true := by
  decide +kernel

@[expose] def ecItem_755 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [26], [3, 5, 7, 30], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, none, .base⟩)]

private theorem hEC_755 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11638 ecItem_755 = true := by
  decide +kernel

@[expose] def ecItem_756 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [9], [4, 5, 6, 20], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 19], [(9, 2198315281488664542639554560), (10, 2358015463547888788396048384), (12, 2352707235559013325234765824), (13, 2924822371432049935862726656), (15, 2922988339878193279338020864), (16, 2798088237651751957751136256), (17, 2900847234388044289071382528), (19, 2896126238556021833989095424)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_756 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11639 ecItem_756 = true := by
  decide +kernel

@[expose] def ecItem_757 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [37], [3, 4, 8, 48], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 47], [(37, 2198315281488664542639554560), (38, 2358015463547888788396048384), (40, 2352707235559013325234765824), (41, 2924822371432049935862726656), (43, 2922988339878193279338020864), (44, 2798088237651751957751136256), (45, 2900847234388044289071382528), (47, 2896126238556021833989095424)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_757 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11640 ecItem_757 = true := by
  decide +kernel

@[expose] def ecItem_758 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [33], [3, 5, 7, 23], [4, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_758 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11641 ecItem_758 = true := by
  decide +kernel

@[expose] def ecItem_759 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [33], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 29, 30, 31, 33, 34, 36], [(23, 477323335325346431579979776), (24, 642484615385598599922450432), (26, 637774228097577904072818688), (29, 1250804602989910440649162752), (30, 1004156170030071143764852736), (31, 1101258117346857009197088768), (33, 1096766669347144520479801344), (34, 1334919529370423457151451136), (36, 1338129959361419433283158016)]⟩, .base⟩)]

private theorem hEC_759 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11642 ecItem_759 = true := by
  decide +kernel

@[expose] def ecItem_760 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [34], [3, 5], [4, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 1248586409281363758918139904), (24, 5598575654961342805159118330920960), (26, 5562070911101163068317956202037248), (27, 3116134685264998522193907596394496), (29, 3119195548493085135297347850338304), (30, 7007930737259068647063736423546880), (31, 6956183049535228689509728988954624), (33, 6944059396890576763019532557090816), (34, 3818114632494728037101804854444032), (36, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_760 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11643 ecItem_760 = true := by
  decide +kernel

@[expose] def ecItem_761 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [14, 16], [4, 5, 6, 9, 10, 13, 17, 20], [3, 11, 12, 14, 15, 16, 18, 19, 21], false, true, false, some ⟨[12, 15, 16, 19], [(12, 1407536168540200268246024192), (15, 1544136770657531941745590272), (16, 1136333234481342052797775872), (19, 1184607690293136067783557120)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_761 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11644 ecItem_761 = true := by
  decide +kernel

@[expose] def ecItem_762 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [42, 44], [3, 4, 8, 37, 41, 48, 49], [5, 38, 39, 40, 42, 43, 44, 45, 46, 47], false, true, false, some ⟨[38, 40, 43, 44, 45, 47], [(38, 1395386353187999481065373696), (40, 1395974761643370132520566784), (43, 1538358039651878775629545472), (44, 1096676037394812427667767296), (45, 1144211255369043717589565440), (47, 1143230027966821935284748288)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_762 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11645 ecItem_762 = true := by
  decide +kernel

@[expose] def ecItem_763 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 5, ⟨7, 34, [35], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .direct (1923662914894014146412537735004) (0)⟩)]

private theorem hEC_763 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11646 ecItem_763 = true := by
  decide +kernel

@[expose] def ecItem_764 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [48], [3, 4], [5, 8, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 1248586409281363758918139904), (38, 5598575654961342805159118330920960), (40, 5562070911101163068317956202037248), (41, 3116134685264998522193907596394496), (43, 3119195548493085135297347850338304), (44, 7007930737259068647063736423546880), (45, 6956183049535228689509728988954624), (47, 6944059396890576763019532557090816), (48, 3818114632494728037101804854444032), (50, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_764 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11647 ecItem_764 = true := by
  decide +kernel

@[expose] def ecItem_765 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [50], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(37, 520768363009527091040354304), (38, 684418524219560264462237696), (40, 678936924968658068001783808), (41, 1252237341363939291701444608), (43, 1250680334461640093590355968), (44, 1102406218317304389890473984), (45, 1202854830058415492335403008), (47, 1198100562595451139751149568), (48, 1388910440483044002491269120), (50, 1392369669389716614646071296)]⟩, .base⟩)]

private theorem hEC_765 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11648 ecItem_765 = true := by
  decide +kernel

@[expose] def ecItem_766 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [50], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 47, 50], [(37, 512521022818138268008185856), (38, 675525369985820693759000576), (40, 670197740038849596043034624), (41, 1244391487559362020124917760), (43, 1242729854710316781927399424), (44, 1092125266910144061262266368), (45, 1192488598164393828707991552), (47, 1187761161318800232919597056), (50, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_766 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11649 ecItem_766 = true := by
  decide +kernel

@[expose] def ecItem_767 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [13, 14, 16], [4, 5, 6, 9, 20, 21], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19], false, true, false, some ⟨[10, 12, 13, 15, 16, 17, 19], [(10, 1618527507353451183795601408), (12, 1618283993977987843261202432), (13, 1718652680934476177599365120), (15, 1719703300735325018706149376), (16, 1376528475040854879424741376), (17, 1427747111103720373656485888), (19, 1426516441685989999375286272)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_767 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11650 ecItem_767 = true := by
  decide +kernel

@[expose] def ecItem_768 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [13, 14, 16, 20], [4, 5, 6, 9, 10, 21], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20], false, true, false, some ⟨[12, 13, 15, 16, 17, 19, 20], [(12, 1641690832857980056947916800), (13, 1740447305918175306282172416), (15, 1741530924399156088463687680), (16, 1407568535386009667580723200), (17, 1459285438728149420222709760), (19, 1458021026522763519791726592), (20, 1683554329896936165171265536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_768 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11651 ecItem_768 = true := by
  decide +kernel

@[expose] def ecItem_769 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [33], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(23, 520768363009527091040354304), (24, 684418524219560264462237696), (26, 678936924968658068001783808), (27, 1252237341363939291701444608), (29, 1250680334461640093590355968), (30, 1102406218317304389890473984), (31, 1202854830058415492335403008), (33, 1198100562595451139751149568), (34, 1388910440483044002491269120), (36, 1392369669389716614646071296)]⟩, .base⟩)]

private theorem hEC_769 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11652 ecItem_769 = true := by
  decide +kernel

@[expose] def ecItem_770 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 7, ⟨8, 44, [49], [5], [8, 37, 38, 39, 40, 41, 42, 43, 48, 49, 50], false, true, false, none, .direct (1047070656187831491786929430025) (0)⟩)]

private theorem hEC_770 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11653 ecItem_770 = true := by
  decide +kernel

@[expose] def ecItem_771 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [19], [4, 5, 6], [3, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 12, 13, 15, 16, 17, 19, 20, 22], [(9, 413289062656174178799976448), (12, 542631776119344608416104448), (13, 1194140131014217143538417664), (15, 1192739978695508875731271680), (16, 860922436825084633366396928), (17, 886946722570854711993303040), (19, 881852540456439827904069632), (20, 911151219525807598320222208), (22, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_771 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11654 ecItem_771 = true := by
  decide +kernel

@[expose] def ecItem_772 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [19], [4, 5, 6, 10], [3, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 13, 15, 16, 17, 19, 20, 22], [(9, 413035470494256798418075648), (13, 1193783379247775976020508672), (15, 1192337057216139178325049344), (16, 860271264258869687012556800), (17, 885857862963200148360921088), (19, 880761288104938727467384832), (20, 910979923182841356871532544), (22, 911329190223414022771834880)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_772 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11655 ecItem_772 = true := by
  decide +kernel

@[expose] def ecItem_773 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [24], [3, 5, 23, 28, 30, 31], [4, 7, 24, 25, 26, 27, 29, 34, 35, 36], false, true, false, some ⟨[7, 24, 26, 27, 29, 34, 36], [(7, 122042944138509987302342656), (24, 4686323693176748974238825441132544), (26, 4648557602115441457014440124743680), (27, 2957888772752576177764529810178048), (29, 2948662115295794291799386709032960), (34, 3655120912285673635647300185358336), (36, 3658484742767955652682036998569984)]⟩, .base⟩)]

private theorem hEC_773 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11656 ecItem_773 = true := by
  decide +kernel

@[expose] def ecItem_774 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [13, 14, 16, 21], [4, 5, 6, 9, 10, 17, 20], [3, 11, 12, 13, 14, 15, 16, 18, 19, 21], false, true, false, some ⟨[12, 13, 15, 16, 19], [(12, 1678745478218959096071061504), (13, 1773209910018468858342408192), (15, 1774382109085111605325201408), (16, 1465085749471287852249645056), (19, 1516794181356461466755006464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_774 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11657 ecItem_774 = true := by
  decide +kernel

@[expose] def ecItem_775 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [19], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 15, 16, 17, 19, 20, 22], [(9, 477323335325346431579979776), (10, 642484615385598599922450432), (12, 637774228097577904072818688), (15, 1250804602989910440649162752), (16, 1004156170030071143764852736), (17, 1101258117346857009197088768), (19, 1096766669347144520479801344), (20, 1334919529370423457151451136), (22, 1338129959361419433283158016)]⟩, .base⟩)]

private theorem hEC_775 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11658 ecItem_775 = true := by
  decide +kernel

@[expose] def ecItem_776 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [48], [3, 4, 37, 41, 42, 44, 49], [5, 8, 38, 39, 40, 43, 45, 46, 48, 50], false, true, false, some ⟨[8, 38, 40, 43, 45, 48, 50], [(8, 32653039037857677872988160), (38, 4686323655701189958474881803747328), (40, 4648557565918839018897954761080832), (43, 2948662125271029099903957883420672), (45, 7503597046670585449478515721240576), (48, 3655120914921998135392033002487808), (50, 3658484745442420525181421223936000)]⟩, .base⟩)]

private theorem hEC_776 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11659 ecItem_776 = true := by
  decide +kernel

@[expose] def ecItem_777 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [14, 16], [4, 5, 6, 9, 13, 20, 21], [3, 10, 11, 12, 14, 15, 16, 17, 18, 19], false, true, false, some ⟨[10, 12, 15, 16, 17, 19], [(10, 1395386353187999481065373696), (12, 1395974761643370132520566784), (15, 1538358039651878775629545472), (16, 1096676037394812427667767296), (17, 1144211255369043717589565440), (19, 1143230027966821935284748288)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_777 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11660 ecItem_777 = true := by
  decide +kernel

@[expose] def ecItem_778 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [37], [3, 4, 8, 44], [5, 37, 38, 39, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 41, 43, 45, 47, 48, 50], [(37, 1920206133849108546406318080), (38, 2673949310404839919165898752), (41, 2409523058081181265179967488), (43, 2408367987497278310335905792), (45, 2614015839296797446047268864), (47, 2609329926514259281825497088), (48, 2226765109251429127189168128), (50, 2226953063368884424991047680)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_778 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11661 ecItem_778 = true := by
  decide +kernel

@[expose] def ecItem_779 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [29], [3, 5, 7], [4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_779 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11662 ecItem_779 = true := by
  decide +kernel

@[expose] def ecItem_780 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [33], [3, 5, 7], [4, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_780 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11663 ecItem_780 = true := by
  decide +kernel

@[expose] def ecItem_781 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [15], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_781 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11664 ecItem_781 = true := by
  decide +kernel

@[expose] def ecItem_782 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [22], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_782 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11665 ecItem_782 = true := by
  decide +kernel

@[expose] def ecItem_783 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [16], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2708960283133169790481334272), (9, 4982703369706666360251063126196224), (10, 4885521862977260732774282480844800), (12, 4849910684555840714648576256376832), (13, 2989913817332030957585233178787840), (15, 2997848510865109672084617176285184), (16, 6691962454965443756649177673629696), (17, 6587478591087690317869754555039744), (19, 6576188508707386006005626653638656), (20, 3650729856326198143228069172740096), (22, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_783 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11666 ecItem_783 = true := by
  decide +kernel

@[expose] def ecItem_784 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 1, ⟨8, 37, [42], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (4231481918066747186016456249476) (0)⟩)]

private theorem hEC_784 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11667 ecItem_784 = true := by
  decide +kernel

@[expose] def ecItem_785 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 17, 19, 20, 22], [(6, 1709593161692909819362541568), (9, 4830783593467082881513794790490112), (10, 4768128106026230283745186195439616), (12, 4731051807532710093965662210752512), (13, 2902036708395062766413461585920000), (15, 2903002770285855674425173648343040), (17, 7458783231801947929190936581505024), (19, 7447650014255023919232212004765696), (20, 3589683907876772862654462612733952), (22, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_785 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11668 ecItem_785 = true := by
  decide +kernel

@[expose] def ecItem_786 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [34], [3, 5, 30], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34], [(7, 1716713280969510100240695296), (23, 4852800883813577647539726810349568), (24, 4785606202003134770988000028393472), (26, 4748704692801332250838687824216064), (27, 2906813991459083973603875694313472), (29, 2916697761384482293020366961901568), (31, 7445636478684037791792269459718144), (33, 7434571991456535362115317343977472), (34, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_786 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11669 ecItem_786 = true := by
  decide +kernel

@[expose] def ecItem_787 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [27], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34, 36], [(7, 1709593161692909819362541568), (23, 4830783593467082881513794790490112), (24, 4768128106026230283745186195439616), (26, 4731051807532710093965662210752512), (27, 2902036708395062766413461585920000), (29, 2903002770285855674425173648343040), (31, 7458783231801947929190936581505024), (33, 7447650014255023919232212004765696), (34, 3589683907876772862654462612733952), (36, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_787 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11670 ecItem_787 = true := by
  decide +kernel

@[expose] def ecItem_788 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 2, ⟨8, 42, [48], [5], [8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (592226944653131188442533179727) (0)⟩)]

private theorem hEC_788 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11671 ecItem_788 = true := by
  decide +kernel

@[expose] def ecItem_789 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [29], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_789 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11672 ecItem_789 = true := by
  decide +kernel

@[expose] def ecItem_790 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [20], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 17, 19, 20, 22], [(6, 1709593161692909819362541568), (9, 4830783593467082881513794790490112), (10, 4768128106026230283745186195439616), (12, 4731051807532710093965662210752512), (13, 2902036708395062766413461585920000), (15, 2903002770285855674425173648343040), (17, 7458783231801947929190936581505024), (19, 7447650014255023919232212004765696), (20, 3589683907876772862654462612733952), (22, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_790 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11673 ecItem_790 = true := by
  decide +kernel

@[expose] def ecItem_791 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_791 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11674 ecItem_791 = true := by
  decide +kernel

@[expose] def ecItem_792 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [9, 16], [4, 5], [3, 6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 19, 20, 22], [(6, 5191259635883456166587531264), (9, 5189064426917595644127860406353920), (10, 5533719713748852868393330850922496), (13, 3128560840649186796503425406205952), (15, 3130621624068111828423194387152896), (16, 7042375480856817060590289774706688), (17, 7001527480897273431397758222204928), (19, 6989286120170672004621654776872960), (20, 3835917460917303036207198577360896), (22, 3834776310274763702405553417355264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_792 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11675 ecItem_792 = true := by
  decide +kernel

@[expose] def ecItem_793 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [23], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34, 36], [(7, 1709593161692909819362541568), (23, 4830783593467082881513794790490112), (24, 4768128106026230283745186195439616), (26, 4731051807532710093965662210752512), (27, 2902036708395062766413461585920000), (29, 2903002770285855674425173648343040), (31, 7458783231801947929190936581505024), (33, 7447650014255023919232212004765696), (34, 3589683907876772862654462612733952), (36, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_793 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11676 ecItem_793 = true := by
  decide +kernel

@[expose] def ecItem_794 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 2, ⟨6, 9, [20], [3], [6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (694768692397925651801923085991) (0)⟩)]

private theorem hEC_794 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11677 ecItem_794 = true := by
  decide +kernel

@[expose] def ecItem_795 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [22], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 17, 19, 20, 22], [(9, 141817395965418280134377472), (10, 255874550587928593920163840), (12, 248441065731899063409836032), (13, 602634156701975502387150848), (15, 599223862729871219077677056), (17, 1168071496237445018005012480), (19, 1163808897357921895902609408), (20, 442618904376862650541277184), (22, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_795 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11678 ecItem_795 = true := by
  decide +kernel

@[expose] def ecItem_796 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [43], [3, 4, 8], [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_796 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11679 ecItem_796 = true := by
  decide +kernel

@[expose] def ecItem_797 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [40], [3, 4, 8], [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_797 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11680 ecItem_797 = true := by
  decide +kernel

@[expose] def ecItem_798 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 2, ⟨7, 28, [35], [4], [7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (2313754115382491088193496331575) (0)⟩)]

private theorem hEC_798 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11681 ecItem_798 = true := by
  decide +kernel

@[expose] def ecItem_799 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 1, ⟨8, 37, [49], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (1425336800755612832593045147069) (0)⟩)]

private theorem hEC_799 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11682 ecItem_799 = true := by
  decide +kernel

theorem hEdgeClauseChunk_15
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
    ∀ j, 11633 ≤ j → j < 11683 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11633 + (j - 11633) := by omega
  have hlt : j - 11633 < 50 := by omega
  rw [hsub]
  exact match j - 11633, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11633 ecItem_750 hEC_750 11633 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11634 ecItem_751 hEC_751 11634 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11635 ecItem_752 hEC_752 11635 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11636 ecItem_753 hEC_753 11636 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11637 ecItem_754 hEC_754 11637 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11638 ecItem_755 hEC_755 11638 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11639 ecItem_756 hEC_756 11639 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11640 ecItem_757 hEC_757 11640 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11641 ecItem_758 hEC_758 11641 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11642 ecItem_759 hEC_759 11642 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11643 ecItem_760 hEC_760 11643 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11644 ecItem_761 hEC_761 11644 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11645 ecItem_762 hEC_762 11645 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11646 ecItem_763 hEC_763 11646 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11647 ecItem_764 hEC_764 11647 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11648 ecItem_765 hEC_765 11648 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11649 ecItem_766 hEC_766 11649 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11650 ecItem_767 hEC_767 11650 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11651 ecItem_768 hEC_768 11651 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11652 ecItem_769 hEC_769 11652 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11653 ecItem_770 hEC_770 11653 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11654 ecItem_771 hEC_771 11654 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11655 ecItem_772 hEC_772 11655 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11656 ecItem_773 hEC_773 11656 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11657 ecItem_774 hEC_774 11657 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11658 ecItem_775 hEC_775 11658 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11659 ecItem_776 hEC_776 11659 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11660 ecItem_777 hEC_777 11660 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11661 ecItem_778 hEC_778 11661 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11662 ecItem_779 hEC_779 11662 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11663 ecItem_780 hEC_780 11663 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11664 ecItem_781 hEC_781 11664 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11665 ecItem_782 hEC_782 11665 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11666 ecItem_783 hEC_783 11666 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11667 ecItem_784 hEC_784 11667 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11668 ecItem_785 hEC_785 11668 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11669 ecItem_786 hEC_786 11669 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11670 ecItem_787 hEC_787 11670 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11671 ecItem_788 hEC_788 11671 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11672 ecItem_789 hEC_789 11672 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11673 ecItem_790 hEC_790 11673 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11674 ecItem_791 hEC_791 11674 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11675 ecItem_792 hEC_792 11675 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11676 ecItem_793 hEC_793 11676 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11677 ecItem_794 hEC_794 11677 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11678 ecItem_795 hEC_795 11678 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11679 ecItem_796 hEC_796 11679 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11680 ecItem_797 hEC_797 11680 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11681 ecItem_798 hEC_798 11681 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11682 ecItem_799 hEC_799 11682 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
