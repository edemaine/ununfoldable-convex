module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1050 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨10, 12, [6], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (175745146147948515898716852179158441836) (5857805728175423720573116530752835546)⟩)]

private theorem hEC_1050 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12529 ecItem_1050 = true := by
  decide +kernel

@[expose] def ecItem_1051 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 2, ⟨26, 28, [7], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (175745146147948515898716852179158441836) (5857805728175423720573116530752835546)⟩)]

private theorem hEC_1051 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12530 ecItem_1051 = true := by
  decide +kernel

@[expose] def ecItem_1052 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [40], [3, 5, 7, 25, 26, 31, 33], [4, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1052 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12531 ecItem_1052 = true := by
  decide +kernel

@[expose] def ecItem_1053 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [56], [3, 4, 8, 41, 42, 47, 49], [5, 43, 44, 45, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1053 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12532 ecItem_1053 = true := by
  decide +kernel

@[expose] def ecItem_1054 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [24], [4, 5, 6, 9, 10, 15, 17], [3, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1054 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12533 ecItem_1054 = true := by
  decide +kernel

@[expose] def ecItem_1055 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [20], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1055 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12534 ecItem_1055 = true := by
  decide +kernel

@[expose] def ecItem_1056 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [36], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1056 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12535 ecItem_1056 = true := by
  decide +kernel

@[expose] def ecItem_1057 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [52], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1057 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12536 ecItem_1057 = true := by
  decide +kernel

@[expose] def ecItem_1058 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [21], [4, 5, 6, 9, 17], [3, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1484757367329012752371180428591104), (13, 2166119436132836772409439774834688), (15, 2689119868722589711024525880066048), (16, 2474751970737298760584256945127424), (18, 2895240344785600305077902595063808), (19, 2067377237751357026709254944325632), (21, 2250529772938469372825225404612608), (23, 3753771374047663412769487400730624), (24, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_1058 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12537 ecItem_1058 = true := by
  decide +kernel

@[expose] def ecItem_1059 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [37], [3, 5, 7, 25, 33], [4, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1484757367329012752371180428591104), (29, 2166119436132836772409439774834688), (31, 2689119868722589711024525880066048), (32, 2474751970737298760584256945127424), (34, 2895240344785600305077902595063808), (35, 2067377237751357026709254944325632), (37, 2250529772938469372825225404612608), (39, 3753771374047663412769487400730624), (40, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_1059 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12538 ecItem_1059 = true := by
  decide +kernel

@[expose] def ecItem_1060 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [53], [3, 4, 8, 41, 49], [5, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1484757367329012752371180428591104), (45, 2166119436132836772409439774834688), (47, 2689119868722589711024525880066048), (48, 2474751970737298760584256945127424), (50, 2895240344785600305077902595063808), (51, 2067377237751357026709254944325632), (53, 2250529772938469372825225404612608), (55, 3753771374047663412769487400730624), (56, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_1060 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12539 ecItem_1060 = true := by
  decide +kernel

@[expose] def ecItem_1061 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [21], [4, 5, 6, 9, 11, 17], [3, 10, 12, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 15, 16, 18, 19, 21, 23, 24], [(10, 1480679363308131224413900338364416), (15, 2680264491782633326920506739261440), (16, 2470790175576611786897898009001984), (18, 2884928722179880662133752849235968), (19, 2069399745824094037295939429859328), (21, 2251796075867075366535930834845696), (23, 3749486822853510800061470265573376), (24, 3511221653240967283884514739224576)]⟩, .base⟩)]

private theorem hEC_1061 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12540 ecItem_1061 = true := by
  decide +kernel

@[expose] def ecItem_1062 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [37], [3, 5, 7, 25, 27, 33], [4, 26, 28, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 31, 32, 34, 35, 37, 39, 40], [(26, 1480679363308131224413900338364416), (31, 2680264491782633326920506739261440), (32, 2470790175576611786897898009001984), (34, 2884928722179880662133752849235968), (35, 2069399745824094037295939429859328), (37, 2251796075867075366535930834845696), (39, 3749486822853510800061470265573376), (40, 3511221653240967283884514739224576)]⟩, .base⟩)]

private theorem hEC_1062 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12541 ecItem_1062 = true := by
  decide +kernel

@[expose] def ecItem_1063 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [53], [3, 4, 8, 41, 43, 49], [5, 42, 44, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 47, 48, 50, 51, 53, 55, 56], [(42, 1480679363308131224413900338364416), (47, 2680264491782633326920506739261440), (48, 2470790175576611786897898009001984), (50, 2884928722179880662133752849235968), (51, 2069399745824094037295939429859328), (53, 2251796075867075366535930834845696), (55, 3749486822853510800061470265573376), (56, 3511221653240967283884514739224576)]⟩, .base⟩)]

private theorem hEC_1063 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12542 ecItem_1063 = true := by
  decide +kernel

@[expose] def ecItem_1064 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [24], [4, 5, 6, 9, 10, 17], [3, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1064 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12543 ecItem_1064 = true := by
  decide +kernel

@[expose] def ecItem_1065 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [40], [3, 5, 7, 25, 26, 33], [4, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1065 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12544 ecItem_1065 = true := by
  decide +kernel

@[expose] def ecItem_1066 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [56], [3, 4, 8, 41, 42, 49], [5, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1066 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12545 ecItem_1066 = true := by
  decide +kernel

@[expose] def ecItem_1067 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4, 7], [], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 2899516323732523613087606725488410624), (8, 9100664405725697179848827670345285632), (41, 9088085776190842439134389293610434560), (42, 8052054995988335131813221195749261312), (43, 8447136536978688875593293647138783232), (45, 8426460540622421889539413614421606400), (47, 8188072714426655392432121934298218496), (48, 8234174675397388748915630641436950528), (49, 8895052818976701566371994862083899392), (50, 7858260725500995928813398053932236800), (51, 8129275536611590003074406168894898176), (53, 8203446868810744949372623433811099648), (55, 8202100368670143471024592303287173120), (56, 8189489006646807764389614898917670912)]⟩, .direct (16632723288829346354531953114926694142) (0)⟩)]

private theorem hEC_1067 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12546 ecItem_1067 = true := by
  decide +kernel

@[expose] def ecItem_1068 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5, 8], [], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 2899516323732524203383417084194062336), (6, 9100664405725697179848827670345285632), (9, 9088085776190842439134389293610434560), (10, 8052054995988335131813221195749261312), (11, 8447136536978688875593293647138783232), (13, 8426460540622421889539413614421606400), (15, 8188072714426655392432121934298218496), (16, 8234174675397388748915630641436950528), (17, 8895052818976701566371994862083899392), (18, 7858260725500994748221777336520933376), (19, 8129275536611590003074406168894898176), (21, 8203446868810744949372623433811099648), (23, 8202100368670144651616213020698476544), (24, 8189489006646808944981235616328974336)]⟩, .direct (16632723288829345722780183178334328648) (0)⟩)]

private theorem hEC_1068 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12547 ecItem_1068 = true := by
  decide +kernel

@[expose] def ecItem_1069 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3, 6], [], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 2898417809440252349827047842612510720), (7, 9111306650766011619326941459206111232), (25, 9098918448420032890895058370826338304), (26, 8051961623240373705374712578636251136), (27, 8447001777419093219630808250598817792), (29, 8431513760306331026217889457808343040), (31, 8198751239065809065829331340221218816), (32, 8244853232815785650102215910646349824), (33, 8893930772911460773199921250658418688), (34, 7857138631331000613304019640865783808), (35, 8129090652328680304327861827042017280), (37, 8203261983981930865797968822666264576), (39, 8200978253971884105852862926573010944), (40, 8188366891532306030909927101544005632)]⟩, .direct (16804299500422218271551175587463353930) (0)⟩)]

private theorem hEC_1069 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12548 ecItem_1069 = true := by
  decide +kernel

@[expose] def ecItem_1070 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 21054977402212389326682851377152000), (9, 182772967398543925727633857188986880), (10, 189468393034888602932345717875802112), (11, 129892641683481617778688960252346368), (13, 130428175086879998129923844558815232), (16, 167138054946272892388379417791954944), (17, 246444838365792775994510356896546816), (18, 309069625649563157608315068421767168), (19, 196934323607037002579003272230600704), (21, 197153594761911338029106553560236032), (23, 312140556766209481137665784091246592), (24, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1070 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12549 ecItem_1070 = true := by
  decide +kernel

@[expose] def ecItem_1071 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 21054977402212389326682851377152000), (25, 182772967398543925727633857188986880), (26, 189468393034888602932345717875802112), (27, 129892641683481617778688960252346368), (29, 130428175086879998129923844558815232), (32, 167138054946272892388379417791954944), (33, 246444838365792775994510356896546816), (34, 309069625649563157608315068421767168), (35, 196934323607037002579003272230600704), (37, 197153594761911338029106553560236032), (39, 312140556766209481137665784091246592), (40, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1071 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12550 ecItem_1071 = true := by
  decide +kernel

@[expose] def ecItem_1072 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 21054977402212389326682851377152000), (41, 182772967398543925727633857188986880), (42, 189468393034888602932345717875802112), (43, 129892641683481617778688960252346368), (45, 130428175086879998129923844558815232), (48, 167138054946272892388379417791954944), (49, 246444838365792775994510356896546816), (50, 309069625649563157608315068421767168), (51, 196934323607037002579003272230600704), (53, 197153594761911338029106553560236032), (55, 312140556766209481137665784091246592), (56, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1072 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12551 ecItem_1072 = true := by
  decide +kernel

@[expose] def ecItem_1073 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11], [4, 5, 6, 12, 14, 20], [3, 9, 10, 11, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11893026924836669386622272811302912), (10, 19935218745047750565077108463239168), (11, 19050360315582927643632197770936320), (15, 17964148997051795713208382161682432), (16, 17741458491454339418755327439405056), (17, 30710126232880953447313057081458688), (18, 31508550559853037256268603998601216), (19, 23320462944126722186201246010966016), (21, 23620092560774362044053898932518912), (23, 31763305663799448892352273099784192), (24, 30673806876718769157257084362817536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1073 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12552 ecItem_1073 = true := by
  decide +kernel

@[expose] def ecItem_1074 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27], [3, 5, 7, 28, 30, 36], [4, 25, 26, 27, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11893026924836669386622272811302912), (26, 19935218745047750565077108463239168), (27, 19050360315582927643632197770936320), (31, 17964148997051795713208382161682432), (32, 17741458491454339418755327439405056), (33, 30710126232880953447313057081458688), (34, 31508550559853037256268603998601216), (35, 23320462944126722186201246010966016), (37, 23620092560774362044053898932518912), (39, 31763305663799448892352273099784192), (40, 30673806876718769157257084362817536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1074 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12553 ecItem_1074 = true := by
  decide +kernel

@[expose] def ecItem_1075 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43], [3, 4, 8, 44, 46, 52], [5, 41, 42, 43, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11893026924836669386622272811302912), (42, 19935218745047750565077108463239168), (43, 19050360315582927643632197770936320), (47, 17964148997051795713208382161682432), (48, 17741458491454339418755327439405056), (49, 30710126232880953447313057081458688), (50, 31508550559853037256268603998601216), (51, 23320462944126722186201246010966016), (53, 23620092560774362044053898932518912), (55, 31763305663799448892352273099784192), (56, 30673806876718769157257084362817536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1075 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12554 ecItem_1075 = true := by
  decide +kernel

@[expose] def ecItem_1076 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [32], [3, 5, 7, 25, 33], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1076 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12555 ecItem_1076 = true := by
  decide +kernel

@[expose] def ecItem_1077 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [48], [3, 4, 8, 41, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1077 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12556 ecItem_1077 = true := by
  decide +kernel

@[expose] def ecItem_1078 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [16], [4, 5, 6, 9, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1078 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12557 ecItem_1078 = true := by
  decide +kernel

@[expose] def ecItem_1079 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [24], [4, 5, 6, 9, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1079 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12558 ecItem_1079 = true := by
  decide +kernel

@[expose] def ecItem_1080 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [40], [3, 5, 7, 25, 33], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1080 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12559 ecItem_1080 = true := by
  decide +kernel

@[expose] def ecItem_1081 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [56], [3, 4, 8, 41, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1081 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12560 ecItem_1081 = true := by
  decide +kernel

@[expose] def ecItem_1082 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [24], [4, 5, 6, 10, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1082 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12561 ecItem_1082 = true := by
  decide +kernel

@[expose] def ecItem_1083 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [56], [3, 4, 8, 42, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1083 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12562 ecItem_1083 = true := by
  decide +kernel

@[expose] def ecItem_1084 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(141, 3, ⟨25, 30, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 7, 26, 31], [(4, 1113584749954755473644158677046788096), (7, 6572576368249182875057384403033391104), (26, 5772687829667346490572833717707866112), (31, 6066322119596682262335775305176711168)]⟩, .direct (125825129934863503279995887375388407645) (136896904965982917156929213422386935647)⟩)]

private theorem hEC_1084 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12563 ecItem_1084 = true := by
  decide +kernel

@[expose] def ecItem_1085 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 3, ⟨41, 46, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 8, 42, 47], [(5, 1113584749954755473644158677046788096), (8, 6572576368249182875057384403033391104), (42, 5772687829667346490572833717707866112), (47, 6066322119596682262335775305176711168)]⟩, .direct (125825129934863503279995887375388407645) (136896904965982917156929213422386935647)⟩)]

private theorem hEC_1085 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12564 ecItem_1085 = true := by
  decide +kernel

@[expose] def ecItem_1086 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14, 19], [4, 5, 6, 9, 10, 15, 17, 18], [3, 11, 12, 14, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1086 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12565 ecItem_1086 = true := by
  decide +kernel

@[expose] def ecItem_1087 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30, 35], [3, 5, 7, 25, 26, 31, 33, 34], [4, 27, 28, 30, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1087 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12566 ecItem_1087 = true := by
  decide +kernel

@[expose] def ecItem_1088 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46, 51], [3, 4, 8, 41, 42, 47, 49, 50], [5, 43, 44, 46, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1088 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12567 ecItem_1088 = true := by
  decide +kernel

@[expose] def ecItem_1089 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [8], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1089 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12568 ecItem_1089 = true := by
  decide +kernel

@[expose] def ecItem_1090 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [6], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1090 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12569 ecItem_1090 = true := by
  decide +kernel

@[expose] def ecItem_1091 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [7], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1091 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12570 ecItem_1091 = true := by
  decide +kernel

@[expose] def ecItem_1092 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [8], [3, 4], [5, 8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1092 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12571 ecItem_1092 = true := by
  decide +kernel

@[expose] def ecItem_1093 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [6], [4, 5], [3, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1093 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12572 ecItem_1093 = true := by
  decide +kernel

@[expose] def ecItem_1094 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [7], [3, 5], [4, 7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1094 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12573 ecItem_1094 = true := by
  decide +kernel

@[expose] def ecItem_1095 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [21], [4, 5, 6, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1409639529369893439153466062667776), (11, 2177604434144939463567447676682240), (13, 2117301972260966787506653131440128), (15, 2569954213962090408379358090625024), (16, 2451773385386188057012619890917376), (18, 2808170243018262253183207420723200), (19, 1951142419683185956911902281957376), (21, 2136797072919918236451599034613760), (23, 3620509652367837753610987263492096), (24, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1095 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12574 ecItem_1095 = true := by
  decide +kernel

@[expose] def ecItem_1096 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [53], [3, 4, 8, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1409639529369893439153466062667776), (43, 2177604434144939463567447676682240), (45, 2117301972260966787506653131440128), (47, 2569954213962090408379358090625024), (48, 2451773385386188057012619890917376), (50, 2808170243018262253183207420723200), (51, 1951142419683185956911902281957376), (53, 2136797072919918236451599034613760), (55, 3620509652367837753610987263492096), (56, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1096 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12575 ecItem_1096 = true := by
  decide +kernel

@[expose] def ecItem_1097 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨25, 31, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (100663743879443789541356674669531370804) (20885618887623149867497366678435359774)⟩)]

private theorem hEC_1097 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12576 ecItem_1097 = true := by
  decide +kernel

@[expose] def ecItem_1098 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 2, ⟨41, 47, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (100663743879443789541356674669531370804) (20885618887623149867497366678435359774)⟩)]

private theorem hEC_1098 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12577 ecItem_1098 = true := by
  decide +kernel

@[expose] def ecItem_1099 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [39], [3, 5, 7, 25], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1099 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12578 ecItem_1099 = true := by
  decide +kernel

theorem hEdgeClauseChunk_21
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
    ∀ j, 12529 ≤ j → j < 12579 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12529 + (j - 12529) := by omega
  have hlt : j - 12529 < 50 := by omega
  rw [hsub]
  exact match j - 12529, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12529 ecItem_1050 hEC_1050 12529 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12530 ecItem_1051 hEC_1051 12530 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12531 ecItem_1052 hEC_1052 12531 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12532 ecItem_1053 hEC_1053 12532 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12533 ecItem_1054 hEC_1054 12533 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12534 ecItem_1055 hEC_1055 12534 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12535 ecItem_1056 hEC_1056 12535 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12536 ecItem_1057 hEC_1057 12536 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12537 ecItem_1058 hEC_1058 12537 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12538 ecItem_1059 hEC_1059 12538 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12539 ecItem_1060 hEC_1060 12539 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12540 ecItem_1061 hEC_1061 12540 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12541 ecItem_1062 hEC_1062 12541 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12542 ecItem_1063 hEC_1063 12542 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12543 ecItem_1064 hEC_1064 12543 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12544 ecItem_1065 hEC_1065 12544 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12545 ecItem_1066 hEC_1066 12545 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12546 ecItem_1067 hEC_1067 12546 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12547 ecItem_1068 hEC_1068 12547 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12548 ecItem_1069 hEC_1069 12548 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12549 ecItem_1070 hEC_1070 12549 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12550 ecItem_1071 hEC_1071 12550 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12551 ecItem_1072 hEC_1072 12551 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12552 ecItem_1073 hEC_1073 12552 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12553 ecItem_1074 hEC_1074 12553 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12554 ecItem_1075 hEC_1075 12554 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12555 ecItem_1076 hEC_1076 12555 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12556 ecItem_1077 hEC_1077 12556 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12557 ecItem_1078 hEC_1078 12557 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12558 ecItem_1079 hEC_1079 12558 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12559 ecItem_1080 hEC_1080 12559 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12560 ecItem_1081 hEC_1081 12560 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12561 ecItem_1082 hEC_1082 12561 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12562 ecItem_1083 hEC_1083 12562 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12563 ecItem_1084 hEC_1084 12563 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12564 ecItem_1085 hEC_1085 12564 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12565 ecItem_1086 hEC_1086 12565 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12566 ecItem_1087 hEC_1087 12566 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12567 ecItem_1088 hEC_1088 12567 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12568 ecItem_1089 hEC_1089 12568 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12569 ecItem_1090 hEC_1090 12569 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12570 ecItem_1091 hEC_1091 12570 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12571 ecItem_1092 hEC_1092 12571 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12572 ecItem_1093 hEC_1093 12572 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12573 ecItem_1094 hEC_1094 12573 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12574 ecItem_1095 hEC_1095 12574 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12575 ecItem_1096 hEC_1096 12575 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12576 ecItem_1097 hEC_1097 12576 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12577 ecItem_1098 hEC_1098 12577 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12578 ecItem_1099 hEC_1099 12578 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
