module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_500 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [34], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(25, 13136656618974943322152200591900672), (26, 21089171939422911904906812407676928), (27, 20031181817514987794349305320439808), (29, 19635819985191855280490249805889536), (32, 18816550032081594120530232441044992), (33, 31343683706400481719764912730800128), (34, 32959249140231323389067482875559936), (35, 24514682586129713920319220634091520), (37, 24947044190225132135472085677899776), (39, 33211158007819957151571992960303104), (40, 32247453325471933683817594497269760)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_500 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11979 ecItem_500 = true := by
  decide +kernel

@[expose] def ecItem_501 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 8, ⟨7, 34, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, true, none, .direct (122101489335688839537435996012080905081) (89091392407609559126427212651283532046)⟩)]

private theorem hEC_501 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11980 ecItem_501 = true := by
  decide +kernel

@[expose] def ecItem_502 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 8, ⟨8, 50, [5], [3], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (122102349108862872724109167513869262558) (89074879524509900441532539545384146030)⟩)]

private theorem hEC_502 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11981 ecItem_502 = true := by
  decide +kernel

@[expose] def ecItem_503 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 9, ⟨6, 18, [3], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (122136385781179910395989506604252578808) (89017435685670844672928167822642360055)⟩)]

private theorem hEC_503 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11982 ecItem_503 = true := by
  decide +kernel

@[expose] def ecItem_504 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(114, 4, ⟨18, 6, [17], [3], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (21916766170262697458687919009460102202) (5180147353756931009009138121407983)⟩)]

private theorem hEC_504 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11983 ecItem_504 = true := by
  decide +kernel

@[expose] def ecItem_505 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 4, ⟨34, 7, [33], [4], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (21916766170262697458687919009460102202) (5180147353756931009009138121407983)⟩)]

private theorem hEC_505 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11984 ecItem_505 = true := by
  decide +kernel

@[expose] def ecItem_506 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(229, 4, ⟨50, 8, [49], [5], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (21916766170262697458687919009460102202) (5180147353756931009009138121407983)⟩)]

private theorem hEC_506 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11985 ecItem_506 = true := by
  decide +kernel

@[expose] def ecItem_507 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 1, ⟨42, 45, [48], [5, 8, 41], [42, 43, 44, 46, 47, 48], false, true, false, none, .direct (19102207750321289002044096320550061) (0)⟩)]

private theorem hEC_507 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11986 ecItem_507 = true := by
  decide +kernel

@[expose] def ecItem_508 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 1, ⟨10, 13, [16], [3, 6, 9], [10, 11, 12, 14, 15, 16], false, true, false, none, .direct (19102207750321289002044096320550061) (0)⟩)]

private theorem hEC_508 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11987 ecItem_508 = true := by
  decide +kernel

@[expose] def ecItem_509 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨26, 29, [32], [4, 7, 25], [26, 27, 28, 30, 31, 32], false, true, false, none, .direct (19102207750321289002044096320550061) (0)⟩)]

private theorem hEC_509 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11988 ecItem_509 = true := by
  decide +kernel

@[expose] def ecItem_510 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 21054977402212389326682851377152000), (41, 182772967398543925727633857188986880), (42, 189468393034888602932345717875802112), (43, 129892641683481617778688960252346368), (45, 130428175086879998129923844558815232), (48, 167138054946272892388379417791954944), (49, 246444838365792775994510356896546816), (50, 309069625649563157608315068421767168), (51, 196934323607037002579003272230600704), (53, 197153594761911338029106553560236032), (55, 312140556766209481137665784091246592), (56, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_510 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11989 ecItem_510 = true := by
  decide +kernel

@[expose] def ecItem_511 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 21054977402212389326682851377152000), (9, 182772967398543925727633857188986880), (10, 189468393034888602932345717875802112), (11, 129892641683481617778688960252346368), (13, 130428175086879998129923844558815232), (16, 167138054946272892388379417791954944), (17, 246444838365792775994510356896546816), (18, 309069625649563157608315068421767168), (19, 196934323607037002579003272230600704), (21, 197153594761911338029106553560236032), (23, 312140556766209481137665784091246592), (24, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_511 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11990 ecItem_511 = true := by
  decide +kernel

@[expose] def ecItem_512 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 21054977402212389326682851377152000), (25, 182772967398543925727633857188986880), (26, 189468393034888602932345717875802112), (27, 129892641683481617778688960252346368), (29, 130428175086879998129923844558815232), (32, 167138054946272892388379417791954944), (33, 246444838365792775994510356896546816), (34, 309069625649563157608315068421767168), (35, 196934323607037002579003272230600704), (37, 197153594761911338029106553560236032), (39, 312140556766209481137665784091246592), (40, 301085704405413269634101592807440384)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_512 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11991 ecItem_512 = true := by
  decide +kernel

@[expose] def ecItem_513 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 1, ⟨18, 24, [17], [3, 6], [17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (170202868268949246055670620860207272162) (1522075679158415035494004901421828)⟩)]

private theorem hEC_513 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11992 ecItem_513 = true := by
  decide +kernel

@[expose] def ecItem_514 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 1, ⟨34, 40, [33], [4, 7], [33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (170202868268949246055670620860207272162) (1522075679158415035494004901421828)⟩)]

private theorem hEC_514 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11993 ecItem_514 = true := by
  decide +kernel

@[expose] def ecItem_515 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(234, 1, ⟨50, 56, [49], [5, 8], [49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (170202868268949246055670620860207272162) (1522075679158415035494004901421828)⟩)]

private theorem hEC_515 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11994 ecItem_515 = true := by
  decide +kernel

@[expose] def ecItem_516 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 2, ⟨42, 44, [48], [5, 8, 41], [42, 43, 45, 46, 47, 48], false, true, false, none, .direct (43512859032067040564364802174494405) (0)⟩)]

private theorem hEC_516 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11995 ecItem_516 = true := by
  decide +kernel

@[expose] def ecItem_517 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨10, 12, [16], [3, 6, 9], [10, 11, 13, 14, 15, 16], false, true, false, none, .direct (43512859032067040564364802174494405) (0)⟩)]

private theorem hEC_517 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11996 ecItem_517 = true := by
  decide +kernel

@[expose] def ecItem_518 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 2, ⟨26, 28, [32], [4, 7, 25], [26, 27, 29, 30, 31, 32], false, true, false, none, .direct (43512859032067040564364802174494405) (0)⟩)]

private theorem hEC_518 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11997 ecItem_518 = true := by
  decide +kernel

@[expose] def ecItem_519 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [51], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(8, 8060918442501366206443216972021760), (42, 173582929506316242702270065323016192), (43, 115188535384289799526524958088888320), (45, 116303010570729139509135155077840896), (48, 155592549204793981414888502621896704), (49, 218936654918153847113374634375905280), (50, 281065722321858718398905854835294208), (51, 176804892271265327116583807433572352), (53, 176453526394367849079796257454555136), (55, 283938330657303093358131621465686016), (56, 273592839706861187887039761533108224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_519 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11998 ecItem_519 = true := by
  decide +kernel

@[expose] def ecItem_520 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [19], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(6, 8060918442501366206443216972021760), (10, 173582929506316242702270065323016192), (11, 115188535384289799526524958088888320), (13, 116303010570729139509135155077840896), (16, 155592549204793981414888502621896704), (17, 218936654918153847113374634375905280), (18, 281065722321858718398905854835294208), (19, 176804892271265327116583807433572352), (21, 176453526394367849079796257454555136), (23, 283938330657303093358131621465686016), (24, 273592839706861187887039761533108224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_520 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11999 ecItem_520 = true := by
  decide +kernel

@[expose] def ecItem_521 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [35], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(7, 8060918442501366206443216972021760), (26, 173582929506316242702270065323016192), (27, 115188535384289799526524958088888320), (29, 116303010570729139509135155077840896), (32, 155592549204793981414888502621896704), (33, 218936654918153847113374634375905280), (34, 281065722321858718398905854835294208), (35, 176804892271265327116583807433572352), (37, 176453526394367849079796257454555136), (39, 283938330657303093358131621465686016), (40, 273592839706861187887039761533108224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_521 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12000 ecItem_521 = true := by
  decide +kernel

@[expose] def ecItem_522 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 6, ⟨6, 3, [10], [9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (269124605730596494668533037780961089) (0)⟩)]

private theorem hEC_522 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12001 ecItem_522 = true := by
  decide +kernel

@[expose] def ecItem_523 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 5, ⟨7, 4, [26], [25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (269124605730596494668533037780961089) (0)⟩)]

private theorem hEC_523 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12002 ecItem_523 = true := by
  decide +kernel

@[expose] def ecItem_524 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 5, ⟨8, 5, [42], [41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (269124605730596494668533037780961089) (0)⟩)]

private theorem hEC_524 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12003 ecItem_524 = true := by
  decide +kernel

@[expose] def ecItem_525 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 2, ⟨18, 22, [17], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (136275500548031536614263632158028008427) (93648530522782874656167202290398521)⟩)]

private theorem hEC_525 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12004 ecItem_525 = true := by
  decide +kernel

@[expose] def ecItem_526 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 2, ⟨34, 38, [33], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (136275500548031536614263632158028008427) (93648530522782874656167202290398521)⟩)]

private theorem hEC_526 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12005 ecItem_526 = true := by
  decide +kernel

@[expose] def ecItem_527 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(233, 2, ⟨50, 54, [49], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (136275500548031536614263632158028008427) (93648530522782874656167202290398521)⟩)]

private theorem hEC_527 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12006 ecItem_527 = true := by
  decide +kernel

@[expose] def ecItem_528 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [26], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_528 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12007 ecItem_528 = true := by
  decide +kernel

@[expose] def ecItem_529 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [42], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_529 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12008 ecItem_529 = true := by
  decide +kernel

@[expose] def ecItem_530 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [10], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_530 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12009 ecItem_530 = true := by
  decide +kernel

@[expose] def ecItem_531 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 3, ⟨6, 10, [18], [3], [6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_531 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12010 ecItem_531 = true := by
  decide +kernel

@[expose] def ecItem_532 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 2, ⟨7, 26, [34], [4], [7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_532 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12011 ecItem_532 = true := by
  decide +kernel

@[expose] def ecItem_533 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 2, ⟨8, 42, [50], [5], [8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_533 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12012 ecItem_533 = true := by
  decide +kernel

@[expose] def ecItem_534 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 9, ⟨7, 33, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (132077172282991243273910510150036230855) (7292343695487763613518283539932119077)⟩)]

private theorem hEC_534 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12013 ecItem_534 = true := by
  decide +kernel

@[expose] def ecItem_535 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 9, ⟨8, 49, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (132077172282991243273910510150036230855) (7292343695487763613518283539932119077)⟩)]

private theorem hEC_535 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12014 ecItem_535 = true := by
  decide +kernel

@[expose] def ecItem_536 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 10, ⟨6, 17, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (132077172282991243273910510150036230855) (7292343695487763613518283539932119077)⟩)]

private theorem hEC_536 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12015 ecItem_536 = true := by
  decide +kernel

@[expose] def ecItem_537 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(114, 4, ⟨18, 6, [20], [3], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1863088433793727090878147812703205410) (0)⟩)]

private theorem hEC_537 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12016 ecItem_537 = true := by
  decide +kernel

@[expose] def ecItem_538 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 4, ⟨34, 7, [36], [4], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1863088433793727090878147812703205410) (0)⟩)]

private theorem hEC_538 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12017 ecItem_538 = true := by
  decide +kernel

@[expose] def ecItem_539 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(229, 4, ⟨50, 8, [52], [5], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1863088433793727090878147812703205410) (0)⟩)]

private theorem hEC_539 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12018 ecItem_539 = true := by
  decide +kernel

@[expose] def ecItem_540 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(104, 0, ⟨15, 3, [10], [6, 9], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (5061719020163048628467253687815277147) (8791237922659273552639402019751714)⟩)]

private theorem hEC_540 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12019 ecItem_540 = true := by
  decide +kernel

@[expose] def ecItem_541 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 5, ⟨34, 36, [40], [4, 7, 33], [34, 35, 37, 38, 39, 40], false, true, false, none, .direct (16088449402355223671796970503934880) (0)⟩)]

private theorem hEC_541 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12020 ecItem_541 = true := by
  decide +kernel

@[expose] def ecItem_542 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(231, 5, ⟨50, 52, [56], [5, 8, 49], [50, 51, 53, 54, 55, 56], false, true, false, none, .direct (16088449402355223671796970503934880) (0)⟩)]

private theorem hEC_542 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12021 ecItem_542 = true := by
  decide +kernel

@[expose] def ecItem_543 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 5, ⟨18, 20, [24], [3, 6, 17], [18, 19, 21, 22, 23, 24], false, true, false, none, .direct (16088449402355223671796970503934880) (0)⟩)]

private theorem hEC_543 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12022 ecItem_543 = true := by
  decide +kernel

@[expose] def ecItem_544 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [10], [4, 5], [3, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 21657074577115119692990735492055040), (9, 180503991178673336882700829346234368), (10, 196332706573885926893064926747688960), (11, 128537216210972718466937459201540096), (15, 190076298027221987992901448760295424), (16, 175189617116115816172758806334275584), (17, 247696252648369284997324685692633088), (18, 315128246812011735106331580079013888), (19, 196305652465909628621436495815770112), (21, 202983102507403539590092493430980608), (23, 312146216448914463026368047269019648), (24, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_544 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12023 ecItem_544 = true := by
  decide +kernel

@[expose] def ecItem_545 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [26], [3, 5], [4, 7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 21657074577115119692990735492055040), (25, 180503991178673336882700829346234368), (26, 196332706573885926893064926747688960), (27, 128537216210972718466937459201540096), (31, 190076298027221987992901448760295424), (32, 175189617116115816172758806334275584), (33, 247696252648369284997324685692633088), (34, 315128246812011735106331580079013888), (35, 196305652465909628621436495815770112), (37, 202983102507403539590092493430980608), (39, 312146216448914463026368047269019648), (40, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_545 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12024 ecItem_545 = true := by
  decide +kernel

@[expose] def ecItem_546 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [42], [3, 4], [5, 8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 21657074577115119692990735492055040), (41, 180503991178673336882700829346234368), (42, 196332706573885926893064926747688960), (43, 128537216210972718466937459201540096), (47, 190076298027221987992901448760295424), (48, 175189617116115816172758806334275584), (49, 247696252648369284997324685692633088), (50, 315128246812011735106331580079013888), (51, 196305652465909628621436495815770112), (53, 202983102507403539590092493430980608), (55, 312146216448914463026368047269019648), (56, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_546 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12025 ecItem_546 = true := by
  decide +kernel

@[expose] def ecItem_547 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [35], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11951665509689880884385112154701824), (26, 19566041986179358861987165193109504), (27, 18777541771064767531555818708140032), (29, 18144816178054134438041463853940736), (31, 18006812783153161356549153334755328), (32, 17475434146328519563002921193832448), (33, 30329288308111280970687427083501568), (34, 31163709024556714398889475160670208), (35, 22826081476303624516479207096713216), (37, 23670083393574228662487439158280192), (39, 32894916535178839473737557860155392), (40, 31848578758155788675250679925702656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_547 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12026 ecItem_547 = true := by
  decide +kernel

@[expose] def ecItem_548 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨25, 31, [7], [4], [7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (35953920193459869280850419459975449239) (181559925797586754196279789403459255)⟩)]

private theorem hEC_548 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12027 ecItem_548 = true := by
  decide +kernel

@[expose] def ecItem_549 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 2, ⟨41, 47, [8], [5], [8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (35953920193459869280850419459975449239) (181559925797586754196279789403459255)⟩)]

private theorem hEC_549 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12028 ecItem_549 = true := by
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
    ∀ j, 11979 ≤ j → j < 12029 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11979 + (j - 11979) := by omega
  have hlt : j - 11979 < 50 := by omega
  rw [hsub]
  exact match j - 11979, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11979 ecItem_500 hEC_500 11979 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11980 ecItem_501 hEC_501 11980 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11981 ecItem_502 hEC_502 11981 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11982 ecItem_503 hEC_503 11982 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11983 ecItem_504 hEC_504 11983 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11984 ecItem_505 hEC_505 11984 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11985 ecItem_506 hEC_506 11985 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11986 ecItem_507 hEC_507 11986 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11987 ecItem_508 hEC_508 11987 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11988 ecItem_509 hEC_509 11988 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11989 ecItem_510 hEC_510 11989 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11990 ecItem_511 hEC_511 11990 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11991 ecItem_512 hEC_512 11991 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11992 ecItem_513 hEC_513 11992 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11993 ecItem_514 hEC_514 11993 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11994 ecItem_515 hEC_515 11994 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11995 ecItem_516 hEC_516 11995 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11996 ecItem_517 hEC_517 11996 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11997 ecItem_518 hEC_518 11997 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11998 ecItem_519 hEC_519 11998 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11999 ecItem_520 hEC_520 11999 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12000 ecItem_521 hEC_521 12000 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12001 ecItem_522 hEC_522 12001 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12002 ecItem_523 hEC_523 12002 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12003 ecItem_524 hEC_524 12003 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12004 ecItem_525 hEC_525 12004 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12005 ecItem_526 hEC_526 12005 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12006 ecItem_527 hEC_527 12006 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12007 ecItem_528 hEC_528 12007 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12008 ecItem_529 hEC_529 12008 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12009 ecItem_530 hEC_530 12009 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12010 ecItem_531 hEC_531 12010 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12011 ecItem_532 hEC_532 12011 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12012 ecItem_533 hEC_533 12012 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12013 ecItem_534 hEC_534 12013 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12014 ecItem_535 hEC_535 12014 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12015 ecItem_536 hEC_536 12015 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12016 ecItem_537 hEC_537 12016 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12017 ecItem_538 hEC_538 12017 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12018 ecItem_539 hEC_539 12018 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12019 ecItem_540 hEC_540 12019 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12020 ecItem_541 hEC_541 12020 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12021 ecItem_542 hEC_542 12021 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12022 ecItem_543 hEC_543 12022 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12023 ecItem_544 hEC_544 12023 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12024 ecItem_545 hEC_545 12024 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12025 ecItem_546 hEC_546 12025 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12026 ecItem_547 hEC_547 12026 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12027 ecItem_548 hEC_548 12027 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12028 ecItem_549 hEC_549 12028 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
