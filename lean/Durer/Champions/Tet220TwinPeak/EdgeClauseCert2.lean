module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220TwinPeak.EdgeRefAll
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_100 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(186, 5, ⟨37, 39, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 10, 36, 38, 40, 41], [(4, 95653862930399618386023024892122536933095212927609278853431466678175137792), (10, 767898822814099878001625042464379005924873171061736318089796903193005785088), (36, 710256363602082194846228056112189216909117652979526640627476807784815656960), (38, 562553837638838995557112393627177951738699895861499668160414858354112856064), (40, 519435916744577388075506198246126885278619204257962153219831638953518170112), (41, 420676660646062635368263698107372874318932546004033882192130011819279384576)]⟩, .direct (10834157064063036122064339344779221252093211481067427196849607533069028568227) (0)⟩)]

private theorem hEC_100 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9659 ecItem_100 = true := by
  decide +kernel

@[expose] def ecItem_101 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(186, 5, ⟨37, 39, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (5673580753236597385624230835930532854521090877612760971100477266690159256510) (0)⟩)]

private theorem hEC_101 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9660 ecItem_101 = true := by
  decide +kernel

@[expose] def ecItem_102 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(193, 5, ⟨38, 42, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (25316314712301817170876180243301755610061031681196610067931823910003072918216) (0)⟩)]

private theorem hEC_102 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9661 ecItem_102 = true := by
  decide +kernel

@[expose] def ecItem_103 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(192, 4, ⟨38, 41, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (17928161244226753014057802259402742415706422307703700796205101935206542143247) (0)⟩)]

private theorem hEC_103 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9662 ecItem_103 = true := by
  decide +kernel

@[expose] def ecItem_104 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(200, 0, ⟨42, 4, [3], [], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_104 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9663 ecItem_104 = true := by
  decide +kernel

@[expose] def ecItem_105 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(203, 2, ⟨43, 44, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (19895734773588662594327704366671930935322243308500714082123763976473844704740) (0)⟩)]

private theorem hEC_105 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9664 ecItem_105 = true := by
  decide +kernel

@[expose] def ecItem_106 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(204, 1, ⟨43, 45, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (9042468272564883771818620128499306794890467052619855694200942522500320484646) (0)⟩)]

private theorem hEC_106 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9665 ecItem_106 = true := by
  decide +kernel

@[expose] def ecItem_107 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(209, 2, ⟨44, 46, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3319853104608939914658423952023898465403479653421529198886259819222386409104) (0)⟩)]

private theorem hEC_107 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9666 ecItem_107 = true := by
  decide +kernel

@[expose] def ecItem_108 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(210, 1, ⟨44, 47, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_108 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9667 ecItem_108 = true := by
  decide +kernel

@[expose] def ecItem_109 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(211, 6, ⟨44, 48, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_109 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9668 ecItem_109 = true := by
  decide +kernel

@[expose] def ecItem_110 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(211, 6, ⟨44, 48, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_110 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9669 ecItem_110 = true := by
  decide +kernel

@[expose] def ecItem_111 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(216, 2, ⟨45, 48, [3], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (27410780929020372395914031853549061877918658236325401383409467946269759019544) (0)⟩)]

private theorem hEC_111 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9670 ecItem_111 = true := by
  decide +kernel

@[expose] def ecItem_112 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(216, 2, ⟨45, 48, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (20324748448809160068525129616386243640572067001874499192410567229298013709940) (0)⟩)]

private theorem hEC_112 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9671 ecItem_112 = true := by
  decide +kernel

@[expose] def ecItem_113 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(216, 2, ⟨45, 48, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (26273443905026905289351567019805133959247536557054582054073759536940530522824) (0)⟩)]

private theorem hEC_113 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9672 ecItem_113 = true := by
  decide +kernel

@[expose] def ecItem_114 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(217, 1, ⟨45, 49, [3], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_114 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9673 ecItem_114 = true := by
  decide +kernel

@[expose] def ecItem_115 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(217, 1, ⟨45, 49, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_115 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9674 ecItem_115 = true := by
  decide +kernel

@[expose] def ecItem_116 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(212, 0, ⟨45, 5, [3], [], [12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_116 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9675 ecItem_116 = true := by
  decide +kernel

@[expose] def ecItem_117 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(225, 0, ⟨49, 5, [4], [], [12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_117 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9676 ecItem_117 = true := by
  decide +kernel

@[expose] def ecItem_118 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(229, 2, ⟨50, 52, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (6667769601044782759139841167619229837099772771365433939709756752941002450885) (0)⟩)]

private theorem hEC_118 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9677 ecItem_118 = true := by
  decide +kernel

@[expose] def ecItem_119 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(228, 1, ⟨50, 51, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (17109514134738387172852057569008727752504251666624731635073757499829618401626) (0)⟩)]

private theorem hEC_119 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9678 ecItem_119 = true := by
  decide +kernel

@[expose] def ecItem_120 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(236, 1, ⟨51, 55, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (22401186734614703954129598144633178807920887582281079393221547696653732171487) (0)⟩)]

private theorem hEC_120 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9679 ecItem_120 = true := by
  decide +kernel

@[expose] def ecItem_121 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(236, 1, ⟨51, 55, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (21240442944532251032055204757149360073383761788575853129944525791651169022020) (0)⟩)]

private theorem hEC_121 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9680 ecItem_121 = true := by
  decide +kernel

@[expose] def ecItem_122 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(230, 0, ⟨51, 5, [4], [], [12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_122 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9681 ecItem_122 = true := by
  decide +kernel

@[expose] def ecItem_123 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(235, 6, ⟨51, 54, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (28829771671915965397557446537595795241985573998880081640077883772109560058705) (0)⟩)]

private theorem hEC_123 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9682 ecItem_123 = true := by
  decide +kernel

@[expose] def ecItem_124 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(235, 6, ⟨51, 54, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (19646113118900921383813480727644412976172732939519210576724918853257411605012) (0)⟩)]

private theorem hEC_124 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9683 ecItem_124 = true := by
  decide +kernel

@[expose] def ecItem_125 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(234, 5, ⟨51, 53, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (7445914534177607018475075559200598516435768585736830901725323958300747247491) (0)⟩)]

private theorem hEC_125 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9684 ecItem_125 = true := by
  decide +kernel

@[expose] def ecItem_126 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(234, 5, ⟨51, 53, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[5, 13, 50, 52, 54, 55], [(5, 95663861964972869448812886987747127798121637385313156879622742987379834880), (13, 767872882480279725836080193639879418966692823893679186417947060361412739072), (50, 710229695990713833680686152041444256706291275306508495362984716988657434624), (52, 562548743048601781547479177995028987539453548790083013913814255334263357440), (54, 519410313693943827475094173946060260844303778602250572721353459053119930368), (55, 420656582030648473905191146521383054279185526268586383522055498904677384192)]⟩, .direct (10833426239643265333002629958892717303598529671981687339329440559263395934005) (0)⟩)]

private theorem hEC_126 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9685 ecItem_126 = true := by
  decide +kernel

@[expose] def ecItem_127 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(241, 5, ⟨52, 56, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (25315202092395122396809203164907005486184729428513056354679572013690152415366) (0)⟩)]

private theorem hEC_127 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9686 ecItem_127 = true := by
  decide +kernel

@[expose] def ecItem_128 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(240, 4, ⟨52, 55, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (17926904624820204278832006689426250336049613314047292941739691797970085834477) (0)⟩)]

private theorem hEC_128 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9687 ecItem_128 = true := by
  decide +kernel

@[expose] def ecItem_129 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(1, 3, ⟨3, 1, [17], [4, 5, 12, 13, 45], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [(6, 174808739692646137947358783841070182531313874245697623988109312), (7, 157402299784008890654429089915366503998694069871645735555403222089728), (8, 387102197485945326919690480125617918494461424132071941948252193030144), (16, 118831642666328697494077764907357589209492748359663839742993759207424), (17, 106773128572210284241907136270227232028979452132532222839425479999488), (18, 178138898054792344662121517233420277942570955290350042396744390541312), (19, 152249440172326825015875557035816549059624744127311347572762663190528), (20, 155821153744039974266273652448831623185135757206480807127929443057664), (21, 146874389507293608631145925383081925953720459911205743203792212459520), (23, 252470314148615124544862837019478888091500289177175650816141043957760), (24, 300801816596958485791514460002723161581165554923214420680618633330688), (25, 205536381939145902768871994653485770652790019955734570421867985764352), (26, 238674262356151462417714538073586970694140950073325240603175313997824), (27, 280915011842650051666010819486065432334545556235105215653099243307008), (28, 292528247413788156913867320978144848672540525533736375281673914286080)]⟩, .base⟩)]

private theorem hEC_129 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9688 ecItem_129 = true := by
  decide +kernel

@[expose] def ecItem_130 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(20, 3, ⟨4, 2, [33], [3, 5, 6, 7, 15, 16, 17, 18, 19], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 175093643935894909708100678294244549229021429486724547501621248), (10, 157543542874745329628882126444732034820196271162956724563095796580352), (11, 387450122987134304674342558050973800093497223098448602968280881168384), (30, 118938491476525975579549237031502721954558403808102230532481318125568), (31, 106868806731438830360464795263890481652049090211387132600670463459328), (32, 178298786338937878369176823582204917378619192257231338086963156615168), (33, 152385911731357366808847439261429349747017391876363389378525820616704), (34, 155961273901421469149731949613672131219240908619870206035355928363008), (35, 147005991474727449401805857963647363499469319975624164357281731837952), (37, 252696988373909108474834591105099660821219373169834540846520150786048), (38, 301072196260465910720145634622732793859275935071668554013412715134976), (39, 205720761410395449840119092023704451915932217461231051337328377200640), (40, 238888445646227062537853423810063194943908458404769361527687503413248), (41, 281167202176948075658245809667030669867127993994313117954785285242880), (42, 292790839872342998472895502078160880519146226074434598546022489653248)]⟩, .base⟩)]

private theorem hEC_130 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9689 ecItem_130 = true := by
  decide +kernel

@[expose] def ecItem_131 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(107, 0, ⟨15, 6, [17], [3, 4, 5, 9, 10, 31], [7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (5319709731461793977487755504034414852402816149349980237437152475100294432921) (0)⟩)]

private theorem hEC_131 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9690 ecItem_131 = true := by
  decide +kernel

@[expose] def ecItem_132 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(126, 1, ⟨20, 16, [17], [3, 4, 5, 9, 10, 12, 13, 31, 45], [6, 7, 8, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (16413178128018919894663902441453221734077257345798493113963598560623499) (0)⟩)]

private theorem hEC_132 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9691 ecItem_132 = true := by
  decide +kernel

@[expose] def ecItem_133 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(194, 3, ⟨39, 10, [37], [3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 34, 35, 38, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52], [11, 36, 37, 39, 40, 41, 42], false, true, false, none, .direct (34710425414371611436056881680330274280673552305250497084939269910131888) (0)⟩)]

private theorem hEC_133 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9692 ecItem_133 = true := by
  decide +kernel

@[expose] def ecItem_134 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(38, 0, ⟨5, 0, [12], [3, 4, 9], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (296196451413915637680883162257303828013063134326060885483337651260357) (14807378918051198983844193541583593434850770688631871406084017749316)⟩)]

private theorem hEC_134 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9693 ecItem_134 = true := by
  decide +kernel

@[expose] def ecItem_135 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(165, 5, ⟨31, 9, [30], [3, 4, 5, 6, 7, 12, 13, 15, 16, 17, 18, 43, 44, 45, 46], [10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (655189876254427393444330880150666045972654608210436677708482188471446963) (0)⟩)]

private theorem hEC_135 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9694 ecItem_135 = true := by
  decide +kernel

@[expose] def ecItem_136 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(14, 5, ⟨3, 24, [17], [4, 5, 12, 13, 45], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 20, 21, 23, 25, 26, 27, 28], [(6, 176696802769074867181871934914792838280987188678392756807139328), (7, 156026863279559237567402591659918062357114003532892850975763100336128), (8, 381212279983266651081394903201069401899233722868139707221088743194624), (16, 110030379646846192478113976065979957096948750578690544733671605141504), (17, 112639449200412406373045027399926956826496189278936590693141588213760), (18, 170488031769825833173228554909558438575377500694946457896307738542080), (19, 140627298002236011038804114512392461657959477220140667206843437678592), (20, 158330858980910297993372119106665376483444387646726228578709243166720), (21, 153345473054660536515763614481593418796374151749861028643866027229184), (23, 260371266705540861032115584378242896789796676988574370373316701585408), (25, 192697702524275809824643152629052395620645363459413645770099710230528), (26, 234971472396825657458557745454968136873018435071688186158967638982656), (27, 263624519592289022357564874585248825073754511753829353130669948010496), (28, 277046289911597619938180741587289134073568190619811191557271926603776)]⟩, .base⟩)]

private theorem hEC_136 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9695 ecItem_136 = true := by
  decide +kernel

@[expose] def ecItem_137 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(32, 8, ⟨4, 37, [31], [3, 5, 6, 7, 17], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 38, 39, 40, 41, 42], [(9, 178975597552786646482814967966615065436208309552735804842835968), (10, 159707798409599080770542076777992023248019848311154814486934976462848), (11, 391995713278435217715058125917463588567255303638645771568068572479488), (30, 117578858575326794538970468942060447198917548649753096382863196028928), (31, 111247546638528469854015470762695386444418564866249859457601593409536), (32, 173583542134274336918182199808906945246882951297199943127598033272832), (33, 150503327499830460001416420942015359590349381719775643272428589678592), (34, 159891153470039671316101002029441499108416341874945018409568058736640), (35, 152379356688455045768554991830013163776490071864520184247950529003520), (38, 287298833760189901035492465731470512469366592048603535990047383748608), (39, 201877562155527188068789960580908346850458596312533524676566862266368), (40, 229963240124225791086629418120063610601837694763573322497869633028096), (41, 275978662135206920224355922620876948665120182840356947436127012257792), (42, 286386686931822105041290046757622247095111121217504122706491080704000)]⟩, .base⟩)]

private theorem hEC_137 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9696 ecItem_137 = true := by
  decide +kernel

@[expose] def ecItem_138 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(38, 0, ⟨5, 0, [13], [3, 4, 9, 10, 31], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_138 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9697 ecItem_138 = true := by
  decide +kernel

@[expose] def ecItem_139 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(147, 3, ⟨25, 7, [26], [3, 4, 5, 9, 10, 11, 12, 13, 14, 20, 21, 24, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], [8, 22, 23, 25, 26], false, true, false, none, .direct (15829457452886969861925210563193229507640125731268481499872023943) (0)⟩)]

private theorem hEC_139 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9698 ecItem_139 = true := by
  decide +kernel

@[expose] def ecItem_140 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(194, 3, ⟨39, 10, [40], [3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 34, 35, 38, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], [11, 36, 37, 39, 40], false, true, false, none, .direct (15781648845249606238301667071967999071604913912509604910048634318) (0)⟩)]

private theorem hEC_140 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9699 ecItem_140 = true := by
  decide +kernel

@[expose] def ecItem_141 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(202, 0, ⟨43, 12, [45], [3, 4, 5, 6, 7, 17], [13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (5343720290365759825947897984214272990865824071141925490061655290319994506615) (0)⟩)]

private theorem hEC_141 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9700 ecItem_141 = true := by
  decide +kernel

@[expose] def ecItem_142 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(11, 15, ⟨3, 20, [5], [4], [3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 7, 8, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28], [(5, 655157110949844347066529459310576778267309575498331149965509452103680), (6, 251796045657142803988440755031020387498231097895525305871243499325662167040), (7, 230677826256501202366756579630141900119607708521075023934791669481591537664), (8, 306526381064197144654653137085799687960249849975554077869137849443116122112), (16, 174153496315598286193581880618895569937925015331258106348787186220077678592), (17, 160078854617968135048596712386296982585364173107266584572379831508548976640), (18, 157439127231823844911045637880952546308435703252027411808977209389536509952), (19, 158801316937388958957847549294464581612398223833307004599608663296631111680), (21, 130078709776405649389513588449349629362737462900253731320504879018414178304), (23, 168161923211566046524902819100532893416111016382495432464442517843922124800), (24, 170898933153131355747660520940015809726099416201416176266922358233712558080), (25, 139209236811694450691890074913282018175843278920625793343495960097770700800), (26, 143783250953668285252232190033246398932727060173748776427504541167429615616), (27, 124154777000568058927431143649221381597822881879567058944200270751062818816), (28, 131408989106779326413103442218407894361195826316758943818112849795354722304)]⟩, .direct (586916340699124745346315214319871388401100090433729464161349345590658751253) (29618293335036218343266324263526758621551219376565630842718132464633190037)⟩)]

private theorem hEC_142 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9701 ecItem_142 = true := by
  decide +kernel

@[expose] def ecItem_143 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(155, 0, ⟨29, 9, [30], [3, 4, 5, 10, 12, 13, 43, 44, 45], [29, 30, 31, 32, 33, 34, 35], false, true, false, none, .direct (284884623442169982130159250201479737795198851892123440252150049353270029234) (0)⟩)]

private theorem hEC_143 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9702 ecItem_143 = true := by
  decide +kernel

@[expose] def ecItem_144 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(117, 5, ⟨17, 6, [15], [3, 4, 5, 9, 10, 12, 13, 29, 30, 31, 43, 44, 45], [7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (16981350637598841599320794392318270285647605996251551472385141853538031328) (0)⟩)]

private theorem hEC_144 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9703 ecItem_144 = true := by
  decide +kernel

@[expose] def ecItem_145 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(13, 8, ⟨3, 23, [17], [4, 5, 12, 13, 45], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 20, 21, 24, 25, 26, 27, 28], [(6, 178681856176081279747745558139344867727850732357219930091814912), (7, 159564646443166138002467880507199410904296638920534844672729484886016), (8, 391643780600778586526080223801210560808213082616011609635781987008512), (16, 117473246228437407855382404612206514934831960818041909043840491192320), (17, 111148018424029190591998042734675562597956435818614595088905798680576), (18, 173427832909858216769901390606733179559572401237015870053080618762240), (19, 150368564331113157002236907636117498331349306120784522877528591826944), (20, 159747523843875848622628330929744707835518238342794616759629633290240), (21, 152243041772751672702742500329724905061390572281299795170458664435712), (24, 287040803161316768389928291863387709642836933761302516294470361677824), (25, 201696670746909152776150531639391427839387880888142955459915081056256), (26, 229757022127316188221314307007465864748357596839262087594486653779968), (27, 275731132814989700327590731623157608101726541193843409174286634582016), (28, 286129800861712400463971778949876708736962046375484441858039215030272)]⟩, .base⟩)]

private theorem hEC_145 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9704 ecItem_145 = true := by
  decide +kernel

@[expose] def ecItem_146 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(52, 2, ⟨5, 52, [45], [3, 4, 9, 10, 31], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 53, 54, 55, 56], [(12, 176374890404853554962721810620242527339267868665858361787416576), (13, 155598903431864624761279605399544274577723580300806521844624707813376), (14, 380167286717867971011766155528133750469788613584617959372676633985024), (44, 109728309093382224297337090551266800268713500152210423264461017055232), (45, 112330392112956377262975073240593904807172526121906335416669016424448), (46, 170020363375580928985529562164221943595997530220883593796780971524096), (47, 140240747435209426150713836915153698052312656325250270097550751039488), (48, 157896343627001553973705532193634490353620223570937413031642894696448), (49, 152924315070724903413385587113620455999995788346624216598662682247168), (51, 259657719668943010235922904879730837164186456361024892725063013367808), (53, 192169145570603871620200853606699635470945799275383274892874980786176), (54, 234327191430818754404213337951312571883300892698319284590974647402496), (55, 262902130368642636043686553096625584265454075818678869871973405556736), (56, 276286693050627266705480166519623393544407514650786538422583603232768)]⟩, .base⟩)]

private theorem hEC_146 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9705 ecItem_146 = true := by
  decide +kernel

@[expose] def ecItem_147 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(155, 0, ⟨29, 9, [31], [3, 4, 5, 12, 13, 45], [10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (5342126335638601083262581923657268585510202105169788517151777587623378829387) (0)⟩)]

private theorem hEC_147 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9706 ecItem_147 = true := by
  decide +kernel

@[expose] def ecItem_148 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(6, 4, ⟨3, 8, [6], [4, 5, 12], [3, 6, 7, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (11796408519481516073311195363874656318455980387525901670754003095409527) (48133523480908782632281018321498195483273894867980589568759821820786)⟩)]

private theorem hEC_148 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9707 ecItem_148 = true := by
  decide +kernel

@[expose] def ecItem_149 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(25, 4, ⟨4, 11, [31], [3, 5, 6, 7, 17], [4, 9, 10, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .base⟩)]

private theorem hEC_149 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9708 ecItem_149 = true := by
  decide +kernel

theorem hEdgeClauseChunk_2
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
    ∀ j, 9659 ≤ j → j < 9709 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9659 + (j - 9659) := by omega
  have hlt : j - 9659 < 50 := by omega
  rw [hsub]
  exact match j - 9659, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9659 ecItem_100 hEC_100 9659 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9660 ecItem_101 hEC_101 9660 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9661 ecItem_102 hEC_102 9661 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9662 ecItem_103 hEC_103 9662 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9663 ecItem_104 hEC_104 9663 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9664 ecItem_105 hEC_105 9664 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9665 ecItem_106 hEC_106 9665 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9666 ecItem_107 hEC_107 9666 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9667 ecItem_108 hEC_108 9667 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9668 ecItem_109 hEC_109 9668 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9669 ecItem_110 hEC_110 9669 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9670 ecItem_111 hEC_111 9670 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9671 ecItem_112 hEC_112 9671 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9672 ecItem_113 hEC_113 9672 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9673 ecItem_114 hEC_114 9673 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9674 ecItem_115 hEC_115 9674 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9675 ecItem_116 hEC_116 9675 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9676 ecItem_117 hEC_117 9676 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9677 ecItem_118 hEC_118 9677 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9678 ecItem_119 hEC_119 9678 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9679 ecItem_120 hEC_120 9679 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9680 ecItem_121 hEC_121 9680 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9681 ecItem_122 hEC_122 9681 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9682 ecItem_123 hEC_123 9682 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9683 ecItem_124 hEC_124 9683 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9684 ecItem_125 hEC_125 9684 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9685 ecItem_126 hEC_126 9685 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9686 ecItem_127 hEC_127 9686 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9687 ecItem_128 hEC_128 9687 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9688 ecItem_129 hEC_129 9688 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9689 ecItem_130 hEC_130 9689 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9690 ecItem_131 hEC_131 9690 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9691 ecItem_132 hEC_132 9691 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9692 ecItem_133 hEC_133 9692 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9693 ecItem_134 hEC_134 9693 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9694 ecItem_135 hEC_135 9694 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9695 ecItem_136 hEC_136 9695 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9696 ecItem_137 hEC_137 9696 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9697 ecItem_138 hEC_138 9697 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9698 ecItem_139 hEC_139 9698 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9699 ecItem_140 hEC_140 9699 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9700 ecItem_141 hEC_141 9700 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9701 ecItem_142 hEC_142 9701 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9702 ecItem_143 hEC_143 9702 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9703 ecItem_144 hEC_144 9703 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9704 ecItem_145 hEC_145 9704 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9705 ecItem_146 hEC_146 9705 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9706 ecItem_147 hEC_147 9706 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9707 ecItem_148 hEC_148 9707 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9708 ecItem_149 hEC_149 9708 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220TwinPeak

end
