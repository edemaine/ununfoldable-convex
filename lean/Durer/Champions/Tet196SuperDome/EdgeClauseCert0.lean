module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_0 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 0, ⟨23, 0, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 26], false, true, false, none, .direct (20076890528319860947700868649) (2038725046498930411)⟩)]

private theorem hEC_0 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10883 ecItem_0 = true := by
  decide +kernel

@[expose] def ecItem_1 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 6, ⟨23, 7, [26], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 26], false, true, false, none, .direct (60090657292371032459266551329) (226261502244838082750)⟩)]

private theorem hEC_1 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10884 ecItem_1 = true := by
  decide +kernel

@[expose] def ecItem_2 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 5, ⟨23, 28, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 26], false, true, false, none, .direct (150640359071641100580053812100) (149022883892290575308)⟩)]

private theorem hEC_2 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10885 ecItem_2 = true := by
  decide +kernel

@[expose] def ecItem_3 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 4, ⟨23, 29, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 26], false, true, false, none, .direct (197236121822790163868144286503) (5482155223174722169)⟩)]

private theorem hEC_3 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10886 ecItem_3 = true := by
  decide +kernel

@[expose] def ecItem_4 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨9, 12, [15], [3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [9, 15], false, true, false, none, .direct (7173972510287346772315035071746) (524994565336060224139)⟩)]

private theorem hEC_4 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10887 ecItem_4 = true := by
  decide +kernel

@[expose] def ecItem_5 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 2, ⟨23, 26, [29], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 29], false, true, false, none, .direct (7173972510287346772315035071746) (524994565336060224139)⟩)]

private theorem hEC_5 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10888 ecItem_5 = true := by
  decide +kernel

@[expose] def ecItem_6 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(71, 1, ⟨9, 11, [12], [3, 4, 5, 6, 7, 8, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [9, 12], false, true, false, none, .direct (1348460815283105312844609352880) (10176837239597997064)⟩)]

private theorem hEC_6 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10889 ecItem_6 = true := by
  decide +kernel

@[expose] def ecItem_7 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 1, ⟨23, 25, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [23, 26], false, true, false, none, .direct (1348460815283105312844609352880) (10176837239597997064)⟩)]

private theorem hEC_7 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10890 ecItem_7 = true := by
  decide +kernel

@[expose] def ecItem_8 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 0, ⟨10, 2, [12], [3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [10, 12], false, true, false, none, .direct (44319750427264393980348026156) (3966686717194419)⟩)]

private theorem hEC_8 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10891 ecItem_8 = true := by
  decide +kernel

@[expose] def ecItem_9 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(125, 0, ⟨24, 0, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [24, 26], false, true, false, none, .direct (44319750427264393980348026156) (3966686717194419)⟩)]

private theorem hEC_9 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10892 ecItem_9 = true := by
  decide +kernel

@[expose] def ecItem_10 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 0, ⟨38, 1, [40], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [38, 40], false, true, false, none, .direct (44319750427264393980348026156) (3966686717194419)⟩)]

private theorem hEC_10 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10893 ecItem_10 = true := by
  decide +kernel

@[expose] def ecItem_11 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 3, ⟨10, 11, [12], [3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [10, 12], false, true, false, none, .direct (17911164884970587405808574919105127) (10342642721188697883840)⟩)]

private theorem hEC_11 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10894 ecItem_11 = true := by
  decide +kernel

@[expose] def ecItem_12 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 3, ⟨24, 25, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [24, 26], false, true, false, none, .direct (17911164884970587405808574919105127) (10342642721188697883840)⟩)]

private theorem hEC_12 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10895 ecItem_12 = true := by
  decide +kernel

@[expose] def ecItem_13 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(128, 2, ⟨24, 26, [25], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [24, 25], false, true, false, none, .direct (170141183462974987472935212286675973514) (24012365161450381895376)⟩)]

private theorem hEC_13 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10896 ecItem_13 = true := by
  decide +kernel

@[expose] def ecItem_14 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(81, 1, ⟨11, 10, [12], [3, 4, 5, 6, 7, 8, 9, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [11, 12], false, true, false, none, .direct (351425477006986867390385970163563) (31321365321680309)⟩)]

private theorem hEC_14 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10897 ecItem_14 = true := by
  decide +kernel

@[expose] def ecItem_15 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 0, ⟨11, 2, [12], [3, 4, 5, 6, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [11, 12], false, true, false, none, .direct (869938344584714069043916674) (48026816312311275)⟩)]

private theorem hEC_15 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10898 ecItem_15 = true := by
  decide +kernel

@[expose] def ecItem_16 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 0, ⟨25, 0, [26], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [25, 26], false, true, false, none, .direct (869938344584714069043916674) (48026816312311275)⟩)]

private theorem hEC_16 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10899 ecItem_16 = true := by
  decide +kernel

@[expose] def ecItem_17 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 0, ⟨39, 1, [40], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [39, 40], false, true, false, none, .direct (869938344584714069043916674) (48026816312311275)⟩)]

private theorem hEC_17 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10900 ecItem_17 = true := by
  decide +kernel

@[expose] def ecItem_18 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨13, 6, [15], [3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [13, 15], false, true, false, none, .direct (2578873750580074519849638096) (29876819974082680)⟩)]

private theorem hEC_18 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10901 ecItem_18 = true := by
  decide +kernel

@[expose] def ecItem_19 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(137, 1, ⟨27, 7, [29], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [27, 29], false, true, false, none, .direct (2578873750580074519849638096) (29876819974082680)⟩)]

private theorem hEC_19 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10902 ecItem_19 = true := by
  decide +kernel

@[expose] def ecItem_20 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨41, 8, [43], [3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 44, 45, 46, 47, 48, 49, 50], [41, 43], false, true, false, none, .direct (2578873750580074519849638096) (29876819974082680)⟩)]

private theorem hEC_20 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10903 ecItem_20 = true := by
  decide +kernel

@[expose] def ecItem_21 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(138, 2, ⟨27, 28, [29], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [27, 29], false, true, false, none, .direct (11811941522043780354125193814558) (222094389430213174)⟩)]

private theorem hEC_21 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10904 ecItem_21 = true := by
  decide +kernel

@[expose] def ecItem_22 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 2, ⟨42, 43, [41], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50], [41, 42], false, true, false, none, .direct (80246372497558326936399938840883881235) (1625372522291328902888241)⟩)]

private theorem hEC_22 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10905 ecItem_22 = true := by
  decide +kernel

@[expose] def ecItem_23 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(90, 0, ⟨14, 6, [15], [3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [14, 15], false, true, false, none, .direct (602300376084874574380771065) (35645562849297058)⟩)]

private theorem hEC_23 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10906 ecItem_23 = true := by
  decide +kernel

@[expose] def ecItem_24 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 0, ⟨28, 7, [29], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [28, 29], false, true, false, none, .direct (602300376084874574380771065) (35645562849297058)⟩)]

private theorem hEC_24 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10907 ecItem_24 = true := by
  decide +kernel

@[expose] def ecItem_25 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(187, 0, ⟨42, 8, [43], [3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 44, 45, 46, 47, 48, 49, 50], [42, 43], false, true, false, none, .direct (602300376084874574380771065) (35645562849297058)⟩)]

private theorem hEC_25 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10908 ecItem_25 = true := by
  decide +kernel

@[expose] def ecItem_26 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(188, 3, ⟨42, 41, [43], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 44, 45, 46, 47, 48, 49, 50], [42, 43], false, true, false, none, .direct (6465414758164383758159460470439) (7849141362420369467688)⟩)]

private theorem hEC_26 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10909 ecItem_26 = true := by
  decide +kernel

@[expose] def ecItem_27 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 0, ⟨16, 0, [22], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 22], false, true, false, none, .direct (140239291161812642111533609) (7579904374189733273)⟩)]

private theorem hEC_27 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10910 ecItem_27 = true := by
  decide +kernel

@[expose] def ecItem_28 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 0, ⟨30, 1, [36], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 36], false, true, false, none, .direct (140239291161812642111533609) (7579904374189733273)⟩)]

private theorem hEC_28 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10911 ecItem_28 = true := by
  decide +kernel

@[expose] def ecItem_29 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [50], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], [44, 50], false, true, false, none, .direct (140239291161812642111533609) (7579904374189733273)⟩)]

private theorem hEC_29 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10912 ecItem_29 = true := by
  decide +kernel

@[expose] def ecItem_30 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(97, 1, ⟨16, 6, [19], [3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 19], false, true, false, none, .direct (48700977399727662726509088) (79126670934328)⟩)]

private theorem hEC_30 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10913 ecItem_30 = true := by
  decide +kernel

@[expose] def ecItem_31 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨30, 7, [33], [3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 33], false, true, false, none, .direct (48700977399727662726509088) (79126670934328)⟩)]

private theorem hEC_31 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10914 ecItem_31 = true := by
  decide +kernel

@[expose] def ecItem_32 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(100, 2, ⟨16, 21, [19], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 19], false, true, false, none, .direct (104952422714045440345612070) (163773553631288831)⟩)]

private theorem hEC_32 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10915 ecItem_32 = true := by
  decide +kernel

@[expose] def ecItem_33 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(149, 2, ⟨30, 35, [33], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 33], false, true, false, none, .direct (104952422714045440345612070) (163773553631288831)⟩)]

private theorem hEC_33 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10916 ecItem_33 = true := by
  decide +kernel

@[expose] def ecItem_34 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 3, ⟨16, 22, [19], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 19], false, true, false, none, .direct (133356742716678925104552216) (140186295577380456)⟩)]

private theorem hEC_34 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10917 ecItem_34 = true := by
  decide +kernel

@[expose] def ecItem_35 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 3, ⟨30, 36, [33], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 33], false, true, false, none, .direct (133356742716678925104552216) (140186295577380456)⟩)]

private theorem hEC_35 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10918 ecItem_35 = true := by
  decide +kernel

@[expose] def ecItem_36 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(99, 5, ⟨16, 19, [22], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 22], false, true, false, none, .direct (11017114864934721014276728247) (1919023019171108)⟩)]

private theorem hEC_36 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10919 ecItem_36 = true := by
  decide +kernel

@[expose] def ecItem_37 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 5, ⟨30, 33, [36], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 36], false, true, false, none, .direct (11017114864934721014276728247) (1919023019171108)⟩)]

private theorem hEC_37 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10920 ecItem_37 = true := by
  decide +kernel

@[expose] def ecItem_38 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(196, 5, ⟨44, 47, [50], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 46, 48, 49], [44, 50], false, true, false, none, .direct (11017114864934721014276728247) (1919023019171108)⟩)]

private theorem hEC_38 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10921 ecItem_38 = true := by
  decide +kernel

@[expose] def ecItem_39 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 6, ⟨16, 18, [22], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [16, 22], false, true, false, none, .direct (13586389003883841261723806011) (2094580675630366075)⟩)]

private theorem hEC_39 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10922 ecItem_39 = true := by
  decide +kernel

@[expose] def ecItem_40 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 6, ⟨30, 32, [36], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [30, 36], false, true, false, none, .direct (13586389003883841261723806011) (2094580675630366075)⟩)]

private theorem hEC_40 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10923 ecItem_40 = true := by
  decide +kernel

@[expose] def ecItem_41 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 6, ⟨44, 46, [50], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 45, 47, 48, 49], [44, 50], false, true, false, none, .direct (13586389003883841261723806011) (2094580675630366075)⟩)]

private theorem hEC_41 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10924 ecItem_41 = true := by
  decide +kernel

@[expose] def ecItem_42 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 0, ⟨17, 0, [19], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [17, 19], false, true, false, none, .direct (4934642370703879134008442672) (26726658661)⟩)]

private theorem hEC_42 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10925 ecItem_42 = true := by
  decide +kernel

@[expose] def ecItem_43 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(151, 0, ⟨31, 1, [33], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [31, 33], false, true, false, none, .direct (4934642370703879134008442672) (26726658661)⟩)]

private theorem hEC_43 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10926 ecItem_43 = true := by
  decide +kernel

@[expose] def ecItem_44 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 0, ⟨45, 2, [47], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], [45, 47], false, true, false, none, .direct (4934642370703879134008442672) (26726658661)⟩)]

private theorem hEC_44 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10927 ecItem_44 = true := by
  decide +kernel

@[expose] def ecItem_45 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(104, 1, ⟨17, 18, [19], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [17, 19], false, true, false, none, .direct (27422485288079479007463686560687980) (48287950507320)⟩)]

private theorem hEC_45 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10928 ecItem_45 = true := by
  decide +kernel

@[expose] def ecItem_46 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 1, ⟨45, 46, [47], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 48, 49, 50], [45, 47], false, true, false, none, .direct (27422485288079479007463686560687980) (48287950507320)⟩)]

private theorem hEC_46 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10929 ecItem_46 = true := by
  decide +kernel

@[expose] def ecItem_47 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(105, 0, ⟨18, 0, [19], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [18, 19], false, true, false, none, .direct (7066517620927991842408727) (6118202515200)⟩)]

private theorem hEC_47 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10930 ecItem_47 = true := by
  decide +kernel

@[expose] def ecItem_48 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 0, ⟨32, 1, [33], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], [32, 33], false, true, false, none, .direct (7066517620927991842408727) (6118202515200)⟩)]

private theorem hEC_48 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10931 ecItem_48 = true := by
  decide +kernel

@[expose] def ecItem_49 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 0, ⟨46, 2, [47], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 48, 49, 50], [46, 47], false, true, false, none, .direct (7066517620927991842408727) (6118202515200)⟩)]

private theorem hEC_49 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10932 ecItem_49 = true := by
  decide +kernel

theorem hEdgeClauseChunk_0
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
    ∀ j, 10883 ≤ j → j < 10933 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 10883 + (j - 10883) := by omega
  have hlt : j - 10883 < 50 := by omega
  rw [hsub]
  exact match j - 10883, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10883 ecItem_0 hEC_0 10883 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10884 ecItem_1 hEC_1 10884 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10885 ecItem_2 hEC_2 10885 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10886 ecItem_3 hEC_3 10886 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10887 ecItem_4 hEC_4 10887 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10888 ecItem_5 hEC_5 10888 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10889 ecItem_6 hEC_6 10889 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10890 ecItem_7 hEC_7 10890 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10891 ecItem_8 hEC_8 10891 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10892 ecItem_9 hEC_9 10892 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10893 ecItem_10 hEC_10 10893 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10894 ecItem_11 hEC_11 10894 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10895 ecItem_12 hEC_12 10895 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10896 ecItem_13 hEC_13 10896 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10897 ecItem_14 hEC_14 10897 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10898 ecItem_15 hEC_15 10898 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10899 ecItem_16 hEC_16 10899 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10900 ecItem_17 hEC_17 10900 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10901 ecItem_18 hEC_18 10901 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10902 ecItem_19 hEC_19 10902 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10903 ecItem_20 hEC_20 10903 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10904 ecItem_21 hEC_21 10904 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10905 ecItem_22 hEC_22 10905 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10906 ecItem_23 hEC_23 10906 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10907 ecItem_24 hEC_24 10907 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10908 ecItem_25 hEC_25 10908 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10909 ecItem_26 hEC_26 10909 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10910 ecItem_27 hEC_27 10910 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10911 ecItem_28 hEC_28 10911 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10912 ecItem_29 hEC_29 10912 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10913 ecItem_30 hEC_30 10913 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10914 ecItem_31 hEC_31 10914 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10915 ecItem_32 hEC_32 10915 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10916 ecItem_33 hEC_33 10916 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10917 ecItem_34 hEC_34 10917 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10918 ecItem_35 hEC_35 10918 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10919 ecItem_36 hEC_36 10919 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10920 ecItem_37 hEC_37 10920 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10921 ecItem_38 hEC_38 10921 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10922 ecItem_39 hEC_39 10922 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10923 ecItem_40 hEC_40 10923 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10924 ecItem_41 hEC_41 10924 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10925 ecItem_42 hEC_42 10925 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10926 ecItem_43 hEC_43 10926 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10927 ecItem_44 hEC_44 10927 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10928 ecItem_45 hEC_45 10928 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10929 ecItem_46 hEC_46 10929 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10930 ecItem_47 hEC_47 10930 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10931 ecItem_48 hEC_48 10931 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10932 ecItem_49 hEC_49 10932 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
