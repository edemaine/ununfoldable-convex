module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_0 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 9, ⟨6, 18, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (124900268295035641546702238259010432126) (0)⟩)]

private theorem hEC_0 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11479 ecItem_0 = true := by
  decide +kernel

@[expose] def ecItem_1 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 8, ⟨7, 34, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (125781476402386851197890888918866913072) (0)⟩)]

private theorem hEC_1 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11480 ecItem_1 = true := by
  decide +kernel

@[expose] def ecItem_2 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 8, ⟨8, 50, [3], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (125899340886942037986580595567104842925) (0)⟩)]

private theorem hEC_2 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11481 ecItem_2 = true := by
  decide +kernel

@[expose] def ecItem_3 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 5, ⟨8, 5, [49], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (114221665091757125349841658636743503) (0)⟩)]

private theorem hEC_3 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11482 ecItem_3 = true := by
  decide +kernel

@[expose] def ecItem_4 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 4, ⟨9, 10, [3], [], [3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (96205011431143637523287131421866726375) (0)⟩)]

private theorem hEC_4 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11483 ecItem_4 = true := by
  decide +kernel

@[expose] def ecItem_5 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 2, ⟨9, 15, [15], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_5 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11484 ecItem_5 = true := by
  decide +kernel

@[expose] def ecItem_6 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(81, 1, ⟨9, 3, [6], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (5244325728270147415982633258890087179) (8263268619638218368597358157084729)⟩)]

private theorem hEC_6 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11485 ecItem_6 = true := by
  decide +kernel

@[expose] def ecItem_7 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 0, ⟨13, 3, [4], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_7 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11486 ecItem_7 = true := by
  decide +kernel

@[expose] def ecItem_8 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(134, 0, ⟨24, 3, [4], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_8 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11487 ecItem_8 = true := by
  decide +kernel

@[expose] def ecItem_9 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(134, 0, ⟨24, 3, [5], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_9 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11488 ecItem_9 = true := by
  decide +kernel

@[expose] def ecItem_10 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 4, ⟨25, 26, [4], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (96093054052623075478500525174053680034) (0)⟩)]

private theorem hEC_10 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11489 ecItem_10 = true := by
  decide +kernel

@[expose] def ecItem_11 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 4, ⟨25, 26, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (82218955537920404616853706253294078710) (0)⟩)]

private theorem hEC_11 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11490 ecItem_11 = true := by
  decide +kernel

@[expose] def ecItem_12 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨25, 31, [31], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_12 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11491 ecItem_12 = true := by
  decide +kernel

@[expose] def ecItem_13 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(138, 1, ⟨25, 4, [3], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_13 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11492 ecItem_13 = true := by
  decide +kernel

@[expose] def ecItem_14 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(138, 1, ⟨25, 4, [7], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (5244325728270147415982633258890087179) (8263268619638218368597358157084729)⟩)]

private theorem hEC_14 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11493 ecItem_14 = true := by
  decide +kernel

@[expose] def ecItem_15 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(138, 1, ⟨25, 4, [26], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 30, 31], [(7, 8270067221837750057798330581254144), (26, 173699862312694450736354731445190656), (30, 140793589311802400732781062282805248), (31, 170275469680382769485424507551219712)]⟩, .directAw (3402823669209384634633746074317682115)⟩)]

private theorem hEC_15 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11494 ecItem_15 = true := by
  decide +kernel

@[expose] def ecItem_16 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(149, 0, ⟨27, 4, [4], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_16 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11495 ecItem_16 = true := by
  decide +kernel

@[expose] def ecItem_17 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 0, ⟨29, 4, [5], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_17 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11496 ecItem_17 = true := by
  decide +kernel

@[expose] def ecItem_18 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(165, 0, ⟨32, 4, [3], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_18 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11497 ecItem_18 = true := by
  decide +kernel

@[expose] def ecItem_19 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(193, 0, ⟨40, 4, [3], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_19 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11498 ecItem_19 = true := by
  decide +kernel

@[expose] def ecItem_20 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(193, 0, ⟨40, 4, [5], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_20 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11499 ecItem_20 = true := by
  decide +kernel

@[expose] def ecItem_21 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 4, ⟨41, 42, [3], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (82392917534200359021925005132743938324) (0)⟩)]

private theorem hEC_21 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11500 ecItem_21 = true := by
  decide +kernel

@[expose] def ecItem_22 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 4, ⟨41, 42, [5], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, true, none, .direct (96406185645926993407628863157063427340) (0)⟩)]

private theorem hEC_22 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11501 ecItem_22 = true := by
  decide +kernel

@[expose] def ecItem_23 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(197, 1, ⟨41, 5, [3], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_23 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11502 ecItem_23 = true := by
  decide +kernel

@[expose] def ecItem_24 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(197, 1, ⟨41, 5, [8], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (5244325728270147415982633258890087179) (8263268619638218368597358157084729)⟩)]

private theorem hEC_24 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11503 ecItem_24 = true := by
  decide +kernel

@[expose] def ecItem_25 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(197, 1, ⟨41, 5, [42], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 46, 47], [(8, 8270067221837750057798330581254144), (42, 173699862312694450736354731445190656), (46, 140793589311802400732781062282805248), (47, 170275469680382769485424507551219712)]⟩, .directAw (3402823669209384634633746074317682115)⟩)]

private theorem hEC_25 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11504 ecItem_25 = true := by
  decide +kernel

@[expose] def ecItem_26 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(214, 0, ⟨45, 5, [3], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_26 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11505 ecItem_26 = true := by
  decide +kernel

@[expose] def ecItem_27 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(223, 0, ⟨48, 5, [4], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_27 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11506 ecItem_27 = true := by
  decide +kernel

@[expose] def ecItem_28 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(249, 0, ⟨56, 5, [3], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_28 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11507 ecItem_28 = true := by
  decide +kernel

@[expose] def ecItem_29 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(249, 0, ⟨56, 5, [4], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_29 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11508 ecItem_29 = true := by
  decide +kernel

@[expose] def ecItem_30 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [18], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_30 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11509 ecItem_30 = true := by
  decide +kernel

@[expose] def ecItem_31 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [34], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_31 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11510 ecItem_31 = true := by
  decide +kernel

@[expose] def ecItem_32 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [50], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_32 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11511 ecItem_32 = true := by
  decide +kernel

@[expose] def ecItem_33 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 19031583697029283602014709466791936), (25, 163175429112172564108247721507291136), (26, 189217690927210881903847858931499008), (27, 124395080077837048507128388283006976), (29, 126720275031514163572027932513665024), (31, 172162719308277456951129209953058816), (32, 162572274354647335971341893873172480), (33, 249589276064905484979768308449411072), (34, 314972847848869468763081468087894016), (35, 198194830657427580691530534891814912), (37, 203415917717157598537466137546850304), (39, 307910886649402007702811651707240448), (40, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_33 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11512 ecItem_33 = true := by
  decide +kernel

@[expose] def ecItem_34 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 19031583697029283602014709466791936), (41, 163175429112172564108247721507291136), (42, 189217690927210881903847858931499008), (43, 124395080077837048507128388283006976), (45, 126720275031514163572027932513665024), (47, 172162719308277456951129209953058816), (48, 162572274354647335971341893873172480), (49, 249589276064905484979768308449411072), (50, 314972847848869468763081468087894016), (51, 198194830657427580691530534891814912), (53, 203415917717157598537466137546850304), (55, 307910886649402007702811651707240448), (56, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_34 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11513 ecItem_34 = true := by
  decide +kernel

@[expose] def ecItem_35 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 19031583697029283602014709466791936), (9, 163175429112172564108247721507291136), (10, 189217690927210881903847858931499008), (11, 124395080077837048507128388283006976), (13, 126720275031514163572027932513665024), (15, 172162719308277456951129209953058816), (16, 162572274354647335971341893873172480), (17, 249589276064905484979768308449411072), (18, 314972847848869468763081468087894016), (19, 198194830657427580691530534891814912), (21, 203415917717157598537466137546850304), (23, 307910886649402007702811651707240448), (24, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_35 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11514 ecItem_35 = true := by
  decide +kernel

@[expose] def ecItem_36 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [10], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 18782017815577630175537120801718272), (9, 158083773844639195994708149622800384), (10, 185117212499353351710924338462982144), (11, 123442846477468236144326683108835328), (13, 122164523489498674576941147456798720), (15, 180972052151744615992984746973986816), (16, 169298129985588303380401987757539328), (17, 257066292504134123017958735518629888), (18, 314562472514095170823969992561655808), (19, 204159431771148795144329619635699712), (21, 207007017181779317896062262338125824), (23, 298861108966156882449545881649676288), (24, 290707590239899810806601974189916160)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_36 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11515 ecItem_36 = true := by
  decide +kernel

@[expose] def ecItem_37 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [26], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 18782017815577630175537120801718272), (25, 158083773844639195994708149622800384), (26, 185117212499353351710924338462982144), (27, 123442846477468236144326683108835328), (29, 122164523489498674576941147456798720), (31, 180972052151744615992984746973986816), (32, 169298129985588303380401987757539328), (33, 257066292504134123017958735518629888), (34, 314562472514095170823969992561655808), (35, 204159431771148795144329619635699712), (37, 207007017181779317896062262338125824), (39, 298861108966156882449545881649676288), (40, 290707590239899810806601974189916160)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_37 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11516 ecItem_37 = true := by
  decide +kernel

@[expose] def ecItem_38 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [42], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 18782017815577630175537120801718272), (41, 158083773844639195994708149622800384), (42, 185117212499353351710924338462982144), (43, 123442846477468236144326683108835328), (45, 122164523489498674576941147456798720), (47, 180972052151744615992984746973986816), (48, 169298129985588303380401987757539328), (49, 257066292504134123017958735518629888), (50, 314562472514095170823969992561655808), (51, 204159431771148795144329619635699712), (53, 207007017181779317896062262338125824), (55, 298861108966156882449545881649676288), (56, 290707590239899810806601974189916160)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_38 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11517 ecItem_38 = true := by
  decide +kernel

@[expose] def ecItem_39 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 0, ⟨28, 7, [27], [4, 26], [27, 28, 29], false, true, false, none, .direct (910419465274142533491350594830196313) (11663050307405862925898483025713)⟩)]

private theorem hEC_39 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11518 ecItem_39 = true := by
  decide +kernel

@[expose] def ecItem_40 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(217, 0, ⟨46, 41, [47], [5, 42], [46, 47, 48], false, true, false, none, .direct (1420633508469993011050146361548700786) (190592183042906776678003723581387)⟩)]

private theorem hEC_40 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11519 ecItem_40 = true := by
  decide +kernel

@[expose] def ecItem_41 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 0, ⟨20, 6, [19], [3, 18], [19, 20, 21], false, true, false, none, .direct (1206573242252885027199505856680820512) (75702159312947422039569366796702)⟩)]

private theorem hEC_41 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11520 ecItem_41 = true := by
  decide +kernel

@[expose] def ecItem_42 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(130, 0, ⟨22, 17, [24], [3, 18], [22, 23, 24], false, true, false, none, .direct (633077388923961688072877482830075) (0)⟩)]

private theorem hEC_42 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11521 ecItem_42 = true := by
  decide +kernel

@[expose] def ecItem_43 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 0, ⟨38, 33, [40], [4, 34], [38, 39, 40], false, true, false, none, .direct (633077388923961688072877482830075) (0)⟩)]

private theorem hEC_43 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11522 ecItem_43 = true := by
  decide +kernel

@[expose] def ecItem_44 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(244, 0, ⟨54, 49, [56], [5, 50], [54, 55, 56], false, true, false, none, .direct (633077388923961688072877482830075) (0)⟩)]

private theorem hEC_44 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11523 ecItem_44 = true := by
  decide +kernel

@[expose] def ecItem_45 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(6, 14630971871210403074795750031360000), (9, 151329161311859298865583924979957760), (10, 180809606207825208521127550162829312), (11, 120136235455689351820722471052509184), (13, 118667517222646252193405008204529664), (15, 175762589239995549087824136179286016), (16, 164360844775508050803167140385914880), (18, 311654408162866623512869850522320896), (19, 201122543579609424830816946554404864), (21, 204315079386364375428806443110760448), (23, 296938779298827401741876292663377920), (24, 288741777117409673411266630442287104)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_45 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11524 ecItem_45 = true := by
  decide +kernel

@[expose] def ecItem_46 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(7, 14630971871210403074795750031360000), (25, 151329161311859298865583924979957760), (26, 180809606207825208521127550162829312), (27, 120136235455689351820722471052509184), (29, 118667517222646252193405008204529664), (31, 175762589239995549087824136179286016), (32, 164360844775508050803167140385914880), (34, 311654408162866623512869850522320896), (35, 201122543579609424830816946554404864), (37, 204315079386364375428806443110760448), (39, 296938779298827401741876292663377920), (40, 288741777117409673411266630442287104)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_46 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11525 ecItem_46 = true := by
  decide +kernel

@[expose] def ecItem_47 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(8, 14630971871210403074795750031360000), (41, 151329161311859298865583924979957760), (42, 180809606207825208521127550162829312), (43, 120136235455689351820722471052509184), (45, 118667517222646252193405008204529664), (47, 175762589239995549087824136179286016), (48, 164360844775508050803167140385914880), (50, 311654408162866623512869850522320896), (51, 201122543579609424830816946554404864), (53, 204315079386364375428806443110760448), (55, 296938779298827401741876292663377920), (56, 288741777117409673411266630442287104)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_47 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11526 ecItem_47 = true := by
  decide +kernel

@[expose] def ecItem_48 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [35], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11955100033046349057630694384074752), (26, 19840189865401846703547901810835456), (27, 18869020153547478366494834298978304), (29, 18446425236658210878418588652273664), (31, 17547517813160152289278004098498560), (32, 17497841134859060256031221412265984), (33, 29633242583461734968476766662819840), (34, 31925279608146265725537831442448384), (35, 23358004250764215741387615311495168), (37, 23827801619690074427364736269025280), (39, 32257332716012412615903063694114816), (40, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_48 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11527 ecItem_48 = true := by
  decide +kernel

@[expose] def ecItem_49 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [51], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11955100033046349057630694384074752), (42, 19840189865401846703547901810835456), (43, 18869020153547478366494834298978304), (45, 18446425236658210878418588652273664), (47, 17547517813160152289278004098498560), (48, 17497841134859060256031221412265984), (49, 29633242583461734968476766662819840), (50, 31925279608146265725537831442448384), (51, 23358004250764215741387615311495168), (53, 23827801619690074427364736269025280), (55, 32257332716012412615903063694114816), (56, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_49 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11528 ecItem_49 = true := by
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
    ∀ j, 11479 ≤ j → j < 11529 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11479 + (j - 11479) := by omega
  have hlt : j - 11479 < 50 := by omega
  rw [hsub]
  exact match j - 11479, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11479 ecItem_0 hEC_0 11479 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11480 ecItem_1 hEC_1 11480 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11481 ecItem_2 hEC_2 11481 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11482 ecItem_3 hEC_3 11482 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11483 ecItem_4 hEC_4 11483 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11484 ecItem_5 hEC_5 11484 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11485 ecItem_6 hEC_6 11485 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11486 ecItem_7 hEC_7 11486 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11487 ecItem_8 hEC_8 11487 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11488 ecItem_9 hEC_9 11488 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11489 ecItem_10 hEC_10 11489 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11490 ecItem_11 hEC_11 11490 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11491 ecItem_12 hEC_12 11491 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11492 ecItem_13 hEC_13 11492 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11493 ecItem_14 hEC_14 11493 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11494 ecItem_15 hEC_15 11494 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11495 ecItem_16 hEC_16 11495 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11496 ecItem_17 hEC_17 11496 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11497 ecItem_18 hEC_18 11497 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11498 ecItem_19 hEC_19 11498 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11499 ecItem_20 hEC_20 11499 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11500 ecItem_21 hEC_21 11500 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11501 ecItem_22 hEC_22 11501 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11502 ecItem_23 hEC_23 11502 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11503 ecItem_24 hEC_24 11503 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11504 ecItem_25 hEC_25 11504 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11505 ecItem_26 hEC_26 11505 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11506 ecItem_27 hEC_27 11506 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11507 ecItem_28 hEC_28 11507 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11508 ecItem_29 hEC_29 11508 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11509 ecItem_30 hEC_30 11509 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11510 ecItem_31 hEC_31 11510 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11511 ecItem_32 hEC_32 11511 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11512 ecItem_33 hEC_33 11512 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11513 ecItem_34 hEC_34 11513 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11514 ecItem_35 hEC_35 11514 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11515 ecItem_36 hEC_36 11515 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11516 ecItem_37 hEC_37 11516 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11517 ecItem_38 hEC_38 11517 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11518 ecItem_39 hEC_39 11518 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11519 ecItem_40 hEC_40 11519 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11520 ecItem_41 hEC_41 11520 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11521 ecItem_42 hEC_42 11521 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11522 ecItem_43 hEC_43 11522 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11523 ecItem_44 hEC_44 11523 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11524 ecItem_45 hEC_45 11524 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11525 ecItem_46 hEC_46 11525 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11526 ecItem_47 hEC_47 11526 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11527 ecItem_48 hEC_48 11527 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11528 ecItem_49 hEC_49 11528 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
