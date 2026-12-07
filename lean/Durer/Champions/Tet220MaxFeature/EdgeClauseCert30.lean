module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1500 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [21], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(9, 389882425006763372627368419000320), (10, 390457987561429274876327432814592), (11, 322031633974317305995310133149696), (13, 324596138509178423428851584466944), (15, 401917333251851089703199051874304), (16, 379991328417146657675292958523392), (17, 324295342511944055665464535154688), (18, 397439112446181029149785257410560), (21, 334083414407594818927150585872384), (23, 396456342593467098224457305554944), (24, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_1500 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8657 ecItem_1500 = true := by
  decide +kernel

@[expose] def ecItem_1501 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [37], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(25, 389882425006763372627368419000320), (26, 390457987561429274876327432814592), (27, 322031633974317305995310133149696), (29, 324596138509178423428851584466944), (31, 401917333251851089703199051874304), (32, 379991328417146657675292958523392), (33, 324295342511944055665464535154688), (34, 397439112446181029149785257410560), (37, 334083414407594818927150585872384), (39, 396456342593467098224457305554944), (40, 381233378672362986317579043209216)]⟩, .base⟩)]

private theorem hEC_1501 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8658 ecItem_1501 = true := by
  decide +kernel

@[expose] def ecItem_1502 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 15, 22, 23], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19, 20], [3, 12, 13, 15, 21, 22, 23, 24], false, true, false, none, .direct (404302938063217599549349157462464) (71307310034935235645928434346483)⟩)]

private theorem hEC_1502 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8659 ecItem_1502 = true := by
  decide +kernel

@[expose] def ecItem_1503 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 31, 38, 39], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35, 36], [4, 28, 29, 31, 37, 38, 39, 40], false, true, false, none, .direct (404302938063217599549349157462464) (71307310034935235645928434346483)⟩)]

private theorem hEC_1503 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8660 ecItem_1503 = true := by
  decide +kernel

@[expose] def ecItem_1504 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 15, 20, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18, 19], [3, 12, 13, 15, 20, 21, 22, 23, 24], false, true, false, none, .direct (481585293198124343724727309152900) (84952257515875208889717273366444)⟩)]

private theorem hEC_1504 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8661 ecItem_1504 = true := by
  decide +kernel

@[expose] def ecItem_1505 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 31, 36, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34, 35], [4, 28, 29, 31, 36, 37, 38, 39, 40], false, true, false, none, .direct (481585293198124343724727309152900) (84952257515875208889717273366444)⟩)]

private theorem hEC_1505 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8662 ecItem_1505 = true := by
  decide +kernel

@[expose] def ecItem_1506 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 15, 19, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18, 20], [3, 12, 13, 15, 19, 21, 22, 23, 24], false, true, false, none, .direct (561938102201316664070313291500148) (99145440723244406672054899873210)⟩)]

private theorem hEC_1506 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8663 ecItem_1506 = true := by
  decide +kernel

@[expose] def ecItem_1507 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 31, 35, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34, 36], [4, 28, 29, 31, 35, 37, 38, 39, 40], false, true, false, none, .direct (561938102201316664070313291500148) (99145440723244406672054899873210)⟩)]

private theorem hEC_1507 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8664 ecItem_1507 = true := by
  decide +kernel

@[expose] def ecItem_1508 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 11, 14, 17, 18], [3, 12, 13, 15, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (691513737410931306654826256037242) (121995015439354416892597230622418)⟩)]

private theorem hEC_1508 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8665 ecItem_1508 = true := by
  decide +kernel

@[expose] def ecItem_1509 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [28, 31, 35, 36, 38], [3, 5, 7, 25, 26, 27, 30, 33, 34], [4, 28, 29, 31, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (691513737410931306654826256037242) (121995015439354416892597230622418)⟩)]

private theorem hEC_1509 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8666 ecItem_1509 = true := by
  decide +kernel

@[expose] def ecItem_1510 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46, 50], [3, 4, 8, 41, 42, 44, 49, 52], [5, 43, 46, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2007334425297109021821430105174404) (508081259670664290832623329292787)⟩)]

private theorem hEC_1510 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8667 ecItem_1510 = true := by
  decide +kernel

@[expose] def ecItem_1511 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14, 18], [4, 5, 6, 9, 10, 12, 17, 20], [3, 11, 14, 15, 16, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2007334425297109021821430105174404) (508081259670664290832623329292787)⟩)]

private theorem hEC_1511 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8668 ecItem_1511 = true := by
  decide +kernel

@[expose] def ecItem_1512 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30, 34], [3, 5, 7, 25, 26, 28, 33, 36], [4, 27, 30, 31, 32, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (2007334425297109021821430105174404) (508081259670664290832623329292787)⟩)]

private theorem hEC_1512 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8669 ecItem_1512 = true := by
  decide +kernel

@[expose] def ecItem_1513 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 47, 51, 52, 54], [3, 4, 8, 41, 42, 49, 50], [5, 43, 44, 45, 46, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (987306030451972412532115227579504) (141113377575179245768722274601995)⟩)]

private theorem hEC_1513 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8670 ecItem_1513 = true := by
  decide +kernel

@[expose] def ecItem_1514 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 15, 19, 20, 22], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (987306030451972412532115227579504) (141113377575179245768722274601995)⟩)]

private theorem hEC_1514 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8671 ecItem_1514 = true := by
  decide +kernel

@[expose] def ecItem_1515 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 50], [3, 4, 8, 41, 42, 49, 51, 52], [5, 43, 44, 46, 47, 48, 50, 53, 54, 55, 56], false, true, false, none, .direct (2041267633710678898707694267056758) (516700872457338321359672043374968)⟩)]

private theorem hEC_1515 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8672 ecItem_1515 = true := by
  decide +kernel

@[expose] def ecItem_1516 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 18], [4, 5, 6, 9, 10, 17, 19, 20], [3, 11, 12, 14, 15, 16, 18, 21, 22, 23, 24], false, true, false, none, .direct (2041267633710678898707694267056758) (516700872457338321359672043374968)⟩)]

private theorem hEC_1516 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8673 ecItem_1516 = true := by
  decide +kernel

@[expose] def ecItem_1517 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 47, 51, 52], [3, 4, 8, 41, 42, 49, 50, 54], [5, 43, 44, 45, 46, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (862420355336982952090449368160212) (123301612076546908925163399789358)⟩)]

private theorem hEC_1517 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8674 ecItem_1517 = true := by
  decide +kernel

@[expose] def ecItem_1518 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 17, 18, 22], [3, 11, 12, 13, 14, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (862420355336982952090449368160212) (123301612076546908925163399789358)⟩)]

private theorem hEC_1518 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8675 ecItem_1518 = true := by
  decide +kernel

@[expose] def ecItem_1519 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 44, 46, 50, 51], [3, 4, 8, 41, 42, 49, 52], [5, 43, 44, 46, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2241689687412808517497414283927039) (567497943954145181449317400397594)⟩)]

private theorem hEC_1519 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8676 ecItem_1519 = true := by
  decide +kernel

@[expose] def ecItem_1520 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 12, 14, 18, 19], [4, 5, 6, 9, 10, 17, 20], [3, 11, 12, 14, 15, 16, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2241689687412808517497414283927039) (567497943954145181449317400397594)⟩)]

private theorem hEC_1520 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8677 ecItem_1520 = true := by
  decide +kernel

@[expose] def ecItem_1521 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 47, 51, 52], [3, 4, 8, 41, 42, 43, 49, 50, 54], [5, 44, 45, 46, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (715483433890254247745517092222668) (102296869630327641532143495897493)⟩)]

private theorem hEC_1521 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8678 ecItem_1521 = true := by
  decide +kernel

@[expose] def ecItem_1522 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 11, 17, 18, 22], [3, 12, 13, 14, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (715483433890254247745517092222668) (102296869630327641532143495897493)⟩)]

private theorem hEC_1522 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8679 ecItem_1522 = true := by
  decide +kernel

@[expose] def ecItem_1523 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 51, 52], [3, 4, 8, 41, 42, 43, 47, 49, 50, 54], [5, 44, 45, 46, 48, 51, 52, 55, 56], false, true, false, none, .direct (600152620347832200265298024716055) (85773067314451256247598231961633)⟩)]

private theorem hEC_1523 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8680 ecItem_1523 = true := by
  decide +kernel

@[expose] def ecItem_1524 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 19, 20], [4, 5, 6, 9, 10, 11, 15, 17, 18, 22], [3, 12, 13, 14, 16, 19, 20, 23, 24], false, true, false, none, .direct (600152620347832200265298024716055) (85773067314451256247598231961633)⟩)]

private theorem hEC_1524 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8681 ecItem_1524 = true := by
  decide +kernel

@[expose] def ecItem_1525 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 51, 52], [3, 4, 8, 41, 42, 47, 49, 50, 54], [5, 43, 44, 45, 46, 48, 51, 52, 55, 56], false, true, false, none, .direct (747089825395231161051440067826397) (106777813164154715104960702648581)⟩)]

private theorem hEC_1525 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8682 ecItem_1525 = true := by
  decide +kernel

@[expose] def ecItem_1526 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 19, 20], [4, 5, 6, 9, 10, 15, 17, 18, 22], [3, 11, 12, 13, 14, 16, 19, 20, 23, 24], false, true, false, none, .direct (747089825395231161051440067826397) (106777813164154715104960702648581)⟩)]

private theorem hEC_1526 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8683 ecItem_1526 = true := by
  decide +kernel

@[expose] def ecItem_1527 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 51, 52, 54], [3, 4, 8, 41, 42, 47, 49, 50], [5, 43, 44, 45, 46, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (871975757955391717461351971047800) (124589581748701182081576826767271)⟩)]

private theorem hEC_1527 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8684 ecItem_1527 = true := by
  decide +kernel

@[expose] def ecItem_1528 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 19, 20, 22], [4, 5, 6, 9, 10, 15, 17, 18], [3, 11, 12, 13, 14, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (871975757955391717461351971047800) (124589581748701182081576826767271)⟩)]

private theorem hEC_1528 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8685 ecItem_1528 = true := by
  decide +kernel

@[expose] def ecItem_1529 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 47, 51, 52], [3, 4, 8, 41, 42, 43, 46, 49, 50, 54], [5, 44, 45, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (617390104926795137372890533505918) (88252073619698909143892952025443)⟩)]

private theorem hEC_1529 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8686 ecItem_1529 = true := by
  decide +kernel

@[expose] def ecItem_1530 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 15, 19, 20], [4, 5, 6, 9, 10, 11, 14, 17, 18, 22], [3, 12, 13, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (617390104926795137372890533505918) (88252073619698909143892952025443)⟩)]

private theorem hEC_1530 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8687 ecItem_1530 = true := by
  decide +kernel

@[expose] def ecItem_1531 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 51, 52], [3, 4, 8, 41, 42, 46, 47, 49, 50, 54], [5, 43, 44, 45, 48, 51, 52, 55, 56], false, true, false, none, .direct (648996544936148284276141146827692) (92733017732378585929479397880488)⟩)]

private theorem hEC_1531 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8688 ecItem_1531 = true := by
  decide +kernel

@[expose] def ecItem_1532 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 19, 20], [4, 5, 6, 9, 10, 14, 15, 17, 18, 22], [3, 11, 12, 13, 16, 19, 20, 23, 24], false, true, false, none, .direct (648996544936148284276141146827692) (92733017732378585929479397880488)⟩)]

private theorem hEC_1532 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8689 ecItem_1532 = true := by
  decide +kernel

@[expose] def ecItem_1533 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27], [3, 5, 28, 30, 36, 38], [4, 7, 25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 364345519431198731430326320496640), (25, 10359491839634869111656093302390784), (26, 13433473063566371700202465270956032), (27, 8884061123571219365268842078011392), (31, 12461846645042068037760005695340544), (32, 11650279839755783555440922314407936), (33, 12700819953530293330781772269486080), (34, 17024464665895662786132517719113728), (35, 10533513237304181602038537005301760), (37, 10859409325713683519224792165122048), (39, 16938404389042581224517715913342976), (40, 16226722609423408094515374808104960)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1533 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8690 ecItem_1533 = true := by
  decide +kernel

@[expose] def ecItem_1534 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43], [3, 4, 44, 46, 52, 54], [5, 8, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 364345519431198731430326320496640), (41, 10359491839634869111656093302390784), (42, 13433473063566371700202465270956032), (43, 8884061123571219365268842078011392), (47, 12461846645042068037760005695340544), (48, 11650279839755783555440922314407936), (49, 12700819953530293330781772269486080), (50, 17024464665895662786132517719113728), (51, 10533513237304181602038537005301760), (53, 10859409325713683519224792165122048), (55, 16938404389042581224517715913342976), (56, 16226722609423408094515374808104960)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1534 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8691 ecItem_1534 = true := by
  decide +kernel

@[expose] def ecItem_1535 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11], [4, 5, 12, 14, 20, 22], [3, 6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 364345519431198731430326320496640), (9, 10359491839634869111656093302390784), (10, 13433473063566371700202465270956032), (11, 8884061123571219365268842078011392), (15, 12461846645042068037760005695340544), (16, 11650279839755783555440922314407936), (17, 12700819953530293330781772269486080), (18, 17024464665895662786132517719113728), (19, 10533513237304181602038537005301760), (21, 10859409325713683519224792165122048), (23, 16938404389042581224517715913342976), (24, 16226722609423408094515374808104960)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1535 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8692 ecItem_1535 = true := by
  decide +kernel

@[expose] def ecItem_1536 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 36], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35, 38, 39], [4, 27, 32, 36, 37, 40], false, true, false, none, .direct (258350801894331442594500857267550) (65455630293173772731329216185991)⟩)]

private theorem hEC_1536 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8693 ecItem_1536 = true := by
  decide +kernel

@[expose] def ecItem_1537 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 52], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51, 54, 55], [5, 43, 48, 52, 53, 56], false, true, false, none, .direct (258350801894331442594500857267550) (65455630293173772731329216185991)⟩)]

private theorem hEC_1537 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8694 ecItem_1537 = true := by
  decide +kernel

@[expose] def ecItem_1538 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 20], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 22, 23], [3, 11, 16, 20, 21, 24], false, true, false, none, .direct (258350801894331442594500857267550) (65455630293173772731329216185991)⟩)]

private theorem hEC_1538 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8695 ecItem_1538 = true := by
  decide +kernel

@[expose] def ecItem_1539 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 36, 39], [3, 5, 7, 25, 26, 28, 30, 31, 33, 34, 35, 38], [4, 27, 32, 36, 37, 39, 40], false, true, false, none, .direct (361838265011808913636536015381024) (91603086233274580135925845653538)⟩)]

private theorem hEC_1539 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8696 ecItem_1539 = true := by
  decide +kernel

@[expose] def ecItem_1540 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 52, 55], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50, 51, 54], [5, 43, 48, 52, 53, 55, 56], false, true, false, none, .direct (361838265011808913636536015381024) (91603086233274580135925845653538)⟩)]

private theorem hEC_1540 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8697 ecItem_1540 = true := by
  decide +kernel

@[expose] def ecItem_1541 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 20, 23], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18, 19, 22], [3, 11, 16, 20, 21, 23, 24], false, true, false, none, .direct (361838265011808913636536015381024) (91603086233274580135925845653538)⟩)]

private theorem hEC_1541 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8698 ecItem_1541 = true := by
  decide +kernel

@[expose] def ecItem_1542 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15, 22], [4, 5, 6, 9, 10, 11, 17, 18, 19, 20], [3, 12, 13, 14, 15, 16, 21, 22, 23], false, true, false, none, .direct (465339419450394949571002955934431) (127789639890817126086881502150088)⟩)]

private theorem hEC_1542 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8699 ecItem_1542 = true := by
  decide +kernel

@[expose] def ecItem_1543 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31, 38], [3, 5, 7, 25, 26, 27, 33, 34, 35, 36], [4, 28, 29, 30, 31, 32, 37, 38, 39], false, true, false, none, .direct (465339419450394949571002955934431) (127789639890817126086881502150088)⟩)]

private theorem hEC_1543 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8700 ecItem_1543 = true := by
  decide +kernel

@[expose] def ecItem_1544 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47, 54], [3, 4, 8, 41, 42, 43, 49, 50, 51, 52], [5, 44, 45, 46, 47, 48, 53, 54, 55], false, true, false, none, .direct (465339419450394949571002955934431) (127789639890817126086881502150088)⟩)]

private theorem hEC_1544 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8701 ecItem_1544 = true := by
  decide +kernel

@[expose] def ecItem_1545 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15, 20, 22], [4, 5, 6, 9, 10, 11, 17, 18, 19], [3, 12, 13, 14, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (605094532210610966694888379109719) (166127633342214836525719063492367)⟩)]

private theorem hEC_1545 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8702 ecItem_1545 = true := by
  decide +kernel

@[expose] def ecItem_1546 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31, 36, 38], [3, 5, 7, 25, 26, 27, 33, 34, 35], [4, 28, 29, 30, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (605094532210610966694888379109719) (166127633342214836525719063492367)⟩)]

private theorem hEC_1546 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8703 ecItem_1546 = true := by
  decide +kernel

@[expose] def ecItem_1547 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47, 52, 54], [3, 4, 8, 41, 42, 43, 49, 50, 51], [5, 44, 45, 46, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (605094532210610966694888379109719) (166127633342214836525719063492367)⟩)]

private theorem hEC_1547 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8704 ecItem_1547 = true := by
  decide +kernel

@[expose] def ecItem_1548 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15, 22], [4, 5, 6, 9, 10, 17, 18, 19, 20], [3, 11, 12, 13, 14, 15, 16, 21, 22, 23], false, true, false, none, .direct (609317864443154247734788050861038) (167326424446786997288870718190813)⟩)]

private theorem hEC_1548 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8705 ecItem_1548 = true := by
  decide +kernel

@[expose] def ecItem_1549 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31, 38], [3, 5, 7, 25, 26, 33, 34, 35, 36], [4, 27, 28, 29, 30, 31, 32, 37, 38, 39], false, true, false, none, .direct (609317864443154247734788050861038) (167326424446786997288870718190813)⟩)]

private theorem hEC_1549 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8706 ecItem_1549 = true := by
  decide +kernel

theorem hEdgeClauseChunk_30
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
    ∀ j, 8657 ≤ j → j < 8707 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8657 + (j - 8657) := by omega
  have hlt : j - 8657 < 50 := by omega
  rw [hsub]
  exact match j - 8657, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8657 ecItem_1500 hEC_1500 8657 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8658 ecItem_1501 hEC_1501 8658 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8659 ecItem_1502 hEC_1502 8659 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8660 ecItem_1503 hEC_1503 8660 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8661 ecItem_1504 hEC_1504 8661 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8662 ecItem_1505 hEC_1505 8662 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8663 ecItem_1506 hEC_1506 8663 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8664 ecItem_1507 hEC_1507 8664 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8665 ecItem_1508 hEC_1508 8665 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8666 ecItem_1509 hEC_1509 8666 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8667 ecItem_1510 hEC_1510 8667 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8668 ecItem_1511 hEC_1511 8668 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8669 ecItem_1512 hEC_1512 8669 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8670 ecItem_1513 hEC_1513 8670 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8671 ecItem_1514 hEC_1514 8671 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8672 ecItem_1515 hEC_1515 8672 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8673 ecItem_1516 hEC_1516 8673 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8674 ecItem_1517 hEC_1517 8674 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8675 ecItem_1518 hEC_1518 8675 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8676 ecItem_1519 hEC_1519 8676 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8677 ecItem_1520 hEC_1520 8677 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8678 ecItem_1521 hEC_1521 8678 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8679 ecItem_1522 hEC_1522 8679 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8680 ecItem_1523 hEC_1523 8680 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8681 ecItem_1524 hEC_1524 8681 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8682 ecItem_1525 hEC_1525 8682 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8683 ecItem_1526 hEC_1526 8683 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8684 ecItem_1527 hEC_1527 8684 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8685 ecItem_1528 hEC_1528 8685 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8686 ecItem_1529 hEC_1529 8686 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8687 ecItem_1530 hEC_1530 8687 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8688 ecItem_1531 hEC_1531 8688 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8689 ecItem_1532 hEC_1532 8689 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8690 ecItem_1533 hEC_1533 8690 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8691 ecItem_1534 hEC_1534 8691 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8692 ecItem_1535 hEC_1535 8692 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8693 ecItem_1536 hEC_1536 8693 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8694 ecItem_1537 hEC_1537 8694 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8695 ecItem_1538 hEC_1538 8695 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8696 ecItem_1539 hEC_1539 8696 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8697 ecItem_1540 hEC_1540 8697 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8698 ecItem_1541 hEC_1541 8698 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8699 ecItem_1542 hEC_1542 8699 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8700 ecItem_1543 hEC_1543 8700 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8701 ecItem_1544 hEC_1544 8701 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8702 ecItem_1545 hEC_1545 8702 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8703 ecItem_1546 hEC_1546 8703 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8704 ecItem_1547 hEC_1547 8704 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8705 ecItem_1548 hEC_1548 8705 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8706 ecItem_1549 hEC_1549 8706 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
