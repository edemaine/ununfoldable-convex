module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1850 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 15, 20, 22], [4, 5, 6, 9, 10, 17, 18, 19], [3, 11, 12, 13, 14, 15, 20, 21, 22, 23, 24], false, true, false, none, .direct (714917926154851392970856781327381) (126152374549010887436987184431864)⟩)]

private theorem hEC_1850 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9007 ecItem_1850 = true := by
  decide +kernel

@[expose] def ecItem_1851 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 31, 36, 38], [3, 5, 7, 25, 26, 33, 34, 35], [4, 27, 28, 29, 30, 31, 36, 37, 38, 39, 40], false, true, false, none, .direct (714917926154851392970856781327381) (126152374549010887436987184431864)⟩)]

private theorem hEC_1851 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9008 ecItem_1851 = true := by
  decide +kernel

@[expose] def ecItem_1852 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 15, 19, 20], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1021162442057285756597341766260291) (0)⟩)]

private theorem hEC_1852 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9009 ecItem_1852 = true := by
  decide +kernel

@[expose] def ecItem_1853 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 31, 35, 36], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1021162442057285756597341766260291) (0)⟩)]

private theorem hEC_1853 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9010 ecItem_1853 = true := by
  decide +kernel

@[expose] def ecItem_1854 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [46, 50], [3, 4, 8, 41, 42, 44, 49, 52], [5, 43, 45, 46, 47, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2132074810313482420612700916424023) (0)⟩)]

private theorem hEC_1854 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9011 ecItem_1854 = true := by
  decide +kernel

@[expose] def ecItem_1855 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [14, 18], [4, 5, 6, 9, 10, 12, 17, 20], [3, 11, 13, 14, 15, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2132074810313482420612700916424023) (0)⟩)]

private theorem hEC_1855 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9012 ecItem_1855 = true := by
  decide +kernel

@[expose] def ecItem_1856 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [30, 34], [3, 5, 7, 25, 26, 28, 33, 36], [4, 27, 29, 30, 31, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (2132074810313482420612700916424023) (0)⟩)]

private theorem hEC_1856 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9013 ecItem_1856 = true := by
  decide +kernel

@[expose] def ecItem_1857 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [43, 44, 46, 47, 50], [3, 4, 8, 41, 42, 49, 51, 52], [5, 43, 44, 45, 46, 47, 50, 53, 54, 55, 56], false, true, false, none, .direct (2163976188888606680195750270470107) (381497875410789758249670224686561)⟩)]

private theorem hEC_1857 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9014 ecItem_1857 = true := by
  decide +kernel

@[expose] def ecItem_1858 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 14, 15, 18], [4, 5, 6, 9, 10, 17, 19, 20], [3, 11, 12, 13, 14, 15, 18, 21, 22, 23, 24], false, true, false, none, .direct (2163976188888606680195750270470107) (381497875410789758249670224686561)⟩)]

private theorem hEC_1858 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9015 ecItem_1858 = true := by
  decide +kernel

@[expose] def ecItem_1859 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 30, 31, 34], [3, 5, 7, 25, 26, 33, 35, 36], [4, 27, 28, 29, 30, 31, 34, 37, 38, 39, 40], false, true, false, none, .direct (2163976188888606680195750270470107) (381497875410789758249670224686561)⟩)]

private theorem hEC_1859 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9016 ecItem_1859 = true := by
  decide +kernel

@[expose] def ecItem_1860 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 15, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18, 19], [3, 11, 12, 13, 15, 16, 20, 21, 22, 23], false, true, false, none, .direct (655530925348333067504020355257903) (179926305568827934941242944645962)⟩)]

private theorem hEC_1860 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9017 ecItem_1860 = true := by
  decide +kernel

@[expose] def ecItem_1861 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 31, 36, 38], [3, 5, 7, 25, 26, 30, 33, 34, 35], [4, 27, 28, 29, 31, 32, 36, 37, 38, 39], false, true, false, none, .direct (655530925348333067504020355257903) (179926305568827934941242944645962)⟩)]

private theorem hEC_1861 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9018 ecItem_1861 = true := by
  decide +kernel

@[expose] def ecItem_1862 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 47, 52, 54], [3, 4, 8, 41, 42, 46, 49, 50, 51], [5, 43, 44, 45, 47, 48, 52, 53, 54, 55], false, true, false, none, .direct (655530925348333067504020355257903) (179926305568827934941242944645962)⟩)]

private theorem hEC_1862 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9019 ecItem_1862 = true := by
  decide +kernel

@[expose] def ecItem_1863 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [47], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 253324836836871689124400943071232), (42, 13056413733199598534189059946840064), (43, 9113615870087281410862120043544576), (45, 9308964729981349454052803947266048), (47, 12396373672263022930471542948102144), (48, 11093280137255596464231768129536000), (49, 13136611327196097844391484174893056), (50, 15925352345827179659044175386509312), (51, 10903609024341545473309108363853824), (53, 10620724152617842045361619914981376), (55, 16587367881515020931918635143790592), (56, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1863 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9020 ecItem_1863 = true := by
  decide +kernel

@[expose] def ecItem_1864 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [15], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 253324836836871689124400943071232), (10, 13056413733199598534189059946840064), (11, 9113615870087281410862120043544576), (13, 9308964729981349454052803947266048), (15, 12396373672263022930471542948102144), (16, 11093280137255596464231768129536000), (17, 13136611327196097844391484174893056), (18, 15925352345827179659044175386509312), (19, 10903609024341545473309108363853824), (21, 10620724152617842045361619914981376), (23, 16587367881515020931918635143790592), (24, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1864 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9021 ecItem_1864 = true := by
  decide +kernel

@[expose] def ecItem_1865 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [31], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 253324836836871689124400943071232), (26, 13056413733199598534189059946840064), (27, 9113615870087281410862120043544576), (29, 9308964729981349454052803947266048), (31, 12396373672263022930471542948102144), (32, 11093280137255596464231768129536000), (33, 13136611327196097844391484174893056), (34, 15925352345827179659044175386509312), (35, 10903609024341545473309108363853824), (37, 10620724152617842045361619914981376), (39, 16587367881515020931918635143790592), (40, 15767126649745526058576714299080704)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1865 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9022 ecItem_1865 = true := by
  decide +kernel

@[expose] def ecItem_1866 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27, 30, 34, 36], [3, 5, 7, 25, 26, 28, 31, 33, 35], [4, 27, 29, 30, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2311953232375982982756707047680733) (330021534726829934081058785090563)⟩)]

private theorem hEC_1866 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9023 ecItem_1866 = true := by
  decide +kernel

@[expose] def ecItem_1867 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 50, 52], [3, 4, 8, 41, 42, 44, 47, 49, 51], [5, 43, 45, 46, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2311953232375982982756707047680733) (330021534726829934081058785090563)⟩)]

private theorem hEC_1867 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9024 ecItem_1867 = true := by
  decide +kernel

@[expose] def ecItem_1868 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 18, 20], [4, 5, 6, 9, 10, 12, 15, 17, 19], [3, 11, 13, 14, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2311953232375982982756707047680733) (330021534726829934081058785090563)⟩)]

private theorem hEC_1868 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9025 ecItem_1868 = true := by
  decide +kernel

@[expose] def ecItem_1869 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [30, 34, 36], [3, 5, 7, 25, 26, 27, 28, 31, 33, 35], [4, 29, 30, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2165020347030104379198740675179947) (309016840596175980489027518127576)⟩)]

private theorem hEC_1869 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9026 ecItem_1869 = true := by
  decide +kernel

@[expose] def ecItem_1870 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46, 50, 52], [3, 4, 8, 41, 42, 43, 44, 47, 49, 51], [5, 45, 46, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2165020347030104379198740675179947) (309016840596175980489027518127576)⟩)]

private theorem hEC_1870 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9027 ecItem_1870 = true := by
  decide +kernel

@[expose] def ecItem_1871 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14, 18, 20], [4, 5, 6, 9, 10, 11, 12, 15, 17, 19], [3, 13, 14, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2165020347030104379198740675179947) (309016840596175980489027518127576)⟩)]

private theorem hEC_1871 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9028 ecItem_1871 = true := by
  decide +kernel

@[expose] def ecItem_1872 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [26, 34], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (4007465747526853054413287467481907) (0)⟩)]

private theorem hEC_1872 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9029 ecItem_1872 = true := by
  decide +kernel

@[expose] def ecItem_1873 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [42, 50], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (4007465747526853054413287467481907) (0)⟩)]

private theorem hEC_1873 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9030 ecItem_1873 = true := by
  decide +kernel

@[expose] def ecItem_1874 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [10, 18], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (4007465747526853054413287467481907) (0)⟩)]

private theorem hEC_1874 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9031 ecItem_1874 = true := by
  decide +kernel

@[expose] def ecItem_1875 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27, 28, 30, 31, 34, 36], [3, 5, 7, 25, 26, 33, 35], [4, 27, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2503276110271732420348111575290115) (357416025743380142962147798580729)⟩)]

private theorem hEC_1875 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9032 ecItem_1875 = true := by
  decide +kernel

@[expose] def ecItem_1876 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 47, 50, 52], [3, 4, 8, 41, 42, 49, 51], [5, 43, 44, 45, 46, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2503276110271732420348111575290115) (357416025743380142962147798580729)⟩)]

private theorem hEC_1876 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9033 ecItem_1876 = true := by
  decide +kernel

@[expose] def ecItem_1877 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 15, 18, 20], [4, 5, 6, 9, 10, 17, 19], [3, 11, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2503276110271732420348111575290115) (357416025743380142962147798580729)⟩)]

private theorem hEC_1877 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9034 ecItem_1877 = true := by
  decide +kernel

@[expose] def ecItem_1878 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [28, 30, 31, 34, 36], [3, 5, 7, 25, 26, 27, 33, 35], [4, 28, 29, 30, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2356343692176033870900645337794802) (336411337218377976278256613544663)⟩)]

private theorem hEC_1878 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9035 ecItem_1878 = true := by
  decide +kernel

@[expose] def ecItem_1879 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 47, 50, 52], [3, 4, 8, 41, 42, 43, 49, 51], [5, 44, 45, 46, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2356343692176033870900645337794802) (336411337218377976278256613544663)⟩)]

private theorem hEC_1879 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9036 ecItem_1879 = true := by
  decide +kernel

@[expose] def ecItem_1880 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 15, 18, 20], [4, 5, 6, 9, 10, 11, 17, 19], [3, 12, 13, 14, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2356343692176033870900645337794802) (336411337218377976278256613544663)⟩)]

private theorem hEC_1880 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9037 ecItem_1880 = true := by
  decide +kernel

@[expose] def ecItem_1881 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [28, 30, 34, 36], [3, 5, 7, 25, 26, 27, 31, 33, 35], [4, 28, 29, 30, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2241016459210583715705699083918791) (319887577836861415972530598363288)⟩)]

private theorem hEC_1881 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9038 ecItem_1881 = true := by
  decide +kernel

@[expose] def ecItem_1882 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 46, 50, 52], [3, 4, 8, 41, 42, 43, 47, 49, 51], [5, 44, 45, 46, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2241016459210583715705699083918791) (319887577836861415972530598363288)⟩)]

private theorem hEC_1882 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9039 ecItem_1882 = true := by
  decide +kernel

@[expose] def ecItem_1883 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 14, 18, 20], [4, 5, 6, 9, 10, 11, 15, 17, 19], [3, 12, 13, 14, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2241016459210583715705699083918791) (319887577836861415972530598363288)⟩)]

private theorem hEC_1883 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9040 ecItem_1883 = true := by
  decide +kernel

@[expose] def ecItem_1884 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27, 28, 30, 34, 36], [3, 5, 7, 25, 26, 31, 33, 35], [4, 27, 28, 29, 30, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2387949160891786616264328372841874) (340892269765333685655791068943286)⟩)]

private theorem hEC_1884 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9041 ecItem_1884 = true := by
  decide +kernel

@[expose] def ecItem_1885 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 46, 50, 52], [3, 4, 8, 41, 42, 47, 49, 51], [5, 43, 44, 45, 46, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2387949160891786616264328372841874) (340892269765333685655791068943286)⟩)]

private theorem hEC_1885 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9042 ecItem_1885 = true := by
  decide +kernel

@[expose] def ecItem_1886 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 14, 18, 20], [4, 5, 6, 9, 10, 15, 17, 19], [3, 11, 12, 13, 14, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2387949160891786616264328372841874) (340892269765333685655791068943286)⟩)]

private theorem hEC_1886 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9043 ecItem_1886 = true := by
  decide +kernel

@[expose] def ecItem_1887 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 51, 52], [3, 4, 8, 41, 42, 44, 47, 49, 50, 54], [5, 43, 45, 46, 48, 51, 52, 55, 56], false, true, false, none, .direct (671091573072530855431967728888430) (95907050289909520530882910963102)⟩)]

private theorem hEC_1887 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9044 ecItem_1887 = true := by
  decide +kernel

@[expose] def ecItem_1888 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 19, 20], [4, 5, 6, 9, 10, 12, 15, 17, 18, 22], [3, 11, 13, 14, 16, 19, 20, 23, 24], false, true, false, none, .direct (671091573072530855431967728888430) (95907050289909520530882910963102)⟩)]

private theorem hEC_1888 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9045 ecItem_1888 = true := by
  decide +kernel

@[expose] def ecItem_1889 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 47, 51, 52], [3, 4, 8, 41, 42, 44, 49, 50, 54], [5, 43, 45, 46, 47, 48, 51, 52, 55, 56], false, true, false, none, .direct (786422249322631202320605517044112) (112430850958796641831226096881251)⟩)]

private theorem hEC_1889 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9046 ecItem_1889 = true := by
  decide +kernel

@[expose] def ecItem_1890 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 15, 19, 20], [4, 5, 6, 9, 10, 12, 17, 18, 22], [3, 11, 13, 14, 15, 16, 19, 20, 23, 24], false, true, false, none, .direct (786422249322631202320605517044112) (112430850958796641831226096881251)⟩)]

private theorem hEC_1890 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9047 ecItem_1890 = true := by
  decide +kernel

@[expose] def ecItem_1891 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [34, 36], [3, 5, 7, 25, 26, 28, 30, 33, 35], [4, 27, 29, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2592948157795017497973473799968958) (0)⟩)]

private theorem hEC_1891 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9048 ecItem_1891 = true := by
  decide +kernel

@[expose] def ecItem_1892 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [50, 52], [3, 4, 8, 41, 42, 44, 46, 49, 51], [5, 43, 45, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2592948157795017497973473799968958) (0)⟩)]

private theorem hEC_1892 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9049 ecItem_1892 = true := by
  decide +kernel

@[expose] def ecItem_1893 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [18, 20], [4, 5, 6, 9, 10, 12, 14, 17, 19], [3, 11, 13, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2592948157795017497973473799968958) (0)⟩)]

private theorem hEC_1893 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9050 ecItem_1893 = true := by
  decide +kernel

@[expose] def ecItem_1894 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27, 28, 31, 34, 36], [3, 5, 7, 25, 26, 30, 33, 35], [4, 27, 28, 29, 31, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2405186033092013673403006192753859) (343371268711308444042121210630731)⟩)]

private theorem hEC_1894 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9051 ecItem_1894 = true := by
  decide +kernel

@[expose] def ecItem_1895 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 44, 47, 50, 52], [3, 4, 8, 41, 42, 46, 49, 51], [5, 43, 44, 45, 47, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2405186033092013673403006192753859) (343371268711308444042121210630731)⟩)]

private theorem hEC_1895 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9052 ecItem_1895 = true := by
  decide +kernel

@[expose] def ecItem_1896 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 12, 15, 18, 20], [4, 5, 6, 9, 10, 14, 17, 19], [3, 11, 12, 13, 15, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2405186033092013673403006192753859) (343371268711308444042121210630731)⟩)]

private theorem hEC_1896 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9053 ecItem_1896 = true := by
  decide +kernel

@[expose] def ecItem_1897 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [28, 34, 36], [3, 5, 7, 25, 26, 30, 31, 33, 35], [4, 27, 28, 29, 32, 34, 36, 38, 39, 40], false, true, false, none, .direct (2216392468379489111932093765996698) (316345163592373270522078145644479)⟩)]

private theorem hEC_1897 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9054 ecItem_1897 = true := by
  decide +kernel

@[expose] def ecItem_1898 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44, 50, 52], [3, 4, 8, 41, 42, 46, 47, 49, 51], [5, 43, 44, 45, 48, 50, 52, 54, 55, 56], false, true, false, none, .direct (2216392468379489111932093765996698) (316345163592373270522078145644479)⟩)]

private theorem hEC_1898 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9055 ecItem_1898 = true := by
  decide +kernel

@[expose] def ecItem_1899 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12, 18, 20], [4, 5, 6, 9, 10, 14, 15, 17, 19], [3, 11, 12, 13, 16, 18, 20, 22, 23, 24], false, true, false, none, .direct (2216392468379489111932093765996698) (316345163592373270522078145644479)⟩)]

private theorem hEC_1899 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9056 ecItem_1899 = true := by
  decide +kernel

theorem hEdgeClauseChunk_37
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
    ∀ j, 9007 ≤ j → j < 9057 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9007 + (j - 9007) := by omega
  have hlt : j - 9007 < 50 := by omega
  rw [hsub]
  exact match j - 9007, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9007 ecItem_1850 hEC_1850 9007 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9008 ecItem_1851 hEC_1851 9008 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9009 ecItem_1852 hEC_1852 9009 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9010 ecItem_1853 hEC_1853 9010 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9011 ecItem_1854 hEC_1854 9011 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9012 ecItem_1855 hEC_1855 9012 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9013 ecItem_1856 hEC_1856 9013 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9014 ecItem_1857 hEC_1857 9014 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9015 ecItem_1858 hEC_1858 9015 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9016 ecItem_1859 hEC_1859 9016 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9017 ecItem_1860 hEC_1860 9017 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9018 ecItem_1861 hEC_1861 9018 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9019 ecItem_1862 hEC_1862 9019 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9020 ecItem_1863 hEC_1863 9020 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9021 ecItem_1864 hEC_1864 9021 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9022 ecItem_1865 hEC_1865 9022 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9023 ecItem_1866 hEC_1866 9023 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9024 ecItem_1867 hEC_1867 9024 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9025 ecItem_1868 hEC_1868 9025 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9026 ecItem_1869 hEC_1869 9026 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9027 ecItem_1870 hEC_1870 9027 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9028 ecItem_1871 hEC_1871 9028 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9029 ecItem_1872 hEC_1872 9029 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9030 ecItem_1873 hEC_1873 9030 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9031 ecItem_1874 hEC_1874 9031 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9032 ecItem_1875 hEC_1875 9032 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9033 ecItem_1876 hEC_1876 9033 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9034 ecItem_1877 hEC_1877 9034 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9035 ecItem_1878 hEC_1878 9035 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9036 ecItem_1879 hEC_1879 9036 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9037 ecItem_1880 hEC_1880 9037 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9038 ecItem_1881 hEC_1881 9038 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9039 ecItem_1882 hEC_1882 9039 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9040 ecItem_1883 hEC_1883 9040 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9041 ecItem_1884 hEC_1884 9041 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9042 ecItem_1885 hEC_1885 9042 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9043 ecItem_1886 hEC_1886 9043 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9044 ecItem_1887 hEC_1887 9044 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9045 ecItem_1888 hEC_1888 9045 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9046 ecItem_1889 hEC_1889 9046 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9047 ecItem_1890 hEC_1890 9047 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9048 ecItem_1891 hEC_1891 9048 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9049 ecItem_1892 hEC_1892 9049 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9050 ecItem_1893 hEC_1893 9050 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9051 ecItem_1894 hEC_1894 9051 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9052 ecItem_1895 hEC_1895 9052 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9053 ecItem_1896 hEC_1896 9053 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9054 ecItem_1897 hEC_1897 9054 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9055 ecItem_1898 hEC_1898 9055 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9056 ecItem_1899 hEC_1899 9056 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
