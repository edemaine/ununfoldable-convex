module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_850 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [13], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 23, 24], [(9, 343231075657333051468206527479808), (10, 369601632335677738740626793431040), (11, 306478218336973362308201689645056), (13, 308163262642225910855301335089152), (15, 373553526871334501776708239097856), (16, 353431612462720387499782223953920), (17, 303228316654056306620127042863104), (23, 388071154760883845128654166163456), (24, 375248834636783840235391090163712)]⟩, .base⟩)]

private theorem hEC_850 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8007 ecItem_850 = true := by
  decide +kernel

@[expose] def ecItem_851 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [29], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 39, 40], [(25, 343231075657333051468206527479808), (26, 369601632335677738740626793431040), (27, 306478218336973362308201689645056), (29, 308163262642225910855301335089152), (31, 373553526871334501776708239097856), (32, 353431612462720387499782223953920), (33, 303228316654056306620127042863104), (39, 388071154760883845128654166163456), (40, 375248834636783840235391090163712)]⟩, .base⟩)]

private theorem hEC_851 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8008 ecItem_851 = true := by
  decide +kernel

@[expose] def ecItem_852 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [45], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 55, 56], [(41, 343231075657333051468206527479808), (42, 369601632335677738740626793431040), (43, 306478218336973362308201689645056), (45, 308163262642225910855301335089152), (47, 373553526871334501776708239097856), (48, 353431612462720387499782223953920), (49, 303228316654056306620127042863104), (55, 388071154760883845128654166163456), (56, 375248834636783840235391090163712)]⟩, .base⟩)]

private theorem hEC_852 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8009 ecItem_852 = true := by
  decide +kernel

@[expose] def ecItem_853 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [47], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_853 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8010 ecItem_853 = true := by
  decide +kernel

@[expose] def ecItem_854 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [42], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (356182580268185424605329917109997116) (0)⟩)]

private theorem hEC_854 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8011 ecItem_854 = true := by
  decide +kernel

@[expose] def ecItem_855 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [10], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (356182580268185424605329917109997116) (0)⟩)]

private theorem hEC_855 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8012 ecItem_855 = true := by
  decide +kernel

@[expose] def ecItem_856 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [26], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (356182580268185424605329917109997116) (0)⟩)]

private theorem hEC_856 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8013 ecItem_856 = true := by
  decide +kernel

@[expose] def ecItem_857 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 2, ⟨9, 15, [10], [3], [6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (105209617115988370903944175735872251) (0)⟩)]

private theorem hEC_857 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8014 ecItem_857 = true := by
  decide +kernel

@[expose] def ecItem_858 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [31], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_858 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8015 ecItem_858 = true := by
  decide +kernel

@[expose] def ecItem_859 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [47], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(8, 157990289644848670608274906677248), (41, 10122556343592142344182415092613120), (42, 12679454658110402718037487908814848), (43, 8862410843946629715171036782133248), (45, 8641273502041743418761223277117440), (47, 12580193273520718315840967335215104), (48, 11590681337138095880564259319447552), (51, 10837347722277007786656549465751552), (53, 11160778986138820717334256492216320), (55, 16478004819946660369095550436376576), (56, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_859 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8016 ecItem_859 = true := by
  decide +kernel

@[expose] def ecItem_860 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [15], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_860 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8017 ecItem_860 = true := by
  decide +kernel

@[expose] def ecItem_861 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [47], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(8, 195565112559927554523925611282432), (41, 10295200999391642305063928866013184), (42, 12218022357056771300073311286853632), (43, 9109668913716488893042716275900416), (45, 8891040340506264676386458614890496), (47, 12718065735842761430337811006881792), (48, 11619623168421185776997121518469120), (50, 17079630515973819828582405348786176), (51, 11073188462778082225351851493031936), (53, 11232910099782649060906349856030720), (55, 15730484437823001849097659921465344), (56, 15273903718122045064717715401342976)]⟩, .base⟩)]

private theorem hEC_861 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8018 ecItem_861 = true := by
  decide +kernel

@[expose] def ecItem_862 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [47], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 395141790488336949929361027366912), (42, 393066692394171809597690109493248), (47, 400416491690899873939156551860224), (48, 382524489665432837765975534206976), (49, 327762035625958753063896568823808), (50, 403387746921373656979167969804288), (51, 335277191518289743978030310621184), (53, 333103074945719045061400728698880), (55, 397066430943247925034168879153152), (56, 381117898331572173543312281567232)]⟩, .base⟩)]

private theorem hEC_862 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8019 ecItem_862 = true := by
  decide +kernel

@[expose] def ecItem_863 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [15], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 395141790488336949929361027366912), (10, 393066692394171809597690109493248), (15, 400416491690899873939156551860224), (16, 382524489665432837765975534206976), (17, 327762035625958753063896568823808), (18, 403387746921373656979167969804288), (19, 335277191518289743978030310621184), (21, 333103074945719045061400728698880), (23, 397066430943247925034168879153152), (24, 381117898331572173543312281567232)]⟩, .base⟩)]

private theorem hEC_863 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8020 ecItem_863 = true := by
  decide +kernel

@[expose] def ecItem_864 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [11], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_864 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8021 ecItem_864 = true := by
  decide +kernel

@[expose] def ecItem_865 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 3, ⟨8, 44, [42], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (352248479612531514307701189022664134) (0)⟩)]

private theorem hEC_865 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8022 ecItem_865 = true := by
  decide +kernel

@[expose] def ecItem_866 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 4, ⟨6, 12, [10], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (352248479612531514307701189022664134) (0)⟩)]

private theorem hEC_866 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8023 ecItem_866 = true := by
  decide +kernel

@[expose] def ecItem_867 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨7, 28, [26], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (352248479612531514307701189022664134) (0)⟩)]

private theorem hEC_867 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8024 ecItem_867 = true := by
  decide +kernel

@[expose] def ecItem_868 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 1, ⟨13, 11, [6], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (111492495699287330197545939474061547205) (341873703387997786635457075466509)⟩)]

private theorem hEC_868 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8025 ecItem_868 = true := by
  decide +kernel

@[expose] def ecItem_869 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨29, 27, [7], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (111492540202652878194530244563958146183) (341873840099196681493674616654406)⟩)]

private theorem hEC_869 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8026 ecItem_869 = true := by
  decide +kernel

@[expose] def ecItem_870 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 3, ⟨8, 44, [41], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (785523525647693597481725975946259719) (0)⟩)]

private theorem hEC_870 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8027 ecItem_870 = true := by
  decide +kernel

@[expose] def ecItem_871 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 4, ⟨6, 12, [9], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (785523525647693597481725975946259719) (0)⟩)]

private theorem hEC_871 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8028 ecItem_871 = true := by
  decide +kernel

@[expose] def ecItem_872 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨7, 28, [25], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (785523525647693597481725975946259719) (0)⟩)]

private theorem hEC_872 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8029 ecItem_872 = true := by
  decide +kernel

@[expose] def ecItem_873 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [34], [3, 5, 33, 39], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .base⟩)]

private theorem hEC_873 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8030 ecItem_873 = true := by
  decide +kernel

@[expose] def ecItem_874 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [50], [3, 4, 49, 55], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .base⟩)]

private theorem hEC_874 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8031 ecItem_874 = true := by
  decide +kernel

@[expose] def ecItem_875 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [18], [4, 5, 17, 23], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_875 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8032 ecItem_875 = true := by
  decide +kernel

@[expose] def ecItem_876 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [48], [3, 4, 8, 49, 55], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .base⟩)]

private theorem hEC_876 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8033 ecItem_876 = true := by
  decide +kernel

@[expose] def ecItem_877 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [16], [4, 5, 6, 17, 23], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_877 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8034 ecItem_877 = true := by
  decide +kernel

@[expose] def ecItem_878 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [32], [3, 5, 7, 33, 39], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .base⟩)]

private theorem hEC_878 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8035 ecItem_878 = true := by
  decide +kernel

@[expose] def ecItem_879 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [44], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 369471417873006574053086164156416), (41, 10129968132654493109834912570015744), (42, 13259983524380224359159123650019328), (43, 8766011068422003223696464534306816), (45, 9221147617364517182624006158680064), (47, 12435717174207198204967047338655744), (48, 11587296687171305150473783239245824), (49, 12884935467468376551678971891154944), (50, 17163293024641443564980603344388096), (51, 10515911642968741691201922799763456), (53, 11011095729013566023628467464044544), (55, 16863203792387431029076197690572800), (56, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_879 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8036 ecItem_879 = true := by
  decide +kernel

@[expose] def ecItem_880 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [28], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 369471417873006574053086164156416), (25, 10129968132654493109834912570015744), (26, 13259983524380224359159123650019328), (27, 8766011068422003223696464534306816), (29, 9221147617364517182624006158680064), (31, 12435717174207198204967047338655744), (32, 11587296687171305150473783239245824), (33, 12884935467468376551678971891154944), (34, 17163293024641443564980603344388096), (35, 10515911642968741691201922799763456), (37, 11011095729013566023628467464044544), (39, 16863203792387431029076197690572800), (40, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_880 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8037 ecItem_880 = true := by
  decide +kernel

@[expose] def ecItem_881 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [45], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 387903604625353909535348910718976), (42, 386843044311781144192071136968704), (43, 317053582863459800675294084333568), (45, 319983425815232767614128754786304), (47, 398584814499528390524604946317312), (48, 376513891378823250060949753692160), (49, 321779121971581231887416228315136), (50, 396963487627533041865894802751488), (51, 330570284391885269209398921658368), (53, 329139279738801333452588380585984), (55, 393166638787222362887866422394880), (56, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_881 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8038 ecItem_881 = true := by
  decide +kernel

@[expose] def ecItem_882 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [13], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 387903604625353909535348910718976), (10, 386843044311781144192071136968704), (11, 317053582863459800675294084333568), (13, 319983425815232767614128754786304), (15, 398584814499528390524604946317312), (16, 376513891378823250060949753692160), (17, 321779121971581231887416228315136), (18, 396963487627533041865894802751488), (19, 330570284391885269209398921658368), (21, 329139279738801333452588380585984), (23, 393166638787222362887866422394880), (24, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_882 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8039 ecItem_882 = true := by
  decide +kernel

@[expose] def ecItem_883 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [29], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 387903604625353909535348910718976), (26, 386843044311781144192071136968704), (27, 317053582863459800675294084333568), (29, 319983425815232767614128754786304), (31, 398584814499528390524604946317312), (32, 376513891378823250060949753692160), (33, 321779121971581231887416228315136), (34, 396963487627533041865894802751488), (35, 330570284391885269209398921658368), (37, 329139279738801333452588380585984), (39, 393166638787222362887866422394880), (40, 377562102147254930669270892281856)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_883 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8040 ecItem_883 = true := by
  decide +kernel

@[expose] def ecItem_884 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [3], [5, 25], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 102761221085085994016225416412397568), (7, 4693445334003322140153208267836751872), (27, 3783991589187550995980236975620751360), (29, 3750417413986724863460871527829864448), (31, 3470178986120844845013686999838621696), (32, 3544690531901228979992964824538546176), (33, 4093758343979049925979270305393147904), (34, 3186158265306461417736597939362463744), (35, 3607246847291078753788713387627118592), (37, 3651838261375022749746307550079352832), (39, 3491016045415764017450689398369681408), (40, 3494275070575082559043326055412662272)]⟩, .direct (4249384979223618661765768753371505354) (1084278720875409030595478524153058427)⟩)]

private theorem hEC_884 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8041 ecItem_884 = true := by
  decide +kernel

@[expose] def ecItem_885 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [4], [3, 41], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 102767555842432822544087610606747648), (8, 4693156829991937287455049572973281280), (43, 3783906497372744810970478614654484480), (45, 3750128921711197549980213245638606848), (47, 3469890444976011285323317997203357696), (48, 3544401990752112233902633053694459904), (49, 4093760779395468716915367067288338432), (50, 3186160771702606788245556893403054080), (51, 3607248520857358076346785871863742464), (53, 3651840320987880968636524822181969920), (55, 3491022156334871448570719917295271936), (56, 3494277600861957995716499095903272960)]⟩, .direct (4252214830394216358932005610947963660) (1084983591278861034911991923921006870)⟩)]

private theorem hEC_885 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8042 ecItem_885 = true := by
  decide +kernel

@[expose] def ecItem_886 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [5], [4, 9], [3, 5, 6, 8, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 102767555842432822544087610606747648), (6, 4693156829991937287455049572973281280), (11, 3783906497372744810970478614654484480), (13, 3750128921711197549980213245638606848), (15, 3469890444976011285323317997203357696), (16, 3544401990752112233902633053694459904), (17, 4093760779395468716915367067288338432), (18, 3186160771702606788245556893403054080), (19, 3607248520857358076346785871863742464), (21, 3651840320987880968636524822181969920), (23, 3491022156334871448570719917295271936), (24, 3494277600861957995716499095903272960)]⟩, .direct (4252214830394216358932005610947963660) (1084983591278861034911991923921006870)⟩)]

private theorem hEC_886 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8043 ecItem_886 = true := by
  decide +kernel

@[expose] def ecItem_887 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [38], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_887 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8044 ecItem_887 = true := by
  decide +kernel

@[expose] def ecItem_888 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [22], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_888 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8045 ecItem_888 = true := by
  decide +kernel

@[expose] def ecItem_889 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [50], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (252011570643494961151611132348422626) (40465457217577632690810849777970)⟩)]

private theorem hEC_889 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8046 ecItem_889 = true := by
  decide +kernel

@[expose] def ecItem_890 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [18], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (252011570643494961151611132348422626) (40465457217577632690810849777970)⟩)]

private theorem hEC_890 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8047 ecItem_890 = true := by
  decide +kernel

@[expose] def ecItem_891 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [5], [4, 9], [3, 5, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(5, 102943175712439922819857709640187904), (6, 4730276061709491205447179822033797120), (10, 3394090924383771965720821770502537216), (11, 3804286283066066742151566999097966592), (13, 3783886727070998245726703787310055424), (16, 3643398415836904331764660588792250368), (17, 4004825169855172234990379245955448832), (18, 3138152448785970622020728916889567232), (19, 3617907006981513579077982755449995264), (21, 3647514957015249620123978778718240768), (23, 3407149406005272249222704277674262528), (24, 3421408131348077599757247907859791872)]⟩, .direct (12347987606540380153017384441755974829) (0)⟩)]

private theorem hEC_891 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8048 ecItem_891 = true := by
  decide +kernel

@[expose] def ecItem_892 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [3], [5, 25], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(3, 102981236362653544957445605697781760), (7, 4730319245456878564581861927600259072), (26, 3394133655267099262695352773545820160), (27, 3804329013957185353527022558038196224), (29, 3783929457962903131121557142178365440), (32, 3643441605143127407104826012522774528), (33, 4004863740586913430707811121270620160), (34, 3138191019577374786178546248540225536), (35, 3617948526745996768077021641883779072), (37, 3647553555968159871291796978019598336), (39, 3407187976806897975632692956389965824), (40, 3421446702150359735108355467260198912)]⟩, .direct (12332326411869537340205790148845740555) (0)⟩)]

private theorem hEC_892 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8049 ecItem_892 = true := by
  decide +kernel

@[expose] def ecItem_893 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [4], [3, 41], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(4, 102943175712439922819857709640187904), (8, 4730276061709491205447179822033797120), (42, 3394090924383771965720821770502537216), (43, 3804286283066066742151566999097966592), (45, 3783886727070998245726703787310055424), (48, 3643398415836904331764660588792250368), (49, 4004825169855172234990379245955448832), (50, 3138152448785970622020728916889567232), (51, 3617907006981513579077982755449995264), (53, 3647514957015249620123978778718240768), (55, 3407149406005272249222704277674262528), (56, 3421408131348077599757247907859791872)]⟩, .direct (12347987606540380153017384441755974829) (0)⟩)]

private theorem hEC_893 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8050 ecItem_893 = true := by
  decide +kernel

@[expose] def ecItem_894 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 34, 36], [3, 5, 7, 25, 26, 33, 35, 38], [4, 27, 28, 29, 30, 31, 32, 34, 36, 37, 39], false, true, false, none, .direct (2383206300883592250028388739285534) (653510830228870740857679622111535)⟩)]

private theorem hEC_894 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8051 ecItem_894 = true := by
  decide +kernel

@[expose] def ecItem_895 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 50, 52], [3, 4, 8, 41, 42, 49, 51, 54], [5, 43, 44, 45, 46, 47, 48, 50, 52, 53, 55], false, true, false, none, .direct (2383206300883592250028388739285534) (653510830228870740857679622111535)⟩)]

private theorem hEC_895 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8052 ecItem_895 = true := by
  decide +kernel

@[expose] def ecItem_896 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 18, 20], [4, 5, 6, 9, 10, 17, 19, 22], [3, 11, 12, 13, 14, 15, 16, 18, 20, 21, 23], false, true, false, none, .direct (2383206300883592250028388739285534) (653510830228870740857679622111535)⟩)]

private theorem hEC_896 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8053 ecItem_896 = true := by
  decide +kernel

@[expose] def ecItem_897 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [49], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (1270530604597543860093282332207412711) (1322484782667762818120580790400151)⟩)]

private theorem hEC_897 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8054 ecItem_897 = true := by
  decide +kernel

@[expose] def ecItem_898 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [17], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (1270530604597543860093282332207412711) (1322484782667762818120580790400151)⟩)]

private theorem hEC_898 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8055 ecItem_898 = true := by
  decide +kernel

@[expose] def ecItem_899 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 6, ⟨7, 35, [33], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (1270530604597543860093282332207412711) (1322484782667762818120580790400151)⟩)]

private theorem hEC_899 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8056 ecItem_899 = true := by
  decide +kernel

theorem hEdgeClauseChunk_17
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
    ∀ j, 8007 ≤ j → j < 8057 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8007 + (j - 8007) := by omega
  have hlt : j - 8007 < 50 := by omega
  rw [hsub]
  exact match j - 8007, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8007 ecItem_850 hEC_850 8007 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8008 ecItem_851 hEC_851 8008 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8009 ecItem_852 hEC_852 8009 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8010 ecItem_853 hEC_853 8010 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8011 ecItem_854 hEC_854 8011 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8012 ecItem_855 hEC_855 8012 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8013 ecItem_856 hEC_856 8013 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8014 ecItem_857 hEC_857 8014 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8015 ecItem_858 hEC_858 8015 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8016 ecItem_859 hEC_859 8016 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8017 ecItem_860 hEC_860 8017 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8018 ecItem_861 hEC_861 8018 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8019 ecItem_862 hEC_862 8019 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8020 ecItem_863 hEC_863 8020 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8021 ecItem_864 hEC_864 8021 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8022 ecItem_865 hEC_865 8022 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8023 ecItem_866 hEC_866 8023 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8024 ecItem_867 hEC_867 8024 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8025 ecItem_868 hEC_868 8025 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8026 ecItem_869 hEC_869 8026 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8027 ecItem_870 hEC_870 8027 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8028 ecItem_871 hEC_871 8028 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8029 ecItem_872 hEC_872 8029 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8030 ecItem_873 hEC_873 8030 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8031 ecItem_874 hEC_874 8031 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8032 ecItem_875 hEC_875 8032 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8033 ecItem_876 hEC_876 8033 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8034 ecItem_877 hEC_877 8034 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8035 ecItem_878 hEC_878 8035 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8036 ecItem_879 hEC_879 8036 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8037 ecItem_880 hEC_880 8037 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8038 ecItem_881 hEC_881 8038 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8039 ecItem_882 hEC_882 8039 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8040 ecItem_883 hEC_883 8040 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8041 ecItem_884 hEC_884 8041 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8042 ecItem_885 hEC_885 8042 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8043 ecItem_886 hEC_886 8043 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8044 ecItem_887 hEC_887 8044 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8045 ecItem_888 hEC_888 8045 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8046 ecItem_889 hEC_889 8046 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8047 ecItem_890 hEC_890 8047 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8048 ecItem_891 hEC_891 8048 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8049 ecItem_892 hEC_892 8049 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8050 ecItem_893 hEC_893 8050 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8051 ecItem_894 hEC_894 8051 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8052 ecItem_895 hEC_895 8052 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8053 ecItem_896 hEC_896 8053 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8054 ecItem_897 hEC_897 8054 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8055 ecItem_898 hEC_898 8055 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8056 ecItem_899 hEC_899 8056 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
