module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_0 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5], [], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 102736066532065980925001588757495808), (6, 4594036391982146814681964346972569600), (9, 4398062338162930699036371095153278976), (10, 3254669808882980043095803903223005184), (11, 3716794679941662709187979161079119872), (13, 3668824191159255773560998460785688576), (15, 3438519476159245941728017682159108096), (16, 3425106223001774600564182421614886912), (17, 4133414904041479614832732145536991232), (18, 3192554598551334489110803640070701056), (19, 3551485458742728272700243995111981056), (21, 3611152649690015725865687933664624640), (23, 3531517227419629488912390603319279616), (24, 3523108866264214774085283498980016128)]⟩, .direct (28180913450166948209978720777333821939) (576827087443272428449209458148698521)⟩)]

private theorem hEC_0 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7157 ecItem_0 = true := by
  decide +kernel

@[expose] def ecItem_1 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [4], [], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(4, 109498129320740110728406842120077312), (6, 5260449476532631161590426645009793024), (9, 5323359966941199461305156195965730816), (10, 4030810742776875669030621126821150720), (11, 4331960241341375522428640586736074752), (13, 4353470871934934758969748184121737216), (15, 4363253797155949448495415384189435904), (16, 4379791355231159117257110088864235520), (17, 4475947787075671992832822886457671680), (18, 3511634021158491344653136450581168128), (19, 4128908079651677675960156057549930496), (21, 4113807423997252585283103895570087936), (23, 3904555239778808484309470124307382272), (24, 3870318397605058825635819005721706496)]⟩, .direct (28412776027898165303920698224954240314) (62207683213549916060981698119501955)⟩)]

private theorem hEC_1 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7158 ecItem_1 = true := by
  decide +kernel

@[expose] def ecItem_2 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3], [], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 102680392483278214797510015818137600), (7, 4594293689603371540345063115965071360), (25, 4398319668492216651605120489009184768), (26, 3254927139573224209853367139927326720), (27, 3717052010678836573460680214505848832), (29, 3669081521901166761711828127067406336), (31, 3438776806897323548886377913938608128), (32, 3425363553743677914869477424723132416), (33, 4133668941305287959040714351895904256), (34, 3192555413344158944377132814618853376), (35, 3551739551345912909111860926275911680), (37, 3611406742300727814450999079299186688), (39, 3531465289820076714667325334619160576), (40, 3523056928948467371023528527038251008)]⟩, .direct (28185266739685402312958896348556194385) (576916193685984100737253112398453859)⟩)]

private theorem hEC_2 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7159 ecItem_2 = true := by
  decide +kernel

@[expose] def ecItem_3 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [5], [], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(5, 109498129320740110728406842120077312), (7, 5260449476532631161590426645009793024), (25, 5323359966941199461305156195965730816), (26, 4030810742776875669030621126821150720), (27, 4331960241341375522428640586736074752), (29, 4353470871934934758969748184121737216), (31, 4363253797155949448495415384189435904), (32, 4379791355231159117257110088864235520), (33, 4475947787075671992832822886457671680), (34, 3511634021158491344653136450581168128), (35, 4128908079651677675960156057549930496), (37, 4113807423997252585283103895570087936), (39, 3904555239778808484309470124307382272), (40, 3870318397605058825635819005721706496)]⟩, .direct (28412776027898165303920698224954240314) (62207683213549916060981698119501955)⟩)]

private theorem hEC_3 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7160 ecItem_3 = true := by
  decide +kernel

@[expose] def ecItem_4 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4], [], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 102736066532065980925001588757495808), (8, 4594036391982146814681964346972569600), (41, 4398062338162930699036371095153278976), (42, 3254669808882980043095803903223005184), (43, 3716794679941662709187979161079119872), (45, 3668824191159255773560998460785688576), (47, 3438519476159245941728017682159108096), (48, 3425106223001774600564182421614886912), (49, 4133414904041479614832732145536991232), (50, 3192554598551334489110803640070701056), (51, 3551485458742728272700243995111981056), (53, 3611152649690015725865687933664624640), (55, 3531517227419629488912390603319279616), (56, 3523108866264214774085283498980016128)]⟩, .direct (28180913450166948209978720777333821939) (576827087443272428449209458148698521)⟩)]

private theorem hEC_4 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7161 ecItem_4 = true := by
  decide +kernel

@[expose] def ecItem_5 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [3], [], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[3, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(3, 109439052986570805838086168159191040), (8, 5260116186943999912817286381656080384), (41, 5323295672663330421172839182149615616), (42, 4030746448408821234991701063536476160), (43, 4331626930331523223380845276631662592), (45, 4353137561120903059979677375976701952), (47, 4363189820588772031797745469796384768), (48, 4379727347686140065171053837574733824), (49, 4475611604368464372698103149737541632), (50, 3511300690533812309695689552518184960), (51, 4128574768645579067970431756684754944), (53, 4113474091505875796566028886747381760), (55, 3904221907293161106727736712540192768), (56, 3869985065113733982950055562996350976)]⟩, .direct (28408072190047454341424460851295205139) (62198442439077404502708669107188290)⟩)]

private theorem hEC_5 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7162 ecItem_5 = true := by
  decide +kernel

@[expose] def ecItem_6 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [10], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (69659285128037904017354016715426399) (0)⟩)]

private theorem hEC_6 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7163 ecItem_6 = true := by
  decide +kernel

@[expose] def ecItem_7 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [11], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (6916480419473413984464821546030209) (0)⟩)]

private theorem hEC_7 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7164 ecItem_7 = true := by
  decide +kernel

@[expose] def ecItem_8 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [12], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_8 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7165 ecItem_8 = true := by
  decide +kernel

@[expose] def ecItem_9 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [17], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (303204861885717799635152381069297323) (8672273798017565539833940340954172)⟩)]

private theorem hEC_9 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7166 ecItem_9 = true := by
  decide +kernel

@[expose] def ecItem_10 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [18], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (129098628990309535349129083520278471) (0)⟩)]

private theorem hEC_10 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7167 ecItem_10 = true := by
  decide +kernel

@[expose] def ecItem_11 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [19], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (9040205369584255765098276660977381) (0)⟩)]

private theorem hEC_11 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7168 ecItem_11 = true := by
  decide +kernel

@[expose] def ecItem_12 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(52, 6, ⟨6, 3, [20], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (8165208573378287867093206210879555) (0)⟩)]

private theorem hEC_12 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7169 ecItem_12 = true := by
  decide +kernel

@[expose] def ecItem_13 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [26], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (69659285128037904017354016715426399) (0)⟩)]

private theorem hEC_13 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7170 ecItem_13 = true := by
  decide +kernel

@[expose] def ecItem_14 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [27], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (6916480419473413984464821546030209) (0)⟩)]

private theorem hEC_14 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7171 ecItem_14 = true := by
  decide +kernel

@[expose] def ecItem_15 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [28], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_15 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7172 ecItem_15 = true := by
  decide +kernel

@[expose] def ecItem_16 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [33], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (303204861885717799635152381069297323) (8672273798017565539833940340954172)⟩)]

private theorem hEC_16 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7173 ecItem_16 = true := by
  decide +kernel

@[expose] def ecItem_17 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [34], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (129098628990309535349129083520278471) (0)⟩)]

private theorem hEC_17 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7174 ecItem_17 = true := by
  decide +kernel

@[expose] def ecItem_18 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [35], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (9040205369584255765098276660977381) (0)⟩)]

private theorem hEC_18 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7175 ecItem_18 = true := by
  decide +kernel

@[expose] def ecItem_19 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 5, ⟨7, 4, [36], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (8165208573378287867093206210879555) (0)⟩)]

private theorem hEC_19 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7176 ecItem_19 = true := by
  decide +kernel

@[expose] def ecItem_20 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [42], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (69659285128037904017354016715426399) (0)⟩)]

private theorem hEC_20 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7177 ecItem_20 = true := by
  decide +kernel

@[expose] def ecItem_21 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [43], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (6916480419473413984464821546030209) (0)⟩)]

private theorem hEC_21 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7178 ecItem_21 = true := by
  decide +kernel

@[expose] def ecItem_22 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [44], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_22 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7179 ecItem_22 = true := by
  decide +kernel

@[expose] def ecItem_23 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [49], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (303204861885717799635152381069297323) (8672273798017565539833940340954172)⟩)]

private theorem hEC_23 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7180 ecItem_23 = true := by
  decide +kernel

@[expose] def ecItem_24 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [50], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (129098628990309535349129083520278471) (0)⟩)]

private theorem hEC_24 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7181 ecItem_24 = true := by
  decide +kernel

@[expose] def ecItem_25 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [51], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (9040205369584255765098276660977381) (0)⟩)]

private theorem hEC_25 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7182 ecItem_25 = true := by
  decide +kernel

@[expose] def ecItem_26 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 5, ⟨8, 5, [52], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (8165208573378287867093206210879555) (0)⟩)]

private theorem hEC_26 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7183 ecItem_26 = true := by
  decide +kernel

@[expose] def ecItem_27 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 2, ⟨9, 15, [15], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_27 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7184 ecItem_27 = true := by
  decide +kernel

@[expose] def ecItem_28 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 1, ⟨9, 3, [6], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3664022066433323193019321431722490919) (263514688112173476184707948953456)⟩)]

private theorem hEC_28 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7185 ecItem_28 = true := by
  decide +kernel

@[expose] def ecItem_29 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 1, ⟨9, 3, [10], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_29 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7186 ecItem_29 = true := by
  decide +kernel

@[expose] def ecItem_30 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(131, 2, ⟨25, 31, [31], [], [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], true, false, false, none, .direct (0) (0)⟩)]

private theorem hEC_30 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7187 ecItem_30 = true := by
  decide +kernel

@[expose] def ecItem_31 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 1, ⟨25, 4, [7], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3664022066433323193019321431722490919) (263514688112173476184707948953456)⟩)]

private theorem hEC_31 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7188 ecItem_31 = true := by
  decide +kernel

@[expose] def ecItem_32 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 1, ⟨25, 4, [26], [], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_32 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7189 ecItem_32 = true := by
  decide +kernel

@[expose] def ecItem_33 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 1, ⟨41, 5, [8], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3664022066433323193019321431722490919) (263514688112173476184707948953456)⟩)]

private theorem hEC_33 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7190 ecItem_33 = true := by
  decide +kernel

@[expose] def ecItem_34 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 1, ⟨41, 5, [42], [], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_34 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7191 ecItem_34 = true := by
  decide +kernel

@[expose] def ecItem_35 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [18], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 376839607754074693484166386810880), (9, 10292936509351817352522790374211584), (10, 13218591586883834589139973179441152), (11, 9270630839864781345595212966133760), (13, 9454344622065557220957731472539648), (15, 12508431088309622242805292950618112), (16, 11212157527803617797457523725303808), (17, 13404091494137941688014296173248512), (18, 16179135049752748692095084674416640), (19, 11084245884275533876679384431067136), (21, 10812994524459381191386011984199680), (23, 16855636789607998129546423821139968), (24, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_35 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7192 ecItem_35 = true := by
  decide +kernel

@[expose] def ecItem_36 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [34], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 376839607754074693484166386810880), (25, 10292936509351817352522790374211584), (26, 13218591586883834589139973179441152), (27, 9270630839864781345595212966133760), (29, 9454344622065557220957731472539648), (31, 12508431088309622242805292950618112), (32, 11212157527803617797457523725303808), (33, 13404091494137941688014296173248512), (34, 16179135049752748692095084674416640), (35, 11084245884275533876679384431067136), (37, 10812994524459381191386011984199680), (39, 16855636789607998129546423821139968), (40, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_36 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7193 ecItem_36 = true := by
  decide +kernel

@[expose] def ecItem_37 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [50], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376839607754074693484166386810880), (41, 10292936509351817352522790374211584), (42, 13218591586883834589139973179441152), (43, 9270630839864781345595212966133760), (45, 9454344622065557220957731472539648), (47, 12508431088309622242805292950618112), (48, 11212157527803617797457523725303808), (49, 13404091494137941688014296173248512), (50, 16179135049752748692095084674416640), (51, 11084245884275533876679384431067136), (53, 10812994524459381191386011984199680), (55, 16855636789607998129546423821139968), (56, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_37 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7194 ecItem_37 = true := by
  decide +kernel

@[expose] def ecItem_38 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 369471417873006574053086164156416), (25, 10129968132654493109834912570015744), (26, 13259983524380224359159123650019328), (27, 8766011068422003223696464534306816), (29, 9221147617364517182624006158680064), (31, 12435717174207198204967047338655744), (32, 11587296687171305150473783239245824), (33, 12884935467468376551678971891154944), (34, 17163293024641443564980603344388096), (35, 10515911642968741691201922799763456), (37, 11011095729013566023628467464044544), (39, 16863203792387431029076197690572800), (40, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_38 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7195 ecItem_38 = true := by
  decide +kernel

@[expose] def ecItem_39 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 369471417873006574053086164156416), (41, 10129968132654493109834912570015744), (42, 13259983524380224359159123650019328), (43, 8766011068422003223696464534306816), (45, 9221147617364517182624006158680064), (47, 12435717174207198204967047338655744), (48, 11587296687171305150473783239245824), (49, 12884935467468376551678971891154944), (50, 17163293024641443564980603344388096), (51, 10515911642968741691201922799763456), (53, 11011095729013566023628467464044544), (55, 16863203792387431029076197690572800), (56, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_39 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7196 ecItem_39 = true := by
  decide +kernel

@[expose] def ecItem_40 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 369471417873006574053086164156416), (9, 10129968132654493109834912570015744), (10, 13259983524380224359159123650019328), (11, 8766011068422003223696464534306816), (13, 9221147617364517182624006158680064), (15, 12435717174207198204967047338655744), (16, 11587296687171305150473783239245824), (17, 12884935467468376551678971891154944), (18, 17163293024641443564980603344388096), (19, 10515911642968741691201922799763456), (21, 11011095729013566023628467464044544), (23, 16863203792387431029076197690572800), (24, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_40 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7197 ecItem_40 = true := by
  decide +kernel

@[expose] def ecItem_41 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [10], [4], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 385145840922754884725017352863744), (9, 10591865235082322786527438232879104), (10, 12412504166547370825600291336880128), (11, 9253520966618310778043598572093440), (13, 9053832027945234697126118871269376), (15, 12969974221404751074918186946134016), (16, 11851699091210472174460112572776448), (17, 13650877195732156855871724540919808), (18, 17210599907678770480173599126716416), (19, 11214109240975776001362142393532416), (21, 11353439536264823830207111324762112), (23, 15804414321920272605593726022057984), (24, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_41 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7198 ecItem_41 = true := by
  decide +kernel

@[expose] def ecItem_42 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [26], [5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 385145840922754884725017352863744), (25, 10591865235082322786527438232879104), (26, 12412504166547370825600291336880128), (27, 9253520966618310778043598572093440), (29, 9053832027945234697126118871269376), (31, 12969974221404751074918186946134016), (32, 11851699091210472174460112572776448), (33, 13650877195732156855871724540919808), (34, 17210599907678770480173599126716416), (35, 11214109240975776001362142393532416), (37, 11353439536264823830207111324762112), (39, 15804414321920272605593726022057984), (40, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_42 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7199 ecItem_42 = true := by
  decide +kernel

@[expose] def ecItem_43 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [42], [3], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 385145840922754884725017352863744), (41, 10591865235082322786527438232879104), (42, 12412504166547370825600291336880128), (43, 9253520966618310778043598572093440), (45, 9053832027945234697126118871269376), (47, 12969974221404751074918186946134016), (48, 11851699091210472174460112572776448), (49, 13650877195732156855871724540919808), (50, 17210599907678770480173599126716416), (51, 11214109240975776001362142393532416), (53, 11353439536264823830207111324762112), (55, 15804414321920272605593726022057984), (56, 15353051335951184112598930738380800)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_43 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7200 ecItem_43 = true := by
  decide +kernel

@[expose] def ecItem_44 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [18], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 369471417873006574053086164156416), (9, 10129968132654493109834912570015744), (10, 13259983524380224359159123650019328), (11, 8766011068422003223696464534306816), (13, 9221147617364517182624006158680064), (15, 12435717174207198204967047338655744), (16, 11587296687171305150473783239245824), (17, 12884935467468376551678971891154944), (18, 17163293024641443564980603344388096), (19, 10515911642968741691201922799763456), (21, 11011095729013566023628467464044544), (23, 16863203792387431029076197690572800), (24, 16189004857417506962488919595155456)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_44 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7201 ecItem_44 = true := by
  decide +kernel

@[expose] def ecItem_45 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(141, 0, ⟨28, 7, [27], [4, 26], [27, 28, 29], false, true, false, none, .direct (2602826876285522187987970525323735132) (203846714738626092609033412694)⟩)]

private theorem hEC_45 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7202 ecItem_45 = true := by
  decide +kernel

@[expose] def ecItem_46 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 0, ⟨44, 8, [43], [5, 42], [43, 44, 45], false, true, false, none, .direct (2602826876285522187987970525323735132) (203846714738626092609033412694)⟩)]

private theorem hEC_46 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7203 ecItem_46 = true := by
  decide +kernel

@[expose] def ecItem_47 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 0, ⟨46, 41, [47], [5, 42], [46, 47, 48], false, true, false, none, .direct (2193237711607740405609304968751747236) (1776628211398119351992472753458)⟩)]

private theorem hEC_47 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7204 ecItem_47 = true := by
  decide +kernel

@[expose] def ecItem_48 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 0, ⟨22, 17, [24], [3, 18], [22, 23, 24], false, true, false, none, .direct (1821828231290504915474176509544366) (0)⟩)]

private theorem hEC_48 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7205 ecItem_48 = true := by
  decide +kernel

@[expose] def ecItem_49 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(170, 0, ⟨38, 33, [40], [4, 34], [38, 39, 40], false, true, false, none, .direct (1821828231290504915474176509544366) (0)⟩)]

private theorem hEC_49 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7206 ecItem_49 = true := by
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
    ∀ j, 7157 ≤ j → j < 7207 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7157 + (j - 7157) := by omega
  have hlt : j - 7157 < 50 := by omega
  rw [hsub]
  exact match j - 7157, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7157 ecItem_0 hEC_0 7157 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7158 ecItem_1 hEC_1 7158 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7159 ecItem_2 hEC_2 7159 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7160 ecItem_3 hEC_3 7160 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7161 ecItem_4 hEC_4 7161 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7162 ecItem_5 hEC_5 7162 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7163 ecItem_6 hEC_6 7163 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7164 ecItem_7 hEC_7 7164 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7165 ecItem_8 hEC_8 7165 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7166 ecItem_9 hEC_9 7166 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7167 ecItem_10 hEC_10 7167 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7168 ecItem_11 hEC_11 7168 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7169 ecItem_12 hEC_12 7169 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7170 ecItem_13 hEC_13 7170 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7171 ecItem_14 hEC_14 7171 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7172 ecItem_15 hEC_15 7172 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7173 ecItem_16 hEC_16 7173 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7174 ecItem_17 hEC_17 7174 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7175 ecItem_18 hEC_18 7175 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7176 ecItem_19 hEC_19 7176 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7177 ecItem_20 hEC_20 7177 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7178 ecItem_21 hEC_21 7178 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7179 ecItem_22 hEC_22 7179 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7180 ecItem_23 hEC_23 7180 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7181 ecItem_24 hEC_24 7181 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7182 ecItem_25 hEC_25 7182 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7183 ecItem_26 hEC_26 7183 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7184 ecItem_27 hEC_27 7184 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7185 ecItem_28 hEC_28 7185 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7186 ecItem_29 hEC_29 7186 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7187 ecItem_30 hEC_30 7187 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7188 ecItem_31 hEC_31 7188 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7189 ecItem_32 hEC_32 7189 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7190 ecItem_33 hEC_33 7190 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7191 ecItem_34 hEC_34 7191 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7192 ecItem_35 hEC_35 7192 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7193 ecItem_36 hEC_36 7193 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7194 ecItem_37 hEC_37 7194 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7195 ecItem_38 hEC_38 7195 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7196 ecItem_39 hEC_39 7196 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7197 ecItem_40 hEC_40 7197 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7198 ecItem_41 hEC_41 7198 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7199 ecItem_42 hEC_42 7199 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7200 ecItem_43 hEC_43 7200 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7201 ecItem_44 hEC_44 7201 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7202 ecItem_45 hEC_45 7202 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7203 ecItem_46 hEC_46 7203 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7204 ecItem_47 hEC_47 7204 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7205 ecItem_48 hEC_48 7205 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7206 ecItem_49 hEC_49 7206 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
