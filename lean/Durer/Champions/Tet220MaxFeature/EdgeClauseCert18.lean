module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_900 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 34, 36], [3, 5, 7, 25, 26, 28, 33, 35, 38], [4, 27, 29, 30, 31, 32, 34, 36, 37, 39], false, true, false, none, .direct (2237535932261791420804044412003424) (613492776019984611015044074948846)⟩)]

private theorem hEC_900 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8057 ecItem_900 = true := by
  decide +kernel

@[expose] def ecItem_901 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 50, 52], [3, 4, 8, 41, 42, 44, 49, 51, 54], [5, 43, 45, 46, 47, 48, 50, 52, 53, 55], false, true, false, none, .direct (2237535932261791420804044412003424) (613492776019984611015044074948846)⟩)]

private theorem hEC_901 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8058 ecItem_901 = true := by
  decide +kernel

@[expose] def ecItem_902 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 18, 20], [4, 5, 6, 9, 10, 12, 17, 19, 22], [3, 11, 13, 14, 15, 16, 18, 20, 21, 23], false, true, false, none, .direct (2237535932261791420804044412003424) (613492776019984611015044074948846)⟩)]

private theorem hEC_902 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8059 ecItem_902 = true := by
  decide +kernel

@[expose] def ecItem_903 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 34], [3, 5, 7, 25, 26, 33, 36, 38], [4, 27, 28, 29, 30, 31, 32, 34, 35, 37, 39], false, true, false, none, .direct (2244729185286371036831813846335605) (615510016380603510957148757226309)⟩)]

private theorem hEC_903 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8060 ecItem_903 = true := by
  decide +kernel

@[expose] def ecItem_904 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 50], [3, 4, 8, 41, 42, 49, 52, 54], [5, 43, 44, 45, 46, 47, 48, 50, 51, 53, 55], false, true, false, none, .direct (2244729185286371036831813846335605) (615510016380603510957148757226309)⟩)]

private theorem hEC_904 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8061 ecItem_904 = true := by
  decide +kernel

@[expose] def ecItem_905 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 18], [4, 5, 6, 9, 10, 17, 20, 22], [3, 11, 12, 13, 14, 15, 16, 18, 19, 21, 23], false, true, false, none, .direct (2244729185286371036831813846335605) (615510016380603510957148757226309)⟩)]

private theorem hEC_905 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8062 ecItem_905 = true := by
  decide +kernel

@[expose] def ecItem_906 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [5], [4, 9, 15], [3, 5, 6, 8, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 10, 11, 13, 17, 18, 19, 21, 23, 24], [(5, 119785276392488131985257406232788992), (6, 4738961584599734539256986683981168640), (10, 3398539183760240831851362171448459264), (11, 3819013967156520126773105888801587200), (13, 3793702362592772560555854962102370304), (17, 4058044536560620821279907640346935296), (18, 3175944142744094259698405797265408000), (19, 3635794240514458160568480461832060928), (21, 3670582175386271259435591245787824128), (23, 3457836833181692542685663770781417472), (24, 3468262891324984753819706878750359552)]⟩, .direct (4903515386702230187625277128862813803) (1443761045380643314245840264014691686)⟩)]

private theorem hEC_906 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8063 ecItem_906 = true := by
  decide +kernel

@[expose] def ecItem_907 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [3], [5, 25, 31], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 26, 27, 29, 33, 34, 35, 37, 39, 40], [(3, 119808401288543046695785561728221184), (7, 4738989714826800956395680276284440576), (26, 3398566885121081115121412659830849536), (27, 3819041618974690746449442228307755008), (29, 3793730075615954352525522302587109376), (33, 4058067971372094619263702255313879040), (34, 3175967577591818713692138885009637376), (35, 3635821874834967623092285360511647744), (37, 3670609809707601823431605104028942336), (39, 3457860268035626908604370441981657088), (40, 3468286326179318159706216034971156480)]⟩, .direct (4900612146410629482494282509945494331) (1442914688075411301739173533800150361)⟩)]

private theorem hEC_907 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8064 ecItem_907 = true := by
  decide +kernel

@[expose] def ecItem_908 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [4], [3, 41, 47], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 42, 43, 45, 49, 50, 51, 53, 55, 56], [(4, 119785276392488131985257406232788992), (8, 4738961584599734539256986683981168640), (42, 3398539183760240831851362171448459264), (43, 3819013967156520126773105888801587200), (45, 3793702362592772560555854962102370304), (49, 4058044536560620821279907640346935296), (50, 3175944142744094259698405797265408000), (51, 3635794240514458160568480461832060928), (53, 3670582175386271259435591245787824128), (55, 3457836833181692542685663770781417472), (56, 3468262891324984753819706878750359552)]⟩, .direct (4903515386702230187625277128862813803) (1443761045380643314245840264014691686)⟩)]

private theorem hEC_908 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8065 ecItem_908 = true := by
  decide +kernel

@[expose] def ecItem_909 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 34, 36], [3, 5, 7, 25, 26, 27, 33, 35, 38], [4, 28, 29, 30, 31, 32, 34, 36, 37, 39], false, true, false, none, .direct (2239232828364601287526444821549455) (613974324279960240712182051670512)⟩)]

private theorem hEC_909 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8066 ecItem_909 = true := by
  decide +kernel

@[expose] def ecItem_910 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 50, 52], [3, 4, 8, 41, 42, 43, 49, 51, 54], [5, 44, 45, 46, 47, 48, 50, 52, 53, 55], false, true, false, none, .direct (2239232828364601287526444821549455) (613974324279960240712182051670512)⟩)]

private theorem hEC_910 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8067 ecItem_910 = true := by
  decide +kernel

@[expose] def ecItem_911 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 18, 20], [4, 5, 6, 9, 10, 11, 17, 19, 22], [3, 12, 13, 14, 15, 16, 18, 20, 21, 23], false, true, false, none, .direct (2239232828364601287526444821549455) (613974324279960240712182051670512)⟩)]

private theorem hEC_911 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8068 ecItem_911 = true := by
  decide +kernel

@[expose] def ecItem_912 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [5], [4, 6, 9], [3, 5, 8, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(5, 73482558496349472382176990758699008), (10, 3383193822177467984473118624949731328), (11, 3807699146764219451203586668684640256), (13, 3782152364691431974783515842282782720), (15, 3540992149800654679454192817875714048), (17, 4042630042332155362437331433480519680), (18, 3157457148407960424432176173189955584), (19, 3622709909646256819843378442242359296), (21, 3657823740087993510650848030641618944), (23, 3438837006292058770766132167804190720), (24, 3450053005581133375768242273248083968)]⟩, .direct (4583289379616424548192076949858797283) (1348664665101616265083601574772466741)⟩)]

private theorem hEC_912 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8069 ecItem_912 = true := by
  decide +kernel

@[expose] def ecItem_913 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [3], [5, 7, 25], [3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(3, 73505655639004418322303848460320768), (26, 3383221495234890935852262896070295552), (27, 3807726770281085407694290598456459264), (29, 3782180049410689370761178837350875136), (31, 3541301848554795046442553977371361280), (33, 4042653449022740147530286999279763456), (34, 3157480555134751003053482950136954880), (35, 3622737515666211294860706487365271552), (37, 3657851346108769087140385035326062592), (39, 3438860413025055129241740017267638272), (40, 3450076412314528183915842249026437120)]⟩, .direct (4580380326761254283062356936588032410) (1347817942681714031795962748825865044)⟩)]

private theorem hEC_913 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8070 ecItem_913 = true := by
  decide +kernel

@[expose] def ecItem_914 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [4], [3, 8, 41], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(4, 73482558496349472382176990758699008), (42, 3383193822177467984473118624949731328), (43, 3807699146764219451203586668684640256), (45, 3782152364691431974783515842282782720), (47, 3540992149800654679454192817875714048), (49, 4042630042332155362437331433480519680), (50, 3157457148407960424432176173189955584), (51, 3622709909646256819843378442242359296), (53, 3657823740087993510650848030641618944), (55, 3438837006292058770766132167804190720), (56, 3450053005581133375768242273248083968)]⟩, .direct (4583289379616424548192076949858797283) (1348664665101616265083601574772466741)⟩)]

private theorem hEC_914 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8071 ecItem_914 = true := by
  decide +kernel

@[expose] def ecItem_915 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 34, 35, 36], [3, 5, 7, 25, 26, 28, 33, 38], [4, 27, 29, 30, 31, 32, 34, 35, 36, 37, 39], false, true, false, none, .direct (2457739073179548663197426826407294) (673952884615958443188144804088261)⟩)]

private theorem hEC_915 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8072 ecItem_915 = true := by
  decide +kernel

@[expose] def ecItem_916 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 50, 51, 52], [3, 4, 8, 41, 42, 44, 49, 54], [5, 43, 45, 46, 47, 48, 50, 51, 52, 53, 55], false, true, false, none, .direct (2457739073179548663197426826407294) (673952884615958443188144804088261)⟩)]

private theorem hEC_916 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8073 ecItem_916 = true := by
  decide +kernel

@[expose] def ecItem_917 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 18, 19, 20], [4, 5, 6, 9, 10, 12, 17, 22], [3, 11, 13, 14, 15, 16, 18, 19, 20, 21, 23], false, true, false, none, .direct (2457739073179548663197426826407294) (673952884615958443188144804088261)⟩)]

private theorem hEC_917 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8074 ecItem_917 = true := by
  decide +kernel

@[expose] def ecItem_918 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [11, 12, 15, 19, 20, 22], [4, 5, 6, 9, 10, 14, 17, 18], [3, 11, 12, 13, 15, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (829489024528567691561450573127076) (146344275941787786833886678410099)⟩)]

private theorem hEC_918 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8075 ecItem_918 = true := by
  decide +kernel

@[expose] def ecItem_919 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [27, 28, 31, 35, 36, 38], [3, 5, 7, 25, 26, 30, 33, 34], [4, 27, 28, 29, 31, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (829489024528567691561450573127076) (146344275941787786833886678410099)⟩)]

private theorem hEC_919 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8076 ecItem_919 = true := by
  decide +kernel

@[expose] def ecItem_920 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [51], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (45900228495880661573464025765077734) (0)⟩)]

private theorem hEC_920 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8077 ecItem_920 = true := by
  decide +kernel

@[expose] def ecItem_921 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [19], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (45900228495880661573464025765077734) (0)⟩)]

private theorem hEC_921 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8078 ecItem_921 = true := by
  decide +kernel

@[expose] def ecItem_922 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [35], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (45900228495880661573464025765077734) (0)⟩)]

private theorem hEC_922 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8079 ecItem_922 = true := by
  decide +kernel

@[expose] def ecItem_923 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [44], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_923 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8080 ecItem_923 = true := by
  decide +kernel

@[expose] def ecItem_924 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [12], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_924 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8081 ecItem_924 = true := by
  decide +kernel

@[expose] def ecItem_925 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [28], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_925 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8082 ecItem_925 = true := by
  decide +kernel

@[expose] def ecItem_926 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [31], [3, 5, 28, 30, 36, 38], [4, 7, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 373295162281850576890035867484160), (25, 10536916062496440037470823029669888), (26, 13280852495906960077403556872716288), (27, 9197709129399725492309385283633152), (29, 9442213501322442682085789325590528), (31, 12646306932856660436831241345433600), (33, 13262698973894184230861584231038976), (34, 16446867488475184874295085452230656), (35, 10974567837775456562583266872262656), (37, 10641769138216503589251449746358272), (39, 16923962969711292403892388542545920), (40, 16122287499418478321116479146164224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_926 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8083 ecItem_926 = true := by
  decide +kernel

@[expose] def ecItem_927 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [47], [3, 4, 44, 46, 52, 54], [5, 8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 373295162281850576890035867484160), (41, 10536916062496440037470823029669888), (42, 13280852495906960077403556872716288), (43, 9197709129399725492309385283633152), (45, 9442213501322442682085789325590528), (47, 12646306932856660436831241345433600), (49, 13262698973894184230861584231038976), (50, 16446867488475184874295085452230656), (51, 10974567837775456562583266872262656), (53, 10641769138216503589251449746358272), (55, 16923962969711292403892388542545920), (56, 16122287499418478321116479146164224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_927 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8084 ecItem_927 = true := by
  decide +kernel

@[expose] def ecItem_928 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [15], [4, 5, 12, 14, 20, 22], [3, 6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 373295162281850576890035867484160), (9, 10536916062496440037470823029669888), (10, 13280852495906960077403556872716288), (11, 9197709129399725492309385283633152), (13, 9442213501322442682085789325590528), (15, 12646306932856660436831241345433600), (17, 13262698973894184230861584231038976), (18, 16446867488475184874295085452230656), (19, 10974567837775456562583266872262656), (21, 10641769138216503589251449746358272), (23, 16923962969711292403892388542545920), (24, 16122287499418478321116479146164224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_928 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8085 ecItem_928 = true := by
  decide +kernel

@[expose] def ecItem_929 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [31, 36], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 35, 38, 39], [4, 29, 31, 36, 37, 40], false, true, false, none, .direct (245192555312768034039589554305955) (43291827520159604533482470399107)⟩)]

private theorem hEC_929 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8086 ecItem_929 = true := by
  decide +kernel

@[expose] def ecItem_930 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [47, 52], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 51, 54, 55], [5, 45, 47, 52, 53, 56], false, true, false, none, .direct (245192555312768034039589554305955) (43291827520159604533482470399107)⟩)]

private theorem hEC_930 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8087 ecItem_930 = true := by
  decide +kernel

@[expose] def ecItem_931 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [15, 20], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 19, 22, 23], [3, 13, 15, 20, 21, 24], false, true, false, none, .direct (245192555312768034039589554305955) (43291827520159604533482470399107)⟩)]

private theorem hEC_931 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8088 ecItem_931 = true := by
  decide +kernel

@[expose] def ecItem_932 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [31, 38], [3, 5, 7, 25, 26, 27, 28, 30, 33, 34, 35, 36, 39], [4, 29, 31, 37, 38, 40], false, true, false, none, .direct (227366466361640589622613451058701) (40123438539464583000211889568372)⟩)]

private theorem hEC_932 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8089 ecItem_932 = true := by
  decide +kernel

@[expose] def ecItem_933 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [47, 54], [3, 4, 8, 41, 42, 43, 44, 46, 49, 50, 51, 52, 55], [5, 45, 47, 53, 54, 56], false, true, false, none, .direct (227366466361640589622613451058701) (40123438539464583000211889568372)⟩)]

private theorem hEC_933 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8090 ecItem_933 = true := by
  decide +kernel

@[expose] def ecItem_934 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [15, 22], [4, 5, 6, 9, 10, 11, 12, 14, 17, 18, 19, 20, 23], [3, 13, 15, 21, 22, 24], false, true, false, none, .direct (227366466361640589622613451058701) (40123438539464583000211889568372)⟩)]

private theorem hEC_934 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8091 ecItem_934 = true := by
  decide +kernel

@[expose] def ecItem_935 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [3], [5, 7], [3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 25, 26, 27, 29, 32, 33, 34, 35, 37, 39, 40], [(3, 75417489991591489089333458553012224), (25, 4452291030891470011748489928361639936), (26, 3397541518870394116738596410604126208), (27, 3811657443793971121209406426343014400), (29, 3791060434155915479596626346571202560), (32, 3648867247093947246244144875585929216), (33, 4008145570724616361740572359441514496), (34, 3138723099754305839877682818273247232), (35, 3623500007632603008351409364705214464), (37, 3653390395580442614890327959672979456), (39, 3407058621247957002304177391450193920), (40, 3422119537121636711703537708525682688)]⟩, .direct (11704386377482847846479015412556767258) (0)⟩)]

private theorem hEC_935 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8092 ecItem_935 = true := by
  decide +kernel

@[expose] def ecItem_936 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [4], [3, 8], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 41, 42, 43, 45, 48, 49, 50, 51, 53, 55, 56], [(4, 75379460359855152330575943393345536), (41, 4451968657691848155261212554627645440), (42, 3397498819589786745561022166774841344), (43, 3811614744505575387109959420145041408), (45, 3791017734866734061773591903150800896), (48, 3648824089409819376084340006675546112), (49, 4008107031419802638312033265437900800), (50, 3138684560389878732856828399208890368), (51, 3623458519419682939336210729591111680), (53, 3653351828055702998988017975785684992), (55, 3407020081873316597172496647199916032), (56, 3422080997746342258813979518413307904)]⟩, .direct (11720134559600906628399348725101669803) (0)⟩)]

private theorem hEC_936 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8093 ecItem_936 = true := by
  decide +kernel

@[expose] def ecItem_937 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [5], [4, 6], [3, 5, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 9, 10, 11, 13, 16, 17, 18, 19, 21, 23, 24], [(5, 75379460359855152330575943393345536), (9, 4451968657691848155261212554627645440), (10, 3397498819589786745561022166774841344), (11, 3811614744505575387109959420145041408), (13, 3791017734866734061773591903150800896), (16, 3648824089409819376084340006675546112), (17, 4008107031419802638312033265437900800), (18, 3138684560389878732856828399208890368), (19, 3623458519419682939336210729591111680), (21, 3653351828055702998988017975785684992), (23, 3407020081873316597172496647199916032), (24, 3422080997746342258813979518413307904)]⟩, .direct (11720134559600906628399348725101669803) (0)⟩)]

private theorem hEC_937 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8094 ecItem_937 = true := by
  decide +kernel

@[expose] def ecItem_938 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [17], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1515734228529355836605705375296806463) (1053856323099622825135696433036607)⟩)]

private theorem hEC_938 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8095 ecItem_938 = true := by
  decide +kernel

@[expose] def ecItem_939 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [33], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1515734228529355836605705375296806463) (1053856323099622825135696433036607)⟩)]

private theorem hEC_939 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8096 ecItem_939 = true := by
  decide +kernel

@[expose] def ecItem_940 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [49], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1515734228529355836605705375296806463) (1053856323099622825135696433036607)⟩)]

private theorem hEC_940 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8097 ecItem_940 = true := by
  decide +kernel

@[expose] def ecItem_941 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(91, 2, ⟨11, 12, [6], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (33689474273152323558450463141821656284) (738548220553949889993023354651131)⟩)]

private theorem hEC_941 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8098 ecItem_941 = true := by
  decide +kernel

@[expose] def ecItem_942 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 2, ⟨27, 28, [7], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (33689474273152323558450463141821656284) (738548220553949889993023354651131)⟩)]

private theorem hEC_942 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8099 ecItem_942 = true := by
  decide +kernel

@[expose] def ecItem_943 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(188, 2, ⟨43, 44, [8], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (33689474273152323558450463141821656284) (738548220553949889993023354651131)⟩)]

private theorem hEC_943 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8100 ecItem_943 = true := by
  decide +kernel

@[expose] def ecItem_944 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [3], [5, 7, 26], [3, 4, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 25, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(3, 83408121100363399173805553464901632), (25, 4414523977508390303139385029274107904), (27, 3817444246961341202260593855285952512), (29, 3791889678083238324321946639460728832), (31, 3550973213499980665786810498652569600), (33, 4052474045102069065401971177829695488), (34, 3167299497313272353622281742503116800), (35, 3632479004846577540990212083283918848), (37, 3667600117722497571863812456887353344), (39, 3448680516284330407953514091526488064), (40, 3459888230252094019087068899485679616)]⟩, .direct (4584108941266865948156567227251158962) (1348923696954192483199076759051137893)⟩)]

private theorem hEC_944 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8101 ecItem_944 = true := by
  decide +kernel

@[expose] def ecItem_945 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [4], [3, 8, 42], [4, 5, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 41, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(4, 83385022663800217665412545460043776), (41, 4414211447203798121275208874573430784), (43, 3817416622131306137524965126243876864), (45, 3791861992050786437379513420779356160), (47, 3550663513301175124950588192794345472), (49, 4052450637100281447408395661286047744), (50, 3167276089275277761508734297400410112), (51, 3632451397513462812165114619475525632), (53, 3667572510388565283341368185751339008), (55, 3448657108240130035985665573907333120), (56, 3459864822207496378038848972962922496)]⟩, .direct (4587017930632456937271566080942039232) (1349770415393106352180150405484232920)⟩)]

private theorem hEC_945 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8102 ecItem_945 = true := by
  decide +kernel

@[expose] def ecItem_946 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [5], [4, 6, 10], [3, 5, 8, 9, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 9, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(5, 83385022663800217665412545460043776), (9, 4414211447203798121275208874573430784), (11, 3817416622131306137524965126243876864), (13, 3791861992050786437379513420779356160), (15, 3550663513301175124950588192794345472), (17, 4052450637100281447408395661286047744), (18, 3167276089275277761508734297400410112), (19, 3632451397513462812165114619475525632), (21, 3667572510388565283341368185751339008), (23, 3448657108240130035985665573907333120), (24, 3459864822207496378038848972962922496)]⟩, .direct (4587017930632456937271566080942039232) (1349770415393106352180150405484232920)⟩)]

private theorem hEC_946 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8103 ecItem_946 = true := by
  decide +kernel

@[expose] def ecItem_947 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [50, 51], [3, 4, 8, 41, 42, 44, 46, 49], [5, 43, 45, 47, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2145157332160526679181021984462685) (378114368681326108701144292546869)⟩)]

private theorem hEC_947 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8104 ecItem_947 = true := by
  decide +kernel

@[expose] def ecItem_948 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [18, 19], [4, 5, 6, 9, 10, 12, 14, 17], [3, 11, 13, 15, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2145157332160526679181021984462685) (378114368681326108701144292546869)⟩)]

private theorem hEC_948 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8105 ecItem_948 = true := by
  decide +kernel

@[expose] def ecItem_949 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [34, 35], [3, 5, 7, 25, 26, 28, 30, 33], [4, 27, 29, 31, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2145157332160526679181021984462685) (378114368681326108701144292546869)⟩)]

private theorem hEC_949 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8106 ecItem_949 = true := by
  decide +kernel

theorem hEdgeClauseChunk_18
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
    ∀ j, 8057 ≤ j → j < 8107 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8057 + (j - 8057) := by omega
  have hlt : j - 8057 < 50 := by omega
  rw [hsub]
  exact match j - 8057, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8057 ecItem_900 hEC_900 8057 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8058 ecItem_901 hEC_901 8058 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8059 ecItem_902 hEC_902 8059 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8060 ecItem_903 hEC_903 8060 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8061 ecItem_904 hEC_904 8061 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8062 ecItem_905 hEC_905 8062 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8063 ecItem_906 hEC_906 8063 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8064 ecItem_907 hEC_907 8064 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8065 ecItem_908 hEC_908 8065 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8066 ecItem_909 hEC_909 8066 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8067 ecItem_910 hEC_910 8067 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8068 ecItem_911 hEC_911 8068 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8069 ecItem_912 hEC_912 8069 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8070 ecItem_913 hEC_913 8070 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8071 ecItem_914 hEC_914 8071 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8072 ecItem_915 hEC_915 8072 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8073 ecItem_916 hEC_916 8073 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8074 ecItem_917 hEC_917 8074 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8075 ecItem_918 hEC_918 8075 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8076 ecItem_919 hEC_919 8076 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8077 ecItem_920 hEC_920 8077 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8078 ecItem_921 hEC_921 8078 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8079 ecItem_922 hEC_922 8079 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8080 ecItem_923 hEC_923 8080 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8081 ecItem_924 hEC_924 8081 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8082 ecItem_925 hEC_925 8082 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8083 ecItem_926 hEC_926 8083 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8084 ecItem_927 hEC_927 8084 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8085 ecItem_928 hEC_928 8085 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8086 ecItem_929 hEC_929 8086 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8087 ecItem_930 hEC_930 8087 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8088 ecItem_931 hEC_931 8088 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8089 ecItem_932 hEC_932 8089 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8090 ecItem_933 hEC_933 8090 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8091 ecItem_934 hEC_934 8091 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8092 ecItem_935 hEC_935 8092 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8093 ecItem_936 hEC_936 8093 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8094 ecItem_937 hEC_937 8094 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8095 ecItem_938 hEC_938 8095 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8096 ecItem_939 hEC_939 8096 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8097 ecItem_940 hEC_940 8097 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8098 ecItem_941 hEC_941 8098 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8099 ecItem_942 hEC_942 8099 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8100 ecItem_943 hEC_943 8100 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8101 ecItem_944 hEC_944 8101 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8102 ecItem_945 hEC_945 8102 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8103 ecItem_946 hEC_946 8103 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8104 ecItem_947 hEC_947 8104 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8105 ecItem_948 hEC_948 8105 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8106 ecItem_949 hEC_949 8106 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
