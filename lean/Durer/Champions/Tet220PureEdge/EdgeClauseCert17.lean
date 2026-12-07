module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_850 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [48], [3, 4, 8, 41, 49, 50, 51], [5, 42, 43, 44, 45, 46, 47, 48, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_850 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12329 ecItem_850 = true := by
  decide +kernel

@[expose] def ecItem_851 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [16], [4, 5, 6, 9, 17, 18, 19], [3, 10, 11, 12, 13, 14, 15, 16, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_851 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12330 ecItem_851 = true := by
  decide +kernel

@[expose] def ecItem_852 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [32], [3, 5, 7, 25, 33, 34, 35], [4, 26, 27, 28, 29, 30, 31, 32, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_852 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12331 ecItem_852 = true := by
  decide +kernel

@[expose] def ecItem_853 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 4, ⟨6, 12, [9], [3], [6, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1127705226074627618028083175570257623) (0)⟩)]

private theorem hEC_853 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12332 ecItem_853 = true := by
  decide +kernel

@[expose] def ecItem_854 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 3, ⟨7, 28, [25], [4], [7, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1127705226074627618028083175570257623) (0)⟩)]

private theorem hEC_854 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12333 ecItem_854 = true := by
  decide +kernel

@[expose] def ecItem_855 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(76, 3, ⟨8, 44, [41], [5], [8, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1127705226074627618028083175570257623) (0)⟩)]

private theorem hEC_855 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12334 ecItem_855 = true := by
  decide +kernel

@[expose] def ecItem_856 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 6, ⟨7, 35, [26], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (1465574120803336250423545246252386996) (0)⟩)]

private theorem hEC_856 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12335 ecItem_856 = true := by
  decide +kernel

@[expose] def ecItem_857 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 6, ⟨8, 51, [42], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (1465574120803336250423545246252386996) (0)⟩)]

private theorem hEC_857 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12336 ecItem_857 = true := by
  decide +kernel

@[expose] def ecItem_858 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [10], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (1465574120803336250423545246252386996) (0)⟩)]

private theorem hEC_858 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12337 ecItem_858 = true := by
  decide +kernel

@[expose] def ecItem_859 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [33], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_859 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12338 ecItem_859 = true := by
  decide +kernel

@[expose] def ecItem_860 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [49], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_860 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12339 ecItem_860 = true := by
  decide +kernel

@[expose] def ecItem_861 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [17], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_861 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12340 ecItem_861 = true := by
  decide +kernel

@[expose] def ecItem_862 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (27072592235507595902502495863887954984) (0)⟩)]

private theorem hEC_862 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12341 ecItem_862 = true := by
  decide +kernel

@[expose] def ecItem_863 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (27072592235507595902502495863887954984) (0)⟩)]

private theorem hEC_863 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12342 ecItem_863 = true := by
  decide +kernel

@[expose] def ecItem_864 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (27072592235507595902502495863887954984) (0)⟩)]

private theorem hEC_864 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12343 ecItem_864 = true := by
  decide +kernel

@[expose] def ecItem_865 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28], [3, 5, 7, 33, 39], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_865 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12344 ecItem_865 = true := by
  decide +kernel

@[expose] def ecItem_866 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44], [3, 4, 8, 49, 55], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_866 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12345 ecItem_866 = true := by
  decide +kernel

@[expose] def ecItem_867 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [34], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(25, 13200258142747380644108470629433344), (26, 20997375811333871724688417763622912), (27, 19578153891951783486905927468056576), (29, 18941754912002702575604357811666944), (31, 19049369353457298934327164381691904), (32, 18711995393763770994549028129079296), (33, 32336093137809226232684260989337600), (34, 32380024368462268304552148695252992), (35, 23768019435947810641604230825115648), (39, 33819012990887486655181204769210368), (40, 32705232978563051037367656356249600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_867 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12346 ecItem_867 = true := by
  decide +kernel

@[expose] def ecItem_868 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [50], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 55, 56], [(41, 13200258142747380644108470629433344), (42, 20997375811333871724688417763622912), (43, 19578153891951783486905927468056576), (45, 18941754912002702575604357811666944), (47, 19049369353457298934327164381691904), (48, 18711995393763770994549028129079296), (49, 32336093137809226232684260989337600), (50, 32380024368462268304552148695252992), (51, 23768019435947810641604230825115648), (55, 33819012990887486655181204769210368), (56, 32705232978563051037367656356249600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_868 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12347 ecItem_868 = true := by
  decide +kernel

@[expose] def ecItem_869 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [18], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 23, 24], [(9, 13200258142747380644108470629433344), (10, 20997375811333871724688417763622912), (11, 19578153891951783486905927468056576), (13, 18941754912002702575604357811666944), (15, 19049369353457298934327164381691904), (16, 18711995393763770994549028129079296), (17, 32336093137809226232684260989337600), (18, 32380024368462268304552148695252992), (19, 23768019435947810641604230825115648), (23, 33819012990887486655181204769210368), (24, 32705232978563051037367656356249600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_869 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12348 ecItem_869 = true := by
  decide +kernel

@[expose] def ecItem_870 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [27], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_870 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12349 ecItem_870 = true := by
  decide +kernel

@[expose] def ecItem_871 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [43], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_871 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12350 ecItem_871 = true := by
  decide +kernel

@[expose] def ecItem_872 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [11], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_872 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12351 ecItem_872 = true := by
  decide +kernel

@[expose] def ecItem_873 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 1, ⟨42, 45, [8], [5], [8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (173716748653154761866741383116822347286) (95690166245257209653780006764365982)⟩)]

private theorem hEC_873 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12352 ecItem_873 = true := by
  decide +kernel

@[expose] def ecItem_874 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 1, ⟨10, 13, [6], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (173716748653154761866741383116822347286) (95690166245257209653780006764365982)⟩)]

private theorem hEC_874 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12353 ecItem_874 = true := by
  decide +kernel

@[expose] def ecItem_875 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨26, 29, [7], [4], [7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (173716748653154761866741383116822347286) (95690166245257209653780006764365982)⟩)]

private theorem hEC_875 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12354 ecItem_875 = true := by
  decide +kernel

@[expose] def ecItem_876 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [39], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(25, 12080742780640989911146640523132928), (26, 20011862670981064904646276092526592), (27, 18517197667773763163890225160126464), (29, 17875389568828865161803988765507584), (31, 18007366736100244692025038679834624), (32, 17698816961027362605887589479088128), (33, 31230521019168119291344607487459328), (34, 31535771289777266014339075363831808), (37, 23541576651140821688323281858330624), (39, 32592678323342844361907860685193216), (40, 31485804525982112950741956755980288)]⟩, .base⟩)]

private theorem hEC_876 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12355 ecItem_876 = true := by
  decide +kernel

@[expose] def ecItem_877 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [55], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(41, 12080742780640989911146640523132928), (42, 20011862670981064904646276092526592), (43, 18517197667773763163890225160126464), (45, 17875389568828865161803988765507584), (47, 18007366736100244692025038679834624), (48, 17698816961027362605887589479088128), (49, 31230521019168119291344607487459328), (50, 31535771289777266014339075363831808), (53, 23541576651140821688323281858330624), (55, 32592678323342844361907860685193216), (56, 31485804525982112950741956755980288)]⟩, .base⟩)]

private theorem hEC_877 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12356 ecItem_877 = true := by
  decide +kernel

@[expose] def ecItem_878 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [23], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(9, 12080742780640989911146640523132928), (10, 20011862670981064904646276092526592), (11, 18517197667773763163890225160126464), (13, 17875389568828865161803988765507584), (15, 18007366736100244692025038679834624), (16, 17698816961027362605887589479088128), (17, 31230521019168119291344607487459328), (18, 31535771289777266014339075363831808), (21, 23541576651140821688323281858330624), (23, 32592678323342844361907860685193216), (24, 31485804525982112950741956755980288)]⟩, .base⟩)]

private theorem hEC_878 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12357 ecItem_878 = true := by
  decide +kernel

@[expose] def ecItem_879 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [29], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 37, 39, 40], [(26, 1437326729520355717568546335621120), (27, 2098394712831600239703691047731200), (29, 2090185773961897418466156068470784), (31, 2605707235010936072609980605267968), (32, 2383686845881768146410946114355200), (34, 2896258907280511524820789172895744), (37, 2263199513510587996817902931017728), (39, 3720495188965291372847346644680704), (40, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_879 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12358 ecItem_879 = true := by
  decide +kernel

@[expose] def ecItem_880 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [45], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 53, 55, 56], [(42, 1437326729520355717568546335621120), (43, 2098394712831600239703691047731200), (45, 2090185773961897418466156068470784), (47, 2605707235010936072609980605267968), (48, 2383686845881768146410946114355200), (50, 2896258907280511524820789172895744), (53, 2263199513510587996817902931017728), (55, 3720495188965291372847346644680704), (56, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_880 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12359 ecItem_880 = true := by
  decide +kernel

@[expose] def ecItem_881 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [13], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 21, 23, 24], [(10, 1437326729520355717568546335621120), (11, 2098394712831600239703691047731200), (13, 2090185773961897418466156068470784), (15, 2605707235010936072609980605267968), (16, 2383686845881768146410946114355200), (18, 2896258907280511524820789172895744), (21, 2263199513510587996817902931017728), (23, 3720495188965291372847346644680704), (24, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_881 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12360 ecItem_881 = true := by
  decide +kernel

@[expose] def ecItem_882 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [30], [3, 5, 7, 36], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_882 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12361 ecItem_882 = true := by
  decide +kernel

@[expose] def ecItem_883 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46], [3, 4, 8, 52], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_883 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12362 ecItem_883 = true := by
  decide +kernel

@[expose] def ecItem_884 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14], [4, 5, 6, 20], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_884 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12363 ecItem_884 = true := by
  decide +kernel

@[expose] def ecItem_885 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [18], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_885 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12364 ecItem_885 = true := by
  decide +kernel

@[expose] def ecItem_886 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [50], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_886 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12365 ecItem_886 = true := by
  decide +kernel

@[expose] def ecItem_887 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [16], [4, 5, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1513855102909149019019673566445568), (11, 2169390370422803320639961325109248), (13, 2170228861084117773869130830577664), (15, 2738062077854477375658671707521024), (16, 2512321838108785439183228882649088), (18, 2982147964709859426722364442804224), (19, 2097149137833794717122911163908096), (21, 2283430099414731088076135399948288), (23, 3836675092278733675929881517490176), (24, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_887 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12366 ecItem_887 = true := by
  decide +kernel

@[expose] def ecItem_888 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [32], [3, 5, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1513855102909149019019673566445568), (27, 2169390370422803320639961325109248), (29, 2170228861084117773869130830577664), (31, 2738062077854477375658671707521024), (32, 2512321838108785439183228882649088), (34, 2982147964709859426722364442804224), (35, 2097149137833794717122911163908096), (37, 2283430099414731088076135399948288), (39, 3836675092278733675929881517490176), (40, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_888 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12367 ecItem_888 = true := by
  decide +kernel

@[expose] def ecItem_889 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [48], [3, 4, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1513855102909149019019673566445568), (43, 2169390370422803320639961325109248), (45, 2170228861084117773869130830577664), (47, 2738062077854477375658671707521024), (48, 2512321838108785439183228882649088), (50, 2982147964709859426722364442804224), (51, 2097149137833794717122911163908096), (53, 2283430099414731088076135399948288), (55, 3836675092278733675929881517490176), (56, 3591674915544651554147345968922624)]⟩, .base⟩)]

private theorem hEC_889 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12368 ecItem_889 = true := by
  decide +kernel

@[expose] def ecItem_890 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [16], [4, 5, 6, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1409639529369893439153466062667776), (11, 2177604434144939463567447676682240), (13, 2117301972260966787506653131440128), (15, 2569954213962090408379358090625024), (16, 2451773385386188057012619890917376), (18, 2808170243018262253183207420723200), (19, 1951142419683185956911902281957376), (21, 2136797072919918236451599034613760), (23, 3620509652367837753610987263492096), (24, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_890 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12369 ecItem_890 = true := by
  decide +kernel

@[expose] def ecItem_891 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [32], [3, 5, 7, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1409639529369893439153466062667776), (27, 2177604434144939463567447676682240), (29, 2117301972260966787506653131440128), (31, 2569954213962090408379358090625024), (32, 2451773385386188057012619890917376), (34, 2808170243018262253183207420723200), (35, 1951142419683185956911902281957376), (37, 2136797072919918236451599034613760), (39, 3620509652367837753610987263492096), (40, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_891 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12370 ecItem_891 = true := by
  decide +kernel

@[expose] def ecItem_892 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [48], [3, 4, 8, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1409639529369893439153466062667776), (43, 2177604434144939463567447676682240), (45, 2117301972260966787506653131440128), (47, 2569954213962090408379358090625024), (48, 2451773385386188057012619890917376), (50, 2808170243018262253183207420723200), (51, 1951142419683185956911902281957376), (53, 2136797072919918236451599034613760), (55, 3620509652367837753610987263492096), (56, 3390234632058173859487648491503616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_892 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12371 ecItem_892 = true := by
  decide +kernel

@[expose] def ecItem_893 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [16], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1436765310714326645916458079485952), (11, 2124754782318827762877483836243968), (13, 2119546820311169265165915478032384), (15, 2667591373773010606838344365113344), (16, 2432083238025788138306069193555968), (18, 2852084235767258458667096832212992), (19, 1937800091660308351401155314581504), (21, 2120623779610327027769081843417088), (23, 3682530100106080868497456491397120), (24, 3435166647720585465657172793753600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_893 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12372 ecItem_893 = true := by
  decide +kernel

@[expose] def ecItem_894 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [32], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1436765310714326645916458079485952), (27, 2124754782318827762877483836243968), (29, 2119546820311169265165915478032384), (31, 2667591373773010606838344365113344), (32, 2432083238025788138306069193555968), (34, 2852084235767258458667096832212992), (35, 1937800091660308351401155314581504), (37, 2120623779610327027769081843417088), (39, 3682530100106080868497456491397120), (40, 3435166647720585465657172793753600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_894 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12373 ecItem_894 = true := by
  decide +kernel

@[expose] def ecItem_895 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [48], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1436765310714326645916458079485952), (43, 2124754782318827762877483836243968), (45, 2119546820311169265165915478032384), (47, 2667591373773010606838344365113344), (48, 2432083238025788138306069193555968), (50, 2852084235767258458667096832212992), (51, 1937800091660308351401155314581504), (53, 2120623779610327027769081843417088), (55, 3682530100106080868497456491397120), (56, 3435166647720585465657172793753600)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_895 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12374 ecItem_895 = true := by
  decide +kernel

@[expose] def ecItem_896 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [16], [4, 5, 6, 9, 17, 23], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21], [(10, 1431128137085309739457205562769408), (11, 2109905808268371152320129493106688), (13, 2077885208845383836536959144034304), (15, 2681861580732912824454233314033664), (16, 2472532296415166349033847113383936), (18, 2898446569220155868595626516152320), (19, 1876845449214581909138262554836992), (21, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_896 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12375 ecItem_896 = true := by
  decide +kernel

@[expose] def ecItem_897 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [32], [3, 5, 7, 25, 33, 39], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37], [(26, 1431128137085309739457205562769408), (27, 2109905808268371152320129493106688), (29, 2077885208845383836536959144034304), (31, 2681861580732912824454233314033664), (32, 2472532296415166349033847113383936), (34, 2898446569220155868595626516152320), (35, 1876845449214581909138262554836992), (37, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_897 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12376 ecItem_897 = true := by
  decide +kernel

@[expose] def ecItem_898 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [48], [3, 4, 8, 41, 49, 55], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53], [(42, 1431128137085309739457205562769408), (43, 2109905808268371152320129493106688), (45, 2077885208845383836536959144034304), (47, 2681861580732912824454233314033664), (48, 2472532296415166349033847113383936), (50, 2898446569220155868595626516152320), (51, 1876845449214581909138262554836992), (53, 2060217549899060933170714283868160)]⟩, .base⟩)]

private theorem hEC_898 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12377 ecItem_898 = true := by
  decide +kernel

@[expose] def ecItem_899 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11], [4, 5, 6, 12, 14, 17, 20], [3, 9, 10, 11, 13, 15, 16, 18, 19, 21, 22, 23], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 18, 19, 21, 23], [(9, 4819185353164838884619665159487488), (10, 15329441422667531990922259318439936), (11, 15342102692982968508164071881703424), (13, 14505836509460979068827674882342912), (15, 12705850062037210581281758416732160), (16, 12514106672934919394948273259151360), (18, 27525444696455971084186040806670336), (19, 19456976218326928212079541307310080), (21, 20679409290334496855156354468282368), (23, 31278850906257245714458939318337536)]⟩, .base⟩)]

private theorem hEC_899 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12378 ecItem_899 = true := by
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
    ∀ j, 12329 ≤ j → j < 12379 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12329 + (j - 12329) := by omega
  have hlt : j - 12329 < 50 := by omega
  rw [hsub]
  exact match j - 12329, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12329 ecItem_850 hEC_850 12329 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12330 ecItem_851 hEC_851 12330 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12331 ecItem_852 hEC_852 12331 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12332 ecItem_853 hEC_853 12332 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12333 ecItem_854 hEC_854 12333 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12334 ecItem_855 hEC_855 12334 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12335 ecItem_856 hEC_856 12335 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12336 ecItem_857 hEC_857 12336 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12337 ecItem_858 hEC_858 12337 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12338 ecItem_859 hEC_859 12338 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12339 ecItem_860 hEC_860 12339 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12340 ecItem_861 hEC_861 12340 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12341 ecItem_862 hEC_862 12341 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12342 ecItem_863 hEC_863 12342 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12343 ecItem_864 hEC_864 12343 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12344 ecItem_865 hEC_865 12344 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12345 ecItem_866 hEC_866 12345 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12346 ecItem_867 hEC_867 12346 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12347 ecItem_868 hEC_868 12347 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12348 ecItem_869 hEC_869 12348 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12349 ecItem_870 hEC_870 12349 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12350 ecItem_871 hEC_871 12350 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12351 ecItem_872 hEC_872 12351 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12352 ecItem_873 hEC_873 12352 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12353 ecItem_874 hEC_874 12353 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12354 ecItem_875 hEC_875 12354 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12355 ecItem_876 hEC_876 12355 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12356 ecItem_877 hEC_877 12356 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12357 ecItem_878 hEC_878 12357 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12358 ecItem_879 hEC_879 12358 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12359 ecItem_880 hEC_880 12359 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12360 ecItem_881 hEC_881 12360 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12361 ecItem_882 hEC_882 12361 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12362 ecItem_883 hEC_883 12362 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12363 ecItem_884 hEC_884 12363 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12364 ecItem_885 hEC_885 12364 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12365 ecItem_886 hEC_886 12365 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12366 ecItem_887 hEC_887 12366 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12367 ecItem_888 hEC_888 12367 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12368 ecItem_889 hEC_889 12368 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12369 ecItem_890 hEC_890 12369 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12370 ecItem_891 hEC_891 12370 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12371 ecItem_892 hEC_892 12371 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12372 ecItem_893 hEC_893 12372 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12373 ecItem_894 hEC_894 12373 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12374 ecItem_895 hEC_895 12374 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12375 ecItem_896 hEC_896 12375 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12376 ecItem_897 hEC_897 12376 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12377 ecItem_898 hEC_898 12377 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12378 ecItem_899 hEC_899 12378 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
