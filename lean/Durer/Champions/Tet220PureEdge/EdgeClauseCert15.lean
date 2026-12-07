module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_750 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [37], [3, 5, 7, 25, 33], [4, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_750 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12229 ecItem_750 = true := by
  decide +kernel

@[expose] def ecItem_751 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [53], [3, 4, 8, 41, 49], [5, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_751 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12230 ecItem_751 = true := by
  decide +kernel

@[expose] def ecItem_752 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [21], [4, 5, 6, 9, 17], [3, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_752 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12231 ecItem_752 = true := by
  decide +kernel

@[expose] def ecItem_753 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [43], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_753 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12232 ecItem_753 = true := by
  decide +kernel

@[expose] def ecItem_754 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [11], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_754 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12233 ecItem_754 = true := by
  decide +kernel

@[expose] def ecItem_755 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [27], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_755 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12234 ecItem_755 = true := by
  decide +kernel

@[expose] def ecItem_756 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [43], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12021527008213291823189686761816064), (42, 19816315021741746419648280007802880), (43, 18321481084513748968845360135929856), (45, 17682568932023442652594307231383552), (47, 17858425798886579882490290669355008), (48, 17521938387592084827901123882909696), (49, 30351195629499568964569770894557184), (50, 31029310738849859131340425000910848), (51, 22665585718584640166401694773542912), (53, 22871802619563054531917007533637632), (55, 31791534691140854810563281636294656), (56, 30675870029081535619580537381847040)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_756 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12235 ecItem_756 = true := by
  decide +kernel

@[expose] def ecItem_757 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [11], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 12021527008213291823189686761816064), (10, 19816315021741746419648280007802880), (11, 18321481084513748968845360135929856), (13, 17682568932023442652594307231383552), (15, 17858425798886579882490290669355008), (16, 17521938387592084827901123882909696), (17, 30351195629499568964569770894557184), (18, 31029310738849859131340425000910848), (19, 22665585718584640166401694773542912), (21, 22871802619563054531917007533637632), (23, 31791534691140854810563281636294656), (24, 30675870029081535619580537381847040)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_757 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12236 ecItem_757 = true := by
  decide +kernel

@[expose] def ecItem_758 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [27], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 12021527008213291823189686761816064), (26, 19816315021741746419648280007802880), (27, 18321481084513748968845360135929856), (29, 17682568932023442652594307231383552), (31, 17858425798886579882490290669355008), (32, 17521938387592084827901123882909696), (33, 30351195629499568964569770894557184), (34, 31029310738849859131340425000910848), (35, 22665585718584640166401694773542912), (37, 22871802619563054531917007533637632), (39, 31791534691140854810563281636294656), (40, 30675870029081535619580537381847040)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_758 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12237 ecItem_758 = true := by
  decide +kernel

@[expose] def ecItem_759 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [43], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_759 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12238 ecItem_759 = true := by
  decide +kernel

@[expose] def ecItem_760 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [11], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_760 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12239 ecItem_760 = true := by
  decide +kernel

@[expose] def ecItem_761 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [27], [3, 5, 7], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_761 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12240 ecItem_761 = true := by
  decide +kernel

@[expose] def ecItem_762 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [43], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_762 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12241 ecItem_762 = true := by
  decide +kernel

@[expose] def ecItem_763 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [11], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_763 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12242 ecItem_763 = true := by
  decide +kernel

@[expose] def ecItem_764 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [27], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_764 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12243 ecItem_764 = true := by
  decide +kernel

@[expose] def ecItem_765 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [43], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .base⟩)]

private theorem hEC_765 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12244 ecItem_765 = true := by
  decide +kernel

@[expose] def ecItem_766 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [11], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .base⟩)]

private theorem hEC_766 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12245 ecItem_766 = true := by
  decide +kernel

@[expose] def ecItem_767 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [27], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .base⟩)]

private theorem hEC_767 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12246 ecItem_767 = true := by
  decide +kernel

@[expose] def ecItem_768 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [44], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_768 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12247 ecItem_768 = true := by
  decide +kernel

@[expose] def ecItem_769 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [12], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_769 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12248 ecItem_769 = true := by
  decide +kernel

@[expose] def ecItem_770 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [28], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_770 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12249 ecItem_770 = true := by
  decide +kernel

@[expose] def ecItem_771 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [45], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 56], [(42, 1432630710608363190683952736108544), (43, 2109393912143914500095469437321216), (45, 2074229201618997921511485141417984), (47, 2685425220304394389598009175310336), (48, 2479047876205303238394145490862080), (50, 2902946336221594870664699058323456), (51, 1876918541091743255176912843046912), (53, 2053207569416515378564116032520192), (56, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_771 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12250 ecItem_771 = true := by
  decide +kernel

@[expose] def ecItem_772 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [13], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 24], [(10, 1432630710608363190683952736108544), (11, 2109393912143914500095469437321216), (13, 2074229201618997921511485141417984), (15, 2685425220304394389598009175310336), (16, 2479047876205303238394145490862080), (18, 2902946336221594870664699058323456), (19, 1876918541091743255176912843046912), (21, 2053207569416515378564116032520192), (24, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_772 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12251 ecItem_772 = true := by
  decide +kernel

@[expose] def ecItem_773 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [29], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 40], [(26, 1432630710608363190683952736108544), (27, 2109393912143914500095469437321216), (29, 2074229201618997921511485141417984), (31, 2685425220304394389598009175310336), (32, 2479047876205303238394145490862080), (34, 2902946336221594870664699058323456), (35, 1876918541091743255176912843046912), (37, 2053207569416515378564116032520192), (40, 3418422433907758534749766635487232)]⟩, .base⟩)]

private theorem hEC_773 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12252 ecItem_773 = true := by
  decide +kernel

@[expose] def ecItem_774 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4, 25], [7, 33], [4, 5, 8, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 1300375944554470153784358165670789120), (8, 6702370764449360718950777353561702400), (41, 6709200686302753688040174560114376704), (42, 5808754386994116286509443666046615552), (43, 6137648605143223405960218975183831040), (45, 6127368040762198627484758232805670912), (47, 5934286058452552782704327023870869504), (48, 5971853198095126406999329220031676416), (49, 6426928004300079521391736993485946880), (50, 5534128471217159458759305038915436544), (51, 5825372107718988052312341554963415040), (53, 5881436590554340834646650967134568448), (55, 5815820295276013539708129289812574208), (56, 5811458973071408770910885794283520000)]⟩, .direct (3527525061951268702915956311410496659) (0)⟩)]

private theorem hEC_774 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12253 ecItem_774 = true := by
  decide +kernel

@[expose] def ecItem_775 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5, 41], [8, 49], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 1300375944554470153784358165670789120), (6, 6702370764449360718950777353561702400), (9, 6709200686302753688040174560114376704), (10, 5808754386994116286509443666046615552), (11, 6137648605143223405960218975183831040), (13, 6127368040762198627484758232805670912), (15, 5934286058452552782704327023870869504), (16, 5971853198095126406999329220031676416), (17, 6426928004300079521391736993485946880), (18, 5534128471217155916984442886681526272), (19, 5825372107718988052312341554963415040), (21, 5881436590554340834646650967134568448), (23, 5815820295276013539708129289812574208), (24, 5811458973071408770910885794283520000)]⟩, .direct (3527525061951268706546783742377844191) (0)⟩)]

private theorem hEC_775 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12254 ecItem_775 = true := by
  decide +kernel

@[expose] def ecItem_776 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3, 9], [6, 17], [3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 1300134383317254553603613001114451968), (7, 6703130182923580800999735816336965632), (25, 6709962701242560060580760176912498688), (26, 5809512654049514749576203018868621312), (27, 6138388077954085569286984995717513216), (29, 6128126512160295401241411603948109824), (31, 5935048252485504813552525478165741568), (32, 5972615394468627298935451366413303808), (33, 6426681266466711329534008128125796352), (34, 5533881722801554732826197803080351744), (35, 5826061511680431224296594909670932480), (37, 5882125996552147533682883404545130496), (39, 5815573542344534888918576381718167552), (40, 5811212220048363434018490465495547904)]⟩, .direct (3535400815148533711684072641358692973) (0)⟩)]

private theorem hEC_776 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12255 ecItem_776 = true := by
  decide +kernel

@[expose] def ecItem_777 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 21715004399891715102892475660894208), (41, 183112825778184358000951588477206528), (42, 190364493856334936539091235703357440), (43, 130227078421607567115695879895384064), (45, 130966148832126960576797640247738368), (47, 193703849229438660739739239946649600), (49, 246110163842063124183058422666625024), (50, 310839241871231751976237421152960512), (51, 196595427580390687691897782971400192), (53, 198773676403363466737460514658451456), (55, 312931241167191809383197608083718144), (56, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_777 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12256 ecItem_777 = true := by
  decide +kernel

@[expose] def ecItem_778 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 21715004399891715102892475660894208), (9, 183112825778184358000951588477206528), (10, 190364493856334936539091235703357440), (11, 130227078421607567115695879895384064), (13, 130966148832126960576797640247738368), (15, 193703849229438660739739239946649600), (17, 246110163842063124183058422666625024), (18, 310839241871231751976237421152960512), (19, 196595427580390687691897782971400192), (21, 198773676403363466737460514658451456), (23, 312931241167191809383197608083718144), (24, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_778 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12257 ecItem_778 = true := by
  decide +kernel

@[expose] def ecItem_779 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 21715004399891715102892475660894208), (25, 183112825778184358000951588477206528), (26, 190364493856334936539091235703357440), (27, 130227078421607567115695879895384064), (29, 130966148832126960576797640247738368), (31, 193703849229438660739739239946649600), (33, 246110163842063124183058422666625024), (34, 310839241871231751976237421152960512), (35, 196595427580390687691897782971400192), (37, 198773676403363466737460514658451456), (39, 312931241167191809383197608083718144), (40, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_779 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12258 ecItem_779 = true := by
  decide +kernel

@[expose] def ecItem_780 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 10, ⟨6, 17, [10], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (399347863939756561187218590023129338) (0)⟩)]

private theorem hEC_780 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12259 ecItem_780 = true := by
  decide +kernel

@[expose] def ecItem_781 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 9, ⟨7, 33, [26], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (399347863939756561187218590023129338) (0)⟩)]

private theorem hEC_781 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12260 ecItem_781 = true := by
  decide +kernel

@[expose] def ecItem_782 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 9, ⟨8, 49, [42], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (399347863939756561187218590023129338) (0)⟩)]

private theorem hEC_782 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12261 ecItem_782 = true := by
  decide +kernel

@[expose] def ecItem_783 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [50], [3, 4, 8], [5, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 13221563898249714171285483504533504), (42, 20955611485059322226358901176008704), (43, 20055941336863194416068333169278976), (47, 19024665659813574388090404025139200), (48, 18763782343083009405447351354523648), (49, 32121480932527659223663657831366656), (50, 32832892510311107461011311826042880), (51, 24390250142399272383411390345379840), (53, 24701189844787483791441631406718976), (55, 33148596345145192619397154944843776), (56, 32025011131183686742026088089649152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_783 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12262 ecItem_783 = true := by
  decide +kernel

@[expose] def ecItem_784 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [18], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 13221563898249714171285483504533504), (10, 20955611485059322226358901176008704), (11, 20055941336863194416068333169278976), (15, 19024665659813574388090404025139200), (16, 18763782343083009405447351354523648), (17, 32121480932527659223663657831366656), (18, 32832892510311107461011311826042880), (19, 24390250142399272383411390345379840), (21, 24701189844787483791441631406718976), (23, 33148596345145192619397154944843776), (24, 32025011131183686742026088089649152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_784 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12263 ecItem_784 = true := by
  decide +kernel

@[expose] def ecItem_785 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [34], [3, 5, 7], [4, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 13221563898249714171285483504533504), (26, 20955611485059322226358901176008704), (27, 20055941336863194416068333169278976), (31, 19024665659813574388090404025139200), (32, 18763782343083009405447351354523648), (33, 32121480932527659223663657831366656), (34, 32832892510311107461011311826042880), (35, 24390250142399272383411390345379840), (37, 24701189844787483791441631406718976), (39, 33148596345145192619397154944843776), (40, 32025011131183686742026088089649152)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_785 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12264 ecItem_785 = true := by
  decide +kernel

@[expose] def ecItem_786 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (18977730052557107886284915752835811646) (168454355084508787028770269774250512)⟩)]

private theorem hEC_786 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12265 ecItem_786 = true := by
  decide +kernel

@[expose] def ecItem_787 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (18977730052557107886284915752835811646) (168454355084508787028770269774250512)⟩)]

private theorem hEC_787 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12266 ecItem_787 = true := by
  decide +kernel

@[expose] def ecItem_788 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (18977730052557107886284915752835811646) (168454355084508787028770269774250512)⟩)]

private theorem hEC_788 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12267 ecItem_788 = true := by
  decide +kernel

@[expose] def ecItem_789 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨10, 12, [13], [3, 6, 9], [10, 11, 13, 14, 15, 16], false, true, false, none, .direct (84792519864169538478782519360448829) (0)⟩)]

private theorem hEC_789 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12268 ecItem_789 = true := by
  decide +kernel

@[expose] def ecItem_790 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 2, ⟨26, 28, [29], [4, 7, 25], [26, 27, 29, 30, 31, 32], false, true, false, none, .direct (84792519864169538478782519360448829) (0)⟩)]

private theorem hEC_790 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12269 ecItem_790 = true := by
  decide +kernel

@[expose] def ecItem_791 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 2, ⟨42, 44, [45], [5, 8, 41], [42, 43, 45, 46, 47, 48], false, true, false, none, .direct (84792519864169538478782519360448829) (0)⟩)]

private theorem hEC_791 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12270 ecItem_791 = true := by
  decide +kernel

@[expose] def ecItem_792 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [46], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_792 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12271 ecItem_792 = true := by
  decide +kernel

@[expose] def ecItem_793 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_793 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12272 ecItem_793 = true := by
  decide +kernel

@[expose] def ecItem_794 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [30], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_794 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12273 ecItem_794 = true := by
  decide +kernel

@[expose] def ecItem_795 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [54], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_795 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12274 ecItem_795 = true := by
  decide +kernel

@[expose] def ecItem_796 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [55], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(41, 5267703712548017281153737649291264), (42, 15300068283044464338118958483767296), (43, 15531177630630555400668852711849984), (45, 14686902225628255656753614108491776), (47, 12860782662175295838374063811592192), (48, 12598196652949932629811183109537792), (50, 28301036108696401396088394089496576), (51, 19846417937323257910116520954953728), (53, 21029586376804922660419173164777472), (55, 30999733239725535302713849229082624), (56, 29912770073269132406776249681182720)]⟩, .base⟩)]

private theorem hEC_796 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12275 ecItem_796 = true := by
  decide +kernel

@[expose] def ecItem_797 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [23], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(9, 5267703712548017281153737649291264), (10, 15300068283044464338118958483767296), (11, 15531177630630555400668852711849984), (13, 14686902225628255656753614108491776), (15, 12860782662175295838374063811592192), (16, 12598196652949932629811183109537792), (18, 28301036108696401396088394089496576), (19, 19846417937323257910116520954953728), (21, 21029586376804922660419173164777472), (23, 30999733239725535302713849229082624), (24, 29912770073269132406776249681182720)]⟩, .base⟩)]

private theorem hEC_797 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12276 ecItem_797 = true := by
  decide +kernel

@[expose] def ecItem_798 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [39], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(25, 5267703712548017281153737649291264), (26, 15300068283044464338118958483767296), (27, 15531177630630555400668852711849984), (29, 14686902225628255656753614108491776), (31, 12860782662175295838374063811592192), (32, 12598196652949932629811183109537792), (34, 28301036108696401396088394089496576), (35, 19846417937323257910116520954953728), (37, 21029586376804922660419173164777472), (39, 30999733239725535302713849229082624), (40, 29912770073269132406776249681182720)]⟩, .base⟩)]

private theorem hEC_798 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12277 ecItem_798 = true := by
  decide +kernel

@[expose] def ecItem_799 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [53], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1457853902004509085176177138597888), (43, 2128696127183153223380635721138176), (45, 2089571278796064860189089503117312), (47, 2720217560680723011708347398225920), (48, 2517847111797337946644081897635840), (50, 2917544254056470339964064642367488), (51, 1891021480383435926164612434624512), (53, 2053491325151142953939111010893824), (55, 3644657531451587502484358520897536), (56, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_799 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12278 ecItem_799 = true := by
  decide +kernel

theorem hEdgeClauseChunk_15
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
    ∀ j, 12229 ≤ j → j < 12279 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12229 + (j - 12229) := by omega
  have hlt : j - 12229 < 50 := by omega
  rw [hsub]
  exact match j - 12229, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12229 ecItem_750 hEC_750 12229 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12230 ecItem_751 hEC_751 12230 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12231 ecItem_752 hEC_752 12231 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12232 ecItem_753 hEC_753 12232 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12233 ecItem_754 hEC_754 12233 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12234 ecItem_755 hEC_755 12234 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12235 ecItem_756 hEC_756 12235 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12236 ecItem_757 hEC_757 12236 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12237 ecItem_758 hEC_758 12237 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12238 ecItem_759 hEC_759 12238 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12239 ecItem_760 hEC_760 12239 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12240 ecItem_761 hEC_761 12240 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12241 ecItem_762 hEC_762 12241 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12242 ecItem_763 hEC_763 12242 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12243 ecItem_764 hEC_764 12243 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12244 ecItem_765 hEC_765 12244 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12245 ecItem_766 hEC_766 12245 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12246 ecItem_767 hEC_767 12246 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12247 ecItem_768 hEC_768 12247 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12248 ecItem_769 hEC_769 12248 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12249 ecItem_770 hEC_770 12249 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12250 ecItem_771 hEC_771 12250 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12251 ecItem_772 hEC_772 12251 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12252 ecItem_773 hEC_773 12252 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12253 ecItem_774 hEC_774 12253 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12254 ecItem_775 hEC_775 12254 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12255 ecItem_776 hEC_776 12255 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12256 ecItem_777 hEC_777 12256 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12257 ecItem_778 hEC_778 12257 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12258 ecItem_779 hEC_779 12258 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12259 ecItem_780 hEC_780 12259 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12260 ecItem_781 hEC_781 12260 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12261 ecItem_782 hEC_782 12261 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12262 ecItem_783 hEC_783 12262 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12263 ecItem_784 hEC_784 12263 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12264 ecItem_785 hEC_785 12264 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12265 ecItem_786 hEC_786 12265 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12266 ecItem_787 hEC_787 12266 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12267 ecItem_788 hEC_788 12267 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12268 ecItem_789 hEC_789 12268 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12269 ecItem_790 hEC_790 12269 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12270 ecItem_791 hEC_791 12270 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12271 ecItem_792 hEC_792 12271 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12272 ecItem_793 hEC_793 12272 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12273 ecItem_794 hEC_794 12273 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12274 ecItem_795 hEC_795 12274 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12275 ecItem_796 hEC_796 12275 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12276 ecItem_797 hEC_797 12276 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12277 ecItem_798 hEC_798 12277 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12278 ecItem_799 hEC_799 12278 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
