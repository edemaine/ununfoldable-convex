module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_250 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 0, ⟨13, 3, [11], [6, 10, 12], [11, 13], false, true, false, none, .direct (309822677769072935719109857802885649) (7176869807176778059574948618430)⟩)]

private theorem hEC_250 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11729 ecItem_250 = true := by
  decide +kernel

@[expose] def ecItem_251 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 0, ⟨29, 4, [27], [7, 26, 28], [27, 29], false, true, false, none, .direct (309822677769072935719109857802885649) (7176869807176778059574948618430)⟩)]

private theorem hEC_251 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11730 ecItem_251 = true := by
  decide +kernel

@[expose] def ecItem_252 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [51], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_252 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11731 ecItem_252 = true := by
  decide +kernel

@[expose] def ecItem_253 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [19], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_253 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11732 ecItem_253 = true := by
  decide +kernel

@[expose] def ecItem_254 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [35], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_254 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11733 ecItem_254 = true := by
  decide +kernel

@[expose] def ecItem_255 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨26, 29, [25], [4], [7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 28, 30, 32], [(7, 17468111293493059441383832551424000), (25, 165683712234240555522020625463902208), (28, 127121164397324608042667300922327040), (30, 151375133552042433523194473033498624), (32, 165954350262701989038841636608540672)]⟩, .direct (15788886991858865864295380301546432276) (0)⟩)]

private theorem hEC_255 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11734 ecItem_255 = true := by
  decide +kernel

@[expose] def ecItem_256 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 1, ⟨42, 45, [41], [5], [8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 44, 46, 48], [(8, 17468111293493059441383832551424000), (41, 165683712234240555522020625463902208), (44, 127121164397324608042667300922327040), (46, 151375133552042433523194473033498624), (48, 165954350262701989038841636608540672)]⟩, .direct (15788886991858865864295380301546432276) (0)⟩)]

private theorem hEC_256 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11735 ecItem_256 = true := by
  decide +kernel

@[expose] def ecItem_257 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 1, ⟨10, 13, [9], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 12, 14, 16], [(6, 17468111293493059441383832551424000), (9, 165683712234240555522020625463902208), (12, 127121164397324608042667300922327040), (14, 151375133552042433523194473033498624), (16, 165954350262701989038841636608540672)]⟩, .direct (15788886991858865864295380301546432276) (0)⟩)]

private theorem hEC_257 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11736 ecItem_257 = true := by
  decide +kernel

@[expose] def ecItem_258 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(92, 1, ⟨11, 6, [9], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (103642258206323999331841731497512308797) (15144589098571622563875129952120027)⟩)]

private theorem hEC_258 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11737 ecItem_258 = true := by
  decide +kernel

@[expose] def ecItem_259 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(160, 1, ⟨30, 31, [25], [4, 7], [25, 26, 27, 28, 29, 30, 32], false, true, false, none, .direct (48020781977336508279561191559012690312) (2828254914384763830247947437269629)⟩)]

private theorem hEC_259 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11738 ecItem_259 = true := by
  decide +kernel

@[expose] def ecItem_260 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(218, 1, ⟨46, 47, [41], [5, 8], [41, 42, 43, 44, 45, 46, 48], false, true, false, none, .direct (48020781977336508279561191559012690312) (2828254914384763830247947437269629)⟩)]

private theorem hEC_260 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11739 ecItem_260 = true := by
  decide +kernel

@[expose] def ecItem_261 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 1, ⟨14, 15, [9], [3, 6], [9, 10, 11, 12, 13, 14, 16], false, true, false, none, .direct (48020781977336508279561191559012690312) (2828254914384763830247947437269629)⟩)]

private theorem hEC_261 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11740 ecItem_261 = true := by
  decide +kernel

@[expose] def ecItem_262 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(164, 1, ⟨31, 32, [25], [4, 7], [25, 26, 27, 28, 29, 30, 31], false, true, false, none, .direct (25525796867078007429894638933133844125) (0)⟩)]

private theorem hEC_262 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11741 ecItem_262 = true := by
  decide +kernel

@[expose] def ecItem_263 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(222, 1, ⟨47, 48, [41], [5, 8], [41, 42, 43, 44, 45, 46, 47], false, true, false, none, .direct (25525796867078007429894638933133844125) (0)⟩)]

private theorem hEC_263 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11742 ecItem_263 = true := by
  decide +kernel

@[expose] def ecItem_264 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(107, 1, ⟨15, 16, [9], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (25525796867078007429894638933133844125) (0)⟩)]

private theorem hEC_264 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11743 ecItem_264 = true := by
  decide +kernel

@[expose] def ecItem_265 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 4, ⟨41, 42, [46], [5, 8], [41, 46, 47, 48], false, true, false, none, .direct (1319379067266200020345999592895487069) (12419327519309321327130681265391618)⟩)]

private theorem hEC_265 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11744 ecItem_265 = true := by
  decide +kernel

@[expose] def ecItem_266 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 4, ⟨9, 10, [14], [3, 6], [9, 14, 15, 16], false, true, false, none, .direct (1319379067266200020345999592895487069) (12419327519309321327130681265391618)⟩)]

private theorem hEC_266 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11745 ecItem_266 = true := by
  decide +kernel

@[expose] def ecItem_267 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(140, 4, ⟨25, 26, [30], [4, 7], [25, 30, 31, 32], false, true, false, none, .direct (1319379067266200020345999592895487069) (12419327519309321327130681265391618)⟩)]

private theorem hEC_267 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11746 ecItem_267 = true := by
  decide +kernel

@[expose] def ecItem_268 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(217, 0, ⟨46, 41, [48], [5, 42], [46, 47, 48], false, true, false, none, .direct (6411699721900052347277701622182228) (0)⟩)]

private theorem hEC_268 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11747 ecItem_268 = true := by
  decide +kernel

@[expose] def ecItem_269 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 0, ⟨14, 9, [16], [3, 10], [14, 15, 16], false, true, false, none, .direct (6411699721900052347277701622182228) (0)⟩)]

private theorem hEC_269 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11748 ecItem_269 = true := by
  decide +kernel

@[expose] def ecItem_270 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(159, 0, ⟨30, 25, [32], [4, 26], [30, 31, 32], false, true, false, none, .direct (6411699721900052347277701622182228) (0)⟩)]

private theorem hEC_270 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11749 ecItem_270 = true := by
  decide +kernel

@[expose] def ecItem_271 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [12], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_271 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11750 ecItem_271 = true := by
  decide +kernel

@[expose] def ecItem_272 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [28], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_272 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11751 ecItem_272 = true := by
  decide +kernel

@[expose] def ecItem_273 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [44], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_273 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11752 ecItem_273 = true := by
  decide +kernel

@[expose] def ecItem_274 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_274 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11753 ecItem_274 = true := by
  decide +kernel

@[expose] def ecItem_275 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_275 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11754 ecItem_275 = true := by
  decide +kernel

@[expose] def ecItem_276 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_276 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11755 ecItem_276 = true := by
  decide +kernel

@[expose] def ecItem_277 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 21715004399891715102892475660894208), (41, 183112825778184358000951588477206528), (42, 190364493856334936539091235703357440), (43, 130227078421607567115695879895384064), (45, 130966148832126960576797640247738368), (47, 193703849229438660739739239946649600), (49, 246110163842063124183058422666625024), (50, 310839241871231751976237421152960512), (51, 196595427580390687691897782971400192), (53, 198773676403363466737460514658451456), (55, 312931241167191809383197608083718144), (56, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_277 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11756 ecItem_277 = true := by
  decide +kernel

@[expose] def ecItem_278 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 21715004399891715102892475660894208), (9, 183112825778184358000951588477206528), (10, 190364493856334936539091235703357440), (11, 130227078421607567115695879895384064), (13, 130966148832126960576797640247738368), (15, 193703849229438660739739239946649600), (17, 246110163842063124183058422666625024), (18, 310839241871231751976237421152960512), (19, 196595427580390687691897782971400192), (21, 198773676403363466737460514658451456), (23, 312931241167191809383197608083718144), (24, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_278 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11757 ecItem_278 = true := by
  decide +kernel

@[expose] def ecItem_279 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 21715004399891715102892475660894208), (25, 183112825778184358000951588477206528), (26, 190364493856334936539091235703357440), (27, 130227078421607567115695879895384064), (29, 130966148832126960576797640247738368), (31, 193703849229438660739739239946649600), (33, 246110163842063124183058422666625024), (34, 310839241871231751976237421152960512), (35, 196595427580390687691897782971400192), (37, 198773676403363466737460514658451456), (39, 312931241167191809383197608083718144), (40, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_279 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11758 ecItem_279 = true := by
  decide +kernel

@[expose] def ecItem_280 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(90, 5, ⟨10, 14, [13], [3, 6, 9], [10, 11, 12, 13, 15, 16], false, true, false, none, .direct (36533558423626432208614608115906746) (0)⟩)]

private theorem hEC_280 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11759 ecItem_280 = true := by
  decide +kernel

@[expose] def ecItem_281 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 5, ⟨26, 30, [29], [4, 7, 25], [26, 27, 28, 29, 31, 32], false, true, false, none, .direct (36533558423626432208614608115906746) (0)⟩)]

private theorem hEC_281 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11760 ecItem_281 = true := by
  decide +kernel

@[expose] def ecItem_282 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(206, 5, ⟨42, 46, [45], [5, 8, 41], [42, 43, 44, 45, 47, 48], false, true, false, none, .direct (36533558423626432208614608115906746) (0)⟩)]

private theorem hEC_282 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11761 ecItem_282 = true := by
  decide +kernel

@[expose] def ecItem_283 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(132, 2, ⟨23, 22, [17], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (63615112190047735632120386370496223673) (0)⟩)]

private theorem hEC_283 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11762 ecItem_283 = true := by
  decide +kernel

@[expose] def ecItem_284 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(191, 2, ⟨39, 38, [33], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (63615112190047735632120386370496223673) (0)⟩)]

private theorem hEC_284 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11763 ecItem_284 = true := by
  decide +kernel

@[expose] def ecItem_285 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(247, 2, ⟨55, 54, [49], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (63615112190047735632120386370496223673) (0)⟩)]

private theorem hEC_285 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11764 ecItem_285 = true := by
  decide +kernel

@[expose] def ecItem_286 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(154, 3, ⟨28, 27, [7], [4, 25], [7, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (45290956394115075965419842684714332966) (0)⟩)]

private theorem hEC_286 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11765 ecItem_286 = true := by
  decide +kernel

@[expose] def ecItem_287 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(212, 3, ⟨44, 43, [8], [5, 41], [8, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (45290956394115075965419842684714332966) (0)⟩)]

private theorem hEC_287 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11766 ecItem_287 = true := by
  decide +kernel

@[expose] def ecItem_288 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(96, 3, ⟨12, 11, [6], [3, 9], [6, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (45290956394115075965419842684714332966) (0)⟩)]

private theorem hEC_288 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11767 ecItem_288 = true := by
  decide +kernel

@[expose] def ecItem_289 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 3, ⟨32, 31, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 26, 30], [(4, 1365529888702752593512707042891005952), (26, 5867944486053403454638614061189693440), (30, 6132753685664936311282472684938592256)]⟩, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_289 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11768 ecItem_289 = true := by
  decide +kernel

@[expose] def ecItem_290 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(226, 3, ⟨48, 47, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 42, 46], [(5, 1365529888702752593512707042891005952), (42, 5867944486053403454638614061189693440), (46, 6132753685664936311282472684938592256)]⟩, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_290 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11769 ecItem_290 = true := by
  decide +kernel

@[expose] def ecItem_291 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(111, 3, ⟨16, 15, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 10, 14], [(3, 1365529721151678328875271395135717376), (10, 5867944314907366609300288868473372672), (14, 6132752877614900927579030960665001984)]⟩, .direct (333476719582519694194107115283132847227) (0)⟩)]

private theorem hEC_291 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11770 ecItem_291 = true := by
  decide +kernel

@[expose] def ecItem_292 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 5, ⟨34, 36, [38], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (571814631605331759196968628594153462) (0)⟩)]

private theorem hEC_292 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11771 ecItem_292 = true := by
  decide +kernel

@[expose] def ecItem_293 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(231, 5, ⟨50, 52, [54], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (571814631605331759196968628594153462) (0)⟩)]

private theorem hEC_293 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11772 ecItem_293 = true := by
  decide +kernel

@[expose] def ecItem_294 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 5, ⟨18, 20, [22], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (571814631605331759196968628594153462) (0)⟩)]

private theorem hEC_294 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11773 ecItem_294 = true := by
  decide +kernel

@[expose] def ecItem_295 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(185, 0, ⟨37, 4, [34], [7, 33], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (10314019822170072789326845099114835787) (7045028752545025575846260748961288)⟩)]

private theorem hEC_295 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11774 ecItem_295 = true := by
  decide +kernel

@[expose] def ecItem_296 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(241, 0, ⟨53, 5, [50], [8, 49], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (10314019822170072789326845099114835787) (7045028752545025575846260748961288)⟩)]

private theorem hEC_296 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11775 ecItem_296 = true := by
  decide +kernel

@[expose] def ecItem_297 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(126, 0, ⟨21, 3, [18], [6, 17], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (10314019822170072789326845099114835787) (7045028752545025575846260748961288)⟩)]

private theorem hEC_297 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11776 ecItem_297 = true := by
  decide +kernel

@[expose] def ecItem_298 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(224, 1, ⟨48, 42, [5], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 46, 47], [(5, 1299381283722000868014007746578874368), (46, 6085374640702286832665125654613721088), (47, 6116656899016337881146848960936148992)]⟩, .direct (74042449513910257215758642132098074380) (3034939923944573178019166412935809285)⟩)]

private theorem hEC_298 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11777 ecItem_298 = true := by
  decide +kernel

@[expose] def ecItem_299 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 1, ⟨16, 10, [3], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 14, 15], [(3, 1299381610614434211425788117267775488), (14, 6085374224979337517115640859221557248), (15, 6116656483293104043016771269419859968)]⟩, .direct (74042452996175404205203317849259403657) (3034939701055401347854566226489092775)⟩)]

private theorem hEC_299 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11778 ecItem_299 = true := by
  decide +kernel

theorem hEdgeClauseChunk_5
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
    ∀ j, 11729 ≤ j → j < 11779 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11729 + (j - 11729) := by omega
  have hlt : j - 11729 < 50 := by omega
  rw [hsub]
  exact match j - 11729, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11729 ecItem_250 hEC_250 11729 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11730 ecItem_251 hEC_251 11730 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11731 ecItem_252 hEC_252 11731 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11732 ecItem_253 hEC_253 11732 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11733 ecItem_254 hEC_254 11733 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11734 ecItem_255 hEC_255 11734 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11735 ecItem_256 hEC_256 11735 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11736 ecItem_257 hEC_257 11736 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11737 ecItem_258 hEC_258 11737 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11738 ecItem_259 hEC_259 11738 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11739 ecItem_260 hEC_260 11739 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11740 ecItem_261 hEC_261 11740 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11741 ecItem_262 hEC_262 11741 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11742 ecItem_263 hEC_263 11742 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11743 ecItem_264 hEC_264 11743 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11744 ecItem_265 hEC_265 11744 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11745 ecItem_266 hEC_266 11745 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11746 ecItem_267 hEC_267 11746 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11747 ecItem_268 hEC_268 11747 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11748 ecItem_269 hEC_269 11748 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11749 ecItem_270 hEC_270 11749 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11750 ecItem_271 hEC_271 11750 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11751 ecItem_272 hEC_272 11751 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11752 ecItem_273 hEC_273 11752 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11753 ecItem_274 hEC_274 11753 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11754 ecItem_275 hEC_275 11754 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11755 ecItem_276 hEC_276 11755 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11756 ecItem_277 hEC_277 11756 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11757 ecItem_278 hEC_278 11757 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11758 ecItem_279 hEC_279 11758 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11759 ecItem_280 hEC_280 11759 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11760 ecItem_281 hEC_281 11760 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11761 ecItem_282 hEC_282 11761 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11762 ecItem_283 hEC_283 11762 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11763 ecItem_284 hEC_284 11763 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11764 ecItem_285 hEC_285 11764 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11765 ecItem_286 hEC_286 11765 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11766 ecItem_287 hEC_287 11766 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11767 ecItem_288 hEC_288 11767 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11768 ecItem_289 hEC_289 11768 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11769 ecItem_290 hEC_290 11769 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11770 ecItem_291 hEC_291 11770 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11771 ecItem_292 hEC_292 11771 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11772 ecItem_293 hEC_293 11772 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11773 ecItem_294 hEC_294 11773 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11774 ecItem_295 hEC_295 11774 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11775 ecItem_296 hEC_296 11775 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11776 ecItem_297 hEC_297 11776 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11777 ecItem_298 hEC_298 11777 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11778 ecItem_299 hEC_299 11778 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
