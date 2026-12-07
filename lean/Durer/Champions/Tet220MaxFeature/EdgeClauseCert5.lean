module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_250 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 2, ⟨48, 46, [8], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (169798784878251703886440691444598624848) (46943808061056730429626201739216269)⟩)]

private theorem hEC_250 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7407 ecItem_250 = true := by
  decide +kernel

@[expose] def ecItem_251 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 5, ⟨18, 20, [17], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (67958334419562679425976364796897071774) (1294356867250102807869422731536604)⟩)]

private theorem hEC_251 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7408 ecItem_251 = true := by
  decide +kernel

@[expose] def ecItem_252 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 5, ⟨34, 36, [33], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (67958334419562679425976364796897071774) (1294356867250102807869422731536604)⟩)]

private theorem hEC_252 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7409 ecItem_252 = true := by
  decide +kernel

@[expose] def ecItem_253 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 5, ⟨50, 52, [49], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (67958334419562679425976364796897071774) (1294356867250102807869422731536604)⟩)]

private theorem hEC_253 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7410 ecItem_253 = true := by
  decide +kernel

@[expose] def ecItem_254 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(130, 3, ⟨25, 30, [7], [4], [7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (38574742732791933951652456025977651901) (27694230962641596204172220447616409)⟩)]

private theorem hEC_254 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7411 ecItem_254 = true := by
  decide +kernel

@[expose] def ecItem_255 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(179, 3, ⟨41, 46, [8], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (38574742732791933951652456025977651901) (27694230962641596204172220447616409)⟩)]

private theorem hEC_255 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7412 ecItem_255 = true := by
  decide +kernel

@[expose] def ecItem_256 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(82, 3, ⟨9, 14, [6], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (38574742732791933951652456025977651901) (27694230962641596204172220447616409)⟩)]

private theorem hEC_256 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7413 ecItem_256 = true := by
  decide +kernel

@[expose] def ecItem_257 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨39, 40, [33], [4, 7], [33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (4293242232130416200021440148727297899) (0)⟩)]

private theorem hEC_257 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7414 ecItem_257 = true := by
  decide +kernel

@[expose] def ecItem_258 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(216, 3, ⟨55, 56, [49], [5, 8], [49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (4293242232130416200021440148727297899) (0)⟩)]

private theorem hEC_258 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7415 ecItem_258 = true := by
  decide +kernel

@[expose] def ecItem_259 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 3, ⟨23, 24, [17], [3, 6], [17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (4293242232130416200021440148727297899) (0)⟩)]

private theorem hEC_259 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7416 ecItem_259 = true := by
  decide +kernel

@[expose] def ecItem_260 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 3, ⟨50, 49, [53], [5, 8], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (21806360812605692083693055599136838) (0)⟩)]

private theorem hEC_260 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7417 ecItem_260 = true := by
  decide +kernel

@[expose] def ecItem_261 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(107, 3, ⟨18, 17, [21], [3, 6], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (21806360812605692083693055599136838) (0)⟩)]

private theorem hEC_261 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7418 ecItem_261 = true := by
  decide +kernel

@[expose] def ecItem_262 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 3, ⟨34, 33, [37], [4, 7], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (21806360812605692083693055599136838) (0)⟩)]

private theorem hEC_262 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7419 ecItem_262 = true := by
  decide +kernel

@[expose] def ecItem_263 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [6], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (801624569464957259961892385398550322) (514235204657296688388222794133870893)⟩)]

private theorem hEC_263 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7420 ecItem_263 = true := by
  decide +kernel

@[expose] def ecItem_264 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [7], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (801624569464957259961892385398550322) (514235204657296688388222794133870893)⟩)]

private theorem hEC_264 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7421 ecItem_264 = true := by
  decide +kernel

@[expose] def ecItem_265 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [8], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (801624569464957259961892385398550322) (514235204657296688388222794133870893)⟩)]

private theorem hEC_265 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7422 ecItem_265 = true := by
  decide +kernel

@[expose] def ecItem_266 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 8, ⟨6, 20, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_266 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7423 ecItem_266 = true := by
  decide +kernel

@[expose] def ecItem_267 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 7, ⟨7, 36, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_267 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7424 ecItem_267 = true := by
  decide +kernel

@[expose] def ecItem_268 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 7, ⟨8, 52, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_268 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7425 ecItem_268 = true := by
  decide +kernel

@[expose] def ecItem_269 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [50], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (651510342389453083245295972302085054) (0)⟩)]

private theorem hEC_269 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7426 ecItem_269 = true := by
  decide +kernel

@[expose] def ecItem_270 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [18], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (651510342389453083245295972302085054) (0)⟩)]

private theorem hEC_270 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7427 ecItem_270 = true := by
  decide +kernel

@[expose] def ecItem_271 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [34], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (651510342389453083245295972302085054) (0)⟩)]

private theorem hEC_271 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7428 ecItem_271 = true := by
  decide +kernel

@[expose] def ecItem_272 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 2, ⟨20, 21, [6], [3, 17], [6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (6424330745986247512421711483689036261) (0)⟩)]

private theorem hEC_272 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7429 ecItem_272 = true := by
  decide +kernel

@[expose] def ecItem_273 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(167, 2, ⟨36, 37, [7], [4, 33], [7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (6424330745986247512421711483689036261) (0)⟩)]

private theorem hEC_273 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7430 ecItem_273 = true := by
  decide +kernel

@[expose] def ecItem_274 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(212, 2, ⟨52, 53, [8], [5, 49], [8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (6424330745986247512421711483689036261) (0)⟩)]

private theorem hEC_274 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7431 ecItem_274 = true := by
  decide +kernel

@[expose] def ecItem_275 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(161, 3, ⟨35, 7, [37], [4, 34], [35, 36, 37], false, true, false, none, .direct (394658505414380974255740336335737) (0)⟩)]

private theorem hEC_275 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7432 ecItem_275 = true := by
  decide +kernel

@[expose] def ecItem_276 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(208, 3, ⟨51, 8, [53], [5, 50], [51, 52, 53], false, true, false, none, .direct (394658505414380974255740336335737) (0)⟩)]

private theorem hEC_276 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7433 ecItem_276 = true := by
  decide +kernel

@[expose] def ecItem_277 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(112, 3, ⟨19, 6, [21], [3, 18], [19, 20, 21], false, true, false, none, .direct (394658505414380974255740336335737) (0)⟩)]

private theorem hEC_277 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7434 ecItem_277 = true := by
  decide +kernel

@[expose] def ecItem_278 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(185, 5, ⟨42, 46, [41], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2993770395316288622153305731630445448) (0)⟩)]

private theorem hEC_278 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7435 ecItem_278 = true := by
  decide +kernel

@[expose] def ecItem_279 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 5, ⟨10, 14, [9], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2993770395316288622153305731630445448) (0)⟩)]

private theorem hEC_279 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7436 ecItem_279 = true := by
  decide +kernel

@[expose] def ecItem_280 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(136, 5, ⟨26, 30, [25], [4], [7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (2993770395316288622153305731630445448) (0)⟩)]

private theorem hEC_280 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7437 ecItem_280 = true := by
  decide +kernel

@[expose] def ecItem_281 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 6, ⟨50, 53, [56], [5, 8], [49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (1596592262078363296476746235874083) (0)⟩)]

private theorem hEC_281 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7438 ecItem_281 = true := by
  decide +kernel

@[expose] def ecItem_282 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 6, ⟨18, 21, [24], [3, 6], [17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (1596592262078363296476746235874083) (0)⟩)]

private theorem hEC_282 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7439 ecItem_282 = true := by
  decide +kernel

@[expose] def ecItem_283 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(158, 6, ⟨34, 37, [40], [4, 7], [33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (1596592262078363296476746235874083) (0)⟩)]

private theorem hEC_283 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7440 ecItem_283 = true := by
  decide +kernel

@[expose] def ecItem_284 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(214, 1, ⟨55, 49, [54], [5, 50], [54, 55, 56], false, true, false, none, .direct (2310810173865074797844434970080805955) (147547101541524314801759436732)⟩)]

private theorem hEC_284 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7441 ecItem_284 = true := by
  decide +kernel

@[expose] def ecItem_285 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 1, ⟨23, 17, [22], [3, 18], [22, 23, 24], false, true, false, none, .direct (2310810173865074797844434970080805955) (147547101541524314801759436732)⟩)]

private theorem hEC_285 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7442 ecItem_285 = true := by
  decide +kernel

@[expose] def ecItem_286 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 1, ⟨39, 33, [38], [4, 34], [38, 39, 40], false, true, false, none, .direct (2310810173865074797844434970080805955) (147547101541524314801759436732)⟩)]

private theorem hEC_286 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7443 ecItem_286 = true := by
  decide +kernel

@[expose] def ecItem_287 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [6], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (1234378178553479644660347966650809896) (649692147902438326009269441472616536)⟩)]

private theorem hEC_287 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7444 ecItem_287 = true := by
  decide +kernel

@[expose] def ecItem_288 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [7], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1234378178553479644660347966650809896) (649692147902438326009269441472616536)⟩)]

private theorem hEC_288 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7445 ecItem_288 = true := by
  decide +kernel

@[expose] def ecItem_289 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [8], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (1234378178553479644660347966650809896) (649692147902438326009269441472616536)⟩)]

private theorem hEC_289 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7446 ecItem_289 = true := by
  decide +kernel

@[expose] def ecItem_290 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [5], [4, 8], [3, 5, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 48651938023185714819512045253165056), (6, 4606292916567344161960812384268320768), (9, 4215634535826765435313253772509052928), (11, 3705670420360408667346554707159023616), (13, 3672412103181847490711887061991817216), (15, 3394859189806002501273569645914226688), (16, 3468651108790213737606756693144764416), (17, 4006729240501484171412650237735469056), (18, 3107723544178244756027020797997481984), (19, 3529584031390088990301535131599372288), (21, 3572952569385731285054930051141730304), (23, 3408309824090946672566418652027420672), (24, 3412225384221244380727731635504545792)]⟩, .direct (4375112486523383918812489835495495325) (1112584005047019116960869001094818058)⟩)]

private theorem hEC_290 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7447 ecItem_290 = true := by
  decide +kernel

@[expose] def ecItem_291 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 8, ⟨6, 20, [17], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (1371689697522902933523402694284726523) (1072425953765010817642598463237640)⟩)]

private theorem hEC_291 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7448 ecItem_291 = true := by
  decide +kernel

@[expose] def ecItem_292 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 7, ⟨7, 36, [33], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (1371689697522902933523402694284726523) (1072425953765010817642598463237640)⟩)]

private theorem hEC_292 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7449 ecItem_292 = true := by
  decide +kernel

@[expose] def ecItem_293 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 7, ⟨8, 52, [49], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (1371689697522902933523402694284726523) (1072425953765010817642598463237640)⟩)]

private theorem hEC_293 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7450 ecItem_293 = true := by
  decide +kernel

@[expose] def ecItem_294 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 0, ⟨48, 5, [42], [8, 41], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (9292882609947904946092497953412182226) (38411897998226383134558899823426)⟩)]

private theorem hEC_294 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7451 ecItem_294 = true := by
  decide +kernel

@[expose] def ecItem_295 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 0, ⟨16, 3, [10], [6, 9], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (9292882609947904946092497953412182226) (38411897998226383134558899823426)⟩)]

private theorem hEC_295 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7452 ecItem_295 = true := by
  decide +kernel

@[expose] def ecItem_296 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(117, 0, ⟨21, 3, [18], [6, 17], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (15583007536375409814258464237590443421) (85625771438959447049745296797960)⟩)]

private theorem hEC_296 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7453 ecItem_296 = true := by
  decide +kernel

@[expose] def ecItem_297 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [49], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_297 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7454 ecItem_297 = true := by
  decide +kernel

@[expose] def ecItem_298 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [33], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_298 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7455 ecItem_298 = true := by
  decide +kernel

@[expose] def ecItem_299 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 10, ⟨7, 1, [34], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (25644340405170698889590509535654425) (0)⟩)]

private theorem hEC_299 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7456 ecItem_299 = true := by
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
    ∀ j, 7407 ≤ j → j < 7457 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7407 + (j - 7407) := by omega
  have hlt : j - 7407 < 50 := by omega
  rw [hsub]
  exact match j - 7407, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7407 ecItem_250 hEC_250 7407 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7408 ecItem_251 hEC_251 7408 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7409 ecItem_252 hEC_252 7409 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7410 ecItem_253 hEC_253 7410 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7411 ecItem_254 hEC_254 7411 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7412 ecItem_255 hEC_255 7412 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7413 ecItem_256 hEC_256 7413 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7414 ecItem_257 hEC_257 7414 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7415 ecItem_258 hEC_258 7415 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7416 ecItem_259 hEC_259 7416 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7417 ecItem_260 hEC_260 7417 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7418 ecItem_261 hEC_261 7418 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7419 ecItem_262 hEC_262 7419 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7420 ecItem_263 hEC_263 7420 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7421 ecItem_264 hEC_264 7421 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7422 ecItem_265 hEC_265 7422 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7423 ecItem_266 hEC_266 7423 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7424 ecItem_267 hEC_267 7424 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7425 ecItem_268 hEC_268 7425 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7426 ecItem_269 hEC_269 7426 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7427 ecItem_270 hEC_270 7427 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7428 ecItem_271 hEC_271 7428 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7429 ecItem_272 hEC_272 7429 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7430 ecItem_273 hEC_273 7430 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7431 ecItem_274 hEC_274 7431 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7432 ecItem_275 hEC_275 7432 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7433 ecItem_276 hEC_276 7433 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7434 ecItem_277 hEC_277 7434 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7435 ecItem_278 hEC_278 7435 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7436 ecItem_279 hEC_279 7436 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7437 ecItem_280 hEC_280 7437 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7438 ecItem_281 hEC_281 7438 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7439 ecItem_282 hEC_282 7439 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7440 ecItem_283 hEC_283 7440 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7441 ecItem_284 hEC_284 7441 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7442 ecItem_285 hEC_285 7442 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7443 ecItem_286 hEC_286 7443 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7444 ecItem_287 hEC_287 7444 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7445 ecItem_288 hEC_288 7445 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7446 ecItem_289 hEC_289 7446 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7447 ecItem_290 hEC_290 7447 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7448 ecItem_291 hEC_291 7448 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7449 ecItem_292 hEC_292 7449 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7450 ecItem_293 hEC_293 7450 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7451 ecItem_294 hEC_294 7451 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7452 ecItem_295 hEC_295 7452 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7453 ecItem_296 hEC_296 7453 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7454 ecItem_297 hEC_297 7454 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7455 ecItem_298 hEC_298 7455 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7456 ecItem_299 hEC_299 7456 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
