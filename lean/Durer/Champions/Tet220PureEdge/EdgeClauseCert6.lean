module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_300 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(166, 1, ⟨32, 26, [4], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 30, 31], [(4, 1299381283722000868014007746578874368), (30, 6085374640702286832665125654613721088), (31, 6116656899016337881146848960936148992)]⟩, .direct (74042449513910257215758642132098074380) (3034939923944573178019166412935809285)⟩)]

private theorem hEC_300 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11779 ecItem_300 = true := by
  decide +kernel

@[expose] def ecItem_301 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [14], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_301 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11780 ecItem_301 = true := by
  decide +kernel

@[expose] def ecItem_302 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [30], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_302 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11781 ecItem_302 = true := by
  decide +kernel

@[expose] def ecItem_303 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [46], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_303 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11782 ecItem_303 = true := by
  decide +kernel

@[expose] def ecItem_304 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [34], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 9112951892975587904525745224941568), (26, 174849260499213968319468970908319744), (27, 115966543971395888981272997459394560), (29, 117273903907434636332361580476891136), (31, 183133408664640968897097850266058752), (33, 218888633195926412541393435409514496), (34, 283279206765830726497636235203313664), (35, 176897228987654427022179092811218944), (37, 178523692468345281761006709670674432), (39, 285240242459175812764106176491159552), (40, 275000956783030108267987291128987648)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_304 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11783 ecItem_304 = true := by
  decide +kernel

@[expose] def ecItem_305 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [50], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 9112951892975587904525745224941568), (42, 174849260499213968319468970908319744), (43, 115966543971395888981272997459394560), (45, 117273903907434636332361580476891136), (47, 183133408664640968897097850266058752), (49, 218888633195926412541393435409514496), (50, 283279206765830726497636235203313664), (51, 176897228987654427022179092811218944), (53, 178523692468345281761006709670674432), (55, 285240242459175812764106176491159552), (56, 275000956783030108267987291128987648)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_305 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11784 ecItem_305 = true := by
  decide +kernel

@[expose] def ecItem_306 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [18], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 9112951892975587904525745224941568), (10, 174849260499213968319468970908319744), (11, 115966543971395888981272997459394560), (13, 117273903907434636332361580476891136), (15, 183133408664640968897097850266058752), (17, 218888633195926412541393435409514496), (18, 283279206765830726497636235203313664), (19, 176897228987654427022179092811218944), (21, 178523692468345281761006709670674432), (23, 285240242459175812764106176491159552), (24, 275000956783030108267987291128987648)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_306 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11785 ecItem_306 = true := by
  decide +kernel

@[expose] def ecItem_307 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_307 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11786 ecItem_307 = true := by
  decide +kernel

@[expose] def ecItem_308 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_308 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11787 ecItem_308 = true := by
  decide +kernel

@[expose] def ecItem_309 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_309 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11788 ecItem_309 = true := by
  decide +kernel

@[expose] def ecItem_310 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 3, ⟨6, 10, [3], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 9, 11, 12, 17, 18, 19, 20], [(3, 104009003671513164558374377361506304), (9, 6713156924013733692468104918764355584), (11, 5851572177296466144699736823626203136), (12, 5890173097347176725787387349990113280), (17, 5606658075596761822696366663297662976), (18, 4819426706960696481981079232440172544), (19, 5394618122846466776475963990365700096), (20, 5416979445111009702414960203694866432)]⟩, .direct (216617473348381137015278103210465407943) (24685001853163131235432147670983255152)⟩)]

private theorem hEC_310 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11789 ecItem_310 = true := by
  decide +kernel

@[expose] def ecItem_311 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 2, ⟨7, 26, [4], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 25, 27, 28, 33, 34, 35, 36], [(4, 104009003671513164558374377361506304), (25, 6713156924013733692468104918764355584), (27, 5851572177296466144699736823626203136), (28, 5890173097347176725787387349990113280), (33, 5606658075596761822696366663297662976), (34, 4819426706960696481981079232440172544), (35, 5394618122846466776475963990365700096), (36, 5416979445111009702414960203694866432)]⟩, .direct (216617473348381137015278103210465407943) (24685001853163131235432147670983255152)⟩)]

private theorem hEC_311 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11790 ecItem_311 = true := by
  decide +kernel

@[expose] def ecItem_312 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 2, ⟨8, 42, [5], [3, 4], [5, 8, 41, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 41, 43, 44, 49, 50, 51, 52], [(5, 104009003671513164558374377361506304), (41, 6713156924013733692468104918764355584), (43, 5851572177296466144699736823626203136), (44, 5890173097347176725787387349990113280), (49, 5606658075596761822696366663297662976), (50, 4819426706960696481981079232440172544), (51, 5394618122846466776475963990365700096), (52, 5416979445111009702414960203694866432)]⟩, .direct (216617473348381137015278103210465407943) (24685001853163131235432147670983255152)⟩)]

private theorem hEC_312 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11791 ecItem_312 = true := by
  decide +kernel

@[expose] def ecItem_313 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(131, 1, ⟨23, 17, [24], [3, 18], [22, 23, 24], false, true, false, none, .direct (4207331108257855352750864955544230) (0)⟩)]

private theorem hEC_313 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11792 ecItem_313 = true := by
  decide +kernel

@[expose] def ecItem_314 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(190, 1, ⟨39, 33, [40], [4, 34], [38, 39, 40], false, true, false, none, .direct (4207331108257855352750864955544230) (0)⟩)]

private theorem hEC_314 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11793 ecItem_314 = true := by
  decide +kernel

@[expose] def ecItem_315 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(246, 1, ⟨55, 49, [56], [5, 50], [54, 55, 56], false, true, false, none, .direct (4207331108257855352750864955544230) (0)⟩)]

private theorem hEC_315 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11794 ecItem_315 = true := by
  decide +kernel

@[expose] def ecItem_316 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(175, 6, ⟨34, 37, [38], [4, 7], [33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (417138313312646006259544648927592905) (0)⟩)]

private theorem hEC_316 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11795 ecItem_316 = true := by
  decide +kernel

@[expose] def ecItem_317 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(232, 6, ⟨50, 53, [54], [5, 8], [49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (417138313312646006259544648927592905) (0)⟩)]

private theorem hEC_317 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11796 ecItem_317 = true := by
  decide +kernel

@[expose] def ecItem_318 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(117, 6, ⟨18, 21, [22], [3, 6], [17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (417138313312646006259544648927592905) (0)⟩)]

private theorem hEC_318 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11797 ecItem_318 = true := by
  decide +kernel

@[expose] def ecItem_319 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(178, 0, ⟨35, 4, [34], [7, 33], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (9564400010266769466186494559625729333) (6862607055589418805796428048778022)⟩)]

private theorem hEC_319 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11798 ecItem_319 = true := by
  decide +kernel

@[expose] def ecItem_320 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(188, 2, ⟨37, 36, [34], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (80777714481400022793150151071866471500) (0)⟩)]

private theorem hEC_320 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11799 ecItem_320 = true := by
  decide +kernel

@[expose] def ecItem_321 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 2, ⟨21, 20, [18], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (80777714481400022793150151071866471500) (0)⟩)]

private theorem hEC_321 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11800 ecItem_321 = true := by
  decide +kernel

@[expose] def ecItem_322 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(200, 3, ⟨41, 46, [8], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (55142691876875391391303668988798003692) (1174540218649653022628499247891762397)⟩)]

private theorem hEC_322 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11801 ecItem_322 = true := by
  decide +kernel

@[expose] def ecItem_323 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(84, 3, ⟨9, 14, [6], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (55142691876875391391303668988798003692) (1174540218649653022628499247891762397)⟩)]

private theorem hEC_323 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11802 ecItem_323 = true := by
  decide +kernel

@[expose] def ecItem_324 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(141, 3, ⟨25, 30, [7], [4], [7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (55142691876875391391303668988798003692) (1174540218649653022628499247891762397)⟩)]

private theorem hEC_324 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11803 ecItem_324 = true := by
  decide +kernel

@[expose] def ecItem_325 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(202, 3, ⟨42, 8, [48], [5, 41], [42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (15452971064535483840319744564152553) (0)⟩)]

private theorem hEC_325 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11804 ecItem_325 = true := by
  decide +kernel

@[expose] def ecItem_326 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(86, 3, ⟨10, 6, [16], [3, 9], [10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (15452971064535483840319744564152553) (0)⟩)]

private theorem hEC_326 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11805 ecItem_326 = true := by
  decide +kernel

@[expose] def ecItem_327 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(143, 3, ⟨26, 7, [32], [4, 25], [26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (15452971064535483840319744564152553) (0)⟩)]

private theorem hEC_327 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11806 ecItem_327 = true := by
  decide +kernel

@[expose] def ecItem_328 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(242, 1, ⟨53, 50, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 51, 52], [(5, 1376609956884174035794059524638244864), (51, 5821840083215593138948730623151308800), (52, 5831217001018450985307471447939088384)]⟩, .direct (76243464347997289539952623308301665631) (3775842544418624404884743967465452539)⟩)]

private theorem hEC_328 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11807 ecItem_328 = true := by
  decide +kernel

@[expose] def ecItem_329 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(127, 1, ⟨21, 18, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[3, 19, 20], [(3, 1376610009339721537254515093392064512), (19, 5821840136798432091226068527213445120), (20, 5831217054601304104684257960936865792)]⟩, .direct (76243467206877421722665564068598527563) (3775842355293419455525361433090920091)⟩)]

private theorem hEC_329 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11808 ecItem_329 = true := by
  decide +kernel

@[expose] def ecItem_330 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(186, 1, ⟨37, 34, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 35, 36], [(4, 1376609956884174035794059524638244864), (35, 5821840083215593138948730623151308800), (36, 5831217001018450985307471447939088384)]⟩, .direct (76243464347997289539952623308301665631) (3775842544418624404884743967465452539)⟩)]

private theorem hEC_330 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11809 ecItem_330 = true := by
  decide +kernel

@[expose] def ecItem_331 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [22], [4, 6, 9, 10], [3, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(11, 4647723506706402705355744475086848), (13, 4874666235777570507600468230799360), (15, 7085511395078122293670556255387648), (16, 6720444050702420207736835306160128), (17, 1953977503967779021266181421006848), (18, 3787184590597918912728400736026624), (19, 4023091801817756796375839130255360), (21, 3689442495013004534596769587134464), (23, 3244405796817953593737497630736384), (24, 3185013460166371044417910656204800)]⟩, .direct (1455733573168703744180968730822664) (0)⟩)]

private theorem hEC_331 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11810 ecItem_331 = true := by
  decide +kernel

@[expose] def ecItem_332 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [38], [5, 7, 25, 26], [4, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(27, 4647723506706402705355744475086848), (29, 4874666235777570507600468230799360), (31, 7085511395078122293670556255387648), (32, 6720444050702420207736835306160128), (33, 1953977503967779021266181421006848), (34, 3787184590597918912728400736026624), (35, 4023091801817756796375839130255360), (37, 3689442495013004534596769587134464), (39, 3244405796817953593737497630736384), (40, 3185013460166371044417910656204800)]⟩, .direct (1455733573168703744180968730822664) (0)⟩)]

private theorem hEC_332 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11811 ecItem_332 = true := by
  decide +kernel

@[expose] def ecItem_333 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [54], [3, 8, 41, 42], [5, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(43, 4647723506706402705355744475086848), (45, 4874666235777570507600468230799360), (47, 7085511395078122293670556255387648), (48, 6720444050702420207736835306160128), (49, 1953977503967779021266181421006848), (50, 3787184590597918912728400736026624), (51, 4023091801817756796375839130255360), (53, 3689442495013004534596769587134464), (55, 3244405796817953593737497630736384), (56, 3185013460166371044417910656204800)]⟩, .direct (1455733573168703744180968730822664) (0)⟩)]

private theorem hEC_333 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11812 ecItem_333 = true := by
  decide +kernel

@[expose] def ecItem_334 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 8, ⟨8, 50, [51], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 44, 49, 51, 52], [(42, 4730483081630555882036294076858368), (43, 4663859984899218867956203814649856), (44, 4960702671281346116229963492360192), (49, 3677972065213727388827982353137664), (51, 4153604323982640419939962591379456), (52, 3995442190333143859236623521677312)]⟩, .direct (78839996573442533442416877250856348) (0)⟩)]

private theorem hEC_334 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11813 ecItem_334 = true := by
  decide +kernel

@[expose] def ecItem_335 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(82, 5, ⟨9, 6, [15], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (658095307634930007792677847517392725) (0)⟩)]

private theorem hEC_335 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11814 ecItem_335 = true := by
  decide +kernel

@[expose] def ecItem_336 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 5, ⟨25, 7, [31], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (658095307634930007792677847517392725) (0)⟩)]

private theorem hEC_336 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11815 ecItem_336 = true := by
  decide +kernel

@[expose] def ecItem_337 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 5, ⟨41, 8, [47], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (658095307634930007792677847517392725) (0)⟩)]

private theorem hEC_337 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11816 ecItem_337 = true := by
  decide +kernel

@[expose] def ecItem_338 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 1, ⟨10, 13, [12], [3, 6], [9, 10, 11, 12, 14, 15, 16], false, true, false, none, .direct (1226630572493551916591720296529856599) (0)⟩)]

private theorem hEC_338 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11817 ecItem_338 = true := by
  decide +kernel

@[expose] def ecItem_339 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨26, 29, [28], [4, 7], [25, 26, 27, 28, 30, 31, 32], false, true, false, none, .direct (1226630572493551916591720296529856599) (0)⟩)]

private theorem hEC_339 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11818 ecItem_339 = true := by
  decide +kernel

@[expose] def ecItem_340 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 1, ⟨42, 45, [44], [5, 8], [41, 42, 43, 44, 46, 47, 48], false, true, false, none, .direct (1226630572493551916591720296529856599) (0)⟩)]

private theorem hEC_340 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11819 ecItem_340 = true := by
  decide +kernel

@[expose] def ecItem_341 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(113, 4, ⟨17, 23, [22], [3, 6], [17, 18, 19, 20, 21, 22, 24], false, true, false, none, .direct (2279931171252759082487126276543861359) (0)⟩)]

private theorem hEC_341 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11820 ecItem_341 = true := by
  decide +kernel

@[expose] def ecItem_342 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨33, 39, [38], [4, 7], [33, 34, 35, 36, 37, 38, 40], false, true, false, none, .direct (2279931171252759082487126276543861359) (0)⟩)]

private theorem hEC_342 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11821 ecItem_342 = true := by
  decide +kernel

@[expose] def ecItem_343 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(228, 4, ⟨49, 55, [54], [5, 8], [49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (2279931171252759082487126276543861359) (0)⟩)]

private theorem hEC_343 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11822 ecItem_343 = true := by
  decide +kernel

@[expose] def ecItem_344 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(234, 1, ⟨50, 56, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (174280152650763473711490309513605570819) (56868094352173665712511778561265166)⟩)]

private theorem hEC_344 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11823 ecItem_344 = true := by
  decide +kernel

@[expose] def ecItem_345 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 1, ⟨18, 24, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (174280152650763473711490309513605570819) (56868094352173665712511778561265166)⟩)]

private theorem hEC_345 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11824 ecItem_345 = true := by
  decide +kernel

@[expose] def ecItem_346 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(177, 1, ⟨34, 40, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (174280152650763473711490309513605570819) (56868094352173665712511778561265166)⟩)]

private theorem hEC_346 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11825 ecItem_346 = true := by
  decide +kernel

@[expose] def ecItem_347 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(130, 0, ⟨22, 17, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (169668667669108417727477796236797246350) (1431360016495090907977117673606473035)⟩)]

private theorem hEC_347 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11826 ecItem_347 = true := by
  decide +kernel

@[expose] def ecItem_348 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(247, 2, ⟨55, 54, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (135189550638507715038982616001656886085) (1041620648227540052657471301956193450)⟩)]

private theorem hEC_348 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11827 ecItem_348 = true := by
  decide +kernel

@[expose] def ecItem_349 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(132, 2, ⟨23, 22, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (135189561736483120667033149654391188753) (1041624408459031456091744444323045979)⟩)]

private theorem hEC_349 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11828 ecItem_349 = true := by
  decide +kernel

theorem hEdgeClauseChunk_6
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
    ∀ j, 11779 ≤ j → j < 11829 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11779 + (j - 11779) := by omega
  have hlt : j - 11779 < 50 := by omega
  rw [hsub]
  exact match j - 11779, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11779 ecItem_300 hEC_300 11779 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11780 ecItem_301 hEC_301 11780 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11781 ecItem_302 hEC_302 11781 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11782 ecItem_303 hEC_303 11782 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11783 ecItem_304 hEC_304 11783 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11784 ecItem_305 hEC_305 11784 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11785 ecItem_306 hEC_306 11785 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11786 ecItem_307 hEC_307 11786 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11787 ecItem_308 hEC_308 11787 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11788 ecItem_309 hEC_309 11788 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11789 ecItem_310 hEC_310 11789 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11790 ecItem_311 hEC_311 11790 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11791 ecItem_312 hEC_312 11791 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11792 ecItem_313 hEC_313 11792 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11793 ecItem_314 hEC_314 11793 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11794 ecItem_315 hEC_315 11794 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11795 ecItem_316 hEC_316 11795 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11796 ecItem_317 hEC_317 11796 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11797 ecItem_318 hEC_318 11797 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11798 ecItem_319 hEC_319 11798 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11799 ecItem_320 hEC_320 11799 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11800 ecItem_321 hEC_321 11800 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11801 ecItem_322 hEC_322 11801 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11802 ecItem_323 hEC_323 11802 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11803 ecItem_324 hEC_324 11803 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11804 ecItem_325 hEC_325 11804 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11805 ecItem_326 hEC_326 11805 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11806 ecItem_327 hEC_327 11806 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11807 ecItem_328 hEC_328 11807 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11808 ecItem_329 hEC_329 11808 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11809 ecItem_330 hEC_330 11809 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11810 ecItem_331 hEC_331 11810 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11811 ecItem_332 hEC_332 11811 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11812 ecItem_333 hEC_333 11812 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11813 ecItem_334 hEC_334 11813 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11814 ecItem_335 hEC_335 11814 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11815 ecItem_336 hEC_336 11815 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11816 ecItem_337 hEC_337 11816 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11817 ecItem_338 hEC_338 11817 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11818 ecItem_339 hEC_339 11818 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11819 ecItem_340 hEC_340 11819 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11820 ecItem_341 hEC_341 11820 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11821 ecItem_342 hEC_342 11821 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11822 ecItem_343 hEC_343 11822 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11823 ecItem_344 hEC_344 11823 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11824 ecItem_345 hEC_345 11824 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11825 ecItem_346 hEC_346 11825 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11826 ecItem_347 hEC_347 11826 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11827 ecItem_348 hEC_348 11827 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11828 ecItem_349 hEC_349 11828 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
