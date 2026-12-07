module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_250 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 1, ⟨23, 25, [29], [4, 7], [23, 24, 26, 27, 28, 29], false, true, false, none, .direct (10197439127358364061833510814716) (0)⟩)]

private theorem hEC_250 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11133 ecItem_250 = true := by
  decide +kernel

@[expose] def ecItem_251 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 5, ⟨7, 34, [28], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .direct (5702161889070514224185722364289) (0)⟩)]

private theorem hEC_251 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11134 ecItem_251 = true := by
  decide +kernel

@[expose] def ecItem_252 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(159, 1, ⟨34, 36, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], false, true, false, none, .direct (175803184263149624198489001086834032571) (3052656204341709089923554104132)⟩)]

private theorem hEC_252 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11135 ecItem_252 = true := by
  decide +kernel

@[expose] def ecItem_253 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 0, ⟨20, 3, [16], [6], [16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (37990172014644025147284328182770440497) (37824666942777820610480672164)⟩)]

private theorem hEC_253 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11136 ecItem_253 = true := by
  decide +kernel

@[expose] def ecItem_254 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(126, 1, ⟨24, 4, [23], [7, 28], [23, 24, 25, 26, 27, 29], false, true, false, none, .direct (1987843834088589836258088340749366281) (0)⟩)]

private theorem hEC_254 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11137 ecItem_254 = true := by
  decide +kernel

@[expose] def ecItem_255 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 6, ⟨30, 32, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36], false, true, false, none, .direct (136739269697541178737997378490448080678) (272594472588462850263490994126001806)⟩)]

private theorem hEC_255 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11138 ecItem_255 = true := by
  decide +kernel

@[expose] def ecItem_256 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 0, ⟨32, 1, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (1609724265885781865987929506389524651) (89344276815155140050359636593863060)⟩)]

private theorem hEC_256 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11139 ecItem_256 = true := by
  decide +kernel

@[expose] def ecItem_257 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2708960283133169790481334272), (9, 4982703369706666360251063126196224), (10, 4885521862977260732774282480844800), (12, 4849910684555840714648576256376832), (13, 2989913817332030957585233178787840), (15, 2997848510865109672084617176285184), (16, 6691962454965443756649177673629696), (17, 6587478591087690317869754555039744), (19, 6576188508707386006005626653638656), (20, 3650729856326198143228069172740096), (22, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_257 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11140 ecItem_257 = true := by
  decide +kernel

@[expose] def ecItem_258 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 0, ⟨17, 0, [18], [3, 16], [17, 18, 19], false, true, false, none, .direct (40225977330039681179022969730533) (152404198760115437)⟩)]

private theorem hEC_258 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11141 ecItem_258 = true := by
  decide +kernel

@[expose] def ecItem_259 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 8, ⟨7, 1, [28], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (53398659040088555292441628198) (0)⟩)]

private theorem hEC_259 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11142 ecItem_259 = true := by
  decide +kernel

@[expose] def ecItem_260 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(72, 2, ⟨9, 12, [14], [3, 6], [9, 10, 11, 13, 14, 15], false, true, false, none, .direct (51842883715168348865865381258847753583) (4451967102215636826315594422)⟩)]

private theorem hEC_260 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11143 ecItem_260 = true := by
  decide +kernel

@[expose] def ecItem_261 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 0, ⟨6, 0, [16], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (646469166361561926311886659858) (0)⟩)]

private theorem hEC_261 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11144 ecItem_261 = true := by
  decide +kernel

@[expose] def ecItem_262 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 3, ⟨10, 11, [14], [3, 6], [9, 10, 12, 13, 14, 15], false, true, false, none, .direct (204169416680005916555203736747872201172) (7648016467083113145524330004344)⟩)]

private theorem hEC_262 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11145 ecItem_262 = true := by
  decide +kernel

@[expose] def ecItem_263 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨4, 1, [23], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2836759772546392513415479296), (23, 5195097958181914531526704860495872), (24, 5007625273088177991648505826902016), (26, 4977458541119278497625369965756416), (27, 3133524917667030838967751168491520), (29, 3135032486668726856198294398304256), (30, 7057127547334588151344265343008768), (31, 7022320054544147995397447282065408), (33, 7010021125792656741644812989497344), (34, 3843421805014565975158829074087936), (36, 3842500078733941536598106805633024)]⟩, .base⟩)]

private theorem hEC_263 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11146 ecItem_263 = true := by
  decide +kernel

@[expose] def ecItem_264 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 5, ⟨6, 3, [14], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (1700394337858964804408465149070) (0)⟩)]

private theorem hEC_264 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11147 ecItem_264 = true := by
  decide +kernel

@[expose] def ecItem_265 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [48], [5, 8], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (40485362149289754492574638552271690) (0)⟩)]

private theorem hEC_265 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11148 ecItem_265 = true := by
  decide +kernel

@[expose] def ecItem_266 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨28, 29, [7], [4], [7, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (56218841634773059914630394731329287037) (17304674991033419398709628691795)⟩)]

private theorem hEC_266 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11149 ecItem_266 = true := by
  decide +kernel

@[expose] def ecItem_267 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 17, 19, 22], [(6, 5197806145184338853205377024), (9, 4854990304459776811000139840749568), (10, 4787337890330123298399775147163648), (12, 4750454306416098122966299981119488), (13, 2908207049888215020350962841681920), (15, 2918061702496607781865392093265920), (16, 7280584733475683887239608383045632), (17, 7444255934435279369598401821802496), (19, 7433198468607219949965002248552448), (22, 4642455736350735267036878570782720)]⟩, .direct (24971808569891636730112499446848508) (24852464523714223475477198357607941)⟩)]

private theorem hEC_267 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11150 ecItem_267 = true := by
  decide +kernel

@[expose] def ecItem_268 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(170, 5, ⟨37, 42, [39], [5, 8], [37, 38, 39, 40, 41, 43], false, true, false, none, .direct (38168968172545574409271534986305426) (0)⟩)]

private theorem hEC_268 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11151 ecItem_268 = true := by
  decide +kernel

@[expose] def ecItem_269 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [46], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_269 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11152 ecItem_269 = true := by
  decide +kernel

@[expose] def ecItem_270 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [35], [3, 5, 24], [4, 7, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 27, 29, 30, 31, 33, 34, 36], [(7, 2832376090301015991747870720), (23, 5189062067985793735020311918673920), (27, 3128558481705813014254137995427840), (29, 3130619265124968630474828345769984), (30, 7042373121916503708474981239226368), (31, 7001525121954919408219295567577088), (33, 6989283761228437885279671234330624), (34, 3835915101978635479539716315938816), (36, 3834773951336003335556950304751616)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_270 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11153 ecItem_270 = true := by
  decide +kernel

@[expose] def ecItem_271 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 6, ⟨6, 20, [13], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .direct (3122661696003456742892835330939) (0)⟩)]

private theorem hEC_271 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11154 ecItem_271 = true := by
  decide +kernel

@[expose] def ecItem_272 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 4, ⟨23, 29, [28], [4, 7], [23, 24, 25, 26, 27, 28], false, true, false, none, .direct (16680946960456998414816422031559993955) (544068111747902798512096819)⟩)]

private theorem hEC_272 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11155 ecItem_272 = true := by
  decide +kernel

@[expose] def ecItem_273 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(84, 1, ⟨12, 9, [11], [3], [10, 11, 12], false, true, false, none, .direct (1367494751166318901742322414967426968) (1286996525062673361917)⟩)]

private theorem hEC_273 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11156 ecItem_273 = true := by
  decide +kernel

@[expose] def ecItem_274 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(150, 3, ⟨30, 36, [35], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 32, 33, 35], [(7, 1729810258360843715435560960), (32, 6607918502707566303764597193048064), (33, 6620013029234770866258151601078272), (35, 3566905417787424294127866403094528)]⟩, .direct (1897479518653170941241269086340) (0)⟩)]

private theorem hEC_274 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11157 ecItem_274 = true := by
  decide +kernel

@[expose] def ecItem_275 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(163, 0, ⟨36, 4, [30], [7], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (38381438484794071312896103032563779041) (119229539792376350853826125198)⟩)]

private theorem hEC_275 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11158 ecItem_275 = true := by
  decide +kernel

@[expose] def ecItem_276 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(143, 0, ⟨29, 4, [23], [7], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (21561861655000322038955922200319950960) (14976205138915863788900445317)⟩)]

private theorem hEC_276 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11159 ecItem_276 = true := by
  decide +kernel

@[expose] def ecItem_277 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [39], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_277 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11160 ecItem_277 = true := by
  decide +kernel

@[expose] def ecItem_278 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 1, ⟨4, 3, [7], [5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (21566282191517689866809990868948763) (116381794697877028989812695484764)⟩)]

private theorem hEC_278 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11161 ecItem_278 = true := by
  decide +kernel

@[expose] def ecItem_279 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(83, 0, ⟨12, 3, [10], [9, 11], [10, 12], false, true, false, none, .direct (373306075746973445808711767707090357) (27792283431954911326931)⟩)]

private theorem hEC_279 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11162 ecItem_279 = true := by
  decide +kernel

@[expose] def ecItem_280 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 6, ⟨8, 49, [48], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_280 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11163 ecItem_280 = true := by
  decide +kernel

@[expose] def ecItem_281 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(136, 0, ⟨27, 4, [23], [7], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (20859809749945037148172958339919398560) (65021184395486574381407240836)⟩)]

private theorem hEC_281 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11164 ecItem_281 = true := by
  decide +kernel

@[expose] def ecItem_282 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 6, ⟨44, 46, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 47, 48, 49, 50], false, true, false, none, .direct (136739269697541178737997378490448080678) (272594472588462850263490994126001806)⟩)]

private theorem hEC_282 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11165 ecItem_282 = true := by
  decide +kernel

@[expose] def ecItem_283 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨30, 7, [35], [4], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (3225340895549359453164746555065371112) (5768276118478525574616992)⟩)]

private theorem hEC_283 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11166 ecItem_283 = true := by
  decide +kernel

@[expose] def ecItem_284 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 8, ⟨7, 1, [30], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (646469166361561926311886659858) (0)⟩)]

private theorem hEC_284 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11167 ecItem_284 = true := by
  decide +kernel

@[expose] def ecItem_285 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [9], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_285 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11168 ecItem_285 = true := by
  decide +kernel

@[expose] def ecItem_286 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 0, ⟨45, 2, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (2169539211785216216663147451723026907) (275084172488669916858149515626425)⟩)]

private theorem hEC_286 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11169 ecItem_286 = true := by
  decide +kernel

@[expose] def ecItem_287 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [23], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2708960283133169790481334272), (23, 4982703369706666360251063126196224), (24, 4885521862977260732774282480844800), (26, 4849910684555840714648576256376832), (27, 2989913817332030957585233178787840), (29, 2997848510865109672084617176285184), (30, 6691962454965443756649177673629696), (31, 6587478591087690317869754555039744), (33, 6576188508707386006005626653638656), (34, 3650729856326198143228069172740096), (36, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_287 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11170 ecItem_287 = true := by
  decide +kernel

@[expose] def ecItem_288 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 2, ⟨22, 21, [16], [3, 6], [16, 17, 18, 19, 20, 22], false, true, false, none, .direct (170141182678634824641277050029140730484) (3117327995105308623335033)⟩)]

private theorem hEC_288 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11171 ecItem_288 = true := by
  decide +kernel

@[expose] def ecItem_289 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [18], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_289 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11172 ecItem_289 = true := by
  decide +kernel

@[expose] def ecItem_290 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 0, ⟨34, 4, [30], [7], [30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (37990172014644025147284328182770440497) (37824666942777820610480672164)⟩)]

private theorem hEC_290 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11173 ecItem_290 = true := by
  decide +kernel

@[expose] def ecItem_291 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [44], [3, 4, 37], [5, 8, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 44, 45, 47, 48, 50], [(8, 1245761619513197050026000384), (38, 5622276555723533039537274532921344), (40, 5585532811012401803193737774366720), (41, 3109943356469401710368539176599552), (44, 6991409206760789287698557057368064), (45, 6935327930618551452587351290675200), (47, 6923256076810993952647440561602560), (48, 3809498643888374023702671549005824), (50, 3807803476003678079304957241065472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_291 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11174 ecItem_291 = true := by
  decide +kernel

@[expose] def ecItem_292 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [30], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 33, 34, 36], [(7, 2674607135707070072839208960), (23, 4862563242238098338961589404696576), (24, 4685573210785995068359687924613120), (26, 4647801603541040118939990263595008), (27, 2958337343698023164765233376919552), (29, 2949121345996545845411430912753664), (30, 6730930401455103057198065758765056), (33, 6802454831512964832139291549237248), (34, 3655644000103658599566919612760064), (36, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_292 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11175 ecItem_292 = true := by
  decide +kernel

@[expose] def ecItem_293 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨7, 30, [23], [4], [7, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36], false, true, false, none, .direct (20521482957059718392466981542266) (841443984574911131767913403064)⟩)]

private theorem hEC_293 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11176 ecItem_293 = true := by
  decide +kernel

@[expose] def ecItem_294 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 1, ⟨44, 8, [50], [5], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_294 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11177 ecItem_294 = true := by
  decide +kernel

@[expose] def ecItem_295 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [49], [3, 4, 37], [5, 8, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 44, 45, 47, 48, 50], [(8, 1245761619513197050026000384), (38, 5622276555723533039537274532921344), (40, 5585532811012401803193737774366720), (41, 3109943356469401710368539176599552), (44, 6991409206760789287698557057368064), (45, 6935327930618551452587351290675200), (47, 6923256076810993952647440561602560), (48, 3809498643888374023702671549005824), (50, 3807803476003678079304957241065472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_295 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11178 ecItem_295 = true := by
  decide +kernel

@[expose] def ecItem_296 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 5, ⟨30, 33, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36], false, true, false, none, .direct (170325301162636560026542543863651294076) (256022012401930192119408959949451)⟩)]

private theorem hEC_296 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11179 ecItem_296 = true := by
  decide +kernel

@[expose] def ecItem_297 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [28], [3, 5, 31], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 34, 36], [(7, 2674192429025636135055917056), (23, 4861780094533163397808592594665472), (24, 4686324197323856632158499706503168), (26, 4648558103198833731127861881864192), (27, 2957889887906234838381891237707776), (29, 2948663233526941136517034038788096), (30, 6729989747751672219156801627619328), (34, 3655121768103940096836825388154880), (36, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_297 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11180 ecItem_297 = true := by
  decide +kernel

@[expose] def ecItem_298 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 11, ⟨5, 43, [45], [3, 4, 8, 37], [5, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_298 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11181 ecItem_298 = true := by
  decide +kernel

@[expose] def ecItem_299 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(197, 2, ⟨44, 49, [50], [5, 8], [44, 45, 46, 47, 48, 50], false, true, false, none, .direct (22021155092751586543055759509) (0)⟩)]

private theorem hEC_299 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11182 ecItem_299 = true := by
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
    ∀ j, 11133 ≤ j → j < 11183 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11133 + (j - 11133) := by omega
  have hlt : j - 11133 < 50 := by omega
  rw [hsub]
  exact match j - 11133, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11133 ecItem_250 hEC_250 11133 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11134 ecItem_251 hEC_251 11134 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11135 ecItem_252 hEC_252 11135 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11136 ecItem_253 hEC_253 11136 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11137 ecItem_254 hEC_254 11137 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11138 ecItem_255 hEC_255 11138 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11139 ecItem_256 hEC_256 11139 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11140 ecItem_257 hEC_257 11140 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11141 ecItem_258 hEC_258 11141 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11142 ecItem_259 hEC_259 11142 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11143 ecItem_260 hEC_260 11143 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11144 ecItem_261 hEC_261 11144 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11145 ecItem_262 hEC_262 11145 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11146 ecItem_263 hEC_263 11146 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11147 ecItem_264 hEC_264 11147 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11148 ecItem_265 hEC_265 11148 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11149 ecItem_266 hEC_266 11149 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11150 ecItem_267 hEC_267 11150 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11151 ecItem_268 hEC_268 11151 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11152 ecItem_269 hEC_269 11152 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11153 ecItem_270 hEC_270 11153 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11154 ecItem_271 hEC_271 11154 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11155 ecItem_272 hEC_272 11155 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11156 ecItem_273 hEC_273 11156 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11157 ecItem_274 hEC_274 11157 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11158 ecItem_275 hEC_275 11158 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11159 ecItem_276 hEC_276 11159 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11160 ecItem_277 hEC_277 11160 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11161 ecItem_278 hEC_278 11161 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11162 ecItem_279 hEC_279 11162 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11163 ecItem_280 hEC_280 11163 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11164 ecItem_281 hEC_281 11164 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11165 ecItem_282 hEC_282 11165 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11166 ecItem_283 hEC_283 11166 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11167 ecItem_284 hEC_284 11167 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11168 ecItem_285 hEC_285 11168 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11169 ecItem_286 hEC_286 11169 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11170 ecItem_287 hEC_287 11170 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11171 ecItem_288 hEC_288 11171 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11172 ecItem_289 hEC_289 11172 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11173 ecItem_290 hEC_290 11173 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11174 ecItem_291 hEC_291 11174 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11175 ecItem_292 hEC_292 11175 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11176 ecItem_293 hEC_293 11176 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11177 ecItem_294 hEC_294 11177 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11178 ecItem_295 hEC_295 11178 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11179 ecItem_296 hEC_296 11179 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11180 ecItem_297 hEC_297 11180 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11181 ecItem_298 hEC_298 11181 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11182 ecItem_299 hEC_299 11182 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
