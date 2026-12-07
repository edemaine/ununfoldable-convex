module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_200 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [7], [3, 5], [4, 7, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 27, 29, 30, 31, 33, 34, 36], [(7, 5191259635883456166587531264), (23, 5189064426917595644127860406353920), (24, 5533719713748852868393330850922496), (27, 3128560840649186796503425406205952), (29, 3130621624068111828423194387152896), (30, 7042375480856817060590289774706688), (31, 7001527480897273431397758222204928), (33, 6989286120170672004621654776872960), (34, 3835917460917303036207198577360896), (36, 3834776310274763702405553417355264)]⟩, .direct (27034615039240627341574975398262784) (24228962187210521849772529817014254)⟩)]

private theorem hEC_200 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11083 ecItem_200 = true := by
  decide +kernel

@[expose] def ecItem_201 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, none, .direct (38677446010076631144131864894005165) (1721896237600830402334970818412512)⟩)]

private theorem hEC_201 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11084 ecItem_201 = true := by
  decide +kernel

@[expose] def ecItem_202 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 6, ⟨8, 49, [42], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50], false, true, false, none, .direct (5659747438939052621387924632599) (0)⟩)]

private theorem hEC_202 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11085 ecItem_202 = true := by
  decide +kernel

@[expose] def ecItem_203 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(215, 1, ⟨49, 48, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .direct (29591060043273602727857837493093296952) (6629684134505188903378431412545)⟩)]

private theorem hEC_203 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11086 ecItem_203 = true := by
  decide +kernel

@[expose] def ecItem_204 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [35], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 2708960283133169790481334272), (23, 4982703369706666360251063126196224), (24, 4885521862977260732774282480844800), (26, 4849910684555840714648576256376832), (27, 2989913817332030957585233178787840), (29, 2997848510865109672084617176285184), (30, 6691962454965443756649177673629696), (31, 6587478591087690317869754555039744), (33, 6576188508707386006005626653638656), (34, 3650729856326198143228069172740096), (36, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_204 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11087 ecItem_204 = true := by
  decide +kernel

@[expose] def ecItem_205 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 2, ⟨23, 26, [7], [4], [7, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (169943151265249545626484257818789209977) (304869673747027100204101386665582250)⟩)]

private theorem hEC_205 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11088 ecItem_205 = true := by
  decide +kernel

@[expose] def ecItem_206 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [21], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 19, 20, 22], [(6, 2674607135707070072839208960), (9, 4862563242238098338961589404696576), (10, 4685573210785995068359687924613120), (12, 4647801603541040118939990263595008), (13, 2958337343698023164765233376919552), (15, 2949121345996545845411430912753664), (16, 6730930401455103057198065758765056), (19, 6802454831512964832139291549237248), (20, 3655644000103658599566919612760064), (22, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_206 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11089 ecItem_206 = true := by
  decide +kernel

@[expose] def ecItem_207 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(125, 0, ⟨24, 0, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (14199731999942410944353555252944368814) (111205966854726818480233866775687109)⟩)]

private theorem hEC_207 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11090 ecItem_207 = true := by
  decide +kernel

@[expose] def ecItem_208 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 3, ⟨5, 2, [8], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (3909501156450832095451092956568890) (8423968375536388135064079122991949)⟩)]

private theorem hEC_208 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11091 ecItem_208 = true := by
  decide +kernel

@[expose] def ecItem_209 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [47], [3, 4, 8], [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_209 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11092 ecItem_209 = true := by
  decide +kernel

@[expose] def ecItem_210 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(213, 0, ⟨49, 8, [48], [5, 44], [48, 49, 50], false, true, false, none, .direct (249643747614254166305189131186839) (44562244360083090939428)⟩)]

private theorem hEC_210 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11093 ecItem_210 = true := by
  decide +kernel

@[expose] def ecItem_211 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(194, 1, ⟨44, 8, [46], [5], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (153144177994320549488029606961583) (0)⟩)]

private theorem hEC_211 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11094 ecItem_211 = true := by
  decide +kernel

@[expose] def ecItem_212 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(125, 0, ⟨24, 0, [25], [4, 23], [24, 25, 26], false, true, false, none, .direct (543342291004229955160595393413971) (2527132376398093775190)⟩)]

private theorem hEC_212 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11095 ecItem_212 = true := by
  decide +kernel

@[expose] def ecItem_213 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 0, ⟨23, 0, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (11734199731912331388551041414221731839) (3873634305632998475243031407600177)⟩)]

private theorem hEC_213 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11096 ecItem_213 = true := by
  decide +kernel

@[expose] def ecItem_214 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 8, ⟨8, 2, [44], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (646469166361561926311886659858) (0)⟩)]

private theorem hEC_214 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11097 ecItem_214 = true := by
  decide +kernel

@[expose] def ecItem_215 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 0, ⟨4, 0, [3], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[3, 7, 23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(3, 167483925768953627095480426834165760), (7, 135571953772371773147222662698711908352), (23, 81212602385227095160198597950306254848), (24, 82272910178910671164650620385486700544), (26, 82661448525862460475189817688044077056), (27, 102955089509337262922244515360707444736), (29, 102868517401988545253358653376965902336), (30, 62563608335590191851059423753644539904), (31, 63703588169824543943650639316372160512), (33, 63826769402986463642436653278614781952), (34, 95745203964973638939829893333025554432), (36, 95782977608529020203690011621362499584)]⟩, .direct (1065950285219685604285465991841764220) (2874163159567832652279390767042882843)⟩)]

private theorem hEC_215 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11098 ecItem_215 = true := by
  decide +kernel

@[expose] def ecItem_216 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 4, ⟨23, 29, [7], [4], [7, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (170607041432262860662693890011068326736) (31460606988881721336267079611989118)⟩)]

private theorem hEC_216 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11099 ecItem_216 = true := by
  decide +kernel

@[expose] def ecItem_217 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [47], [3, 4, 8, 38], [5, 37, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 41, 43, 44, 45, 47, 48, 50], [(37, 413035470494256798418075648), (41, 1193783379247775976020508672), (43, 1192337057216139178325049344), (44, 860271264258869687012556800), (45, 885857862963200148360921088), (47, 880761288104938727467384832), (48, 910979923182841356871532544), (50, 911329190223414022771834880)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_217 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11100 ecItem_217 = true := by
  decide +kernel

@[expose] def ecItem_218 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 3, ⟨44, 50, [46], [5, 8], [44, 45, 46, 47, 48, 49], false, true, false, none, .direct (322651621405934306791275988821158) (0)⟩)]

private theorem hEC_218 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11101 ecItem_218 = true := by
  decide +kernel

@[expose] def ecItem_219 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(219, 2, ⟨50, 49, [44], [5, 8], [44, 45, 46, 47, 48, 50], false, true, false, none, .direct (170141182678634824641277050029140730484) (3117327995105308623335033)⟩)]

private theorem hEC_219 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11102 ecItem_219 = true := by
  decide +kernel

@[expose] def ecItem_220 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [3], [5, 6], [3, 4, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[3, 7, 23, 24, 27, 29, 30, 31, 33, 34, 36], [(3, 25962038931907190675398264138760192), (7, 140590566378646061451349149993513517056), (23, 83986328050935738041037781607812956160), (24, 80226377602537282383217683256817221632), (27, 106465062485513931858875175176675262464), (29, 106442580691141346642224579795893616640), (30, 63767939965065079394334444385380335616), (31, 64213564800806772749237228184971247616), (33, 64347109862238267981968796068704419840), (34, 98748268370448746985944266848566509568), (36, 98760717570041341067556152605247799296)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_220 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11103 ecItem_220 = true := by
  decide +kernel

@[expose] def ecItem_221 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 4, ⟨7, 4, [35], [], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (573498709921330055820123666804) (0)⟩)]

private theorem hEC_221 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11104 ecItem_221 = true := by
  decide +kernel

@[expose] def ecItem_222 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(166, 0, ⟨37, 1, [42], [5, 8], [37, 38, 39, 40, 41, 42, 43], false, true, false, none, .direct (675767699158427696963216649434507455) (79720844462753185402137067)⟩)]

private theorem hEC_222 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11105 ecItem_222 = true := by
  decide +kernel

@[expose] def ecItem_223 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 6, ⟨30, 32, [34], [4, 7], [30, 31, 33, 34, 35, 36], false, true, false, none, .direct (3915665283597722282318485024774567297) (0)⟩)]

private theorem hEC_223 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11106 ecItem_223 = true := by
  decide +kernel

@[expose] def ecItem_224 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 1, ⟨13, 6, [14], [3, 9], [13, 14, 15], false, true, false, none, .direct (14077173658179190005320755886033373) (461040681671776659920730)⟩)]

private theorem hEC_224 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11107 ecItem_224 = true := by
  decide +kernel

@[expose] def ecItem_225 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 1, ⟨23, 25, [28], [4, 7], [23, 24, 26, 27, 28, 29], false, true, false, none, .direct (44442574654538176866453358190724826415) (387195267277177957857811463)⟩)]

private theorem hEC_225 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11108 ecItem_225 = true := by
  decide +kernel

@[expose] def ecItem_226 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(99, 5, ⟨16, 19, [21], [3, 6], [16, 17, 18, 20, 21, 22], false, true, false, none, .direct (7201472212522794290381576897562313250) (1368370444692291139035379)⟩)]

private theorem hEC_226 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11109 ecItem_226 = true := by
  decide +kernel

@[expose] def ecItem_227 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨4, 1, [7], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (3909501156450832095451092956568890) (8423968375536388135064079122991949)⟩)]

private theorem hEC_227 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11110 ecItem_227 = true := by
  decide +kernel

@[expose] def ecItem_228 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 0, ⟨32, 1, [31], [4, 30], [31, 32, 33], false, true, false, none, .direct (57560212373477612893186476238) (49907001473019073)⟩)]

private theorem hEC_228 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11111 ecItem_228 = true := by
  decide +kernel

@[expose] def ecItem_229 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(129, 0, ⟨25, 0, [24], [4, 23], [24, 25, 26], false, true, false, none, .direct (10658342102690904454683506290133) (599954405761901336542)⟩)]

private theorem hEC_229 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11112 ecItem_229 = true := by
  decide +kernel

@[expose] def ecItem_230 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(167, 6, ⟨37, 8, [39], [5], [37, 38, 39, 40, 41, 42, 43], false, true, false, none, .direct (13506243219224489654541746788369694) (0)⟩)]

private theorem hEC_230 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11113 ecItem_230 = true := by
  decide +kernel

@[expose] def ecItem_231 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [49], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_231 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11114 ecItem_231 = true := by
  decide +kernel

@[expose] def ecItem_232 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [28], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34, 36], [(7, 1709593161692909819362541568), (23, 4830783593467082881513794790490112), (24, 4768128106026230283745186195439616), (26, 4731051807532710093965662210752512), (27, 2902036708395062766413461585920000), (29, 2903002770285855674425173648343040), (31, 7458783231801947929190936581505024), (33, 7447650014255023919232212004765696), (34, 3589683907876772862654462612733952), (36, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_232 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11115 ecItem_232 = true := by
  decide +kernel

@[expose] def ecItem_233 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [14], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 16, 20, 22], [(6, 2674192429025636135055917056), (9, 4861780094533163397808592594665472), (10, 4686324197323856632158499706503168), (12, 4648558103198833731127861881864192), (13, 2957889887906234838381891237707776), (15, 2948663233526941136517034038788096), (16, 6729989747751672219156801627619328), (20, 3655121768103940096836825388154880), (22, 3658485599713911354889336027873280)]⟩, .base⟩)]

private theorem hEC_233 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11116 ecItem_233 = true := by
  decide +kernel

@[expose] def ecItem_234 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(98, 6, ⟨16, 18, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22], false, true, false, none, .direct (136739269697541178737997378490448080678) (272594472588462850263490994126001806)⟩)]

private theorem hEC_234 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11117 ecItem_234 = true := by
  decide +kernel

@[expose] def ecItem_235 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(61, 8, ⟨8, 2, [42], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (53398659040088555292441628198) (0)⟩)]

private theorem hEC_235 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11118 ecItem_235 = true := by
  decide +kernel

@[expose] def ecItem_236 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 8, ⟨3, 15, [21], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 10, 12, 13, 16, 17, 19, 20, 22], [(6, 1245761619513197050026000384), (10, 5622276555723533039537274532921344), (12, 5585532811012401803193737774366720), (13, 3109943356469401710368539176599552), (16, 6991409206760789287698557057368064), (17, 6935327930618551452587351290675200), (19, 6923256076810993952647440561602560), (20, 3809498643888374023702671549005824), (22, 3807803476003678079304957241065472)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_236 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11119 ecItem_236 = true := by
  decide +kernel

@[expose] def ecItem_237 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 0, ⟨17, 0, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (2169539211777613617976605675443302702) (275084172487705067985243290968832)⟩)]

private theorem hEC_237 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11120 ecItem_237 = true := by
  decide +kernel

@[expose] def ecItem_238 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [41], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2708960283133169790481334272), (37, 4982703369706666360251063126196224), (38, 4885521862977260732774282480844800), (40, 4849910684555840714648576256376832), (41, 2989913817332030957585233178787840), (43, 2997848510865109672084617176285184), (44, 6691962454965443756649177673629696), (45, 6587478591087690317869754555039744), (47, 6576188508707386006005626653638656), (48, 3650729856326198143228069172740096), (50, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_238 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11121 ecItem_238 = true := by
  decide +kernel

@[expose] def ecItem_239 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 6, ⟨7, 35, [28], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36], false, true, false, none, .direct (5659747438939052621387924632599) (0)⟩)]

private theorem hEC_239 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11122 ecItem_239 = true := by
  decide +kernel

@[expose] def ecItem_240 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(184, 1, ⟨41, 8, [42], [5, 37], [41, 42, 43], false, true, false, none, .direct (14077173658179190005320755886033373) (461040681671776659920730)⟩)]

private theorem hEC_240 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11123 ecItem_240 = true := by
  decide +kernel

@[expose] def ecItem_241 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 0, ⟨30, 1, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (2418344943962060309311045085985475791) (918908066113306466308582355152480176)⟩)]

private theorem hEC_241 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11124 ecItem_241 = true := by
  decide +kernel

@[expose] def ecItem_242 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [49], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2708960283133169790481334272), (37, 4982703369706666360251063126196224), (38, 4885521862977260732774282480844800), (40, 4849910684555840714648576256376832), (41, 2989913817332030957585233178787840), (43, 2997848510865109672084617176285184), (44, 6691962454965443756649177673629696), (45, 6587478591087690317869754555039744), (47, 6576188508707386006005626653638656), (48, 3650729856326198143228069172740096), (50, 3647267744948483499085950732992512)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_242 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11125 ecItem_242 = true := by
  decide +kernel

@[expose] def ecItem_243 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(141, 3, ⟨28, 27, [7], [4], [7, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (28957398172036956526117478464341355126) (1082034024300972595339844450540500512)⟩)]

private theorem hEC_243 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11126 ecItem_243 = true := by
  decide +kernel

@[expose] def ecItem_244 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 9, ⟨5, 8, [46], [3, 4], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_244 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11127 ecItem_244 = true := by
  decide +kernel

@[expose] def ecItem_245 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [7], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 36], [(7, 5197806145184338853205377024), (23, 4854990304459776811000139840749568), (24, 4787337890330123298399775147163648), (26, 4750454306416098122966299981119488), (27, 2908207049888215020350962841681920), (29, 2918061702496607781865392093265920), (30, 7280584733475683887239608383045632), (31, 7444255934435279369598401821802496), (33, 7433198468607219949965002248552448), (36, 4642455736350735267036878570782720)]⟩, .direct (24971808569891636730112499446848508) (24852464523714223475477198357607941)⟩)]

private theorem hEC_245 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11128 ecItem_245 = true := by
  decide +kernel

@[expose] def ecItem_246 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [9], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_246 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11129 ecItem_246 = true := by
  decide +kernel

@[expose] def ecItem_247 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(211, 2, ⟨48, 49, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 50], false, true, false, none, .direct (56745270893244382660865171630516921560) (5661980727562767218998646296795190236)⟩)]

private theorem hEC_247 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11130 ecItem_247 = true := by
  decide +kernel

@[expose] def ecItem_248 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(216, 2, ⟨49, 50, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], false, true, false, none, .direct (54415334987094149324060109589063335486) (1184221867183926156212970011133494098)⟩)]

private theorem hEC_248 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11131 ecItem_248 = true := by
  decide +kernel

@[expose] def ecItem_249 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(199, 0, ⟨45, 2, [46], [5, 44], [45, 46, 47], false, true, false, none, .direct (40225977330039681179022969730533) (152404198760115437)⟩)]

private theorem hEC_249 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11132 ecItem_249 = true := by
  decide +kernel

theorem hEdgeClauseChunk_4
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
    ∀ j, 11083 ≤ j → j < 11133 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11083 + (j - 11083) := by omega
  have hlt : j - 11083 < 50 := by omega
  rw [hsub]
  exact match j - 11083, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11083 ecItem_200 hEC_200 11083 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11084 ecItem_201 hEC_201 11084 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11085 ecItem_202 hEC_202 11085 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11086 ecItem_203 hEC_203 11086 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11087 ecItem_204 hEC_204 11087 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11088 ecItem_205 hEC_205 11088 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11089 ecItem_206 hEC_206 11089 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11090 ecItem_207 hEC_207 11090 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11091 ecItem_208 hEC_208 11091 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11092 ecItem_209 hEC_209 11092 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11093 ecItem_210 hEC_210 11093 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11094 ecItem_211 hEC_211 11094 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11095 ecItem_212 hEC_212 11095 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11096 ecItem_213 hEC_213 11096 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11097 ecItem_214 hEC_214 11097 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11098 ecItem_215 hEC_215 11098 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11099 ecItem_216 hEC_216 11099 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11100 ecItem_217 hEC_217 11100 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11101 ecItem_218 hEC_218 11101 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11102 ecItem_219 hEC_219 11102 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11103 ecItem_220 hEC_220 11103 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11104 ecItem_221 hEC_221 11104 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11105 ecItem_222 hEC_222 11105 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11106 ecItem_223 hEC_223 11106 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11107 ecItem_224 hEC_224 11107 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11108 ecItem_225 hEC_225 11108 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11109 ecItem_226 hEC_226 11109 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11110 ecItem_227 hEC_227 11110 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11111 ecItem_228 hEC_228 11111 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11112 ecItem_229 hEC_229 11112 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11113 ecItem_230 hEC_230 11113 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11114 ecItem_231 hEC_231 11114 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11115 ecItem_232 hEC_232 11115 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11116 ecItem_233 hEC_233 11116 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11117 ecItem_234 hEC_234 11117 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11118 ecItem_235 hEC_235 11118 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11119 ecItem_236 hEC_236 11119 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11120 ecItem_237 hEC_237 11120 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11121 ecItem_238 hEC_238 11121 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11122 ecItem_239 hEC_239 11122 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11123 ecItem_240 hEC_240 11123 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11124 ecItem_241 hEC_241 11124 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11125 ecItem_242 hEC_242 11125 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11126 ecItem_243 hEC_243 11126 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11127 ecItem_244 hEC_244 11127 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11128 ecItem_245 hEC_245 11128 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11129 ecItem_246 hEC_246 11129 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11130 ecItem_247 hEC_247 11130 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11131 ecItem_248 hEC_248 11131 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11132 ecItem_249 hEC_249 11132 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
