module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220TwinPeak.EdgeRefAll
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_350 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(220, 3, ⟨46, 47, [13], [5, 12], [13, 14, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (322325573172246871692904123567181519001292336241753944513761396657283116756) (0)⟩)]

private theorem hEC_350 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9909 ecItem_350 = true := by
  decide +kernel

@[expose] def ecItem_351 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(126, 1, ⟨20, 16, [21], [3, 17], [20, 21], false, true, false, none, .direct (69724561297518373957710820959906218028688890387262296584450509463948198881) (40121256140333202843305292590875124366837705658049)⟩)]

private theorem hEC_351 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9910 ecItem_351 = true := by
  decide +kernel

@[expose] def ecItem_352 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(19, 0, ⟨4, 1, [31], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_352 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9911 ecItem_352 = true := by
  decide +kernel

@[expose] def ecItem_353 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(157, 1, ⟨29, 31, [30], [4, 10], [9, 29, 30, 32, 33, 34, 35], false, true, false, some ⟨[9, 30], [(9, 1135698938857152060097621010281297089518485639358491178041344), (30, 113556437225441827573585077214469840798881004259045549801542061654016)]⟩, .directAw (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_353 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9912 ecItem_353 = true := by
  decide +kernel

@[expose] def ecItem_354 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(142, 1, ⟨24, 8, [22], [3, 7], [22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (160338908530409928880576104679930283691721631157866316215952742836222339382) (16258402738520964149889804958394086)⟩)]

private theorem hEC_354 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9913 ecItem_354 = true := by
  decide +kernel

@[expose] def ecItem_355 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(116, 6, ⟨16, 20, [18], [3, 7, 15, 17], [16, 18, 19], false, true, false, none, .direct (42400125698980578577451426712223247891774476189695386160580648906776062338) (957054238095329875916344983390171430454784225388993385695)⟩)]

private theorem hEC_355 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9914 ecItem_355 = true := by
  decide +kernel

@[expose] def ecItem_356 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(41, 17, ⟨5, 4, [48], [3, 12], [5, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_356 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9915 ecItem_356 = true := by
  decide +kernel

@[expose] def ecItem_357 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(71, 1, ⟨8, 7, [24], [3], [8, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (172944182124238052793571278225586439571273619931033492695366923933384771456) (2448152645284954719203508411740118146)⟩)]

private theorem hEC_357 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9916 ecItem_357 = true := by
  decide +kernel

@[expose] def ecItem_358 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(12, 16, ⟨3, 21, [23], [4, 5, 6, 7, 16, 17, 18], [3, 8, 19, 20, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[8, 19, 20, 23, 24, 25, 26, 27, 28], [(8, 497846280833827727357131095219721358028751152721822744576), (19, 6497111995367298580240422870780550123051605345435648), (20, 67986829901056105515067930487135338588466771976997830656), (23, 224128928265171139030254554009151991054921455174030458880), (24, 287238976238717827982051627177473828656688408505274597376), (25, 95407601620744809043109192204958081792625527194541621248), (26, 167023159505956854319871422126386842781131222012598943744), (27, 231787843414397607152537373666066923337810089478335758336), (28, 251678413164641421227861240444841050886392709677171343360)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_358 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9917 ecItem_358 = true := by
  decide +kernel

@[expose] def ecItem_359 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(131, 1, ⟨21, 20, [3], [4], [3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_359 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9918 ecItem_359 = true := by
  decide +kernel

@[expose] def ecItem_360 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(236, 1, ⟨51, 55, [53], [5, 13, 50, 52], [51, 53, 54], false, true, false, none, .direct (11196843244901379789572389255768026013963827886711396738274035412981377251) (89924853334363898799309003358)⟩)]

private theorem hEC_360 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9919 ecItem_360 = true := by
  decide +kernel

@[expose] def ecItem_361 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(55, 4, ⟨5, 55, [12], [3, 4], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (42561775857464844888235588379431937668558667239798785276179096483324615) (889140669195565221073709025310173877287227815080231868146001600909012)⟩)]

private theorem hEC_361 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9920 ecItem_361 = true := by
  decide +kernel

@[expose] def ecItem_362 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(164, 6, ⟨30, 34, [33], [4, 10, 29, 31], [30, 32, 33], false, true, false, none, .direct (4685730467586918812899682663272226982057040231533439708516892739234503219) (0)⟩)]

private theorem hEC_362 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9921 ecItem_362 = true := by
  decide +kernel

@[expose] def ecItem_363 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(141, 1, ⟨23, 27, [24], [3, 7, 8], [22, 23, 24, 25, 26, 28], false, true, false, none, .direct (10594953696340031462442488417121197563502019693008606915199033787207269899876) (257167718386917667042321973873768794)⟩)]

private theorem hEC_363 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9922 ecItem_363 = true := by
  decide +kernel

@[expose] def ecItem_364 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(55, 4, ⟨5, 55, [48], [3, 4, 12, 13, 44, 45], [5, 14, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[14, 46, 47, 48, 49, 51, 52, 53, 54, 56], [(14, 4947151691609874317781958740851816187722761804340252377088), (46, 55828993266509952901498980938817345388321467527740784640), (47, 563028162444429662284087502860857103237914769994494771200), (48, 1130687468115851206559637195731308524945925957833996632064), (49, 1344489515132263984009617533339909003494528992860656631808), (51, 1919894162832700191949519177142499709332510741823844515840), (52, 2714449304175368897827679902338756172079754231306268966912), (53, 615951202410267978182722799218387015755973648090419691520), (54, 1340543078852829529266022696135223586942587240393776037888), (56, 2270670370403044908980491709541599486767515917439865978880)]⟩, .base⟩)]

private theorem hEC_364 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9923 ecItem_364 = true := by
  decide +kernel

@[expose] def ecItem_365 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(56, 3, ⟨5, 56, [48], [3, 4, 12, 13, 44, 45], [5, 14, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[14, 46, 47, 48, 49, 51, 52, 53, 54, 55], [(14, 5069374922685560124951416662675914687514672784393749135360), (46, 55543282311011926517617032633662266989663195241769861120), (47, 560143867734501784459131563664813817741137723616151994368), (48, 1139220125928904528058421443246896824621887210935568826368), (49, 1361587815679221064537262925555260608019564996291052175360), (51, 1898015615933753951508220274040020260812396130458511867904), (52, 2739028133909155939296161966584060486129147235574273277952), (53, 617978189323374364429952747830040240881408490672205332480), (54, 1356050609574686646833602233010742948342004290672360685568), (55, 2033192588513026549188533840371844809701591602518166601728)]⟩, .base⟩)]

private theorem hEC_365 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9924 ecItem_365 = true := by
  decide +kernel

@[expose] def ecItem_366 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(246, 2, ⟨56, 55, [5], [4], [3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_366 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9925 ecItem_366 = true := by
  decide +kernel

@[expose] def ecItem_367 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(52, 2, ⟨5, 52, [48], [3, 4, 12, 13, 44, 45], [5, 14, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[14, 46, 47, 48, 49, 51, 53, 54, 55, 56], [(14, 5131966384566162752765050218188610451652819720724778319872), (46, 55127144810765519266106174844808250977554456046699806720), (47, 555945370735727951164514668977735378934242453974390145024), (48, 1142283162499063011671641085242134687521818185261499023360), (49, 1367731931153633831385417469650247124468695790532381638656), (51, 1875580986950789305832641475006688474580751455027271303168), (53, 616878631124092820092078059182789213782328287910684524544), (54, 1361138088028105389357284852432068513944470667497379463168), (55, 2003141797267922291431297921303287662178673390534495567872), (56, 2213298497237534742311265084231067839279337783073727053824)]⟩, .base⟩)]

private theorem hEC_367 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9926 ecItem_367 = true := by
  decide +kernel

@[expose] def ecItem_368 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(162, 2, ⟨30, 32, [33], [4, 10, 29, 31], [30, 33, 34, 35], false, true, false, none, .direct (2786001114574540635586714008312946657271225377971476407987634207785097661) (310046969523413573924446726991723079835547235751462725977)⟩)]

private theorem hEC_368 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9927 ecItem_368 = true := by
  decide +kernel

@[expose] def ecItem_369 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(137, 3, ⟨23, 22, [25], [3, 7, 24], [23, 25, 26, 27, 28], false, true, false, none, .direct (5481002969037045763245121430031540023139488154038873539101276982244721035) (144068230018503049175762277714)⟩)]

private theorem hEC_369 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9928 ecItem_369 = true := by
  decide +kernel

@[expose] def ecItem_370 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(86, 4, ⟨11, 4, [38], [10], [11, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (162917453638120454151443055459577600941080759079843086137374433338691244872) (8380953309702494558031389316686800093)⟩)]

private theorem hEC_370 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9929 ecItem_370 = true := by
  decide +kernel

@[expose] def ecItem_371 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(56, 3, ⟨5, 56, [44], [3, 4], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55], [(12, 177766343898478861720978585120708998710014979869912222666850304), (13, 157253622460924784011112995140246998156270041161867479258120241283072), (14, 384643733865651664647408374415951986141060047842158758889455032991744), (44, 112095340853593722292397093257042671098182753779427555333590646521856), (45, 112543721243182666423683944102011087596293517001198090528530341298176), (46, 166671964501911970597379545830409322279493050898002168430191032926208), (47, 143321451564565508711466518032977715805253252129537094540114345852928), (48, 159048316735683995794373128420815443504303816079700798669573261885440), (49, 153439845151304031671598830448415259452953819088463337618733371752448), (51, 257393536940221643583957012002523832891141948630955752356069651775488), (52, 298804121079717659467151651123443179129226729408736672578372634673152), (53, 190736031157344010414282659897240405370165463373974266030418387009536), (54, 230707763421094815593309049427513376138000908527331939122584108400640), (55, 260472090053190901101043818849295215720435276587721233054092190810112)]⟩, .base⟩)]

private theorem hEC_371 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9930 ecItem_371 = true := by
  decide +kernel

@[expose] def ecItem_372 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(167, 3, ⟨31, 30, [35], [4, 9], [10, 11, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (485267735522373925695974004830336250646668568970769691718417512521) (0)⟩)]

private theorem hEC_372 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9931 ecItem_372 = true := by
  decide +kernel

@[expose] def ecItem_373 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(3, 1, ⟨3, 5, [20], [4, 6], [3, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_373 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9932 ecItem_373 = true := by
  decide +kernel

@[expose] def ecItem_374 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(20, 3, ⟨4, 2, [34], [3, 5, 9], [4, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .base⟩)]

private theorem hEC_374 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9933 ecItem_374 = true := by
  decide +kernel

@[expose] def ecItem_375 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(180, 1, ⟨36, 37, [11], [4, 10], [11, 36, 38, 41, 42], false, true, false, none, .direct (37244346838664346649782999560965700918560588016552244739614888828251566999373) (112815450410556541970632416247874775961)⟩)]

private theorem hEC_375 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9934 ecItem_375 = true := by
  decide +kernel

@[expose] def ecItem_376 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(152, 2, ⟨27, 24, [23], [3, 7], [8, 22, 23, 25, 26, 27, 28], false, true, false, none, .direct (202208815788872548115311961778756964054510840000311298541265667197887521) (0)⟩)]

private theorem hEC_376 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9935 ecItem_376 = true := by
  decide +kernel

@[expose] def ecItem_377 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(119, 3, ⟨17, 16, [21], [3, 6], [7, 8, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (484421317003987946287538879940791882100726873746019665180619258161) (0)⟩)]

private theorem hEC_377 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9936 ecItem_377 = true := by
  decide +kernel

@[expose] def ecItem_378 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(59, 4, ⟨6, 7, [15], [3], [6, 15, 16, 17, 18, 19, 20, 21], false, true, false, none, .direct (86703092031397730014444773138625742422673723172848484431441726012635) (0)⟩)]

private theorem hEC_378 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9937 ecItem_378 = true := by
  decide +kernel

@[expose] def ecItem_379 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(166, 4, ⟨31, 29, [34], [4, 9], [10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (24725432862745370568239399850076498338270490428516456559697589116) (0)⟩)]

private theorem hEC_379 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9938 ecItem_379 = true := by
  decide +kernel

@[expose] def ecItem_380 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(237, 1, ⟨52, 14, [50], [5, 13], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (160332780689848479095523637432438740670541400895378819596544476570229853031) (16217256053372265873578820213677062)⟩)]

private theorem hEC_380 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9939 ecItem_380 = true := by
  decide +kernel

@[expose] def ecItem_381 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(124, 3, ⟨18, 19, [17], [3], [6, 7, 8, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (79605132784926759184511881768546088372944488032845397051148852173249375) (0)⟩)]

private theorem hEC_381 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9940 ecItem_381 = true := by
  decide +kernel

@[expose] def ecItem_382 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(43, 8, ⟨5, 13, [45], [3, 4], [5, 12, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_382 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9941 ecItem_382 = true := by
  decide +kernel

@[expose] def ecItem_383 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(21, 1, ⟨4, 3, [30], [5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 171408040287298519739976721315806838541811398997886419368673280), (10, 149954323105551252317199640556149358369589974407512368035050494623744), (11, 364890919580350905597850032455061560242269063803327958401134268252160), (30, 114796958496937602949870768717030186644527684696195671471723028414464), (31, 110949460924910819688682452042575813103095959613636633490376424947712), (32, 176537284594502566213138178392775484575474829692059888288799605653504), (33, 147313269970251957528284385895967461217431580592362134083196178923520), (34, 154050879621480663598996556774876274480274214333499766522251682250752), (35, 150541484519698098888678781475623609238786217197014871211753145892864), (37, 262600338896085691014212593724477347982628332108675014053194394238976), (38, 308141699057540144247320352214087453759048899145727501783223507091456), (39, 201035070741804220303421658873967368268221366302398733907972719640576), (40, 240860050746851326090709884790128502486654928715081237645357033193472), (41, 274932778134641914990962273041066301063474120465319606395541588541440), (42, 287967849071805738593100619538687054353790249778684661457959226703872)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_383 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9942 ecItem_383 = true := by
  decide +kernel

@[expose] def ecItem_384 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(237, 1, ⟨52, 14, [51], [5, 13], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (42928786157352011207962838961008511987701891831630935747543636306714552) (0)⟩)]

private theorem hEC_384 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9943 ecItem_384 = true := by
  decide +kernel

@[expose] def ecItem_385 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(166, 4, ⟨31, 29, [9], [4], [9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (6960972630235256438223221376466231695716718173812777041776403151621325404001) (257338280190156995857276272338649327136981233277369521290547718906430)⟩)]

private theorem hEC_385 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9944 ecItem_385 = true := by
  decide +kernel

@[expose] def ecItem_386 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(3, 1, ⟨3, 5, [21], [4, 6], [3, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_386 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9945 ecItem_386 = true := by
  decide +kernel

@[expose] def ecItem_387 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(19, 0, ⟨4, 1, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 179353571313455325607388369954978981252850459254177786673233920), (10, 159328088457621787417386623985897511029469587844314100830465872101376), (11, 389975499844393298957044176664851235812532083758675744845933565706240), (30, 115302152667564131200093233978204678488457526962852097520940554911744), (31, 112615877117206993668924881153402343451523245157299919634017242054656), (32, 168538646931878150451359315466102005104424034681302081179725248593920), (33, 147500670024740513885678694579959628982701629364933422799299467542528), (34, 160388245166121106898168634487476409904878923568184175328977020256256), (35, 153865407950428704700808844764712158093170875903876391086245783011328), (37, 253554799789376000628721306296145472638482633291533334354326361997312), (38, 292657690999658250905403881885564179926134289977634065484400543399936), (39, 197030448924990959811049170019485764516303615701143741115975147192320), (40, 224953947326284894518226768394002628991043068874689881322482829361152), (41, 269125362610510446802972722310864634366123732971142549225223990804480), (42, 278633836015159828061320840664721923773277268660846032884254078140416)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_387 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9946 ecItem_387 = true := by
  decide +kernel

@[expose] def ecItem_388 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(114, 2, ⟨16, 18, [15], [3, 6, 17], [7, 8, 15, 16, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (38903263242359935048455793069046420914834296827965406110804233715563183273) (0)⟩)]

private theorem hEC_388 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9947 ecItem_388 = true := by
  decide +kernel

@[expose] def ecItem_389 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(122, 1, ⟨18, 7, [16], [3, 6, 17], [15, 16, 18, 19, 20, 21], false, true, false, none, .direct (9620716736831409083493000124688869840081406595782807902450792299566598983388) (514729336913985135670696738243314384271569329737220225318284)⟩)]

private theorem hEC_389 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9948 ecItem_389 = true := by
  decide +kernel

@[expose] def ecItem_390 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(57, 5, ⟨6, 1, [17], [3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (2682761073298359938858622439411903819426857118603821454922008482103223) (0)⟩)]

private theorem hEC_390 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9949 ecItem_390 = true := by
  decide +kernel

@[expose] def ecItem_391 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(34, 10, ⟨4, 39, [10], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42], [(9, 169107642076292970966933186449743587155978108197970601989636096), (10, 147652329854631914099500583342753275992829873565902076210657988968448), (11, 365099870165273825979349527903804889633020844298222541291758429405184), (30, 116158725672239914912594951106958283403311216057112996763545030885376), (31, 109803749327661158913641441627067788612363655268244714919822754840576), (32, 177772324562864551467016915460405992339429895177194877703791973498880), (33, 149015638066098171044562975054019889190451879416190386486179652435968), (34, 151726044462997298140166703539727009276415788703175386417638760513536), (35, 148793028357203083023870251738444670627575399856153566556552471511040), (37, 262353121232874281878313433112191241142216566455117799643086852194304), (38, 308638821341419419011400461258776040433573452282022838083422011785216), (40, 241945046167803504161822545726261028817142705733779097147985016913920), (41, 277680815039743956300807342496235519721727720108659079553026109734912), (42, 290524968455601070403715740586006187441755025538536834866843228307456)]⟩, .base⟩)]

private theorem hEC_391 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9950 ecItem_391 = true := by
  decide +kernel

@[expose] def ecItem_392 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(72, 2, ⟨8, 22, [24], [3, 7], [8, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (184082771959017974885337647719000336912143397065462126238901481973904145221) (1427575226763574444500776696675407010)⟩)]

private theorem hEC_392 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9951 ecItem_392 = true := by
  decide +kernel

@[expose] def ecItem_393 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(5, 11, ⟨3, 7, [17], [4, 5], [3, 6, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .base⟩)]

private theorem hEC_393 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9952 ecItem_393 = true := by
  decide +kernel

@[expose] def ecItem_394 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(10, 13, ⟨3, 19, [17], [4, 5], [3, 6, 7, 8, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 20, 21, 23, 24, 25, 26, 27, 28], [(6, 178409302754591619143963230901363888618671485245883627213946880), (7, 158103780491241448559962635302269469040268326530307365912854610837504), (8, 385936039514797673854356455626749097936014873032564565175041402077184), (16, 113017253475921045549407403029467371391995912477159563423285405286400), (17, 112847380244546348736805657410225401169178185137984234530363727151104), (18, 167131477146067348919050946710151586045432668440380441148134204112896), (20, 159721994678683835023301926394313714063071484725989594227006318313472), (21, 153918806825580996297850380320816764783610257760179207689997712883712), (23, 258178702526063157912947845144456982557185956251704118762650071990272), (24, 299368794376371823828876055396902059062550638142211891559552079888384), (25, 192593114558075209456465734176011067455075019179365161817733330894848), (26, 231311332730735047088848034350440370403194501554681842076344500879360), (27, 263006794361264603293311219604538639796507446589625979630295135027200), (28, 271858473911065630741206968471520449090593656361145219228671892520960)]⟩, .base⟩)]

private theorem hEC_394 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9953 ecItem_394 = true := by
  decide +kernel

@[expose] def ecItem_395 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(125, 1, ⟨19, 18, [3], [4], [3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (18339364786353502813321917818311280891507837653717690254764330534756433735247) (0)⟩)]

private theorem hEC_395 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9954 ecItem_395 = true := by
  decide +kernel

@[expose] def ecItem_396 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(181, 2, ⟨36, 38, [37], [4, 10], [11, 36, 37, 39, 40, 41, 42], false, true, false, none, .direct (152195706332215620435449193348604675624070741673222198646452122928325332) (0)⟩)]

private theorem hEC_396 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9955 ecItem_396 = true := by
  decide +kernel

@[expose] def ecItem_397 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(9, 12, ⟨3, 18, [17], [4, 5], [3, 6, 7, 8, 15, 16, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 19, 20, 21, 23, 24, 25, 26, 27, 28], [(6, 173613761790652489021146987638223572834048969806330129398366208), (7, 152538126385947336485440490046936516657296353362961615295358349344768), (8, 371198742157048131677956999893579223434086421510412363473147519827968), (16, 113122053076458579559691896773421517989661427402201127538539133665280), (17, 111715941263755648962826147105186950275610521487373683973431828152320), (19, 145208048349447847265843462839279727832868631507387913043980163481600), (20, 155825474324528471385531920720939626252447093551976665768344076419072), (21, 151769330380808738125409021459437841156184988102070160929746315116544), (23, 262519299555634949831819347817356994869801647487317586804116551630848), (24, 307157766137663551867180376155827982441631956590735536471041940389888), (25, 198760795522315946782091804055359240108633410679387645789667575463936), (26, 239489504814932872396279934591115178469605061660582221859544721522688), (27, 271758954428883119906934313095397363913565359158730369993360252338176), (28, 284947658428750940263248396769896953993766214014824990342956556746752)]⟩, .base⟩)]

private theorem hEC_397 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9956 ecItem_397 = true := by
  decide +kernel

@[expose] def ecItem_398 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(144, 3, ⟨24, 23, [22], [3, 7], [8, 22, 24, 27, 28], false, true, false, none, .direct (42082290726759414606699087937126906883714840665179768731824135836421960092) (0)⟩)]

private theorem hEC_398 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9957 ecItem_398 = true := by
  decide +kernel

@[expose] def ecItem_399 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(7, 14, ⟨3, 16, [17], [4, 5], [3, 6, 7, 8, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [(6, 178154789352368269741805477160596644478530622031197547855347712), (7, 159737047978298173373090864226941660963993089227158468659163336540160), (8, 390679147665772691060156966624963632310007232550894265295608968380416), (17, 112147047400274896065272534048301964594475517057059804655185414848512), (18, 170509320258172456581789470761364104808998418912197231056577955364864), (19, 148712822135949251318045681734702127125272360397369135550101257715712), (20, 160238236968250415206317115640974426261509367316855276270587880669184), (21, 153361784029898517789131576611686866844843351409305324408664561287168), (23, 252025196832636368554237310818890769189499515374371168155128565858304), (24, 290423429616337800364092326542621967662392261958760269109113288392704), (25, 198933625623301469678032429351983657167319268182625142364373298184192), (26, 224816295229811454820639983148733295305244709642950730923995148845056), (27, 271721996423660448199020139662392118506240096458842896035760167714816), (28, 281560797485251409334869028212000839886926673487304271453734702153728)]⟩, .base⟩)]

private theorem hEC_399 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9958 ecItem_399 = true := by
  decide +kernel

theorem hEdgeClauseChunk_7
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
    ∀ j, 9909 ≤ j → j < 9959 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9909 + (j - 9909) := by omega
  have hlt : j - 9909 < 50 := by omega
  rw [hsub]
  exact match j - 9909, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9909 ecItem_350 hEC_350 9909 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9910 ecItem_351 hEC_351 9910 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9911 ecItem_352 hEC_352 9911 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9912 ecItem_353 hEC_353 9912 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9913 ecItem_354 hEC_354 9913 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9914 ecItem_355 hEC_355 9914 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9915 ecItem_356 hEC_356 9915 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9916 ecItem_357 hEC_357 9916 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9917 ecItem_358 hEC_358 9917 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9918 ecItem_359 hEC_359 9918 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9919 ecItem_360 hEC_360 9919 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9920 ecItem_361 hEC_361 9920 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9921 ecItem_362 hEC_362 9921 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9922 ecItem_363 hEC_363 9922 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9923 ecItem_364 hEC_364 9923 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9924 ecItem_365 hEC_365 9924 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9925 ecItem_366 hEC_366 9925 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9926 ecItem_367 hEC_367 9926 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9927 ecItem_368 hEC_368 9927 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9928 ecItem_369 hEC_369 9928 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9929 ecItem_370 hEC_370 9929 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9930 ecItem_371 hEC_371 9930 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9931 ecItem_372 hEC_372 9931 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9932 ecItem_373 hEC_373 9932 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9933 ecItem_374 hEC_374 9933 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9934 ecItem_375 hEC_375 9934 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9935 ecItem_376 hEC_376 9935 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9936 ecItem_377 hEC_377 9936 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9937 ecItem_378 hEC_378 9937 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9938 ecItem_379 hEC_379 9938 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9939 ecItem_380 hEC_380 9939 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9940 ecItem_381 hEC_381 9940 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9941 ecItem_382 hEC_382 9941 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9942 ecItem_383 hEC_383 9942 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9943 ecItem_384 hEC_384 9943 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9944 ecItem_385 hEC_385 9944 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9945 ecItem_386 hEC_386 9945 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9946 ecItem_387 hEC_387 9946 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9947 ecItem_388 hEC_388 9947 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9948 ecItem_389 hEC_389 9948 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9949 ecItem_390 hEC_390 9949 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9950 ecItem_391 hEC_391 9950 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9951 ecItem_392 hEC_392 9951 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9952 ecItem_393 hEC_393 9952 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9953 ecItem_394 hEC_394 9953 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9954 ecItem_395 hEC_395 9954 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9955 ecItem_396 hEC_396 9955 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9956 ecItem_397 hEC_397 9956 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9957 ecItem_398 hEC_398 9957 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9958 ecItem_399 hEC_399 9958 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220TwinPeak

end
