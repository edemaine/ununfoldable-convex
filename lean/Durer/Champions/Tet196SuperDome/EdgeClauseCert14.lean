module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_700 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [43], [3, 4, 8, 45], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_700 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11583 ecItem_700 = true := by
  decide +kernel

@[expose] def ecItem_701 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [37, 42], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 48, 50], [(37, 2393008259423834007282909184), (38, 2551454876529110726687588352), (40, 2546975840734073118485643264), (41, 3113739232454625397242331136), (43, 3117508546202374314546692096), (44, 2842610508212059466203398144), (45, 3374683417584733011572686848), (48, 2859890884212644333192478720), (50, 2861014043036790004415201280)]⟩, .base⟩)]

private theorem hEC_701 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11584 ecItem_701 = true := by
  decide +kernel

@[expose] def ecItem_702 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 10, ⟨4, 27, [36], [3, 5, 7], [4, 23, 24, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 29, 30, 31, 33, 34, 36], [(23, 477323335325346431579979776), (24, 642484615385598599922450432), (26, 637774228097577904072818688), (29, 1250804602989910440649162752), (30, 1004156170030071143764852736), (31, 1101258117346857009197088768), (33, 1096766669347144520479801344), (34, 1334919529370423457151451136), (36, 1338129959361419433283158016)]⟩, .base⟩)]

private theorem hEC_702 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11585 ecItem_702 = true := by
  decide +kernel

@[expose] def ecItem_703 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(9, 414361506407587885982154752), (10, 541769316121748091013431296), (12, 544438161902270111046172672), (13, 1195556406311977312489308160), (15, 1194364170995657297274863616), (16, 863723691499882300120760320), (17, 891713507873557088084951040), (19, 886630864564236167189364736), (20, 911774895530229907983433728), (22, 912040073675082465319845888)]⟩, .base⟩)]

private theorem hEC_703 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11586 ecItem_703 = true := by
  decide +kernel

@[expose] def ecItem_704 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_704 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11587 ecItem_704 = true := by
  decide +kernel

@[expose] def ecItem_705 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [45], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_705 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11588 ecItem_705 = true := by
  decide +kernel

@[expose] def ecItem_706 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [43], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_706 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11589 ecItem_706 = true := by
  decide +kernel

@[expose] def ecItem_707 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [40], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_707 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11590 ecItem_707 = true := by
  decide +kernel

@[expose] def ecItem_708 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [41, 49], [3, 4, 8, 37, 38, 40, 42, 44, 48], [5, 41, 43, 45, 46, 49, 50], false, true, false, some ⟨[41, 43, 45, 50], [(41, 209949030149086972058009600), (43, 210619630383229085704781824), (45, 347832642625466369755316224), (50, 217877640480452446596890624)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_708 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11591 ecItem_708 = true := by
  decide +kernel

@[expose] def ecItem_709 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 6, ⟨7, 35, [34], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_709 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11592 ecItem_709 = true := by
  decide +kernel

@[expose] def ecItem_710 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 8, ⟨6, 16, [9], [3], [6, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22], false, true, false, none, .direct (20521482957059718392466981542266) (841443984574911131767913403064)⟩)]

private theorem hEC_710 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11593 ecItem_710 = true := by
  decide +kernel

@[expose] def ecItem_711 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [20], [4, 5], [3, 6, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 2833259651070849515968790528), (9, 5190325750538063701804417453916160), (12, 4978200734291770741925969796268032), (13, 3129561782916482898259475263651840), (15, 3131522014592755816507685189189632), (16, 7045281763003543139212541225336832), (17, 7005531093553946128326405444861952), (19, 6993278871124275058008766264901632), (20, 3837403035350043032623528045182976), (22, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_711 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11594 ecItem_711 = true := by
  decide +kernel

@[expose] def ecItem_712 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [17], [4, 5, 6], [3, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_712 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11595 ecItem_712 = true := by
  decide +kernel

@[expose] def ecItem_713 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 11, ⟨3, 10, [22], [4, 5, 6], [3, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 12, 13, 15, 16, 17, 19, 20, 22], [(9, 413289062656174178799976448), (12, 542631776119344608416104448), (13, 1194140131014217143538417664), (15, 1192739978695508875731271680), (16, 860922436825084633366396928), (17, 886946722570854711993303040), (19, 881852540456439827904069632), (20, 911151219525807598320222208), (22, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_713 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11596 ecItem_713 = true := by
  decide +kernel

@[expose] def ecItem_714 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 3, ⟨44, 50, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], false, true, false, none, .direct (169267616907257989325805650124339843660) (2132268886114445022995709860898965699)⟩)]

private theorem hEC_714 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11597 ecItem_714 = true := by
  decide +kernel

@[expose] def ecItem_715 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 1, ⟨8, 37, [44], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (24808130780476221096991048856221) (166322254609268566421761745)⟩)]

private theorem hEC_715 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11598 ecItem_715 = true := by
  decide +kernel

@[expose] def ecItem_716 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨8, 41, [44], [5], [8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (54285742446158675060770279699372) (0)⟩)]

private theorem hEC_716 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11599 ecItem_716 = true := by
  decide +kernel

@[expose] def ecItem_717 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 8, ⟨3, 15, [9], [4, 5, 14], [3, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 13, 16, 17, 19, 20, 22], [(6, 3351324124962364073642557440), (9, 5693454558014098008341024610451456), (10, 5622277047742572281161829064900608), (12, 5585533299799562259732342008446976), (13, 3109944754201582416970950144688128), (16, 6991410324985795672482668320129024), (17, 6935329101601979146257710129872896), (19, 6923257244945082216460400929538048), (20, 3809499899523213907037380218454016), (22, 3807804734318875416949095730774016)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_717 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11600 ecItem_717 = true := by
  decide +kernel

@[expose] def ecItem_718 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 8, ⟨3, 15, [9], [4, 5, 6, 13], [3, 9, 10, 11, 12, 14, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 16, 17, 19, 20, 22], [(9, 2228686682748388414677057536), (10, 2405955162260144180797898752), (12, 2401184468650810995474694144), (16, 2693354532969515593418932224), (17, 2781577257881806384972955648), (19, 2777052044332937852680667136), (20, 2973176112160871431637303296), (22, 2975875148014762392320737280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_718 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11601 ecItem_718 = true := by
  decide +kernel

@[expose] def ecItem_719 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [15], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_719 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11602 ecItem_719 = true := by
  decide +kernel

@[expose] def ecItem_720 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 12, ⟨4, 23, [27], [3, 5], [4, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(7, 1248586409281363758918139904), (24, 5598575654961342805159118330920960), (26, 5562070911101163068317956202037248), (27, 3116134685264998522193907596394496), (29, 3119195548493085135297347850338304), (30, 7007930737259068647063736423546880), (31, 6956183049535228689509728988954624), (33, 6944059396890576763019532557090816), (34, 3818114632494728037101804854444032), (36, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_720 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11603 ecItem_720 = true := by
  decide +kernel

@[expose] def ecItem_721 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [12], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_721 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11604 ecItem_721 = true := by
  decide +kernel

@[expose] def ecItem_722 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [15], [4, 5, 6, 16], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, none, .base⟩)]

private theorem hEC_722 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11605 ecItem_722 = true := by
  decide +kernel

@[expose] def ecItem_723 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [45], [3, 4, 8], [5, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_723 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11606 ecItem_723 = true := by
  decide +kernel

@[expose] def ecItem_724 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [47], [3, 4, 8], [5, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 40, 41, 43, 44, 45, 47, 48, 50], [(37, 413289062656174178799976448), (40, 542631776119344608416104448), (41, 1194140131014217143538417664), (43, 1192739978695508875731271680), (44, 860922436825084633366396928), (45, 886946722570854711993303040), (47, 881852540456439827904069632), (48, 911151219525807598320222208), (50, 911485201887333589884862464)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_724 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11607 ecItem_724 = true := by
  decide +kernel

@[expose] def ecItem_725 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 0, ⟨5, 1, [43], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_725 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11608 ecItem_725 = true := by
  decide +kernel

@[expose] def ecItem_726 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [13], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 1248586409281363758918139904), (10, 5598575654961342805159118330920960), (12, 5562070911101163068317956202037248), (13, 3116134685264998522193907596394496), (15, 3119195548493085135297347850338304), (16, 7007930737259068647063736423546880), (17, 6956183049535228689509728988954624), (19, 6944059396890576763019532557090816), (20, 3818114632494728037101804854444032), (22, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_726 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11609 ecItem_726 = true := by
  decide +kernel

@[expose] def ecItem_727 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [21], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 10, 12, 13, 15, 16, 17, 19, 20, 22], [(6, 1248586409281363758918139904), (10, 5598575654961342805159118330920960), (12, 5562070911101163068317956202037248), (13, 3116134685264998522193907596394496), (15, 3119195548493085135297347850338304), (16, 7007930737259068647063736423546880), (17, 6956183049535228689509728988954624), (19, 6944059396890576763019532557090816), (20, 3818114632494728037101804854444032), (22, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_727 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11610 ecItem_727 = true := by
  decide +kernel

@[expose] def ecItem_728 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [48], [3, 4, 41, 42, 44, 49], [5, 8, 37, 38, 39, 43, 45, 46, 47, 48, 50], false, true, false, some ⟨[8, 37, 38, 43, 45, 47, 48, 50], [(8, 1613934863493211457260093440), (37, 5189061679831567240305816956305408), (38, 5533716728898973503973326053179392), (43, 3130618722665476364641670399000576), (45, 7001524818779865122488564838301696), (47, 6989283459382669812558506076667904), (48, 3835914623766330470593649086300160), (50, 3834773473154672715753650625970176)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_728 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11611 ecItem_728 = true := by
  decide +kernel

@[expose] def ecItem_729 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 9, ⟨4, 7, [36], [3, 5], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 33, 34, 36], [(23, 520768363009527091040354304), (24, 684418524219560264462237696), (26, 678936924968658068001783808), (27, 1252237341363939291701444608), (29, 1250680334461640093590355968), (30, 1102406218317304389890473984), (31, 1202854830058415492335403008), (33, 1198100562595451139751149568), (34, 1388910440483044002491269120), (36, 1392369669389716614646071296)]⟩, .base⟩)]

private theorem hEC_729 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11612 ecItem_729 = true := by
  decide +kernel

@[expose] def ecItem_730 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 1, ⟨7, 23, [4], [3, 5], [4, 7, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[4, 27, 28, 30, 34, 35], [(4, 3015940786863842543655714816), (27, 100019126419787057278549166864296050688), (28, 100239312772650432421628018551735451648), (30, 59304982391701071422816903190368223232), (34, 92479665050133099275774477495984717824), (35, 92399160914402842054755903194565443584)]⟩, .direct (251943691191474055005114761088034488603) (47827870454290231118317608861818831471)⟩)]

private theorem hEC_730 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11613 ecItem_730 = true := by
  decide +kernel

@[expose] def ecItem_731 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 5, ⟨7, 34, [30], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .direct (44212384063727140741517610764123) (0)⟩)]

private theorem hEC_731 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11614 ecItem_731 = true := by
  decide +kernel

@[expose] def ecItem_732 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 6, ⟨6, 20, [21], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .direct (1923662914894014146412537735004) (0)⟩)]

private theorem hEC_732 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11615 ecItem_732 = true := by
  decide +kernel

@[expose] def ecItem_733 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [41], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_733 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11616 ecItem_733 = true := by
  decide +kernel

@[expose] def ecItem_734 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [43], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_734 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11617 ecItem_734 = true := by
  decide +kernel

@[expose] def ecItem_735 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 0, ⟨6, 0, [13], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (36018845769179899314536578206) (0)⟩)]

private theorem hEC_735 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11618 ecItem_735 = true := by
  decide +kernel

@[expose] def ecItem_736 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 0, ⟨6, 0, [21], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (27865007755960254486528003045) (0)⟩)]

private theorem hEC_736 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11619 ecItem_736 = true := by
  decide +kernel

@[expose] def ecItem_737 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [13], [4, 5, 14, 21], [3, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 20, 22], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 19, 20, 22], [(6, 2685257937204232610750922752), (9, 5189061993163494505505909173649408), (10, 5533717218748046147388121976668160), (13, 3128558496755110704365663839846400), (15, 3130619281295760914359875427893248), (16, 7042372949812542394474990772682752), (17, 7001524951997329000915779979313152), (19, 6989283591913342962377440901464064), (20, 3835915097983969991947820776554496), (22, 3834773947507991498534469888901120)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_737 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11620 ecItem_737 = true := by
  decide +kernel

@[expose] def ecItem_738 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [23], [3, 5, 7, 34], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 33], [(23, 2198315281488664542639554560), (24, 2358015463547888788396048384), (26, 2352707235559013325234765824), (27, 2924822371432049935862726656), (29, 2922988339878193279338020864), (30, 2798088237651751957751136256), (31, 2900847234388044289071382528), (33, 2896126238556021833989095424)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_738 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11621 ecItem_738 = true := by
  decide +kernel

@[expose] def ecItem_739 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [16], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_739 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11622 ecItem_739 = true := by
  decide +kernel

@[expose] def ecItem_740 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [37], [3, 4, 42], [5, 8, 37, 38, 39, 40, 41, 43, 44, 45, 46, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 45, 48, 50], [(8, 3066036538759832511342182400), (37, 4861780528274279154784557303070720), (38, 4686324634672035466710327159160832), (40, 4648558542102546365371045646434304), (41, 2957890398762805509388506595590144), (43, 2948663745417598233886154834313216), (44, 6729990104543643142063157969682432), (45, 7503598726764470360370364891004928), (48, 3655122251545807122802191166865408), (50, 3658486083017226039038573971243008)]⟩, .base⟩)]

private theorem hEC_740 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11623 ecItem_740 = true := by
  decide +kernel

@[expose] def ecItem_741 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [20], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_741 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11624 ecItem_741 = true := by
  decide +kernel

@[expose] def ecItem_742 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_742 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11625 ecItem_742 = true := by
  decide +kernel

@[expose] def ecItem_743 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [12], [4, 5, 6, 16], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, none, .base⟩)]

private theorem hEC_743 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11626 ecItem_743 = true := by
  decide +kernel

@[expose] def ecItem_744 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 6, ⟨3, 6, [12], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_744 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11627 ecItem_744 = true := by
  decide +kernel

@[expose] def ecItem_745 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 12, ⟨3, 2, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_745 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11628 ecItem_745 = true := by
  decide +kernel

@[expose] def ecItem_746 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 9, ⟨3, 9, [12], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_746 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11629 ecItem_746 = true := by
  decide +kernel

@[expose] def ecItem_747 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 5, ⟨6, 3, [21], [], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (573498709921330055820123666804) (0)⟩)]

private theorem hEC_747 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11630 ecItem_747 = true := by
  decide +kernel

@[expose] def ecItem_748 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [6], [4, 5], [3, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[6, 9, 10, 12, 15, 16, 17, 19, 20, 22], [(6, 5375951966871163682712190976), (9, 5696567347982777831893409105707008), (10, 5626455014809110613520066149351424), (12, 5589668672149479031885648105570304), (15, 3953531591031114797071126186950656), (16, 6988237282505398876333773177225216), (17, 6931368982019227937396108122128384), (19, 6919306841444638886243187344539648), (20, 3807842160413768403812602836156416), (22, 3806118344327369293881065217196032)]⟩, .direct (22454793597212375571144902446038295) (16750649154221849364961235778359841)⟩)]

private theorem hEC_748 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11631 ecItem_748 = true := by
  decide +kernel

@[expose] def ecItem_749 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [12], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_749 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11632 ecItem_749 = true := by
  decide +kernel

theorem hEdgeClauseChunk_14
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
    ∀ j, 11583 ≤ j → j < 11633 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11583 + (j - 11583) := by omega
  have hlt : j - 11583 < 50 := by omega
  rw [hsub]
  exact match j - 11583, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11583 ecItem_700 hEC_700 11583 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11584 ecItem_701 hEC_701 11584 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11585 ecItem_702 hEC_702 11585 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11586 ecItem_703 hEC_703 11586 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11587 ecItem_704 hEC_704 11587 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11588 ecItem_705 hEC_705 11588 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11589 ecItem_706 hEC_706 11589 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11590 ecItem_707 hEC_707 11590 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11591 ecItem_708 hEC_708 11591 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11592 ecItem_709 hEC_709 11592 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11593 ecItem_710 hEC_710 11593 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11594 ecItem_711 hEC_711 11594 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11595 ecItem_712 hEC_712 11595 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11596 ecItem_713 hEC_713 11596 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11597 ecItem_714 hEC_714 11597 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11598 ecItem_715 hEC_715 11598 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11599 ecItem_716 hEC_716 11599 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11600 ecItem_717 hEC_717 11600 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11601 ecItem_718 hEC_718 11601 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11602 ecItem_719 hEC_719 11602 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11603 ecItem_720 hEC_720 11603 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11604 ecItem_721 hEC_721 11604 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11605 ecItem_722 hEC_722 11605 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11606 ecItem_723 hEC_723 11606 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11607 ecItem_724 hEC_724 11607 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11608 ecItem_725 hEC_725 11608 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11609 ecItem_726 hEC_726 11609 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11610 ecItem_727 hEC_727 11610 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11611 ecItem_728 hEC_728 11611 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11612 ecItem_729 hEC_729 11612 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11613 ecItem_730 hEC_730 11613 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11614 ecItem_731 hEC_731 11614 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11615 ecItem_732 hEC_732 11615 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11616 ecItem_733 hEC_733 11616 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11617 ecItem_734 hEC_734 11617 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11618 ecItem_735 hEC_735 11618 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11619 ecItem_736 hEC_736 11619 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11620 ecItem_737 hEC_737 11620 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11621 ecItem_738 hEC_738 11621 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11622 ecItem_739 hEC_739 11622 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11623 ecItem_740 hEC_740 11623 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11624 ecItem_741 hEC_741 11624 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11625 ecItem_742 hEC_742 11625 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11626 ecItem_743 hEC_743 11626 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11627 ecItem_744 hEC_744 11627 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11628 ecItem_745 hEC_745 11628 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11629 ecItem_746 hEC_746 11629 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11630 ecItem_747 hEC_747 11630 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11631 ecItem_748 hEC_748 11631 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11632 ecItem_749 hEC_749 11632 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
