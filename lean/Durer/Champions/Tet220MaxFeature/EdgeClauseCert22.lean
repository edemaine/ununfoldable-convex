module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1100 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 35, 36, 38], [3, 5, 7, 25, 26, 27, 28, 31, 33, 34], [4, 29, 30, 32, 35, 36, 37, 38, 39], false, true, false, none, .direct (642907731674926746977457657471435) (176400250579370842364862305215929)⟩)]

private theorem hEC_1100 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8257 ecItem_1100 = true := by
  decide +kernel

@[expose] def ecItem_1101 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 47, 49, 50], [5, 45, 46, 48, 51, 52, 53, 54, 55], false, true, false, none, .direct (642907731674926746977457657471435) (176400250579370842364862305215929)⟩)]

private theorem hEC_1101 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8258 ecItem_1101 = true := by
  decide +kernel

@[expose] def ecItem_1102 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 15, 17, 18], [3, 13, 14, 16, 19, 20, 21, 22, 23], false, true, false, none, .direct (642907731674926746977457657471435) (176400250579370842364862305215929)⟩)]

private theorem hEC_1102 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8259 ecItem_1102 = true := by
  decide +kernel

@[expose] def ecItem_1103 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14, 15, 19], [4, 5, 6, 9, 10, 12, 17, 18, 20, 22], [3, 11, 14, 15, 16, 19, 21, 23, 24], false, true, false, none, .direct (579842802211387259529190896855201) (147041144907515384472470301331882)⟩)]

private theorem hEC_1103 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8260 ecItem_1103 = true := by
  decide +kernel

@[expose] def ecItem_1104 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30, 31, 35], [3, 5, 7, 25, 26, 28, 33, 34, 36, 38], [4, 27, 30, 31, 32, 35, 37, 39, 40], false, true, false, none, .direct (579842802211387259529190896855201) (147041144907515384472470301331882)⟩)]

private theorem hEC_1104 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8261 ecItem_1104 = true := by
  decide +kernel

@[expose] def ecItem_1105 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46, 47, 51], [3, 4, 8, 41, 42, 44, 49, 50, 52, 54], [5, 43, 46, 47, 48, 51, 53, 55, 56], false, true, false, none, .direct (579842802211387259529190896855201) (147041144907515384472470301331882)⟩)]

private theorem hEC_1105 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8262 ecItem_1105 = true := by
  decide +kernel

@[expose] def ecItem_1106 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [11, 14], [4, 5, 6, 9, 10, 12, 15, 17, 18, 19, 20, 22, 23], [3, 11, 14, 16, 21, 24], false, true, false, none, .direct (222465836161469594735477214618953) (56432838919878668611644492539587)⟩)]

private theorem hEC_1106 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8263 ecItem_1106 = true := by
  decide +kernel

@[expose] def ecItem_1107 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [27, 30], [3, 5, 7, 25, 26, 28, 31, 33, 34, 35, 36, 38, 39], [4, 27, 30, 32, 37, 40], false, true, false, none, .direct (222465836161469594735477214618953) (56432838919878668611644492539587)⟩)]

private theorem hEC_1107 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8264 ecItem_1107 = true := by
  decide +kernel

@[expose] def ecItem_1108 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [43, 46], [3, 4, 8, 41, 42, 44, 47, 49, 50, 51, 52, 54, 55], [5, 43, 46, 48, 53, 56], false, true, false, none, .direct (222465836161469594735477214618953) (56432838919878668611644492539587)⟩)]

private theorem hEC_1108 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8265 ecItem_1108 = true := by
  decide +kernel

@[expose] def ecItem_1109 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [4, 8], [3, 41, 42, 43, 44], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 117865559508911081799284920386846720), (8, 4660208717218755179167922387238780928), (47, 3403824028629872641058577279099076608), (48, 3486515868552880307806864584099233792), (49, 4142290417646532989315967468225691648), (50, 3214074458334279853525883750025527296), (51, 3597952070689660042789393887093850112), (53, 3651401499519302477141612487461830656), (55, 3539835497819144020449192163128901632), (56, 3536118992835714619653328205925842944)]⟩, .direct (3572370069867342437112117611142893964) (1475963469215818244948729045942361660)⟩)]

private theorem hEC_1109 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8266 ecItem_1109 = true := by
  decide +kernel

@[expose] def ecItem_1110 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [32], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1110 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8267 ecItem_1110 = true := by
  decide +kernel

@[expose] def ecItem_1111 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [48], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1111 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8268 ecItem_1111 = true := by
  decide +kernel

@[expose] def ecItem_1112 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [16], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1112 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8269 ecItem_1112 = true := by
  decide +kernel

@[expose] def ecItem_1113 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 5, ⟨18, 20, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (169916638114888386346764377197517173534) (298726377317354330102356291700045144)⟩)]

private theorem hEC_1113 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8270 ecItem_1113 = true := by
  decide +kernel

@[expose] def ecItem_1114 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 5, ⟨34, 36, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (169916638114888386346764377197517173534) (298726377317354330102356291700045144)⟩)]

private theorem hEC_1114 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8271 ecItem_1114 = true := by
  decide +kernel

@[expose] def ecItem_1115 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 5, ⟨50, 52, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (169916638114888386346764377197517173534) (298726377317354330102356291700045144)⟩)]

private theorem hEC_1115 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8272 ecItem_1115 = true := by
  decide +kernel

@[expose] def ecItem_1116 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(56, 10, ⟨6, 17, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3833820024249880632073193122349598) (0)⟩)]

private theorem hEC_1116 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8273 ecItem_1116 = true := by
  decide +kernel

@[expose] def ecItem_1117 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 9, ⟨7, 33, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3833820024249880632073193122349598) (0)⟩)]

private theorem hEC_1117 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8274 ecItem_1117 = true := by
  decide +kernel

@[expose] def ecItem_1118 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 9, ⟨8, 49, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3833820024249880632073193122349598) (0)⟩)]

private theorem hEC_1118 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8275 ecItem_1118 = true := by
  decide +kernel

@[expose] def ecItem_1119 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [5], [4, 9, 10], [3, 5, 6, 8, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(5, 119778507491002391677853453304987648), (6, 4738981275342461920601041910936633344), (11, 3819046012957368237988287001917390848), (13, 3793735698493241403439256551206944768), (15, 3555714630908732011494842426867056640), (17, 4058064394669971849954898222008762368), (18, 3175970874043787378036368515333619712), (19, 3635827443069318823596551551506710528), (21, 3670613688673721323831157539045638144), (23, 3457858719836961495542752615285653504), (24, 3468286218524962097658654676960149504)]⟩, .direct (4903178078944897320001525306591008701) (1443659800477813509500736863734008551)⟩)]

private theorem hEC_1119 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8276 ecItem_1119 = true := by
  decide +kernel

@[expose] def ecItem_1120 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [3], [5, 25, 26], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(3, 119801632353304837588113399469834240), (7, 4739009405535046207977631712595148800), (27, 3819073664741081520326554616416174080), (29, 3793763411481956413337889427393871872), (31, 3556024369977750460489986298024558592), (33, 4058087829447246269869750866338119680), (34, 3175994308857314815144401067262869504), (35, 3635855077355372129373908442590216192), (37, 3670641322960595731080723389690675200), (39, 3457882154656696483392517315848306688), (40, 3468309653345100257546894373482921984)]⟩, .direct (4900274830276854700259954430341775949) (1442813442645471122887933355757607542)⟩)]

private theorem hEC_1120 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8277 ecItem_1120 = true := by
  decide +kernel

@[expose] def ecItem_1121 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [4], [3, 41, 42], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(4, 119778507491002391677853453304987648), (8, 4738981275342461920601041910936633344), (43, 3819046012957368237988287001917390848), (45, 3793735698493241403439256551206944768), (47, 3555714630908732011494842426867056640), (49, 4058064394669971849954898222008762368), (50, 3175970874043787378036368515333619712), (51, 3635827443069318823596551551506710528), (53, 3670613688673721323831157539045638144), (55, 3457858719836961495542752615285653504), (56, 3468286218524962687954465035665801216)]⟩, .direct (4903178078944897320001525306591008701) (1443659800477813509500736863734008551)⟩)]

private theorem hEC_1121 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8278 ecItem_1121 = true := by
  decide +kernel

@[expose] def ecItem_1122 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [34], [3, 5, 7, 25, 30, 33, 36], [4, 26, 27, 28, 29, 31, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (2744031739367992955374205274766037) (0)⟩)]

private theorem hEC_1122 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8279 ecItem_1122 = true := by
  decide +kernel

@[expose] def ecItem_1123 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [50], [3, 4, 8, 41, 46, 49, 52], [5, 42, 43, 44, 45, 47, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2744031739367992955374205274766037) (0)⟩)]

private theorem hEC_1123 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8280 ecItem_1123 = true := by
  decide +kernel

@[expose] def ecItem_1124 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [18], [4, 5, 6, 9, 14, 17, 20], [3, 10, 11, 12, 13, 15, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2744031739367992955374205274766037) (0)⟩)]

private theorem hEC_1124 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8281 ecItem_1124 = true := by
  decide +kernel

@[expose] def ecItem_1125 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 56], [(8, 353083174216045355879146908024832), (41, 10435352596782782080453877342142464), (42, 12886267686077472551496076713000960), (43, 9010333038010507562571139934846976), (45, 8806888835913057846515249360928768), (47, 12835787556923639170809448640806912), (48, 11826786132918626354135500534579200), (49, 13761015838666495305527417603358720), (51, 10985748662263577639816414223138816), (53, 11290007382659496605160773934645248), (55, 16562356719798099495898160922886144), (56, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1125 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8282 ecItem_1125 = true := by
  decide +kernel

@[expose] def ecItem_1126 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 19, 21, 23, 24], [(6, 353083174216045355879146908024832), (9, 10435352596782782080453877342142464), (10, 12886267686077472551496076713000960), (11, 9010333038010507562571139934846976), (13, 8806888835913057846515249360928768), (15, 12835787556923639170809448640806912), (16, 11826786132918626354135500534579200), (17, 13761015838666495305527417603358720), (19, 10985748662263577639816414223138816), (21, 11290007382659496605160773934645248), (23, 16562356719798099495898160922886144), (24, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1126 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8283 ecItem_1126 = true := by
  decide +kernel

@[expose] def ecItem_1127 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 35, 37, 39, 40], [(7, 353083174216045355879146908024832), (25, 10435352596782782080453877342142464), (26, 12886267686077472551496076713000960), (27, 9010333038010507562571139934846976), (29, 8806888835913057846515249360928768), (31, 12835787556923639170809448640806912), (32, 11826786132918626354135500534579200), (33, 13761015838666495305527417603358720), (35, 10985748662263577639816414223138816), (37, 11290007382659496605160773934645248), (39, 16562356719798099495898160922886144), (40, 15999269571438260485412683167825920)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1127 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8284 ecItem_1127 = true := by
  decide +kernel

@[expose] def ecItem_1128 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 14, 15, 17, 18], [3, 13, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (550947182135950062637466007956715) (78669279521991145644757743679824)⟩)]

private theorem hEC_1128 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8285 ecItem_1128 = true := by
  decide +kernel

@[expose] def ecItem_1129 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 46, 47, 49, 50], [5, 45, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (550947182135950062637466007956715) (78669279521991145644757743679824)⟩)]

private theorem hEC_1129 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8286 ecItem_1129 = true := by
  decide +kernel

@[expose] def ecItem_1130 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [14, 19, 20, 22], [4, 5, 6, 9, 10, 11, 12, 15, 17, 18], [3, 13, 14, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (649040607365595986386481890136862) (92714076694167376652828050840357)⟩)]

private theorem hEC_1130 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8287 ecItem_1130 = true := by
  decide +kernel

@[expose] def ecItem_1131 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [46, 51, 52, 54], [3, 4, 8, 41, 42, 43, 44, 47, 49, 50], [5, 45, 46, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (649040607365595986386481890136862) (92714076694167376652828050840357)⟩)]

private theorem hEC_1131 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8288 ecItem_1131 = true := by
  decide +kernel

@[expose] def ecItem_1132 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 19, 20, 22], [4, 5, 6, 9, 10, 12, 14, 15, 17, 18], [3, 11, 13, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (697884485672588729506808136042508) (99674026560479641655809399108910)⟩)]

private theorem hEC_1132 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8289 ecItem_1132 = true := by
  decide +kernel

@[expose] def ecItem_1133 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 51, 52, 54], [3, 4, 8, 41, 42, 44, 46, 47, 49, 50], [5, 43, 45, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (697884485672588729506808136042508) (99674026560479641655809399108910)⟩)]

private theorem hEC_1133 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8290 ecItem_1133 = true := by
  decide +kernel

@[expose] def ecItem_1134 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11, 14, 19, 20, 22], [4, 5, 6, 9, 10, 12, 15, 17, 18], [3, 11, 13, 14, 16, 19, 20, 22, 23, 24], false, true, false, none, .direct (795977672558175261236347146442493) (113718820873372441674338558036946)⟩)]

private theorem hEC_1134 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8291 ecItem_1134 = true := by
  decide +kernel

@[expose] def ecItem_1135 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43, 46, 51, 52, 54], [3, 4, 8, 41, 42, 44, 47, 49, 50], [5, 43, 45, 46, 48, 51, 52, 54, 55, 56], false, true, false, none, .direct (795977672558175261236347146442493) (113718820873372441674338558036946)⟩)]

private theorem hEC_1135 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8292 ecItem_1135 = true := by
  decide +kernel

@[expose] def ecItem_1136 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43, 44, 46, 47, 52], [3, 4, 8, 41, 42, 49, 50, 51, 54], [5, 43, 44, 45, 46, 47, 48, 52, 53, 55], false, true, false, none, .direct (622002531874512390220631273574256) (170860535612022884912130311706441)⟩)]

private theorem hEC_1136 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8293 ecItem_1136 = true := by
  decide +kernel

@[expose] def ecItem_1137 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [11, 12, 14, 15, 20], [4, 5, 6, 9, 10, 17, 18, 19, 22], [3, 11, 12, 13, 14, 15, 16, 20, 21, 23], false, true, false, none, .direct (622002531874512390220631273574256) (170860535612022884912130311706441)⟩)]

private theorem hEC_1137 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8294 ecItem_1137 = true := by
  decide +kernel

@[expose] def ecItem_1138 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27, 28, 30, 31, 36], [3, 5, 7, 25, 26, 33, 34, 35, 38], [4, 27, 28, 29, 30, 31, 32, 36, 37, 39], false, true, false, none, .direct (622002531874512390220631273574256) (170860535612022884912130311706441)⟩)]

private theorem hEC_1138 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8295 ecItem_1138 = true := by
  decide +kernel

@[expose] def ecItem_1139 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [44, 46, 47, 52], [3, 4, 8, 41, 42, 43, 49, 50, 51, 54], [5, 44, 45, 46, 47, 48, 52, 53, 55], false, true, false, none, .direct (478024108629617500461706356533235) (131323752282810250483301848125108)⟩)]

private theorem hEC_1139 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8296 ecItem_1139 = true := by
  decide +kernel

@[expose] def ecItem_1140 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [12, 14, 15, 20], [4, 5, 6, 9, 10, 11, 17, 18, 19, 22], [3, 12, 13, 14, 15, 16, 20, 21, 23], false, true, false, none, .direct (478024108629617500461706356533235) (131323752282810250483301848125108)⟩)]

private theorem hEC_1140 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8297 ecItem_1140 = true := by
  decide +kernel

@[expose] def ecItem_1141 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [28, 30, 31, 36], [3, 5, 7, 25, 26, 27, 33, 34, 35, 38], [4, 28, 29, 30, 31, 32, 36, 37, 39], false, true, false, none, .direct (478024108629617500461706356533235) (131323752282810250483301848125108)⟩)]

private theorem hEC_1141 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8298 ecItem_1141 = true := by
  decide +kernel

@[expose] def ecItem_1142 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [45], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1142 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8299 ecItem_1142 = true := by
  decide +kernel

@[expose] def ecItem_1143 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [13], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1143 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8300 ecItem_1143 = true := by
  decide +kernel

@[expose] def ecItem_1144 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [29], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1144 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8301 ecItem_1144 = true := by
  decide +kernel

@[expose] def ecItem_1145 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [23], [4, 5, 17], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(6, 157990289644848670608274906677248), (9, 10122556343592142344182415092613120), (10, 12679454658110402718037487908814848), (11, 8862410843946629715171036782133248), (13, 8641273502041743418761223277117440), (15, 12580193273520718315840967335215104), (16, 11590681337138095880564259319447552), (19, 10837347722277007786656549465751552), (21, 11160778986138820717334256492216320), (23, 16478004819946660369095550436376576), (24, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_1145 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8302 ecItem_1145 = true := by
  decide +kernel

@[expose] def ecItem_1146 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [39], [3, 5, 33], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(7, 157990289644848670608274906677248), (25, 10122556343592142344182415092613120), (26, 12679454658110402718037487908814848), (27, 8862410843946629715171036782133248), (29, 8641273502041743418761223277117440), (31, 12580193273520718315840967335215104), (32, 11590681337138095880564259319447552), (35, 10837347722277007786656549465751552), (37, 11160778986138820717334256492216320), (39, 16478004819946660369095550436376576), (40, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_1146 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8303 ecItem_1146 = true := by
  decide +kernel

@[expose] def ecItem_1147 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [55], [3, 4, 49], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(8, 157990289644848670608274906677248), (41, 10122556343592142344182415092613120), (42, 12679454658110402718037487908814848), (43, 8862410843946629715171036782133248), (45, 8641273502041743418761223277117440), (47, 12580193273520718315840967335215104), (48, 11590681337138095880564259319447552), (51, 10837347722277007786656549465751552), (53, 11160778986138820717334256492216320), (55, 16478004819946660369095550436376576), (56, 15911988756935638111441645922680832)]⟩, .base⟩)]

private theorem hEC_1147 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8304 ecItem_1147 = true := by
  decide +kernel

@[expose] def ecItem_1148 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [50], [3, 4, 8, 41, 46, 49, 52], [5, 42, 43, 44, 47, 48, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (2344368954895948838660802323499954) (0)⟩)]

private theorem hEC_1148 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8305 ecItem_1148 = true := by
  decide +kernel

@[expose] def ecItem_1149 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [18], [4, 5, 6, 9, 14, 17, 20], [3, 10, 11, 12, 15, 16, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (2344368954895948838660802323499954) (0)⟩)]

private theorem hEC_1149 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 8306 ecItem_1149 = true := by
  decide +kernel

theorem hEdgeClauseChunk_22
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
    ∀ j, 8257 ≤ j → j < 8307 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 8257 + (j - 8257) := by omega
  have hlt : j - 8257 < 50 := by omega
  rw [hsub]
  exact match j - 8257, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8257 ecItem_1100 hEC_1100 8257 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8258 ecItem_1101 hEC_1101 8258 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8259 ecItem_1102 hEC_1102 8259 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8260 ecItem_1103 hEC_1103 8260 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8261 ecItem_1104 hEC_1104 8261 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8262 ecItem_1105 hEC_1105 8262 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8263 ecItem_1106 hEC_1106 8263 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8264 ecItem_1107 hEC_1107 8264 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8265 ecItem_1108 hEC_1108 8265 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8266 ecItem_1109 hEC_1109 8266 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8267 ecItem_1110 hEC_1110 8267 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8268 ecItem_1111 hEC_1111 8268 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8269 ecItem_1112 hEC_1112 8269 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8270 ecItem_1113 hEC_1113 8270 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8271 ecItem_1114 hEC_1114 8271 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8272 ecItem_1115 hEC_1115 8272 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8273 ecItem_1116 hEC_1116 8273 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8274 ecItem_1117 hEC_1117 8274 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8275 ecItem_1118 hEC_1118 8275 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8276 ecItem_1119 hEC_1119 8276 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8277 ecItem_1120 hEC_1120 8277 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8278 ecItem_1121 hEC_1121 8278 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8279 ecItem_1122 hEC_1122 8279 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8280 ecItem_1123 hEC_1123 8280 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8281 ecItem_1124 hEC_1124 8281 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8282 ecItem_1125 hEC_1125 8282 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8283 ecItem_1126 hEC_1126 8283 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8284 ecItem_1127 hEC_1127 8284 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8285 ecItem_1128 hEC_1128 8285 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8286 ecItem_1129 hEC_1129 8286 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8287 ecItem_1130 hEC_1130 8287 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8288 ecItem_1131 hEC_1131 8288 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8289 ecItem_1132 hEC_1132 8289 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8290 ecItem_1133 hEC_1133 8290 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8291 ecItem_1134 hEC_1134 8291 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8292 ecItem_1135 hEC_1135 8292 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8293 ecItem_1136 hEC_1136 8293 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8294 ecItem_1137 hEC_1137 8294 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8295 ecItem_1138 hEC_1138 8295 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8296 ecItem_1139 hEC_1139 8296 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8297 ecItem_1140 hEC_1140 8297 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8298 ecItem_1141 hEC_1141 8298 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8299 ecItem_1142 hEC_1142 8299 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8300 ecItem_1143 hEC_1143 8300 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8301 ecItem_1144 hEC_1144 8301 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8302 ecItem_1145 hEC_1145 8302 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8303 ecItem_1146 hEC_1146 8303 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8304 ecItem_1147 hEC_1147 8304 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8305 ecItem_1148 hEC_1148 8305 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 8306 ecItem_1149 hEC_1149 8306 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
