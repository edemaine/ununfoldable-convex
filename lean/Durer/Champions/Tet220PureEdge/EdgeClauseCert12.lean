module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_600 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 40], [(7, 19874735200173909940840412473196544), (25, 157828776705789433795164035124035584), (26, 187266646294178400596739495462699008), (27, 123657009098144523719650786215460864), (29, 124242835293870110943817968117612544), (31, 181178903250469045475487182066024448), (32, 169780043263635074316681966218379264), (33, 270539990743421453796657444044144640), (34, 316007280046756984691471930827472896), (35, 204635472685114940588927083532517376), (37, 207994154723582195179432513495891968), (40, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_600 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12079 ecItem_600 = true := by
  decide +kernel

@[expose] def ecItem_601 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 56], [(8, 19874735200173909940840412473196544), (41, 157828776705789433795164035124035584), (42, 187266646294178400596739495462699008), (43, 123657009098144523719650786215460864), (45, 124242835293870110943817968117612544), (47, 181178903250469045475487182066024448), (48, 169780043263635074316681966218379264), (49, 270539990743421453796657444044144640), (50, 316007280046756984691471930827472896), (51, 204635472685114940588927083532517376), (53, 207994154723582195179432513495891968), (56, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_601 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12080 ecItem_601 = true := by
  decide +kernel

@[expose] def ecItem_602 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(6, 20154302875439119752699731408584704), (9, 164306408435863426926015011400712192), (10, 190440172388079860711110571540348928), (11, 125651741301468525795740282475511808), (13, 127956976230332824566585696263864320), (15, 173276078956094450029741003946065920), (16, 163694350938870621260115192819220480), (17, 263974220806992134797662915076816896), (18, 321328533822687575335323544068292608), (21, 209634342897636546150507698586648576), (23, 316264635338250583419352525146423296), (24, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_602 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12081 ecItem_602 = true := by
  decide +kernel

@[expose] def ecItem_603 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(7, 20154302875439119752699731408584704), (25, 164306408435863426926015011400712192), (26, 190440172388079860711110571540348928), (27, 125651741301468525795740282475511808), (29, 127956976230332824566585696263864320), (31, 173276078956094450029741003946065920), (32, 163694350938870621260115192819220480), (33, 263974220806992134797662915076816896), (34, 321328533822687575335323544068292608), (37, 209634342897636546150507698586648576), (39, 316264635338250583419352525146423296), (40, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_603 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12082 ecItem_603 = true := by
  decide +kernel

@[expose] def ecItem_604 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(8, 20154302875439119752699731408584704), (41, 164306408435863426926015011400712192), (42, 190440172388079860711110571540348928), (43, 125651741301468525795740282475511808), (45, 127956976230332824566585696263864320), (47, 173276078956094450029741003946065920), (48, 163694350938870621260115192819220480), (49, 263974220806992134797662915076816896), (50, 321328533822687575335323544068292608), (53, 209634342897636546150507698586648576), (55, 316264635338250583419352525146423296), (56, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_604 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12083 ecItem_604 = true := by
  decide +kernel

@[expose] def ecItem_605 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 5, ⟨7, 4, [27], [25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_605 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12084 ecItem_605 = true := by
  decide +kernel

@[expose] def ecItem_606 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(249, 0, ⟨56, 5, [50], [8, 49], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3869087867532022480547813982981393690) (1287051949672992062974911890628239)⟩)]

private theorem hEC_606 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12085 ecItem_606 = true := by
  decide +kernel

@[expose] def ecItem_607 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(134, 0, ⟨24, 3, [18], [6, 17], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (3869087867532022480547813982981393690) (1287051949672992062974911890628239)⟩)]

private theorem hEC_607 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12086 ecItem_607 = true := by
  decide +kernel

@[expose] def ecItem_608 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(193, 0, ⟨40, 4, [34], [7, 33], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (3869087867532022480547813982981393690) (1287051949672992062974911890628239)⟩)]

private theorem hEC_608 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12087 ecItem_608 = true := by
  decide +kernel

@[expose] def ecItem_609 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [44], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_609 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12088 ecItem_609 = true := by
  decide +kernel

@[expose] def ecItem_610 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [12], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_610 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12089 ecItem_610 = true := by
  decide +kernel

@[expose] def ecItem_611 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [28], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_611 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12090 ecItem_611 = true := by
  decide +kernel

@[expose] def ecItem_612 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 2, ⟨9, 15, [10], [3], [6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 14], [(6, 8152762688681011575426770452611072), (10, 171094359506151302772061187161980928), (14, 144336745156889992133428570690158592)]⟩, .direct (3029093342172169334317718149858264124) (0)⟩)]

private theorem hEC_612 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12091 ecItem_612 = true := by
  decide +kernel

@[expose] def ecItem_613 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 2, ⟨25, 31, [26], [4], [7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 30], [(7, 8152762688681011575426770452611072), (26, 171094359506151302772061187161980928), (30, 144336745156889992133428570690158592)]⟩, .direct (3029093342172169334317718149858264124) (0)⟩)]

private theorem hEC_613 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12092 ecItem_613 = true := by
  decide +kernel

@[expose] def ecItem_614 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 2, ⟨41, 47, [42], [5], [8, 41, 42, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 46], [(8, 8152762688681011575426770452611072), (42, 171094359506151302772061187161980928), (46, 144336745156889992133428570690158592)]⟩, .direct (3029093342172169334317718149858264124) (0)⟩)]

private theorem hEC_614 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12093 ecItem_614 = true := by
  decide +kernel

@[expose] def ecItem_615 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 4, ⟨34, 7, [40], [4, 33], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (8968442462780931869396493178530644) (0)⟩)]

private theorem hEC_615 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12094 ecItem_615 = true := by
  decide +kernel

@[expose] def ecItem_616 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(229, 4, ⟨50, 8, [56], [5, 49], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (8968442462780931869396493178530644) (0)⟩)]

private theorem hEC_616 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12095 ecItem_616 = true := by
  decide +kernel

@[expose] def ecItem_617 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(114, 4, ⟨18, 6, [24], [3, 17], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (8968442462780931869396493178530644) (0)⟩)]

private theorem hEC_617 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12096 ecItem_617 = true := by
  decide +kernel

@[expose] def ecItem_618 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [9], [4, 5], [3, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 21657074577115119692990735492055040), (9, 180503991178673336882700829346234368), (10, 196332706573885926893064926747688960), (11, 128537216210972718466937459201540096), (15, 190076298027221987992901448760295424), (16, 175189617116115816172758806334275584), (17, 247696252648369284997324685692633088), (18, 315128246812011735106331580079013888), (19, 196305652465909628621436495815770112), (21, 202983102507403539590092493430980608), (23, 312146216448914463026368047269019648), (24, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_618 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12097 ecItem_618 = true := by
  decide +kernel

@[expose] def ecItem_619 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [25], [3, 5], [4, 7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 21657074577115119692990735492055040), (25, 180503991178673336882700829346234368), (26, 196332706573885926893064926747688960), (27, 128537216210972718466937459201540096), (31, 190076298027221987992901448760295424), (32, 175189617116115816172758806334275584), (33, 247696252648369284997324685692633088), (34, 315128246812011735106331580079013888), (35, 196305652465909628621436495815770112), (37, 202983102507403539590092493430980608), (39, 312146216448914463026368047269019648), (40, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_619 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12098 ecItem_619 = true := by
  decide +kernel

@[expose] def ecItem_620 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [41], [3, 4], [5, 8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 21657074577115119692990735492055040), (41, 180503991178673336882700829346234368), (42, 196332706573885926893064926747688960), (43, 128537216210972718466937459201540096), (47, 190076298027221987992901448760295424), (48, 175189617116115816172758806334275584), (49, 247696252648369284997324685692633088), (50, 315128246812011735106331580079013888), (51, 196305652465909628621436495815770112), (53, 202983102507403539590092493430980608), (55, 312146216448914463026368047269019648), (56, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_620 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12099 ecItem_620 = true := by
  decide +kernel

@[expose] def ecItem_621 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(175, 6, ⟨34, 37, [40], [4, 7, 33], [34, 35, 36, 38, 39, 40], false, true, false, none, .direct (8243835544957296314969625640459189) (0)⟩)]

private theorem hEC_621 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12100 ecItem_621 = true := by
  decide +kernel

@[expose] def ecItem_622 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(232, 6, ⟨50, 53, [56], [5, 8, 49], [50, 51, 52, 54, 55, 56], false, true, false, none, .direct (8243835544957296314969625640459189) (0)⟩)]

private theorem hEC_622 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12101 ecItem_622 = true := by
  decide +kernel

@[expose] def ecItem_623 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(117, 6, ⟨18, 21, [24], [3, 6, 17], [18, 19, 20, 22, 23, 24], false, true, false, none, .direct (8243835544957296314969625640459189) (0)⟩)]

private theorem hEC_623 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12102 ecItem_623 = true := by
  decide +kernel

@[expose] def ecItem_624 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 2, ⟨35, 36, [34], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (65426280199485701633981559751141507388) (0)⟩)]

private theorem hEC_624 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12103 ecItem_624 = true := by
  decide +kernel

@[expose] def ecItem_625 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(236, 2, ⟨51, 52, [50], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (65426280199485701633981559751141507388) (0)⟩)]

private theorem hEC_625 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12104 ecItem_625 = true := by
  decide +kernel

@[expose] def ecItem_626 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 2, ⟨19, 20, [18], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (65426280199485701633981559751141507388) (0)⟩)]

private theorem hEC_626 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12105 ecItem_626 = true := by
  decide +kernel

@[expose] def ecItem_627 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [9], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11955100033046349057630694384074752), (10, 19840189865401846703547901810835456), (11, 18869020153547478366494834298978304), (13, 18446425236658210878418588652273664), (15, 17547517813160152289278004098498560), (16, 17497841134859060256031221412265984), (17, 29633242583461734968476766662819840), (18, 31925279608146265725537831442448384), (19, 23358004250764215741387615311495168), (21, 23827801619690074427364736269025280), (23, 32257332716012412615903063694114816), (24, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_627 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12106 ecItem_627 = true := by
  decide +kernel

@[expose] def ecItem_628 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [25], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11955100033046349057630694384074752), (26, 19840189865401846703547901810835456), (27, 18869020153547478366494834298978304), (29, 18446425236658210878418588652273664), (31, 17547517813160152289278004098498560), (32, 17497841134859060256031221412265984), (33, 29633242583461734968476766662819840), (34, 31925279608146265725537831442448384), (35, 23358004250764215741387615311495168), (37, 23827801619690074427364736269025280), (39, 32257332716012412615903063694114816), (40, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_628 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12107 ecItem_628 = true := by
  decide +kernel

@[expose] def ecItem_629 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [41], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11955100033046349057630694384074752), (42, 19840189865401846703547901810835456), (43, 18869020153547478366494834298978304), (45, 18446425236658210878418588652273664), (47, 17547517813160152289278004098498560), (48, 17497841134859060256031221412265984), (49, 29633242583461734968476766662819840), (50, 31925279608146265725537831442448384), (51, 23358004250764215741387615311495168), (53, 23827801619690074427364736269025280), (55, 32257332716012412615903063694114816), (56, 31272209187366790091917304403066880)]⟩, .base⟩)]

private theorem hEC_629 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12108 ecItem_629 = true := by
  decide +kernel

@[expose] def ecItem_630 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(130, 0, ⟨22, 17, [23], [3, 18], [22, 23, 24], false, true, false, none, .direct (644071622110819542724414588154785936) (3093824207870372169380526774292)⟩)]

private theorem hEC_630 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12109 ecItem_630 = true := by
  decide +kernel

@[expose] def ecItem_631 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 0, ⟨38, 33, [39], [4, 34], [38, 39, 40], false, true, false, none, .direct (644071622110819542724414588154785936) (3093824207870372169380526774292)⟩)]

private theorem hEC_631 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12110 ecItem_631 = true := by
  decide +kernel

@[expose] def ecItem_632 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(244, 0, ⟨54, 49, [55], [5, 50], [54, 55, 56], false, true, false, none, .direct (644071622110819542724414588154785936) (3093824207870372169380526774292)⟩)]

private theorem hEC_632 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12111 ecItem_632 = true := by
  decide +kernel

@[expose] def ecItem_633 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [14], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_633 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12112 ecItem_633 = true := by
  decide +kernel

@[expose] def ecItem_634 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [30], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_634 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12113 ecItem_634 = true := by
  decide +kernel

@[expose] def ecItem_635 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [46], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_635 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12114 ecItem_635 = true := by
  decide +kernel

@[expose] def ecItem_636 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [15], [4, 5, 6], [3, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_636 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12115 ecItem_636 = true := by
  decide +kernel

@[expose] def ecItem_637 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [31], [3, 5, 7], [4, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_637 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12116 ecItem_637 = true := by
  decide +kernel

@[expose] def ecItem_638 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [47], [3, 4, 8], [5, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_638 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12117 ecItem_638 = true := by
  decide +kernel

@[expose] def ecItem_639 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4, 33], [7, 25], [4, 5, 8, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 1220091538728048211337245664500252672), (8, 6573225649789993928637359192610439168), (41, 6579944592338883199448258215883571200), (42, 5688902244141534237614805616236167168), (43, 6014640832346443304241531468942147584), (45, 6004305296659728546768920796414869504), (47, 5812290385474237738488288642122907648), (48, 5849544517036145284585324955058569216), (49, 6302291129363033181867126967628726272), (50, 5416845765906373043419764691012943872), (51, 5706463491517519919123159213250969600), (53, 5762307738149243666164769419228610560), (55, 5695363555808767278848792621291143168), (56, 5691423583904354375523099276856000512)]⟩, .direct (2064718346881012912634375384106322396) (0)⟩)]

private theorem hEC_639 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12118 ecItem_639 = true := by
  decide +kernel

@[expose] def ecItem_640 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5, 49], [8, 41], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 1220091538728048211337245664500252672), (6, 6573225649789993928637359192610439168), (9, 6579944592338883199448258215883571200), (10, 5688902244141534237614805616236167168), (11, 6014640832346443304241531468942147584), (13, 6004305296659728546768920796414869504), (15, 5812290385474237738488288642122907648), (16, 5849544517036145284585324955058569216), (17, 6302291129363033181867126967628726272), (18, 5416845765906371862828143973601640448), (19, 5706463491517519919123159213250969600), (21, 5762307738149243666164769419228610560), (23, 5695363555808767278848792621291143168), (24, 5691423583904354375523099276856000512)]⟩, .direct (2064718346881012913849095423883784012) (0)⟩)]

private theorem hEC_640 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12119 ecItem_640 = true := by
  decide +kernel

@[expose] def ecItem_641 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3, 17], [6, 9], [3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 1220103756173929797687593101116309504), (7, 6573431611500880747148666038202138624), (25, 6580307871509199366599442406850953216), (26, 5689105196270101662991342552697798656), (27, 6014824971714391849100548456442757120), (29, 6004508432760928329757513184796737536), (31, 5812497245701319785361860001905246208), (32, 5849751377898463542451830945229045760), (33, 6302303608630877796792071309859225600), (34, 5416858245709438869596947447650713600), (35, 5706597565866992543412316582801571840), (37, 5762441812894761097314651736859738112), (39, 5695376035840243346477793660213657600), (40, 5691436063940456001122071133265330176)]⟩, .direct (2069090200645076837667940135908272649) (0)⟩)]

private theorem hEC_641 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12120 ecItem_641 = true := by
  decide +kernel

@[expose] def ecItem_642 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 4, ⟨8, 43, [49], [5], [8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (2423643958582237461807871589179034169) (0)⟩)]

private theorem hEC_642 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12121 ecItem_642 = true := by
  decide +kernel

@[expose] def ecItem_643 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 5, ⟨6, 11, [17], [3], [6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (2423643958582237461807871589179034169) (0)⟩)]

private theorem hEC_643 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12122 ecItem_643 = true := by
  decide +kernel

@[expose] def ecItem_644 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [14], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 8228035871068923067443978168172544), (10, 173354503061213660904400233592520704), (11, 115479827971451150608322700171542528), (13, 116395619238643907421166100954480640), (15, 170754967718449235908645117149315072), (16, 156219226276343221498012075437326336), (17, 220300775761304042612271490520842240), (18, 280258183738416315521016567601037312), (19, 177792009901110981044883637007286272), (21, 175660242240885027034632303323119616), (23, 284023965467726313871504784865886208), (24, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_644 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12123 ecItem_644 = true := by
  decide +kernel

@[expose] def ecItem_645 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [15], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_645 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12124 ecItem_645 = true := by
  decide +kernel

@[expose] def ecItem_646 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [31], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_646 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12125 ecItem_646 = true := by
  decide +kernel

@[expose] def ecItem_647 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [34], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(7, 14630971871210403074795750031360000), (25, 151329161311859298865583924979957760), (26, 180809606207825208521127550162829312), (27, 120136235455689351820722471052509184), (29, 118667517222646252193405008204529664), (31, 175762589239995549087824136179286016), (32, 164360844775508050803167140385914880), (34, 311654408162866623512869850522320896), (35, 201122543579609424830816946554404864), (37, 204315079386364375428806443110760448), (39, 296938779298827401741876292663377920), (40, 288741777117409673411266630442287104)]⟩, .base⟩)]

private theorem hEC_647 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12126 ecItem_647 = true := by
  decide +kernel

@[expose] def ecItem_648 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [50], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(8, 14630971871210403074795750031360000), (41, 151329161311859298865583924979957760), (42, 180809606207825208521127550162829312), (43, 120136235455689351820722471052509184), (45, 118667517222646252193405008204529664), (47, 175762589239995549087824136179286016), (48, 164360844775508050803167140385914880), (50, 311654408162866623512869850522320896), (51, 201122543579609424830816946554404864), (53, 204315079386364375428806443110760448), (55, 296938779298827401741876292663377920), (56, 288741777117409673411266630442287104)]⟩, .base⟩)]

private theorem hEC_648 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12127 ecItem_648 = true := by
  decide +kernel

@[expose] def ecItem_649 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 56], [(8, 19874735200173909940840412473196544), (41, 157828776705789433795164035124035584), (42, 187266646294178400596739495462699008), (43, 123657009098144523719650786215460864), (45, 124242835293870110943817968117612544), (47, 181178903250469045475487182066024448), (48, 169780043263635074316681966218379264), (49, 270539990743421453796657444044144640), (50, 316007280046756984691471930827472896), (51, 204635472685114940588927083532517376), (53, 207994154723582195179432513495891968), (56, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_649 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12128 ecItem_649 = true := by
  decide +kernel

theorem hEdgeClauseChunk_12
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
    ∀ j, 12079 ≤ j → j < 12129 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12079 + (j - 12079) := by omega
  have hlt : j - 12079 < 50 := by omega
  rw [hsub]
  exact match j - 12079, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12079 ecItem_600 hEC_600 12079 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12080 ecItem_601 hEC_601 12080 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12081 ecItem_602 hEC_602 12081 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12082 ecItem_603 hEC_603 12082 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12083 ecItem_604 hEC_604 12083 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12084 ecItem_605 hEC_605 12084 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12085 ecItem_606 hEC_606 12085 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12086 ecItem_607 hEC_607 12086 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12087 ecItem_608 hEC_608 12087 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12088 ecItem_609 hEC_609 12088 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12089 ecItem_610 hEC_610 12089 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12090 ecItem_611 hEC_611 12090 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12091 ecItem_612 hEC_612 12091 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12092 ecItem_613 hEC_613 12092 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12093 ecItem_614 hEC_614 12093 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12094 ecItem_615 hEC_615 12094 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12095 ecItem_616 hEC_616 12095 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12096 ecItem_617 hEC_617 12096 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12097 ecItem_618 hEC_618 12097 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12098 ecItem_619 hEC_619 12098 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12099 ecItem_620 hEC_620 12099 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12100 ecItem_621 hEC_621 12100 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12101 ecItem_622 hEC_622 12101 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12102 ecItem_623 hEC_623 12102 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12103 ecItem_624 hEC_624 12103 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12104 ecItem_625 hEC_625 12104 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12105 ecItem_626 hEC_626 12105 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12106 ecItem_627 hEC_627 12106 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12107 ecItem_628 hEC_628 12107 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12108 ecItem_629 hEC_629 12108 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12109 ecItem_630 hEC_630 12109 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12110 ecItem_631 hEC_631 12110 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12111 ecItem_632 hEC_632 12111 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12112 ecItem_633 hEC_633 12112 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12113 ecItem_634 hEC_634 12113 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12114 ecItem_635 hEC_635 12114 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12115 ecItem_636 hEC_636 12115 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12116 ecItem_637 hEC_637 12116 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12117 ecItem_638 hEC_638 12117 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12118 ecItem_639 hEC_639 12118 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12119 ecItem_640 hEC_640 12119 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12120 ecItem_641 hEC_641 12120 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12121 ecItem_642 hEC_642 12121 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12122 ecItem_643 hEC_643 12122 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12123 ecItem_644 hEC_644 12123 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12124 ecItem_645 hEC_645 12124 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12125 ecItem_646 hEC_646 12125 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12126 ecItem_647 hEC_647 12126 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12127 ecItem_648 hEC_648 12127 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12128 ecItem_649 hEC_649 12128 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
