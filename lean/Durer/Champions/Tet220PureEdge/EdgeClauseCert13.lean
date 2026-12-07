module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_650 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 24], [(6, 19874735200173909940840412473196544), (9, 157828776705789433795164035124035584), (10, 187266646294178400596739495462699008), (11, 123657009098144523719650786215460864), (13, 124242835293870110943817968117612544), (15, 181178903250469045475487182066024448), (16, 169780043263635074316681966218379264), (17, 270539990743421453796657444044144640), (18, 316007280046756984691471930827472896), (19, 204635472685114940588927083532517376), (21, 207994154723582195179432513495891968), (24, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_650 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12129 ecItem_650 = true := by
  decide +kernel

@[expose] def ecItem_651 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 40], [(7, 19874735200173909940840412473196544), (25, 157828776705789433795164035124035584), (26, 187266646294178400596739495462699008), (27, 123657009098144523719650786215460864), (29, 124242835293870110943817968117612544), (31, 181178903250469045475487182066024448), (32, 169780043263635074316681966218379264), (33, 270539990743421453796657444044144640), (34, 316007280046756984691471930827472896), (35, 204635472685114940588927083532517376), (37, 207994154723582195179432513495891968), (40, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_651 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12130 ecItem_651 = true := by
  decide +kernel

@[expose] def ecItem_652 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(82, 5, ⟨9, 6, [14], [3], [9, 10, 11, 12, 13, 14, 15, 16], false, true, false, none, .direct (1189053040749033706241961174161529642) (0)⟩)]

private theorem hEC_652 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12131 ecItem_652 = true := by
  decide +kernel

@[expose] def ecItem_653 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 5, ⟨25, 7, [30], [4], [25, 26, 27, 28, 29, 30, 31, 32], false, true, false, none, .direct (1189053040749033706241961174161529642) (0)⟩)]

private theorem hEC_653 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12132 ecItem_653 = true := by
  decide +kernel

@[expose] def ecItem_654 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(198, 5, ⟨41, 8, [46], [5], [41, 42, 43, 44, 45, 46, 47, 48], false, true, false, none, .direct (1189053040749033706241961174161529642) (0)⟩)]

private theorem hEC_654 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12133 ecItem_654 = true := by
  decide +kernel

@[expose] def ecItem_655 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [41], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 20421397390591863726905929559441408), (41, 158182347371054859839965087945195520), (42, 188331117716203991599459195800256512), (43, 123608403288794160543988491223040000), (45, 125298778257750186078898265618644992), (47, 181110325276715433506457318632456192), (48, 169875568646718758088302939326119936), (49, 270725005425423819819893350658473984), (50, 316664680400789432814255415882678272), (51, 204692667218535144621153928672706560), (53, 208349283741092024782830750723473408), (55, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_655 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12134 ecItem_655 = true := by
  decide +kernel

@[expose] def ecItem_656 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [9], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(6, 20421397390591863726905929559441408), (9, 158182347371054859839965087945195520), (10, 188331117716203991599459195800256512), (11, 123608403288794160543988491223040000), (13, 125298778257750186078898265618644992), (15, 181110325276715433506457318632456192), (16, 169875568646718758088302939326119936), (17, 270725005425423819819893350658473984), (18, 316664680400789432814255415882678272), (19, 204692667218535144621153928672706560), (21, 208349283741092024782830750723473408), (23, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_656 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12135 ecItem_656 = true := by
  decide +kernel

@[expose] def ecItem_657 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [25], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(7, 20421397390591863726905929559441408), (25, 158182347371054859839965087945195520), (26, 188331117716203991599459195800256512), (27, 123608403288794160543988491223040000), (29, 125298778257750186078898265618644992), (31, 181110325276715433506457318632456192), (32, 169875568646718758088302939326119936), (33, 270725005425423819819893350658473984), (34, 316664680400789432814255415882678272), (35, 204692667218535144621153928672706560), (37, 208349283741092024782830750723473408), (39, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_657 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12136 ecItem_657 = true := by
  decide +kernel

@[expose] def ecItem_658 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [17], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (185117240108221134740695893233004084) (0)⟩)]

private theorem hEC_658 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12137 ecItem_658 = true := by
  decide +kernel

@[expose] def ecItem_659 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 6, ⟨8, 51, [49], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (185117240108221134740695893233004084) (0)⟩)]

private theorem hEC_659 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12138 ecItem_659 = true := by
  decide +kernel

@[expose] def ecItem_660 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(122, 1, ⟨19, 21, [17], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 20], [(6, 8075947641504217869467311272886272), (20, 183136978345656279484429042666438656)]⟩, .direct (14013357305402797778178789366169160614) (0)⟩)]

private theorem hEC_660 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12139 ecItem_660 = true := by
  decide +kernel

@[expose] def ecItem_661 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(181, 1, ⟨35, 37, [33], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 36], [(7, 8075947641504217869467311272886272), (36, 183136978345656279484429042666438656)]⟩, .direct (14013357305402797778178789366169160614) (0)⟩)]

private theorem hEC_661 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12140 ecItem_661 = true := by
  decide +kernel

@[expose] def ecItem_662 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(237, 1, ⟨51, 53, [49], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 52], [(8, 8075947641504217869467311272886272), (52, 183136978345656279484429042666438656)]⟩, .direct (14013357305402797778178789366169160614) (0)⟩)]

private theorem hEC_662 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12141 ecItem_662 = true := by
  decide +kernel

@[expose] def ecItem_663 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46, 47], [3, 4, 8, 41, 42, 49, 50], [5, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_663 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12142 ecItem_663 = true := by
  decide +kernel

@[expose] def ecItem_664 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [14, 15], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_664 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12143 ecItem_664 = true := by
  decide +kernel

@[expose] def ecItem_665 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30, 31], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_665 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12144 ecItem_665 = true := by
  decide +kernel

@[expose] def ecItem_666 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_666 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12145 ecItem_666 = true := by
  decide +kernel

@[expose] def ecItem_667 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_667 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12146 ecItem_667 = true := by
  decide +kernel

@[expose] def ecItem_668 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30], [3, 5, 7, 27], [4, 25, 26, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_668 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12147 ecItem_668 = true := by
  decide +kernel

@[expose] def ecItem_669 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [46, 47], [3, 4, 8, 41, 42, 49, 50], [5, 43, 44, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_669 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12148 ecItem_669 = true := by
  decide +kernel

@[expose] def ecItem_670 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [14, 15], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_670 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12149 ecItem_670 = true := by
  decide +kernel

@[expose] def ecItem_671 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [30, 31], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_671 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12150 ecItem_671 = true := by
  decide +kernel

@[expose] def ecItem_672 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(2, 16, ⟨3, 4, [5], [8, 41, 49], [3, 5, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 1195810380625585942816334990951841792), (6, 6535385104015557675948087493368217600), (9, 6543475231693698249845200413362487296), (10, 5653236806777020166138924698483818496), (11, 5977796558122802640388816039187578880), (13, 5967646211067543686805058335277056000), (15, 5777234935319727530115584840301543424), (16, 5814222207941445424202513028954980352), (17, 6262620707182728313290905020088188928), (18, 5379740446345188247317196738731704320), (19, 5669718615730542100858495953075699712), (21, 5725240327316234186007227355396833280), (23, 5657151286839677689179513110900244480), (24, 5653358272101372078658842610102173696)]⟩, .direct (1796298805096067638551433019028371295) (0)⟩)]

private theorem hEC_672 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12151 ecItem_672 = true := by
  decide +kernel

@[expose] def ecItem_673 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(20, 2, ⟨4, 5, [3], [6, 9, 17], [3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(3, 1195790239260167629231013706076258304), (7, 6535558119296910128647059154577391616), (25, 6543648992911973284031415762563366912), (26, 5653406701926079575283712225930379264), (27, 5977947639727592424199521777508941824), (29, 5967816288973660541939391679476793344), (31, 5777408737377435212267639504445112320), (32, 5814396010532878508023357147384381440), (33, 6262600134181415333338083354753368064), (34, 5379719872461501090040181865217785856), (35, 5669819633392360763473455161930678272), (37, 5725341345276445019575270836369620992), (39, 5657130712579447918024404206627061760), (40, 5653337697833509782675795641752354816)]⟩, .direct (1796300969555816870104798015292262442) (0)⟩)]

private theorem hEC_673 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12152 ecItem_673 = true := by
  decide +kernel

@[expose] def ecItem_674 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 2, ⟨5, 3, [4], [7, 25, 33], [4, 5, 8, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[4, 8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(4, 1195810380625585942816334990951841792), (8, 6535385104015557675948087493368217600), (41, 6543475231693698249845200413362487296), (42, 5653236806777020166138924698483818496), (43, 5977796558122802640388816039187578880), (45, 5967646211067543686805058335277056000), (47, 5777234935319727530115584840301543424), (48, 5814222207941445424202513028954980352), (49, 6262620707182728313290905020088188928), (50, 5379740446345185886133955303909097472), (51, 5669718615730542100858495953075699712), (53, 5725240327316234186007227355396833280), (55, 5657151286839677689179513110900244480), (56, 5653358272101372078658842610102173696)]⟩, .direct (1796298805096067640983989272308501886) (0)⟩)]

private theorem hEC_674 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12153 ecItem_674 = true := by
  decide +kernel

@[expose] def ecItem_675 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [46], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_675 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12154 ecItem_675 = true := by
  decide +kernel

@[expose] def ecItem_676 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [30], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_676 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12155 ecItem_676 = true := by
  decide +kernel

@[expose] def ecItem_677 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [49], [3, 4], [5, 8, 41, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 21657074577115119692990735492055040), (41, 180503991178673336882700829346234368), (42, 196332706573885926893064926747688960), (43, 128537216210972718466937459201540096), (47, 190076298027221987992901448760295424), (48, 175189617116115816172758806334275584), (49, 247696252648369284997324685692633088), (50, 315128246812011735106331580079013888), (51, 196305652465909628621436495815770112), (53, 202983102507403539590092493430980608), (55, 312146216448914463026368047269019648), (56, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_677 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12156 ecItem_677 = true := by
  decide +kernel

@[expose] def ecItem_678 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [17], [4, 5], [3, 6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 21657074577115119692990735492055040), (9, 180503991178673336882700829346234368), (10, 196332706573885926893064926747688960), (11, 128537216210972718466937459201540096), (15, 190076298027221987992901448760295424), (16, 175189617116115816172758806334275584), (17, 247696252648369284997324685692633088), (18, 315128246812011735106331580079013888), (19, 196305652465909628621436495815770112), (21, 202983102507403539590092493430980608), (23, 312146216448914463026368047269019648), (24, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_678 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12157 ecItem_678 = true := by
  decide +kernel

@[expose] def ecItem_679 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [33], [3, 5], [4, 7, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 21657074577115119692990735492055040), (25, 180503991178673336882700829346234368), (26, 196332706573885926893064926747688960), (27, 128537216210972718466937459201540096), (31, 190076298027221987992901448760295424), (32, 175189617116115816172758806334275584), (33, 247696252648369284997324685692633088), (34, 315128246812011735106331580079013888), (35, 196305652465909628621436495815770112), (37, 202983102507403539590092493430980608), (39, 312146216448914463026368047269019648), (40, 301713697191476334925435180075188224)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_679 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12158 ecItem_679 = true := by
  decide +kernel

@[expose] def ecItem_680 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 55, 56], [(8, 20814807460022736133337644015812608), (41, 164170749718878734248797086072963072), (42, 190874686397670722812524328510291968), (43, 125644106276408076865483579370504192), (45, 128221657171528353023295249008558080), (47, 175272224180997635929636710069043200), (48, 165444647548045836263666415571042304), (49, 265974063346971502759603587298361344), (50, 322056520290075356349827737832128512), (51, 200335527227937718281582125724467200), (55, 316061454545093424143695726289879040), (56, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_680 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12159 ecItem_680 = true := by
  decide +kernel

@[expose] def ecItem_681 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 23, 24], [(6, 20814807460022736133337644015812608), (9, 164170749718878734248797086072963072), (10, 190874686397670722812524328510291968), (11, 125644106276408076865483579370504192), (13, 128221657171528353023295249008558080), (15, 175272224180997635929636710069043200), (16, 165444647548045836263666415571042304), (17, 265974063346971502759603587298361344), (18, 322056520290075356349827737832128512), (19, 200335527227937718281582125724467200), (23, 316061454545093424143695726289879040), (24, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_681 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12160 ecItem_681 = true := by
  decide +kernel

@[expose] def ecItem_682 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(7, 20814807460022736133337644015812608), (25, 164170749718878734248797086072963072), (26, 190874686397670722812524328510291968), (27, 125644106276408076865483579370504192), (29, 128221657171528353023295249008558080), (31, 175272224180997635929636710069043200), (32, 165444647548045836263666415571042304), (33, 265974063346971502759603587298361344), (34, 322056520290075356349827737832128512), (35, 200335527227937718281582125724467200), (39, 316061454545093424143695726289879040), (40, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_682 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12161 ecItem_682 = true := by
  decide +kernel

@[expose] def ecItem_683 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [46], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_683 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12162 ecItem_683 = true := by
  decide +kernel

@[expose] def ecItem_684 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [14], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_684 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12163 ecItem_684 = true := by
  decide +kernel

@[expose] def ecItem_685 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [30], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_685 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12164 ecItem_685 = true := by
  decide +kernel

@[expose] def ecItem_686 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [50], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11951665509689880884385112154701824), (42, 19566041986179358861987165193109504), (43, 18777541771064767531555818708140032), (45, 18144816178054134438041463853940736), (47, 18006812783153161356549153334755328), (48, 17475434146328519563002921193832448), (49, 30329288308111280970687427083501568), (50, 31163709024556714398889475160670208), (51, 22826081476303624516479207096713216), (53, 23670083393574228662487439158280192), (55, 32894916535178839473737557860155392), (56, 31848578758155788675250679925702656)]⟩, .direct (40817811563762207742819812462467789) (0)⟩)]

private theorem hEC_686 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12165 ecItem_686 = true := by
  decide +kernel

@[expose] def ecItem_687 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [18], [4, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 11951665509689880884385112154701824), (10, 19566041986179358861987165193109504), (11, 18777541771064767531555818708140032), (13, 18144816178054134438041463853940736), (15, 18006812783153161356549153334755328), (16, 17475434146328519563002921193832448), (17, 30329288308111280970687427083501568), (18, 31163709024556714398889475160670208), (19, 22826081476303624516479207096713216), (21, 23670083393574228662487439158280192), (23, 32894916535178839473737557860155392), (24, 31848578758155788675250679925702656)]⟩, .direct (40817811563762207742819812462467789) (0)⟩)]

private theorem hEC_687 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12166 ecItem_687 = true := by
  decide +kernel

@[expose] def ecItem_688 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [34], [5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 11951665509689880884385112154701824), (26, 19566041986179358861987165193109504), (27, 18777541771064767531555818708140032), (29, 18144816178054134438041463853940736), (31, 18006812783153161356549153334755328), (32, 17475434146328519563002921193832448), (33, 30329288308111280970687427083501568), (34, 31163709024556714398889475160670208), (35, 22826081476303624516479207096713216), (37, 23670083393574228662487439158280192), (39, 32894916535178839473737557860155392), (40, 31848578758155788675250679925702656)]⟩, .direct (40817811563762207742819812462467789) (0)⟩)]

private theorem hEC_688 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12167 ecItem_688 = true := by
  decide +kernel

@[expose] def ecItem_689 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [47], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_689 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12168 ecItem_689 = true := by
  decide +kernel

@[expose] def ecItem_690 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [15], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_690 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12169 ecItem_690 = true := by
  decide +kernel

@[expose] def ecItem_691 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [31], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_691 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12170 ecItem_691 = true := by
  decide +kernel

@[expose] def ecItem_692 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 7, ⟨7, 36, [26], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (1019785401479773798719926306058614650) (0)⟩)]

private theorem hEC_692 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12171 ecItem_692 = true := by
  decide +kernel

@[expose] def ecItem_693 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(80, 7, ⟨8, 52, [42], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (1019785401479773798719926306058614650) (0)⟩)]

private theorem hEC_693 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12172 ecItem_693 = true := by
  decide +kernel

@[expose] def ecItem_694 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 8, ⟨6, 20, [10], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (1019785401479773798719926306058614650) (0)⟩)]

private theorem hEC_694 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12173 ecItem_694 = true := by
  decide +kernel

@[expose] def ecItem_695 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [43], [3, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (4624978207637082480765033921124511) (0)⟩)]

private theorem hEC_695 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12174 ecItem_695 = true := by
  decide +kernel

@[expose] def ecItem_696 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(3, 15, ⟨3, 5, [11], [4, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (4624978207637082480765033921124511) (0)⟩)]

private theorem hEC_696 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12175 ecItem_696 = true := by
  decide +kernel

@[expose] def ecItem_697 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(19, 1, ⟨4, 3, [27], [5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (4624978207637082480765033921124511) (0)⟩)]

private theorem hEC_697 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12176 ecItem_697 = true := by
  decide +kernel

@[expose] def ecItem_698 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 2, ⟨18, 22, [24], [3, 6, 17], [18, 19, 20, 21, 23, 24], false, true, false, none, .direct (95596089316075098819887292280116161) (0)⟩)]

private theorem hEC_698 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12177 ecItem_698 = true := by
  decide +kernel

@[expose] def ecItem_699 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 2, ⟨34, 38, [40], [4, 7, 33], [34, 35, 36, 37, 39, 40], false, true, false, none, .direct (95596089316075098819887292280116161) (0)⟩)]

private theorem hEC_699 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12178 ecItem_699 = true := by
  decide +kernel

theorem hEdgeClauseChunk_13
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
    ∀ j, 12129 ≤ j → j < 12179 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12129 + (j - 12129) := by omega
  have hlt : j - 12129 < 50 := by omega
  rw [hsub]
  exact match j - 12129, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12129 ecItem_650 hEC_650 12129 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12130 ecItem_651 hEC_651 12130 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12131 ecItem_652 hEC_652 12131 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12132 ecItem_653 hEC_653 12132 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12133 ecItem_654 hEC_654 12133 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12134 ecItem_655 hEC_655 12134 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12135 ecItem_656 hEC_656 12135 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12136 ecItem_657 hEC_657 12136 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12137 ecItem_658 hEC_658 12137 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12138 ecItem_659 hEC_659 12138 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12139 ecItem_660 hEC_660 12139 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12140 ecItem_661 hEC_661 12140 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12141 ecItem_662 hEC_662 12141 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12142 ecItem_663 hEC_663 12142 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12143 ecItem_664 hEC_664 12143 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12144 ecItem_665 hEC_665 12144 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12145 ecItem_666 hEC_666 12145 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12146 ecItem_667 hEC_667 12146 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12147 ecItem_668 hEC_668 12147 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12148 ecItem_669 hEC_669 12148 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12149 ecItem_670 hEC_670 12149 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12150 ecItem_671 hEC_671 12150 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12151 ecItem_672 hEC_672 12151 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12152 ecItem_673 hEC_673 12152 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12153 ecItem_674 hEC_674 12153 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12154 ecItem_675 hEC_675 12154 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12155 ecItem_676 hEC_676 12155 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12156 ecItem_677 hEC_677 12156 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12157 ecItem_678 hEC_678 12157 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12158 ecItem_679 hEC_679 12158 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12159 ecItem_680 hEC_680 12159 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12160 ecItem_681 hEC_681 12160 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12161 ecItem_682 hEC_682 12161 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12162 ecItem_683 hEC_683 12162 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12163 ecItem_684 hEC_684 12163 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12164 ecItem_685 hEC_685 12164 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12165 ecItem_686 hEC_686 12165 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12166 ecItem_687 hEC_687 12166 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12167 ecItem_688 hEC_688 12167 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12168 ecItem_689 hEC_689 12168 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12169 ecItem_690 hEC_690 12169 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12170 ecItem_691 hEC_691 12170 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12171 ecItem_692 hEC_692 12171 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12172 ecItem_693 hEC_693 12172 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12173 ecItem_694 hEC_694 12173 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12174 ecItem_695 hEC_695 12174 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12175 ecItem_696 hEC_696 12175 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12176 ecItem_697 hEC_697 12176 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12177 ecItem_698 hEC_698 12177 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12178 ecItem_699 hEC_699 12178 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
