module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_550 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 2, ⟨9, 15, [6], [3], [6, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (35953920193459869280850419459975449239) (181559925797586754196279789403459255)⟩)]

private theorem hEC_550 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12029 ecItem_550 = true := by
  decide +kernel

@[expose] def ecItem_551 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(163, 2, ⟨31, 30, [7], [4], [7, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (108289136639078065397849980416309768616) (61302842179622790196983356181850515067)⟩)]

private theorem hEC_551 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12030 ecItem_551 = true := by
  decide +kernel

@[expose] def ecItem_552 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(221, 2, ⟨47, 46, [8], [5], [8, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (108289136639078065397849980416309768616) (61302842179622790196983356181850515067)⟩)]

private theorem hEC_552 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12031 ecItem_552 = true := by
  decide +kernel

@[expose] def ecItem_553 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(106, 2, ⟨15, 14, [6], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (108289357574616330393121304619691808510) (61302425777907272189613961403333377899)⟩)]

private theorem hEC_553 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12032 ecItem_553 = true := by
  decide +kernel

@[expose] def ecItem_554 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(247, 2, ⟨55, 54, [50], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (50301039136222505226079194480420772839) (0)⟩)]

private theorem hEC_554 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12033 ecItem_554 = true := by
  decide +kernel

@[expose] def ecItem_555 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(132, 2, ⟨23, 22, [18], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (50301039136222505226079194480420772839) (0)⟩)]

private theorem hEC_555 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12034 ecItem_555 = true := by
  decide +kernel

@[expose] def ecItem_556 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(7, 20421397390591863726905929559441408), (25, 158182347371054859839965087945195520), (26, 188331117716203991599459195800256512), (27, 123608403288794160543988491223040000), (29, 125298778257750186078898265618644992), (31, 181110325276715433506457318632456192), (32, 169875568646718758088302939326119936), (33, 270725005425423819819893350658473984), (34, 316664680400789432814255415882678272), (35, 204692667218535144621153928672706560), (37, 208349283741092024782830750723473408), (39, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_556 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12035 ecItem_556 = true := by
  decide +kernel

@[expose] def ecItem_557 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(8, 20421397390591863726905929559441408), (41, 158182347371054859839965087945195520), (42, 188331117716203991599459195800256512), (43, 123608403288794160543988491223040000), (45, 125298778257750186078898265618644992), (47, 181110325276715433506457318632456192), (48, 169875568646718758088302939326119936), (49, 270725005425423819819893350658473984), (50, 316664680400789432814255415882678272), (51, 204692667218535144621153928672706560), (53, 208349283741092024782830750723473408), (55, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_557 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12036 ecItem_557 = true := by
  decide +kernel

@[expose] def ecItem_558 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(6, 20421397390591863726905929559441408), (9, 158182347371054859839965087945195520), (10, 188331117716203991599459195800256512), (11, 123608403288794160543988491223040000), (13, 125298778257750186078898265618644992), (15, 181110325276715433506457318632456192), (16, 169875568646718758088302939326119936), (17, 270725005425423819819893350658473984), (18, 316664680400789432814255415882678272), (19, 204692667218535144621153928672706560), (21, 208349283741092024782830750723473408), (23, 309029879726796215228252273539809280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_558 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12037 ecItem_558 = true := by
  decide +kernel

@[expose] def ecItem_559 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 2, ⟨18, 22, [20], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (5181913952531496246678420330925113733) (0)⟩)]

private theorem hEC_559 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12038 ecItem_559 = true := by
  decide +kernel

@[expose] def ecItem_560 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 2, ⟨34, 38, [36], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (5181913952531496246678420330925113733) (0)⟩)]

private theorem hEC_560 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12039 ecItem_560 = true := by
  decide +kernel

@[expose] def ecItem_561 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(233, 2, ⟨50, 54, [52], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (5181913952531496246678420330925113733) (0)⟩)]

private theorem hEC_561 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12040 ecItem_561 = true := by
  decide +kernel

@[expose] def ecItem_562 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(183, 1, ⟨36, 35, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (60568905532433728601750243101108435150) (0)⟩)]

private theorem hEC_562 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12041 ecItem_562 = true := by
  decide +kernel

@[expose] def ecItem_563 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(239, 1, ⟨52, 51, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (60568905532433728601750243101108435150) (0)⟩)]

private theorem hEC_563 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12042 ecItem_563 = true := by
  decide +kernel

@[expose] def ecItem_564 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(124, 1, ⟨20, 19, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (60568905532433728601750243101108435150) (0)⟩)]

private theorem hEC_564 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12043 ecItem_564 = true := by
  decide +kernel

@[expose] def ecItem_565 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(236, 2, ⟨51, 52, [53], [5, 8, 50], [51, 53], false, true, false, none, .direct (486318116630848693147242296860961184) (40873473717098799422223110659661)⟩)]

private theorem hEC_565 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12044 ecItem_565 = true := by
  decide +kernel

@[expose] def ecItem_566 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(121, 2, ⟨19, 20, [21], [3, 6, 18], [19, 21], false, true, false, none, .direct (486318116630848693147242296860961184) (40873473717098799422223110659661)⟩)]

private theorem hEC_566 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12045 ecItem_566 = true := by
  decide +kernel

@[expose] def ecItem_567 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(180, 2, ⟨35, 36, [37], [4, 7, 34], [35, 37], false, true, false, none, .direct (486318116630848693147242296860961184) (40873473717098799422223110659661)⟩)]

private theorem hEC_567 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12046 ecItem_567 = true := by
  decide +kernel

@[expose] def ecItem_568 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(7, 20814807460022736133337644015812608), (25, 164170749718878734248797086072963072), (26, 190874686397670722812524328510291968), (27, 125644106276408076865483579370504192), (29, 128221657171528353023295249008558080), (31, 175272224180997635929636710069043200), (32, 165444647548045836263666415571042304), (33, 265974063346971502759603587298361344), (34, 322056520290075356349827737832128512), (35, 200335527227937718281582125724467200), (39, 316061454545093424143695726289879040), (40, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_568 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12047 ecItem_568 = true := by
  decide +kernel

@[expose] def ecItem_569 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 55, 56], [(8, 20814807460022736133337644015812608), (41, 164170749718878734248797086072963072), (42, 190874686397670722812524328510291968), (43, 125644106276408076865483579370504192), (45, 128221657171528353023295249008558080), (47, 175272224180997635929636710069043200), (48, 165444647548045836263666415571042304), (49, 265974063346971502759603587298361344), (50, 322056520290075356349827737832128512), (51, 200335527227937718281582125724467200), (55, 316061454545093424143695726289879040), (56, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_569 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12048 ecItem_569 = true := by
  decide +kernel

@[expose] def ecItem_570 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 23, 24], [(6, 20814807460022736133337644015812608), (9, 164170749718878734248797086072963072), (10, 190874686397670722812524328510291968), (11, 125644106276408076865483579370504192), (13, 128221657171528353023295249008558080), (15, 175272224180997635929636710069043200), (16, 165444647548045836263666415571042304), (17, 265974063346971502759603587298361344), (18, 322056520290075356349827737832128512), (19, 200335527227937718281582125724467200), (23, 316061454545093424143695726289879040), (24, 306225267249300174751307863846551552)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_570 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12049 ecItem_570 = true := by
  decide +kernel

@[expose] def ecItem_571 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(97, 2, ⟨12, 13, [6], [3, 9], [6, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11], [(6, 8338182383716396236054448169811968), (10, 166376226489663188320785155204579328), (11, 113230042266658613940395197446750208)]⟩, .direct (69475813137020536436753944452033979732) (0)⟩)]

private theorem hEC_571 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12050 ecItem_571 = true := by
  decide +kernel

@[expose] def ecItem_572 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(155, 2, ⟨28, 29, [7], [4, 25], [7, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27], [(7, 8338182383716396236054448169811968), (26, 166376226489663188320785155204579328), (27, 113230042266658613940395197446750208)]⟩, .direct (69475813137020536436753944452033979732) (0)⟩)]

private theorem hEC_572 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12051 ecItem_572 = true := by
  decide +kernel

@[expose] def ecItem_573 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(213, 2, ⟨44, 45, [8], [5, 41], [8, 42, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43], [(8, 8338182383716396236054448169811968), (42, 166376226489663188320785155204579328), (43, 113230042266658613940395197446750208)]⟩, .direct (69475813137020536436753944452033979732) (0)⟩)]

private theorem hEC_573 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12052 ecItem_573 = true := by
  decide +kernel

@[expose] def ecItem_574 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_574 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12053 ecItem_574 = true := by
  decide +kernel

@[expose] def ecItem_575 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 5, ⟨4, 39, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_575 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12054 ecItem_575 = true := by
  decide +kernel

@[expose] def ecItem_576 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 5, ⟨5, 55, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_576 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12055 ecItem_576 = true := by
  decide +kernel

@[expose] def ecItem_577 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [25], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 21061775213383957088986373541593088), (25, 179376350555245914457873720574738432), (26, 195961347744006490310008797074030592), (29, 134152368312439914897818073243320320), (31, 188825028988765216358899413764014080), (32, 173896059190986579398176625462870016), (33, 248119416923563295462819084231507968), (34, 314958405223124140482036544183468032), (35, 196488653161214223852410790679150592), (37, 202909846058977172049602673907859456), (39, 311390794998314897601231111625637888), (40, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_577 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12056 ecItem_577 = true := by
  decide +kernel

@[expose] def ecItem_578 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [41], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 21061775213383957088986373541593088), (41, 179376350555245914457873720574738432), (42, 195961347744006490310008797074030592), (45, 134152368312439914897818073243320320), (47, 188825028988765216358899413764014080), (48, 173896059190986579398176625462870016), (49, 248119416923563295462819084231507968), (50, 314958405223124140482036544183468032), (51, 196488653161214223852410790679150592), (53, 202909846058977172049602673907859456), (55, 311390794998314897601231111625637888), (56, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_578 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12057 ecItem_578 = true := by
  decide +kernel

@[expose] def ecItem_579 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [9], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 21061775213383957088986373541593088), (9, 179376350555245914457873720574738432), (10, 195961347744006490310008797074030592), (13, 134152368312439914897818073243320320), (15, 188825028988765216358899413764014080), (16, 173896059190986579398176625462870016), (17, 248119416923563295462819084231507968), (18, 314958405223124140482036544183468032), (19, 196488653161214223852410790679150592), (21, 202909846058977172049602673907859456), (23, 311390794998314897601231111625637888), (24, 301074193170228129971536231250526208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_579 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12058 ecItem_579 = true := by
  decide +kernel

@[expose] def ecItem_580 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [46], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 6356983806437683169537987000139776), (43, 113555237684906877865217476565925888), (45, 115483320975738421240105314849652736), (47, 179619759947721936596550851846209536), (48, 164771922920514625958668442148012032), (49, 213320522864112598627671000932679680), (50, 283118568098993441084987705693044736), (51, 172258886437063683393561130583457792), (53, 179044573994267210747487595924553728), (55, 281987288294997845843681496254119936), (56, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_580 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12059 ecItem_580 = true := by
  decide +kernel

@[expose] def ecItem_581 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [30], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 6356983806437683169537987000139776), (27, 113555237684906877865217476565925888), (29, 115483320975738421240105314849652736), (31, 179619759947721936596550851846209536), (32, 164771922920514625958668442148012032), (33, 213320522864112598627671000932679680), (34, 283118568098993441084987705693044736), (35, 172258886437063683393561130583457792), (37, 179044573994267210747487595924553728), (39, 281987288294997845843681496254119936), (40, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_581 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12060 ecItem_581 = true := by
  decide +kernel

@[expose] def ecItem_582 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(93, 2, ⟨11, 12, [13], [3, 6, 10], [11, 13], false, true, false, none, .direct (701670601797894731718523080291499681) (287489477884352128706913798782)⟩)]

private theorem hEC_582 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12061 ecItem_582 = true := by
  decide +kernel

@[expose] def ecItem_583 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(151, 2, ⟨27, 28, [29], [4, 7, 26], [27, 29], false, true, false, none, .direct (701670601797894731718523080291499681) (287489477884352128706913798782)⟩)]

private theorem hEC_583 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12062 ecItem_583 = true := by
  decide +kernel

@[expose] def ecItem_584 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(209, 2, ⟨43, 44, [45], [5, 8, 42], [43, 45], false, true, false, none, .direct (701670601797894731718523080291499681) (287489477884352128706913798782)⟩)]

private theorem hEC_584 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12063 ecItem_584 = true := by
  decide +kernel

@[expose] def ecItem_585 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(241, 0, ⟨53, 5, [51], [8, 50, 52], [51, 53], false, true, false, none, .direct (330278035281227873826519915729954335) (30361075561193955989282953608606)⟩)]

private theorem hEC_585 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12064 ecItem_585 = true := by
  decide +kernel

@[expose] def ecItem_586 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(126, 0, ⟨21, 3, [19], [6, 18, 20], [19, 21], false, true, false, none, .direct (330278035281227873826519915729954335) (30361075561193955989282953608606)⟩)]

private theorem hEC_586 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12065 ecItem_586 = true := by
  decide +kernel

@[expose] def ecItem_587 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(195, 2, ⟨40, 38, [34], [4, 7], [33, 34, 35, 36, 37, 39, 40], false, true, false, none, .direct (47280390373863400271763579294268491699) (0)⟩)]

private theorem hEC_587 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12066 ecItem_587 = true := by
  decide +kernel

@[expose] def ecItem_588 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(251, 2, ⟨56, 54, [50], [5, 8], [49, 50, 51, 52, 53, 55, 56], false, true, false, none, .direct (47280390373863400271763579294268491699) (0)⟩)]

private theorem hEC_588 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12067 ecItem_588 = true := by
  decide +kernel

@[expose] def ecItem_589 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(136, 2, ⟨24, 22, [18], [3, 6], [17, 18, 19, 20, 21, 23, 24], false, true, false, none, .direct (47280390373863400271763579294268491699) (0)⟩)]

private theorem hEC_589 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12068 ecItem_589 = true := by
  decide +kernel

@[expose] def ecItem_590 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 1, ⟨5, 4, [52], [3, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 11951665509689880884385112154701824), (42, 19566041986179358861987165193109504), (43, 18777541771064767531555818708140032), (45, 18144816178054134438041463853940736), (47, 18006812783153161356549153334755328), (48, 17475434146328519563002921193832448), (49, 30329288308111280970687427083501568), (50, 31163709024556714398889475160670208), (51, 22826081476303624516479207096713216), (53, 23670083393574228662487439158280192), (55, 32894916535178839473737557860155392), (56, 31848578758155788675250679925702656)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_590 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12069 ecItem_590 = true := by
  decide +kernel

@[expose] def ecItem_591 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [30], [3, 5, 7, 33, 39], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_591 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12070 ecItem_591 = true := by
  decide +kernel

@[expose] def ecItem_592 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [46], [3, 4, 8, 49, 55], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_592 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12071 ecItem_592 = true := by
  decide +kernel

@[expose] def ecItem_593 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(196, 1, ⟨40, 39, [4], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 40], false, true, false, some ⟨[4, 34, 38], [(4, 20724765547589923508177768686813184), (34, 4807427121972578538714295709789585408), (38, 5063752122793194156845179826482446336)]⟩, .direct (5842628039146508580376374140678008404) (1215217114266963755969800408869951530)⟩)]

private theorem hEC_593 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12072 ecItem_593 = true := by
  decide +kernel

@[expose] def ecItem_594 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(252, 1, ⟨56, 55, [5], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 56], false, true, false, some ⟨[5, 50, 54], [(5, 20724765547589923508177768686813184), (50, 4807427121972578538714295709789585408), (54, 5063752122793194156845179826482446336)]⟩, .direct (5842628039146508580376374140678008404) (1215217114266963755969800408869951530)⟩)]

private theorem hEC_594 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12073 ecItem_594 = true := by
  decide +kernel

@[expose] def ecItem_595 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(137, 1, ⟨24, 23, [3], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[3, 18, 22], [(3, 20724765547589923508177768686813184), (18, 4807427121972578538714295709789585408), (22, 5063752122793194156845179826482446336)]⟩, .direct (5842628039146508580376374140678008404) (1215217114266963755969800408869951530)⟩)]

private theorem hEC_595 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12074 ecItem_595 = true := by
  decide +kernel

@[expose] def ecItem_596 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [14], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_596 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12075 ecItem_596 = true := by
  decide +kernel

@[expose] def ecItem_597 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [30], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_597 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12076 ecItem_597 = true := by
  decide +kernel

@[expose] def ecItem_598 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [46], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_598 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12077 ecItem_598 = true := by
  decide +kernel

@[expose] def ecItem_599 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(15, 2, ⟨3, 23, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 24], [(6, 19874735200173909940840412473196544), (9, 157828776705789433795164035124035584), (10, 187266646294178400596739495462699008), (11, 123657009098144523719650786215460864), (13, 124242835293870110943817968117612544), (15, 181178903250469045475487182066024448), (16, 169780043263635074316681966218379264), (17, 270539990743421453796657444044144640), (18, 316007280046756984691471930827472896), (19, 204635472685114940588927083532517376), (21, 207994154723582195179432513495891968), (24, 293488832590251950210778270944722944)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_599 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12078 ecItem_599 = true := by
  decide +kernel

theorem hEdgeClauseChunk_11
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
    ∀ j, 12029 ≤ j → j < 12079 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12029 + (j - 12029) := by omega
  have hlt : j - 12029 < 50 := by omega
  rw [hsub]
  exact match j - 12029, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12029 ecItem_550 hEC_550 12029 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12030 ecItem_551 hEC_551 12030 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12031 ecItem_552 hEC_552 12031 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12032 ecItem_553 hEC_553 12032 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12033 ecItem_554 hEC_554 12033 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12034 ecItem_555 hEC_555 12034 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12035 ecItem_556 hEC_556 12035 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12036 ecItem_557 hEC_557 12036 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12037 ecItem_558 hEC_558 12037 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12038 ecItem_559 hEC_559 12038 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12039 ecItem_560 hEC_560 12039 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12040 ecItem_561 hEC_561 12040 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12041 ecItem_562 hEC_562 12041 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12042 ecItem_563 hEC_563 12042 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12043 ecItem_564 hEC_564 12043 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12044 ecItem_565 hEC_565 12044 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12045 ecItem_566 hEC_566 12045 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12046 ecItem_567 hEC_567 12046 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12047 ecItem_568 hEC_568 12047 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12048 ecItem_569 hEC_569 12048 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12049 ecItem_570 hEC_570 12049 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12050 ecItem_571 hEC_571 12050 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12051 ecItem_572 hEC_572 12051 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12052 ecItem_573 hEC_573 12052 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12053 ecItem_574 hEC_574 12053 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12054 ecItem_575 hEC_575 12054 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12055 ecItem_576 hEC_576 12055 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12056 ecItem_577 hEC_577 12056 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12057 ecItem_578 hEC_578 12057 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12058 ecItem_579 hEC_579 12058 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12059 ecItem_580 hEC_580 12059 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12060 ecItem_581 hEC_581 12060 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12061 ecItem_582 hEC_582 12061 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12062 ecItem_583 hEC_583 12062 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12063 ecItem_584 hEC_584 12063 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12064 ecItem_585 hEC_585 12064 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12065 ecItem_586 hEC_586 12065 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12066 ecItem_587 hEC_587 12066 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12067 ecItem_588 hEC_588 12067 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12068 ecItem_589 hEC_589 12068 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12069 ecItem_590 hEC_590 12069 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12070 ecItem_591 hEC_591 12070 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12071 ecItem_592 hEC_592 12071 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12072 ecItem_593 hEC_593 12072 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12073 ecItem_594 hEC_594 12073 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12074 ecItem_595 hEC_595 12074 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12075 ecItem_596 hEC_596 12075 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12076 ecItem_597 hEC_597 12076 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12077 ecItem_598 hEC_598 12077 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12078 ecItem_599 hEC_599 12078 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
