module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_150 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(152, 3, ⟨27, 29, [7], [4, 25], [7, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 28], [(7, 8488008657729012934295169823408128), (28, 113592667154531707049321525898379264)]⟩, .direct (7285085746902278041028888313448843244) (0)⟩)]

private theorem hEC_150 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11629 ecItem_150 = true := by
  decide +kernel

@[expose] def ecItem_151 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(220, 3, ⟨47, 41, [8], [5], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (62997309143047410301508735611287748274) (712297420979445516285104244990032573)⟩)]

private theorem hEC_151 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11630 ecItem_151 = true := by
  decide +kernel

@[expose] def ecItem_152 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(105, 3, ⟨15, 9, [6], [3], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (62997465258384734425187442976970224890) (712299186142968593237431443117632815)⟩)]

private theorem hEC_152 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11631 ecItem_152 = true := by
  decide +kernel

@[expose] def ecItem_153 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(162, 3, ⟨31, 25, [7], [4], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (62997309143047410301508735611287748274) (712297420979445516285104244990032573)⟩)]

private theorem hEC_153 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11632 ecItem_153 = true := by
  decide +kernel

@[expose] def ecItem_154 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(238, 0, ⟨52, 8, [53], [5, 50], [51, 52, 53], false, true, false, none, .direct (3260215530493054451637445490897525) (0)⟩)]

private theorem hEC_154 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11633 ecItem_154 = true := by
  decide +kernel

@[expose] def ecItem_155 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(123, 0, ⟨20, 6, [21], [3, 18], [19, 20, 21], false, true, false, none, .direct (3260215530493054451637445490897525) (0)⟩)]

private theorem hEC_155 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11634 ecItem_155 = true := by
  decide +kernel

@[expose] def ecItem_156 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(182, 0, ⟨36, 7, [37], [4, 34], [35, 36, 37], false, true, false, none, .direct (3260215530493054451637445490897525) (0)⟩)]

private theorem hEC_156 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11635 ecItem_156 = true := by
  decide +kernel

@[expose] def ecItem_157 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 21, 23, 24], [(6, 20154302875439119752699731408584704), (9, 164306408435863426926015011400712192), (10, 190440172388079860711110571540348928), (11, 125651741301468525795740282475511808), (13, 127956976230332824566585696263864320), (15, 173276078956094450029741003946065920), (16, 163694350938870621260115192819220480), (17, 263974220806992134797662915076816896), (18, 321328533822687575335323544068292608), (21, 209634342897636546150507698586648576), (23, 316264635338250583419352525146423296), (24, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_157 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11636 ecItem_157 = true := by
  decide +kernel

@[expose] def ecItem_158 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 37, 39, 40], [(7, 20154302875439119752699731408584704), (25, 164306408435863426926015011400712192), (26, 190440172388079860711110571540348928), (27, 125651741301468525795740282475511808), (29, 127956976230332824566585696263864320), (31, 173276078956094450029741003946065920), (32, 163694350938870621260115192819220480), (33, 263974220806992134797662915076816896), (34, 321328533822687575335323544068292608), (37, 209634342897636546150507698586648576), (39, 316264635338250583419352525146423296), (40, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_158 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11637 ecItem_158 = true := by
  decide +kernel

@[expose] def ecItem_159 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 53, 55, 56], [(8, 20154302875439119752699731408584704), (41, 164306408435863426926015011400712192), (42, 190440172388079860711110571540348928), (43, 125651741301468525795740282475511808), (45, 127956976230332824566585696263864320), (47, 173276078956094450029741003946065920), (48, 163694350938870621260115192819220480), (49, 263974220806992134797662915076816896), (50, 321328533822687575335323544068292608), (53, 209634342897636546150507698586648576), (55, 316264635338250583419352525146423296), (56, 306244110087746703632071740534816768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_159 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11638 ecItem_159 = true := by
  decide +kernel

@[expose] def ecItem_160 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [34], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 8228035871068923067443978168172544), (26, 173354503061213660904400233592520704), (27, 115479827971451150608322700171542528), (29, 116395619238643907421166100954480640), (31, 170754967718449235908645117149315072), (32, 156219226276343221498012075437326336), (33, 220300775761304042612271490520842240), (34, 280258183738416315521016567601037312), (35, 177792009901110981044883637007286272), (37, 175660242240885027034632303323119616), (39, 284023965467726313871504784865886208), (40, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_160 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11639 ecItem_160 = true := by
  decide +kernel

@[expose] def ecItem_161 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [50], [3, 4], [5, 8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 8228035871068923067443978168172544), (42, 173354503061213660904400233592520704), (43, 115479827971451150608322700171542528), (45, 116395619238643907421166100954480640), (47, 170754967718449235908645117149315072), (48, 156219226276343221498012075437326336), (49, 220300775761304042612271490520842240), (50, 280258183738416315521016567601037312), (51, 177792009901110981044883637007286272), (53, 175660242240885027034632303323119616), (55, 284023965467726313871504784865886208), (56, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_161 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11640 ecItem_161 = true := by
  decide +kernel

@[expose] def ecItem_162 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [18], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 8228035871068923067443978168172544), (10, 173354503061213660904400233592520704), (11, 115479827971451150608322700171542528), (13, 116395619238643907421166100954480640), (15, 170754967718449235908645117149315072), (16, 156219226276343221498012075437326336), (17, 220300775761304042612271490520842240), (18, 280258183738416315521016567601037312), (19, 177792009901110981044883637007286272), (21, 175660242240885027034632303323119616), (23, 284023965467726313871504784865886208), (24, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_162 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11641 ecItem_162 = true := by
  decide +kernel

@[expose] def ecItem_163 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(39, 16, ⟨5, 41, [51], [3, 4, 8], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_163 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11642 ecItem_163 = true := by
  decide +kernel

@[expose] def ecItem_164 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [19], [4, 5, 6], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_164 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11643 ecItem_164 = true := by
  decide +kernel

@[expose] def ecItem_165 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(91, 6, ⟨10, 16, [12], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (249886398281093663014564984579049772) (0)⟩)]

private theorem hEC_165 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11644 ecItem_165 = true := by
  decide +kernel

@[expose] def ecItem_166 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 6, ⟨26, 32, [28], [4, 7], [25, 26, 27, 28, 29, 30, 31], false, true, false, none, .direct (249886398281093663014564984579049772) (0)⟩)]

private theorem hEC_166 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11645 ecItem_166 = true := by
  decide +kernel

@[expose] def ecItem_167 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(207, 6, ⟨42, 48, [44], [5, 8], [41, 42, 43, 44, 45, 46, 47], false, true, false, none, .direct (249886398281093663014564984579049772) (0)⟩)]

private theorem hEC_167 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11646 ecItem_167 = true := by
  decide +kernel

@[expose] def ecItem_168 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(110, 2, ⟨16, 14, [10], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .direct (33147037483291691139328477204292286119) (0)⟩)]

private theorem hEC_168 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11647 ecItem_168 = true := by
  decide +kernel

@[expose] def ecItem_169 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(167, 2, ⟨32, 30, [26], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .direct (33147037483291691139328477204292286119) (0)⟩)]

private theorem hEC_169 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11648 ecItem_169 = true := by
  decide +kernel

@[expose] def ecItem_170 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(225, 2, ⟨48, 46, [42], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .direct (33147037483291691139328477204292286119) (0)⟩)]

private theorem hEC_170 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11649 ecItem_170 = true := by
  decide +kernel

@[expose] def ecItem_171 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(114, 4, ⟨18, 6, [22], [3], [17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (219149806350008396950270835261637570) (0)⟩)]

private theorem hEC_171 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11650 ecItem_171 = true := by
  decide +kernel

@[expose] def ecItem_172 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 4, ⟨34, 7, [38], [4], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (219149806350008396950270835261637570) (0)⟩)]

private theorem hEC_172 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11651 ecItem_172 = true := by
  decide +kernel

@[expose] def ecItem_173 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(229, 4, ⟨50, 8, [54], [5], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (219149806350008396950270835261637570) (0)⟩)]

private theorem hEC_173 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11652 ecItem_173 = true := by
  decide +kernel

@[expose] def ecItem_174 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 2, ⟨26, 28, [30], [4, 7, 25], [26, 27, 29, 30, 31, 32], false, true, false, none, .direct (8378327977404008122329919416933730008) (0)⟩)]

private theorem hEC_174 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11653 ecItem_174 = true := by
  decide +kernel

@[expose] def ecItem_175 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 2, ⟨42, 44, [46], [5, 8, 41], [42, 43, 45, 46, 47, 48], false, true, false, none, .direct (8378327977404008122329919416933730008) (0)⟩)]

private theorem hEC_175 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11654 ecItem_175 = true := by
  decide +kernel

@[expose] def ecItem_176 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 2, ⟨10, 12, [14], [3, 6, 9], [10, 11, 13, 14, 15, 16], false, true, false, none, .direct (8378327977404008122329919416933730008) (0)⟩)]

private theorem hEC_176 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11655 ecItem_176 = true := by
  decide +kernel

@[expose] def ecItem_177 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(107, 1, ⟨15, 16, [14], [3, 9, 10], [14, 15], false, true, false, none, .direct (170150407251758090327466778315162969163) (7602054812318640366967669141621)⟩)]

private theorem hEC_177 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11656 ecItem_177 = true := by
  decide +kernel

@[expose] def ecItem_178 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(166, 1, ⟨32, 26, [30], [4, 25], [30, 31, 32], false, true, false, none, .direct (71035870031556222148451204425047950) (0)⟩)]

private theorem hEC_178 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11657 ecItem_178 = true := by
  decide +kernel

@[expose] def ecItem_179 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(224, 1, ⟨48, 42, [46], [5, 41], [46, 47, 48], false, true, false, none, .direct (71035870031556222148451204425047950) (0)⟩)]

private theorem hEC_179 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11658 ecItem_179 = true := by
  decide +kernel

@[expose] def ecItem_180 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 1, ⟨16, 10, [14], [3, 9], [14, 15, 16], false, true, false, none, .direct (71035870031556222148451204425047950) (0)⟩)]

private theorem hEC_180 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11659 ecItem_180 = true := by
  decide +kernel

@[expose] def ecItem_181 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 4, ⟨42, 41, [8], [5], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (46737546979118954334350364296494241615) (319688725530541257965360782949965284)⟩)]

private theorem hEC_181 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11660 ecItem_181 = true := by
  decide +kernel

@[expose] def ecItem_182 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(87, 4, ⟨10, 9, [6], [3], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (46737546979118954334350364296494241615) (319688725530541257965360782949965284)⟩)]

private theorem hEC_182 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11661 ecItem_182 = true := by
  decide +kernel

@[expose] def ecItem_183 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(144, 4, ⟨26, 25, [7], [4], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (46737546979118954334350364296494241615) (319688725530541257965360782949965284)⟩)]

private theorem hEC_183 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11662 ecItem_183 = true := by
  decide +kernel

@[expose] def ecItem_184 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(221, 2, ⟨47, 46, [48], [5, 41, 42], [47, 48], false, true, false, none, .direct (391250812105228861776987109804864417) (34759550195147447668590609681070)⟩)]

private theorem hEC_184 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11663 ecItem_184 = true := by
  decide +kernel

@[expose] def ecItem_185 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(106, 2, ⟨15, 14, [16], [3, 9, 10], [15, 16], false, true, false, none, .direct (391250812105228861776987109804864417) (34759550195147447668590609681070)⟩)]

private theorem hEC_185 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11664 ecItem_185 = true := by
  decide +kernel

@[expose] def ecItem_186 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(163, 2, ⟨31, 30, [32], [4, 25, 26], [31, 32], false, true, false, none, .direct (391250812105228861776987109804864417) (34759550195147447668590609681070)⟩)]

private theorem hEC_186 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11665 ecItem_186 = true := by
  decide +kernel

@[expose] def ecItem_187 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [10], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_187 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11666 ecItem_187 = true := by
  decide +kernel

@[expose] def ecItem_188 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [26], [3, 5, 7], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_188 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11667 ecItem_188 = true := by
  decide +kernel

@[expose] def ecItem_189 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [42], [3, 4, 8], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_189 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11668 ecItem_189 = true := by
  decide +kernel

@[expose] def ecItem_190 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 6, ⟨7, 35, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_190 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11669 ecItem_190 = true := by
  decide +kernel

@[expose] def ecItem_191 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 6, ⟨8, 51, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_191 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11670 ecItem_191 = true := by
  decide +kernel

@[expose] def ecItem_192 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_192 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11671 ecItem_192 = true := by
  decide +kernel

@[expose] def ecItem_193 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(193, 0, ⟨40, 4, [39], [33, 34, 38], [39, 40], false, true, false, none, .direct (427757951291686327122808582387778376) (2538731021493185820959315693584)⟩)]

private theorem hEC_193 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11672 ecItem_193 = true := by
  decide +kernel

@[expose] def ecItem_194 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(249, 0, ⟨56, 5, [55], [49, 50, 54], [55, 56], false, true, false, none, .direct (427757951291686327122808582387778376) (2538731021493185820959315693584)⟩)]

private theorem hEC_194 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11673 ecItem_194 = true := by
  decide +kernel

@[expose] def ecItem_195 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(153, 0, ⟨28, 7, [29], [4, 26], [27, 28, 29], false, true, false, none, .direct (4625389669544204534374306789530387) (0)⟩)]

private theorem hEC_195 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11674 ecItem_195 = true := by
  decide +kernel

@[expose] def ecItem_196 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(211, 0, ⟨44, 8, [45], [5, 42], [43, 44, 45], false, true, false, none, .direct (4625389669544204534374306789530387) (0)⟩)]

private theorem hEC_196 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11675 ecItem_196 = true := by
  decide +kernel

@[expose] def ecItem_197 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(95, 0, ⟨12, 6, [13], [3, 10], [11, 12, 13], false, true, false, none, .direct (4625389669544204534374306789530387) (0)⟩)]

private theorem hEC_197 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11676 ecItem_197 = true := by
  decide +kernel

@[expose] def ecItem_198 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(169, 5, ⟨33, 4, [39], [7], [33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (85650537867332443801427430025698469) (0)⟩)]

private theorem hEC_198 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11677 ecItem_198 = true := by
  decide +kernel

@[expose] def ecItem_199 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(227, 5, ⟨49, 5, [55], [8], [49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (85650537867332443801427430025698469) (0)⟩)]

private theorem hEC_199 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11678 ecItem_199 = true := by
  decide +kernel

theorem hEdgeClauseChunk_3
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
    ∀ j, 11629 ≤ j → j < 11679 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11629 + (j - 11629) := by omega
  have hlt : j - 11629 < 50 := by omega
  rw [hsub]
  exact match j - 11629, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11629 ecItem_150 hEC_150 11629 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11630 ecItem_151 hEC_151 11630 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11631 ecItem_152 hEC_152 11631 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11632 ecItem_153 hEC_153 11632 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11633 ecItem_154 hEC_154 11633 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11634 ecItem_155 hEC_155 11634 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11635 ecItem_156 hEC_156 11635 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11636 ecItem_157 hEC_157 11636 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11637 ecItem_158 hEC_158 11637 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11638 ecItem_159 hEC_159 11638 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11639 ecItem_160 hEC_160 11639 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11640 ecItem_161 hEC_161 11640 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11641 ecItem_162 hEC_162 11641 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11642 ecItem_163 hEC_163 11642 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11643 ecItem_164 hEC_164 11643 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11644 ecItem_165 hEC_165 11644 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11645 ecItem_166 hEC_166 11645 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11646 ecItem_167 hEC_167 11646 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11647 ecItem_168 hEC_168 11647 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11648 ecItem_169 hEC_169 11648 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11649 ecItem_170 hEC_170 11649 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11650 ecItem_171 hEC_171 11650 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11651 ecItem_172 hEC_172 11651 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11652 ecItem_173 hEC_173 11652 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11653 ecItem_174 hEC_174 11653 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11654 ecItem_175 hEC_175 11654 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11655 ecItem_176 hEC_176 11655 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11656 ecItem_177 hEC_177 11656 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11657 ecItem_178 hEC_178 11657 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11658 ecItem_179 hEC_179 11658 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11659 ecItem_180 hEC_180 11659 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11660 ecItem_181 hEC_181 11660 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11661 ecItem_182 hEC_182 11661 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11662 ecItem_183 hEC_183 11662 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11663 ecItem_184 hEC_184 11663 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11664 ecItem_185 hEC_185 11664 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11665 ecItem_186 hEC_186 11665 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11666 ecItem_187 hEC_187 11666 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11667 ecItem_188 hEC_188 11667 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11668 ecItem_189 hEC_189 11668 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11669 ecItem_190 hEC_190 11669 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11670 ecItem_191 hEC_191 11670 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11671 ecItem_192 hEC_192 11671 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11672 ecItem_193 hEC_193 11672 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11673 ecItem_194 hEC_194 11673 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11674 ecItem_195 hEC_195 11674 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11675 ecItem_196 hEC_196 11675 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11676 ecItem_197 hEC_197 11676 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11677 ecItem_198 hEC_198 11677 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11678 ecItem_199 hEC_199 11678 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
