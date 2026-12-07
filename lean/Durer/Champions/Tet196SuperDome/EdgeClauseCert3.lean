module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_150 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(119, 0, ⟨23, 0, [28], [4, 7], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (675767699158427696963216649434507455) (79720844462753185402137067)⟩)]

private theorem hEC_150 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11033 ecItem_150 = true := by
  decide +kernel

@[expose] def ecItem_151 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(97, 1, ⟨16, 6, [17], [3], [16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (54967917057947785002790015382) (0)⟩)]

private theorem hEC_151 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11034 ecItem_151 = true := by
  decide +kernel

@[expose] def ecItem_152 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [46], [5, 8], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (315856612791441167303367538420373) (0)⟩)]

private theorem hEC_152 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11035 ecItem_152 = true := by
  decide +kernel

@[expose] def ecItem_153 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [30], [3, 5, 28], [4, 7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 31, 33, 34], [(7, 3122309825858425279681134592), (23, 4852801660231837763371234358198272), (24, 4785607027209715430151765398388736), (26, 4748705521656772850884827961884672), (27, 2906815107120158376378270364991488), (29, 2916698879588861182704804821991424), (30, 7282251597803014094781557795454976), (31, 7445636826951851288585773693009920), (33, 7434572339661477743419600997974016), (34, 3573077884998890773093809119035392)]⟩, .base⟩)]

private theorem hEC_153 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11036 ecItem_153 = true := by
  decide +kernel

@[expose] def ecItem_154 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [41], [3, 4, 44], [5, 8, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 45, 47, 48], [(8, 1716713280969510100240695296), (37, 4852800883813577647539726810349568), (38, 4785606202003134770988000028393472), (40, 4748704692801332250838687824216064), (41, 2906813991459083973603875694313472), (43, 2916697761384482293020366961901568), (45, 7445636478684037791792269459718144), (47, 7434571991456535362115317343977472), (48, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_154 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11037 ecItem_154 = true := by
  decide +kernel

@[expose] def ecItem_155 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 36, [28], [3, 5, 30], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34], [(7, 1716713280969510100240695296), (23, 4852800883813577647539726810349568), (24, 4785606202003134770988000028393472), (26, 4748704692801332250838687824216064), (27, 2906813991459083973603875694313472), (29, 2916697761384482293020366961901568), (31, 7445636478684037791792269459718144), (33, 7434571991456535362115317343977472), (34, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_155 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11038 ecItem_155 = true := by
  decide +kernel

@[expose] def ecItem_156 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 1, ⟨8, 37, [5], [3, 4], [5, 8, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[5, 41, 42, 44, 48, 49], [(5, 3015940786863842543655714816), (41, 100019126419787057278549166864296050688), (42, 100239312772650432421628018551735451648), (44, 59304982391701071422816903190368223232), (48, 92479665050133099275774477495984717824), (49, 92399160914402842054755903194565443584)]⟩, .direct (251943691191474055005114761088034488603) (47827870454290231118317608861818831471)⟩)]

private theorem hEC_156 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11039 ecItem_156 = true := by
  decide +kernel

@[expose] def ecItem_157 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(164, 1, ⟨36, 30, [35], [4, 7], [34, 35, 36], false, true, false, none, .direct (1938510504354028363363191219994905) (10304348586740925675538)⟩)]

private theorem hEC_157 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11040 ecItem_157 = true := by
  decide +kernel

@[expose] def ecItem_158 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(134, 1, ⟨26, 23, [25], [4], [24, 25, 26], false, true, false, none, .direct (1367494751166318901742322414967426968) (1286996525062673361917)⟩)]

private theorem hEC_158 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11041 ecItem_158 = true := by
  decide +kernel

@[expose] def ecItem_159 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 3, ⟨13, 15, [9], [3, 6], [9, 10, 11, 12, 13, 14], false, true, false, none, .direct (170141182928182819491833028809383629353) (758855182961725273978258832347)⟩)]

private theorem hEC_159 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11042 ecItem_159 = true := by
  decide +kernel

@[expose] def ecItem_160 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [49], [3, 4], [5, 8, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 1248586409281363758918139904), (38, 5598575654961342805159118330920960), (40, 5562070911101163068317956202037248), (41, 3116134685264998522193907596394496), (43, 3119195548493085135297347850338304), (44, 7007930737259068647063736423546880), (45, 6956183049535228689509728988954624), (47, 6944059396890576763019532557090816), (48, 3818114632494728037101804854444032), (50, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_160 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11043 ecItem_160 = true := by
  decide +kernel

@[expose] def ecItem_161 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(148, 5, ⟨30, 33, [35], [4, 7], [30, 31, 32, 34, 35, 36], false, true, false, none, .direct (7201472212522794290381576897562313250) (1368370444692291139035379)⟩)]

private theorem hEC_161 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11044 ecItem_161 = true := by
  decide +kernel

@[expose] def ecItem_162 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(93, 0, ⟨15, 3, [9], [6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (21561861655000322038955922200319950960) (14976205138915863788900445317)⟩)]

private theorem hEC_162 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11045 ecItem_162 = true := by
  decide +kernel

@[expose] def ecItem_163 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(161, 1, ⟨35, 34, [7], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .direct (29591060043273602727857837493093296952) (6629684134505188903378431412545)⟩)]

private theorem hEC_163 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11046 ecItem_163 = true := by
  decide +kernel

@[expose] def ecItem_164 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(210, 3, ⟨48, 8, [49], [5, 44], [48, 49, 50], false, true, false, none, .direct (1792956615907695475624549762712523) (114334277370172713732745)⟩)]

private theorem hEC_164 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11047 ecItem_164 = true := by
  decide +kernel

@[expose] def ecItem_165 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(187, 0, ⟨42, 8, [41], [5, 37], [41, 42, 43], false, true, false, none, .direct (3938638553398779048719019374531537) (360685837114088213470587)⟩)]

private theorem hEC_165 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11048 ecItem_165 = true := by
  decide +kernel

@[expose] def ecItem_166 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 3, ⟨38, 39, [37], [5, 8], [37, 38, 40, 41, 42, 43], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_166 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11049 ecItem_166 = true := by
  decide +kernel

@[expose] def ecItem_167 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(85, 2, ⟨12, 11, [9], [3, 6], [9, 10, 12, 13, 14, 15], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_167 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11050 ecItem_167 = true := by
  decide +kernel

@[expose] def ecItem_168 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(32, 2, ⟨5, 3, [4], [], [4, 5, 7, 8, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[4, 8, 37, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(4, 168078900528830548939497203921059840), (8, 137659224129481268724447000212233256960), (37, 81798577330710497203918662440073560064), (38, 83332260691080827404822147227350728704), (40, 83695638278052448423034190785859813376), (41, 104058210512556841292255514641915969536), (43, 104004122709975186279650645281167376384), (44, 62222617684481866118124238758532349952), (45, 63011941769255870331217944303500263424), (47, 63141244598707870675459409606948683776), (48, 96541406255821441684709932377143508992), (50, 96566366733558651288255755586600173568)]⟩, .direct (9693123051089480487627763082214191696) (4457010228026531592812226900387990281)⟩)]

private theorem hEC_168 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11051 ecItem_168 = true := by
  decide +kernel

@[expose] def ecItem_169 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(188, 3, ⟨42, 41, [8], [5], [8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (28957398172036956526117478464341355126) (1082034024300972595339844450540500512)⟩)]

private theorem hEC_169 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11052 ecItem_169 = true := by
  decide +kernel

@[expose] def ecItem_170 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(139, 3, ⟨27, 29, [7], [4], [7, 23, 24, 25, 26, 27, 28, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (169489290717169564078039880529175130090) (777739508067442008644583359712624777)⟩)]

private theorem hEC_170 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11053 ecItem_170 = true := by
  decide +kernel

@[expose] def ecItem_171 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(116, 0, ⟨22, 3, [20], [6, 21], [16, 17, 18, 19, 20, 22], false, true, false, none, .direct (54730836070760678839445980453472) (0)⟩)]

private theorem hEC_171 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11054 ecItem_171 = true := by
  decide +kernel

@[expose] def ecItem_172 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(49, 3, ⟨6, 14, [21], [3], [6, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (2313754115382491088193496331575) (0)⟩)]

private theorem hEC_172 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11055 ecItem_172 = true := by
  decide +kernel

@[expose] def ecItem_173 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(218, 1, ⟨50, 44, [49], [5, 8], [48, 49, 50], false, true, false, none, .direct (1938510504354028363363191219994905) (10304348586740925675538)⟩)]

private theorem hEC_173 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11056 ecItem_173 = true := by
  decide +kernel

@[expose] def ecItem_174 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(186, 3, ⟨41, 43, [8], [5], [8, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (169489290717169564078039880529175130090) (777739508067442008644583359712624777)⟩)]

private theorem hEC_174 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11057 ecItem_174 = true := by
  decide +kernel

@[expose] def ecItem_175 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 0, ⟨10, 2, [11], [3, 9], [10, 11, 12], false, true, false, none, .direct (543342291004229955160595393413971) (2527132376398093775190)⟩)]

private theorem hEC_175 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11058 ecItem_175 = true := by
  decide +kernel

@[expose] def ecItem_176 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [49], [5, 8], [44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (90184367832349974452505439069245618) (5310732563291449578754529154)⟩)]

private theorem hEC_176 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11059 ecItem_176 = true := by
  decide +kernel

@[expose] def ecItem_177 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(91, 3, ⟨14, 13, [6], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (28957398172036956526117478464341355126) (1082034024300972595339844450540500512)⟩)]

private theorem hEC_177 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11060 ecItem_177 = true := by
  decide +kernel

@[expose] def ecItem_178 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(166, 0, ⟨37, 1, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (11734199731912331388551041414221731839) (3873634305632998475243031407600177)⟩)]

private theorem hEC_178 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11061 ecItem_178 = true := by
  decide +kernel

@[expose] def ecItem_179 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (38064183336172856880027176862762763) (31591099449208446910606718820759506)⟩)]

private theorem hEC_179 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11062 ecItem_179 = true := by
  decide +kernel

@[expose] def ecItem_180 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [7], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, none, .direct (38677446010076631144131864894005165) (1721896237600830402334970818412512)⟩)]

private theorem hEC_180 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11063 ecItem_180 = true := by
  decide +kernel

@[expose] def ecItem_181 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(169, 2, ⟨37, 40, [8], [5], [8, 37, 38, 39, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (169943151265249545626484257818789209977) (304869673747027100204101386665582250)⟩)]

private theorem hEC_181 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11064 ecItem_181 = true := by
  decide +kernel

@[expose] def ecItem_182 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(120, 6, ⟨23, 7, [25], [4], [23, 24, 25, 26, 27, 28, 29], false, true, false, none, .direct (13506243219224489654541746788369694) (0)⟩)]

private theorem hEC_182 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11065 ecItem_182 = true := by
  decide +kernel

@[expose] def ecItem_183 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(100, 2, ⟨16, 21, [18], [3, 6], [16, 17, 18, 19, 20, 22], false, true, false, none, .direct (358305784338484936775098664623214) (0)⟩)]

private theorem hEC_183 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11066 ecItem_183 = true := by
  decide +kernel

@[expose] def ecItem_184 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(53, 8, ⟨7, 1, [23], [4], [7, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (623514886615251747984903465440) (0)⟩)]

private theorem hEC_184 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11067 ecItem_184 = true := by
  decide +kernel

@[expose] def ecItem_185 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [28], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_185 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11068 ecItem_185 = true := by
  decide +kernel

@[expose] def ecItem_186 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [14], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_186 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11069 ecItem_186 = true := by
  decide +kernel

@[expose] def ecItem_187 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [8], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, none, .direct (38677446010076631144131864894005165) (1721896237600830402334970818412512)⟩)]

private theorem hEC_187 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11070 ecItem_187 = true := by
  decide +kernel

@[expose] def ecItem_188 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 1, ⟨37, 39, [8], [5], [8, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (135410315863723515301107798175341863423) (26996588789703871312044607655457297)⟩)]

private theorem hEC_188 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11071 ecItem_188 = true := by
  decide +kernel

@[expose] def ecItem_189 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(147, 6, ⟨30, 32, [35], [4, 7], [30, 31, 33, 34, 35, 36], false, true, false, none, .direct (8741969855230806541739951244191461558) (1469097608901774192728237595)⟩)]

private theorem hEC_189 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11072 ecItem_189 = true := by
  decide +kernel

@[expose] def ecItem_190 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [17], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_190 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11073 ecItem_190 = true := by
  decide +kernel

@[expose] def ecItem_191 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(172, 0, ⟨38, 1, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (14199731999942410944353555252944368814) (111205966854726818480233866775687109)⟩)]

private theorem hEC_191 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11074 ecItem_191 = true := by
  decide +kernel

@[expose] def ecItem_192 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [44], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 44, 47, 48, 50], [(8, 2674607135707070072839208960), (37, 4862563242238098338961589404696576), (38, 4685573210785995068359687924613120), (40, 4647801603541040118939990263595008), (41, 2958337343698023164765233376919552), (43, 2949121345996545845411430912753664), (44, 6730930401455103057198065758765056), (47, 6802454831512964832139291549237248), (48, 3655644000103658599566919612760064), (50, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_192 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11075 ecItem_192 = true := by
  decide +kernel

@[expose] def ecItem_193 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 29, [23], [3, 5, 28], [4, 7, 23, 24, 25, 26, 27, 30, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 30, 31, 33, 34, 36], [(7, 3351324124962364073642557440), (23, 5693454558014098008341024610451456), (24, 5622277047742572281161829064900608), (26, 5585533299799562259732342008446976), (27, 3109944754201582416970950144688128), (30, 6991410324985795672482668320129024), (31, 6935329101601979146257710129872896), (33, 6923257244945082216460400929538048), (34, 3809499899523213907037380218454016), (36, 3807804734318875416949095730774016)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_193 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11076 ecItem_193 = true := by
  decide +kernel

@[expose] def ecItem_194 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(212, 1, ⟨48, 50, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49], false, true, false, none, .direct (175803184263149624198489001086834032571) (3052656204341709089923554104132)⟩)]

private theorem hEC_194 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11077 ecItem_194 = true := by
  decide +kernel

@[expose] def ecItem_195 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 8, ⟨6, 16, [20], [3], [6, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22], false, true, false, none, .direct (283477951967086697483738297430) (0)⟩)]

private theorem hEC_195 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11078 ecItem_195 = true := by
  decide +kernel

@[expose] def ecItem_196 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(155, 3, ⟨33, 30, [32], [4], [31, 32, 33], false, true, false, none, .direct (244028006729548950075075365121415222) (4154480658290634089866)⟩)]

private theorem hEC_196 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11079 ecItem_196 = true := by
  decide +kernel

@[expose] def ecItem_197 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(101, 3, ⟨16, 22, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21], false, true, false, none, .direct (169267616907257989325805650124339843660) (2132268886114445022995709860898965699)⟩)]

private theorem hEC_197 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11080 ecItem_197 = true := by
  decide +kernel

@[expose] def ecItem_198 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 1, ⟨37, 39, [42], [5, 8], [37, 38, 40, 41, 42, 43], false, true, false, none, .direct (44442574654538176866453358190724826415) (387195267277177957857811463)⟩)]

private theorem hEC_198 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11081 ecItem_198 = true := by
  decide +kernel

@[expose] def ecItem_199 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 0, ⟨44, 2, [8], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (2418344943962060309311045085985475791) (918908066113306466308582355152480176)⟩)]

private theorem hEC_199 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11082 ecItem_199 = true := by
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
    ∀ j, 11033 ≤ j → j < 11083 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11033 + (j - 11033) := by omega
  have hlt : j - 11033 < 50 := by omega
  rw [hsub]
  exact match j - 11033, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11033 ecItem_150 hEC_150 11033 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11034 ecItem_151 hEC_151 11034 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11035 ecItem_152 hEC_152 11035 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11036 ecItem_153 hEC_153 11036 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11037 ecItem_154 hEC_154 11037 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11038 ecItem_155 hEC_155 11038 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11039 ecItem_156 hEC_156 11039 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11040 ecItem_157 hEC_157 11040 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11041 ecItem_158 hEC_158 11041 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11042 ecItem_159 hEC_159 11042 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11043 ecItem_160 hEC_160 11043 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11044 ecItem_161 hEC_161 11044 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11045 ecItem_162 hEC_162 11045 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11046 ecItem_163 hEC_163 11046 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11047 ecItem_164 hEC_164 11047 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11048 ecItem_165 hEC_165 11048 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11049 ecItem_166 hEC_166 11049 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11050 ecItem_167 hEC_167 11050 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11051 ecItem_168 hEC_168 11051 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11052 ecItem_169 hEC_169 11052 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11053 ecItem_170 hEC_170 11053 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11054 ecItem_171 hEC_171 11054 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11055 ecItem_172 hEC_172 11055 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11056 ecItem_173 hEC_173 11056 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11057 ecItem_174 hEC_174 11057 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11058 ecItem_175 hEC_175 11058 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11059 ecItem_176 hEC_176 11059 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11060 ecItem_177 hEC_177 11060 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11061 ecItem_178 hEC_178 11061 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11062 ecItem_179 hEC_179 11062 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11063 ecItem_180 hEC_180 11063 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11064 ecItem_181 hEC_181 11064 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11065 ecItem_182 hEC_182 11065 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11066 ecItem_183 hEC_183 11066 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11067 ecItem_184 hEC_184 11067 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11068 ecItem_185 hEC_185 11068 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11069 ecItem_186 hEC_186 11069 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11070 ecItem_187 hEC_187 11070 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11071 ecItem_188 hEC_188 11071 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11072 ecItem_189 hEC_189 11072 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11073 ecItem_190 hEC_190 11073 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11074 ecItem_191 hEC_191 11074 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11075 ecItem_192 hEC_192 11075 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11076 ecItem_193 hEC_193 11076 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11077 ecItem_194 hEC_194 11077 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11078 ecItem_195 hEC_195 11078 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11079 ecItem_196 hEC_196 11079 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11080 ecItem_197 hEC_197 11080 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11081 ecItem_198 hEC_198 11081 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11082 ecItem_199 hEC_199 11082 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
