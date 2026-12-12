module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220TwinPeak.EdgeRefAll
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_300 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(207, 4, ⟨44, 43, [46], [5, 13, 45], [44, 46, 47, 48, 49], false, true, false, none, .direct (15786652711138291230608585258999562208047809096142163974801094781996320573) (1204075515939655390064310294770043656363827427388500299262)⟩)]

private theorem hEC_300 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9859 ecItem_300 = true := by
  decide +kernel

@[expose] def ecItem_301 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(188, 1, ⟨37, 41, [39], [4, 10, 36, 38], [37, 39, 40], false, true, false, none, .direct (11197728541193565338717356450063116280677992877153433698896017207873273875) (90190433455569817667381835764)⟩)]

private theorem hEC_301 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9860 ecItem_301 = true := by
  decide +kernel

@[expose] def ecItem_302 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(204, 1, ⟨43, 45, [44], [5, 13], [12, 43, 44, 46, 47, 48, 49], false, true, false, some ⟨[12, 44], [(12, 1131895141063536401397882639281259172006204959327426780856320), (44, 113143167981962211900618717917643390634584412324097358428768850411520)]⟩, .directAw (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_302 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9861 ecItem_302 = true := by
  decide +kernel

@[expose] def ecItem_303 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(142, 1, ⟨24, 8, [23], [3, 7], [22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (42890095113997244298051331969475762725686526552179535247819713039610604) (0)⟩)]

private theorem hEC_303 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9862 ecItem_303 = true := by
  decide +kernel

@[expose] def ecItem_304 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(199, 2, ⟨41, 38, [37], [4, 10], [11, 36, 37, 39, 40, 41, 42], false, true, false, none, .direct (202040738729436777157235953082787374611824161051782517846495972151160415) (0)⟩)]

private theorem hEC_304 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9863 ecItem_304 = true := by
  decide +kernel

@[expose] def ecItem_305 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(43, 8, ⟨5, 13, [12], [3, 4], [5, 12, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (36971758719399663089304486833831612920166339390336975647841033822228275) (2185065441263391111993496489070518777384773255994637993681938862210025)⟩)]

private theorem hEC_305 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9864 ecItem_305 = true := by
  decide +kernel

@[expose] def ecItem_306 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(234, 5, ⟨51, 53, [50], [5, 13, 14, 52], [50, 51, 54, 55, 56], false, true, false, none, .direct (6328720468490066311202288486107880106180268501805542469872776229125459373851) (1733463595626512034299619487485284)⟩)]

private theorem hEC_306 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9865 ecItem_306 = true := by
  decide +kernel

@[expose] def ecItem_307 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(156, 2, ⟨29, 30, [9], [4], [9, 10, 11, 29, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (36965191433785077596081234391034289139169569243119921185072423574931199090768) (302819603285438779169908395265217495698561795721348464041430744772931)⟩)]

private theorem hEC_307 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9866 ecItem_307 = true := by
  decide +kernel

@[expose] def ecItem_308 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(17, 7, ⟨3, 27, [16], [4, 5], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 28], [(6, 179085922244092863926095737734278043695810449054700550815219712), (7, 159201759497058879872915700322181972238640285852175205928391376109568), (8, 390042774907281709187553340261679580575923009715969510704071726596096), (16, 115240210641809449182119308641409678217571357985418091780615834697728), (17, 112502517439192132147036882012721024507144680177007422660948095139840), (18, 168473738314719846341566949403101224999701336918044624135819435704320), (19, 147423184872244189506156599134597405540340799778953689546694328320000), (20, 160247706525005186541238074461604347638891367056885658434183932936192), (21, 153716229375750188242501824577011183848851116392301687073104331800576), (23, 253229024585452187617669660441236724567897754780507241446879344459776), (24, 292459635658275053669224573157978294211537338161542927921304624431104), (25, 196939236073715679925959563716173597316441667122323197489539379625984), (26, 224624319643045723883278525388830297236572690304460753899077792432128), (28, 278687431352549371319410046357019096770945573100015598121629413015552)]⟩, .base⟩)]

private theorem hEC_308 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9867 ecItem_308 = true := by
  decide +kernel

@[expose] def ecItem_309 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(59, 4, ⟨6, 7, [17], [3], [6, 15, 16, 17, 18, 19, 20, 21], false, true, false, none, .direct (6254798200032150197923116664685886214991245698240995178845153296401985) (232359895063265078814499414346437540732611107125521533680308455)⟩)]

private theorem hEC_309 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9868 ecItem_309 = true := by
  decide +kernel

@[expose] def ecItem_310 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(41, 17, ⟨5, 4, [12], [3], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (386832970516059202089735132294040159494850685637015366488724316438497929) (30293019544479225836407174473823438277952092236894322515426888640855)⟩)]

private theorem hEC_310 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9869 ecItem_310 = true := by
  decide +kernel

@[expose] def ecItem_311 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(210, 1, ⟨44, 47, [43], [5, 12, 45], [13, 14, 43, 44, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (499164657124245044673043571425478046548481494122540508051286074732120170) (0)⟩)]

private theorem hEC_311 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9870 ecItem_311 = true := by
  decide +kernel

@[expose] def ecItem_312 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(124, 3, ⟨18, 19, [16], [3, 7, 15, 17], [16, 18, 20, 21], false, true, false, none, .direct (57896044618658095737197533328891669983466929512020728262499743733873591760602) (2180143173476063366979562860062385698428261509485710683086367)⟩)]

private theorem hEC_312 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9871 ecItem_312 = true := by
  decide +kernel

@[expose] def ecItem_313 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(109, 1, ⟨15, 17, [6], [3], [6, 7, 8, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (21986999177253988054741447167681485672812034967246204042233779504151848436940) (56256062937981854748387298462036953095862299222947078181170541777027)⟩)]

private theorem hEC_313 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9872 ecItem_313 = true := by
  decide +kernel

@[expose] def ecItem_314 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(73, 3, ⟨8, 24, [7], [3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 27, 28], false, true, false, none, .direct (40218832681851145721306452972161226311415874037084421599072059464421635) (0)⟩)]

private theorem hEC_314 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9873 ecItem_314 = true := by
  decide +kernel

@[expose] def ecItem_315 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(145, 4, ⟨24, 27, [7], [3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28], false, true, false, none, .direct (23527835169079817384443304929551739898173998444915159726087196005210525) (0)⟩)]

private theorem hEC_315 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9874 ecItem_315 = true := by
  decide +kernel

@[expose] def ecItem_316 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(28, 12, ⟨4, 32, [9], [3, 5], [4, 9, 10, 11, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (54541820123223272298039100554665196137446600018210964984853836923979681) (1226758417046225455132657970512651452075669671588979328890730630070288)⟩)]

private theorem hEC_316 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9875 ecItem_316 = true := by
  decide +kernel

@[expose] def ecItem_317 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(215, 3, ⟨45, 44, [48], [5, 12], [13, 14, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (3080043762166046441967831337963904000868001569822486316832276007403) (0)⟩)]

private theorem hEC_317 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9876 ecItem_317 = true := by
  decide +kernel

@[expose] def ecItem_318 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(218, 1, ⟨46, 13, [47], [5, 44], [46, 47], false, true, false, none, .direct (3867837844201400542776829362255113286123173841901402727038979012469828901) (386645530776787328073075795118184973612333369144914419)⟩)]

private theorem hEC_318 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9877 ecItem_318 = true := by
  decide +kernel

@[expose] def ecItem_319 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(216, 2, ⟨45, 48, [49], [5, 12], [13, 14, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (4117620704477628071827268534923326618939829706229953536597550719469) (0)⟩)]

private theorem hEC_319 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9878 ecItem_319 = true := by
  decide +kernel

@[expose] def ecItem_320 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(120, 2, ⟨17, 20, [21], [3, 6], [7, 8, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (4110987983894836975733707642795385368033436914450465009366478087805) (0)⟩)]

private theorem hEC_320 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9879 ecItem_320 = true := by
  decide +kernel

@[expose] def ecItem_321 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(115, 1, ⟨16, 19, [15], [3, 6, 17], [7, 8, 15, 16, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (499748590593385615127596695711298969878874825249107130029903044183666623) (0)⟩)]

private theorem hEC_321 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9880 ecItem_321 = true := by
  decide +kernel

@[expose] def ecItem_322 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(38, 0, ⟨5, 0, [45], [3, 4], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], [(12, 174484216131151962779755285214980559732321407197185748622114816), (13, 156970932858575515769893887642056894791009993859849135027889584996352), (14, 386041462004055922293847821112525035304097000050687490773399113826304), (44, 118505671301379727160140208144643030414761414200358148838305480835072), (45, 106480163221196873910637636096223394657158038197661285615175458619392), (46, 177649935849787556263231260230734457730815395699400427258953154428928), (47, 151831231707821738445650109868326168000715120432315386410828497420288), (48, 155393667620605590982818127512247711826894061217745342561755854798848), (49, 146471219426354281400249021502490925956717694375683822603498613112832), (51, 251778086631813113328240562957761025247823464077985614710208779517952), (52, 299977186227019329916392047935070066385619488312087826368529694720000), (53, 204972267168786239095278642525465488934099129528068856753320330526720), (54, 238019458179381673390596177459763297964045728772089417233317327011840), (55, 280144992630082385138732892022696608878794293212361613659722867539968), (56, 291725788475046122722746386510961396117396483478749226856481833353216)]⟩, .base⟩)]

private theorem hEC_322 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9881 ecItem_322 = true := by
  decide +kernel

@[expose] def ecItem_323 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(215, 3, ⟨45, 44, [49], [5, 12], [13, 14, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (485282545522619090133240102434505524482539659493946564686201941307) (0)⟩)]

private theorem hEC_323 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9882 ecItem_323 = true := by
  decide +kernel

@[expose] def ecItem_324 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(163, 1, ⟨30, 33, [32], [4, 10, 29, 31], [30, 32, 34, 35], false, true, false, none, .direct (95584932459318207837666784164160369125670688460035955575741093672013084093) (633395391733017817351750868480054777898323647634488818875)⟩)]

private theorem hEC_324 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9883 ecItem_324 = true := by
  decide +kernel

@[expose] def ecItem_325 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(44, 1, ⟨5, 14, [48], [3, 4, 12], [5, 13, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_325 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9884 ecItem_325 = true := by
  decide +kernel

@[expose] def ecItem_326 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(168, 2, ⟨31, 34, [35], [4, 9], [10, 11, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (4117398935855378574224756861436022752692888652067838705436453414182) (0)⟩)]

private theorem hEC_326 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9885 ecItem_326 = true := by
  decide +kernel

@[expose] def ecItem_327 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(108, 2, ⟨15, 16, [6], [3], [6, 7, 8, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (36965602482196785001002317568332340143343864432664961605342664140630073134699) (302564839629083223857520748924764466325127977097273151424749263638233)⟩)]

private theorem hEC_327 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9886 ecItem_327 = true := by
  decide +kernel

@[expose] def ecItem_328 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(164, 6, ⟨30, 34, [32], [4, 10, 29, 31], [30, 32, 33], false, true, false, none, .direct (42401839523365900181109770358439355813448002790026208664374771789353594831) (960346812742894819587458128971604200629742159637227846922)⟩)]

private theorem hEC_328 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9887 ecItem_328 = true := by
  decide +kernel

@[expose] def ecItem_329 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(122, 1, ⟨18, 7, [6], [3], [6, 15, 16, 17, 18, 19, 20, 21], false, true, false, none, .direct (35200486861191791108054331876805823416974932724846416995901776485578934130224) (173744618031985717926233482884714983649391332143803238171847527563666)⟩)]

private theorem hEC_329 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9888 ecItem_329 = true := by
  decide +kernel

@[expose] def ecItem_330 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(3, 1, ⟨3, 5, [17], [4], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_330 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9889 ecItem_330 = true := by
  decide +kernel

@[expose] def ecItem_331 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(24, 11, ⟨4, 10, [31], [3, 5], [4, 9, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .base⟩)]

private theorem hEC_331 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9890 ecItem_331 = true := by
  decide +kernel

@[expose] def ecItem_332 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(234, 5, ⟨51, 53, [54], [5, 13, 50, 52], [51, 54, 55, 56], false, true, false, none, .direct (461229223087374194283261941196257008654448042522523287264779789228341670) (3378099866199793757173492988)⟩)]

private theorem hEC_332 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9891 ecItem_332 = true := by
  decide +kernel

@[expose] def ecItem_333 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(214, 4, ⟨45, 43, [48], [5, 12], [13, 14, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (24787515817454163168449162747475014628151613586378530164945645728) (0)⟩)]

private theorem hEC_333 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9892 ecItem_333 = true := by
  decide +kernel

@[expose] def ecItem_334 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(170, 1, ⟨32, 10, [33], [4, 30], [32, 33], false, true, false, none, .direct (3883085971808126408416614763593791709570736891851740639886267373771241413) (389502107620673261837293308912298877129261831925000108)⟩)]

private theorem hEC_334 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9893 ecItem_334 = true := by
  decide +kernel

@[expose] def ecItem_335 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(203, 2, ⟨43, 44, [45], [5], [12, 13, 14, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (29262803134288777219077046227488358182019923681163500689721813614350684) (0)⟩)]

private theorem hEC_335 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9894 ecItem_335 = true := by
  decide +kernel

@[expose] def ecItem_336 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(83, 8, ⟨10, 36, [32], [4, 9, 29, 30], [10, 11, 32, 33, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (644901643464607724423347205695095494997578074464069930559604991616651340) (1209202126498356830631661935208973737556523792084433598948)⟩)]

private theorem hEC_336 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9895 ecItem_336 = true := by
  decide +kernel

@[expose] def ecItem_337 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(34, 10, ⟨4, 39, [9], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42], false, true, false, none, .direct (59687735111207798347081708253373292991749082902379828454091424443555409) (495843308907224340593268782533042586864628200038418492958868741774764)⟩)]

private theorem hEC_337 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9896 ecItem_337 = true := by
  decide +kernel

@[expose] def ecItem_338 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(185, 2, ⟨37, 38, [4], [3], [4, 5, 9, 10, 11, 12, 13, 14, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (17794857308336677124088008964241548585903497541821503920645348474654557502526) (0)⟩)]

private theorem hEC_338 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9897 ecItem_338 = true := by
  decide +kernel

@[expose] def ecItem_339 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(191, 3, ⟨38, 37, [36], [4, 10], [11, 36, 38, 41, 42], false, true, false, none, .direct (42045713028828267153122227841295451764061843443364662393933949605681184963) (0)⟩)]

private theorem hEC_339 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9898 ecItem_339 = true := by
  decide +kernel

@[expose] def ecItem_340 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(170, 1, ⟨32, 10, [30], [4, 29, 31], [30, 32, 33, 34, 35], false, true, false, none, .direct (7486021515302778473272819736997253899266117913284840690364290859479144824356) (369446849072214926615442080351789763353139778122995895817196)⟩)]

private theorem hEC_340 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9899 ecItem_340 = true := by
  decide +kernel

@[expose] def ecItem_341 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(20, 3, ⟨4, 2, [31], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 175093643935894909708100678294244549229021429486724547501621248), (10, 157543542874745329628882126444732034820196271162956724563095796580352), (11, 387450122987134304674342558050973800093497223098448602968280881168384), (30, 118938491476525975579549237031502721954558403808102230532481318125568), (31, 106868806731438830360464795263890481652049090211387132600670463459328), (32, 178298786338937878369176823582204917378619192257231338086963156615168), (33, 152385911731357366808847439261429349747017391876363389378525820616704), (34, 155961273901421469149731949613672131219240908619870206035355928363008), (35, 147005991474727449401805857963647363499469319975624164357281731837952), (37, 252696988373909108474834591105099660821219373169834540846520150786048), (38, 301072196260465910720145634622732793859275935071668554013412715134976), (39, 205720761410395449840119092023704451915932217461231051337328377200640), (40, 238888445646227062537853423810063194943908458404769361527687503413248), (41, 281167202176948075658245809667030669867127993994313117954785285242880), (42, 292790839872342998472895502078160880519146226074434598546022489653248)]⟩, .base⟩)]

private theorem hEC_341 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9900 ecItem_341 = true := by
  decide +kernel

@[expose] def ecItem_342 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(245, 2, ⟨55, 52, [56], [5, 51], [55, 56], false, true, false, none, .direct (77479008940509757542192967508276259552990320032027254967762316493983980968) (451852677992772061252636)⟩)]

private theorem hEC_342 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9901 ecItem_342 = true := by
  decide +kernel

@[expose] def ecItem_343 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(238, 2, ⟨52, 50, [55], [5, 14, 51], [52, 55, 56], false, true, false, none, .direct (108298560008878905152121847415028691037953624950099393713445545689) (858607526674654104037268)⟩)]

private theorem hEC_343 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9902 ecItem_343 = true := by
  decide +kernel

@[expose] def ecItem_344 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(41, 17, ⟨5, 4, [44], [3], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], [(12, 170811477798093831423388682801277217888920032433153888422461440), (13, 149408545583379648334634932118662323765298973737091745143889225318400), (14, 363563078604526080806870975486041090895580332334400989645049329352704), (44, 114379527111298293665634654859731405745592188320060993425787397865472), (45, 110546010823701692433618702087673365947616309926117187202209317650432), (46, 175895252059023059902405641067562020976004692460411543378918757105664), (47, 146777417507647491033373884194151921567478874150344473528219021082624), (48, 153489775051083447975186625306971127026363935904283372998287301804032), (49, 149993587967665896127603258666938899137799373018110377997213399777280), (51, 261645459941708154235894698635976010052318023251612955570196478689280), (52, 307021096267371069730583907363131272668974387651031116113433795231744), (53, 200303997615145109991870261194599176362761261836686295787908559273984), (54, 239984238840270411246404267857084602497985400169568996776655013806080), (55, 273933687205830488052350425770860975816013271763137010407932736569344), (56, 286920934724418100773201089858430136656366965276390234326489567854592)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_344 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9903 ecItem_344 = true := by
  decide +kernel

@[expose] def ecItem_345 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(5, 11, ⟨3, 7, [6], [4, 5], [3, 6, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (37073379672542521144379259311904213481718000317255957469649568953494175) (2191035470335794224984680380062822818769221721700073991345461839762038)⟩)]

private theorem hEC_345 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9904 ecItem_345 = true := by
  decide +kernel

@[expose] def ecItem_346 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(187, 6, ⟨37, 40, [10], [4], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42], false, true, false, none, .direct (30401076922071058115448345029947209701934193127780599737440984248981672) (0)⟩)]

private theorem hEC_346 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9905 ecItem_346 = true := by
  decide +kernel

@[expose] def ecItem_347 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(41, 17, ⟨5, 4, [46], [3], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], [(12, 170811477798093831423388682801277217888920032433153888422461440), (13, 149408545583379648334634932118662323765298973737091745143889225318400), (14, 363563078604526080806870975486041090895580332334400989645049329352704), (44, 114379527111298293665634654859731405745592188320060993425787397865472), (45, 110546010823701692433618702087673365947616309926117187202209317650432), (46, 175895252059023059902405641067562020976004692460411543378918757105664), (47, 146777417507647491033373884194151921567478874150344473528219021082624), (48, 153489775051083447975186625306971127026363935904283372998287301804032), (49, 149993587967665896127603258666938899137799373018110377997213399777280), (51, 261645459941708154235894698635976010052318023251612955570196478689280), (52, 307021096267371069730583907363131272668974387651031116113433795231744), (53, 200303997615145109991870261194599176362761261836686295787908559273984), (54, 239984238840270411246404267857084602497985400169568996776655013806080), (55, 273933687205830488052350425770860975816013271763137010407932736569344), (56, 286920934724418100773201089858430136656366965276390234326489567854592)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_347 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9906 ecItem_347 = true := by
  decide +kernel

@[expose] def ecItem_348 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(238, 2, ⟨52, 50, [13], [5], [12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (62059859096794010660449092754057579002062797612163789100770553500192739) (0)⟩)]

private theorem hEC_348 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9907 ecItem_348 = true := by
  decide +kernel

@[expose] def ecItem_349 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(0, 0, ⟨3, 0, [16], [4, 5], [3, 6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [(6, 179057849258437547161952509406720249436619662107213962848239616), (7, 159185294345073318830142919525215385947890660651022904664406670442496), (8, 389625438497852740260440139663466040158497879160975887076277333524480), (16, 115198616018523790357018236994637171097218617535091283370295951360000), (17, 112515144897398853158154811183700213984787975314642879160176416391168), (18, 168387482994716247657775883679595467299707186823910497359557193367552), (19, 147368637843104932799417359241986917148520176094449346298654956191744), (20, 160244168110219626994710489506390260297388229951517703342143748177920), (21, 153727796896837880815679759084392154721480662471385148901160667578368), (23, 253327101355570900292833471783778272998507984295351634524527443050496), (24, 292394667755893782613658457344793947776546195967366001861689237045248), (25, 196853975966966971997468435232710488072547614074877301301315993862144), (26, 224752205790378874452306427713509445692677762276942851508328835579904), (27, 268884053981780834313044648337235064704379138264751227422736428040192), (28, 278383959523490429120702828169759513603160558262881847198407060357120)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_349 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9908 ecItem_349 = true := by
  decide +kernel

theorem hEdgeClauseChunk_6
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
    ∀ j, 9859 ≤ j → j < 9909 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9859 + (j - 9859) := by omega
  have hlt : j - 9859 < 50 := by omega
  rw [hsub]
  exact match j - 9859, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9859 ecItem_300 hEC_300 9859 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9860 ecItem_301 hEC_301 9860 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9861 ecItem_302 hEC_302 9861 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9862 ecItem_303 hEC_303 9862 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9863 ecItem_304 hEC_304 9863 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9864 ecItem_305 hEC_305 9864 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9865 ecItem_306 hEC_306 9865 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9866 ecItem_307 hEC_307 9866 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9867 ecItem_308 hEC_308 9867 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9868 ecItem_309 hEC_309 9868 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9869 ecItem_310 hEC_310 9869 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9870 ecItem_311 hEC_311 9870 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9871 ecItem_312 hEC_312 9871 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9872 ecItem_313 hEC_313 9872 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9873 ecItem_314 hEC_314 9873 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9874 ecItem_315 hEC_315 9874 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9875 ecItem_316 hEC_316 9875 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9876 ecItem_317 hEC_317 9876 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9877 ecItem_318 hEC_318 9877 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9878 ecItem_319 hEC_319 9878 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9879 ecItem_320 hEC_320 9879 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9880 ecItem_321 hEC_321 9880 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9881 ecItem_322 hEC_322 9881 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9882 ecItem_323 hEC_323 9882 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9883 ecItem_324 hEC_324 9883 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9884 ecItem_325 hEC_325 9884 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9885 ecItem_326 hEC_326 9885 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9886 ecItem_327 hEC_327 9886 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9887 ecItem_328 hEC_328 9887 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9888 ecItem_329 hEC_329 9888 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9889 ecItem_330 hEC_330 9889 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9890 ecItem_331 hEC_331 9890 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9891 ecItem_332 hEC_332 9891 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9892 ecItem_333 hEC_333 9892 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9893 ecItem_334 hEC_334 9893 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9894 ecItem_335 hEC_335 9894 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9895 ecItem_336 hEC_336 9895 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9896 ecItem_337 hEC_337 9896 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9897 ecItem_338 hEC_338 9897 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9898 ecItem_339 hEC_339 9898 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9899 ecItem_340 hEC_340 9899 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9900 ecItem_341 hEC_341 9900 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9901 ecItem_342 hEC_342 9901 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9902 ecItem_343 hEC_343 9902 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9903 ecItem_344 hEC_344 9903 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9904 ecItem_345 hEC_345 9904 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9905 ecItem_346 hEC_346 9905 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9906 ecItem_347 hEC_347 9906 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9907 ecItem_348 hEC_348 9907 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9908 ecItem_349 hEC_349 9908 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220TwinPeak

end
