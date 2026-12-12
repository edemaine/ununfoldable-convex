module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220TwinPeak.EdgeRefAll
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_400 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(116, 6, ⟨16, 20, [19], [3, 7, 15, 17], [16, 18, 19], false, true, false, none, .direct (4685690470149212116572575052119984167460143480364582086541506404554646663) (0)⟩)]

private theorem hEC_400 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9959 ecItem_400 = true := by
  decide +kernel

@[expose] def ecItem_401 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(8, 17, ⟨3, 17, [18], [4, 5, 6], [3, 7, 8, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_401 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9960 ecItem_401 = true := by
  decide +kernel

@[expose] def ecItem_402 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(127, 2, ⟨20, 17, [16], [3, 7, 15], [16, 18, 19, 20, 21], false, true, false, none, .direct (22203648247395983732338063763375728841635192195374567748370326894862744352735) (448446603715591799772780786101451954239110559894002796502275)⟩)]

private theorem hEC_402 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9961 ecItem_402 = true := by
  decide +kernel

@[expose] def ecItem_403 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(144, 3, ⟨24, 23, [8], [3, 7], [8, 22, 24, 27, 28], false, true, false, none, .direct (810945590376019206275978064753567556334308658572925230379641168524344336706) (2317788791205890965100651839125032494)⟩)]

private theorem hEC_403 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9962 ecItem_403 = true := by
  decide +kernel

@[expose] def ecItem_404 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(193, 5, ⟨38, 42, [10], [4], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41], false, true, false, none, .directAw (1157920892373161954235709850086879078532699846656405640394575840079131296399)⟩)]

private theorem hEC_404 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9963 ecItem_404 = true := by
  decide +kernel

@[expose] def ecItem_405 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(223, 2, ⟨48, 45, [44], [5, 12], [13, 14, 43, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (577763929201593513778952318746056772772701009607747191360033253589453394727) (0)⟩)]

private theorem hEC_405 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9964 ecItem_405 = true := by
  decide +kernel

@[expose] def ecItem_406 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(187, 6, ⟨37, 40, [39], [4, 10, 36, 38], [37, 39, 41, 42], false, true, false, none, .direct (32001024587060257719682946086893609476557787928045497328805517597895564461) (384969016617438703783741805624)⟩)]

private theorem hEC_406 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9965 ecItem_406 = true := by
  decide +kernel

@[expose] def ecItem_407 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(151, 3, ⟨27, 23, [28], [3, 24], [27, 28], false, true, false, none, .direct (10783755308067302616965512706635642598941140563461421923125651927499215638) (13606591393127654099623)⟩)]

private theorem hEC_407 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9966 ecItem_407 = true := by
  decide +kernel

@[expose] def ecItem_408 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(162, 2, ⟨30, 32, [29], [4, 9, 31], [10, 11, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (39014649519418753890460170677322278190377236986726876325956419765440624752) (0)⟩)]

private theorem hEC_408 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9967 ecItem_408 = true := by
  decide +kernel

@[expose] def ecItem_409 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(89, 3, ⟨11, 38, [10], [4], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42], false, true, false, none, .direct (40214110180587303768119081849671145185791697026478326927046118823703881) (0)⟩)]

private theorem hEC_409 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9968 ecItem_409 = true := by
  decide +kernel

@[expose] def ecItem_410 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(192, 4, ⟨38, 41, [10], [4], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 42], false, true, false, none, .direct (23523412100751178561261316412515271485137589810287608946476042808742840) (0)⟩)]

private theorem hEC_410 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9969 ecItem_410 = true := by
  decide +kernel

@[expose] def ecItem_411 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(113, 5, ⟨16, 17, [3], [4], [3, 5, 6, 7, 8, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (19913152868174086850044100567389517597699940228348770728429274658337816873853) (0)⟩)]

private theorem hEC_411 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9970 ecItem_411 = true := by
  decide +kernel

@[expose] def ecItem_412 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(222, 1, ⟨48, 44, [49], [5, 45], [48, 49], false, true, false, none, .direct (69824920873650425068173844534978854823088902564681351345964743836729754100) (40180335594116345351821633415931395329657228763963)⟩)]

private theorem hEC_412 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9971 ecItem_412 = true := by
  decide +kernel

@[expose] def ecItem_413 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(70, 4, ⟨8, 3, [22], [7], [8, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (6744642224504392594841083277733193175800214852834446328072562776908988403) (0)⟩)]

private theorem hEC_413 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9972 ecItem_413 = true := by
  decide +kernel

@[expose] def ecItem_414 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(210, 1, ⟨44, 47, [48], [5, 13, 43, 45], [44, 46, 48, 49], false, true, false, none, .direct (1096466011534500395386927979752559066641506341617589489956140432927586) (0)⟩)]

private theorem hEC_414 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9973 ecItem_414 = true := by
  decide +kernel

@[expose] def ecItem_415 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(144, 3, ⟨24, 23, [27], [3, 8, 22], [24, 27, 28], false, true, false, none, .direct (625693428386347387470053877945417967588349572309564893855579430278) (27626551294235632626200358)⟩)]

private theorem hEC_415 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9974 ecItem_415 = true := by
  decide +kernel

@[expose] def ecItem_416 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(90, 0, ⟨12, 0, [13], [5], [12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (7811049220867763325557611929787856797807621031041700961126455728480882) (887166814300298063773667528468808443245713744495049914431230160)⟩)]

private theorem hEC_416 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9975 ecItem_416 = true := by
  decide +kernel

@[expose] def ecItem_417 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(25, 4, ⟨4, 11, [9], [3, 5], [4, 9, 10, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (11806882502077150788114720988857480461703941703146803120827850579728297) (48176704105490335256728545743311108106783728444671190264335138985627)⟩)]

private theorem hEC_417 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9976 ecItem_417 = true := by
  decide +kernel

@[expose] def ecItem_418 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(5, 11, ⟨3, 7, [5], [4], [3, 5, 6, 8, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 8, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28], [(5, 652461527051774795369705591978672425050229074439404844183744092831744), (6, 262466890928068733789388065498897293736023447262683618690806715382138667008), (8, 289791374917396785733137037213854991450603644863289936883929628095409029120), (16, 177133899991402072725189311161552502440564518121924625779322649749504393216), (17, 171116085903345726539083755335404787970750333652080769438257765912944836608), (18, 148477331053227474089427554991578499841865927749109093823695983262188961792), (19, 153505022117496590744517896756841155929597538178358144886010914957086949376), (20, 135600470868609669858065261287304675100325948920372055335745909025098694656), (21, 138510263028068215626049474328064534550295530398567041070160812718675722240), (23, 176314591368293785090879735832640503588835551434801798780864611955893075968), (24, 162219316770778332145860204829746322737680271787536304297633444292626219008), (25, 136502343733179594151339232003344273207799447866598290393377315295829426176), (26, 153371801824393693513855813248561846113848223189481156186589162534751698944), (27, 123376639688974532205143802895724845820061691150718341993171099384929058816), (28, 126445268121395411641000966498289028502890042997702618343023582573506854912)]⟩, .direct (11941577396379550630420941268738204134437801808872277371687083068344043903) (177261808279623948510942267617416101147181545886923494226070682277163075)⟩)]

private theorem hEC_418 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9977 ecItem_418 = true := by
  decide +kernel

@[expose] def ecItem_419 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(39, 16, ⟨5, 2, [44], [3, 4], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[12, 13, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], [(12, 178729533724688142074480182487744763635499478737199141778096128), (13, 158748840094948215667433571722313746561627858532093055260240985980928), (14, 388557617837782399993083571329213527748756739125524833280253566648320), (44, 114882491352549789719244339662589339916559203909294050020554962894848), (45, 112206436967839150735652556573421529708631015309156990744986929594368), (46, 167925138462082403563405796611574765474602391117247661471777794555904), (47, 146963712875196024842852337760040381418292654665774043673066450452480), (48, 159804478815259485680456877991472033487992933552628728398591154978816), (49, 153305683415696794148585308274987140475882909282044319105484098371584), (51, 252632927085055165986166549979476710423877770787861789183309154091008), (52, 291593337633102626466001376848770505510726080010491749866043248476160), (53, 196313543450214600452229550809278946849297658253638536754727072301056), (54, 224135980711662320038244396671739056865758026868197244545670265700352), (55, 268146941020091754919962377798470676682430933674210761515691482808320), (56, 277620123732031559676986930908607982369680625843382718200409250332672)]⟩, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_419 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9978 ecItem_419 = true := by
  decide +kernel

@[expose] def ecItem_420 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(42, 15, ⟨5, 12, [44], [3, 4], [5, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (466131314989635097882729726287233173627296451674905742576422743) (0)⟩)]

private theorem hEC_420 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9979 ecItem_420 = true := by
  decide +kernel

@[expose] def ecItem_421 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(209, 2, ⟨44, 46, [43], [5, 12, 45], [13, 14, 43, 44, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (39017075510824261834825019070135502325148397749732564103761338120867658831) (0)⟩)]

private theorem hEC_421 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9980 ecItem_421 = true := by
  decide +kernel

@[expose] def ecItem_422 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(220, 3, ⟨46, 47, [44], [5, 12], [13, 14, 43, 44, 45, 46, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (875667715827089176988057299840115838180978216960788995790069486535436311712) (0)⟩)]

private theorem hEC_422 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9981 ecItem_422 = true := by
  decide +kernel

@[expose] def ecItem_423 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(43, 8, ⟨5, 13, [44], [3, 4], [5, 12, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[12, 14, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], [(12, 58007247277854080233159344571545176166843048489183470789066752), (14, 364300044146093659714971668972183159803939360630341751446662232932352), (44, 114308886599911027087871080215040464158986154758191358315278903541760), (45, 110593507563853693695021213302904880440636015629923220757044118159360), (46, 175827067242684247326269573569698139903351712107291264265236238041088), (47, 146688902573030294853613683656598044994032848513542192822151611940864), (48, 153590282720049938344074186410458403994464937683485317401148198486016), (49, 150067178222901685775121049103733229340941044877081187845191820640256), (51, 261903824903217794893875978194767871450723290502007157330380540870656), (52, 307220320380540064843572962481024898809521683554293492073117587079168), (53, 200394276159272291584032022249615547272538871563614579765075012222976), (54, 240145815513341865910374647433926585612545905051413975794358375415808), (55, 273969065348452122071635926737699905333897376506792674617915464482816), (56, 286969315881484911741370150494051480763566980148998837112948960264192)]⟩, .base⟩)]

private theorem hEC_423 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9982 ecItem_423 = true := by
  decide +kernel

@[expose] def ecItem_424 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(224, 3, ⟨48, 49, [44], [5, 13, 43, 45], [44, 46, 47, 48], false, true, false, none, .direct (3032832502877412563076672134940817839167296024498971220478550086510799941148) (15927058184842165961485444844395284624389766586467845116266)⟩)]

private theorem hEC_424 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9983 ecItem_424 = true := by
  decide +kernel

@[expose] def ecItem_425 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(160, 4, ⟨30, 29, [10], [4], [9, 10, 11, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (39062481168196815492885220660133836343576839028487507864985078898296587) (0)⟩)]

private theorem hEC_425 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9984 ecItem_425 = true := by
  decide +kernel

@[expose] def ecItem_426 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(140, 6, ⟨23, 26, [7], [3], [6, 7, 8, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28], false, true, false, none, .direct (30409213768794533113307689175913904079087265144020203237685864935603305) (0)⟩)]

private theorem hEC_426 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9985 ecItem_426 = true := by
  decide +kernel

@[expose] def ecItem_427 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(74, 5, ⟨9, 2, [10], [4], [9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (7810118867070977719618047417607881512630414272118317469711175249994374) (890247058312078992204201009622565907626451823161211169067811347)⟩)]

private theorem hEC_427 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9986 ecItem_427 = true := by
  decide +kernel

@[expose] def ecItem_428 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(245, 2, ⟨55, 52, [13], [5, 12, 45], [13, 14, 43, 44, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (14658219203357199739630529933767428964553326189985965996020065448608336877367) (111451711275708742868230839777019148444779335216571317592708938)⟩)]

private theorem hEC_428 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9987 ecItem_428 = true := by
  decide +kernel

@[expose] def ecItem_429 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(140, 6, ⟨23, 26, [22], [3, 7, 8, 24], [22, 23, 25, 27, 28], false, true, false, none, .direct (638999548427665934847972598957500906670218940571542755128511410369815490460) (449629347815476714969253558274180)⟩)]

private theorem hEC_429 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9988 ecItem_429 = true := by
  decide +kernel

@[expose] def ecItem_430 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(239, 3, ⟨52, 51, [55], [5, 14, 50], [52, 55, 56], false, true, false, none, .direct (625446613544688511279937595661092033916635090924254398290693285664) (27547093592731886540206251)⟩)]

private theorem hEC_430 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9989 ecItem_430 = true := by
  decide +kernel

@[expose] def ecItem_431 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(41, 17, ⟨5, 4, [45], [3], [5, 12, 13, 14, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (57896044618658097711785492504343953926634992332820282019728792003956564819968)⟩)]

private theorem hEC_431 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9990 ecItem_431 = true := by
  decide +kernel

@[expose] def ecItem_432 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(11, 15, ⟨3, 20, [17], [4, 5], [3, 6, 7, 8, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 26, 27, 28], false, true, false, some ⟨[6, 7, 8, 16, 17, 18, 19, 21, 23, 24, 25, 26, 27, 28], [(6, 179077892570160604606333255712518575264629417336722239325732864), (7, 159947856788072913456953577453994120896732298164766539081453188153344), (8, 391580724039318059587450917269767212774975018013842501114985946546176), (16, 117400896279307736186793307229033846222515105558872316875975434436608), (17, 111342620955795989658214079269528185584852477003707041984791342743552), (18, 173118281112739540853213355834218971426073770482917050287759130886144), (19, 150241221077197499193950592927992959227115903490440777803597782974464), (21, 152468346317437515962744346623499886184716491204463395075007063261184), (23, 247855874847022696385702728885670547083192788609396346468827597373440), (24, 285870534238205782574616627982211533335653803477058900071577481641984), (25, 201416841863398558611175958976607049698693495245068298962720480296960), (26, 229160226256637341216076513494941846712370805446589953807977975644160), (27, 275142033440609232844338901720882736974917534774345032829956723310592), (28, 285450964351134279941988583855969690819368106062130263379730449301504)]⟩, .base⟩)]

private theorem hEC_432 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9991 ecItem_432 = true := by
  decide +kernel

@[expose] def ecItem_433 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(186, 5, ⟨37, 39, [36], [4, 10, 11, 38], [36, 37, 40, 41, 42], false, true, false, none, .direct (6328750053162579214898561690304117180354672265631249440001990802378857367473) (1737906166297008969972228424653953)⟩)]

private theorem hEC_433 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9992 ecItem_433 = true := by
  decide +kernel

@[expose] def ecItem_434 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(160, 4, ⟨30, 29, [33], [4, 10, 31], [30, 32, 33, 34, 35], false, true, false, none, .direct (7868659162401119977173711266008397874612487081686243113684261235443910) (0)⟩)]

private theorem hEC_434 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9993 ecItem_434 = true := by
  decide +kernel

@[expose] def ecItem_435 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(70, 4, ⟨8, 3, [24], [7], [8, 22, 23, 24, 25, 26, 27, 28], false, true, false, none, .direct (163059199558514918810932523622810679069428663059366615435836892906846921285) (8380497682372573328084488230032647642)⟩)]

private theorem hEC_435 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9994 ecItem_435 = true := by
  decide +kernel

@[expose] def ecItem_436 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(144, 3, ⟨24, 23, [28], [3, 8, 22], [24, 27, 28], false, true, false, none, .direct (4701894694391810057940138381885517562287662835129312606438694797) (0)⟩)]

private theorem hEC_436 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9995 ecItem_436 = true := by
  decide +kernel

@[expose] def ecItem_437 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(190, 2, ⟨38, 36, [37], [4, 10], [11, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (103485061680878589532344371658094447882827411531904412665991073808347854) (0)⟩)]

private theorem hEC_437 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9996 ecItem_437 = true := by
  decide +kernel

@[expose] def ecItem_438 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(23, 18, ⟨4, 9, [30], [3, 5], [4, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (467688532596776860457929935368990371055223275904778271274069333) (0)⟩)]

private theorem hEC_438 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9997 ecItem_438 = true := by
  decide +kernel

@[expose] def ecItem_439 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(189, 1, ⟨38, 11, [37], [4, 10], [36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (42913628316150507084261467826797370042733821538733922298923752364236619) (0)⟩)]

private theorem hEC_439 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9998 ecItem_439 = true := by
  decide +kernel

@[expose] def ecItem_440 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(87, 1, ⟨11, 10, [38], [4], [11, 36, 37, 38, 39, 40, 41, 42], false, true, false, none, .direct (172793587417674168578259337599790989022068516788575515147079747972213171664) (2448332535798323307036770221287166856)⟩)]

private theorem hEC_440 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9999 ecItem_440 = true := by
  decide +kernel

@[expose] def ecItem_441 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(24, 11, ⟨4, 10, [30], [3, 5], [4, 9, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 58202573270346433941500641428488205126839885917233923043098624), (11, 365629634221069581401671711705743679616932134692522651380993576927232), (30, 114726265852555798594943530702743154558354640500720202801533534863360), (31, 110996990636830550164134100343810650023862359922872492332205563969536), (32, 176469047889392470355548875866470653235215655699433856643572969766912), (33, 147224689915886414328392089766150481185927557621609877447233333362688), (34, 154151456389709977454261568646906203578070069387709840326137735020544), (35, 150615125029197365161782408630436251405731323394920364700808356298752), (37, 262859622624017845270009232095649844015651500487127492510510978433024), (38, 308341738963312981689353691999216582759535945955238737818606165295104), (39, 201125977192318821276679968491293024437688596191250525252526626832384), (40, 241022376996521934105631650293833036785330747592575501391295695290368), (41, 274968688528917404066091751932908973262858839443951669862930248105984), (42, 288016782232112136299043037946363389783238642251732622066720352239616)]⟩, .base⟩)]

private theorem hEC_441 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10000 ecItem_441 = true := by
  decide +kernel

@[expose] def ecItem_442 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(35, 9, ⟨4, 40, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 39, 41, 42], [(9, 176239986158207281041059119826905931936598381734004023399284736), (10, 158151460193641597407718646638394461477123704823134905175138893824000), (11, 389057509956617491961618069398126446648754808165685847892906379051008), (30, 118873411836184624342347315355637655988621486214533944608825993592832), (31, 108168283922213610479718775526471097068294345766875953374709766160384), (32, 177552112932930739056537060141201173499461579325636114337023785959424), (33, 152268438574355995937564837686236292940952794551646423238267895808000), (34, 157261127486597606542995643655250694075328339352750712251569152196608), (35, 148635930805776985254965193589850263517554487086831808965157251448832), (37, 250070129954758864946392188434756325026567899719064156510236740419584), (38, 298583152593976389833402114028231237561236859074218592199469900496896), (39, 205246540680173686730502171228317814005102089793926342085732319887360), (41, 280665478104867851572605924572908538431274075976002523088549654298624), (42, 292026665126237371234380177886602762364384763703286485185734213894144)]⟩, .base⟩)]

private theorem hEC_442 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10001 ecItem_442 = true := by
  decide +kernel

@[expose] def ecItem_443 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(197, 2, ⟨40, 39, [4], [3], [4, 5, 9, 10, 11, 12, 13, 14, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (18272468131897136600113889701421503569207421816616979181401101097939001108106) (0)⟩)]

private theorem hEC_443 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10002 ecItem_443 = true := by
  decide +kernel

@[expose] def ecItem_444 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(34, 10, ⟨4, 39, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 35, 37, 38, 40, 41, 42], [(9, 169107642076292970966933186449743587155978108197970601989636096), (10, 147652329854631914099500583342753275992829873565902076210657988968448), (11, 365099870165273825979349527903804889633020844298222541291758429405184), (30, 116158725672239914912594951106958283403311216057112996763545030885376), (31, 109803749327661158913641441627067788612363655268244714919822754840576), (32, 177772324562864551467016915460405992339429895177194877703791973498880), (33, 149015638066098171044562975054019889190451879416190386486179652435968), (34, 151726044462997298140166703539727009276415788703175386417638760513536), (35, 148793028357203083023870251738444670627575399856153566556552471511040), (37, 262353121232874281878313433112191241142216566455117799643086852194304), (38, 308638821341419419011400461258776040433573452282022838083422011785216), (40, 241945046167803504161822545726261028817142705733779097147985016913920), (41, 277680815039743956300807342496235519721727720108659079553026109734912), (42, 290524968455601070403715740586006187441755025538536834866843228307456)]⟩, .base⟩)]

private theorem hEC_444 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10003 ecItem_444 = true := by
  decide +kernel

@[expose] def ecItem_445 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(198, 3, ⟨41, 37, [38], [4, 11, 36], [38, 41, 42], false, true, false, none, .direct (23710156525300001829460650436857242126468299870094060715598158525021971854886) (410489046119958817979335795338992281)⟩)]

private theorem hEC_445 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10004 ecItem_445 = true := by
  decide +kernel

@[expose] def ecItem_446 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(28, 12, ⟨4, 32, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 33, 34, 35, 37, 38, 39, 40, 41, 42], [(9, 173904031136418191338600921053044196447510213012570585310429184), (10, 152675008343075010503374389242562930277487640720513639384292385619968), (11, 371532369087708176590611474893253718529559545147557589823329121861632), (30, 113223751267882437393227252552152464829196636900016036210164952465408), (31, 111815911893000324654178608547078072021492514311907512990937225625600), (33, 145338195705743068995403368400988207429686895483408246263096996265984), (34, 155965633123367998853319651385919658696835032025280781151675216822272), (35, 151905126703327153960936087352839303727665952484657104218787533553664), (37, 262755131221435051385536420271982249024476899066346958572793947488256), (38, 307433923786193921555860189425149406156020950193523504085174356803584), (39, 198939135174763958137535836720307676646812604830729718980906789634048), (40, 239704382463911719178610892498334281416919607657155160194247324336128), (41, 272002879552964354564352182115036547677688562005370207730210103623680), (42, 285203330833727360397672759935929563710280439166164851293863026884608)]⟩, .base⟩)]

private theorem hEC_446 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10005 ecItem_446 = true := by
  decide +kernel

@[expose] def ecItem_447 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(31, 16, ⟨4, 35, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 34, 37, 38, 39, 40, 41, 42], [(9, 178312060128125337700224852467784291871887525611193632540327936), (10, 159709233206261918973757723600269536088626576451945002659015661977600), (11, 391507693985084880585711443673723219060614538148034059909232974626816), (30, 118559338782836521795785616512532054722639286772282211013739528847360), (31, 109916423971045948249792727770119553778326863748352331186378484219904), (32, 176013674357178097268079385342082505242473800784770618592107077566464), (33, 151779152566710433316986240669284081299543886632861152582159292170240), (34, 158961224510822729021640597611580378347524202547636754681334167764992), (37, 244789258657682845614117682501542422414499727009748136438269665607680), (38, 293389226528477092429709172443624211326577933225659565576966979452928), (39, 204053905892951427923746838610904653311797776337759741541825749450752), (40, 234172272645368904176852268102824981314675276088442832163033288015872), (41, 278781502610862840685576788501328977759348883758686566328309488025600), (42, 289679795025841789165098021125859136674040559048927232400164183343104)]⟩, .base⟩)]

private theorem hEC_447 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10006 ecItem_447 = true := by
  decide +kernel

@[expose] def ecItem_448 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(179, 1, ⟨35, 34, [4], [3], [4, 5, 9, 10, 11, 12, 13, 14, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (57896044618658097711785492504343953926634992332820282019728792003956564819968) (0)⟩)]

private theorem hEC_448 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10007 ecItem_448 = true := by
  decide +kernel

@[expose] def ecItem_449 : List (Fin nEdges × ℕ × EdgeClauseCertFast 256 cap0) :=
  [(30, 15, ⟨4, 34, [30], [3, 5], [4, 9, 10, 11, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40, 41, 42], false, true, false, some ⟨[9, 10, 11, 30, 31, 32, 33, 35, 37, 38, 39, 40, 41, 42], [(9, 179372233313515762599205974910163609023862219496751365053480960), (10, 160091354885556256126567987894437367742423795570258714537619181535232), (11, 391932591556771646194733119858380551499106875991264181983968285949952), (30, 117506438261578568208048776288829371295806409445475053806860730630144), (31, 111442326102894334734589968279609654870751767006451024725857953382400), (32, 173273702824064584049739293094251908341891347555523125974051235823616), (33, 150375862820090994153900302174225981551552862816302234193025201864704), (35, 152604865142101329171633120501042306164899922149773486578422993911808), (37, 248078657538589091845107798749195287857617930636142019434554259931136), (38, 286127476487399627641253552681390847552744161696546719709917010198528), (39, 201597468474333248411422049843424276630316352560533356089967128870912), (40, 229365888305623750818329572015647917844277786861243302743302605897728), (41, 275389015107787326259680968531383164258718946766845502271292027437056), (42, 285707222232799276236788244890720638922130603635175870769378264875008)]⟩, .base⟩)]

private theorem hEC_449 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 10008 ecItem_449 = true := by
  decide +kernel

theorem hEdgeClauseChunk_8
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
    ∀ j, 9959 ≤ j → j < 10009 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9959 + (j - 9959) := by omega
  have hlt : j - 9959 < 50 := by omega
  rw [hsub]
  exact match j - 9959, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9959 ecItem_400 hEC_400 9959 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9960 ecItem_401 hEC_401 9960 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9961 ecItem_402 hEC_402 9961 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9962 ecItem_403 hEC_403 9962 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9963 ecItem_404 hEC_404 9963 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9964 ecItem_405 hEC_405 9964 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9965 ecItem_406 hEC_406 9965 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9966 ecItem_407 hEC_407 9966 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9967 ecItem_408 hEC_408 9967 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9968 ecItem_409 hEC_409 9968 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9969 ecItem_410 hEC_410 9969 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9970 ecItem_411 hEC_411 9970 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9971 ecItem_412 hEC_412 9971 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9972 ecItem_413 hEC_413 9972 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9973 ecItem_414 hEC_414 9973 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9974 ecItem_415 hEC_415 9974 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9975 ecItem_416 hEC_416 9975 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9976 ecItem_417 hEC_417 9976 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9977 ecItem_418 hEC_418 9977 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9978 ecItem_419 hEC_419 9978 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9979 ecItem_420 hEC_420 9979 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9980 ecItem_421 hEC_421 9980 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9981 ecItem_422 hEC_422 9981 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9982 ecItem_423 hEC_423 9982 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9983 ecItem_424 hEC_424 9983 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9984 ecItem_425 hEC_425 9984 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9985 ecItem_426 hEC_426 9985 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9986 ecItem_427 hEC_427 9986 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9987 ecItem_428 hEC_428 9987 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9988 ecItem_429 hEC_429 9988 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9989 ecItem_430 hEC_430 9989 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9990 ecItem_431 hEC_431 9990 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9991 ecItem_432 hEC_432 9991 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9992 ecItem_433 hEC_433 9992 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9993 ecItem_434 hEC_434 9993 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9994 ecItem_435 hEC_435 9994 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9995 ecItem_436 hEC_436 9995 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9996 ecItem_437 hEC_437 9996 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9997 ecItem_438 hEC_438 9997 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9998 ecItem_439 hEC_439 9998 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9999 ecItem_440 hEC_440 9999 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10000 ecItem_441 hEC_441 10000 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10001 ecItem_442 hEC_442 10001 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10002 ecItem_443 hEC_443 10002 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10003 ecItem_444 hEC_444 10003 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10004 ecItem_445 hEC_445 10004 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10005 ecItem_446 hEC_446 10005 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10006 ecItem_447 hEC_447 10006 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10007 ecItem_448 hEC_448 10007 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 10008 ecItem_449 hEC_449 10008 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220TwinPeak

end
