module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_900 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [27], [3, 5, 7, 28, 30, 33, 36], [4, 25, 26, 27, 29, 31, 32, 34, 35, 37, 38, 39], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 34, 35, 37, 39], [(25, 4819185353164838884619665159487488), (26, 15329441422667531990922259318439936), (27, 15342102692982968508164071881703424), (29, 14505836509460979068827674882342912), (31, 12705850062037210581281758416732160), (32, 12514106672934919394948273259151360), (34, 27525444696455971084186040806670336), (35, 19456976218326928212079541307310080), (37, 20679409290334496855156354468282368), (39, 31278850906257245714458939318337536)]⟩, .base⟩)]

private theorem hEC_900 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12379 ecItem_900 = true := by
  decide +kernel

@[expose] def ecItem_901 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [43], [3, 4, 8, 44, 46, 49, 52], [5, 41, 42, 43, 45, 47, 48, 50, 51, 53, 54, 55], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 50, 51, 53, 55], [(41, 4819185353164838884619665159487488), (42, 15329441422667531990922259318439936), (43, 15342102692982968508164071881703424), (45, 14505836509460979068827674882342912), (47, 12705850062037210581281758416732160), (48, 12514106672934919394948273259151360), (50, 27525444696455971084186040806670336), (51, 19456976218326928212079541307310080), (53, 20679409290334496855156354468282368), (55, 31278850906257245714458939318337536)]⟩, .base⟩)]

private theorem hEC_901 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12380 ecItem_901 = true := by
  decide +kernel

@[expose] def ecItem_902 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [35], [3, 5, 7, 33, 39], [4, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_902 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12381 ecItem_902 = true := by
  decide +kernel

@[expose] def ecItem_903 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [51], [3, 4, 8, 49, 55], [5, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_903 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12382 ecItem_903 = true := by
  decide +kernel

@[expose] def ecItem_904 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 5, ⟨6, 11, [3], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (162740782167486173136141590259260011919) (99337033744884300353300153110048585225)⟩)]

private theorem hEC_904 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12383 ecItem_904 = true := by
  decide +kernel

@[expose] def ecItem_905 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 4, ⟨7, 27, [4], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (162740782167486173136141590259260011919) (99337033744884300353300153110048585225)⟩)]

private theorem hEC_905 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12384 ecItem_905 = true := by
  decide +kernel

@[expose] def ecItem_906 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(75, 4, ⟨8, 43, [5], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (162740782167486173136141590259260011919) (99337033744884300353300153110048585225)⟩)]

private theorem hEC_906 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12385 ecItem_906 = true := by
  decide +kernel

@[expose] def ecItem_907 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 2, ⟨8, 42, [44], [5, 41], [8, 43, 44, 45, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_907 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12386 ecItem_907 = true := by
  decide +kernel

@[expose] def ecItem_908 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 3, ⟨6, 10, [12], [3, 9], [6, 11, 12, 13, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_908 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12387 ecItem_908 = true := by
  decide +kernel

@[expose] def ecItem_909 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 21715004399891715102892475660894208), (25, 183112825778184358000951588477206528), (26, 190364493856334936539091235703357440), (27, 130227078421607567115695879895384064), (29, 130966148832126960576797640247738368), (31, 193703849229438660739739239946649600), (33, 246110163842063124183058422666625024), (34, 310839241871231751976237421152960512), (35, 196595427580390687691897782971400192), (37, 198773676403363466737460514658451456), (39, 312931241167191809383197608083718144), (40, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_909 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12388 ecItem_909 = true := by
  decide +kernel

@[expose] def ecItem_910 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 21715004399891715102892475660894208), (41, 183112825778184358000951588477206528), (42, 190364493856334936539091235703357440), (43, 130227078421607567115695879895384064), (45, 130966148832126960576797640247738368), (47, 193703849229438660739739239946649600), (49, 246110163842063124183058422666625024), (50, 310839241871231751976237421152960512), (51, 196595427580390687691897782971400192), (53, 198773676403363466737460514658451456), (55, 312931241167191809383197608083718144), (56, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_910 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12389 ecItem_910 = true := by
  decide +kernel

@[expose] def ecItem_911 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 21715004399891715102892475660894208), (9, 183112825778184358000951588477206528), (10, 190364493856334936539091235703357440), (11, 130227078421607567115695879895384064), (13, 130966148832126960576797640247738368), (15, 193703849229438660739739239946649600), (17, 246110163842063124183058422666625024), (18, 310839241871231751976237421152960512), (19, 196595427580390687691897782971400192), (21, 198773676403363466737460514658451456), (23, 312931241167191809383197608083718144), (24, 301990740486994778372727737822478336)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_911 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12390 ecItem_911 = true := by
  decide +kernel

@[expose] def ecItem_912 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [15], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(10, 5542400055118687032289699790061568), (11, 5672801573164916776226472299855872), (13, 5839100305935381082094067521683456), (15, 7903935433214569137632855944331264), (16, 7548507119144724028018653218734080), (17, 4384240244283513270481103855026176), (18, 5460424713436879270578071002939392), (19, 4761374764677149682723612614721536), (21, 4642234125029286741363928258838528), (23, 5527154259308193490376713161408512), (24, 5257778285216221490376633042862080)]⟩, .base⟩)]

private theorem hEC_912 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12391 ecItem_912 = true := by
  decide +kernel

@[expose] def ecItem_913 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [56], [3, 4, 8, 41, 42, 49, 50], [5, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_913 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12392 ecItem_913 = true := by
  decide +kernel

@[expose] def ecItem_914 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [24], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_914 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12393 ecItem_914 = true := by
  decide +kernel

@[expose] def ecItem_915 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [40], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_915 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12394 ecItem_915 = true := by
  decide +kernel

@[expose] def ecItem_916 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [48], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1457853902004509085176177138597888), (43, 2128696127183153223380635721138176), (45, 2089571278796064860189089503117312), (47, 2720217560680723011708347398225920), (48, 2517847111797337946644081897635840), (50, 2917544254056470339964064642367488), (51, 1891021480383435926164612434624512), (53, 2053491325151142953939111010893824), (55, 3644657531451587502484358520897536), (56, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_916 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12395 ecItem_916 = true := by
  decide +kernel

@[expose] def ecItem_917 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [16], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1457853902004509085176177138597888), (11, 2128696127183153223380635721138176), (13, 2089571278796064860189089503117312), (15, 2720217560680723011708347398225920), (16, 2517847111797337946644081897635840), (18, 2917544254056470339964064642367488), (19, 1891021480383435926164612434624512), (21, 2053491325151142953939111010893824), (23, 3644657531451587502484358520897536), (24, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_917 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12396 ecItem_917 = true := by
  decide +kernel

@[expose] def ecItem_918 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [32], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1457853902004509085176177138597888), (27, 2128696127183153223380635721138176), (29, 2089571278796064860189089503117312), (31, 2720217560680723011708347398225920), (32, 2517847111797337946644081897635840), (34, 2917544254056470339964064642367488), (35, 1891021480383435926164612434624512), (37, 2053491325151142953939111010893824), (39, 3644657531451587502484358520897536), (40, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_918 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12397 ecItem_918 = true := by
  decide +kernel

@[expose] def ecItem_919 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 11, ⟨5, 43, [48], [3, 4, 8, 41, 49], [5, 42, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1484757367329012752371180428591104), (45, 2166119436132836772409439774834688), (47, 2689119868722589711024525880066048), (48, 2474751970737298760584256945127424), (50, 2895240344785600305077902595063808), (51, 2067377237751357026709254944325632), (53, 2250529772938469372825225404612608), (55, 3753771374047663412769487400730624), (56, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_919 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12398 ecItem_919 = true := by
  decide +kernel

@[expose] def ecItem_920 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 8, ⟨3, 11, [16], [4, 5, 6, 9, 17], [3, 10, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1484757367329012752371180428591104), (13, 2166119436132836772409439774834688), (15, 2689119868722589711024525880066048), (16, 2474751970737298760584256945127424), (18, 2895240344785600305077902595063808), (19, 2067377237751357026709254944325632), (21, 2250529772938469372825225404612608), (23, 3753771374047663412769487400730624), (24, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_920 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12399 ecItem_920 = true := by
  decide +kernel

@[expose] def ecItem_921 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(24, 11, ⟨4, 27, [32], [3, 5, 7, 25, 33], [4, 26, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1484757367329012752371180428591104), (29, 2166119436132836772409439774834688), (31, 2689119868722589711024525880066048), (32, 2474751970737298760584256945127424), (34, 2895240344785600305077902595063808), (35, 2067377237751357026709254944325632), (37, 2250529772938469372825225404612608), (39, 3753771374047663412769487400730624), (40, 3514614370700108700943262655971328)]⟩, .base⟩)]

private theorem hEC_921 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12400 ecItem_921 = true := by
  decide +kernel

@[expose] def ecItem_922 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [44], [3, 4, 8, 52], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_922 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12401 ecItem_922 = true := by
  decide +kernel

@[expose] def ecItem_923 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [12], [4, 5, 6, 20], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_923 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12402 ecItem_923 = true := by
  decide +kernel

@[expose] def ecItem_924 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [28], [3, 5, 7, 36], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_924 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12403 ecItem_924 = true := by
  decide +kernel

@[expose] def ecItem_925 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(133, 3, ⟨23, 24, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .direct (126694248615551149874079305652830435225) (39589506028586774998263054011315975773)⟩)]

private theorem hEC_925 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12404 ecItem_925 = true := by
  decide +kernel

@[expose] def ecItem_926 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(192, 3, ⟨39, 40, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .direct (126694386536507211544947838372038192778) (39589352956204074895147114062429094185)⟩)]

private theorem hEC_926 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12405 ecItem_926 = true := by
  decide +kernel

@[expose] def ecItem_927 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(248, 3, ⟨55, 56, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .direct (126694386536507211544947838372038192778) (39589352956204074895147114062429094185)⟩)]

private theorem hEC_927 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12406 ecItem_927 = true := by
  decide +kernel

@[expose] def ecItem_928 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [51], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 45, 47, 48, 51, 52, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_928 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12407 ecItem_928 = true := by
  decide +kernel

@[expose] def ecItem_929 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [19], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 13, 15, 16, 19, 20, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_929 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12408 ecItem_929 = true := by
  decide +kernel

@[expose] def ecItem_930 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [35], [3, 5, 7, 25, 26, 28, 30, 33, 34], [4, 27, 29, 31, 32, 35, 36, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_930 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12409 ecItem_930 = true := by
  decide +kernel

@[expose] def ecItem_931 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [28], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_931 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12410 ecItem_931 = true := by
  decide +kernel

@[expose] def ecItem_932 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [44], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_932 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12411 ecItem_932 = true := by
  decide +kernel

@[expose] def ecItem_933 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(21, 10, ⟨4, 7, [27], [3, 5], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(25, 12315369061064654198474442488676352), (26, 20081974725866076504195029788524544), (27, 18515840485362117818172001256210432), (29, 18059341312053384926943414478438400), (31, 18143410829083944681915753873539072), (32, 17846990172210489851061074550325248), (33, 31324870736579068910664899524296704), (34, 31759075025468048273896932919738368), (35, 23333982572263365654015224601116672), (37, 23607257338790584794421709290602496), (39, 32542474600044966786972328111636480), (40, 31421889062882737459670155557601280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_933 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12412 ecItem_933 = true := by
  decide +kernel

@[expose] def ecItem_934 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 8, [43], [3, 4], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12315369061064654198474442488676352), (42, 20081974725866076504195029788524544), (43, 18515840485362117818172001256210432), (45, 18059341312053384926943414478438400), (47, 18143410829083944681915753873539072), (48, 17846990172210489851061074550325248), (49, 31324870736579068910664899524296704), (50, 31759075025468048273896932919738368), (51, 23333982572263365654015224601116672), (53, 23607257338790584794421709290602496), (55, 32542474600044966786972328111636480), (56, 31421889062882737459670155557601280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_934 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12413 ecItem_934 = true := by
  decide +kernel

@[expose] def ecItem_935 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(4, 7, ⟨3, 6, [11], [4, 5], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 12315369061064654198474442488676352), (10, 20081974725866076504195029788524544), (11, 18515840485362117818172001256210432), (13, 18059341312053384926943414478438400), (15, 18143410829083944681915753873539072), (16, 17846990172210489851061074550325248), (17, 31324870736579068910664899524296704), (18, 31759075025468048273896932919738368), (19, 23333982572263365654015224601116672), (21, 23607257338790584794421709290602496), (23, 32542474600044966786972328111636480), (24, 31421889062882737459670155557601280)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_935 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12414 ecItem_935 = true := by
  decide +kernel

@[expose] def ecItem_936 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(30, 9, ⟨4, 35, [32], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 31, 32, 34, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 37, 39, 40], [(26, 1437326729520355717568546335621120), (27, 2098394712831600239703691047731200), (29, 2090185773961897418466156068470784), (31, 2605707235010936072609980605267968), (32, 2383686845881768146410946114355200), (34, 2896258907280511524820789172895744), (37, 2263199513510587996817902931017728), (39, 3720495188965291372847346644680704), (40, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_936 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12415 ecItem_936 = true := by
  decide +kernel

@[expose] def ecItem_937 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 9, ⟨5, 51, [48], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 47, 48, 50, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 53, 55, 56], [(42, 1437326729520355717568546335621120), (43, 2098394712831600239703691047731200), (45, 2090185773961897418466156068470784), (47, 2605707235010936072609980605267968), (48, 2383686845881768146410946114355200), (50, 2896258907280511524820789172895744), (53, 2263199513510587996817902931017728), (55, 3720495188965291372847346644680704), (56, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_937 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12416 ecItem_937 = true := by
  decide +kernel

@[expose] def ecItem_938 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 6, ⟨3, 19, [16], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 21, 23, 24], [(10, 1437326729520355717568546335621120), (11, 2098394712831600239703691047731200), (13, 2090185773961897418466156068470784), (15, 2605707235010936072609980605267968), (16, 2383686845881768146410946114355200), (18, 2896258907280511524820789172895744), (21, 2263199513510587996817902931017728), (23, 3720495188965291372847346644680704), (24, 3485405086281927778039901823434752)]⟩, .base⟩)]

private theorem hEC_938 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12417 ecItem_938 = true := by
  decide +kernel

@[expose] def ecItem_939 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [32], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 32, 34, 35, 37, 39, 40], [(26, 1344046588975934482392451228106752), (27, 2081918100091655605136649067954176), (29, 2038068016548892440935580441772032), (32, 2431236890235378902347589758222336), (34, 2577970286972235349788170506993664), (35, 1817415598536263567802864806920192), (37, 1986956983614079080883164719087616), (39, 3372511112792372985579938628239360), (40, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_939 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12418 ecItem_939 = true := by
  decide +kernel

@[expose] def ecItem_940 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [48], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 48, 50, 51, 53, 55, 56], [(42, 1344046588975934482392451228106752), (43, 2081918100091655605136649067954176), (45, 2038068016548892440935580441772032), (48, 2431236890235378902347589758222336), (50, 2577970286972235349788170506993664), (51, 1817415598536263567802864806920192), (53, 1986956983614079080883164719087616), (55, 3372511112792372985579938628239360), (56, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_940 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12419 ecItem_940 = true := by
  decide +kernel

@[expose] def ecItem_941 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [16], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 16, 18, 19, 21, 23, 24], [(10, 1344046588975934482392451228106752), (11, 2081918100091655605136649067954176), (13, 2038068016548892440935580441772032), (16, 2431236890235378902347589758222336), (18, 2577970286972235349788170506993664), (19, 1817415598536263567802864806920192), (21, 1986956983614079080883164719087616), (23, 3372511112792372985579938628239360), (24, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_941 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12420 ecItem_941 = true := by
  decide +kernel

@[expose] def ecItem_942 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 15, ⟨4, 31, [37], [3, 5, 7, 25, 33], [4, 26, 27, 28, 29, 30, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 32, 34, 35, 37, 39, 40], [(26, 1344046588975934482392451228106752), (27, 2081918100091655605136649067954176), (29, 2038068016548892440935580441772032), (32, 2431236890235378902347589758222336), (34, 2577970286972235349788170506993664), (35, 1817415598536263567802864806920192), (37, 1986956983614079080883164719087616), (39, 3372511112792372985579938628239360), (40, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_942 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12421 ecItem_942 = true := by
  decide +kernel

@[expose] def ecItem_943 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 15, ⟨5, 47, [53], [3, 4, 8, 41, 49], [5, 42, 43, 44, 45, 46, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 48, 50, 51, 53, 55, 56], [(42, 1344046588975934482392451228106752), (43, 2081918100091655605136649067954176), (45, 2038068016548892440935580441772032), (48, 2431236890235378902347589758222336), (50, 2577970286972235349788170506993664), (51, 1817415598536263567802864806920192), (53, 1986956983614079080883164719087616), (55, 3372511112792372985579938628239360), (56, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_943 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12422 ecItem_943 = true := by
  decide +kernel

@[expose] def ecItem_944 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [21], [4, 5, 6, 9, 17], [3, 10, 11, 12, 13, 14, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 16, 18, 19, 21, 23, 24], [(10, 1344046588975934482392451228106752), (11, 2081918100091655605136649067954176), (13, 2038068016548892440935580441772032), (16, 2431236890235378902347589758222336), (18, 2577970286972235349788170506993664), (19, 1817415598536263567802864806920192), (21, 1986956983614079080883164719087616), (23, 3372511112792372985579938628239360), (24, 3152219819378639766943298838593536)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_944 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12423 ecItem_944 = true := by
  decide +kernel

@[expose] def ecItem_945 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(1, 14, ⟨3, 2, [17], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 19031583697029283602014709466791936), (9, 163175429112172564108247721507291136), (10, 189217690927210881903847858931499008), (11, 124395080077837048507128388283006976), (13, 126720275031514163572027932513665024), (15, 172162719308277456951129209953058816), (16, 162572274354647335971341893873172480), (17, 249589276064905484979768308449411072), (18, 314972847848869468763081468087894016), (19, 198194830657427580691530534891814912), (21, 203415917717157598537466137546850304), (23, 307910886649402007702811651707240448), (24, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_945 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12424 ecItem_945 = true := by
  decide +kernel

@[expose] def ecItem_946 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(17, 0, ⟨4, 0, [33], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 19031583697029283602014709466791936), (25, 163175429112172564108247721507291136), (26, 189217690927210881903847858931499008), (27, 124395080077837048507128388283006976), (29, 126720275031514163572027932513665024), (31, 172162719308277456951129209953058816), (32, 162572274354647335971341893873172480), (33, 249589276064905484979768308449411072), (34, 314972847848869468763081468087894016), (35, 198194830657427580691530534891814912), (37, 203415917717157598537466137546850304), (39, 307910886649402007702811651707240448), (40, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_946 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12425 ecItem_946 = true := by
  decide +kernel

@[expose] def ecItem_947 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(34, 0, ⟨5, 1, [49], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 19031583697029283602014709466791936), (41, 163175429112172564108247721507291136), (42, 189217690927210881903847858931499008), (43, 124395080077837048507128388283006976), (45, 126720275031514163572027932513665024), (47, 172162719308277456951129209953058816), (48, 162572274354647335971341893873172480), (49, 249589276064905484979768308449411072), (50, 314972847848869468763081468087894016), (51, 198194830657427580691530534891814912), (53, 203415917717157598537466137546850304), (55, 307910886649402007702811651707240448), (56, 298130392959112290273078973242015744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_947 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12426 ecItem_947 = true := by
  decide +kernel

@[expose] def ecItem_948 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(5, 13, ⟨3, 9, [17], [4, 5], [3, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 8228035871068923067443978168172544), (10, 173354503061213660904400233592520704), (11, 115479827971451150608322700171542528), (13, 116395619238643907421166100954480640), (15, 170754967718449235908645117149315072), (16, 156219226276343221498012075437326336), (17, 220300775761304042612271490520842240), (18, 280258183738416315521016567601037312), (19, 177792009901110981044883637007286272), (21, 175660242240885027034632303323119616), (23, 284023965467726313871504784865886208), (24, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_948 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12427 ecItem_948 = true := by
  decide +kernel

@[expose] def ecItem_949 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 16, ⟨4, 25, [33], [3, 5], [4, 7, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 8228035871068923067443978168172544), (26, 173354503061213660904400233592520704), (27, 115479827971451150608322700171542528), (29, 116395619238643907421166100954480640), (31, 170754967718449235908645117149315072), (32, 156219226276343221498012075437326336), (33, 220300775761304042612271490520842240), (34, 280258183738416315521016567601037312), (35, 177792009901110981044883637007286272), (37, 175660242240885027034632303323119616), (39, 284023965467726313871504784865886208), (40, 273561344399917725234736088444043264)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_949 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12428 ecItem_949 = true := by
  decide +kernel

theorem hEdgeClauseChunk_18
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
    ∀ j, 12379 ≤ j → j < 12429 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12379 + (j - 12379) := by omega
  have hlt : j - 12379 < 50 := by omega
  rw [hsub]
  exact match j - 12379, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12379 ecItem_900 hEC_900 12379 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12380 ecItem_901 hEC_901 12380 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12381 ecItem_902 hEC_902 12381 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12382 ecItem_903 hEC_903 12382 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12383 ecItem_904 hEC_904 12383 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12384 ecItem_905 hEC_905 12384 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12385 ecItem_906 hEC_906 12385 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12386 ecItem_907 hEC_907 12386 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12387 ecItem_908 hEC_908 12387 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12388 ecItem_909 hEC_909 12388 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12389 ecItem_910 hEC_910 12389 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12390 ecItem_911 hEC_911 12390 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12391 ecItem_912 hEC_912 12391 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12392 ecItem_913 hEC_913 12392 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12393 ecItem_914 hEC_914 12393 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12394 ecItem_915 hEC_915 12394 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12395 ecItem_916 hEC_916 12395 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12396 ecItem_917 hEC_917 12396 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12397 ecItem_918 hEC_918 12397 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12398 ecItem_919 hEC_919 12398 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12399 ecItem_920 hEC_920 12399 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12400 ecItem_921 hEC_921 12400 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12401 ecItem_922 hEC_922 12401 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12402 ecItem_923 hEC_923 12402 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12403 ecItem_924 hEC_924 12403 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12404 ecItem_925 hEC_925 12404 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12405 ecItem_926 hEC_926 12405 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12406 ecItem_927 hEC_927 12406 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12407 ecItem_928 hEC_928 12407 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12408 ecItem_929 hEC_929 12408 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12409 ecItem_930 hEC_930 12409 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12410 ecItem_931 hEC_931 12410 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12411 ecItem_932 hEC_932 12411 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12412 ecItem_933 hEC_933 12412 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12413 ecItem_934 hEC_934 12413 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12414 ecItem_935 hEC_935 12414 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12415 ecItem_936 hEC_936 12415 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12416 ecItem_937 hEC_937 12416 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12417 ecItem_938 hEC_938 12417 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12418 ecItem_939 hEC_939 12418 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12419 ecItem_940 hEC_940 12419 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12420 ecItem_941 hEC_941 12420 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12421 ecItem_942 hEC_942 12421 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12422 ecItem_943 hEC_943 12422 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12423 ecItem_944 hEC_944 12423 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12424 ecItem_945 hEC_945 12424 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12425 ecItem_946 hEC_946 12425 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12426 ecItem_947 hEC_947 12426 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12427 ecItem_948 hEC_948 12427 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12428 ecItem_949 hEC_949 12428 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
