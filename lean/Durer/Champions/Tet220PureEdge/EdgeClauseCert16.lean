module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_800 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [21], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1457853902004509085176177138597888), (11, 2128696127183153223380635721138176), (13, 2089571278796064860189089503117312), (15, 2720217560680723011708347398225920), (16, 2517847111797337946644081897635840), (18, 2917544254056470339964064642367488), (19, 1891021480383435926164612434624512), (21, 2053491325151142953939111010893824), (23, 3644657531451587502484358520897536), (24, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_800 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12279 ecItem_800 = true := by
  decide +kernel

@[expose] def ecItem_801 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [45], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 50, 51, 53, 55, 56], [(42, 1457853902004509085176177138597888), (43, 2128696127183153223380635721138176), (45, 2089571278796064860189089503117312), (47, 2720217560680723011708347398225920), (48, 2517847111797337946644081897635840), (50, 2917544254056470339964064642367488), (51, 1891021480383435926164612434624512), (53, 2053491325151142953939111010893824), (55, 3644657531451587502484358520897536), (56, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_801 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12280 ecItem_801 = true := by
  decide +kernel

@[expose] def ecItem_802 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [13], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 18, 19, 21, 23, 24], [(10, 1457853902004509085176177138597888), (11, 2128696127183153223380635721138176), (13, 2089571278796064860189089503117312), (15, 2720217560680723011708347398225920), (16, 2517847111797337946644081897635840), (18, 2917544254056470339964064642367488), (19, 1891021480383435926164612434624512), (21, 2053491325151142953939111010893824), (23, 3644657531451587502484358520897536), (24, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_802 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12281 ecItem_802 = true := by
  decide +kernel

@[expose] def ecItem_803 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [29], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 34, 35, 37, 39, 40], [(26, 1457853902004509085176177138597888), (27, 2128696127183153223380635721138176), (29, 2089571278796064860189089503117312), (31, 2720217560680723011708347398225920), (32, 2517847111797337946644081897635840), (34, 2917544254056470339964064642367488), (35, 1891021480383435926164612434624512), (37, 2053491325151142953939111010893824), (39, 3644657531451587502484358520897536), (40, 3412921701852741612871655551401984)]⟩, .base⟩)]

private theorem hEC_803 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12282 ecItem_803 = true := by
  decide +kernel

@[expose] def ecItem_804 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(233, 2, ⟨50, 54, [53], [5, 8, 49], [50, 51, 52, 53, 55, 56], false, true, false, none, .direct (155732472536714366314964397945620256) (0)⟩)]

private theorem hEC_804 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12283 ecItem_804 = true := by
  decide +kernel

@[expose] def ecItem_805 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 2, ⟨18, 22, [21], [3, 6, 17], [18, 19, 20, 21, 23, 24], false, true, false, none, .direct (155732472536714366314964397945620256) (0)⟩)]

private theorem hEC_805 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12284 ecItem_805 = true := by
  decide +kernel

@[expose] def ecItem_806 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(176, 2, ⟨34, 38, [37], [4, 7, 33], [34, 35, 36, 37, 39, 40], false, true, false, none, .direct (155732472536714366314964397945620256) (0)⟩)]

private theorem hEC_806 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12285 ecItem_806 = true := by
  decide +kernel

@[expose] def ecItem_807 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [53], [3, 4, 8, 41, 42, 49, 50], [5, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_807 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12286 ecItem_807 = true := by
  decide +kernel

@[expose] def ecItem_808 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [21], [4, 5, 6, 9, 10, 17, 18], [3, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_808 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12287 ecItem_808 = true := by
  decide +kernel

@[expose] def ecItem_809 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [37], [3, 5, 7, 25, 26, 33, 34], [4, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_809 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12288 ecItem_809 = true := by
  decide +kernel

@[expose] def ecItem_810 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [55], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(42, 5542400055118687032289699790061568), (43, 5672801573164916776226472299855872), (45, 5839100305935381082094067521683456), (47, 7903935433214569137632855944331264), (48, 7548507119144724028018653218734080), (49, 4384240244283513270481103855026176), (50, 5460424713436879270578071002939392), (51, 4761374764677149682723612614721536), (53, 4642234125029286741363928258838528), (55, 5527154259308193490376713161408512), (56, 5257778285216221490376633042862080)]⟩, .base⟩)]

private theorem hEC_810 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12289 ecItem_810 = true := by
  decide +kernel

@[expose] def ecItem_811 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [23], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(10, 5542400055118687032289699790061568), (11, 5672801573164916776226472299855872), (13, 5839100305935381082094067521683456), (15, 7903935433214569137632855944331264), (16, 7548507119144724028018653218734080), (17, 4384240244283513270481103855026176), (18, 5460424713436879270578071002939392), (19, 4761374764677149682723612614721536), (21, 4642234125029286741363928258838528), (23, 5527154259308193490376713161408512), (24, 5257778285216221490376633042862080)]⟩, .base⟩)]

private theorem hEC_811 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12290 ecItem_811 = true := by
  decide +kernel

@[expose] def ecItem_812 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [39], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(26, 5542400055118687032289699790061568), (27, 5672801573164916776226472299855872), (29, 5839100305935381082094067521683456), (31, 7903935433214569137632855944331264), (32, 7548507119144724028018653218734080), (33, 4384240244283513270481103855026176), (34, 5460424713436879270578071002939392), (35, 4761374764677149682723612614721536), (37, 4642234125029286741363928258838528), (39, 5527154259308193490376713161408512), (40, 5257778285216221490376633042862080)]⟩, .base⟩)]

private theorem hEC_812 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12291 ecItem_812 = true := by
  decide +kernel

@[expose] def ecItem_813 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(230, 3, ⟨50, 49, [53], [5, 8], [50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (53412910748471380874826191439180610) (0)⟩)]

private theorem hEC_813 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12292 ecItem_813 = true := by
  decide +kernel

@[expose] def ecItem_814 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(115, 3, ⟨18, 17, [21], [3, 6], [18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (53412910748471380874826191439180610) (0)⟩)]

private theorem hEC_814 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12293 ecItem_814 = true := by
  decide +kernel

@[expose] def ecItem_815 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(173, 3, ⟨34, 33, [37], [4, 7], [34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (53412910748471380874826191439180610) (0)⟩)]

private theorem hEC_815 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12294 ecItem_815 = true := by
  decide +kernel

@[expose] def ecItem_816 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [50], [3, 4, 8, 41], [5, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, some ⟨[42, 43, 45, 47, 48, 49, 50, 51, 53, 55], [(42, 7149658170130189295326537826959360), (43, 6872658903151538907910554091782144), (45, 7053688182649847026148115543490560), (47, 9248123946266056565174753558528000), (48, 8768697042267928333859567314141184), (49, 5927718432262489894356026432421888), (50, 7083647282390732090743733021048832), (51, 6327234032526360380880694452158464), (53, 6171886031707722141897017404686336), (55, 7048640567647403219445290572447744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_816 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12295 ecItem_816 = true := by
  decide +kernel

@[expose] def ecItem_817 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [18], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, some ⟨[10, 11, 13, 15, 16, 17, 18, 19, 21, 23], [(10, 7149658170130189295326537826959360), (11, 6872658903151538907910554091782144), (13, 7053688182649847026148115543490560), (15, 9248123946266056565174753558528000), (16, 8768697042267928333859567314141184), (17, 5927718432262489894356026432421888), (18, 7083647282390732090743733021048832), (19, 6327234032526360380880694452158464), (21, 6171886031707722141897017404686336), (23, 7048640567647403219445290572447744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_817 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12296 ecItem_817 = true := by
  decide +kernel

@[expose] def ecItem_818 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [34], [3, 5, 7, 25], [4, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, some ⟨[26, 27, 29, 31, 32, 33, 34, 35, 37, 39], [(26, 7149658170130189295326537826959360), (27, 6872658903151538907910554091782144), (29, 7053688182649847026148115543490560), (31, 9248123946266056565174753558528000), (32, 8768697042267928333859567314141184), (33, 5927718432262489894356026432421888), (34, 7083647282390732090743733021048832), (35, 6327234032526360380880694452158464), (37, 6171886031707722141897017404686336), (39, 7048640567647403219445290572447744)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_818 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12297 ecItem_818 = true := by
  decide +kernel

@[expose] def ecItem_819 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_819 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12298 ecItem_819 = true := by
  decide +kernel

@[expose] def ecItem_820 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_820 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12299 ecItem_820 = true := by
  decide +kernel

@[expose] def ecItem_821 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_821 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12300 ecItem_821 = true := by
  decide +kernel

@[expose] def ecItem_822 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(33, 6, ⟨4, 40, [36], [3, 5, 7, 25, 26, 28, 30, 33, 34], [4, 27, 29, 31, 32, 35, 36, 37, 38, 39], false, true, false, some ⟨[27, 29, 31, 32, 35, 37, 39], [(27, 533922560464592003674595353690112), (29, 547335822280979745645140761378816), (31, 655383812968859023441347427172352), (32, 640694013048396181822051203416064), (35, 464493563952296282508494930706432), (37, 473710037929076087620672019234816), (39, 808986724042636840819883721621504)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_822 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12301 ecItem_822 = true := by
  decide +kernel

@[expose] def ecItem_823 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 6, ⟨5, 56, [52], [3, 4, 8, 41, 42, 44, 46, 49, 50], [5, 43, 45, 47, 48, 51, 52, 53, 54, 55], false, true, false, some ⟨[43, 45, 47, 48, 51, 53, 55], [(43, 533922560464592003674595353690112), (45, 547335822280979745645140761378816), (47, 655383812968859023441347427172352), (48, 640694013048396181822051203416064), (51, 464493563952296282508494930706432), (53, 473710037929076087620672019234816), (55, 808986724042636840819883721621504)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_823 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12302 ecItem_823 = true := by
  decide +kernel

@[expose] def ecItem_824 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(16, 3, ⟨3, 24, [20], [4, 5, 6, 9, 10, 12, 14, 17, 18], [3, 11, 13, 15, 16, 19, 20, 21, 22, 23], false, true, false, some ⟨[11, 13, 15, 16, 19, 21, 23], [(11, 533922560464592003674595353690112), (13, 547335822280979745645140761378816), (15, 655383812968859023441347427172352), (16, 640694013048396181822051203416064), (19, 464493563952296282508494930706432), (21, 473710037929076087620672019234816), (23, 808986724042636840819883721621504)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_824 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12303 ecItem_824 = true := by
  decide +kernel

@[expose] def ecItem_825 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [19], [4, 5, 9, 15], [3, 6, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 17, 18, 19, 21, 23, 24], [(6, 8039282164472734853469242807812096), (10, 173858291078157689572121674313105408), (11, 114945178412030672645785260390350848), (13, 116263952622280188059474344439447552), (17, 217691594043323172613803064304861184), (18, 282133400548607702892565542347997184), (19, 175832198340474462787205857296777216), (21, 177442589183328509481837789091725312), (23, 284054551941550044720236128104349696), (24, 273826490151756627252563786854301696)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_825 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12304 ecItem_825 = true := by
  decide +kernel

@[expose] def ecItem_826 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [35], [3, 5, 25, 31], [4, 7, 26, 27, 28, 29, 30, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 33, 34, 35, 37, 39, 40], [(7, 8039282164472734853469242807812096), (26, 173858291078157689572121674313105408), (27, 114945178412030672645785260390350848), (29, 116263952622280188059474344439447552), (33, 217691594043323172613803064304861184), (34, 282133400548607702892565542347997184), (35, 175832198340474462787205857296777216), (37, 177442589183328509481837789091725312), (39, 284054551941550044720236128104349696), (40, 273826490151756627252563786854301696)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_826 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12305 ecItem_826 = true := by
  decide +kernel

@[expose] def ecItem_827 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [51], [3, 4, 41, 47], [5, 8, 42, 43, 44, 45, 46, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 49, 50, 51, 53, 55, 56], [(8, 8039282164472734853469242807812096), (42, 173858291078157689572121674313105408), (43, 114945178412030672645785260390350848), (45, 116263952622280188059474344439447552), (49, 217691594043323172613803064304861184), (50, 282133400548607702892565542347997184), (51, 175832198340474462787205857296777216), (53, 177442589183328509481837789091725312), (55, 284054551941550044720236128104349696), (56, 273826490151756627252563786854301696)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_827 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12306 ecItem_827 = true := by
  decide +kernel

@[expose] def ecItem_828 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [22], [4, 5, 6, 9, 15], [3, 10, 11, 12, 13, 14, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_828 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12307 ecItem_828 = true := by
  decide +kernel

@[expose] def ecItem_829 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 12, ⟨3, 15, [22], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_829 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12308 ecItem_829 = true := by
  decide +kernel

@[expose] def ecItem_830 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [22], [4, 5, 6, 11], [3, 9, 10, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 15, 16, 17, 18, 19, 21, 23, 24], [(9, 12243442225551621577069310364352512), (10, 20023557506631393785777476127948800), (15, 18078375342052746885460390125240320), (16, 17823160774452132268902873397460992), (17, 31143483368332276993665087542657024), (18, 31855564108335241720576972437848064), (19, 23457097053893796637211868354576384), (21, 23765485461112806581142025603645440), (23, 32171938389494755837185046674931712), (24, 31052713431308367588417820864544768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_830 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12309 ecItem_830 = true := by
  decide +kernel

@[expose] def ecItem_831 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [54], [3, 4, 8, 43], [5, 41, 42, 44, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 47, 48, 49, 50, 51, 53, 55, 56], [(41, 12243442225551621577069310364352512), (42, 20023557506631393785777476127948800), (47, 18078375342052746885460390125240320), (48, 17823160774452132268902873397460992), (49, 31143483368332276993665087542657024), (50, 31855564108335241720576972437848064), (51, 23457097053893796637211868354576384), (53, 23765485461112806581142025603645440), (55, 32171938389494755837185046674931712), (56, 31052713431308367588417820864544768)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_831 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12310 ecItem_831 = true := by
  decide +kernel

@[expose] def ecItem_832 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [43], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_832 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12311 ecItem_832 = true := by
  decide +kernel

@[expose] def ecItem_833 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [11], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_833 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12312 ecItem_833 = true := by
  decide +kernel

@[expose] def ecItem_834 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [27], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_834 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12313 ecItem_834 = true := by
  decide +kernel

@[expose] def ecItem_835 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 8, ⟨8, 50, [44], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 44, 49, 51, 52], [(42, 4730483081630555882036294076858368), (43, 4663859984899218867956203814649856), (44, 4960702671281346116229963492360192), (49, 3677972065213727388827982353137664), (51, 4153604323982640419939962591379456), (52, 3995442190333143859236623521677312)]⟩, .direct (30772880788470239016512775006694568) (0)⟩)]

private theorem hEC_835 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12314 ecItem_835 = true := by
  decide +kernel

@[expose] def ecItem_836 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 9, ⟨6, 18, [12], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[10, 11, 12, 17, 19, 20], [(10, 4730483081630555882036294076858368), (11, 4663859984899218867956203814649856), (12, 4960702671281346116229963492360192), (17, 3677972065213727388827982353137664), (19, 4153604323982640419939962591379456), (20, 3995442190333143859236623521677312)]⟩, .direct (30772880788470239016512775006694568) (0)⟩)]

private theorem hEC_836 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12315 ecItem_836 = true := by
  decide +kernel

@[expose] def ecItem_837 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 8, ⟨7, 34, [28], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[26, 27, 28, 33, 35, 36], [(26, 4730483081630555882036294076858368), (27, 4663859984899218867956203814649856), (28, 4960702671281346116229963492360192), (33, 3677972065213727388827982353137664), (35, 4153604323982640419939962591379456), (36, 3995442190333143859236623521677312)]⟩, .direct (30772880788470239016512775006694568) (0)⟩)]

private theorem hEC_837 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12316 ecItem_837 = true := by
  decide +kernel

@[expose] def ecItem_838 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [38], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_838 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12317 ecItem_838 = true := by
  decide +kernel

@[expose] def ecItem_839 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [55], [3, 4, 8, 49], [5, 41, 42, 43, 44, 45, 46, 47, 48, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 51, 53, 55, 56], [(41, 3305003769340440193818272018202624), (42, 14575547842167765362620753990647808), (43, 14272340599493244563691431803224064), (45, 13387825472725606079374092404785152), (47, 11451589711410458619405989834653696), (48, 11321685636234465063559822751825920), (51, 18747042380191411201020392458158080), (53, 20039912058236726017743718210076672), (55, 31149055257793594935906519190863872), (56, 30084415766412924831221241603948544)]⟩, .base⟩)]

private theorem hEC_839 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12318 ecItem_839 = true := by
  decide +kernel

@[expose] def ecItem_840 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 4, ⟨3, 18, [23], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 19, 21, 23, 24], [(9, 3305003769340440193818272018202624), (10, 14575547842167765362620753990647808), (11, 14272340599493244563691431803224064), (13, 13387825472725606079374092404785152), (15, 11451589711410458619405989834653696), (16, 11321685636234465063559822751825920), (19, 18747042380191411201020392458158080), (21, 20039912058236726017743718210076672), (23, 31149055257793594935906519190863872), (24, 30084415766412924831221241603948544)]⟩, .base⟩)]

private theorem hEC_840 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12319 ecItem_840 = true := by
  decide +kernel

@[expose] def ecItem_841 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [39], [3, 5, 7, 33], [4, 25, 26, 27, 28, 29, 30, 31, 32, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 35, 37, 39, 40], [(25, 3305003769340440193818272018202624), (26, 14575547842167765362620753990647808), (27, 14272340599493244563691431803224064), (29, 13387825472725606079374092404785152), (31, 11451589711410458619405989834653696), (32, 11321685636234465063559822751825920), (35, 18747042380191411201020392458158080), (37, 20039912058236726017743718210076672), (39, 31149055257793594935906519190863872), (40, 30084415766412924831221241603948544)]⟩, .base⟩)]

private theorem hEC_841 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12320 ecItem_841 = true := by
  decide +kernel

@[expose] def ecItem_842 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [47], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_842 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12321 ecItem_842 = true := by
  decide +kernel

@[expose] def ecItem_843 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [15], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_843 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12322 ecItem_843 = true := by
  decide +kernel

@[expose] def ecItem_844 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [43], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_844 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12323 ecItem_844 = true := by
  decide +kernel

@[expose] def ecItem_845 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [11], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_845 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12324 ecItem_845 = true := by
  decide +kernel

@[expose] def ecItem_846 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [27], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_846 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12325 ecItem_846 = true := by
  decide +kernel

@[expose] def ecItem_847 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [54], [3, 4, 8, 50, 51], [5, 41, 42, 43, 44, 45, 46, 47, 48, 49, 54, 55, 56], false, true, false, some ⟨[41, 42, 43, 45, 47, 48, 49, 55, 56], [(41, 9826388665674942710347418113671168), (42, 18874071876272679535172753733713920), (43, 17465396673132663188849502902550528), (45, 16778618322781340459970014054711296), (47, 16420633777322323047234647856513024), (48, 16165152275316080895960775028375552), (49, 30314603960157041045075372279857152), (55, 32358788938584619890621146762051584), (56, 31314341999168032575550048167788544)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_847 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12326 ecItem_847 = true := by
  decide +kernel

@[expose] def ecItem_848 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [22], [4, 5, 6, 18, 19], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 22, 23, 24], false, true, false, some ⟨[9, 10, 11, 13, 15, 16, 17, 23, 24], [(9, 9826388665674942710347418113671168), (10, 18874071876272679535172753733713920), (11, 17465396673132663188849502902550528), (13, 16778618322781340459970014054711296), (15, 16420633777322323047234647856513024), (16, 16165152275316080895960775028375552), (17, 30314603960157041045075372279857152), (23, 32358788938584619890621146762051584), (24, 31314341999168032575550048167788544)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_848 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12327 ecItem_848 = true := by
  decide +kernel

@[expose] def ecItem_849 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [38], [3, 5, 7, 34, 35], [4, 25, 26, 27, 28, 29, 30, 31, 32, 33, 38, 39, 40], false, true, false, some ⟨[25, 26, 27, 29, 31, 32, 33, 39, 40], [(25, 9826388665674942710347418113671168), (26, 18874071876272679535172753733713920), (27, 17465396673132663188849502902550528), (29, 16778618322781340459970014054711296), (31, 16420633777322323047234647856513024), (32, 16165152275316080895960775028375552), (33, 30314603960157041045075372279857152), (39, 32358788938584619890621146762051584), (40, 31314341999168032575550048167788544)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_849 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12328 ecItem_849 = true := by
  decide +kernel

theorem hEdgeClauseChunk_16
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
    ∀ j, 12279 ≤ j → j < 12329 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12279 + (j - 12279) := by omega
  have hlt : j - 12279 < 50 := by omega
  rw [hsub]
  exact match j - 12279, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12279 ecItem_800 hEC_800 12279 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12280 ecItem_801 hEC_801 12280 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12281 ecItem_802 hEC_802 12281 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12282 ecItem_803 hEC_803 12282 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12283 ecItem_804 hEC_804 12283 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12284 ecItem_805 hEC_805 12284 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12285 ecItem_806 hEC_806 12285 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12286 ecItem_807 hEC_807 12286 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12287 ecItem_808 hEC_808 12287 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12288 ecItem_809 hEC_809 12288 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12289 ecItem_810 hEC_810 12289 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12290 ecItem_811 hEC_811 12290 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12291 ecItem_812 hEC_812 12291 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12292 ecItem_813 hEC_813 12292 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12293 ecItem_814 hEC_814 12293 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12294 ecItem_815 hEC_815 12294 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12295 ecItem_816 hEC_816 12295 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12296 ecItem_817 hEC_817 12296 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12297 ecItem_818 hEC_818 12297 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12298 ecItem_819 hEC_819 12298 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12299 ecItem_820 hEC_820 12299 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12300 ecItem_821 hEC_821 12300 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12301 ecItem_822 hEC_822 12301 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12302 ecItem_823 hEC_823 12302 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12303 ecItem_824 hEC_824 12303 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12304 ecItem_825 hEC_825 12304 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12305 ecItem_826 hEC_826 12305 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12306 ecItem_827 hEC_827 12306 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12307 ecItem_828 hEC_828 12307 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12308 ecItem_829 hEC_829 12308 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12309 ecItem_830 hEC_830 12309 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12310 ecItem_831 hEC_831 12310 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12311 ecItem_832 hEC_832 12311 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12312 ecItem_833 hEC_833 12312 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12313 ecItem_834 hEC_834 12313 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12314 ecItem_835 hEC_835 12314 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12315 ecItem_836 hEC_836 12315 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12316 ecItem_837 hEC_837 12316 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12317 ecItem_838 hEC_838 12317 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12318 ecItem_839 hEC_839 12318 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12319 ecItem_840 hEC_840 12319 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12320 ecItem_841 hEC_841 12320 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12321 ecItem_842 hEC_842 12321 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12322 ecItem_843 hEC_843 12322 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12323 ecItem_844 hEC_844 12323 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12324 ecItem_845 hEC_845 12324 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12325 ecItem_846 hEC_846 12325 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12326 ecItem_847 hEC_847 12326 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12327 ecItem_848 hEC_848 12327 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12328 ecItem_849 hEC_849 12328 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
