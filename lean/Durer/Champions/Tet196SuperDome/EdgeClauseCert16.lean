module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_800 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [30], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_800 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11683 ecItem_800 = true := by
  decide +kernel

@[expose] def ecItem_801 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 4, ⟨6, 13, [14], [3], [6, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (7006455438864074066689800608886) (0)⟩)]

private theorem hEC_801 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11684 ecItem_801 = true := by
  decide +kernel

@[expose] def ecItem_802 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(47, 2, ⟨6, 9, [14], [3], [6, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .direct (4231481918066747186016456249476) (0)⟩)]

private theorem hEC_802 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11685 ecItem_802 = true := by
  decide +kernel

@[expose] def ecItem_803 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(50, 8, ⟨6, 16, [14], [3], [6, 9, 10, 11, 12, 13, 14, 15, 20, 21, 22], false, true, false, none, .direct (3102925838709356551169795297408) (0)⟩)]

private theorem hEC_803 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11686 ecItem_803 = true := by
  decide +kernel

@[expose] def ecItem_804 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [42, 44], [3, 4, 8, 37, 41, 45, 48, 49], [5, 38, 39, 42, 43, 44, 46, 47, 50], false, true, false, some ⟨[38, 43, 44, 47, 50], [(38, 1407843533448252854011691008), (43, 1419359236166385500053045248), (44, 1026060801433057780679311360), (47, 1064659345641485466987397120), (50, 1347148985568171835204304896)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_804 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11687 ecItem_804 = true := by
  decide +kernel

@[expose] def ecItem_805 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [41, 42, 44], [3, 4, 8, 37, 45, 48, 49], [5, 38, 39, 41, 42, 43, 44, 46, 47, 50], false, true, false, some ⟨[38, 41, 43, 44, 47, 50], [(38, 1660524022197988422922010624), (41, 1601535546834710422163030016), (43, 1600745383469116761137217536), (44, 1295080293786206040320114688), (47, 1332481970301195090351095808), (50, 1543855111321356163910467584)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_805 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11688 ecItem_805 = true := by
  decide +kernel

@[expose] def ecItem_806 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 2, ⟨7, 28, [34], [4], [7, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (592226944653131188442533179727) (0)⟩)]

private theorem hEC_806 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11689 ecItem_806 = true := by
  decide +kernel

@[expose] def ecItem_807 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 1, ⟨7, 23, [34], [4], [7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .direct (694768692397925651801923085991) (0)⟩)]

private theorem hEC_807 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11690 ecItem_807 = true := by
  decide +kernel

@[expose] def ecItem_808 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [45], [3, 4, 8], [5, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_808 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11691 ecItem_808 = true := by
  decide +kernel

@[expose] def ecItem_809 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [48], [3, 4, 44], [5, 8, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 45, 47, 48], [(8, 1716713280969510100240695296), (37, 4852800883813577647539726810349568), (38, 4785606202003134770988000028393472), (40, 4748704692801332250838687824216064), (41, 2906813991459083973603875694313472), (43, 2916697761384482293020366961901568), (45, 7445636478684037791792269459718144), (47, 7434571991456535362115317343977472), (48, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_809 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11692 ecItem_809 = true := by
  decide +kernel

@[expose] def ecItem_810 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [38], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_810 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11693 ecItem_810 = true := by
  decide +kernel

@[expose] def ecItem_811 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 12, ⟨5, 37, [39], [3, 4], [5, 8, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 38, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 1248586409281363758918139904), (38, 5598575654961342805159118330920960), (40, 5562070911101163068317956202037248), (41, 3116134685264998522193907596394496), (43, 3119195548493085135297347850338304), (44, 7007930737259068647063736423546880), (45, 6956183049535228689509728988954624), (47, 6944059396890576763019532557090816), (48, 3818114632494728037101804854444032), (50, 3816577169235074394044618095198208)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_811 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11694 ecItem_811 = true := by
  decide +kernel

@[expose] def ecItem_812 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(12, 2, ⟨3, 19, [22], [4, 5, 6, 17], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 20, 22], [(9, 405199777509466792337080320), (10, 563646377778124678064242688), (12, 559167342537415890049171456), (13, 1125930670593677148607741952), (15, 1129699983946273406639407104), (16, 854802071854281991947026432), (20, 872082352086534091071029248), (22, 873205511053920151430758400)]⟩, .base⟩)]

private theorem hEC_812 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11695 ecItem_812 = true := by
  decide +kernel

@[expose] def ecItem_813 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [25], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34, 36], [(7, 1709593161692909819362541568), (23, 4830783593467082881513794790490112), (24, 4768128106026230283745186195439616), (26, 4731051807532710093965662210752512), (27, 2902036708395062766413461585920000), (29, 2903002770285855674425173648343040), (31, 7458783231801947929190936581505024), (33, 7447650014255023919232212004765696), (34, 3589683907876772862654462612733952), (36, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_813 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11696 ecItem_813 = true := by
  decide +kernel

@[expose] def ecItem_814 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [24], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_814 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11697 ecItem_814 = true := by
  decide +kernel

@[expose] def ecItem_815 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 5, ⟨4, 33, [36], [3, 5, 7, 31], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 34, 36], [(23, 405199777509466792337080320), (24, 563646377778124678064242688), (26, 559167342537415890049171456), (27, 1125930670593677148607741952), (29, 1129699983946273406639407104), (30, 854802071854281991947026432), (34, 872082352086534091071029248), (36, 873205511053920151430758400)]⟩, .base⟩)]

private theorem hEC_815 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11698 ecItem_815 = true := by
  decide +kernel

@[expose] def ecItem_816 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨7, 30, [35], [4], [7, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36], false, true, false, none, .direct (1047070656187831491786929430025) (0)⟩)]

private theorem hEC_816 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11699 ecItem_816 = true := by
  decide +kernel

@[expose] def ecItem_817 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨7, 30, [34], [4], [7, 23, 24, 25, 26, 27, 28, 29, 34, 35, 36], false, true, false, none, .direct (283477951967086697483738297430) (0)⟩)]

private theorem hEC_817 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11700 ecItem_817 = true := by
  decide +kernel

@[expose] def ecItem_818 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 7, ⟨5, 50, [47], [3, 4, 8, 44], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49], false, true, false, some ⟨[37, 38, 40, 41, 43, 45, 47, 48], [(37, 142409166073863977717202944), (38, 255883452936515979063590912), (40, 248333294153132520048164864), (41, 605056537581540254150557696), (43, 601735845548184024779849728), (45, 1171666365128876909175767040), (47, 1167430077680366910867243008), (48, 443734874392038415443951616)]⟩, .base⟩)]

private theorem hEC_818 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11701 ecItem_818 = true := by
  decide +kernel

@[expose] def ecItem_819 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(37, 13, ⟨5, 40, [46], [3, 4, 37, 38, 44, 48], [5, 8, 41, 42, 43, 45, 46, 47, 49, 50], false, true, false, some ⟨[8, 41, 43, 45, 47, 50], [(8, 243205806065919999369805824), (41, 3128557297890656628224971721670656), (43, 3130618082235584577754115753377792), (45, 7001524518251736449737426884100096), (47, 6989283161703013572693302244802560), (50, 3834773084747168966142609699373056)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_819 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11702 ecItem_819 = true := by
  decide +kernel

@[expose] def ecItem_820 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [45], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_820 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11703 ecItem_820 = true := by
  decide +kernel

@[expose] def ecItem_821 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [50], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 45, 47, 48, 50], [(37, 141817395965418280134377472), (38, 255874550587928593920163840), (40, 248441065731899063409836032), (41, 602634156701975502387150848), (43, 599223862729871219077677056), (45, 1168071496237445018005012480), (47, 1163808897357921895902609408), (48, 442618904376862650541277184), (50, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_821 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11704 ecItem_821 = true := by
  decide +kernel

@[expose] def ecItem_822 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [48], [3, 4], [5, 8, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 38, 40, 41, 43, 45, 47, 48, 50], [(8, 1709593161692909819362541568), (37, 4830783593467082881513794790490112), (38, 4768128106026230283745186195439616), (40, 4731051807532710093965662210752512), (41, 2902036708395062766413461585920000), (43, 2903002770285855674425173648343040), (45, 7458783231801947929190936581505024), (47, 7447650014255023919232212004765696), (48, 3589683907876772862654462612733952), (50, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_822 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11705 ecItem_822 = true := by
  decide +kernel

@[expose] def ecItem_823 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 6, ⟨5, 44, [47], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 45, 47, 48, 50], [(37, 141817395965418280134377472), (38, 255874550587928593920163840), (40, 248441065731899063409836032), (41, 602634156701975502387150848), (43, 599223862729871219077677056), (45, 1168071496237445018005012480), (47, 1163808897357921895902609408), (48, 442618904376862650541277184), (50, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_823 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11706 ecItem_823 = true := by
  decide +kernel

@[expose] def ecItem_824 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 5, ⟨8, 48, [37], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .direct (48852327551128946393505270043638) (88445160330408757591384496374)⟩)]

private theorem hEC_824 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11707 ecItem_824 = true := by
  decide +kernel

@[expose] def ecItem_825 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨8, 41, [37], [5], [8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (59080006418377126440932214472189) (135015439915290467283931821731)⟩)]

private theorem hEC_825 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11708 ecItem_825 = true := by
  decide +kernel

@[expose] def ecItem_826 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(43, 8, ⟨5, 48, [47], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 45, 47, 50], [(37, 512521022818138268008185856), (38, 675525369985820693759000576), (40, 670197740038849596043034624), (41, 1244391487559362020124917760), (43, 1242729854710316781927399424), (44, 1092125266910144061262266368), (45, 1192488598164393828707991552), (47, 1187761161318800232919597056), (50, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_826 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11709 ecItem_826 = true := by
  decide +kernel

@[expose] def ecItem_827 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [50], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 47, 48, 50], [(37, 405240091118998576154279936), (38, 563647526928777878834249728), (40, 559175095317997038434516992), (41, 1126103733374539199930171392), (43, 1129868065731259622674661376), (44, 854886690526374833353129984), (47, 922442082754960401245405184), (48, 872090344294645590113910784), (50, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_827 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11710 ecItem_827 = true := by
  decide +kernel

@[expose] def ecItem_828 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(41, 4, ⟨5, 45, [47], [3, 4, 8], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 47, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 47, 48, 50], [(37, 405240091118998576154279936), (38, 563647526928777878834249728), (40, 559175095317997038434516992), (41, 1126103733374539199930171392), (43, 1129868065731259622674661376), (44, 854886690526374833353129984), (47, 922442082754960401245405184), (48, 872090344294645590113910784), (50, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_828 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11711 ecItem_828 = true := by
  decide +kernel

@[expose] def ecItem_829 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(38, 10, ⟨5, 41, [43], [3, 4, 8], [5, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .base⟩)]

private theorem hEC_829 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11712 ecItem_829 = true := by
  decide +kernel

@[expose] def ecItem_830 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [26], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_830 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11713 ecItem_830 = true := by
  decide +kernel

@[expose] def ecItem_831 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [33], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 31, 33, 34, 36], [(23, 141817395965418280134377472), (24, 255874550587928593920163840), (26, 248441065731899063409836032), (27, 602634156701975502387150848), (29, 599223862729871219077677056), (31, 1168071496237445018005012480), (33, 1163808897357921895902609408), (34, 442618904376862650541277184), (36, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_831 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11714 ecItem_831 = true := by
  decide +kernel

@[expose] def ecItem_832 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [36], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 31, 33, 34, 36], [(23, 141817395965418280134377472), (24, 255874550587928593920163840), (26, 248441065731899063409836032), (27, 602634156701975502387150848), (29, 599223862729871219077677056), (31, 1168071496237445018005012480), (33, 1163808897357921895902609408), (34, 442618904376862650541277184), (36, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_832 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11715 ecItem_832 = true := by
  decide +kernel

@[expose] def ecItem_833 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [29], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, none, .base⟩)]

private theorem hEC_833 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11716 ecItem_833 = true := by
  decide +kernel

@[expose] def ecItem_834 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 6, ⟨4, 30, [34], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 31, 33, 34, 36], [(7, 1709593161692909819362541568), (23, 4830783593467082881513794790490112), (24, 4768128106026230283745186195439616), (26, 4731051807532710093965662210752512), (27, 2902036708395062766413461585920000), (29, 2903002770285855674425173648343040), (31, 7458783231801947929190936581505024), (33, 7447650014255023919232212004765696), (34, 3589683907876772862654462612733952), (36, 3593543142496380620164383343902720)]⟩, .base⟩)]

private theorem hEC_834 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11717 ecItem_834 = true := by
  decide +kernel

@[expose] def ecItem_835 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [33], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 33, 36], [(23, 512521022818138268008185856), (24, 675525369985820693759000576), (26, 670197740038849596043034624), (27, 1244391487559362020124917760), (29, 1242729854710316781927399424), (30, 1092125266910144061262266368), (31, 1192488598164393828707991552), (33, 1187761161318800232919597056), (36, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_835 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11718 ecItem_835 = true := by
  decide +kernel

@[expose] def ecItem_836 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [36], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 31, 33, 36], [(23, 512521022818138268008185856), (24, 675525369985820693759000576), (26, 670197740038849596043034624), (27, 1244391487559362020124917760), (29, 1242729854710316781927399424), (30, 1092125266910144061262266368), (31, 1192488598164393828707991552), (33, 1187761161318800232919597056), (36, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_836 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11719 ecItem_836 = true := by
  decide +kernel

@[expose] def ecItem_837 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 8, ⟨4, 34, [27], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_837 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11720 ecItem_837 = true := by
  decide +kernel

@[expose] def ecItem_838 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [33], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 33, 34, 36], [(23, 405240091118998576154279936), (24, 563647526928777878834249728), (26, 559175095317997038434516992), (27, 1126103733374539199930171392), (29, 1129868065731259622674661376), (30, 854886690526374833353129984), (33, 922442082754960401245405184), (34, 872090344294645590113910784), (36, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_838 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11721 ecItem_838 = true := by
  decide +kernel

@[expose] def ecItem_839 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [36], [3, 5, 7], [4, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[23, 24, 26, 27, 29, 30, 33, 34, 36], [(23, 405240091118998576154279936), (24, 563647526928777878834249728), (26, 559175095317997038434516992), (27, 1126103733374539199930171392), (29, 1129868065731259622674661376), (30, 854886690526374833353129984), (33, 922442082754960401245405184), (34, 872090344294645590113910784), (36, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_839 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11722 ecItem_839 = true := by
  decide +kernel

@[expose] def ecItem_840 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(26, 4, ⟨4, 31, [34], [3, 5], [4, 7, 23, 24, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36], false, true, false, some ⟨[7, 23, 24, 26, 27, 29, 30, 33, 34, 36], [(7, 2674607135707070072839208960), (23, 4862563242238098338961589404696576), (24, 4685573210785995068359687924613120), (26, 4647801603541040118939990263595008), (27, 2958337343698023164765233376919552), (29, 2949121345996545845411430912753664), (30, 6730930401455103057198065758765056), (33, 6802454831512964832139291549237248), (34, 3655644000103658599566919612760064), (36, 3659003549022005005631745203109888)]⟩, .base⟩)]

private theorem hEC_840 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11723 ecItem_840 = true := by
  decide +kernel

@[expose] def ecItem_841 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 5, ⟨5, 47, [50], [3, 4, 8, 45], [5, 37, 38, 39, 40, 41, 42, 43, 44, 46, 48, 49, 50], false, true, false, some ⟨[37, 38, 40, 41, 43, 44, 48, 50], [(37, 405199777509466792337080320), (38, 563646377778124678064242688), (40, 559167342537415890049171456), (41, 1125930670593677148607741952), (43, 1129699983946273406639407104), (44, 854802071854281991947026432), (48, 872082352086534091071029248), (50, 873205511053920151430758400)]⟩, .base⟩)]

private theorem hEC_841 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11724 ecItem_841 = true := by
  decide +kernel

@[expose] def ecItem_842 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 5, ⟨8, 48, [49], [5], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 49, 50], false, true, false, none, .direct (1923662914894014146412537735004) (0)⟩)]

private theorem hEC_842 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11725 ecItem_842 = true := by
  decide +kernel

@[expose] def ecItem_843 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(36, 14, ⟨5, 38, [41], [3, 4], [5, 8, 37, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, some ⟨[8, 37, 40, 41, 43, 44, 45, 47, 48, 50], [(8, 2833259651070849515968790528), (37, 5190325750538063701804417453916160), (40, 4978200734291770741925969796268032), (41, 3129561782916482898259475263651840), (43, 3131522014592755816507685189189632), (44, 7045281763003543139212541225336832), (45, 7005531093553946128326405444861952), (47, 6993278871124275058008766264901632), (48, 3837403035350043032623528045182976), (50, 3836301756726865777684981565358080)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_843 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11726 ecItem_843 = true := by
  decide +kernel

@[expose] def ecItem_844 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(22, 13, ⟨4, 26, [29], [3, 5, 7, 24], [4, 23, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_844 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11727 ecItem_844 = true := by
  decide +kernel

@[expose] def ecItem_845 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(171, 4, ⟨37, 43, [8], [5], [8, 37, 38, 39, 40, 41, 42, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (170607041432262860662693890011068326736) (31460606988881721336267079611989118)⟩)]

private theorem hEC_845 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11728 ecItem_845 = true := by
  decide +kernel

@[expose] def ecItem_846 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(62, 4, ⟨8, 5, [48], [], [8, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (304342257948888303378906369986) (0)⟩)]

private theorem hEC_846 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11729 ecItem_846 = true := by
  decide +kernel

@[expose] def ecItem_847 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨8, 41, [48], [5], [8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (639558824367224476429678313446) (0)⟩)]

private theorem hEC_847 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11730 ecItem_847 = true := by
  decide +kernel

@[expose] def ecItem_848 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨8, 41, [49], [5], [8, 37, 38, 39, 40, 42, 43, 44, 45, 46, 47, 48, 49, 50], false, true, false, none, .direct (2361995409559601097172117681243) (0)⟩)]

private theorem hEC_848 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11731 ecItem_848 = true := by
  decide +kernel

@[expose] def ecItem_849 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 7, ⟨8, 44, [48], [5], [8, 37, 38, 39, 40, 41, 42, 43, 48, 49, 50], false, true, false, none, .direct (283477951967086697483738297430) (0)⟩)]

private theorem hEC_849 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11732 ecItem_849 = true := by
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
    ∀ j, 11683 ≤ j → j < 11733 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11683 + (j - 11683) := by omega
  have hlt : j - 11683 < 50 := by omega
  rw [hsub]
  exact match j - 11683, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11683 ecItem_800 hEC_800 11683 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11684 ecItem_801 hEC_801 11684 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11685 ecItem_802 hEC_802 11685 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11686 ecItem_803 hEC_803 11686 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11687 ecItem_804 hEC_804 11687 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11688 ecItem_805 hEC_805 11688 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11689 ecItem_806 hEC_806 11689 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11690 ecItem_807 hEC_807 11690 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11691 ecItem_808 hEC_808 11691 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11692 ecItem_809 hEC_809 11692 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11693 ecItem_810 hEC_810 11693 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11694 ecItem_811 hEC_811 11694 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11695 ecItem_812 hEC_812 11695 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11696 ecItem_813 hEC_813 11696 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11697 ecItem_814 hEC_814 11697 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11698 ecItem_815 hEC_815 11698 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11699 ecItem_816 hEC_816 11699 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11700 ecItem_817 hEC_817 11700 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11701 ecItem_818 hEC_818 11701 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11702 ecItem_819 hEC_819 11702 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11703 ecItem_820 hEC_820 11703 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11704 ecItem_821 hEC_821 11704 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11705 ecItem_822 hEC_822 11705 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11706 ecItem_823 hEC_823 11706 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11707 ecItem_824 hEC_824 11707 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11708 ecItem_825 hEC_825 11708 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11709 ecItem_826 hEC_826 11709 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11710 ecItem_827 hEC_827 11710 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11711 ecItem_828 hEC_828 11711 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11712 ecItem_829 hEC_829 11712 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11713 ecItem_830 hEC_830 11713 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11714 ecItem_831 hEC_831 11714 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11715 ecItem_832 hEC_832 11715 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11716 ecItem_833 hEC_833 11716 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11717 ecItem_834 hEC_834 11717 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11718 ecItem_835 hEC_835 11718 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11719 ecItem_836 hEC_836 11719 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11720 ecItem_837 hEC_837 11720 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11721 ecItem_838 hEC_838 11721 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11722 ecItem_839 hEC_839 11722 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11723 ecItem_840 hEC_840 11723 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11724 ecItem_841 hEC_841 11724 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11725 ecItem_842 hEC_842 11725 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11726 ecItem_843 hEC_843 11726 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11727 ecItem_844 hEC_844 11727 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11728 ecItem_845 hEC_845 11728 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11729 ecItem_846 hEC_846 11729 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11730 ecItem_847 hEC_847 11730 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11731 ecItem_848 hEC_848 11731 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11732 ecItem_849 hEC_849 11732 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
