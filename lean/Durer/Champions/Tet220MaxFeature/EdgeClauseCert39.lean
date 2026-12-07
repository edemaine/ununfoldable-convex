module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1950 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(29, 7, ⟨4, 34, [3], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 35, 37, 39, 40], [(3, 117741000069988535682022923829248000), (7, 4398983094456916216653125843226198016), (25, 4562281427112481359193440822935683072), (26, 3223917022432838504530087057651924992), (27, 3582766784961137045099686259907887104), (29, 3515692399846397864685582978513895424), (31, 3595643240446915230542534737588649984), (32, 3597271326959078938677401664383614976), (33, 4151544418453396768201626340980424704), (35, 3437468422076271508632771793344528384), (37, 3516098391662982132857365978125697024), (39, 3559344994866162934444152330370678784), (40, 3537100175317405600396510661451972608)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1950 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9107 ecItem_1950 = true := by
  decide +kernel

@[expose] def ecItem_1951 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [3], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, some ⟨[3, 7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 39, 40], [(3, 129931477393031224815277557130723328), (7, 4560909047340093941825894938671316992), (25, 4476098612530988839009259506097979392), (26, 3230689528302308832773471776003850240), (27, 3702268199037567592589617255967358976), (29, 3647748777034917095336979671843602432), (31, 3512823655000365355854549950966792192), (32, 3500406368380707714836823968990625792), (33, 4175439124991080677237963884475711488), (34, 3224253309414281603114296860949348352), (35, 3543501856666959468768293246782668800), (39, 3574174455504244068177827067284422656), (40, 3562054409422333669748134707212582912)]⟩, .direct (4241061844819834675672940777715030929) (0)⟩)]

private theorem hEC_1951 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9108 ecItem_1951 = true := by
  decide +kernel

@[expose] def ecItem_1952 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [9], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (122709294988612950340994931856992153) (0)⟩)]

private theorem hEC_1952 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9109 ecItem_1952 = true := by
  decide +kernel

@[expose] def ecItem_1953 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [44], [3, 4, 8, 41, 49, 50], [5, 42, 43, 44, 45, 46, 47, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[42, 43, 45, 47, 51, 53, 55, 56], [(42, 9282915465030661427569532862464), (43, 14600672667929575821028253237248), (45, 13688205377238694233526637690880), (47, 19877456505321698371400263270400), (51, 13296683994714172433482349805568), (53, 15357344368658968402365629071360), (55, 29706939447149667928923801911296), (56, 27385040667339225273575076265984)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1953 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9110 ecItem_1953 = true := by
  decide +kernel

@[expose] def ecItem_1954 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [53], [3, 4, 8, 42, 43], [5, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1954 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9111 ecItem_1954 = true := by
  decide +kernel

@[expose] def ecItem_1955 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(68, 7, ⟨7, 36, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, some ⟨[4, 25, 26, 27, 28, 33, 34, 35], [(4, 1257368824873056762877791518588928), (25, 4464192147663450242606727993489358848), (26, 3382273121557495092769107400814755840), (27, 3786175365304357305986790771128270848), (28, 3778802397914016169831792346751041536), (33, 3955331976538588217677037771717345280), (34, 3103294313835820253828631404159696896), (35, 3597372179618042691045619256134729728)]⟩, .direct (183324320333989735804239137220999568584) (41571903023128365359991067221141130044)⟩)]

private theorem hEC_1955 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9112 ecItem_1955 = true := by
  decide +kernel

@[expose] def ecItem_1956 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(165, 3, ⟨36, 34, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (130955698175819645311070767849498363146) (73698700216199113668930477283448388102)⟩)]

private theorem hEC_1956 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9113 ecItem_1956 = true := by
  decide +kernel

@[expose] def ecItem_1957 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [5], [4], [3, 5, 6, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[5, 6, 9, 10, 11, 15, 16, 17, 18, 19, 21, 23, 24], [(5, 131584756774689875033838109398663168), (6, 4673696345655944637767807489426849792), (9, 4355067996217843970001089490617106432), (10, 3315399513192117637483460400940843008), (11, 3782177849203014402379527167294832640), (15, 3417288361995226982416755242880204800), (16, 3499981444221409408767258390589079552), (17, 4155931893480533774730541516430770176), (18, 3227686140183759959628990360236064768), (19, 3611471960866752985720454137660833792), (21, 3664938571687044870706087090867666944), (23, 3553475500084950621711082267772715008), (24, 3549744696362212130231470150903660544)]⟩, .direct (3469945824920822544055514032514621665) (0)⟩)]

private theorem hEC_1957 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9114 ecItem_1957 = true := by
  decide +kernel

@[expose] def ecItem_1958 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(186, 6, ⟨42, 48, [46], [5, 8], [41, 42, 43, 44, 45, 46, 47], false, true, false, none, .direct (1067975879230774856434658418974900282) (0)⟩)]

private theorem hEC_1958 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9115 ecItem_1958 = true := by
  decide +kernel

@[expose] def ecItem_1959 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [24], [4, 5, 9, 10, 15, 17], [3, 6, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 18, 19, 21, 23, 24], [(6, 45481173827734504554327883907072), (11, 8895438874839861263276440274599936), (13, 9132917870320958809639122985025536), (18, 16047026869273360303073668735434752), (19, 10660516390701696107195401802612736), (21, 10333083168841509482384311338401792), (23, 16555103837663789684199629158088704), (24, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1959 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9116 ecItem_1959 = true := by
  decide +kernel

@[expose] def ecItem_1960 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 384485046343929774764794618839040), (9, 10549606527533742806271006682906624), (10, 13289802595280773808399482332643328), (11, 9205871286913250318872928130695168), (13, 9450512866035066474572137673785344), (15, 12656570050111467237814160702046208), (17, 13272814788810141830515520228556800), (18, 16455993446012416968265756896657408), (19, 10982647740072903418840111325904896), (21, 10649686820548543254378344800583680), (23, 16933333279807275289361442471411712), (24, 16131238298113760170769084839886848)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1960 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9117 ecItem_1960 = true := by
  decide +kernel

@[expose] def ecItem_1961 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(54, 5, ⟨6, 11, [3], [4, 5], [3, 6, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (152940402318967567226159592628157616749) (46582749817957990033834003919201014274)⟩)]

private theorem hEC_1961 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9118 ecItem_1961 = true := by
  decide +kernel

@[expose] def ecItem_1962 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(73, 4, ⟨8, 43, [5], [3, 4], [5, 8, 41, 42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (152940402318967567226159592628157616749) (46582749817957990033834003919201014274)⟩)]

private theorem hEC_1962 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9119 ecItem_1962 = true := by
  decide +kernel

@[expose] def ecItem_1963 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [17], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (71608930228021042269211689497625377) (0)⟩)]

private theorem hEC_1963 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9120 ecItem_1963 = true := by
  decide +kernel

@[expose] def ecItem_1964 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [53], [3, 4, 41, 42, 47, 49], [5, 8, 43, 44, 45, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 50, 51, 53, 55, 56], [(8, 45481173827734504554327883907072), (43, 8895438874839861263276440274599936), (45, 9132917870320958809639122985025536), (50, 16047026869273360303073668735434752), (51, 10660516390701696107195401802612736), (53, 10333083168841509482384311338401792), (55, 16555103837663789684199629158088704), (56, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1964 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9121 ecItem_1964 = true := by
  decide +kernel

@[expose] def ecItem_1965 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [24], [4, 5, 6, 10, 11], [3, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1965 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9122 ecItem_1965 = true := by
  decide +kernel

@[expose] def ecItem_1966 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 8, ⟨6, 20, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, some ⟨[3, 9, 10, 11, 12, 17, 18, 19], [(3, 1257368824873056762877791518588928), (9, 4464192147663450242606727993489358848), (10, 3382273121557495092769107400814755840), (11, 3786175365304357305986790771128270848), (12, 3778802397914016169831792346751041536), (17, 3955331976538588217677037771717345280), (18, 3103294313835820253828631404159696896), (19, 3597372179618042691045619256134729728)]⟩, .direct (183324320333989735804239137220999568584) (41571903023128365359991067221141130044)⟩)]

private theorem hEC_1966 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9123 ecItem_1966 = true := by
  decide +kernel

@[expose] def ecItem_1967 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [37], [3, 5, 25, 26, 31, 33], [4, 7, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 34, 35, 37, 39, 40], [(7, 45481173827734504554327883907072), (27, 8895438874839861263276440274599936), (29, 9132917870320958809639122985025536), (34, 16047026869273360303073668735434752), (35, 10660516390701696107195401802612736), (37, 10333083168841509482384311338401792), (39, 16555103837663789684199629158088704), (40, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1967 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9124 ecItem_1967 = true := by
  decide +kernel

@[expose] def ecItem_1968 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(151, 3, ⟨32, 31, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 26, 30], [(4, 51778021141955949846085303393058816), (26, 3419484368658278372271357600064339968), (30, 3737291219637257599673015851978588160)]⟩, .direct (210140208553062907832321478433820241503) (18436279025888816379216739412632281485)⟩)]

private theorem hEC_1968 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9125 ecItem_1968 = true := by
  decide +kernel

@[expose] def ecItem_1969 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [40], [3, 5, 25, 26, 31, 33], [4, 7, 27, 28, 29, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 34, 35, 37, 39, 40], [(7, 45481173827734504554327883907072), (27, 8895438874839861263276440274599936), (29, 9132917870320958809639122985025536), (34, 16047026869273360303073668735434752), (35, 10660516390701696107195401802612736), (37, 10333083168841509482384311338401792), (39, 16555103837663789684199629158088704), (40, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1969 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9126 ecItem_1969 = true := by
  decide +kernel

@[expose] def ecItem_1970 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [37], [3, 5, 7, 26, 27], [4, 25, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1970 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9127 ecItem_1970 = true := by
  decide +kernel

@[expose] def ecItem_1971 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(146, 1, ⟨29, 27, [4], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 26, 28], [(4, 49111325781335008774707861283405824), (26, 3402830539162059938264769162440081408), (28, 3708813279569696626528423546590330880)]⟩, .direct (117616747841320345710939398300529567352) (77314936417153766660651265141282201)⟩)]

private theorem hEC_1971 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9128 ecItem_1971 = true := by
  decide +kernel

@[expose] def ecItem_1972 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [56], [3, 4, 41, 42, 47, 49], [5, 8, 43, 44, 45, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 50, 51, 53, 55, 56], [(8, 45481173827734504554327883907072), (43, 8895438874839861263276440274599936), (45, 9132917870320958809639122985025536), (50, 16047026869273360303073668735434752), (51, 10660516390701696107195401802612736), (53, 10333083168841509482384311338401792), (55, 16555103837663789684199629158088704), (56, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1972 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9129 ecItem_1972 = true := by
  decide +kernel

@[expose] def ecItem_1973 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 384485046343929774764794618839040), (41, 10549606527533742806271006682906624), (42, 13289802595280773808399482332643328), (43, 9205871286913250318872928130695168), (45, 9450512866035066474572137673785344), (47, 12656570050111467237814160702046208), (49, 13272814788810141830515520228556800), (50, 16455993446012416968265756896657408), (51, 10982647740072903418840111325904896), (53, 10649686820548543254378344800583680), (55, 16933333279807275289361442471411712), (56, 16131238298113760170769084839886848)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1973 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9130 ecItem_1973 = true := by
  decide +kernel

@[expose] def ecItem_1974 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [21], [4, 5, 9, 10, 15, 17], [3, 6, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 18, 19, 21, 23, 24], [(6, 45481173827734504554327883907072), (11, 8895438874839861263276440274599936), (13, 9132917870320958809639122985025536), (18, 16047026869273360303073668735434752), (19, 10660516390701696107195401802612736), (21, 10333083168841509482384311338401792), (23, 16555103837663789684199629158088704), (24, 15766194724005335283602900926857216)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1974 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9131 ecItem_1974 = true := by
  decide +kernel

@[expose] def ecItem_1975 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(55, 4, ⟨6, 12, [3], [4], [3, 5, 6, 8, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (255211775190703847597530955573826158592)⟩)]

private theorem hEC_1975 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9132 ecItem_1975 = true := by
  decide +kernel

@[expose] def ecItem_1976 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(201, 3, ⟨49, 54, [4], [3], [4, 5, 7, 8, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 55, 56], false, true, false, some ⟨[5, 8, 50, 55], [(5, 2876404915449402530387554596957454336), (8, 11495396145723728102417919680085753856), (50, 8374039383623612394587325312356319232), (55, 8947721309030060004531088546240397312)]⟩, .direct (154458415935442407131242831126243108474) (55305380767867531164670488234794630255)⟩)]

private theorem hEC_1976 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9133 ecItem_1976 = true := by
  decide +kernel

@[expose] def ecItem_1977 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(89, 6, ⟨10, 16, [14], [3, 6], [9, 10, 11, 12, 13, 14, 15], false, true, false, none, .direct (1067975879230774856434658418974900282) (0)⟩)]

private theorem hEC_1977 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9134 ecItem_1977 = true := by
  decide +kernel

@[expose] def ecItem_1978 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(25, 12, ⟨4, 29, [40], [3, 5, 7, 26, 27], [4, 25, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_1978 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9135 ecItem_1978 = true := by
  decide +kernel

@[expose] def ecItem_1979 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(143, 3, ⟨28, 27, [4], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_1979 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9136 ecItem_1979 = true := by
  decide +kernel

@[expose] def ecItem_1980 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [21], [4, 5, 6, 10, 11], [3, 9, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_1980 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9137 ecItem_1980 = true := by
  decide +kernel

@[expose] def ecItem_1981 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(168, 1, ⟨37, 34, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 35, 36], [(4, 2815812275119097561720310377253699584), (35, 9225046372801214755434598780731654144), (36, 9255418182967777778604138251694374912)]⟩, .direct (56493013267909769361073049711843163723) (0)⟩)]

private theorem hEC_1981 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9138 ecItem_1981 = true := by
  decide +kernel

@[expose] def ecItem_1982 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(64, 3, ⟨7, 28, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .adapt (255211775190703847597530955573826158592)⟩)]

private theorem hEC_1982 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9139 ecItem_1982 = true := by
  decide +kernel

@[expose] def ecItem_1983 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(142, 1, ⟨28, 26, [4], [3, 5], [4, 7, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (202874485624700231869380225433363878184) (30734955316370000595307951121386500935)⟩)]

private theorem hEC_1983 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9140 ecItem_1983 = true := by
  decide +kernel

@[expose] def ecItem_1984 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(102, 1, ⟨16, 10, [3], [4], [3, 5, 6, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[3, 14, 15], [(3, 2838142532529101127932420391073480704), (14, 9353908534262047882445693917583114240), (15, 9327566172079409987529081391352381440)]⟩, .direct (33461671058947941141377316758730360282) (0)⟩)]

private theorem hEC_1984 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9141 ecItem_1984 = true := by
  decide +kernel

@[expose] def ecItem_1985 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(58, 7, ⟨6, 19, [3], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1985 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9142 ecItem_1985 = true := by
  decide +kernel

@[expose] def ecItem_1986 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(118, 1, ⟨21, 18, [3], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[3, 19, 20], [(3, 2813870096159919361970602622238851072), (19, 9218387512382226059900843418210795520), (20, 9248759322473624356354167463718420480)]⟩, .direct (56516221235281595296916787635915559714) (0)⟩)]

private theorem hEC_1986 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9143 ecItem_1986 = true := by
  decide +kernel

@[expose] def ecItem_1987 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(77, 6, ⟨8, 51, [5], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .adapt (255211775190703847597530955573826158592)⟩)]

private theorem hEC_1987 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9144 ecItem_1987 = true := by
  decide +kernel

@[expose] def ecItem_1988 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(63, 4, ⟨7, 27, [4], [3, 5], [4, 7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (152940402318967567226159592628157616749) (46582749817957990033834003919201014274)⟩)]

private theorem hEC_1988 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9145 ecItem_1988 = true := by
  decide +kernel

@[expose] def ecItem_1989 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(145, 3, ⟨29, 26, [4], [5], [3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[4, 27, 28], [(4, 2841387899502158436975146908365357056), (27, 9676461876946199193962268845546668032), (28, 9659430470222217408286485770988945408)]⟩, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_1989 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9146 ecItem_1989 = true := by
  decide +kernel

@[expose] def ecItem_1990 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(126, 3, ⟨24, 18, [5], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[3, 22, 23], [(3, 2838122959730834849122885052628205568), (22, 8873167305300461406552747927773642752), (23, 8897341442882323979150231635813728256)]⟩, .direct (170141183460469231731687303715884105728) (0)⟩)]

private theorem hEC_1990 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9147 ecItem_1990 = true := by
  decide +kernel

@[expose] def ecItem_1991 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(78, 7, ⟨8, 52, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[5, 41, 42, 43, 44, 49, 50, 51], [(5, 1257368824873056762877791518588928), (41, 4464192147663450242606727993489358848), (42, 3382273121557495092769107400814755840), (43, 3786175365304357305986790771128270848), (44, 3778802397914016169831792346751041536), (49, 3955331976538588217677037771717345280), (50, 3103294313835820253828631404159696896), (51, 3597372179618042691045619256134729728)]⟩, .direct (183324320333989735804239137220999568584) (41571903023128365359991067221141130044)⟩)]

private theorem hEC_1991 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9148 ecItem_1991 = true := by
  decide +kernel

@[expose] def ecItem_1992 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(42, 12, ⟨5, 45, [56], [3, 4, 8, 42, 43], [5, 41, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_1992 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9149 ecItem_1992 = true := by
  decide +kernel

@[expose] def ecItem_1993 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(46, 7, ⟨5, 50, [51], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 51, 53, 55, 56], [(8, 353083174216045355879146908024832), (41, 10435352596782782080453877342142464), (42, 12886267686077472551496076713000960), (43, 9010333038010507562571139934846976), (45, 8806888835913057846515249360928768), (47, 12835787556923639170809448640806912), (48, 11826786132918626354135500534579200), (49, 13761015838666495305527417603358720), (51, 10985748662263577639816414223138816), (53, 11290007382659496605160773934645248), (55, 16562356719798099495898160922886144), (56, 15999269571438260485412683167825920)]⟩, .base⟩)]

private theorem hEC_1993 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9150 ecItem_1993 = true := by
  decide +kernel

@[expose] def ecItem_1994 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(74, 3, ⟨8, 44, [5], [4], [3, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 41, 42, 43, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .adapt (255211775190703847597530955573826158592)⟩)]

private theorem hEC_1994 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 9151 ecItem_1994 = true := by
  decide +kernel

theorem hEdgeClauseChunk_39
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
    ∀ j, 9107 ≤ j → j < 9152 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 9107 + (j - 9107) := by omega
  have hlt : j - 9107 < 45 := by omega
  rw [hsub]
  exact match j - 9107, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9107 ecItem_1950 hEC_1950 9107 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9108 ecItem_1951 hEC_1951 9108 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9109 ecItem_1952 hEC_1952 9109 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9110 ecItem_1953 hEC_1953 9110 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9111 ecItem_1954 hEC_1954 9111 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9112 ecItem_1955 hEC_1955 9112 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9113 ecItem_1956 hEC_1956 9113 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9114 ecItem_1957 hEC_1957 9114 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9115 ecItem_1958 hEC_1958 9115 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9116 ecItem_1959 hEC_1959 9116 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9117 ecItem_1960 hEC_1960 9117 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9118 ecItem_1961 hEC_1961 9118 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9119 ecItem_1962 hEC_1962 9119 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9120 ecItem_1963 hEC_1963 9120 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9121 ecItem_1964 hEC_1964 9121 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9122 ecItem_1965 hEC_1965 9122 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9123 ecItem_1966 hEC_1966 9123 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9124 ecItem_1967 hEC_1967 9124 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9125 ecItem_1968 hEC_1968 9125 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9126 ecItem_1969 hEC_1969 9126 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9127 ecItem_1970 hEC_1970 9127 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9128 ecItem_1971 hEC_1971 9128 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9129 ecItem_1972 hEC_1972 9129 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9130 ecItem_1973 hEC_1973 9130 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9131 ecItem_1974 hEC_1974 9131 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9132 ecItem_1975 hEC_1975 9132 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9133 ecItem_1976 hEC_1976 9133 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9134 ecItem_1977 hEC_1977 9134 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9135 ecItem_1978 hEC_1978 9135 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9136 ecItem_1979 hEC_1979 9136 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9137 ecItem_1980 hEC_1980 9137 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9138 ecItem_1981 hEC_1981 9138 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9139 ecItem_1982 hEC_1982 9139 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9140 ecItem_1983 hEC_1983 9140 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9141 ecItem_1984 hEC_1984 9141 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9142 ecItem_1985 hEC_1985 9142 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9143 ecItem_1986 hEC_1986 9143 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9144 ecItem_1987 hEC_1987 9144 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9145 ecItem_1988 hEC_1988 9145 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9146 ecItem_1989 hEC_1989 9146 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9147 ecItem_1990 hEC_1990 9147 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9148 ecItem_1991 hEC_1991 9148 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9149 ecItem_1992 hEC_1992 9149 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9150 ecItem_1993 hEC_1993 9150 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 9151 ecItem_1994 hEC_1994 9151 le_rfl (Nat.lt_succ_self _)
  | _ + 45, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
