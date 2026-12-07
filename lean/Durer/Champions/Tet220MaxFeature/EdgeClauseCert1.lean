module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220MaxFeature.EdgeRefAll
public import Durer.Champions.Tet220MaxFeature.Clauses

public section

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_50 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(213, 0, ⟨54, 49, [56], [5, 50], [54, 55, 56], false, true, false, none, .direct (1821828231290504915474176509544366) (0)⟩)]

private theorem hEC_50 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7207 ecItem_50 = true := by
  decide +kernel

@[expose] def ecItem_51 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .base⟩)]

private theorem hEC_51 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7208 ecItem_51 = true := by
  decide +kernel

@[expose] def ecItem_52 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(28, 4, ⟨4, 33, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .base⟩)]

private theorem hEC_52 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7209 ecItem_52 = true := by
  decide +kernel

@[expose] def ecItem_53 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(45, 4, ⟨5, 49, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .base⟩)]

private theorem hEC_53 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7210 ecItem_53 = true := by
  decide +kernel

@[expose] def ecItem_54 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [35], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 376839607754074693484166386810880), (25, 10292936509351817352522790374211584), (26, 13218591586883834589139973179441152), (27, 9270630839864781345595212966133760), (29, 9454344622065557220957731472539648), (31, 12508431088309622242805292950618112), (32, 11212157527803617797457523725303808), (33, 13404091494137941688014296173248512), (34, 16179135049752748692095084674416640), (35, 11084245884275533876679384431067136), (37, 10812994524459381191386011984199680), (39, 16855636789607998129546423821139968), (40, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_54 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7211 ecItem_54 = true := by
  decide +kernel

@[expose] def ecItem_55 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [51], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376839607754074693484166386810880), (41, 10292936509351817352522790374211584), (42, 13218591586883834589139973179441152), (43, 9270630839864781345595212966133760), (45, 9454344622065557220957731472539648), (47, 12508431088309622242805292950618112), (48, 11212157527803617797457523725303808), (49, 13404091494137941688014296173248512), (50, 16179135049752748692095084674416640), (51, 11084245884275533876679384431067136), (53, 10812994524459381191386011984199680), (55, 16855636789607998129546423821139968), (56, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_55 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7212 ecItem_55 = true := by
  decide +kernel

@[expose] def ecItem_56 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [19], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 376839607754074693484166386810880), (9, 10292936509351817352522790374211584), (10, 13218591586883834589139973179441152), (11, 9270630839864781345595212966133760), (13, 9454344622065557220957731472539648), (15, 12508431088309622242805292950618112), (16, 11212157527803617797457523725303808), (17, 13404091494137941688014296173248512), (18, 16179135049752748692095084674416640), (19, 11084245884275533876679384431067136), (21, 10812994524459381191386011984199680), (23, 16855636789607998129546423821139968), (24, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_56 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7213 ecItem_56 = true := by
  decide +kernel

@[expose] def ecItem_57 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [42], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376839607754074693484166386810880), (41, 10292936509351817352522790374211584), (42, 13218591586883834589139973179441152), (43, 9270630839864781345595212966133760), (45, 9454344622065557220957731472539648), (47, 12508431088309622242805292950618112), (48, 11212157527803617797457523725303808), (49, 13404091494137941688014296173248512), (50, 16179135049752748692095084674416640), (51, 11084245884275533876679384431067136), (53, 10812994524459381191386011984199680), (55, 16855636789607998129546423821139968), (56, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_57 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7214 ecItem_57 = true := by
  decide +kernel

@[expose] def ecItem_58 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(0, 0, ⟨3, 0, [10], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 9, 10, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 376839607754074693484166386810880), (9, 10292936509351817352522790374211584), (10, 13218591586883834589139973179441152), (11, 9270630839864781345595212966133760), (13, 9454344622065557220957731472539648), (15, 12508431088309622242805292950618112), (16, 11212157527803617797457523725303808), (17, 13404091494137941688014296173248512), (18, 16179135049752748692095084674416640), (19, 11084245884275533876679384431067136), (21, 10812994524459381191386011984199680), (23, 16855636789607998129546423821139968), (24, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_58 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7215 ecItem_58 = true := by
  decide +kernel

@[expose] def ecItem_59 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [26], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 376839607754074693484166386810880), (25, 10292936509351817352522790374211584), (26, 13218591586883834589139973179441152), (27, 9270630839864781345595212966133760), (29, 9454344622065557220957731472539648), (31, 12508431088309622242805292950618112), (32, 11212157527803617797457523725303808), (33, 13404091494137941688014296173248512), (34, 16179135049752748692095084674416640), (35, 11084245884275533876679384431067136), (37, 10812994524459381191386011984199680), (39, 16855636789607998129546423821139968), (40, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_59 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7216 ecItem_59 = true := by
  decide +kernel

@[expose] def ecItem_60 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(57, 9, ⟨6, 18, [11], [3, 9], [6, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (9047745892355956853762027073222900) (0)⟩)]

private theorem hEC_60 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7217 ecItem_60 = true := by
  decide +kernel

@[expose] def ecItem_61 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(66, 8, ⟨7, 34, [27], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 33, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (9047745892355956853762027073222900) (0)⟩)]

private theorem hEC_61 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7218 ecItem_61 = true := by
  decide +kernel

@[expose] def ecItem_62 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(76, 8, ⟨8, 50, [43], [5, 41], [8, 42, 43, 44, 45, 46, 47, 48, 49, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (9047745892355956853762027073222900) (0)⟩)]

private theorem hEC_62 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7219 ecItem_62 = true := by
  decide +kernel

@[expose] def ecItem_63 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(90, 1, ⟨11, 6, [12], [3, 10], [11, 12, 13], false, true, false, none, .direct (925959263624932150912154188625862507) (144999830019674942851459359332)⟩)]

private theorem hEC_63 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7220 ecItem_63 = true := by
  decide +kernel

@[expose] def ecItem_64 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(187, 1, ⟨43, 8, [44], [5, 42], [43, 44, 45], false, true, false, none, .direct (925959263624932150912154188625862507) (144999830019674942851459359332)⟩)]

private theorem hEC_64 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7221 ecItem_64 = true := by
  decide +kernel

@[expose] def ecItem_65 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(107, 3, ⟨18, 17, [6], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (136084806753250908408403628481045016699) (483448843547308162386360079645435532)⟩)]

private theorem hEC_65 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7222 ecItem_65 = true := by
  decide +kernel

@[expose] def ecItem_66 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(156, 3, ⟨34, 33, [7], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (136084806753250908408403628481045016699) (483448843547308162386360079645435532)⟩)]

private theorem hEC_66 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7223 ecItem_66 = true := by
  decide +kernel

@[expose] def ecItem_67 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(203, 3, ⟨50, 49, [8], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (136084806753250908408403628481045016699) (483448843547308162386360079645435532)⟩)]

private theorem hEC_67 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7224 ecItem_67 = true := by
  decide +kernel

@[expose] def ecItem_68 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [15], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 228883634149377304857250992488448), (11, 8898565508679564090773917866655744), (13, 9240753709798476220283776604831744), (15, 12238436086319680896908383574032384), (16, 11297259385020952048452471070130176), (17, 12712124375448082712442430132584448), (18, 16507590775836611203127895425810432), (19, 10596772965524389983483268551409664), (21, 10425536834358539857279409604001792), (23, 16682328924637125092863117646364672), (24, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_68 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7225 ecItem_68 = true := by
  decide +kernel

@[expose] def ecItem_69 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [31], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 228883634149377304857250992488448), (27, 8898565508679564090773917866655744), (29, 9240753709798476220283776604831744), (31, 12238436086319680896908383574032384), (32, 11297259385020952048452471070130176), (33, 12712124375448082712442430132584448), (34, 16507590775836611203127895425810432), (35, 10596772965524389983483268551409664), (37, 10425536834358539857279409604001792), (39, 16682328924637125092863117646364672), (40, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_69 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7226 ecItem_69 = true := by
  decide +kernel

@[expose] def ecItem_70 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [47], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 228883634149377304857250992488448), (43, 8898565508679564090773917866655744), (45, 9240753709798476220283776604831744), (47, 12238436086319680896908383574032384), (48, 11297259385020952048452471070130176), (49, 12712124375448082712442430132584448), (50, 16507590775836611203127895425810432), (51, 10596772965524389983483268551409664), (53, 10425536834358539857279409604001792), (55, 16682328924637125092863117646364672), (56, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_70 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7227 ecItem_70 = true := by
  decide +kernel

@[expose] def ecItem_71 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(18, 3, ⟨4, 1, [38], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 25, 26, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 376839607754074693484166386810880), (25, 10292936509351817352522790374211584), (26, 13218591586883834589139973179441152), (27, 9270630839864781345595212966133760), (29, 9454344622065557220957731472539648), (31, 12508431088309622242805292950618112), (32, 11212157527803617797457523725303808), (33, 13404091494137941688014296173248512), (34, 16179135049752748692095084674416640), (35, 11084245884275533876679384431067136), (37, 10812994524459381191386011984199680), (39, 16855636789607998129546423821139968), (40, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_71 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7228 ecItem_71 = true := by
  decide +kernel

@[expose] def ecItem_72 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(35, 3, ⟨5, 2, [54], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 41, 42, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 376839607754074693484166386810880), (41, 10292936509351817352522790374211584), (42, 13218591586883834589139973179441152), (43, 9270630839864781345595212966133760), (45, 9454344622065557220957731472539648), (47, 12508431088309622242805292950618112), (48, 11212157527803617797457523725303808), (49, 13404091494137941688014296173248512), (50, 16179135049752748692095084674416640), (51, 11084245884275533876679384431067136), (53, 10812994524459381191386011984199680), (55, 16855636789607998129546423821139968), (56, 16024414518249123373843093458518016)]⟩, .base⟩)]

private theorem hEC_72 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7229 ecItem_72 = true := by
  decide +kernel

@[expose] def ecItem_73 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [51], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 228883634149377304857250992488448), (43, 8898565508679564090773917866655744), (45, 9240753709798476220283776604831744), (47, 12238436086319680896908383574032384), (48, 11297259385020952048452471070130176), (49, 12712124375448082712442430132584448), (50, 16507590775836611203127895425810432), (51, 10596772965524389983483268551409664), (53, 10425536834358539857279409604001792), (55, 16682328924637125092863117646364672), (56, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_73 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7230 ecItem_73 = true := by
  decide +kernel

@[expose] def ecItem_74 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [19], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 228883634149377304857250992488448), (11, 8898565508679564090773917866655744), (13, 9240753709798476220283776604831744), (15, 12238436086319680896908383574032384), (16, 11297259385020952048452471070130176), (17, 12712124375448082712442430132584448), (18, 16507590775836611203127895425810432), (19, 10596772965524389983483268551409664), (21, 10425536834358539857279409604001792), (23, 16682328924637125092863117646364672), (24, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_74 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7231 ecItem_74 = true := by
  decide +kernel

@[expose] def ecItem_75 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [35], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 228883634149377304857250992488448), (27, 8898565508679564090773917866655744), (29, 9240753709798476220283776604831744), (31, 12238436086319680896908383574032384), (32, 11297259385020952048452471070130176), (33, 12712124375448082712442430132584448), (34, 16507590775836611203127895425810432), (35, 10596772965524389983483268551409664), (37, 10425536834358539857279409604001792), (39, 16682328924637125092863117646364672), (40, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_75 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7232 ecItem_75 = true := by
  decide +kernel

@[expose] def ecItem_76 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(108, 5, ⟨18, 20, [22], [3, 6], [17, 18, 19, 21, 22, 23, 24], false, true, false, none, .direct (454334074359738598418078575237080855) (0)⟩)]

private theorem hEC_76 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7233 ecItem_76 = true := by
  decide +kernel

@[expose] def ecItem_77 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(157, 5, ⟨34, 36, [38], [4, 7], [33, 34, 35, 37, 38, 39, 40], false, true, false, none, .direct (454334074359738598418078575237080855) (0)⟩)]

private theorem hEC_77 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7234 ecItem_77 = true := by
  decide +kernel

@[expose] def ecItem_78 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(204, 5, ⟨50, 52, [54], [5, 8], [49, 50, 51, 53, 54, 55, 56], false, true, false, none, .direct (454334074359738598418078575237080855) (0)⟩)]

private theorem hEC_78 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7235 ecItem_78 = true := by
  decide +kernel

@[expose] def ecItem_79 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(125, 0, ⟨24, 3, [23], [17, 18, 22], [23, 24], false, true, false, none, .direct (349177674290723352671988635688182749) (58234604531138531636811916559)⟩)]

private theorem hEC_79 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7236 ecItem_79 = true := by
  decide +kernel

@[expose] def ecItem_80 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(174, 0, ⟨40, 4, [39], [33, 34, 38], [39, 40], false, true, false, none, .direct (349177674290723352671988635688182749) (58234604531138531636811916559)⟩)]

private theorem hEC_80 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7237 ecItem_80 = true := by
  decide +kernel

@[expose] def ecItem_81 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(217, 0, ⟨56, 5, [55], [49, 50, 54], [55, 56], false, true, false, none, .direct (349177674290723352671988635688182749) (58234604531138531636811916559)⟩)]

private theorem hEC_81 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7238 ecItem_81 = true := by
  decide +kernel

@[expose] def ecItem_82 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(136, 5, ⟨26, 30, [28], [4, 7], [25, 26, 27, 28, 29, 31, 32], false, true, false, none, .direct (541266841774534590544839887281637004) (0)⟩)]

private theorem hEC_82 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7239 ecItem_82 = true := by
  decide +kernel

@[expose] def ecItem_83 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(185, 5, ⟨42, 46, [44], [5, 8], [41, 42, 43, 44, 45, 47, 48], false, true, false, none, .direct (541266841774534590544839887281637004) (0)⟩)]

private theorem hEC_83 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7240 ecItem_83 = true := by
  decide +kernel

@[expose] def ecItem_84 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(88, 5, ⟨10, 14, [12], [3, 6], [9, 10, 11, 12, 13, 15, 16], false, true, false, none, .direct (541266841774534590544839887281637004) (0)⟩)]

private theorem hEC_84 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7241 ecItem_84 = true := by
  decide +kernel

@[expose] def ecItem_85 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(205, 6, ⟨50, 53, [49], [5], [8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .direct (1218831478232347088282580311077431423) (0)⟩)]

private theorem hEC_85 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7242 ecItem_85 = true := by
  decide +kernel

@[expose] def ecItem_86 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(109, 6, ⟨18, 21, [17], [3], [6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, none, .direct (1218831478232347088282580311077431423) (0)⟩)]

private theorem hEC_86 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7243 ecItem_86 = true := by
  decide +kernel

@[expose] def ecItem_87 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(158, 6, ⟨34, 37, [33], [4], [7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, none, .direct (1218831478232347088282580311077431423) (0)⟩)]

private theorem hEC_87 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7244 ecItem_87 = true := by
  decide +kernel

@[expose] def ecItem_88 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 11, ⟨3, 16, [17], [4, 5, 9], [3, 6, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 10, 11, 13, 15, 17, 18, 19, 21, 23, 24], [(6, 255488164398590010708869437718528), (10, 13120393859811895493174834415796224), (11, 9048469033209335715477369309364224), (13, 9302342982030096399369948289302528), (15, 12544560621279979040378903897047040), (17, 12999569249287700181146553743835136), (18, 16191245315929281874758993465835520), (19, 10802294948386990415567815014612992), (21, 10460264584563468448118281250799616), (23, 16662369139084231056037454427455488), (24, 15870078885774284201404946972672000)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_88 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7245 ecItem_88 = true := by
  decide +kernel

@[expose] def ecItem_89 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(27, 14, ⟨4, 32, [33], [3, 5, 25], [4, 7, 26, 27, 28, 29, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 26, 27, 29, 31, 33, 34, 35, 37, 39, 40], [(7, 255488164398590010708869437718528), (26, 13120393859811895493174834415796224), (27, 9048469033209335715477369309364224), (29, 9302342982030096399369948289302528), (31, 12544560621279979040378903897047040), (33, 12999569249287700181146553743835136), (34, 16191245315929281874758993465835520), (35, 10802294948386990415567815014612992), (37, 10460264584563468448118281250799616), (39, 16662369139084231056037454427455488), (40, 15870078885774284201404946972672000)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_89 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7246 ecItem_89 = true := by
  decide +kernel

@[expose] def ecItem_90 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(44, 14, ⟨5, 48, [49], [3, 4, 41], [5, 8, 42, 43, 44, 45, 46, 47, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 42, 43, 45, 47, 49, 50, 51, 53, 55, 56], [(8, 255488164398590010708869437718528), (42, 13120393859811895493174834415796224), (43, 9048469033209335715477369309364224), (45, 9302342982030096399369948289302528), (47, 12544560621279979040378903897047040), (49, 12999569249287700181146553743835136), (50, 16191245315929281874758993465835520), (51, 10802294948386990415567815014612992), (53, 10460264584563468448118281250799616), (55, 16662369139084231056037454427455488), (56, 15870078885774284201404946972672000)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_90 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7247 ecItem_90 = true := by
  decide +kernel

@[expose] def ecItem_91 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [43], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 228883634149377304857250992488448), (43, 8898565508679564090773917866655744), (45, 9240753709798476220283776604831744), (47, 12238436086319680896908383574032384), (48, 11297259385020952048452471070130176), (49, 12712124375448082712442430132584448), (50, 16507590775836611203127895425810432), (51, 10596772965524389983483268551409664), (53, 10425536834358539857279409604001792), (55, 16682328924637125092863117646364672), (56, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_91 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7248 ecItem_91 = true := by
  decide +kernel

@[expose] def ecItem_92 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(6, 10, ⟨3, 10, [11], [4, 5, 9], [3, 6, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, some ⟨[6, 11, 13, 15, 16, 17, 18, 19, 21, 23, 24], [(6, 228883634149377304857250992488448), (11, 8898565508679564090773917866655744), (13, 9240753709798476220283776604831744), (15, 12238436086319680896908383574032384), (16, 11297259385020952048452471070130176), (17, 12712124375448082712442430132584448), (18, 16507590775836611203127895425810432), (19, 10596772965524389983483268551409664), (21, 10425536834358539857279409604001792), (23, 16682328924637125092863117646364672), (24, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_92 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7249 ecItem_92 = true := by
  decide +kernel

@[expose] def ecItem_93 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(23, 13, ⟨4, 26, [27], [3, 5, 25], [4, 7, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, some ⟨[7, 27, 29, 31, 32, 33, 34, 35, 37, 39, 40], [(7, 228883634149377304857250992488448), (27, 8898565508679564090773917866655744), (29, 9240753709798476220283776604831744), (31, 12238436086319680896908383574032384), (32, 11297259385020952048452471070130176), (33, 12712124375448082712442430132584448), (34, 16507590775836611203127895425810432), (35, 10596772965524389983483268551409664), (37, 10425536834358539857279409604001792), (39, 16682328924637125092863117646364672), (40, 15936861530162036110497233420419072)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_93 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7250 ecItem_93 = true := by
  decide +kernel

@[expose] def ecItem_94 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 10, ⟨7, 1, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (8755187460851771831161392852040381513) (0)⟩)]

private theorem hEC_94 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7251 ecItem_94 = true := by
  decide +kernel

@[expose] def ecItem_95 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 10, ⟨8, 2, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, none, .direct (8755187460851771831161392852040381513) (0)⟩)]

private theorem hEC_95 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7252 ecItem_95 = true := by
  decide +kernel

@[expose] def ecItem_96 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(51, 0, ⟨6, 0, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24], false, true, false, none, .direct (8755187460851771831161392852040381513) (0)⟩)]

private theorem hEC_96 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7253 ecItem_96 = true := by
  decide +kernel

@[expose] def ecItem_97 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(92, 0, ⟨12, 6, [13], [3, 10], [11, 12, 13], false, true, false, none, .direct (652796091690379421933996095516853) (0)⟩)]

private theorem hEC_97 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7254 ecItem_97 = true := by
  decide +kernel

@[expose] def ecItem_98 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(141, 0, ⟨28, 7, [29], [4, 26], [27, 28, 29], false, true, false, none, .direct (652796091690379421933996095516853) (0)⟩)]

private theorem hEC_98 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7255 ecItem_98 = true := by
  decide +kernel

@[expose] def ecItem_99 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(189, 0, ⟨44, 8, [45], [5, 42], [43, 44, 45], false, true, false, none, .direct (652796091690379421933996095516853) (0)⟩)]

private theorem hEC_99 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 7256 ecItem_99 = true := by
  decide +kernel

theorem hEdgeClauseChunk_1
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
    ∀ j, 7207 ≤ j → j < 7257 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 7207 + (j - 7207) := by omega
  have hlt : j - 7207 < 50 := by omega
  rw [hsub]
  exact match j - 7207, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7207 ecItem_50 hEC_50 7207 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7208 ecItem_51 hEC_51 7208 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7209 ecItem_52 hEC_52 7209 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7210 ecItem_53 hEC_53 7210 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7211 ecItem_54 hEC_54 7211 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7212 ecItem_55 hEC_55 7212 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7213 ecItem_56 hEC_56 7213 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7214 ecItem_57 hEC_57 7214 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7215 ecItem_58 hEC_58 7215 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7216 ecItem_59 hEC_59 7216 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7217 ecItem_60 hEC_60 7217 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7218 ecItem_61 hEC_61 7218 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7219 ecItem_62 hEC_62 7219 le_rfl (Nat.lt_succ_self _)
  | 13, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7220 ecItem_63 hEC_63 7220 le_rfl (Nat.lt_succ_self _)
  | 14, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7221 ecItem_64 hEC_64 7221 le_rfl (Nat.lt_succ_self _)
  | 15, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7222 ecItem_65 hEC_65 7222 le_rfl (Nat.lt_succ_self _)
  | 16, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7223 ecItem_66 hEC_66 7223 le_rfl (Nat.lt_succ_self _)
  | 17, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7224 ecItem_67 hEC_67 7224 le_rfl (Nat.lt_succ_self _)
  | 18, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7225 ecItem_68 hEC_68 7225 le_rfl (Nat.lt_succ_self _)
  | 19, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7226 ecItem_69 hEC_69 7226 le_rfl (Nat.lt_succ_self _)
  | 20, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7227 ecItem_70 hEC_70 7227 le_rfl (Nat.lt_succ_self _)
  | 21, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7228 ecItem_71 hEC_71 7228 le_rfl (Nat.lt_succ_self _)
  | 22, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7229 ecItem_72 hEC_72 7229 le_rfl (Nat.lt_succ_self _)
  | 23, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7230 ecItem_73 hEC_73 7230 le_rfl (Nat.lt_succ_self _)
  | 24, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7231 ecItem_74 hEC_74 7231 le_rfl (Nat.lt_succ_self _)
  | 25, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7232 ecItem_75 hEC_75 7232 le_rfl (Nat.lt_succ_self _)
  | 26, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7233 ecItem_76 hEC_76 7233 le_rfl (Nat.lt_succ_self _)
  | 27, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7234 ecItem_77 hEC_77 7234 le_rfl (Nat.lt_succ_self _)
  | 28, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7235 ecItem_78 hEC_78 7235 le_rfl (Nat.lt_succ_self _)
  | 29, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7236 ecItem_79 hEC_79 7236 le_rfl (Nat.lt_succ_self _)
  | 30, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7237 ecItem_80 hEC_80 7237 le_rfl (Nat.lt_succ_self _)
  | 31, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7238 ecItem_81 hEC_81 7238 le_rfl (Nat.lt_succ_self _)
  | 32, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7239 ecItem_82 hEC_82 7239 le_rfl (Nat.lt_succ_self _)
  | 33, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7240 ecItem_83 hEC_83 7240 le_rfl (Nat.lt_succ_self _)
  | 34, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7241 ecItem_84 hEC_84 7241 le_rfl (Nat.lt_succ_self _)
  | 35, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7242 ecItem_85 hEC_85 7242 le_rfl (Nat.lt_succ_self _)
  | 36, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7243 ecItem_86 hEC_86 7243 le_rfl (Nat.lt_succ_self _)
  | 37, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7244 ecItem_87 hEC_87 7244 le_rfl (Nat.lt_succ_self _)
  | 38, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7245 ecItem_88 hEC_88 7245 le_rfl (Nat.lt_succ_self _)
  | 39, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7246 ecItem_89 hEC_89 7246 le_rfl (Nat.lt_succ_self _)
  | 40, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7247 ecItem_90 hEC_90 7247 le_rfl (Nat.lt_succ_self _)
  | 41, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7248 ecItem_91 hEC_91 7248 le_rfl (Nat.lt_succ_self _)
  | 42, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7249 ecItem_92 hEC_92 7249 le_rfl (Nat.lt_succ_self _)
  | 43, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7250 ecItem_93 hEC_93 7250 le_rfl (Nat.lt_succ_self _)
  | 44, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7251 ecItem_94 hEC_94 7251 le_rfl (Nat.lt_succ_self _)
  | 45, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7252 ecItem_95 hEC_95 7252 le_rfl (Nat.lt_succ_self _)
  | 46, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7253 ecItem_96 hEC_96 7253 le_rfl (Nat.lt_succ_self _)
  | 47, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7254 ecItem_97 hEC_97 7254 le_rfl (Nat.lt_succ_self _)
  | 48, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7255 ecItem_98 hEC_98 7255 le_rfl (Nat.lt_succ_self _)
  | 49, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 7256 ecItem_99 hEC_99 7256 le_rfl (Nat.lt_succ_self _)
  | _ + 50, h => absurd h (by omega)

end Durer.Champions.Tet220MaxFeature

end
