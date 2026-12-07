module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220PureEdge.EdgeRefAll
public import Durer.Champions.Tet220PureEdge.Clauses

public section

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_1100 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(70, 7, ⟨7, 36, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 37, 38, 39, 40], false, true, false, some ⟨[4, 25, 26, 27, 28, 33, 34, 35], [(4, 110830226458252247102552772356079616), (25, 6493356640273825387204003043035054080), (26, 5439379958170262097627548941098680320), (27, 5783014647859346389996199954777899008), (28, 5797171879989659038943245628191277056), (33, 5737372474156943548573239715584540672), (34, 4861936209939282885160174947573694464), (35, 5360859834494065466842351657199599616)]⟩, .direct (145799360186235484647108668463221795814) (109751030229862698352287202029293426253)⟩)]

private theorem hEC_1100 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12579 ecItem_1100 = true := by
  decide +kernel

@[expose] def ecItem_1101 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(69, 6, ⟨7, 35, [4], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 36, 37, 38, 39, 40], false, true, false, none, .direct (112941882298131729630220176943130710032) (22023609820235055460716334853092049807)⟩)]

private theorem hEC_1101 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12580 ecItem_1101 = true := by
  decide +kernel

@[expose] def ecItem_1102 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(67, 9, ⟨7, 33, [35], [4, 25], [7, 26, 27, 28, 29, 30, 31, 32, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (65474955283375973309833243316852878) (0)⟩)]

private theorem hEC_1102 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12581 ecItem_1102 = true := by
  decide +kernel

@[expose] def ecItem_1103 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(59, 7, ⟨6, 19, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24], false, true, false, none, .direct (112941882298131729630220176943130710032) (22023609820235055460716334853092049807)⟩)]

private theorem hEC_1103 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12582 ecItem_1103 = true := by
  decide +kernel

@[expose] def ecItem_1104 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(65, 4, ⟨7, 27, [34], [4], [7, 25, 26, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40], false, true, false, none, .direct (1343035195646400910908867124486863291) (0)⟩)]

private theorem hEC_1104 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12583 ecItem_1104 = true := by
  decide +kernel

@[expose] def ecItem_1105 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(79, 6, ⟨8, 51, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56], false, true, false, none, .direct (112941882298131729630220176943130710032) (22023609820235055460716334853092049807)⟩)]

private theorem hEC_1105 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12584 ecItem_1105 = true := by
  decide +kernel

@[expose] def ecItem_1106 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(40, 13, ⟨5, 42, [47], [3, 4, 41], [5, 8, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56], false, true, false, some ⟨[8, 43, 45, 47, 48, 49, 50, 51, 53, 55, 56], [(8, 6356983806437683169537987000139776), (43, 113555237684906877865217476565925888), (45, 115483320975738421240105314849652736), (47, 179619759947721936596550851846209536), (48, 164771922920514625958668442148012032), (49, 213320522864112598627671000932679680), (50, 283118568098993441084987705693044736), (51, 172258886437063683393561130583457792), (53, 179044573994267210747487595924553728), (55, 281987288294997845843681496254119936), (56, 272215718734131609494740494677180416)]⟩, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1106 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12585 ecItem_1106 = true := by
  decide +kernel

@[expose] def ecItem_1107 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(80, 7, ⟨8, 52, [5], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 53, 54, 55, 56], false, true, false, some ⟨[5, 41, 42, 43, 44, 49, 50, 51], [(5, 110830226458252247102552772356079616), (41, 6493356640273825387204003043035054080), (42, 5439379958170262097627548941098680320), (43, 5783014647859346389996199954777899008), (44, 5797171879989659038943245628191277056), (49, 5737372474156943548573239715584540672), (50, 4861936209939282885160174947573694464), (51, 5360859834494065466842351657199599616)]⟩, .direct (145799360186235484647108668463221795814) (109751030229862698352287202029293426253)⟩)]

private theorem hEC_1107 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12586 ecItem_1107 = true := by
  decide +kernel

@[expose] def ecItem_1108 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 5, ⟨3, 21, [6], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 22, 23, 24], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1108 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12587 ecItem_1108 = true := by
  decide +kernel

@[expose] def ecItem_1109 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(31, 8, ⟨4, 37, [7], [3, 5], [4, 7, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 38, 39, 40], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1109 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12588 ecItem_1109 = true := by
  decide +kernel

@[expose] def ecItem_1110 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(48, 8, ⟨5, 53, [8], [3, 4], [5, 8, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 54, 55, 56], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_1110 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12589 ecItem_1110 = true := by
  decide +kernel

@[expose] def ecItem_1111 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 9, ⟨3, 13, [16], [4, 5, 6, 11, 14, 17, 18, 19], [3, 9, 10, 12, 15, 16, 20, 21, 22, 23, 24], false, true, false, some ⟨[9, 10, 15, 16, 21, 23, 24], [(9, 2871110080572340963137854139006976), (10, 14639947966434790400565179343437824), (15, 11065584943039894080998045061742592), (16, 11121536782815264530724632664211456), (21, 20409284992629863170165681768366080), (23, 29480786311299925645083163848867840), (24, 28444292733989851069438694267027456)]⟩, .base⟩)]

private theorem hEC_1111 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12590 ecItem_1111 = true := by
  decide +kernel

@[expose] def ecItem_1112 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(60, 8, ⟨6, 20, [3], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 24], false, true, false, some ⟨[3, 9, 10, 11, 12, 17, 18, 19], [(3, 110830226458252247102552772356079616), (9, 6493356640273825387204003043035054080), (10, 5439379958170262097627548941098680320), (11, 5783014647859346389996199954777899008), (12, 5797171879989659038943245628191277056), (17, 5737372474156943548573239715584540672), (18, 4861936209939282885160174947573694464), (19, 5360859834494065466842351657199599616)]⟩, .direct (145799360186235484647108668463221795814) (109751030229862698352287202029293426253)⟩)]

private theorem hEC_1112 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12591 ecItem_1112 = true := by
  decide +kernel

theorem hEdgeClauseChunk_22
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
    ∀ j, 12579 ≤ j → j < 12592 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12579 + (j - 12579) := by omega
  have hlt : j - 12579 < 13 := by omega
  rw [hsub]
  exact match j - 12579, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12579 ecItem_1100 hEC_1100 12579 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12580 ecItem_1101 hEC_1101 12580 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12581 ecItem_1102 hEC_1102 12581 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12582 ecItem_1103 hEC_1103 12582 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12583 ecItem_1104 hEC_1104 12583 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12584 ecItem_1105 hEC_1105 12584 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12585 ecItem_1106 hEC_1106 12585 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12586 ecItem_1107 hEC_1107 12586 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12587 ecItem_1108 hEC_1108 12587 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12588 ecItem_1109 hEC_1109 12588 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12589 ecItem_1110 hEC_1110 12589 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12590 ecItem_1111 hEC_1111 12590 le_rfl (Nat.lt_succ_self _)
  | 12, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12591 ecItem_1112 hEC_1112 12591 le_rfl (Nat.lt_succ_self _)
  | _ + 13, h => absurd h (by omega)

end Durer.Champions.Tet220PureEdge

end
