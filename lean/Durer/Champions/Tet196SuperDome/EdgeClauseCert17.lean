module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def ecItem_850 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(7, 10, ⟨3, 12, [15], [4, 5, 6, 10], [3, 9, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .adapt (170141183460469231731687303715884105728)⟩)]

private theorem hEC_850 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11733 ecItem_850 = true := by
  decide +kernel

@[expose] def ecItem_851 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(9, 8, ⟨3, 15, [12], [4, 5, 6, 9], [3, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_851 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11734 ecItem_851 = true := by
  decide +kernel

@[expose] def ecItem_852 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [15], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_852 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11735 ecItem_852 = true := by
  decide +kernel

@[expose] def ecItem_853 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(10, 3, ⟨3, 16, [19], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 17, 19, 20, 22], [(9, 141817395965418280134377472), (10, 255874550587928593920163840), (12, 248441065731899063409836032), (13, 602634156701975502387150848), (15, 599223862729871219077677056), (17, 1168071496237445018005012480), (19, 1163808897357921895902609408), (20, 442618904376862650541277184), (22, 444106020269283684156178432)]⟩, .base⟩)]

private theorem hEC_853 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11736 ecItem_853 = true := by
  decide +kernel

@[expose] def ecItem_854 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(8, 7, ⟨3, 13, [15], [4, 5, 6], [3, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 20, 21, 22], false, true, false, none, .base⟩)]

private theorem hEC_854 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11737 ecItem_854 = true := by
  decide +kernel

@[expose] def ecItem_855 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [19], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 19, 22], [(9, 512521022818138268008185856), (10, 675525369985820693759000576), (12, 670197740038849596043034624), (13, 1244391487559362020124917760), (15, 1242729854710316781927399424), (16, 1092125266910144061262266368), (17, 1192488598164393828707991552), (19, 1187761161318800232919597056), (22, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_855 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11738 ecItem_855 = true := by
  decide +kernel

@[expose] def ecItem_856 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(13, 5, ⟨3, 20, [22], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 17, 19, 22], [(9, 512521022818138268008185856), (10, 675525369985820693759000576), (12, 670197740038849596043034624), (13, 1244391487559362020124917760), (15, 1242729854710316781927399424), (16, 1092125266910144061262266368), (17, 1192488598164393828707991552), (19, 1187761161318800232919597056), (22, 1392064502829879914565468160)]⟩, .base⟩)]

private theorem hEC_856 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11739 ecItem_856 = true := by
  decide +kernel

@[expose] def ecItem_857 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [17], [4, 5, 6, 16], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, none, .base⟩)]

private theorem hEC_857 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11740 ecItem_857 = true := by
  decide +kernel

@[expose] def ecItem_858 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [19], [4, 5, 6, 16], [3, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, some ⟨[9, 10, 12, 13, 15, 17, 19, 20], [(9, 142409166073863977717202944), (10, 255883452936515979063590912), (12, 248333294153132520048164864), (13, 605056537581540254150557696), (15, 601735845548184024779849728), (17, 1171666365128876909175767040), (19, 1167430077680366910867243008), (20, 443734874392038415443951616)]⟩, .base⟩)]

private theorem hEC_858 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11741 ecItem_858 = true := by
  decide +kernel

@[expose] def ecItem_859 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(14, 4, ⟨3, 22, [20], [4, 5, 16], [3, 6, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21], false, true, false, some ⟨[6, 9, 10, 12, 13, 15, 17, 19, 20], [(6, 1716713280969510100240695296), (9, 4852800883813577647539726810349568), (10, 4785606202003134770988000028393472), (12, 4748704692801332250838687824216064), (13, 2906813991459083973603875694313472), (15, 2916697761384482293020366961901568), (17, 7445636478684037791792269459718144), (19, 7434571991456535362115317343977472), (20, 3573076893308390342580131013328896)]⟩, .base⟩)]

private theorem hEC_859 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11742 ecItem_859 = true := by
  decide +kernel

@[expose] def ecItem_860 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [22], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 19, 20, 22], [(9, 405240091118998576154279936), (10, 563647526928777878834249728), (12, 559175095317997038434516992), (13, 1126103733374539199930171392), (15, 1129868065731259622674661376), (16, 854886690526374833353129984), (19, 922442082754960401245405184), (20, 872090344294645590113910784), (22, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_860 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11743 ecItem_860 = true := by
  decide +kernel

@[expose] def ecItem_861 : List (Fin nEdges × ℕ × EdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [19], [4, 5, 6], [3, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], false, true, false, some ⟨[9, 10, 12, 13, 15, 16, 19, 20, 22], [(9, 405240091118998576154279936), (10, 563647526928777878834249728), (12, 559175095317997038434516992), (13, 1126103733374539199930171392), (15, 1129868065731259622674661376), (16, 854886690526374833353129984), (19, 922442082754960401245405184), (20, 872090344294645590113910784), (22, 873215050775719477757607936)]⟩, .base⟩)]

private theorem hEC_861 :
    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 11744 ecItem_861 = true := by
  decide +kernel

theorem hEdgeClauseChunk_17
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
    ∀ j, 11733 ≤ j → j < 11745 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 11733 + (j - 11733) := by omega
  have hlt : j - 11733 < 12 := by omega
  rw [hsub]
  exact match j - 11733, hlt with
  | 0, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11733 ecItem_850 hEC_850 11733 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11734 ecItem_851 hEC_851 11734 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11735 ecItem_852 hEC_852 11735 le_rfl (Nat.lt_succ_self _)
  | 3, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11736 ecItem_853 hEC_853 11736 le_rfl (Nat.lt_succ_self _)
  | 4, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11737 ecItem_854 hEC_854 11737 le_rfl (Nat.lt_succ_self _)
  | 5, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11738 ecItem_855 hEC_855 11738 le_rfl (Nat.lt_succ_self _)
  | 6, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11739 ecItem_856 hEC_856 11739 le_rfl (Nat.lt_succ_self _)
  | 7, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11740 ecItem_857 hEC_857 11740 le_rfl (Nat.lt_succ_self _)
  | 8, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11741 ecItem_858 hEC_858 11741 le_rfl (Nat.lt_succ_self _)
  | 9, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11742 ecItem_859 hEC_859 11742 le_rfl (Nat.lt_succ_self _)
  | 10, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11743 ecItem_860 hEC_860 11743 le_rfl (Nat.lt_succ_self _)
  | 11, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 11744 ecItem_861 hEC_861 11744 le_rfl (Nat.lt_succ_self _)
  | _ + 12, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
