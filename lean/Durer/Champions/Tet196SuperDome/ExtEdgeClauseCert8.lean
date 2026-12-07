module

public import Durer.Finite3DCapBridge.ExtEdgeClauseCertFast
public import Durer.Champions.Tet196SuperDome.EdgeRefAll
public import Durer.Champions.Tet196SuperDome.Clauses

public section

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

@[expose] def extItem_320 : List (Fin nEdges × ℕ × ExtEdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [⟨0, 6, none, some 0⟩, ⟨0, 16, none, some 0⟩, ⟨0, 17, none, some 0⟩, ⟨0, 18, none, some 0⟩, ⟨2, 6, none, some 1⟩, ⟨3, 16, some 3, some 4⟩, ⟨3, 19, some 2, some 0⟩, ⟨3, 20, some 5, some 0⟩, ⟨3, 22, some 4, some 0⟩], 30, 7, [⟨1, 25, 16, ⟨5459934555858635172667132448440630105, 5459934555858635172667132448440630230⟩⟩, ⟨1, 32, 22, ⟨1985203929890852311284652539072451012, 1985203929890852311284652539072451870⟩⟩, ⟨1, 31, 20, ⟨200426557449676974115037736380290371, 200426557449676974115037736380293767⟩⟩, ⟨1, 30, 6, ⟨631766714964818632733094793459705695, 631766714964818632733094793459708659⟩⟩], [⟨1, 28, 18, ⟨474215924874958611919437445582876734, 474215924874958611919437445582895391⟩⟩, ⟨2, 27, 16, ⟨38977255377484777394595667792248723, 38977255377484777394595667792445155⟩⟩, ⟨2, 22, 6, ⟨132564410806616906975582595755040211997, 132564410806616906975582595755040212066⟩⟩, ⟨2, 4, 2, ⟨212596424050430803502661287193464484850, 212596424050430803502661287193464484905⟩⟩, ⟨1, 7, 9, ⟨81427757840811801892699672223769479883, 81427757840811801892699672223769479978⟩⟩], false, true, false, none, (40510805259041799445490809152621797867), (253355244018164329091742337266295412746)⟩)]

private theorem hEXT_320 :
    checkExtEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12071 extItem_320 = true := by
  decide +kernel

@[expose] def extItem_321 : List (Fin nEdges × ℕ × ExtEdgeClauseCertFast 128 cap0) :=
  [(11, 1, ⟨3, 17, [], [4, 5], [3, 6, 9, 10, 11, 12, 13, 14, 15, 16, 18, 19, 20, 21, 22], [⟨0, 6, none, some 0⟩, ⟨0, 16, none, some 0⟩, ⟨0, 17, none, some 0⟩, ⟨2, 6, none, some 1⟩, ⟨3, 16, some 3, some 4⟩, ⟨3, 19, some 2, some 0⟩, ⟨3, 20, some 5, some 0⟩, ⟨3, 22, some 4, some 0⟩, ⟨16, 18, some 6, some 1⟩, ⟨17, 18, some 1, some 3⟩, ⟨18, 19, some 2, some 2⟩], 30, 7, [⟨1, 25, 16, ⟨5459934555858635172667132448440630105, 5459934555858635172667132448440630230⟩⟩, ⟨1, 32, 22, ⟨1985203929890852311284652539072451012, 1985203929890852311284652539072451870⟩⟩, ⟨1, 31, 20, ⟨200426557449676974115037736380290371, 200426557449676974115037736380293767⟩⟩, ⟨1, 30, 6, ⟨631766714964818632733094793459705695, 631766714964818632733094793459708659⟩⟩], [⟨1, 28, 18, ⟨474215924874958611919437445582876734, 474215924874958611919437445582895391⟩⟩, ⟨1, 29, 19, ⟨61944788631168113429593170241925, 61944788631168113429593189468536⟩⟩, ⟨2, 26, 16, ⟨5514014186693312178465193238347629242, 5514014186693312178465193238347629398⟩⟩, ⟨2, 27, 0, ⟨3977187690451622791565608967166323039, 3977187690451622791565608967167727226⟩⟩, ⟨1, 22, 6, ⟨132564410806616906975582595755040211997, 132564410806616906975582595755040212066⟩⟩, ⟨2, 4, 2, ⟨212596424050430803502661287193464484850, 212596424050430803502661287193464484905⟩⟩, ⟨1, 7, 9, ⟨81427757840811801892699672223769479883, 81427757840811801892699672223769479978⟩⟩], false, true, false, none, (40510805259041956403477671046578804823), (253355244018164259145332454685956463805)⟩)]

private theorem hEXT_321 :
    checkExtEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12072 extItem_321 = true := by
  decide +kernel

@[expose] def extItem_322 : List (Fin nEdges × ℕ × ExtEdgeClauseCertFast 128 cap0) :=
  [(103, 3, ⟨17, 3, [], [18, 19], [17], [⟨0, 3, none, some 0⟩, ⟨3, 4, some 14, some 1⟩], 0, 24, [⟨2, 1, 4, ⟨6399086469606000752632932439816330434, 6399086469606000752632932439816330461⟩⟩, ⟨2, 0, 5, ⟨9168699842831461173665508302970741624, 9168699842831461173665508302970741662⟩⟩], [], false, false, false, none, (340282366920938463459942287994125159900), (1714366143392023352)⟩)]

private theorem hEXT_322 :
    checkExtEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB 12073 extItem_322 = true := by
  decide +kernel

theorem hExtEdgeClauseChunk_8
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
    ∀ j, 12071 ≤ j → j < 12074 → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = 12071 + (j - 12071) := by omega
  have hlt : j - 12071 < 3 := by omega
  rw [hsub]
  exact match j - 12071, hlt with
  | 0, _ => checkExtEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12071 extItem_320 hEXT_320 12071 le_rfl (Nat.lt_succ_self _)
  | 1, _ => checkExtEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12072 extItem_321 hEXT_321 12072 le_rfl (Nat.lt_succ_self _)
  | 2, _ => checkExtEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual 12073 extItem_322 hEXT_322 12073 le_rfl (Nat.lt_succ_self _)
  | _ + 3, h => absurd h (by omega)

end Durer.Champions.Tet196SuperDome

end
