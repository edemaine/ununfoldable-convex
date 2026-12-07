module

public import Durer.Defs

import Durer.Polytope
import Durer.Finite3DCapBridge
import Durer.Champions.Tet196SuperDome.PolytopeCert
import Durer.Champions.Tet196SuperDome.CapGeomCert
import Durer.Champions.Tet196SuperDome.Clauses
import Durer.Champions.Tet196SuperDome.StructCert0
import Durer.Champions.Tet196SuperDome.StructCert1
import Durer.Champions.Tet196SuperDome.StructCert2
import Durer.Champions.Tet196SuperDome.StructCert3
import Durer.Champions.Tet196SuperDome.StructCert4
import Durer.Champions.Tet196SuperDome.EdgeClauseCert0
import Durer.Champions.Tet196SuperDome.EdgeClauseCert1
import Durer.Champions.Tet196SuperDome.EdgeClauseCert2
import Durer.Champions.Tet196SuperDome.EdgeClauseCert3
import Durer.Champions.Tet196SuperDome.EdgeClauseCert4
import Durer.Champions.Tet196SuperDome.EdgeClauseCert5
import Durer.Champions.Tet196SuperDome.EdgeClauseCert6
import Durer.Champions.Tet196SuperDome.EdgeClauseCert7
import Durer.Champions.Tet196SuperDome.EdgeClauseCert8
import Durer.Champions.Tet196SuperDome.EdgeClauseCert9
import Durer.Champions.Tet196SuperDome.EdgeClauseCert10
import Durer.Champions.Tet196SuperDome.EdgeClauseCert11
import Durer.Champions.Tet196SuperDome.EdgeClauseCert12
import Durer.Champions.Tet196SuperDome.EdgeClauseCert13
import Durer.Champions.Tet196SuperDome.EdgeClauseCert14
import Durer.Champions.Tet196SuperDome.EdgeClauseCert15
import Durer.Champions.Tet196SuperDome.EdgeClauseCert16
import Durer.Champions.Tet196SuperDome.EdgeClauseCert17
import Durer.Champions.Tet196SuperDome.EdgeClauseExactCert0
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert0
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert1
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert2
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert3
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert4
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert5
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert6
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert7
import Durer.Champions.Tet196SuperDome.ExtEdgeClauseCert8
import Durer.Champions.Tet196SuperDome.Replay0
import Durer.Champions.Tet196SuperDome.Replay1
import Durer.Champions.Tet196SuperDome.Replay2
import Durer.Champions.Tet196SuperDome.Replay3
import Durer.Champions.Tet196SuperDome.Replay4
import Durer.Champions.Tet196SuperDome.Replay5
import Durer.Champions.Tet196SuperDome.Replay6
import Durer.Champions.Tet196SuperDome.Replay7
import Durer.Champions.Tet196SuperDome.Replay8
import Durer.Champions.Tet196SuperDome.Replay9
import Durer.Champions.Tet196SuperDome.Replay10
import Durer.Champions.Tet196SuperDome.Replay11
import Durer.Champions.Tet196SuperDome.Replay12
import Durer.Champions.Tet196SuperDome.Replay13
import Durer.Champions.Tet196SuperDome.Replay14
import Durer.Champions.Tet196SuperDome.Replay15
import Durer.Champions.Tet196SuperDome.Replay16
import Durer.Champions.Tet196SuperDome.Replay17
import Durer.Champions.Tet196SuperDome.Replay18
import Durer.Champions.Tet196SuperDome.Replay19
import Durer.Champions.Tet196SuperDome.Replay20
import Durer.Champions.Tet196SuperDome.Replay21
import Durer.Champions.Tet196SuperDome.Replay22
import Durer.Champions.Tet196SuperDome.Replay23
import Durer.Champions.Tet196SuperDome.Replay24
import Durer.Champions.Tet196SuperDome.Replay25
import Durer.Champions.Tet196SuperDome.Replay26
import Durer.Champions.Tet196SuperDome.Replay27
import Durer.Champions.Tet196SuperDome.Replay28
import Durer.Champions.Tet196SuperDome.Replay29
import Durer.Champions.Tet196SuperDome.Replay30
import Durer.Champions.Tet196SuperDome.Replay31
import Durer.Champions.Tet196SuperDome.Replay32
import Durer.Champions.Tet196SuperDome.Replay33
import Durer.Champions.Tet196SuperDome.Replay34
import Durer.Champions.Tet196SuperDome.Replay35
import Durer.Champions.Tet196SuperDome.Replay36
import Durer.Champions.Tet196SuperDome.Replay37
import Durer.Champions.Tet196SuperDome.Replay38
import Durer.Champions.Tet196SuperDome.Replay39
import Durer.Champions.Tet196SuperDome.Replay40
import Durer.Champions.Tet196SuperDome.Replay41
import Durer.Champions.Tet196SuperDome.Replay42
import Durer.Champions.Tet196SuperDome.Replay43
import Durer.Champions.Tet196SuperDome.Replay44
import Durer.Champions.Tet196SuperDome.Replay45
import Durer.Champions.Tet196SuperDome.Replay46

public section

/-!
# End-to-End Formalized Counterexample to Dürer's Conjecture (`Tet196SuperDome`)

Formalizes `polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`:
- **196 vertices, 582 edges, 388 triangular faces, minimum vertex degree 4**
- **Macroscopic sub-200v Super-Dome**: `s = 1` literal coordinates, `Z_max / D = 0.23600 = 1/4.237`,
  `Vol = 2.1742×` regular tetrahedron, `Θ_cap = 41.02°`
- **4-cap `V_4 ⊂ A_4` regular tetrahedron symmetry**, each cap a 51-vertex / 97-face dome (`0` fans)
- **Pure-kernel `Ival 128` (`m = 24`) + 100% pure-RUP LRAT proof**:
  `10883` structural clauses, `862` fast edge + `6` exact edge
  + `323` extended-edge (`ext_edge`) clauses across `220` distinct edges,
  `44658` RUP-only derived LRAT clauses (`518040` hints).
- **Pure-kernel proof** (standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace Durer.Champions.Tet196SuperDome

open Durer Durer.Cert Durer.Finite3DCapBridge

private theorem hCap0_noNet : ∀ ψ, ¬ IsNet (cap0.faceFinsets pts0) ψ := by
  refine cap_no_isNet_of_lrat cap0 fan0 maxDeg pts0 hCapGeomSound.hpts_inj hCapGeomSound.hface_inj
    (capSharedEdgesInt_sound cap0 hsharedEdgesInt)
    clauseDB nOrig nTotal (by decide) ?_ ?_ hEmptyClause
  · intro φ par Tstar hdev hno hrim hTconn hhinged hcompl hdual j hj
    have hj_lt : j < 12074 := hj
    by_cases hs0 : j < 2600
    · exact hStructChunk_0 hrim j (by omega) hs0
    by_cases hs1 : j < 5200
    · exact hStructChunk_1 hrim j (by omega) hs1
    by_cases hs2 : j < 7800
    · exact hStructChunk_2 hrim j (by omega) hs2
    by_cases hs3 : j < 10400
    · exact hStructChunk_3 hrim j (by omega) hs3
    by_cases hs4 : j < 10883
    · exact hStructChunk_4 hrim j (by omega) hs4
    by_cases he0 : j < 10933
    · exact hEdgeClauseChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he0
    by_cases he1 : j < 10983
    · exact hEdgeClauseChunk_1 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he1
    by_cases he2 : j < 11033
    · exact hEdgeClauseChunk_2 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he2
    by_cases he3 : j < 11083
    · exact hEdgeClauseChunk_3 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he3
    by_cases he4 : j < 11133
    · exact hEdgeClauseChunk_4 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he4
    by_cases he5 : j < 11183
    · exact hEdgeClauseChunk_5 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he5
    by_cases he6 : j < 11233
    · exact hEdgeClauseChunk_6 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he6
    by_cases he7 : j < 11283
    · exact hEdgeClauseChunk_7 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he7
    by_cases he8 : j < 11333
    · exact hEdgeClauseChunk_8 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he8
    by_cases he9 : j < 11383
    · exact hEdgeClauseChunk_9 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he9
    by_cases he10 : j < 11433
    · exact hEdgeClauseChunk_10 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he10
    by_cases he11 : j < 11483
    · exact hEdgeClauseChunk_11 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he11
    by_cases he12 : j < 11533
    · exact hEdgeClauseChunk_12 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he12
    by_cases he13 : j < 11583
    · exact hEdgeClauseChunk_13 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he13
    by_cases he14 : j < 11633
    · exact hEdgeClauseChunk_14 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he14
    by_cases he15 : j < 11683
    · exact hEdgeClauseChunk_15 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he15
    by_cases he16 : j < 11733
    · exact hEdgeClauseChunk_16 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he16
    by_cases he17 : j < 11745
    · exact hEdgeClauseChunk_17 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he17
    by_cases hex0 : j < 11751
    · exact hEdgeClauseExactChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hex0
    by_cases hxt0 : j < 11791
    · exact hExtEdgeClauseChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt0
    by_cases hxt1 : j < 11831
    · exact hExtEdgeClauseChunk_1 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt1
    by_cases hxt2 : j < 11871
    · exact hExtEdgeClauseChunk_2 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt2
    by_cases hxt3 : j < 11911
    · exact hExtEdgeClauseChunk_3 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt3
    by_cases hxt4 : j < 11951
    · exact hExtEdgeClauseChunk_4 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt4
    by_cases hxt5 : j < 11991
    · exact hExtEdgeClauseChunk_5 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt5
    by_cases hxt6 : j < 12031
    · exact hExtEdgeClauseChunk_6 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt6
    by_cases hxt7 : j < 12071
    · exact hExtEdgeClauseChunk_7 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt7
    by_cases hxt8 : j < 12074
    · exact hExtEdgeClauseChunk_8 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt8
    omega
  · intro ν h0
    exact upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (h0) (hReplay_0 ν)) (hReplay_1 ν)) (hReplay_2 ν)) (hReplay_3 ν)) (hReplay_4 ν)) (hReplay_5 ν)) (hReplay_6 ν)) (hReplay_7 ν)) (hReplay_8 ν)) (hReplay_9 ν)) (hReplay_10 ν)) (hReplay_11 ν)) (hReplay_12 ν)) (hReplay_13 ν)) (hReplay_14 ν)) (hReplay_15 ν)) (hReplay_16 ν)) (hReplay_17 ν)) (hReplay_18 ν)) (hReplay_19 ν)) (hReplay_20 ν)) (hReplay_21 ν)) (hReplay_22 ν)) (hReplay_23 ν)) (hReplay_24 ν)) (hReplay_25 ν)) (hReplay_26 ν)) (hReplay_27 ν)) (hReplay_28 ν)) (hReplay_29 ν)) (hReplay_30 ν)) (hReplay_31 ν)) (hReplay_32 ν)) (hReplay_33 ν)) (hReplay_34 ν)) (hReplay_35 ν)) (hReplay_36 ν)) (hReplay_37 ν)) (hReplay_38 ν)) (hReplay_39 ν)) (hReplay_40 ν)) (hReplay_41 ν)) (hReplay_42 ν)) (hReplay_43 ν)) (hReplay_44 ν)) (hReplay_45 ν)) (hReplay_46 ν)

/-- **End-to-End Formalized Sub-200v Macroscopic Super-Dome Counterexample to Dürer's Conjecture (`196v / 388f`, `s = 1`):**
There exists a 196-vertex, 388-face, minimum-degree-4 rational triangulated convex polyhedron
with no non-overlapping connected edge unfolding. -/
theorem tet196_superDome_counterexample :
    ∃ S : Finset E3, S.card = 196 ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 388 ∧
      MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) := by
  refine ⟨mesh.vertSet, ?_, mesh.isRationalPolytope_vertSet,
    mesh.isTriangulatedPolytope_of_checks hstruct hconv, ?_,
    mesh.minVertexDegreeGE_of_check 4 hstruct hconv hminDeg4, ?_⟩
  · have hdist : mesh.checkVertsDistinct = true := by decide +kernel
    have hlen : mesh.verts.length = 196 := by decide +kernel
    rw [mesh.vertSet_card_of_distinct hdist, hlen]
  · have hfc := mesh.faces_card_of_checks hstruct hconv
    have hlen : mesh.tris.length = 388 := by decide +kernel
    rw [hfc, hlen]
  · exact regtet_hasNoNet_of_cap0 mesh cap0 vmaps dualTree hstruct hconv hdualTree h4cap hCap0_noNet

/-- **Disproof of Dürer's Conjecture** via `tet196_superDome_counterexample`. -/
theorem not_durerConjecture_by_tet196 : ¬ DurerConjecture := by
  intro hDurer
  obtain ⟨S, _, _, hpoly, _, _, hnoNet⟩ := tet196_superDome_counterexample
  obtain ⟨φ, hnet⟩ := hDurer S hpoly
  exact hnoNet.2 φ hnet

end Durer.Champions.Tet196SuperDome

end
