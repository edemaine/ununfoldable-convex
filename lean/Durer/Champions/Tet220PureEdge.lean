module

public import Durer.Defs

import Durer.Polytope
import Durer.Finite3DCapBridge
import Durer.Champions.Tet220PureEdge.PolytopeCert
import Durer.Champions.Tet220PureEdge.CapGeomCert
import Durer.Champions.Tet220PureEdge.Clauses
import Durer.Champions.Tet220PureEdge.StructCert0
import Durer.Champions.Tet220PureEdge.StructCert1
import Durer.Champions.Tet220PureEdge.StructCert2
import Durer.Champions.Tet220PureEdge.StructCert3
import Durer.Champions.Tet220PureEdge.StructCert4
import Durer.Champions.Tet220PureEdge.EdgeClauseCert0
import Durer.Champions.Tet220PureEdge.EdgeClauseCert1
import Durer.Champions.Tet220PureEdge.EdgeClauseCert2
import Durer.Champions.Tet220PureEdge.EdgeClauseCert3
import Durer.Champions.Tet220PureEdge.EdgeClauseCert4
import Durer.Champions.Tet220PureEdge.EdgeClauseCert5
import Durer.Champions.Tet220PureEdge.EdgeClauseCert6
import Durer.Champions.Tet220PureEdge.EdgeClauseCert7
import Durer.Champions.Tet220PureEdge.EdgeClauseCert8
import Durer.Champions.Tet220PureEdge.EdgeClauseCert9
import Durer.Champions.Tet220PureEdge.EdgeClauseCert10
import Durer.Champions.Tet220PureEdge.EdgeClauseCert11
import Durer.Champions.Tet220PureEdge.EdgeClauseCert12
import Durer.Champions.Tet220PureEdge.EdgeClauseCert13
import Durer.Champions.Tet220PureEdge.EdgeClauseCert14
import Durer.Champions.Tet220PureEdge.EdgeClauseCert15
import Durer.Champions.Tet220PureEdge.EdgeClauseCert16
import Durer.Champions.Tet220PureEdge.EdgeClauseCert17
import Durer.Champions.Tet220PureEdge.EdgeClauseCert18
import Durer.Champions.Tet220PureEdge.EdgeClauseCert19
import Durer.Champions.Tet220PureEdge.EdgeClauseCert20
import Durer.Champions.Tet220PureEdge.EdgeClauseCert21
import Durer.Champions.Tet220PureEdge.EdgeClauseCert22
import Durer.Champions.Tet220PureEdge.Replay0
import Durer.Champions.Tet220PureEdge.Replay1
import Durer.Champions.Tet220PureEdge.Replay2
import Durer.Champions.Tet220PureEdge.Replay3
import Durer.Champions.Tet220PureEdge.Replay4
import Durer.Champions.Tet220PureEdge.Replay5
import Durer.Champions.Tet220PureEdge.Replay6
import Durer.Champions.Tet220PureEdge.Replay7
import Durer.Champions.Tet220PureEdge.Replay8
import Durer.Champions.Tet220PureEdge.Replay9
import Durer.Champions.Tet220PureEdge.Replay10
import Durer.Champions.Tet220PureEdge.Replay11
import Durer.Champions.Tet220PureEdge.Replay12
import Durer.Champions.Tet220PureEdge.Replay13
import Durer.Champions.Tet220PureEdge.Replay14
import Durer.Champions.Tet220PureEdge.Replay15
import Durer.Champions.Tet220PureEdge.Replay16
import Durer.Champions.Tet220PureEdge.Replay17
import Durer.Champions.Tet220PureEdge.Replay18
import Durer.Champions.Tet220PureEdge.Replay19
import Durer.Champions.Tet220PureEdge.Replay20
import Durer.Champions.Tet220PureEdge.Replay21
import Durer.Champions.Tet220PureEdge.Replay22
import Durer.Champions.Tet220PureEdge.Replay23
import Durer.Champions.Tet220PureEdge.Replay24
import Durer.Champions.Tet220PureEdge.Replay25
import Durer.Champions.Tet220PureEdge.Replay26
import Durer.Champions.Tet220PureEdge.Replay27
import Durer.Champions.Tet220PureEdge.Replay28
import Durer.Champions.Tet220PureEdge.Replay29
import Durer.Champions.Tet220PureEdge.Replay30
import Durer.Champions.Tet220PureEdge.Replay31
import Durer.Champions.Tet220PureEdge.Replay32
import Durer.Champions.Tet220PureEdge.Replay33
import Durer.Champions.Tet220PureEdge.Replay34
import Durer.Champions.Tet220PureEdge.Replay35
import Durer.Champions.Tet220PureEdge.Replay36
import Durer.Champions.Tet220PureEdge.Replay37
import Durer.Champions.Tet220PureEdge.Replay38
import Durer.Champions.Tet220PureEdge.Replay39
import Durer.Champions.Tet220PureEdge.Replay40
import Durer.Champions.Tet220PureEdge.Replay41
import Durer.Champions.Tet220PureEdge.Replay42
import Durer.Champions.Tet220PureEdge.Replay43
import Durer.Champions.Tet220PureEdge.Replay44
import Durer.Champions.Tet220PureEdge.Replay45
import Durer.Champions.Tet220PureEdge.Replay46
import Durer.Champions.Tet220PureEdge.Replay47
import Durer.Champions.Tet220PureEdge.Replay48
import Durer.Champions.Tet220PureEdge.Replay49
import Durer.Champions.Tet220PureEdge.Replay50
import Durer.Champions.Tet220PureEdge.Replay51
import Durer.Champions.Tet220PureEdge.Replay52
import Durer.Champions.Tet220PureEdge.Replay53
import Durer.Champions.Tet220PureEdge.Replay54
import Durer.Champions.Tet220PureEdge.Replay55
import Durer.Champions.Tet220PureEdge.Replay56

public section

/-!
# End-to-End Formalized Counterexample to Dürer's Conjecture (`Tet220PureEdge`)

Formalizes `polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json`:
- **220 vertices, 654 edges, 436 triangular faces, minimum vertex degree 4**
- **Rational polytope** (exact dyadic coordinates with denominator `2^38`)
- **No squeeze** (`s = 1`, `Z_max / D = 1/20.0`, `Vol = 1.30×` regular tetrahedron)
- **4-cap `V_4 ⊂ A_4` regular tetrahedron symmetry**, each cap a 57-vertex / 109-face dome
- **100% pure-edge overlap certificate** (`P = 128`, `m = 24`): `11479` structural clauses,
  `1113` certified edge clauses (across `253` distinct edges),
  `36259` RUP-only derived LRAT clauses (`644034` hints).
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.**
-/

namespace Durer.Champions.Tet220PureEdge

open Durer Durer.Cert Durer.Finite3DCapBridge

private theorem hCap0_noNet : ∀ ψ, ¬ IsNet (cap0.faceFinsets pts0) ψ := by
  refine cap_no_isNet_of_lrat cap0 fan0 maxDeg pts0 hCapGeomSound.hpts_inj hCapGeomSound.hface_inj
    (capSharedEdgesInt_sound cap0 hsharedEdgesInt)
    clauseDB nOrig nTotal (by decide) ?_ ?_ hEmptyClause
  · intro φ par Tstar hdev hno hrim hTconn hhinged hcompl hdual j hj
    have hj_lt : j < 12592 := hj
    by_cases hs0 : j < 2600
    · exact hStructChunk_0 hrim j (by omega) hs0
    by_cases hs1 : j < 5200
    · exact hStructChunk_1 hrim j (by omega) hs1
    by_cases hs2 : j < 7800
    · exact hStructChunk_2 hrim j (by omega) hs2
    by_cases hs3 : j < 10400
    · exact hStructChunk_3 hrim j (by omega) hs3
    by_cases hs4 : j < 11479
    · exact hStructChunk_4 hrim j (by omega) hs4
    by_cases he0 : j < 11529
    · exact hEdgeClauseChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he0
    by_cases he1 : j < 11579
    · exact hEdgeClauseChunk_1 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he1
    by_cases he2 : j < 11629
    · exact hEdgeClauseChunk_2 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he2
    by_cases he3 : j < 11679
    · exact hEdgeClauseChunk_3 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he3
    by_cases he4 : j < 11729
    · exact hEdgeClauseChunk_4 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he4
    by_cases he5 : j < 11779
    · exact hEdgeClauseChunk_5 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he5
    by_cases he6 : j < 11829
    · exact hEdgeClauseChunk_6 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he6
    by_cases he7 : j < 11879
    · exact hEdgeClauseChunk_7 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he7
    by_cases he8 : j < 11929
    · exact hEdgeClauseChunk_8 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he8
    by_cases he9 : j < 11979
    · exact hEdgeClauseChunk_9 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he9
    by_cases he10 : j < 12029
    · exact hEdgeClauseChunk_10 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he10
    by_cases he11 : j < 12079
    · exact hEdgeClauseChunk_11 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he11
    by_cases he12 : j < 12129
    · exact hEdgeClauseChunk_12 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he12
    by_cases he13 : j < 12179
    · exact hEdgeClauseChunk_13 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he13
    by_cases he14 : j < 12229
    · exact hEdgeClauseChunk_14 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he14
    by_cases he15 : j < 12279
    · exact hEdgeClauseChunk_15 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he15
    by_cases he16 : j < 12329
    · exact hEdgeClauseChunk_16 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he16
    by_cases he17 : j < 12379
    · exact hEdgeClauseChunk_17 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he17
    by_cases he18 : j < 12429
    · exact hEdgeClauseChunk_18 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he18
    by_cases he19 : j < 12479
    · exact hEdgeClauseChunk_19 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he19
    by_cases he20 : j < 12529
    · exact hEdgeClauseChunk_20 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he20
    by_cases he21 : j < 12579
    · exact hEdgeClauseChunk_21 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he21
    by_cases he22 : j < 12592
    · exact hEdgeClauseChunk_22 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he22
    omega
  · intro ν h0
    exact upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (h0) (hReplay_0 ν)) (hReplay_1 ν)) (hReplay_2 ν)) (hReplay_3 ν)) (hReplay_4 ν)) (hReplay_5 ν)) (hReplay_6 ν)) (hReplay_7 ν)) (hReplay_8 ν)) (hReplay_9 ν)) (hReplay_10 ν)) (hReplay_11 ν)) (hReplay_12 ν)) (hReplay_13 ν)) (hReplay_14 ν)) (hReplay_15 ν)) (hReplay_16 ν)) (hReplay_17 ν)) (hReplay_18 ν)) (hReplay_19 ν)) (hReplay_20 ν)) (hReplay_21 ν)) (hReplay_22 ν)) (hReplay_23 ν)) (hReplay_24 ν)) (hReplay_25 ν)) (hReplay_26 ν)) (hReplay_27 ν)) (hReplay_28 ν)) (hReplay_29 ν)) (hReplay_30 ν)) (hReplay_31 ν)) (hReplay_32 ν)) (hReplay_33 ν)) (hReplay_34 ν)) (hReplay_35 ν)) (hReplay_36 ν)) (hReplay_37 ν)) (hReplay_38 ν)) (hReplay_39 ν)) (hReplay_40 ν)) (hReplay_41 ν)) (hReplay_42 ν)) (hReplay_43 ν)) (hReplay_44 ν)) (hReplay_45 ν)) (hReplay_46 ν)) (hReplay_47 ν)) (hReplay_48 ν)) (hReplay_49 ν)) (hReplay_50 ν)) (hReplay_51 ν)) (hReplay_52 ν)) (hReplay_53 ν)) (hReplay_54 ν)) (hReplay_55 ν)) (hReplay_56 ν)

/-- **End-to-End Formalized Counterexample to Dürer's Conjecture (`220v / 436f`, pure-edge, `s = 1`):**
There exists a 220-vertex, 436-face, minimum-degree-4 rational triangulated convex polyhedron
with no non-overlapping connected edge unfolding. -/
theorem tet220_pureEdge_counterexample :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 436 ∧
      MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) := by
  refine ⟨mesh.vertSet, ?_, mesh.isRationalPolytope_vertSet,
    mesh.isTriangulatedPolytope_of_checks hstruct hconv, ?_,
    mesh.minVertexDegreeGE_of_check 4 hstruct hconv hminDeg4, ?_⟩
  · have hdist : mesh.checkVertsDistinct = true := by decide +kernel
    have hlen : mesh.verts.length = 220 := by decide +kernel
    rw [mesh.vertSet_card_of_distinct hdist, hlen]
  · have hfc := mesh.faces_card_of_checks hstruct hconv
    have hlen : mesh.tris.length = 436 := by decide +kernel
    rw [hfc, hlen]
  · exact regtet_hasNoNet_of_cap0 mesh cap0 vmaps dualTree hstruct hconv hdualTree h4cap hCap0_noNet

/-- **Disproof of Dürer's Conjecture** via `tet220_pureEdge_counterexample`. -/
theorem not_durerConjecture_by_tet220 : ¬ DurerConjecture := by
  intro hDurer
  obtain ⟨S, _, _, hpoly, _, _, hnoNet⟩ := tet220_pureEdge_counterexample
  obtain ⟨φ, hnet⟩ := hDurer S hpoly
  exact hnoNet.2 φ hnet

end Durer.Champions.Tet220PureEdge

end
