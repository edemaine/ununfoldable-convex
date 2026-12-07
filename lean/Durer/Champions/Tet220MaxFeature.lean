module

public import Durer.Defs
public import Durer.FeatureSize

import Durer.Polytope
import Durer.Finite3DCapBridge
import Durer.Champions.Tet220MaxFeature.PolytopeCert
import Durer.Champions.Tet220MaxFeature.CapGeomCert
import Durer.Champions.Tet220MaxFeature.Clauses
import Durer.Champions.Tet220MaxFeature.StructCert0
import Durer.Champions.Tet220MaxFeature.StructCert1
import Durer.Champions.Tet220MaxFeature.StructCert2
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert0
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert1
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert2
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert3
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert4
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert5
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert6
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert7
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert8
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert9
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert10
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert11
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert12
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert13
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert14
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert15
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert16
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert17
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert18
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert19
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert20
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert21
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert22
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert23
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert24
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert25
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert26
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert27
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert28
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert29
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert30
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert31
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert32
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert33
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert34
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert35
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert36
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert37
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert38
import Durer.Champions.Tet220MaxFeature.EdgeClauseCert39
import Durer.Champions.Tet220MaxFeature.Replay0
import Durer.Champions.Tet220MaxFeature.Replay1
import Durer.Champions.Tet220MaxFeature.Replay2
import Durer.Champions.Tet220MaxFeature.Replay3
import Durer.Champions.Tet220MaxFeature.Replay4
import Durer.Champions.Tet220MaxFeature.Replay5
import Durer.Champions.Tet220MaxFeature.Replay6
import Durer.Champions.Tet220MaxFeature.Replay7
import Durer.Champions.Tet220MaxFeature.Replay8
import Durer.Champions.Tet220MaxFeature.Replay9
import Durer.Champions.Tet220MaxFeature.Replay10
import Durer.Champions.Tet220MaxFeature.Replay11
import Durer.Champions.Tet220MaxFeature.Replay12
import Durer.Champions.Tet220MaxFeature.Replay13
import Durer.Champions.Tet220MaxFeature.Replay14
import Durer.Champions.Tet220MaxFeature.Replay15
import Durer.Champions.Tet220MaxFeature.Replay16
import Durer.Champions.Tet220MaxFeature.Replay17
import Durer.Champions.Tet220MaxFeature.Replay18
import Durer.Champions.Tet220MaxFeature.Replay19
import Durer.Champions.Tet220MaxFeature.Replay20
import Durer.Champions.Tet220MaxFeature.Replay21
import Durer.Champions.Tet220MaxFeature.Replay22
import Durer.Champions.Tet220MaxFeature.Replay23
import Durer.Champions.Tet220MaxFeature.Replay24

public section

/-!
# End-to-End Formalized Counterexample to Dürer's Conjecture (`Tet220MaxFeature`)

Formalizes `polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json`:
- **220 vertices, 654 edges, 436 triangular faces, minimum vertex degree 4**
- **Rational polytope** (exact dyadic coordinates with denominator `2^34`)
- **No squeeze** (`s = 1`, `Z_max / D = 1/25.0`, `Vol = 1.21×`, `f_min / D = 1/1466.7 > 1/1467`, `d_min / D = 1/229.3 > 1/230` regular tetrahedron)
- **4-cap `V_4 ⊂ A_4` regular tetrahedron symmetry**, each cap a 57-vertex / 109-face dome
- **100% pure-edge overlap certificate** (`P = 128`, `m = 24`): `7157` structural clauses,
  `1995` certified edge clauses (across `219` distinct edges),
  `21542` RUP-only derived LRAT clauses (`277206` hints).
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.**
-/

namespace Durer.Champions.Tet220MaxFeature

open Durer Durer.Cert Durer.Finite3DCapBridge

private theorem hCap0_noNet : ∀ ψ, ¬ IsNet (cap0.faceFinsets pts0) ψ := by
  refine cap_no_isNet_of_lrat cap0 fan0 maxDeg pts0 hCapGeomSound.hpts_inj hCapGeomSound.hface_inj
    (capSharedEdgesInt_sound cap0 hsharedEdgesInt)
    clauseDB nOrig nTotal (by decide) ?_ ?_ hEmptyClause
  · intro φ par Tstar hdev hno hrim hTconn hhinged hcompl hdual j hj
    have hj_lt : j < 9152 := hj
    by_cases hs0 : j < 2600
    · exact hStructChunk_0 hrim j (by omega) hs0
    by_cases hs1 : j < 5200
    · exact hStructChunk_1 hrim j (by omega) hs1
    by_cases hs2 : j < 7157
    · exact hStructChunk_2 hrim j (by omega) hs2
    by_cases he0 : j < 7207
    · exact hEdgeClauseChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he0
    by_cases he1 : j < 7257
    · exact hEdgeClauseChunk_1 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he1
    by_cases he2 : j < 7307
    · exact hEdgeClauseChunk_2 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he2
    by_cases he3 : j < 7357
    · exact hEdgeClauseChunk_3 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he3
    by_cases he4 : j < 7407
    · exact hEdgeClauseChunk_4 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he4
    by_cases he5 : j < 7457
    · exact hEdgeClauseChunk_5 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he5
    by_cases he6 : j < 7507
    · exact hEdgeClauseChunk_6 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he6
    by_cases he7 : j < 7557
    · exact hEdgeClauseChunk_7 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he7
    by_cases he8 : j < 7607
    · exact hEdgeClauseChunk_8 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he8
    by_cases he9 : j < 7657
    · exact hEdgeClauseChunk_9 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he9
    by_cases he10 : j < 7707
    · exact hEdgeClauseChunk_10 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he10
    by_cases he11 : j < 7757
    · exact hEdgeClauseChunk_11 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he11
    by_cases he12 : j < 7807
    · exact hEdgeClauseChunk_12 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he12
    by_cases he13 : j < 7857
    · exact hEdgeClauseChunk_13 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he13
    by_cases he14 : j < 7907
    · exact hEdgeClauseChunk_14 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he14
    by_cases he15 : j < 7957
    · exact hEdgeClauseChunk_15 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he15
    by_cases he16 : j < 8007
    · exact hEdgeClauseChunk_16 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he16
    by_cases he17 : j < 8057
    · exact hEdgeClauseChunk_17 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he17
    by_cases he18 : j < 8107
    · exact hEdgeClauseChunk_18 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he18
    by_cases he19 : j < 8157
    · exact hEdgeClauseChunk_19 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he19
    by_cases he20 : j < 8207
    · exact hEdgeClauseChunk_20 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he20
    by_cases he21 : j < 8257
    · exact hEdgeClauseChunk_21 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he21
    by_cases he22 : j < 8307
    · exact hEdgeClauseChunk_22 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he22
    by_cases he23 : j < 8357
    · exact hEdgeClauseChunk_23 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he23
    by_cases he24 : j < 8407
    · exact hEdgeClauseChunk_24 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he24
    by_cases he25 : j < 8457
    · exact hEdgeClauseChunk_25 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he25
    by_cases he26 : j < 8507
    · exact hEdgeClauseChunk_26 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he26
    by_cases he27 : j < 8557
    · exact hEdgeClauseChunk_27 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he27
    by_cases he28 : j < 8607
    · exact hEdgeClauseChunk_28 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he28
    by_cases he29 : j < 8657
    · exact hEdgeClauseChunk_29 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he29
    by_cases he30 : j < 8707
    · exact hEdgeClauseChunk_30 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he30
    by_cases he31 : j < 8757
    · exact hEdgeClauseChunk_31 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he31
    by_cases he32 : j < 8807
    · exact hEdgeClauseChunk_32 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he32
    by_cases he33 : j < 8857
    · exact hEdgeClauseChunk_33 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he33
    by_cases he34 : j < 8907
    · exact hEdgeClauseChunk_34 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he34
    by_cases he35 : j < 8957
    · exact hEdgeClauseChunk_35 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he35
    by_cases he36 : j < 9007
    · exact hEdgeClauseChunk_36 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he36
    by_cases he37 : j < 9057
    · exact hEdgeClauseChunk_37 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he37
    by_cases he38 : j < 9107
    · exact hEdgeClauseChunk_38 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he38
    by_cases he39 : j < 9152
    · exact hEdgeClauseChunk_39 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he39
    omega
  · intro ν h0
    exact upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (upTo_trans (h0) (hReplay_0 ν)) (hReplay_1 ν)) (hReplay_2 ν)) (hReplay_3 ν)) (hReplay_4 ν)) (hReplay_5 ν)) (hReplay_6 ν)) (hReplay_7 ν)) (hReplay_8 ν)) (hReplay_9 ν)) (hReplay_10 ν)) (hReplay_11 ν)) (hReplay_12 ν)) (hReplay_13 ν)) (hReplay_14 ν)) (hReplay_15 ν)) (hReplay_16 ν)) (hReplay_17 ν)) (hReplay_18 ν)) (hReplay_19 ν)) (hReplay_20 ν)) (hReplay_21 ν)) (hReplay_22 ν)) (hReplay_23 ν)) (hReplay_24 ν)

/-- **End-to-End Formalized Counterexample to Dürer's Conjecture (`220v / 436f`, pure-edge, `s = 1`):**
There exists a 220-vertex, 436-face, minimum-degree-4 rational triangulated convex polyhedron
with no non-overlapping connected edge unfolding. -/
theorem tet220_maxFeature_counterexample :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 436 ∧
      MinVertexDegreeGE S 4 ∧
      MinFeatureSizeGE S (1 / 1467) ∧
      MinEdgeRatioGE S (1 / 230) ∧
      HasNoNet (faces S) := by
  refine ⟨mesh.vertSet, ?_, mesh.isRationalPolytope_vertSet,
    mesh.isTriangulatedPolytope_of_checks hstruct hconv, ?_,
    mesh.minVertexDegreeGE_of_check 4 hstruct hconv hminDeg4,
    mesh.minFeatureSizeGE_of_checks (ρ_num := 1) (ρ_den := 1467) (by decide) (by norm_num) (by decide)
      hfeatThr.1 hfeatThr.2 hstruct hconv hDiamSq hfeat,
    mesh.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 230) (by decide) (by norm_num) (by decide)
      hEdgeRatio,
    ?_⟩
  · have hdist : mesh.checkVertsDistinct = true := by decide +kernel
    have hlen : mesh.verts.length = 220 := by decide +kernel
    rw [mesh.vertSet_card_of_distinct hdist, hlen]
  · have hfc := mesh.faces_card_of_checks hstruct hconv
    have hlen : mesh.tris.length = 436 := by decide +kernel
    rw [hfc, hlen]
  · exact regtet_hasNoNet_of_cap0 mesh cap0 vmaps dualTree hstruct hconv hdualTree h4cap hCap0_noNet

/-- **Disproof of Dürer's Conjecture** via `tet220_maxFeature_counterexample`. -/
theorem not_durerConjecture_by_tet220_maxFeature : ¬ DurerConjecture := by
  intro hDurer
  obtain ⟨S, _, _, hpoly, _, _, _, _, hnoNet⟩ := tet220_maxFeature_counterexample
  obtain ⟨φ, hnet⟩ := hDurer S hpoly
  exact hnoNet.2 φ hnet

end Durer.Champions.Tet220MaxFeature

end
