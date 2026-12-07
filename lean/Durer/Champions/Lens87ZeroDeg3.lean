module

public import Durer.Defs
public import Durer.AsymptoticCapBridge.LensBridge
public import Durer.Champions.Lens87ZeroDeg3.Top.NoNet
public import Durer.Champions.Lens87ZeroDeg3.Bot.EmbedCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.AB.CaseCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.BC.CaseCert
public import Durer.Champions.Lens87ZeroDeg3.Bot.CA.CaseCert
public import Durer.Champions.Lens87ZeroDeg3.PolytopeCert

public section

/-!
# All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (`Lens87ZeroDeg3`)

Machine-verified, pure-kernel Lean 4 formalization of the **87-vertex,
170-face, zero-degree-3** (`MinVertexDegreeGE S 4`) strictly convex rational 2-cap lens
counterexample to Dürer's conjecture and the Strong Flat Dürer Conjecture.

- Top cap `C_+` (`28v / 51f`): 1-piece pure-RUP LRAT (`238,842` hints).
- Bottom cap `C_-` (`62v / 119f`): 2-level DAG pure-RUP LRAT using two disjoint embedded
  `28v / 51f` sub-caps `K1` (`205,678` hints) and `K2` (`168,898` hints):
  - `C-_1p`: `0` hints (refuted directly from `K1` + `K2` via `bot_hasNoNet_1p_of_two_disjoint_subcaps`).
  - `C-_AB`: `205,120` hints, `C-_BC`: `186,173` hints, `C-_CA`: `140,304` hints.
  - Total across all 5 cases: `1,145,015` hints (8.43x smaller than the flat 9.65M-hint LRAT).
-/

namespace Durer.Champions.Lens87ZeroDeg3

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

private theorem hLens_squeezed_no_isNet :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ φ, ¬ IsNet (faces (squeezed lensMesh.vertSet e₃ s)) φ := by
  refine lens_squeezed_no_isNet lensMesh Top.capAC Bot.capAC rimFaceTop rimFaceBot
    hTriTop hTriBot vmapTop vmapBot hLensStruct hLensConv hLensPart2
    (checkIntMeshCapMatch_vertical lensMesh Top.capC vmapTop Top.capPR Top.capZR
      (hden := Top.hDen) (hdist := Top.hDist) (hpos := Top.hPos)
      (hfdist := Top.hFDist) (hshared := Top.hShared) (hopp := Top.hOpp) hMatchTop)
    (checkIntMeshCapMatch_verticalNeg lensMesh Bot.capC vmapBot Bot.capPR Bot.capZR
      (hden := Bot.hDen) (hdist := Bot.hDist) (hpos := Bot.hPos)
      (hfdist := Bot.hFDist) (hshared := Bot.hShared) (hopp := Bot.hOpp) hMatchBot)
    Top.hCap_noNet Bot.hBot_noNet_1p Bot.AB.hCaseNoNet Bot.BC.hCaseNoNet Bot.CA.hCaseNoNet

/-- **All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (87v / 170f, min_deg ≥ 4):**
Exists an 87-vertex, 170-face strictly convex rational triangulated polyhedron with minimum
vertex degree `≥ 4` admitting no edge-unfolding net. -/
theorem lens87_zerodeg3_counterexample :
    ∃ S : Finset E3, S.card = 87 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 170 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.HasNoNet (Durer.faces S) := by
  obtain ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩ :=
    lens_rational_counterexample_of_squeezed lensMesh lensDualTree 4
      hLensStruct hLensConv hLensMinDeg4 hLensDualTree hLens_squeezed_no_isNet
  exact ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 87v/170f zero-degree-3 2-cap lens. -/
theorem not_durerConjecture_by_lens87 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hPoly, _, _, hNo⟩ := lens87_zerodeg3_counterexample
  obtain ⟨φ, hφ⟩ := h S hPoly
  exact hNo.2 φ hφ

/-- **Refutation of the Strong Flat Dürer Conjecture (`¬ Durer.StrongFlatDurer`)**
via the 87v/170f zero-degree-3 2-cap lens squeezed along `e₃`. -/
theorem not_strongFlatDurer_by_lens87 : ¬ Durer.StrongFlatDurer :=
  not_strongFlatDurer_of_lens lensMesh hLensStruct hLensConv hLens_squeezed_no_isNet

end Durer.Champions.Lens87ZeroDeg3

end
