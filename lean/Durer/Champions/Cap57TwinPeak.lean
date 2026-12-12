module

public import Durer.Defs
public import Durer.FeatureSize
public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.NoNet
public import Durer.Champions.Cap57TwinPeak.MaxFeature12Rim.PolytopeCert
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.NoNet
public import Durer.Champions.Cap57TwinPeak.FlatRim3Rim.PolytopeCert

public section

/-!
# Flagship Champions: 57-Vertex TwinPeak7 Maximum Feature-Size Caps (`Cap57TwinPeak`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalizations of BOTH Round 15
`TwinPeak7` 57-vertex feature-size record caps (pure Mode A exact-ℚ pure-RUP LRAT refutations):
1. **`cap57_twinPeak_12rim`** (`57v / 100f` 12-rim cap on a strictly convex rational `58v / 112f`
   triangulated pyramid with `MinFeatureSizeGE S (1 / 71)` and `MinEdgeRatioGE S (1 / 47)` —
   all-time 2D feature-size and 2D vertex-separation records).
2. **`cap57_twinPeak_flatRim_3rim`** (`57v / 109f` 3-rim flat-rim cap on a strictly convex
   rational `58v / 112f` triangulated pyramid with `IsCap S e₃ 0`, `MinFeatureSizeGE S (1 / 123)`,
   and `MinEdgeRatioGE S (1 / 86)`), proving BOTH `¬ Durer.FlatCapSqueeze` AND
   `¬ Durer.FlatCapUniform`!
-/

namespace Durer.Champions.Cap57TwinPeak

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

/-- **Flagship 12-Rim TwinPeak7 Maximum Feature-Size & Spread 57v Cap (`f_min / D > 1 / 71`,
`d_min / D > 1 / 47`):**
Constructs an explicit `58v / 112f` rational strictly convex triangulated pyramid with
`MinFeatureSizeGE S (1 / 71)` and `MinEdgeRatioGE S (1 / 47)` whose embedded `57v / 100f` top
cap admits no net for all sufficiently small vertical squeezes `0 < s ≤ s₀`. -/
theorem cap57_twinPeak_12rim :
    ∃ (S : Finset E3) (F_cap : ℝ → Finset (Finset E3)),
      S.card = 58 ∧ Durer.IsRationalPolytope S ∧ Durer.IsTriangulatedPolytope S ∧
      (Durer.faces S).card = 112 ∧
      Durer.MinFeatureSizeGE S (1 / 71) ∧ Durer.MinEdgeRatioGE S (1 / 47) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Durer.IsTriangulatedPolytope (Durer.squeezed S e₃ s) ∧
        F_cap s ⊆ Durer.faces (Durer.squeezed S e₃ s) ∧
        (F_cap s).card = 100 ∧
        Durer.HasNoNet (F_cap s) := by
  classical
  let M := MaxFeature12Rim.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks MaxFeature12Rim.hPyrStruct MaxFeature12Rim.hPyrConv
  have hdist : M.checkVertsDistinct = true := by
    have hs := MaxFeature12Rim.hPyrStruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.2
  have hcard : M.vertSet.card = 58 := by
    rw [M.vertSet_card_of_distinct hdist]; decide
  have hfaces_card : (faces M.vertSet).card = 112 := by
    rw [M.faces_card_of_checks MaxFeature12Rim.hPyrStruct MaxFeature12Rim.hPyrConv]; decide
  have hfeat : MinFeatureSizeGE M.vertSet (1 / 71) :=
    M.minFeatureSizeGE_of_checks (ρ_num := 1) (ρ_den := 71) (by decide) (by norm_num) (by decide)
      MaxFeature12Rim.hPyrFeatThr.1 MaxFeature12Rim.hPyrFeatThr.2 MaxFeature12Rim.hPyrStruct MaxFeature12Rim.hPyrConv MaxFeature12Rim.hPyrDiamSq
      MaxFeature12Rim.hPyrFeat
  have hratio : MinEdgeRatioGE M.vertSet (1 / 47) :=
    M.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 47) (by decide) (by norm_num) (by decide)
      MaxFeature12Rim.hPyrEdgeRatio
  have hmatch := checkIntMeshCapMatch_vertical M MaxFeature12Rim.capC MaxFeature12Rim.capVmap
    MaxFeature12Rim.capPR MaxFeature12Rim.capZR
    (hden := MaxFeature12Rim.hDen) (hdist := MaxFeature12Rim.hDist) (hpos := MaxFeature12Rim.hPos)
    (hfdist := MaxFeature12Rim.hFDist) (hshared := MaxFeature12Rim.hShared) (hopp := MaxFeature12Rim.hOpp)
    MaxFeature12Rim.hPyrCapMatch
  obtain ⟨s₀, hs₀, hno⟩ := MaxFeature12Rim.hCap_noNet
  refine ⟨M.vertSet, fun s => MaxFeature12Rim.capAC.capFaceFinsets CapFrame.vertical s,
    hcard, M.isRationalPolytope_vertSet, hpoly, hfaces_card, hfeat, hratio, s₀, hs₀,
    fun s hs0 hs => ?_⟩
  refine ⟨isTriangulatedPolytope_squeezed he3 hs0.ne' hpoly,
    capFaceFinsets_subset_faces_squeezed M MaxFeature12Rim.capAC MaxFeature12Rim.capVmap
      MaxFeature12Rim.hPyrStruct MaxFeature12Rim.hPyrConv hmatch MaxFeature12Rim.hPyrCapSub hs0,
    ?_, hno s hs0 hs⟩
  unfold AsymptoticCap.capFaceFinsets CapComplex.faceFinsets
  rw [Finset.card_image_of_injective _ (MaxFeature12Rim.capAC.faceFinset_inj CapFrame.vertical s),
    Finset.card_univ, Fintype.card_fin]
  decide

/-- **Flagship 3-Rim Flat-Rim TwinPeak7 Maximum Feature-Size 57v Cap (`IsCap S e₃ 0`,
`f_min / D > 1 / 123`, `d_min / D > 1 / 86`):**
Constructs an explicit `58v / 112f` rational strictly convex triangulated pyramid satisfying
`IsCap S e₃ 0`, `(capFaces S e₃ 0).card = 109`, `MinFeatureSizeGE S (1 / 123)`, and
`MinEdgeRatioGE S (1 / 86)`, whose vertical squeezes remain strictly convex caps with `HasNoNet`
for all `0 < s ≤ s₀`. -/
theorem cap57_twinPeak_flatRim_3rim :
    ∃ S : Finset E3,
      S.card = 58 ∧ Durer.IsRationalPolytope S ∧ Durer.IsTriangulatedPolytope S ∧
      (Durer.faces S).card = 112 ∧ Durer.IsCap S e₃ 0 ∧
      (Durer.capFaces S e₃ 0).card = 109 ∧
      Durer.MinFeatureSizeGE S (1 / 123) ∧ Durer.MinEdgeRatioGE S (1 / 86) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Durer.IsTriangulatedPolytope (Durer.squeezed S e₃ s) ∧
        Durer.IsCap (Durer.squeezed S e₃ s) e₃ (s * 0) ∧
        Durer.HasNoNet (Durer.capFaces (Durer.squeezed S e₃ s) e₃ (s * 0)) := by
  classical
  let M := FlatRim3Rim.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv
  have hdist : M.checkVertsDistinct = true := by
    have hs := FlatRim3Rim.hPyrStruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.2
  have hcard : M.vertSet.card = 58 := by
    rw [M.vertSet_card_of_distinct hdist]; decide
  have hfaces_card : (faces M.vertSet).card = 112 := by
    rw [M.faces_card_of_checks FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv]; decide
  have hiscap0 : IsCap M.vertSet e₃ 0 := by
    have h := M.isCap_e3_of_check 0 FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv FlatRim3Rim.hPyrIsCapZ
    simpa using h
  have hfeat : MinFeatureSizeGE M.vertSet (1 / 123) :=
    M.minFeatureSizeGE_of_checks (ρ_num := 1) (ρ_den := 123) (by decide) (by norm_num) (by decide)
      FlatRim3Rim.hPyrFeatThr.1 FlatRim3Rim.hPyrFeatThr.2 FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv FlatRim3Rim.hPyrDiamSq FlatRim3Rim.hPyrFeat
  have hratio : MinEdgeRatioGE M.vertSet (1 / 86) :=
    M.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 86) (by decide) (by norm_num) (by decide)
      FlatRim3Rim.hPyrEdgeRatio
  have hmatch := checkIntMeshCapMatch_vertical M FlatRim3Rim.capC FlatRim3Rim.capVmap
    FlatRim3Rim.capPR FlatRim3Rim.capZR
    (hden := FlatRim3Rim.hDen) (hdist := FlatRim3Rim.hDist) (hpos := FlatRim3Rim.hPos)
    (hfdist := FlatRim3Rim.hFDist) (hshared := FlatRim3Rim.hShared) (hopp := FlatRim3Rim.hOpp)
    FlatRim3Rim.hPyrCapMatch
  have hcap_eq_ac : ∀ s : ℝ, 0 < s →
      capFaces (squeezed M.vertSet e₃ s) e₃ (s * 0) =
        FlatRim3Rim.capAC.capFaceFinsets CapFrame.vertical s := by
    intro s hs
    have h := capFaceFinsets_eq_capFaces_squeezed M 0 FlatRim3Rim.capAC FlatRim3Rim.capVmap
      FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv hmatch FlatRim3Rim.hPyrCapTrisEq hs
    simpa using h
  have hcap_card : (capFaces M.vertSet e₃ 0).card = 109 := by
    have h1 := hcap_eq_ac 1 one_pos
    have hsq1 : squeezed M.vertSet e₃ 1 = M.vertSet := by
      ext p; simp only [squeezed, Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩; simpa [squeeze] using hq
      · intro hp; exact ⟨p, hp, by simp [squeeze]⟩
    rw [hsq1, one_mul] at h1
    rw [h1]
    unfold AsymptoticCap.capFaceFinsets CapComplex.faceFinsets
    rw [Finset.card_image_of_injective _ (FlatRim3Rim.capAC.faceFinset_inj CapFrame.vertical 1),
      Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨s₀, hs₀, hno⟩ := FlatRim3Rim.hCap_noNet
  refine ⟨M.vertSet, hcard, M.isRationalPolytope_vertSet, hpoly, hfaces_card, hiscap0, hcap_card,
    hfeat, hratio, s₀, hs₀, fun s hs0 hs => ?_⟩
  refine ⟨isTriangulatedPolytope_squeezed he3 hs0.ne' hpoly,
    isCap_squeezed he3 hs0 hiscap0, ?_⟩
  rw [hcap_eq_ac s hs0]
  exact hno s hs0 hs

/-- **Refutation of the Flat Cap Squeeze Conjecture (`¬ Durer.FlatCapSqueeze`)**
via the 57v 3-rim flat-rim TwinPeak7 maximum feature-size cap (`f_min / D > 1 / 123`). -/
theorem not_flatCapSqueeze_by_cap57_twinPeak : ¬ Durer.FlatCapSqueeze := by
  obtain ⟨S, _, _, hpoly, _, hiscap, _, _, _, s₀, hs₀, hsq⟩ := cap57_twinPeak_flatRim_3rim
  exact not_flatCapSqueeze_of_cap hpoly (by simp [e₃]) hiscap
    ⟨s₀, hs₀, fun s hs0 hs => (hsq s hs0 hs).2.2⟩

/-- **Refutation of the Flat Cap Uniform Conjecture (`¬ Durer.FlatCapUniform`)**
via the 57v 3-rim flat-rim TwinPeak7 maximum feature-size cap (`f_min / D > 1 / 123`). -/
theorem not_flatCapUniform_by_cap57_twinPeak : ¬ Durer.FlatCapUniform := by
  let M := FlatRim3Rim.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv
  have hiscap0 : IsCap M.vertSet e₃ 0 := by
    have h := M.isCap_e3_of_check 0 FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv FlatRim3Rim.hPyrIsCapZ
    simpa using h
  have hup0 : ∀ T ∈ capFaces M.vertSet e₃ 0, ∃ (ν : E3) (b : ℝ),
      0 < inner ℝ ν e₃ ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧
      (∀ p ∈ M.vertSet, p ∉ T → inner ℝ ν p < b) := by
    have h := capUpward_of_intMesh M 0 FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv
      FlatRim3Rim.hPyrCapUp
    simpa using h
  have hmatch := checkIntMeshCapMatch_vertical M FlatRim3Rim.capC FlatRim3Rim.capVmap
    FlatRim3Rim.capPR FlatRim3Rim.capZR
    (hden := FlatRim3Rim.hDen) (hdist := FlatRim3Rim.hDist) (hpos := FlatRim3Rim.hPos)
    (hfdist := FlatRim3Rim.hFDist) (hshared := FlatRim3Rim.hShared) (hopp := FlatRim3Rim.hOpp)
    FlatRim3Rim.hPyrCapMatch
  obtain ⟨s₀, hs₀, hno⟩ := FlatRim3Rim.hCap_noNet
  apply not_flatCapUniform_of_squeezed_cap (S := M.vertSet) (n := e₃) (c := 0) he3
    (fun s hs => isTriangulatedPolytope_squeezed he3 hs.ne' hpoly)
    (fun s hs => isCap_squeezed he3 hs hiscap0)
    (fun s hs => capFaces_squeezed he3 hs M.vertSet 0)
    hup0
  refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
  have h := capFaceFinsets_eq_capFaces_squeezed M 0 FlatRim3Rim.capAC FlatRim3Rim.capVmap
    FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv hmatch FlatRim3Rim.hPyrCapTrisEq hs0
  have h0 : s * (((0 : ℤ) : ℝ) / (M.scale : ℝ)) = s * 0 := by simp
  rw [h0] at h
  rw [h]
  exact hno s hs0 hs

end Durer.Champions.Cap57TwinPeak

end
