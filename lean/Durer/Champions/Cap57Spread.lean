module

public import Durer.Defs
public import Durer.AsymptoticCapBridge
public import Durer.Champions.Cap57Spread.UltraSpread.NoNet
public import Durer.Champions.Cap57Spread.UltraSpread.PolytopeCert
public import Durer.Champions.Cap57Spread.Equil3Rim.NoNet
public import Durer.Champions.Cap57Spread.Equil3Rim.PolytopeCert

public section

/-!
# Flagship Champions: 57-Vertex Ultra-Spread Non-Unfoldable Caps (`Cap57Spread`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalizations of TWO flagship
57-vertex ultra-spread caps (using exact-ℚ Mode A pure-RUP LRAT refutations):
1. **`cap57_ultraSpread_6rim`** (`57v / 106f` 6-rim cap embedded on a strictly convex rational
   `58v / 112f` triangulated pyramid with `MinEdgeRatioGE S (1 / 61)`).
2. **`cap57_equilFlatRim_3rim`** (`57v / 109f` 3-rim equilateral flat-rim cap on a strictly convex
   rational `58v / 112f` triangulated pyramid with `IsCap S e₃ 0` and `MinEdgeRatioGE S (1 / 102)`),
   proving BOTH **`¬ Durer.FlatCapSqueeze`** AND **`¬ Durer.FlatCapUniform`**!
-/

namespace Durer.Champions.Cap57Spread

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

/-- **Flagship 6-Rim Ultra-Spread 57v Cap (`d_min / D > 1 / 61`):**
Constructs an explicit `58v / 112f` rational strictly convex triangulated pyramid with
`MinEdgeRatioGE S (1 / 61)` whose embedded `57v / 106f` top cap admits no net for all
sufficiently small vertical squeezes `0 < s ≤ s₀`. -/
theorem cap57_ultraSpread_6rim :
    ∃ (S : Finset E3) (F_cap : ℝ → Finset (Finset E3)),
      S.card = 58 ∧ Durer.IsRationalPolytope S ∧ Durer.IsTriangulatedPolytope S ∧
      (Durer.faces S).card = 112 ∧ Durer.MinEdgeRatioGE S (1 / 61) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Durer.IsTriangulatedPolytope (Durer.squeezed S e₃ s) ∧
        F_cap s ⊆ Durer.faces (Durer.squeezed S e₃ s) ∧
        (F_cap s).card = 106 ∧
        Durer.HasNoNet (F_cap s) := by
  classical
  let M := UltraSpread.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks UltraSpread.hPyrStruct UltraSpread.hPyrConv
  have hdist : M.checkVertsDistinct = true := by
    have hs := UltraSpread.hPyrStruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.2
  have hcard : M.vertSet.card = 58 := by
    rw [M.vertSet_card_of_distinct hdist]; decide
  have hfaces_card : (faces M.vertSet).card = 112 := by
    rw [M.faces_card_of_checks UltraSpread.hPyrStruct UltraSpread.hPyrConv]; decide
  have hratio : MinEdgeRatioGE M.vertSet (1 / 61) :=
    M.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 61) (by decide) (by norm_num) (by decide)
      UltraSpread.hPyrEdgeRatio
  have hmatch := checkIntMeshCapMatch_vertical M UltraSpread.capC UltraSpread.capVmap
    UltraSpread.capPR UltraSpread.capZR
    (hden := UltraSpread.hDen) (hdist := UltraSpread.hDist) (hpos := UltraSpread.hPos)
    (hfdist := UltraSpread.hFDist) (hshared := UltraSpread.hShared) (hopp := UltraSpread.hOpp)
    UltraSpread.hPyrCapMatch
  obtain ⟨s₀, hs₀, hno⟩ := UltraSpread.hCap_noNet
  refine ⟨M.vertSet, fun s => UltraSpread.capAC.capFaceFinsets CapFrame.vertical s,
    hcard, M.isRationalPolytope_vertSet, hpoly, hfaces_card, hratio, s₀, hs₀, fun s hs0 hs => ?_⟩
  refine ⟨isTriangulatedPolytope_squeezed he3 hs0.ne' hpoly,
    capFaceFinsets_subset_faces_squeezed M UltraSpread.capAC UltraSpread.capVmap
      UltraSpread.hPyrStruct UltraSpread.hPyrConv hmatch UltraSpread.hPyrCapSub hs0,
    ?_, hno s hs0 hs⟩
  unfold AsymptoticCap.capFaceFinsets CapComplex.faceFinsets
  rw [Finset.card_image_of_injective _ (UltraSpread.capAC.faceFinset_inj CapFrame.vertical s),
    Finset.card_univ, Fintype.card_fin]
  decide

/-- **Flagship 3-Rim Equilateral Flat-Rim Ultra-Spread 57v Cap (`IsCap S e₃ 0`, `d_min / D > 1 / 102`):**
Constructs an explicit `58v / 112f` rational strictly convex triangulated pyramid satisfying
`IsCap S e₃ 0`, `(capFaces S e₃ 0).card = 109`, and `MinEdgeRatioGE S (1 / 102)`, whose vertical
squeezes remain strictly convex caps with `HasNoNet` for all `0 < s ≤ s₀`. -/
theorem cap57_equilFlatRim_3rim :
    ∃ S : Finset E3,
      S.card = 58 ∧ Durer.IsRationalPolytope S ∧ Durer.IsTriangulatedPolytope S ∧
      (Durer.faces S).card = 112 ∧ Durer.IsCap S e₃ 0 ∧
      (Durer.capFaces S e₃ 0).card = 109 ∧ Durer.MinEdgeRatioGE S (1 / 102) ∧
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Durer.IsTriangulatedPolytope (Durer.squeezed S e₃ s) ∧
        Durer.IsCap (Durer.squeezed S e₃ s) e₃ (s * 0) ∧
        Durer.HasNoNet (Durer.capFaces (Durer.squeezed S e₃ s) e₃ (s * 0)) := by
  classical
  let M := Equil3Rim.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks Equil3Rim.hPyrStruct Equil3Rim.hPyrConv
  have hdist : M.checkVertsDistinct = true := by
    have hs := Equil3Rim.hPyrStruct
    simp only [IntMesh.checkStructure, Bool.and_eq_true] at hs
    exact hs.1.1.1.1.1.2
  have hcard : M.vertSet.card = 58 := by
    rw [M.vertSet_card_of_distinct hdist]; decide
  have hfaces_card : (faces M.vertSet).card = 112 := by
    rw [M.faces_card_of_checks Equil3Rim.hPyrStruct Equil3Rim.hPyrConv]; decide
  have hiscap0 : IsCap M.vertSet e₃ 0 := by
    have h := M.isCap_e3_of_check 0 Equil3Rim.hPyrStruct Equil3Rim.hPyrConv Equil3Rim.hPyrIsCapZ
    simpa using h
  have hratio : MinEdgeRatioGE M.vertSet (1 / 102) :=
    M.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 102) (by decide) (by norm_num) (by decide)
      Equil3Rim.hPyrEdgeRatio
  have hmatch := checkIntMeshCapMatch_vertical M Equil3Rim.capC Equil3Rim.capVmap
    Equil3Rim.capPR Equil3Rim.capZR
    (hden := Equil3Rim.hDen) (hdist := Equil3Rim.hDist) (hpos := Equil3Rim.hPos)
    (hfdist := Equil3Rim.hFDist) (hshared := Equil3Rim.hShared) (hopp := Equil3Rim.hOpp)
    Equil3Rim.hPyrCapMatch
  have hcap_eq_ac : ∀ s : ℝ, 0 < s →
      capFaces (squeezed M.vertSet e₃ s) e₃ (s * 0) = Equil3Rim.capAC.capFaceFinsets CapFrame.vertical s := by
    intro s hs
    have h := capFaceFinsets_eq_capFaces_squeezed M 0 Equil3Rim.capAC Equil3Rim.capVmap
      Equil3Rim.hPyrStruct Equil3Rim.hPyrConv hmatch Equil3Rim.hPyrCapTrisEq hs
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
    rw [Finset.card_image_of_injective _ (Equil3Rim.capAC.faceFinset_inj CapFrame.vertical 1),
      Finset.card_univ, Fintype.card_fin]
    decide
  obtain ⟨s₀, hs₀, hno⟩ := Equil3Rim.hCap_noNet
  refine ⟨M.vertSet, hcard, M.isRationalPolytope_vertSet, hpoly, hfaces_card, hiscap0, hcap_card,
    hratio, s₀, hs₀, fun s hs0 hs => ?_⟩
  refine ⟨isTriangulatedPolytope_squeezed he3 hs0.ne' hpoly,
    isCap_squeezed he3 hs0 hiscap0, ?_⟩
  rw [hcap_eq_ac s hs0]
  exact hno s hs0 hs

/-- **Refutation of the Flat Cap Squeeze Conjecture (`¬ Durer.FlatCapSqueeze`)**
via the 57v equilateral flat-rim ultra-spread cap (`d_min / D > 1 / 102`). -/
theorem not_flatCapSqueeze_by_cap57 : ¬ Durer.FlatCapSqueeze := by
  obtain ⟨S, _, _, hpoly, _, hiscap, _, _, s₀, hs₀, hsq⟩ := cap57_equilFlatRim_3rim
  exact not_flatCapSqueeze_of_cap hpoly (by simp [e₃]) hiscap ⟨s₀, hs₀, fun s hs0 hs => (hsq s hs0 hs).2.2⟩

/-- **Refutation of the Flat Cap Uniform Conjecture (`¬ Durer.FlatCapUniform`)**
via the 57v equilateral flat-rim ultra-spread cap (`d_min / D > 1 / 102`). -/
theorem not_flatCapUniform_by_cap57 : ¬ Durer.FlatCapUniform := by
  let M := Equil3Rim.pyrMesh
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := M.isTriangulatedPolytope_of_checks Equil3Rim.hPyrStruct Equil3Rim.hPyrConv
  have hiscap0 : IsCap M.vertSet e₃ 0 := by
    have h := M.isCap_e3_of_check 0 Equil3Rim.hPyrStruct Equil3Rim.hPyrConv Equil3Rim.hPyrIsCapZ
    simpa using h
  have hup0 : ∀ T ∈ capFaces M.vertSet e₃ 0, ∃ (ν : E3) (b : ℝ),
      0 < inner ℝ ν e₃ ∧ (∀ p ∈ T, inner ℝ ν p = b) ∧ (∀ p ∈ M.vertSet, p ∉ T → inner ℝ ν p < b) := by
    have h := capUpward_of_intMesh M 0 Equil3Rim.hPyrStruct Equil3Rim.hPyrConv Equil3Rim.hPyrCapUp
    simpa using h
  have hmatch := checkIntMeshCapMatch_vertical M Equil3Rim.capC Equil3Rim.capVmap
    Equil3Rim.capPR Equil3Rim.capZR
    (hden := Equil3Rim.hDen) (hdist := Equil3Rim.hDist) (hpos := Equil3Rim.hPos)
    (hfdist := Equil3Rim.hFDist) (hshared := Equil3Rim.hShared) (hopp := Equil3Rim.hOpp)
    Equil3Rim.hPyrCapMatch
  obtain ⟨s₀, hs₀, hno⟩ := Equil3Rim.hCap_noNet
  apply not_flatCapUniform_of_squeezed_cap (S := M.vertSet) (n := e₃) (c := 0) he3
    (fun s hs => isTriangulatedPolytope_squeezed he3 hs.ne' hpoly)
    (fun s hs => isCap_squeezed he3 hs hiscap0)
    (fun s hs => capFaces_squeezed he3 hs M.vertSet 0)
    hup0
  refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
  have h := capFaceFinsets_eq_capFaces_squeezed M 0 Equil3Rim.capAC Equil3Rim.capVmap
    Equil3Rim.hPyrStruct Equil3Rim.hPyrConv hmatch Equil3Rim.hPyrCapTrisEq hs0
  have h0 : s * (((0 : ℤ) : ℝ) / (M.scale : ℝ)) = s * 0 := by simp
  rw [h0] at h
  rw [h]
  exact hno s hs0 hs

end Durer.Champions.Cap57Spread

end
