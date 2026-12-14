module

public import Durer.Defs
public import Durer.PolygonalDefs
public import Durer.FeatureSize
public import Durer.Sanity
public import Durer.Champions.Tet220PureEdge
public import Durer.Champions.Tet220MaxFeature
public import Durer.Champions.Tet196SuperDome
public import Durer.Champions.Cap57Spread
public import Durer.Champions.Cap57Feature
public import Durer.Champions.Cap57TwinPeak
public import Durer.Champions.Tet220TwinPeak
public import Durer.Champions.Tet104Asymptotic
public import Durer.Champions.Lens87ZeroDeg3
public import Durer.Champions.Tet2116LowAngle
public import Durer.Champions.Tet70ZeroDeg3
public import Durer.Champions.Tet70Faces78

/-!
# Flagship Verified Results Against Dürer's Conjecture

This module collects all machine-verified counterexamples and conjecture
refutations in `Durer`, matching the definitions in `Durer.Defs` (verbatim
from Barish's `Challenge.lean`) with zero `sorry`, zero `admit`, zero
`native_decide`, and only standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Durer.ChallengeResults

open Durer

/-- Sanity check: at least one triangulated convex polytope has a net (the regular simplex). -/
theorem sanity_exists_polytope_with_net :
    ∃ S : Finset E3, IsTriangulatedPolytope S ∧ ∃ φ, IsNet (faces S) φ :=
  Durer.exists_polytope_with_net

/-! ## All Four Conjecture Refutations (matching Barish's `Challenge.lean`) -/

/-- Dürer's conjecture is false (macroscopic `s = 1` 196v/388f Super-Dome, `min_deg ≥ 4`). -/
theorem not_durerConjecture : ¬ DurerConjecture :=
  Durer.Champions.Tet196SuperDome.not_durerConjecture_by_tet196

/-- Strong flat Dürer's conjecture is false (87v/170f zero-deg-3 closed lens). -/
theorem not_strongFlatDurer : ¬ StrongFlatDurer :=
  Durer.Champions.Lens87ZeroDeg3.not_strongFlatDurer_by_lens87

/-- Uniform flat-cap conjecture is false (`57v` flat-rim spread cap, `d_min/D > 1/102`). -/
theorem not_flatCapUniform : ¬ FlatCapUniform :=
  Durer.Champions.Cap57Spread.not_flatCapUniform_by_cap57

/-- Squeezed flat-cap conjecture is false (`57v` flat-rim spread cap, `d_min/D > 1/102`). -/
theorem not_flatCapSqueeze : ¬ FlatCapSqueeze :=
  Durer.Champions.Cap57Spread.not_flatCapSqueeze_by_cap57

/-! ## Ten Flagship Verified Counterexamples -/

/-- 1. Macroscopic `s = 1` pure-edge 220v/436f regular tetrahedron (`min_deg ≥ 4`, `Z/D = 1/20`, 0 fans). -/
theorem champion_tet220_pureEdge :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 436 ∧ MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet220PureEdge.tet220_pureEdge_counterexample

/-- 2. Macroscopic `s = 1` tallest sub-200v Super-Dome 196v/388f (`min_deg ≥ 4`, `Z/D = 1/4.24`, 0 fans). -/
theorem champion_tet196_superDome :
    ∃ S : Finset E3, S.card = 196 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 388 ∧ MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet196SuperDome.tet196_superDome_counterexample

/-- 3a. Ultra-spread 57v/106f 6-rim cap (`58v/112f` pyramid, `d_min/D > 1/61`). -/
theorem champion_cap57_ultraSpread_6rim :
    ∃ (S : Finset E3) (F_cap : ℝ → Finset (Finset E3)),
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ MinEdgeRatioGE S (1 / 61) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        F_cap s ⊆ faces (squeezed S e₃ s) ∧
        (F_cap s).card = 106 ∧ HasNoNet (F_cap s) :=
  Durer.Champions.Cap57Spread.cap57_ultraSpread_6rim

/-- 3b. Ultra-spread flat-rim 57v/109f 3-rim cap (`58v/112f` pyramid, `IsCap S e₃ 0`, `d_min/D > 1/102`). -/
theorem champion_cap57_equilFlatRim_3rim :
    ∃ S : Finset E3,
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ IsCap S e₃ 0 ∧
      (capFaces S e₃ 0).card = 109 ∧ MinEdgeRatioGE S (1 / 102) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        IsCap (squeezed S e₃ s) e₃ (s * 0) ∧
        HasNoNet (capFaces (squeezed S e₃ s) e₃ (s * 0)) :=
  Durer.Champions.Cap57Spread.cap57_equilFlatRim_3rim

/-- 4. Smallest zero-deg-3 regular tetrahedron: 104v/204f (`min_deg ≥ 4`). -/
theorem champion_tet104_zerodeg3 :
    ∃ S : Finset E3, S.card = 104 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 204 ∧ MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet104Asymptotic.tet104_asymptotic_counterexample

/-- 5. All-time smallest closed 3D polyhedron: 87v/170f 2-cap lens (`min_deg ≥ 4`). -/
theorem champion_lens87_zerodeg3 :
    ∃ S : Finset E3, S.card = 87 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 170 ∧ MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) :=
  Durer.Champions.Lens87ZeroDeg3.lens87_zerodeg3_counterexample

/-- 6. All-time lowest-angle closed 3D polyhedron: 2,116v/4,228f (`min_deg ≥ 4`, `θ_max < 151.85°`). -/
theorem champion_tet2116_lowAngle_15185 :
    ∃ S : Finset E3, S.card = 2116 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 4228 ∧ MinVertexDegreeGE S 4 ∧
      MaxFaceAngleLT (faces S) (3037 * Real.pi / 3600) ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet2116LowAngle.tet2116_lowAngle_15185

/-- 7. Macroscopic `s = 1` dual feature-size & vertex-separation record 220v/436f (`min_deg ≥ 4`,
`Z/D = 1/25`, `f_min/D > 1/1467`, `d_min/D > 1/230`, 0 fans). -/
theorem champion_tet220_maxFeature :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 436 ∧ MinVertexDegreeGE S 4 ∧
      MinFeatureSizeGE S (1 / 1467) ∧ MinEdgeRatioGE S (1 / 230) ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet220MaxFeature.tet220_maxFeature_counterexample

/-- 8a. Largest feature-size 57v/106f 6-rim cap (`58v/112f` pyramid, `f_min/D > 1/383`,
`d_min/D > 1/192`). -/
theorem champion_cap57_maxFeature_6rim :
    ∃ (S : Finset E3) (F_cap : ℝ → Finset (Finset E3)),
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ MinFeatureSizeGE S (1 / 383) ∧ MinEdgeRatioGE S (1 / 192) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        F_cap s ⊆ faces (squeezed S e₃ s) ∧
        (F_cap s).card = 106 ∧ HasNoNet (F_cap s) :=
  Durer.Champions.Cap57Feature.cap57_maxFeature_6rim

/-- 8b. Largest feature-size flat-rim 57v/109f 3-rim cap (`58v/112f` pyramid, `IsCap S e₃ 0`,
`f_min/D > 1/615`, `d_min/D > 1/211`). -/
theorem champion_cap57_maxFeature_flatRim_3rim :
    ∃ S : Finset E3,
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ IsCap S e₃ 0 ∧
      (capFaces S e₃ 0).card = 109 ∧ MinFeatureSizeGE S (1 / 615) ∧ MinEdgeRatioGE S (1 / 211) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        IsCap (squeezed S e₃ s) e₃ (s * 0) ∧
        HasNoNet (capFaces (squeezed S e₃ s) e₃ (s * 0)) :=
  Durer.Champions.Cap57Feature.cap57_maxFeature_flatRim_3rim

/-- 9. Macroscopic `s = 1` overall 3D feature-size record `TwinPeak7` 220v/436f (`min_deg ≥ 3`,
`Z/D = 1/66.7`, `f_min/D > 1/124`, `d_min/D > 1/85`, 0 fans). -/
theorem champion_tet220_twinPeak :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 436 ∧ MinVertexDegreeGE S 3 ∧
      MinFeatureSizeGE S (1 / 124) ∧ MinEdgeRatioGE S (1 / 85) ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet220TwinPeak.tet220_twinPeak_counterexample

/-- 10a. All-time 2D feature-size & vertex-separation record 57v/100f 12-rim `TwinPeak7` cap
(`58v/112f` pyramid, `f_min/D > 1/71`, `d_min/D > 1/47`). -/
theorem champion_cap57_twinPeak_12rim :
    ∃ (S : Finset E3) (F_cap : ℝ → Finset (Finset E3)),
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ MinFeatureSizeGE S (1 / 71) ∧ MinEdgeRatioGE S (1 / 47) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        F_cap s ⊆ faces (squeezed S e₃ s) ∧
        (F_cap s).card = 100 ∧ HasNoNet (F_cap s) :=
  Durer.Champions.Cap57TwinPeak.cap57_twinPeak_12rim

/-- 10b. Largest feature-size flat-rim 57v/109f 3-rim `TwinPeak7` cap (`58v/112f` pyramid,
`IsCap S e₃ 0`, `f_min/D > 1/123`, `d_min/D > 1/86`). -/
theorem champion_cap57_twinPeak_flatRim_3rim :
    ∃ S : Finset E3,
      S.card = 58 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 112 ∧ IsCap S e₃ 0 ∧
      (capFaces S e₃ 0).card = 109 ∧ MinFeatureSizeGE S (1 / 123) ∧ MinEdgeRatioGE S (1 / 86) ∧
      ∃ s₀, 0 < s₀ ∧ ∀ (s : ℝ), 0 < s → s ≤ s₀ →
        IsTriangulatedPolytope (squeezed S e₃ s) ∧
        IsCap (squeezed S e₃ s) e₃ (s * 0) ∧
        HasNoNet (capFaces (squeezed S e₃ s) e₃ (s * 0)) :=
  Durer.Champions.Cap57TwinPeak.cap57_twinPeak_flatRim_3rim

/-- 11. All-time smallest closed 3D polyhedron: 70v/136f zero-deg-3 2-strong + 2-weak tetrahedron (`min_deg ≥ 4`). -/
theorem champion_tet70_zerodeg3 :
    ∃ S : Finset E3, S.card = 70 ∧ IsRationalPolytope S ∧ IsTriangulatedPolytope S ∧
      (faces S).card = 136 ∧ MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) :=
  Durer.Champions.Tet70ZeroDeg3.tet70_zerodeg3_counterexample

/-- General Dürer's conjecture (arbitrary strictly convex 3D polyhedra, including non-triangulated)
is false (70v/78f finite-Z 2-strong + 2-weak polygonal tetrahedron). -/
theorem not_generalDurerConjecture : ¬ GeneralDurerConjecture :=
  Durer.Champions.Tet70Faces78.not_generalDurerConjecture_by_tet70_faces78

/-- 12. Fewest-face closed 3D counterexample to General Dürer's Conjecture: 70v/78f
(28 tris, 42 quads, 8 pentagons; 146 edges) non-triangulated 2-strong + 2-weak tetrahedron. -/
theorem champion_tet70_faces78 :
    ∃ S : Finset E3, S.card = 70 ∧ IsRationalPolytope S ∧ IsConvexPolytope S ∧
      (facets S).card = 78 ∧ HasNoNet (facets S) :=
  Durer.Champions.Tet70Faces78.tet70_faces78_counterexample

end Durer.ChallengeResults

end
