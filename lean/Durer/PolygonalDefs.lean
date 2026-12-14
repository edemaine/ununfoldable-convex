module

public import Durer.Defs
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section

/-!
# General Polygonal Convex Polytopes — Formal Definitions (`Durer.PolygonalDefs`)

Natural generalization of `IsFace`, `faces`, `IsTriangulatedPolytope`, and `DurerConjecture`
from `Durer.Defs` to arbitrary strictly convex 3D polyhedra (including non-triangulated polyhedra
with quadrilateral, pentagonal, or higher-gon facets).

Notice that `IsDevelopment`, `Hinged`, `IsConnected`, `tile`, `Overlaps`, `IsNet`, and `HasNoNet`
in `Durer.Defs` already operate on arbitrary `F : Finset (Finset E3)` and are reused verbatim.
-/

namespace Durer

/-- `F` is a 2-dimensional polygonal facet of `conv(S)`: a non-collinear subset of `S`
lying in a supporting plane `⟪n, x⟫ = c` (`n ≠ 0`) with every other point of `S` strictly on one side. -/
@[expose] def IsFacet (S F : Finset E3) : Prop :=
  F ⊆ S ∧ 3 ≤ F.card ∧
    (∃ p ∈ F, ∃ q ∈ F, ∃ r ∈ F, ¬ Collinear ℝ ({p, q, r} : Set E3)) ∧
    ∃ (n : E3) (c : ℝ), n ≠ 0 ∧ (∀ p ∈ F, inner ℝ n p = c) ∧ ∀ p ∈ S, p ∉ F → inner ℝ n p < c

open Classical in
/-- The set of all 2-dimensional polygonal facets of the convex hull of `S`. -/
@[expose] noncomputable def facets (S : Finset E3) : Finset (Finset E3) :=
  S.powerset.filter (IsFacet S)

/-- `S` is the vertex set of a strictly convex 3D polyhedron (not necessarily triangulated). -/
@[expose] def IsConvexPolytope (S : Finset E3) : Prop :=
  (∀ p ∈ S, p ∈ (convexHull ℝ (S : Set E3)).extremePoints ℝ) ∧
  (interior (convexHull ℝ (S : Set E3))).Nonempty ∧
  ∀ x ∈ frontier (convexHull ℝ (S : Set E3)), ∃ F, IsFacet S F ∧ x ∈ convexHull ℝ (F : Set E3)

/-- **General Dürer's conjecture**, for arbitrary strictly convex 3D polyhedra
(including non-triangulated polyhedra). -/
@[expose] def GeneralDurerConjecture : Prop :=
  ∀ S : Finset E3, IsConvexPolytope S → ∃ φ, IsNet (facets S) φ

end Durer

end
