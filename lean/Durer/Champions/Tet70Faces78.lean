module

public import Durer.PolygonalDefs
public import Durer.AsymptoticCapBridge.PolygonalTwoStrongTwoWeakBridge
public import Durer.Champions.Tet70Faces78.Strong.NoNet
public import Durer.Champions.Tet70Faces78.Weak.NoNet
public import Durer.Champions.Tet70Faces78.PolyCert

public section

/-!
# Fewest-Face Closed 3D Counterexample to General Dürer's Conjecture (`Tet70Faces78`)

Machine-verified, pure-kernel Lean 4 formalization of the **70-vertex, 78-face**
(28 triangles, 42 quadrilaterals, 8 pentagons; 146 edges) finite-Z strictly convex
rational non-triangulated ununfoldable polyhedron.

- **2-Strong + 2-Weak Polygonal Half-Turn Tetrahedron Architecture:**
  - Strong Cap 0 (`28v`, 3-rim, `29` polygons = `51` fan tris, `22` flat diagonals) &
    half-turn image Cap 1: Mode A+B pure-RUP LRAT (`64,353` hints, `1,974` orig,
    `4,226` derived, `1` fan).
  - Weak Cap 2 + quad guard `g2` (`13v`, 5-rim, `11` polygons = `19` fan tris, `8` flat
    diagonals) & half-turn image Cap 3 + `g3`: overlapping dual paths certified at `s = 0`
    in `Ival 200` lifted continuously + pure-RUP LRAT (`495` hints, `75` orig, `96` derived).
- **Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.**
-/

namespace Durer.Champions.Tet70Faces78

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

/-- **Fewest-Face Closed 3D Counterexample to General Dürer's Conjecture (70v / 78f):**
Exists a 70-vertex, 78-face strictly convex rational (non-triangulated) polyhedron
admitting no edge-unfolding net. -/
theorem tet70_faces78_counterexample :
    ∃ S : Finset E3, S.card = 70 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsConvexPolytope S ∧ (Durer.facets S).card = 78 ∧
      Durer.HasNoNet (Durer.facets S) := by
  have hCap0No : ∃ s_s > 0, ∀ s : ℝ, 0 < s → s ≤ s_s →
      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>
        CapFrame.vertical.embed s (anisoRawToE2 1 1 (Strong.capPR v)) (Strong.capZR v).toR)
        Strong.capPolys) φ := Strong.hCap_noNet
  have hWeak2No : ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →
      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>
        let j := PolyCert.vmapW2 v
        (PolyCert.pts0R j).toE3 + (s * (PolyCert.cap0Z j).toR) • mkE3 0 0 1 +
          (s * (PolyCert.cap0Z (PolyCert.rhoPerm j)).toR) • halfTurnLin PolyCert.uR.toE3 (mkE3 0 0 1))
        Weak.weakPolys) φ := by
    apply Weak.hWeak_noNet
    · intro v; fun_prop
    · intro v
      simp only [zero_mul, zero_smul, add_zero]
      exact mem3_of_checkRawRat3MemIval (List.all_eq_true.mp PolyCert.hWeakPts0Mem v (List.mem_finRange v))
    · refine ⟨1, one_pos, fun s _ _ => ?_⟩
      exact capPolysPlanarConvex_cw2_of_checks Strong.capC Weak.weakC
        Strong.capPR Strong.capZR Strong.hDen PolyCert.vmap0 PolyCert.vmapW2 PolyCert.cap0Z
        PolyCert.mR PolyCert.uR PolyCert.q0R PolyCert.invU2 PolyCert.pts0R PolyCert.pts0I PolyCert.q0I
        PolyCert.rhoPerm Strong.capPolys Strong.capPolyGrad PolyCert.cap2Polys Weak.weakPolys
        PolyCert.hHalfTurn PolyCert.hWeak2Const Strong.hPolyGeom PolyCert.hWeak2Copl PolyCert.hWeak2Conv
        (by decide) PolyCert.hWeakMapEq s
  obtain ⟨S, hV, hRat, hPoly, hF, hNo⟩ :=
    polygonal_twoStrongTwoWeak_counterexample (hnV := by decide)
      Strong.capC Weak.weakC Strong.capPR Strong.capZR Strong.hDen
      PolyCert.vmap0 PolyCert.vmapW2 PolyCert.cap0Z
      PolyCert.mR PolyCert.uR PolyCert.q0R PolyCert.invU2
      PolyCert.pts0R PolyCert.pts0I PolyCert.q0I PolyCert.rhoPerm
      PolyCert.allPolys Strong.capPolys Strong.capPolyGrad PolyCert.cap2Polys Weak.weakPolys
      PolyCert.g2Poly PolyCert.w2Poly PolyCert.polyDualTree
      PolyCert.tSpan0 PolyCert.tSpan1 PolyCert.tSpan2
      PolyCert.htSpan0 PolyCert.htSpan1 PolyCert.htSpan2
      PolyCert.hClosed PolyCert.hPolyDualTree PolyCert.hPart4 PolyCert.hHalfTurn
      PolyCert.hWeak2Const PolyCert.hCap0PolyConcave PolyCert.hWeak2Copl PolyCert.hWeak2Conv
      PolyCert.hPts0Dist PolyCert.hSpan3 hCap0No hWeak2No
  rw [PolyCert.hAllPolysLen] at hF
  exact ⟨S, hV, hRat, hPoly, hF, hNo⟩

/-- **Refutation of General Dürer's Conjecture (`¬ Durer.GeneralDurerConjecture`)**
via the 70v/78f non-triangulated 2-strong + 2-weak tetrahedron. -/
theorem not_generalDurerConjecture_by_tet70_faces78 : ¬ Durer.GeneralDurerConjecture := by
  intro h
  obtain ⟨S, _, _, hPoly, _, hNo⟩ := tet70_faces78_counterexample
  obtain ⟨φ, hφ⟩ := h S hPoly
  exact hNo.2 φ hφ

end Durer.Champions.Tet70Faces78

end
