"""Generate `Durer.Champions.Cap57Spread` Lean 4 formalization.

Formalizes BOTH flagship 57v ultra-spread caps:
1. `UltraSpread` (`cap_57v_6rim_s8_ultra_spread.json`, 6-rim, 57v/106f cap on 58v/112f pyramid,
   `MinEdgeRatioGE S (1/61)`, pure Mode A LRAT: 128,938 hints).
2. `Equil3Rim` (`cap_57v_3rim_s8_equil_spread.json`, 3-rim equilateral flat rim `Z_rim = 0`,
   57v/109f cap on 58v/112f pyramid with `IsCap S e₃ 0`, `MinEdgeRatioGE S (1/102)`,
   pure Mode A LRAT: 216,382 hints) -> refutes BOTH `FlatCapSqueeze` AND `FlatCapUniform`!
"""

import json
import math
import os
from fractions import Fraction

from asym_lean_gen import emit_cap_modules, orient_faces_ccw

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.path.join(ROOT, "lean")
CHAMP_DIR = os.path.join(LEAN_DIR, "Durer", "Champions", "Cap57Spread")


def emit_pyramid_polytope_cert(
    out_dir: str,
    mod_prefix: str,
    namespace: str,
    mesh_obj: dict,
    rho_den: int,
    is_flat_cap0: bool,
) -> list[str]:
    pts = [[Fraction(x) for x in p] for p in mesh_obj["pts3_exact"]]
    q0 = [Fraction(x) for x in mesh_obj["q0_exact"]]
    den = 1
    for p in pts + [q0]:
        for x in p:
            den = math.lcm(den, x.denominator)
    ptsZ = [[int(x * den) for x in p] for p in pts]
    q0Z = [int(x * den) for x in q0]
    tris = [tuple(int(v) for v in f) for f in mesh_obj["faces"]]
    # Ensure outward orientation (dot(n, q0 - a) < 0)
    oriented_tris = []
    for a, b, c in tris:
        u = [ptsZ[b][k] - ptsZ[a][k] for k in range(3)]
        v = [ptsZ[c][k] - ptsZ[a][k] for k in range(3)]
        n = [u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]]
        d = sum(n[k] * (q0Z[k] - ptsZ[a][k]) for k in range(3))
        assert d != 0
        if d < 0:
            oriented_tris.append((a, b, c))
        else:
            oriented_tris.append((a, c, b))

    dmin_sq = None
    dmax_sq = 0
    for i in range(len(ptsZ)):
        for j in range(i + 1, len(ptsZ)):
            ds = sum((ptsZ[i][k] - ptsZ[j][k]) ** 2 for k in range(3))
            if dmin_sq is None or ds < dmin_sq:
                dmin_sq = ds
            if ds > dmax_sq:
                dmax_sq = ds
    assert dmin_sq * (rho_den ** 2) >= dmax_sq, f"Edge ratio 1/{rho_den} failed!"

    n_tris = len(oriented_tris)
    mid = n_tris // 2
    vmap_str = ", ".join(str(i) for i in range(57))

    lines = [
        "module",
        "",
        "public import Durer.Polytope",
        "public import Durer.AsymptoticCapBridge",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.GeomCert",
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        f"@[expose] def pyrScale : ℕ := {den}",
        "",
        "@[expose] def pyrVerts : List Vec3Z := [",
    ]
    for i, (x, y, z) in enumerate(ptsZ):
        sep = "," if i + 1 < len(ptsZ) else ""
        lines.append(f"  ({x}, {y}, {z}){sep}")
    lines.append("]")
    lines.append("")
    lines.append(f"@[expose] def pyrQ0 : Vec3Z := ({q0Z[0]}, {q0Z[1]}, {q0Z[2]})")
    lines.append("")
    lines.append("@[expose] def pyrTris : List (ℕ × ℕ × ℕ) := [")
    for i, (a, b, c) in enumerate(oriented_tris):
        sep = "," if i + 1 < n_tris else ""
        lines.append(f"  ({a}, {b}, {c}){sep}")
    lines.append("]")
    lines.append("")
    lines.extend([
        "@[expose] def pyrMesh : IntMesh where",
        "  scale := pyrScale",
        "  hscale := by decide",
        "  verts := pyrVerts",
        "  q0 := pyrQ0",
        "  tris := pyrTris",
        "",
        f"@[expose] def capVmap : List ℕ := [{vmap_str}]",
        "",
        "theorem hPyrStruct : pyrMesh.checkStructure = true := by decide +kernel",
        f"lemma hPyrConv0 : checkFacesConvexSlice pyrMesh.verts (pyrMesh.tris.take {mid}) = true := by decide +kernel",
        f"lemma hPyrConv1 : checkFacesConvexSlice pyrMesh.verts (pyrMesh.tris.drop {mid}) = true := by decide +kernel",
        "",
        "theorem hPyrConv : ∀ t ∈ pyrMesh.tris,",
        "    checkFaceConvexAt pyrMesh.verts (pyrMesh.ptZ t.1) (pyrMesh.ptZ t.2.1) (pyrMesh.ptZ t.2.2) = true := by",
        "  intro t ht",
        f"  rw [← List.take_append_drop {mid} pyrMesh.tris] at ht",
        "  rcases List.mem_append.mp ht with h0 | h1",
        "  · exact checkFacesConvexSlice_spec pyrMesh _ hPyrConv0 t h0",
        "  · exact checkFacesConvexSlice_spec pyrMesh _ hPyrConv1 t h1",
        "",
        f"theorem hPyrEdgeRatio : checkEdgeRatio pyrMesh.verts {dmin_sq} {dmax_sq} 1 {rho_den} = true := by decide +kernel",
        "",
        "theorem hPyrCapMatch : checkIntMeshCapMatch 1 pyrMesh capC capVmap capPR capZR = true := by decide +kernel",
        "",
    ])
    if is_flat_cap0:
        lines.extend([
            "theorem hPyrIsCapZ : pyrMesh.checkCapZ (0, 0, 1) 0 = true := by decide +kernel",
            "theorem hPyrCapUp : checkCapUpward pyrMesh 0 = true := by decide +kernel",
            "theorem hPyrCapTrisEq : checkTrisSameSet (pyrMesh.capTrisZ (0, 0, 1) 0) (capC.faces.map (mapCapFace capVmap)) = true := by decide +kernel",
            "",
        ])
    else:
        lines.extend([
            "theorem hPyrCapSub : (capC.faces.map (mapCapFace capVmap)).all (fun t =>",
            "    pyrMesh.tris.any (fun t' => sortTri t' == sortTri t)) = true := by decide +kernel",
            "",
        ])
    lines.extend([f"end {namespace}", "", "end"])
    with open(os.path.join(out_dir, "PolytopeCert.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return [f"{mod_prefix}.PolytopeCert"]


def main():
    os.makedirs(CHAMP_DIR, exist_ok=True)
    c57 = json.load(open(os.path.join(LEAN_DIR, "scripts", "out", "cap57_spread_closed.json")))
    l6 = json.load(open(os.path.join(LEAN_DIR, "scripts", "out", "cap57_spread_lrat.json")))
    l3 = json.load(open(os.path.join(LEAN_DIR, "scripts", "out", "cap57_equil3rim_lrat.json")))
    cap6 = json.load(open(os.path.join(ROOT, "examples", "champions", "cap_57v_6rim_s8_ultra_spread.json")))
    cap3 = json.load(open(os.path.join(ROOT, "examples", "champions", "cap_57v_3rim_s8_equil_spread.json")))

    build_order = []

    # 1. UltraSpread (6-rim, 57v/106f, ratio > 1/61)
    P6 = [(Fraction(p[0]), Fraction(p[1])) for p in cap6["P_exact"]]
    Z6 = [Fraction(z) for z in cap6["Z_exact"]]
    F6 = orient_faces_ccw(P6, cap6["faces"])
    bo6 = emit_cap_modules(
        out_dir=os.path.join(CHAMP_DIR, "UltraSpread"),
        mod_prefix="Durer.Champions.Cap57Spread.UltraSpread",
        namespace="Durer.Champions.Cap57Spread.UltraSpread",
        A=1, B=1, n=57, n_rim=6, faces=F6, P=P6, Z=Z6, proof=l6["proof"],
        frame_expr="CapFrame.vertical",
    )
    bo6_poly = emit_pyramid_polytope_cert(
        out_dir=os.path.join(CHAMP_DIR, "UltraSpread"),
        mod_prefix="Durer.Champions.Cap57Spread.UltraSpread",
        namespace="Durer.Champions.Cap57Spread.UltraSpread",
        mesh_obj=c57["ultra_spread_58v"],
        rho_den=61,
        is_flat_cap0=False,
    )
    build_order.extend(bo6 + bo6_poly)

    # 2. Equil3Rim (3-rim equilateral flat-rim Z_rim = 0, 57v/109f, ratio > 1/102)
    P3 = [(Fraction(p[0]), Fraction(p[1])) for p in cap3["P_exact"]]
    Z3 = [Fraction(z) for z in cap3["Z_exact"]]
    F3 = orient_faces_ccw(P3, cap3["faces"])
    bo3 = emit_cap_modules(
        out_dir=os.path.join(CHAMP_DIR, "Equil3Rim"),
        mod_prefix="Durer.Champions.Cap57Spread.Equil3Rim",
        namespace="Durer.Champions.Cap57Spread.Equil3Rim",
        A=1, B=1, n=57, n_rim=3, faces=F3, P=P3, Z=Z3, proof=l3["proof"],
        frame_expr="CapFrame.vertical",
    )
    bo3_poly = emit_pyramid_polytope_cert(
        out_dir=os.path.join(CHAMP_DIR, "Equil3Rim"),
        mod_prefix="Durer.Champions.Cap57Spread.Equil3Rim",
        namespace="Durer.Champions.Cap57Spread.Equil3Rim",
        mesh_obj=c57["flat_rim_companions"]["equil_3rim_spread_101"],
        rho_den=102,
        is_flat_cap0=True,
    )
    build_order.extend(bo3 + bo3_poly)

    # 3. Top-level Cap57Spread.lean
    top_lean = """module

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
    UltraSpread.capPR UltraSpread.capZR UltraSpread.hPyrCapMatch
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
    Equil3Rim.capPR Equil3Rim.capZR Equil3Rim.hPyrCapMatch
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
    Equil3Rim.capPR Equil3Rim.capZR Equil3Rim.hPyrCapMatch
  obtain ⟨s₀, hs₀, hno⟩ := Equil3Rim.hCap_noNet
  apply not_flatCapUniform_of_squeezed_cap (S := M.vertSet) (n := e₃) (c := 0) he3
    (fun s hs => isTriangulatedPolytope_squeezed he3 hs.ne' hpoly)
    (fun s hs => isCap_squeezed he3 hs hiscap0)
    (fun s hs => capFaces_squeezed he3 hs M.vertSet 0)
    hup0
  refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
  have h := capFaceFinsets_eq_capFaces_squeezed M 0 Equil3Rim.capAC Equil3Rim.capVmap
    Equil3Rim.hPyrStruct Equil3Rim.hPyrConv hmatch Equil3Rim.hPyrCapTrisEq hs0
  simpa using h.symm ▸ hno s hs0 hs

end Durer.Champions.Cap57Spread

end
"""
    with open(os.path.join(LEAN_DIR, "Durer", "Champions", "Cap57Spread.lean"), "w", encoding="utf-8") as f:
        f.write(top_lean)
    build_order.append("Durer.Champions.Cap57Spread")

    with open(os.path.join(CHAMP_DIR, "build_order.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(build_order) + "\n")
    print(f"Done! Generated {len(build_order)} modules for Durer.Champions.Cap57Spread.")


if __name__ == "__main__":
    main()
