"""Generate `Durer.Champions.Tet104Asymptotic` Lean 4 formalization.

Formalizes BOTH flagship 104v/204f tetrahedron theorems:
1. `RegTet` (`polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json`, 28v/51f cap
   with Mode A+B pure-RUP LRAT `tet104_asymptotic_lrat.json`: 417 edges + 5 fans, 285,891 hints):
   proves `tet104_asymptotic_counterexample` (`104v/204f`, `IsRationalPolytope`,
   `IsTriangulatedPolytope`, `MinVertexDegreeGE S 4`, `HasNoNet (faces S)`) AND
   `not_durerConjecture_by_tet104 : ¬ Durer.DurerConjecture`!
2. `Shallow` (`r4_polyhedron_104v_204f_tet.json`, 104v/204f strictly convex closed shallow
   tetrahedron partitioned into 4 caps `Top, Bot0, Bot1, Bot2` with Mode A+B pure-RUP LRATs
   `tet104_shallow_4caps_lrat.json`: 461,027 total hints):
   proves `not_strongFlatDurer_by_tet104 : ¬ Durer.StrongFlatDurer`!
"""

import json
import math
import os
from collections import deque
from fractions import Fraction

from asym_lean_gen import emit_cap_modules, orient_faces_ccw

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.path.join(ROOT, "lean")
CHAMP_DIR = os.path.join(LEAN_DIR, "Durer", "Champions", "Tet104Asymptotic")


def compute_dual_tree_for_tris(tris: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    """Compute BFS spanning tree `(parentIdx, depth)` for `checkDualTree`."""
    m = len(tris)
    edge_to_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_to_faces.setdefault(e, []).append(fi)
    adj = [[] for _ in range(m)]
    for e, fs in edge_to_faces.items():
        if len(fs) == 2:
            adj[fs[0]].append(fs[1])
            adj[fs[1]].append(fs[0])
    par = [0] * m
    dep = [-1] * m
    dep[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dep[v] == -1:
                dep[v] = dep[u] + 1
                par[v] = u
                q.append(v)
    assert all(d >= 0 for d in dep), "Dual graph of closed 204f mesh not connected!"
    return [(par[i], dep[i]) for i in range(m)]


def canon_tet_vmap(n_cap: int, k: int) -> list[int]:
    rims = [[0, 1, 2], [1, 0, 3], [2, 3, 0], [3, 2, 1]]
    m = n_cap - 3
    return rims[k] + [4 + k * m + r for r in range(m)]


def emit_regtet_cert(out_dir: str, cap_faces: list[tuple[int, int, int]]) -> list[str]:
    tris = []
    for k in range(4):
        vm = canon_tet_vmap(28, k)
        for a, b, c in cap_faces:
            tris.append((vm[a], vm[b], vm[c]))
    dual_tree = compute_dual_tree_for_tris(tris)

    lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "public import Durer.Champions.Tet104Asymptotic.RegTet.Data",
        "public import Durer.Champions.Tet104Asymptotic.RegTet.GeomCert",
        "",
        "public section",
        "",
        "namespace Durer.Champions.Tet104Asymptotic.RegTet",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "@[expose] def tetDualTree : List (ℕ × ℕ) := [",
    ]
    for i, (p, d) in enumerate(dual_tree):
        sep = "," if i + 1 < len(dual_tree) else ""
        lines.append(f"  ({p}, {d}){sep}")
    lines.extend([
        "]",
        "",
        "theorem hBaryCap0 : checkBaryCap0Raw capC (by decide) capBaryR capZR = true := by decide +kernel",
        "",
        "theorem hTrisValid : (canonTetTris capC).all (fun (a, b, c) =>",
        "    let nV := 4 + 4 * (capC.n - 3)",
        "    decide (a < nV) && decide (b < nV) && decide (c < nV) &&",
        "    decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true := by decide +kernel",
        "",
        "theorem hClosed : (let sf := msort lePairNat (fwdEdges (canonTetTris capC));",
        "    let sr := msort lePairNat (revEdges (canonTetTris capC));",
        "    isStrictlySorted ltPairNat sf && (sf == sr)) = true := by decide +kernel",
        "",
        "theorem hMinDeg4 : checkMinDegree (4 + 4 * (capC.n - 3)) (canonTetTris capC) 4 = true := by decide +kernel",
        "",
        "theorem hDualTree : checkDualTree (canonTetTris capC) tetDualTree = true := by decide +kernel",
        "",
        "theorem hPart4 : checkFourCapPartitionTris (canonTetTris capC) (fun _ => capC) (canonTetVmap capC.n) = true := by decide +kernel",
        "",
        "end Durer.Champions.Tet104Asymptotic.RegTet",
        "",
        "end",
    ])
    with open(os.path.join(out_dir, "RegTetCert.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    return ["Durer.Champions.Tet104Asymptotic.RegTet.RegTetCert"]


def emit_shallow_mesh_and_poly_certs(
    shallow_dir: str,
    r4_obj: dict,
    shallow_caps_json: dict,
) -> list[str]:
    os.makedirs(shallow_dir, exist_ok=True)
    c3 = r4_obj["closed_3d_s1"]
    pts3 = [[Fraction(x) for x in p] for p in c3["pts3"]]
    den = 1
    for p in pts3:
        for x in p:
            den = math.lcm(den, x.denominator)
    ptsZ = [[int(x * den) for x in p] for p in pts3]
    q0Z = [sum(p[k] for p in ptsZ) // len(ptsZ) for k in range(3)]
    tris = []
    for a, b, c in c3["faces"]:
        a, b, c = int(a), int(b), int(c)
        u = [ptsZ[b][k] - ptsZ[a][k] for k in range(3)]
        v = [ptsZ[c][k] - ptsZ[a][k] for k in range(3)]
        n = [u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]]
        dt = sum(n[k] * (q0Z[k] - ptsZ[a][k]) for k in range(3))
        assert dt != 0
        tris.append((a, b, c) if dt < 0 else (a, c, b))

    # 1. MeshData.lean
    mlines = [
        "module",
        "",
        "public import Durer.Polytope",
        "",
        "public section",
        "",
        "namespace Durer.Champions.Tet104Asymptotic.Shallow",
        "",
        "open Durer",
        "",
        f"@[expose] def shallowScale : ℕ := {den}",
        "",
        "@[expose] def shallowVerts : List Vec3Z := [",
    ]
    for i, (x, y, z) in enumerate(ptsZ):
        sep = "," if i + 1 < len(ptsZ) else ""
        mlines.append(f"  ({x}, {y}, {z}){sep}")
    mlines.append("]")
    mlines.append("")
    mlines.append(f"@[expose] def shallowQ0 : Vec3Z := ({q0Z[0]}, {q0Z[1]}, {q0Z[2]})")
    mlines.append("")
    mlines.append("@[expose] def shallowTris : List (ℕ × ℕ × ℕ) := [")
    for i, (a, b, c) in enumerate(tris):
        sep = "," if i + 1 < len(tris) else ""
        mlines.append(f"  ({a}, {b}, {c}){sep}")
    mlines.append("]")
    mlines.append("")
    mlines.extend([
        "@[expose] def shallowMesh : IntMesh where",
        "  scale := shallowScale",
        "  hscale := by decide",
        "  verts := shallowVerts",
        "  q0 := shallowQ0",
        "  tris := shallowTris",
        "",
    ])
    for cname, lean_name in [("top", "vmapTop"), ("bot0", "vmapBot0"), ("bot1", "vmapBot1"), ("bot2", "vmapBot2")]:
        vm = shallow_caps_json["caps"][cname]["vmap"]
        mlines.append(f"@[expose] def {lean_name} : List ℕ := [{', '.join(str(int(x)) for x in vm)}]")
    mlines.extend(["", "end Durer.Champions.Tet104Asymptotic.Shallow", "", "end"])
    with open(os.path.join(shallow_dir, "MeshData.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(mlines) + "\n")

    bo = ["Durer.Champions.Tet104Asymptotic.Shallow.MeshData"]

    # 2. PolyCert0..3.lean (4 slices of 51 faces each -> fast under 3 GB RAM!)
    n_tris = len(tris)
    assert n_tris == 204
    for si in range(4):
        start = si * 51
        count = 51
        plines = [
            "module",
            "",
            "public import Durer.Polytope",
            "public import Durer.Champions.Tet104Asymptotic.Shallow.MeshData",
            "",
            "public section",
            "",
            "namespace Durer.Champions.Tet104Asymptotic.Shallow",
            "",
            "open Durer",
            "",
            f"theorem hShallowConv_{si} : checkFacesConvexSlice shallowMesh.verts ((shallowMesh.tris.drop {start}).take {count}) = true := by decide +kernel",
            "",
            "end Durer.Champions.Tet104Asymptotic.Shallow",
            "",
            "end",
        ]
        with open(os.path.join(shallow_dir, f"PolyCert{si}.lean"), "w", encoding="utf-8") as f:
            f.write("\n".join(plines) + "\n")
        bo.append(f"Durer.Champions.Tet104Asymptotic.Shallow.PolyCert{si}")

    # 3. PolytopeCert.lean (combines structure, convexity, 4-cap partition, and coordinate matches!)
    pclines = [
        "module",
        "",
        "public import Durer.Polytope",
        "public import Durer.AsymptoticCapBridge",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.MeshData",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert0",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert1",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert2",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.PolyCert3",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.Top.GeomCert",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.GeomCert",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.GeomCert",
        "public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.GeomCert",
        "",
        "public section",
        "",
        "namespace Durer.Champions.Tet104Asymptotic.Shallow",
        "",
        "open Durer Durer.Asymptotic Durer.AsymptoticCapBridge",
        "",
        "@[expose] noncomputable def shallowAC (k : Fin 4) : AsymptoticCap :=",
        "  match k.val with | 0 => Top.capAC | 1 => Bot0.capAC | 2 => Bot1.capAC | _ => Bot2.capAC",
        "",
        "@[expose] def shallowCapC (k : Fin 4) : CapComplex :=",
        "  match k.val with | 0 => Top.capC | 1 => Bot0.capC | 2 => Bot1.capC | _ => Bot2.capC",
        "",
        "@[expose] noncomputable def shallowFrames (k : Fin 4) : CapFrame :=",
        "  match k.val with | 0 => CapFrame.vertical | _ => verticalNeg",
        "",
        "@[expose] def shallowVmaps (k : Fin 4) : List ℕ :=",
        "  match k.val with | 0 => vmapTop | 1 => vmapBot0 | 2 => vmapBot1 | _ => vmapBot2",
        "",
        "theorem hShallowStruct : shallowMesh.checkStructure = true := by decide +kernel",
        "",
        "theorem hShallowConv : ∀ t ∈ shallowMesh.tris,",
        "    checkFaceConvexAt shallowMesh.verts (shallowMesh.ptZ t.1) (shallowMesh.ptZ t.2.1) (shallowMesh.ptZ t.2.2) = true := by",
        "  intro t ht",
        "  have hsplit : shallowMesh.tris =",
        "      (shallowMesh.tris.drop 0).take 51 ++ (shallowMesh.tris.drop 51).take 51 ++",
        "      (shallowMesh.tris.drop 102).take 51 ++ (shallowMesh.tris.drop 153).take 51 := by decide",
        "  rw [hsplit] at ht",
        "  simp only [List.mem_append] at ht",
        "  rcases ht with ((h0 | h1) | h2) | h3",
        "  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_0 t h0",
        "  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_1 t h1",
        "  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_2 t h2",
        "  · exact checkFacesConvexSlice_spec shallowMesh _ hShallowConv_3 t h3",
        "",
        "theorem hShallowPart4 : checkFourCapPartitionTris shallowMesh.tris shallowCapC shallowVmaps = true := by decide +kernel",
        "",
        "theorem hMatchTop : checkIntMeshCapMatch 1 shallowMesh Top.capC vmapTop Top.capPR Top.capZR = true := by decide +kernel",
        "theorem hMatchBot0 : checkIntMeshCapMatch (-1) shallowMesh Bot0.capC vmapBot0 Bot0.capPR Bot0.capZR = true := by decide +kernel",
        "theorem hMatchBot1 : checkIntMeshCapMatch (-1) shallowMesh Bot1.capC vmapBot1 Bot1.capPR Bot1.capZR = true := by decide +kernel",
        "theorem hMatchBot2 : checkIntMeshCapMatch (-1) shallowMesh Bot2.capC vmapBot2 Bot2.capPR Bot2.capZR = true := by decide +kernel",
        "",
        "end Durer.Champions.Tet104Asymptotic.Shallow",
        "",
        "end",
    ]
    with open(os.path.join(shallow_dir, "PolytopeCert.lean"), "w", encoding="utf-8") as f:
        f.write("\n".join(pclines) + "\n")
    bo.append("Durer.Champions.Tet104Asymptotic.Shallow.PolytopeCert")
    return bo


def main():
    os.makedirs(CHAMP_DIR, exist_ok=True)
    reg_src = json.load(open(os.path.join(ROOT, "examples", "champions", "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json")))
    reg_lrat = json.load(open(os.path.join(LEAN_DIR, "scripts", "out", "tet104_asymptotic_lrat.json")))
    r4_src = json.load(open(os.path.join(ROOT, "examples", "history", "r4_polyhedron_104v_204f_tet.json")))
    sh_lrat = json.load(open(os.path.join(LEAN_DIR, "scripts", "out", "tet104_shallow_4caps_lrat.json")))

    build_order = []

    # 1. RegTet (28v/51f cap on face 0 of regular tet, A=2, B=6)
    bary = [(Fraction(b[0]), Fraction(b[1]), Fraction(b[2])) for b in reg_src["cap_barycentric_exact"]]
    P_reg = [(b[2] - b[1], b[0] - Fraction(1, 3)) for b in bary]
    Z_reg = [Fraction(z) for z in reg_src["cap_Z_exact"]]
    F_reg = orient_faces_ccw(P_reg, reg_src["cap_faces"])
    bo_reg = emit_cap_modules(
        out_dir=os.path.join(CHAMP_DIR, "RegTet"),
        mod_prefix="Durer.Champions.Tet104Asymptotic.RegTet",
        namespace="Durer.Champions.Tet104Asymptotic.RegTet",
        A=2, B=6, n=28, n_rim=3, faces=F_reg, P=P_reg, Z=Z_reg, proof=reg_lrat["proof"],
        frame_expr="regTetFrame0",
        bary_coords=bary,
        orig_chunk_size=1500,
    )
    bo_reg_cert = emit_regtet_cert(os.path.join(CHAMP_DIR, "RegTet"), F_reg)
    build_order.extend(bo_reg + bo_reg_cert)

    # 2. Shallow 4-cap tetrahedron (`Top`, `Bot0`, `Bot1`, `Bot2`)
    shallow_dir = os.path.join(CHAMP_DIR, "Shallow")
    cap_infos = [
        ("top", "Top", "CapFrame.vertical"),
        ("bot0", "Bot0", "verticalNeg"),
        ("bot1", "Bot1", "verticalNeg"),
        ("bot2", "Bot2", "verticalNeg"),
    ]
    for cname, mname, fexpr in cap_infos:
        cd = sh_lrat["caps"][cname]
        P_c = [(Fraction(p[0]), Fraction(p[1])) for p in cd["P_exact"]]
        Z_c = [Fraction(z) for z in cd["Z_exact"]]
        F_c = orient_faces_ccw(P_c, cd["faces"])
        bo_c = emit_cap_modules(
            out_dir=os.path.join(shallow_dir, mname),
            mod_prefix=f"Durer.Champions.Tet104Asymptotic.Shallow.{mname}",
            namespace=f"Durer.Champions.Tet104Asymptotic.Shallow.{mname}",
            A=1, B=1, n=28, n_rim=3, faces=F_c, P=P_c, Z=Z_c, proof=cd["proof"],
            frame_expr=fexpr,
            orig_chunk_size=2100,
        )
        build_order.extend(bo_c)

    bo_sh_poly = emit_shallow_mesh_and_poly_certs(shallow_dir, r4_src, sh_lrat)
    build_order.extend(bo_sh_poly)

    # 3. Top-level Tet104Asymptotic.lean
    top_lean = """module

public import Durer.Defs
public import Durer.AsymptoticCapBridge
public import Durer.Champions.Tet104Asymptotic.RegTet.NoNet
public import Durer.Champions.Tet104Asymptotic.RegTet.RegTetCert
public import Durer.Champions.Tet104Asymptotic.Shallow.Top.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot0.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot1.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.Bot2.NoNet
public import Durer.Champions.Tet104Asymptotic.Shallow.PolytopeCert

public section

/-!
# Flagship Champion: 104-Vertex Zero-Degree-3 Tetrahedron (`Tet104Asymptotic`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalization of:
1. **`tet104_asymptotic_counterexample`**: smallest zero-degree-3 closed triangulated rational
   regular tetrahedron (`104v / 204f`, `MinVertexDegreeGE S 4`, `HasNoNet (faces S)`), built
   from four congruent `28v / 51f` caps (Mode A+B pure-RUP LRAT: 417 edges + 5 fans, 285,891 hints).
2. **`not_durerConjecture_by_tet104 : ¬ Durer.DurerConjecture`**.
3. **`not_strongFlatDurer_by_tet104 : ¬ Durer.StrongFlatDurer`** via the strictly convex closed
   `104v / 204f` 4-cap shallow tetrahedron squeezed along `e₃` (Mode A+B pure-RUP LRAT across all
   4 caps: 461,027 hints).
-/

namespace Durer.Champions.Tet104Asymptotic

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

/-- **Flagship 104v/204f Zero-Degree-3 Rational Counterexample to Dürer's Conjecture:**
Exists a 104-vertex, 204-face strictly convex rational triangulated polyhedron with minimum
vertex degree `≥ 4` admitting no edge-unfolding net. -/
theorem tet104_asymptotic_counterexample :
    ∃ S : Finset E3, S.card = 104 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 204 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.HasNoNet (Durer.faces S) := by
  have hb := checkBaryCap0Raw_sound RegTet.capC (by decide) RegTet.capBaryR RegTet.capZR RegTet.hBaryCap0
  rcases hb with ⟨hr0, hr1, hr2, hz0, hz1, hz2, hsum, hint, hinj, hccw, hconc⟩
  have hbden : ∀ v : Fin RegTet.capC.n,
      0 < (RegTet.capBaryR v).1.2 ∧ 0 < (RegTet.capBaryR v).2.1.2 ∧ 0 < (RegTet.capBaryR v).2.2.2 := by
    have h := RegTet.hBaryCap0
    unfold checkBaryCap0Raw at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro v
    have hv := h.1.1.1.1.1.1 v (List.mem_finRange v)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  obtain ⟨s₀, hs₀, hno⟩ := RegTet.hCap_noNet
  have hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (RegTet.capC.faceFinsets (fun v =>
        regTetCap0Pt ((RegTet.capBaryR v).1.toQ, (RegTet.capBaryR v).2.1.toQ, (RegTet.capBaryR v).2.2.toQ)
          (RegTet.capZR v).toQ (s / Real.sqrt 3))) ψ := by
    refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
    have hEq := baryToPQRaw_capFaceFinsets_eq RegTet.capC RegTet.capBaryR RegTet.capZR
      (hden := RegTet.hDen) (hdist := RegTet.hDist) (hpos := RegTet.hPos)
      (hfdist := RegTet.hFDist) (hshared := RegTet.hShared) (hopp := RegTet.hOpp)
      hbden hsum s
    rw [← hEq]
    exact (hno s hs0 hs).2
  simpa using regTet_asymptotic_counterexample RegTet.capC rfl (by decide)
    (fun v => ((RegTet.capBaryR v).1.toQ, (RegTet.capBaryR v).2.1.toQ, (RegTet.capBaryR v).2.2.toQ))
    (fun v => (RegTet.capZR v).toQ) RegTet.tetDualTree 4 (by decide)
    RegTet.hTrisValid RegTet.hClosed RegTet.hMinDeg4 RegTet.hDualTree RegTet.hPart4
    hr0 hr1 hr2 hz0 hz1 hz2 hsum hint hinj hccw hconc hcap0_noNet

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 104v/204f zero-degree-3 regular tetrahedron. -/
theorem not_durerConjecture_by_tet104 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hpoly, _, _, hno⟩ := tet104_asymptotic_counterexample
  obtain ⟨φ, hφ⟩ := h S hpoly
  exact hno.2 φ hφ

/-- **Refutation of the Strong Flat Dürer Conjecture (`¬ Durer.StrongFlatDurer`)**
via the 104v/204f strictly convex 4-cap shallow tetrahedron squeezed along `e₃`. -/
theorem not_strongFlatDurer_by_tet104 : ¬ Durer.StrongFlatDurer := by
  intro hStrong
  have he3 : ‖e₃‖ = 1 := by simp [e₃]
  have hpoly := Shallow.shallowMesh.isTriangulatedPolytope_of_checks Shallow.hShallowStruct Shallow.hShallowConv
  have hpart4 : checkFourCapPartitionTris Shallow.shallowMesh.tris (fun k => (Shallow.shallowAC k).C)
      Shallow.shallowVmaps = true := by
    have heq : (fun k => (Shallow.shallowAC k).C) = Shallow.shallowCapC := by
      funext k; fin_cases k <;> rfl
    rw [heq]
    exact Shallow.hShallowPart4
  have hpts_match : ∀ (k : Fin 4) (s : ℝ) (v : Fin (Shallow.shallowAC k).C.n),
      squeeze e₃ s (Shallow.shallowMesh.pt ((Shallow.shallowVmaps k).getD v.val 0)) =
        (Shallow.shallowAC k).pts (Shallow.shallowFrames k) s v := by
    intro k s v
    fin_cases k
    · exact checkIntMeshCapMatch_vertical Shallow.shallowMesh Shallow.Top.capC Shallow.vmapTop
        Shallow.Top.capPR Shallow.Top.capZR
        (hden := Shallow.Top.hDen) (hdist := Shallow.Top.hDist) (hpos := Shallow.Top.hPos)
        (hfdist := Shallow.Top.hFDist) (hshared := Shallow.Top.hShared) (hopp := Shallow.Top.hOpp)
        Shallow.hMatchTop s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot0.capC Shallow.vmapBot0
        Shallow.Bot0.capPR Shallow.Bot0.capZR
        (hden := Shallow.Bot0.hDen) (hdist := Shallow.Bot0.hDist) (hpos := Shallow.Bot0.hPos)
        (hfdist := Shallow.Bot0.hFDist) (hshared := Shallow.Bot0.hShared) (hopp := Shallow.Bot0.hOpp)
        Shallow.hMatchBot0 s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot1.capC Shallow.vmapBot1
        Shallow.Bot1.capPR Shallow.Bot1.capZR
        (hden := Shallow.Bot1.hDen) (hdist := Shallow.Bot1.hDist) (hpos := Shallow.Bot1.hPos)
        (hfdist := Shallow.Bot1.hFDist) (hshared := Shallow.Bot1.hShared) (hopp := Shallow.Bot1.hOpp)
        Shallow.hMatchBot1 s v
    · exact checkIntMeshCapMatch_verticalNeg Shallow.shallowMesh Shallow.Bot2.capC Shallow.vmapBot2
        Shallow.Bot2.capPR Shallow.Bot2.capZR
        (hden := Shallow.Bot2.hDen) (hdist := Shallow.Bot2.hDist) (hpos := Shallow.Bot2.hPos)
        (hfdist := Shallow.Bot2.hFDist) (hshared := Shallow.Bot2.hShared) (hopp := Shallow.Bot2.hOpp)
        Shallow.hMatchBot2 s v
  have hcap_noNet : ∀ k : Fin 4, ∃ s_k : ℝ, 0 < s_k ∧
      ∀ s : ℝ, 0 < s → s ≤ s_k → HasNoNet ((Shallow.shallowAC k).capFaceFinsets (Shallow.shallowFrames k) s) := by
    intro k
    fin_cases k
    · exact Shallow.Top.hCap_noNet
    · exact Shallow.Bot0.hCap_noNet
    · exact Shallow.Bot1.hCap_noNet
    · exact Shallow.Bot2.hCap_noNet
  obtain ⟨s₀, hs₀, hno⟩ := shallow_four_cap_no_isNet_squeezed Shallow.shallowMesh
    Shallow.shallowAC Shallow.shallowFrames Shallow.shallowVmaps
    Shallow.hShallowStruct Shallow.hShallowConv hpart4 hpts_match hcap_noNet
  obtain ⟨s₁, hs₁, hnet⟩ := hStrong Shallow.shallowMesh.vertSet hpoly e₃ he3
  set s := min s₀ s₁
  have hs_pos : 0 < s := lt_min hs₀ hs₁
  obtain ⟨φ, hφ⟩ := hnet s hs_pos (min_le_right _ _)
  exact hno s hs_pos (min_le_left _ _) φ hφ

end Durer.Champions.Tet104Asymptotic

end
"""
    with open(os.path.join(LEAN_DIR, "Durer", "Champions", "Tet104Asymptotic.lean"), "w", encoding="utf-8") as f:
        f.write(top_lean)
    build_order.append("Durer.Champions.Tet104Asymptotic")

    with open(os.path.join(CHAMP_DIR, "build_order.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(build_order) + "\n")
    print(f"Done! Generated {len(build_order)} modules for Durer.Champions.Tet104Asymptotic.")


if __name__ == "__main__":
    main()
