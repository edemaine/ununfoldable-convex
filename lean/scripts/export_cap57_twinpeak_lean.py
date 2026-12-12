#!/usr/bin/env python3
"""Generate `Durer.Champions.Cap57TwinPeak` Lean 4 formalization.

Formalizes BOTH Round 15 TwinPeak7 57-vertex feature-size record caps (with exact 2D coordinates
P_exact and 128-bit dyadic lifting Z, pure Mode A pure-RUP LRAT refutations):
1. `MaxFeature12Rim` (`cap_57v_12rim_tp7_max_feature.json`, 12-rim, 57v/100f cap on 58v/112f pyramid,
   `MinFeatureSizeGE S (1/71)` and `MinEdgeRatioGE S (1/47)` — all-time 2D feature-size & spread records!).
2. `FlatRim3Rim` (`cap_57v_3rim_tp7_flatrim_max_feature.json`, 3-rim flat-rim `Z_rim = 0`,
   57v/109f cap on 58v/112f pyramid with `IsCap S e₃ 0`, `MinFeatureSizeGE S (1/123)` and
   `MinEdgeRatioGE S (1/86)`), refuting BOTH `FlatCapSqueeze` AND `FlatCapUniform`!
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPTS_DIR = Path(__file__).resolve().parent
LEAN_DIR = SCRIPTS_DIR.parent
REPO_ROOT = LEAN_DIR.parent
VERIFY_DIR = REPO_ROOT / "verify"
CHAMPIONS_DIR = REPO_ROOT / "examples" / "champions"
OUT_DIR = SCRIPTS_DIR / "out"
CHAMP_DIR = LEAN_DIR / "Durer" / "Champions" / "Cap57TwinPeak"

for p in (SCRIPTS_DIR, VERIFY_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

import lrat_core as lc
import prepare_all_lrat as pal
import verify_all as va
from asym_lean_gen import emit_cap_modules, orient_faces_ccw


def build_dyadic_cap_and_pyramid(
    json_path: Path,
    z_shift: int = 8,
    z_prec_bits: int = 128,
    zb: Fraction = Fraction(-1, 4),
) -> dict[str, Any]:
    d = json.loads(json_path.read_text(encoding="utf-8"))
    cap = va.load_cap_dict(d)
    P, Z, faces, n_rim = cap["P"], cap["Z"], cap["faces"], cap["n_rim"]
    flat_rim = bool(d.get("flat_rim", False))
    S = 1 << (z_prec_bits + z_shift)
    Zr = [
        Fraction(0) if (flat_rim and i < n_rim) else Fraction(round(z * (1 << z_prec_bits)), S)
        for i, z in enumerate(Z)
    ]
    c2 = dict(cap)
    c2["Z"] = Zr
    chk = va.check_cap_exact(c2)
    n = len(P)

    def in_rim(qx: Fraction, qy: Fraction) -> bool:
        for i in range(n_rim):
            j = (i + 1) % n_rim
            if va.det2(va.sub2(P[j], P[i]), (qx - P[i][0], qy - P[i][1])) <= 0:
                return False
        return True

    if in_rim(Fraction(0), Fraction(0)):
        xb, yb = Fraction(0), Fraction(0)
    else:
        xb = sum((P[i][0] for i in range(n_rim)), Fraction(0)) / n_rim
        yb = sum((P[i][1] for i in range(n_rim)), Fraction(0)) / n_rim
        xb = Fraction(round(xb * 16), 16)
        yb = Fraction(round(yb * 16), 16)
        assert in_rim(xb, yb), "Snapped (xb, yb) outside rim"

    pts3 = [(P[i][0], P[i][1], Zr[i]) for i in range(n)] + [(xb, yb, zb)]
    faces3 = list(faces) + [((i + 1) % n_rim, i, n) for i in range(n_rim)]
    hs = va.check_exact_3d_halfspaces_lcm(pts3, faces3)

    z_min_cap = min(Zr)
    cands_q0 = [
        (xb, yb, (z_min_cap + zb) / 2),
        (
            sum((pt[0] for pt in pts3), Fraction(0)) / len(pts3),
            sum((pt[1] for pt in pts3), Fraction(0)) / len(pts3),
            sum((pt[2] for pt in pts3), Fraction(0)) / len(pts3),
        ),
    ]
    q0 = None
    for cq in cands_q0:
        ok = True
        for a, b, c in faces3:
            nf = va.cross3(va.sub3(pts3[b], pts3[a]), va.sub3(pts3[c], pts3[a]))
            if not (va.dot3(nf, va.sub3(cq, pts3[a])) < 0):
                ok = False
                break
        if ok:
            q0 = cq
            break
    assert q0 is not None, "Failed to find interior q0"

    return {
        "name": json_path.name,
        "P": P,
        "Z": Zr,
        "faces": orient_faces_ccw(P, faces),
        "n": n,
        "n_rim": n_rim,
        "flat_rim": flat_rim,
        "fans": chk["fans"],
        "kappas": chk["kappas"],
        "pts3": pts3,
        "faces3": faces3,
        "q0": q0,
        "halfspace_checks": hs,
    }


def mine_and_trim_lrat(data: dict[str, Any], label: str, cache_path: Path) -> dict[str, Any]:
    if cache_path.exists():
        print(f"  [{label}] Loading cached LRAT from {cache_path}", flush=True)
        return json.loads(cache_path.read_text(encoding="utf-8"))

    t0 = time.time()
    n, n_rim, P, fans, kappas = data["n"], data["n_rim"], data["P"], data["fans"], data["kappas"]
    res = pal.mine_asymptotic_1piece_clauses(
        P, kappas, fans, n_rim=n_rim, allow_fans=False, use_eager=True
    )
    print(
        f"  [{label}] Pure Mode A UNSAT in {res['iters']} iters: "
        f"edges={len(res['edges'])}, fans=0 ({res['time_s']}s)",
        flush=True,
    )
    cnf = lc.CNFBuilder()
    pal.add_1piece_structural_cnf(cnf, fans, n, n_rim)
    for idx, (x, y, ins, outs) in enumerate(res["edges"]):
        lits = (
            [-cnf.var(("P", x, y))]
            + [-cnf.var(("D", z, x)) for z in ins]
            + [cnf.var(("D", u, x)) for u in outs]
        )
        cnf.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})

    proof = lc.multipass_trim_cnf(cnf, max_passes=5, try_configs=True, label=label)

    # Exact Fraction re-check of every kept edge clause
    W = res["W"]
    for k, m in zip(proof["orig_kinds"], proof["orig_meta"]):
        if k == "ovl_edge":
            x, y, ins, outs = m["x"], m["y"], m["ins"], m["outs"]
            wx = W[(x, y)]
            ins_s, outs_s = set(ins), set(outs)
            ub = sum((wx[z] for z in ins_s), Fraction(0)) + sum(
                (wx[u] for u in range(n_rim, n) if u != x and u not in ins_s and u not in outs_s and wx[u] > 0),
                Fraction(0),
            )
            assert ub < 0, f"Kept edgeScore clause failed exact check: {m}, ub={ub}"

    out = {"label": label, "source": data["name"], "proof": proof, "time_s": round(time.time() - t0, 2)}
    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text(json.dumps(out), encoding="utf-8")
    print(f"  [{label}] Saved LRAT ({cache_path.stat().st_size:,} bytes)", flush=True)
    return out


def emit_pyramid_polytope_cert(
    out_dir: Path,
    mod_prefix: str,
    namespace: str,
    pts3: list[tuple[Fraction, Fraction, Fraction]],
    faces3: list[tuple[int, int, int]],
    q0: tuple[Fraction, Fraction, Fraction],
    edge_rho_den: int,
    feat_rho_den: int,
    is_flat_cap0: bool,
) -> list[str]:
    den = 1
    for p in list(pts3) + [q0]:
        for x in p:
            den = math.lcm(den, x.denominator)
    ptsZ = [[int(x * den) for x in p] for p in pts3]
    q0Z = [int(x * den) for x in q0]

    oriented_tris = []
    for a, b, c in faces3:
        u = [ptsZ[b][k] - ptsZ[a][k] for k in range(3)]
        v = [ptsZ[c][k] - ptsZ[a][k] for k in range(3)]
        n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]]
        d = sum(n[k] * (q0Z[k] - ptsZ[a][k]) for k in range(3))
        assert d != 0
        oriented_tris.append((a, b, c) if d < 0 else (a, c, b))

    dmin_sq = None
    dmax_sq = 0
    for i in range(len(ptsZ)):
        for j in range(i + 1, len(ptsZ)):
            ds = sum((ptsZ[i][k] - ptsZ[j][k]) ** 2 for k in range(3))
            if dmin_sq is None or ds < dmin_sq:
                dmin_sq = ds
            if ds > dmax_sq:
                dmax_sq = ds
    assert dmin_sq * (edge_rho_den ** 2) >= dmax_sq, f"Edge ratio 1/{edge_rho_den} failed!"

    lhs_sq = dmax_sq
    rhs_mul = feat_rho_den * feat_rho_den
    for a, b, c in oriented_tris:
        for i, j in ((a, b), (b, c), (c, a)):
            if not (i < j):
                continue
            pu, pw = ptsZ[i], ptsZ[j]
            dv = [pw[k] - pu[k] for k in range(3)]
            len_sq = sum(x * x for x in dv)
            for v_idx, pv in enumerate(ptsZ):
                if v_idx == i or v_idx == j:
                    continue
                rv = [pv[k] - pu[k] for k in range(3)]
                proj = sum(rv[k] * dv[k] for k in range(3))
                if proj <= 0:
                    assert lhs_sq <= rhs_mul * sum(x * x for x in rv)
                elif len_sq <= proj:
                    assert lhs_sq <= rhs_mul * sum((pv[k] - pw[k]) ** 2 for k in range(3))
                else:
                    cr = [
                        rv[1] * dv[2] - rv[2] * dv[1],
                        rv[2] * dv[0] - rv[0] * dv[2],
                        rv[0] * dv[1] - rv[1] * dv[0],
                    ]
                    assert lhs_sq * len_sq <= rhs_mul * sum(x * x for x in cr)

    n_tris = len(oriented_tris)
    mid = n_tris // 2
    vmap_str = ", ".join(str(i) for i in range(57))

    lines = [
        "module",
        "",
        "public import Durer.Polytope",
        "public import Durer.FeatureSize",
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
        f"theorem hPyrEdgeRatio : checkEdgeRatio pyrMesh.verts {dmin_sq} {dmax_sq} 1 {edge_rho_den} = true := by decide +kernel",
        f"theorem hPyrDiamSq : checkDiamSqLE pyrMesh.verts {dmax_sq} = true := by decide +kernel",
        f"lemma hPyrFeat0 : checkFeatureSizeSlice pyrMesh.verts (pyrMesh.tris.take {mid}) {dmax_sq} 1 {feat_rho_den} = true := by decide +kernel",
        f"lemma hPyrFeat1 : checkFeatureSizeSlice pyrMesh.verts (pyrMesh.tris.drop {mid}) {dmax_sq} 1 {feat_rho_den} = true := by decide +kernel",
        "",
        "theorem hPyrFeat : ∀ t ∈ pyrMesh.tris,",
        f"    (t.1 < t.2.1 → checkEdgeFeatureAllVerts pyrMesh.verts (pyrMesh.ptZ t.1) (pyrMesh.ptZ t.2.1) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) ∧",
        f"    (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts pyrMesh.verts (pyrMesh.ptZ t.2.1) (pyrMesh.ptZ t.2.2) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) ∧",
        f"    (t.2.2 < t.1 → checkEdgeFeatureAllVerts pyrMesh.verts (pyrMesh.ptZ t.2.2) (pyrMesh.ptZ t.1) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) := by",
        "  intro t ht",
        f"  rw [← List.take_append_drop {mid} pyrMesh.tris] at ht",
        "  rcases List.mem_append.mp ht with h0 | h1",
        f"  · exact checkFeatureSizeSlice_spec pyrMesh _ {dmax_sq} 1 {feat_rho_den} hPyrFeat0 t h0",
        f"  · exact checkFeatureSizeSlice_spec pyrMesh _ {dmax_sq} 1 {feat_rho_den} hPyrFeat1 t h1",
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
    (out_dir / "PolytopeCert.lean").write_text("\n".join(lines) + "\n", encoding="utf-8")
    return [f"{mod_prefix}.PolytopeCert"]


def main() -> None:
    CHAMP_DIR.mkdir(parents=True, exist_ok=True)
    build_order: list[str] = []

    print("=== Building Cap57TwinPeak (12-rim 1/71 + 3-rim flat-rim 1/123) ===", flush=True)
    d12 = build_dyadic_cap_and_pyramid(
        CHAMPIONS_DIR / "cap_57v_12rim_tp7_max_feature.json", z_shift=16, z_prec_bits=96, zb=Fraction(-1, 2)
    )
    l12 = mine_and_trim_lrat(d12, "cap57_tp7_12rim", OUT_DIR / "cap57_tp7_12rim_lrat.json")

    d3 = build_dyadic_cap_and_pyramid(
        CHAMPIONS_DIR / "cap_57v_3rim_tp7_flatrim_max_feature.json", z_prec_bits=128
    )
    l3 = mine_and_trim_lrat(d3, "cap57_tp7_3rim", OUT_DIR / "cap57_tp7_3rim_lrat.json")

    bo12 = emit_cap_modules(
        out_dir=str(CHAMP_DIR / "MaxFeature12Rim"),
        mod_prefix="Durer.Champions.Cap57TwinPeak.MaxFeature12Rim",
        namespace="Durer.Champions.Cap57TwinPeak.MaxFeature12Rim",
        A=1, B=1, n=57, n_rim=12, faces=d12["faces"], P=d12["P"], Z=d12["Z"], proof=l12["proof"],
        frame_expr="CapFrame.vertical",
    )
    bo12_poly = emit_pyramid_polytope_cert(
        out_dir=CHAMP_DIR / "MaxFeature12Rim",
        mod_prefix="Durer.Champions.Cap57TwinPeak.MaxFeature12Rim",
        namespace="Durer.Champions.Cap57TwinPeak.MaxFeature12Rim",
        pts3=d12["pts3"], faces3=d12["faces3"], q0=d12["q0"],
        edge_rho_den=47, feat_rho_den=71, is_flat_cap0=False,
    )
    build_order.extend(bo12 + bo12_poly)

    bo3 = emit_cap_modules(
        out_dir=str(CHAMP_DIR / "FlatRim3Rim"),
        mod_prefix="Durer.Champions.Cap57TwinPeak.FlatRim3Rim",
        namespace="Durer.Champions.Cap57TwinPeak.FlatRim3Rim",
        A=1, B=1, n=57, n_rim=3, faces=d3["faces"], P=d3["P"], Z=d3["Z"], proof=l3["proof"],
        frame_expr="CapFrame.vertical",
    )
    bo3_poly = emit_pyramid_polytope_cert(
        out_dir=CHAMP_DIR / "FlatRim3Rim",
        mod_prefix="Durer.Champions.Cap57TwinPeak.FlatRim3Rim",
        namespace="Durer.Champions.Cap57TwinPeak.FlatRim3Rim",
        pts3=d3["pts3"], faces3=d3["faces3"], q0=d3["q0"],
        edge_rho_den=86, feat_rho_den=123, is_flat_cap0=True,
    )
    build_order.extend(bo3 + bo3_poly)

    top_lean = """module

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
      MaxFeature12Rim.hPyrStruct MaxFeature12Rim.hPyrConv MaxFeature12Rim.hPyrDiamSq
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
      FlatRim3Rim.hPyrStruct FlatRim3Rim.hPyrConv FlatRim3Rim.hPyrDiamSq FlatRim3Rim.hPyrFeat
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
"""
    (LEAN_DIR / "Durer" / "Champions" / "Cap57TwinPeak.lean").write_text(top_lean, encoding="utf-8")
    build_order.append("Durer.Champions.Cap57TwinPeak")
    (CHAMP_DIR / "build_order.txt").write_text("\n".join(build_order) + "\n", encoding="utf-8")
    print(f"Done! Generated {len(build_order)} modules for Durer.Champions.Cap57TwinPeak.", flush=True)


if __name__ == "__main__":
    main()
