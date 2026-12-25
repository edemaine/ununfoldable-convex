"""Generate `Durer.Champions.Tet70Faces78` Lean 4 formalization.

Formalizes the 70-vertex, 78-face (28 triangles, 42 quads, 8 pentagons), 146-edge
finite-Z non-triangulated ununfoldable convex polyhedron:
  - Strong Cap 0 (`28v`, 3-rim, `29` polys = `51` fan tris, `22` flat diagonals) &
    half-turn image Cap 1: Mode A+B pure-RUP LRAT (`64,353` hints, `1,974` orig,
    `4,226` derived, `1` fan).
  - Weak Cap 2 + quad guard `g2` (`13v`, 5-rim, `11` polys = `19` fan tris, `8` flat
    diagonals) & half-turn image Cap 3 + `g3`: `Ival 160` overlapping dual-path
    certificates at `s = 0` lifted continuously + pure-RUP LRAT (`495` hints,
    `75` orig, `96` derived).

Proves:
  - `tet70_faces78_counterexample`
  - `not_generalDurerConjecture_by_tet70_faces78 : ¬ Durer.GeneralDurerConjecture`
with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, and ONLY standard axioms
`[propext, Classical.choice, Quot.sound]`.
"""

import json
import math
import os
from collections import deque
from fractions import Fraction as F

import asym_lean_gen as alg
import export_tet70_zerodeg3_lean as et70

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.path.join(ROOT, "lean")
BUNDLE_PATH = os.path.join(LEAN_DIR, "scripts", "out", "tet70_faces78_lrat.json")
CHAMP_DIR = os.path.join(LEAN_DIR, "Durer", "Champions", "Tet70Faces78")
P_IVAL = 200


def poly_fan_tris(poly: list[int]) -> list[tuple[int, int, int]]:
    return [(poly[0], poly[j], poly[j + 1]) for j in range(1, len(poly) - 1)]


def compute_poly_dual_tree(polys: list[list[int]]) -> list[tuple[int, int]]:
    m = len(polys)
    sets = [set(p) for p in polys]
    adj = [[] for _ in range(m)]
    for i in range(m):
        for j in range(i + 1, m):
            if len(sets[i] & sets[j]) >= 2:
                adj[i].append(j)
                adj[j].append(i)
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
    assert all(d >= 0 for d in dep), "Disconnected polygon dual graph!"
    return [(par[i], dep[i]) for i in range(m)]


def compute_owner(polys: list[list[int]], faces: list[tuple[int, int, int]]) -> list[int]:
    tri_to_poly = {}
    for pi, poly in enumerate(polys):
        for t in poly_fan_tris(poly):
            tri_to_poly[frozenset(t)] = pi
    owners = []
    for f in faces:
        key = frozenset(f)
        assert key in tri_to_poly, f"Face {f} not in any polygon fan!"
        owners.append(tri_to_poly[key])
    return owners


def emit_strong_modules(strong_dir: str, bundle: dict) -> list[str]:
    os.makedirs(strong_dir, exist_ok=True)
    mod_prefix = "Durer.Champions.Tet70Faces78.Strong"
    namespace = mod_prefix
    A, B = 1, 1
    n, n_rim = 28, 3
    P = [(F(p[0]), F(p[1])) for p in bundle["PR0"]]
    Z = [F(z) for z in bundle["ZR0"]]
    faces = [tuple(int(x) for x in f) for f in bundle["c0_faces"]]
    polys = [[int(x) for x in poly] for poly in bundle["polys0_loc"]]
    flat_edges = [tuple(int(x) for x in e) for e in bundle["c0_flat_edges"]]
    proof = bundle["strong_proof"]

    n_faces = len(faces)
    n_polys = len(polys)
    owners = compute_owner(polys, faces)

    int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep = alg.compute_cap_combinatorics(n, n_rim, faces)
    grads, kaps, kap_dens = alg.compute_grads_kappas(n, n_rim, faces, P, Z, nbrs, leftF)
    fan_specs, fan_index = alg.reconstruct_fan_specs(A, B, n, n_rim, faces, P, kaps, nbrs, leftF, proof)
    p_scale, kap_scale, edge_scale, px_arr, py_arr, kap_arr, lo_table = alg.compute_edge_w_lo(
        A, B, n, n_rim, P, kaps, proof
    )

    # Polygon gradients: match the first fan triangle of each polygon!
    poly_grads = []
    for pi, poly in enumerate(polys):
        t0 = frozenset((poly[0], poly[1], poly[2]))
        fi = next(i for i, f in enumerate(faces) if frozenset(f) == t0)
        g = grads[fi]
        # Verify exact coplanarity on all vertices of poly
        v0 = poly[0]
        for v in poly:
            assert Z[v] - Z[v0] == g[0] * (P[v][0] - P[v0][0]) + g[1] * (P[v][1] - P[v0][1])
        poly_grads.append(g)

    build_order: list[str] = []
    n_fans = len(fan_specs)

    # 1. Strong/Data.lean
    data_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        f"@[expose] def capFacesList : List (Fin {n} × Fin {n} × Fin {n}) := [",
    ]
    for i, (a, b, c) in enumerate(faces):
        sep = "," if i + 1 < n_faces else ""
        data_lines.append(f"  ({a}, {b}, {c}){sep}")
    data_lines.extend(["]", "", f"@[expose] def capIntEdgesList : List (Fin {n} × Fin {n}) := ["])
    for i, (u, v) in enumerate(int_edges):
        sep = "," if i + 1 < len(int_edges) else ""
        data_lines.append(f"  ({u}, {v}){sep}")
    data_lines.extend(["]", "", f"@[expose] def capParRim (u : Fin {n}) : Fin {n} :=", "  match u.val with"])
    for u in range(n):
        data_lines.append(f"  | {u} => ⟨{rim_par[u]}, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.extend(["", f"@[expose] def capDepRim (u : Fin {n}) : ℕ :=", "  match u.val with"])
    for u in range(n):
        data_lines.append(f"  | {u} => {rim_dep[u]}")
    data_lines.append("  | _ => 0")
    data_lines.extend(["", f"@[expose] def capDualPar (f : Fin {n_faces}) : Fin {n_faces} :=", "  match f.val with"])
    for f in range(n_faces):
        data_lines.append(f"  | {f} => ⟨{dual_par[f]}, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.extend(["", f"@[expose] def capDualDep (f : Fin {n_faces}) : ℕ :=", "  match f.val with"])
    for f in range(n_faces):
        data_lines.append(f"  | {f} => {dual_dep[f]}")
    data_lines.append("  | _ => 0")
    data_lines.extend([
        "",
        f"private lemma cap_rim_step_ok : ∀ u : Fin {n}, {n_rim} ≤ u.val →",
        "    primalAdj capIntEdgesList u (capParRim u) ∧ capDepRim (capParRim u) < capDepRim u := by",
        f"  have hc : (List.finRange {n}).all (fun u : Fin {n} =>",
        f"    if u.val < {n_rim} then true else",
        "    capIntEdgesList.any (fun e => (e.1 == u && e.2 == capParRim u) || (e.1 == capParRim u && e.2 == u)) &&",
        "    decide (capDepRim (capParRim u) < capDepRim u)) = true := by decide +kernel",
        "  intro u hu",
        "  have h := List.all_eq_true.mp hc u (List.mem_finRange u)",
        "  simp only [Nat.not_lt.mpr hu, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,",
        "    beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨e, he, hmatch⟩, hlt⟩ := h",
        "  refine ⟨?_, hlt⟩",
        "  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩",
        "  · have he' : e = (u, capParRim u) := Prod.ext h1 h2; exact Or.inl (he' ▸ he)",
        "  · have he' : e = (capParRim u, u) := Prod.ext h1 h2; exact Or.inr (he' ▸ he)",
        "",
        f"private lemma cap_int_connected_aux : ∀ k (u : Fin {n}), capDepRim u ≤ k →",
        f"    ∃ r : Fin {n}, r.val < {n_rim} ∧ Relation.ReflTransGen (primalAdj capIntEdgesList) u r := by",
        "  intro k; induction k with",
        "  | zero =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · exfalso; have ⟨_, hlt⟩ := cap_rim_step_ok u (Nat.le_of_not_lt hr); omega",
        "  | succ k ih =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · have ⟨hadj, hlt⟩ := cap_rim_step_ok u (Nat.le_of_not_lt hr)",
        "      obtain ⟨r, hr_lt, hpath⟩ := ih (capParRim u) (by omega)",
        "      exact ⟨r, hr_lt, Relation.ReflTransGen.head hadj hpath⟩",
        "",
        f"private lemma cap_dual_step_ok : ∀ f : Fin {n_faces}, f.val ≠ 0 →",
        "    dualAdj capFacesList capIntEdgesList f (capDualPar f) ∧ capDualDep (capDualPar f) < capDualDep f := by",
        f"  have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} =>",
        "    if f.val == 0 then true else",
        "    let g := capDualPar f",
        "    (f != g) &&",
        "    capIntEdgesList.any (fun e =>",
        "      let f1 := capFacesList[f]; let f2 := capFacesList[g]",
        "      ((e.1 == f1.1 || e.1 == f1.2.1 || e.1 == f1.2.2) && (e.2 == f1.1 || e.2 == f1.2.1 || e.2 == f1.2.2)) &&",
        "      ((e.1 == f2.1 || e.1 == f2.2.1 || e.1 == f2.2.2) && (e.2 == f2.1 || e.2 == f2.2.1 || e.2 == f2.2.2))) &&",
        "    decide (capDualDep g < capDualDep f)) = true := by decide +kernel",
        "  intro f hf",
        "  have h := List.all_eq_true.mp hc f (List.mem_finRange f)",
        "  have hf0 : (f.val == 0) = false := beq_false_of_ne hf",
        "  simp only [hf0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,",
        "    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨hne, e, he, ⟨h11, h12⟩, ⟨h21, h22⟩⟩, hlt⟩ := h",
        f"  have hmem : ∀ {{v : Fin {n}}} {{f : Fin {n} × Fin {n} × Fin {n}}},",
        "      ((v = f.1 ∨ v = f.2.1) ∨ v = f.2.2) → memFace v f := by",
        "    intro v f hm; unfold memFace; rcases hm with (h | h) | h",
        "    · exact Or.inl h",
        "    · exact Or.inr (Or.inl h)",
        "    · exact Or.inr (Or.inr h)",
        "  exact ⟨⟨hne, e, he, ⟨hmem h11, hmem h12⟩, ⟨hmem h21, hmem h22⟩⟩, hlt⟩",
        "",
        f"private lemma cap_dual_to_zero : ∀ k (f : Fin {n_faces}), capDualDep f ≤ k →",
        "    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) f ⟨0, by decide⟩ := by",
        "  intro k; induction k with",
        "  | zero =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · exfalso; have ⟨_, hlt⟩ := cap_dual_step_ok f h0; omega",
        "  | succ k ih =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · have ⟨hadj, hlt⟩ := cap_dual_step_ok f h0",
        "      exact Relation.ReflTransGen.head hadj (ih (capDualPar f) (by omega))",
        "",
        f"private lemma cap_dual_symm {{i j : Fin {n_faces}}} (h : dualAdj capFacesList capIntEdgesList i j) :",
        "    dualAdj capFacesList capIntEdgesList j i := by",
        "  rcases h with ⟨hne, e, he, h1, h2⟩; exact ⟨hne.symm, e, he, h2, h1⟩",
        "",
        f"private lemma cap_dual_rtg_symm {{a b : Fin {n_faces}}}",
        "    (h : Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) a b) :",
        "    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) b a := by",
        "  induction h with",
        "  | refl => exact Relation.ReflTransGen.refl",
        "  | @tail _ c _ hbc ih => exact Relation.ReflTransGen.head (cap_dual_symm hbc) ih",
        "",
        "@[expose] def capC : CapComplex where",
        f"  n := {n}",
        f"  nRim := {n_rim}",
        "  faces := capFacesList",
        "  intEdges := capIntEdgesList",
        "  nRim_ge := by decide",
        "  nRim_le := by decide",
        "  faces_nonempty := by decide",
        "  euler := by decide +kernel",
        "  intEdges_lt := capIntEdgesLt_sound capIntEdgesList (by decide +kernel)",
        "  intEdges_nodup := capIntEdgesNodup_sound capIntEdgesList (by decide +kernel)",
        "  edge_two_faces := capEdgeTwoFaces_sound capFacesList capIntEdgesList (by decide +kernel)",
        f"  intVert_two_edges_in_face := capIntVertTwoEdges_sound {n} {n_rim} capFacesList capIntEdgesList (by decide +kernel)",
        "  int_connected_to_rim := fun v => by",
        f"    have hle : (List.finRange {n}).all (fun u : Fin {n} => decide (capDepRim u ≤ {n})) = true := by decide +kernel",
        f"    exact cap_int_connected_aux {n} v (of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_finRange v)))",
        "  dual_connected := fun i j => by",
        f"    have hle : (List.finRange {n_faces}).all (fun f : Fin {n_faces} => decide (capDualDep f ≤ {n_faces})) = true := by decide +kernel",
        f"    have hi := cap_dual_to_zero {n_faces} i (of_decide_eq_true (List.all_eq_true.mp hle i (List.mem_finRange i)))",
        f"    have hj := cap_dual_to_zero {n_faces} j (of_decide_eq_true (List.all_eq_true.mp hle j (List.mem_finRange j)))",
        "    exact hi.trans (cap_dual_rtg_symm hj)",
        "",
    ])

    # Polygonal cap metadata!
    data_lines.append("@[expose] def capPolys : List (List (Fin capC.n)) := [")
    for pi, poly in enumerate(polys):
        sep = "," if pi + 1 < n_polys else ""
        vs = ", ".join(f"⟨{v}, by decide⟩" for v in poly)
        data_lines.append(f"  [{vs}]{sep}")
    data_lines.extend(["]", "", "@[expose] def capOwner (fi : capC.FaceIdx) : Fin capPolys.length :=", "  match fi.val with"])
    for fi, pi in enumerate(owners):
        data_lines.append(f"  | {fi} => ⟨{pi}, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.extend(["", "@[expose] def capFlatEdges : List (Fin capC.n × Fin capC.n) := ["])
    for i, (u, v) in enumerate(flat_edges):
        sep = "," if i + 1 < len(flat_edges) else ""
        data_lines.append(f"  (⟨{u}, by decide⟩, ⟨{v}, by decide⟩){sep}")
    data_lines.extend(["]", "", "@[expose] def capPolyGrad (p : Fin capPolys.length) : RawRat × RawRat :=", "  match p.val with"])
    for pi, g in enumerate(poly_grads):
        data_lines.append(f"  | {pi} => ({alg.rawrat_lit(g[0])}, {alg.rawrat_lit(g[1])})")
    data_lines.append("  | _ => ((0, 1), (0, 1))")
    data_lines.append("")

    # PR, ZR, gradR, kapR, kapDen, nbrs, leftF, edgeWLo, fanSpecs, varOf
    data_lines.extend([f"@[expose] def capPR (v : Fin {n}) : RawRat × RawRat :=", "  match v.val with"])
    for v in range(n):
        data_lines.append(f"  | {v} => ({alg.rawrat_lit(P[v][0])}, {alg.rawrat_lit(P[v][1])})")
    data_lines.append("  | _ => ((0, 1), (0, 1))")
    data_lines.extend(["", f"@[expose] def capZR (v : Fin {n}) : RawRat :=", "  match v.val with"])
    for v in range(n):
        data_lines.append(f"  | {v} => {alg.rawrat_lit(Z[v])}")
    data_lines.append("  | _ => (0, 1)")
    data_lines.extend(["", f"@[expose] def capGradR (fi : Fin {n_faces}) : RawRat × RawRat :=", "  match fi.val with"])
    for fi in range(n_faces):
        data_lines.append(f"  | {fi} => ({alg.rawrat_lit(grads[fi][0])}, {alg.rawrat_lit(grads[fi][1])})")
    data_lines.append("  | _ => ((0, 1), (0, 1))")
    data_lines.extend(["", f"@[expose] def capKapR (v : Fin {n}) : RawRat :=", "  match v.val with"])
    for v in range(n):
        data_lines.append(f"  | {v} => {alg.rawrat_lit(kaps[v])}")
    data_lines.append("  | _ => (0, 1)")
    data_lines.extend(["", f"@[expose] def capKapDen (v : Fin {n}) : ℕ :=", "  match v.val with"])
    for v in range(n):
        data_lines.append(f"  | {v} => {kap_dens[v]}")
    data_lines.append("  | _ => 1")
    data_lines.extend(["", f"@[expose] def capNbrs (v : Fin {n}) : List (Fin {n}) :=", "  match v.val with"])
    for v in range(n):
        nb_str = ", ".join(str(w) for w in nbrs[v])
        data_lines.append(f"  | {v} => [{nb_str}]")
    data_lines.append("  | _ => []")
    data_lines.extend(["", f"@[expose] def capLeftF (a b : Fin {n}) : Fin {n_faces} :=", "  match a.val with"])
    for a in range(n):
        branches = " ".join(f"| {b} => ⟨{leftF[(a, b)]}, by decide⟩" for b in nbrs[a])
        data_lines.append(f"  | {a} => match b.val with {branches} | _ => ⟨0, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.extend([
        "",
        f"@[expose] def capPScale : ℕ := {p_scale}",
        f"@[expose] def capKapScale : ℕ := {kap_scale}",
        f"@[expose] def capEdgeScale : ℕ := {edge_scale}",
        "",
    ])
    for fname, arr in [("capPx", px_arr), ("capPy", py_arr), ("capKap", kap_arr)]:
        data_lines.append(f"@[expose] def {fname} (v : Fin {n}) : ℤ :=")
        data_lines.append("  match v.val with")
        for v in range(n):
            data_lines.append(f"  | {v} => {arr[v]}")
        data_lines.append("  | _ => 0")
        data_lines.append("")
    by_x: dict[int, list[tuple[int, list[int]]]] = {}
    for (x, y), ws in sorted(lo_table.items()):
        by_x.setdefault(x, []).append((y, ws))
    for x, ylist in sorted(by_x.items()):
        data_lines.append(f"@[expose] def capEdgeWLo_{x} (y : ℕ) : Option (List ℤ) :=")
        data_lines.append("  match y with")
        for y, ws in ylist:
            ws_str = ", ".join(str(w) for w in ws)
            data_lines.append(f"  | {y} => some [{ws_str}]")
        data_lines.append("  | _ => none")
        data_lines.append("")
    data_lines.extend([f"@[expose] def capEdgeWLo (x y : Fin {n}) : Option (List ℤ) :=", "  match x.val with"])
    for x in sorted(by_x.keys()):
        data_lines.append(f"  | {x} => capEdgeWLo_{x} y.val")
    data_lines.extend(["  | _ => none", "", f"@[expose] def capNFans : ℕ := {n_fans}", ""])
    if n_fans == 0:
        data_lines.append("@[expose] def capFanSpecs : Fin capNFans → FanSpecData capC := fun fi => Fin.elim0 fi")
    else:
        data_lines.append(f"@[expose] def capFanSpecs (fi : Fin {n_fans}) : FanSpecData capC :=")
        data_lines.append("  match fi.val with")
        first_spec_lit = ""
        for fi, fs in enumerate(fan_specs):
            arc_s = ", ".join(f"⟨{u}, by decide⟩" for u in fs["arc"])
            rest_s = ", ".join(f"⟨{u}, by decide⟩" for u in fs["rest"])
            c1_s = ", ".join(str(c) for c in fs["c1Lo"])
            c2_s = ", ".join(str(c) for c in fs["c2Lo"])
            spec_lit = (
                f"{{ v := ⟨{fs['v']}, by decide⟩, fB := ⟨{fs['fB']}, by decide⟩, "
                f"fA := ⟨{fs['fA']}, by decide⟩, arc := [{arc_s}], rest := [{rest_s}], "
                f"r1Idx := ⟨{fs['r1Idx']}, by decide⟩, r2Idx := ⟨{fs['r2Idx']}, by decide⟩, "
                f"fanScale := {fs['fanScale']}, c1Lo := [{c1_s}], c2Lo := [{c2_s}] }}"
            )
            if fi == 0:
                first_spec_lit = spec_lit
            data_lines.append(f"  | {fi} => {spec_lit}")
        data_lines.append(f"  | _ => {first_spec_lit}")
    data_lines.append("")

    vt = proof["var_table"]
    var_elems = ["none"]
    for e in vt:
        if e[0] == "P":
            var_elems.append(f"some (.varP ⟨{int(e[1])}, by decide⟩ ⟨{int(e[2])}, by decide⟩)")
        elif e[0] == "D":
            var_elems.append(f"some (.varD ⟨{int(e[1])}, by decide⟩ ⟨{int(e[2])}, by decide⟩)")
        elif e[0] == "PA":
            fi = fan_index[(int(e[1]), int(e[2]), int(e[3]))]
            var_elems.append(f"some (.varPA ⟨{fi}, by decide⟩)")
        elif e[0] == "FA":
            fi = fan_index[(int(e[1]), int(e[2]), int(e[3]))]
            var_elems.append(f"some (.varFA ⟨{fi}, by decide⟩ ⟨{int(e[4])}, by decide⟩)")
        else:
            raise ValueError(f"Unknown var_table entry: {e}")

    chunk_sz = 400
    v_parts = []
    for ci in range(0, len(var_elems), chunk_sz):
        part = var_elems[ci:ci + chunk_sz]
        pname = f"capVarList_{ci // chunk_sz}"
        v_parts.append(pname)
        data_lines.append(f"@[expose] def {pname} : List (Option (AsymVar capC capNFans)) := [")
        for j, el in enumerate(part):
            sep = "," if j + 1 < len(part) else ""
            data_lines.append(f"  {el}{sep}")
        data_lines.extend(["]", ""])
    data_lines.extend([
        "@[expose] def capVarTree : BitTree (Option (AsymVar capC capNFans)) :=",
        f"  BitTree.ofList ({' ++ '.join(v_parts)})",
        "",
        "@[expose] def capVarOf (vid : ℕ) : Option (AsymVar capC capNFans) := capVarTree.getD vid none",
        "",
        f"end {namespace}",
        "",
        "end",
    ])
    alg.write_if_changed(os.path.join(strong_dir, "Data.lean"), "\n".join(data_lines) + "\n")
    build_order.append(f"{mod_prefix}.Data")

    # 2. Strong/GeomCert.lean
    geom_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
        f"public import {mod_prefix}.Data",
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxHeartbeats 1000000",
        "",
        "lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel",
        "lemma hDist : checkPRDistinct capPR = true := by decide +kernel",
        "lemma hPos : checkFacesPosRaw capC capPR = true := by decide +kernel",
        "lemma hFDist : checkCapFacesDistinct capC = true := by decide +kernel",
        "lemma hShared : checkCapSharedEdgesInt capC = true := by decide +kernel",
        "lemma hOpp : checkEdgeOppOrient capC = true := by decide +kernel",
        "",
        "@[expose] noncomputable def capAC : AsymptoticCap :=",
        f"  ofAnisoRatCap {A} {B} (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp",
        "",
        "lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by decide +kernel",
        "lemma hNbrs : checkNbrs capC capNbrs = true := by decide +kernel",
        "lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := by decide +kernel",
        "lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by decide +kernel",
        "lemma hCoordKapBnd : checkCoordKapFloor capPScale capKapScale capC capPR capKapR capPx capPy capKap = true := by decide +kernel",
        "lemma hPolyComb : checkPolygonalCapComb capC capPolys capOwner capFlatEdges = true := by decide +kernel",
        "lemma hPolyGeom : checkCap0PolysGeomRaw capC capPR capZR capPolys capPolyGrad = true := by decide +kernel",
        "",
    ]
    active_per_x = [len(by_x.get(x, [])) for x in range(n)]
    eslices = []
    cur_lo = 0
    cur_cnt = 0
    for x in range(n):
        if cur_cnt > 0 and cur_cnt + active_per_x[x] > 50:
            eslices.append((cur_lo, x))
            cur_lo = x
            cur_cnt = 0
        cur_cnt += active_per_x[x]
    if cur_lo < n:
        eslices.append((cur_lo, n))
    for si, (xlo, xhi) in enumerate(eslices):
        geom_lines.append(
            f"private lemma hEdgeW_{si} : checkEdgeWLoSliceInt {A} {B} capEdgeScale capPScale capKapScale capC "
            f"capPx capPy capKap capEdgeWLo {xlo} {xhi} = true := by decide +kernel"
        )
    geom_lines.extend([
        "",
        "theorem hEdgeW : ∀ (x y : Fin capC.n) (ws : List ℤ), capEdgeWLo x y = some ws →",
        "    ws.length = capC.n ∧ ∀ z : Fin capC.n, capC.nRim ≤ z.val → z ≠ x →",
        "      RawRat.leB (ws.getD z.val 0, capEdgeScale)",
        f"        (RawRat.mul (capKapR z) (dot2AnisoRaw {A} {B} (sub2Raw (capPR z) (capPR x)) (sub2Raw (capPR y) (capPR x)))) = true := by",
        "  intro x y ws hxy",
    ])
    for si, (xlo, xhi) in enumerate(eslices):
        if si + 1 < len(eslices):
            geom_lines.append(f"  by_cases h{si} : x.val < {xhi}")
            geom_lines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) h{si} hxy")
        else:
            geom_lines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) x.isLt hxy")
    geom_lines.append("")
    if n_fans == 0:
        geom_lines.append(f"lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := fun fi => Fin.elim0 fi")
    else:
        geom_lines.extend([
            f"lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := by",
            f"  have hc : (List.finRange capNFans).all (fun fi => checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi)) = true := by decide +kernel",
            "  exact fun fi => List.all_eq_true.mp hc fi (List.mem_finRange fi)",
        ])
    geom_lines.extend(["", f"end {namespace}", "", "end"])
    alg.write_if_changed(os.path.join(strong_dir, "GeomCert.lean"), "\n".join(geom_lines) + "\n")
    build_order.append(f"{mod_prefix}.GeomCert")

    # 3. Strong/Clauses*.lean
    all_clauses = proof["orig_clauses_lrat"] + proof["derived_clauses_lrat"]
    packed_clauses = [alg.pack_clause(cl) for cl in all_clauses]
    n_orig = len(proof["orig_clauses_lrat"])
    n_total = len(packed_clauses)
    assert all_clauses[-1] == []

    clauses_per_file = 12000
    sub_ctree_size = 384
    cl_submods = []
    for file_idx, start in enumerate(range(0, n_total, clauses_per_file)):
        end = min(start + clauses_per_file, n_total)
        sub_name = f"Clauses{file_idx}"
        cl_submods.append((sub_name, start, end))
        cl_lines = [
            "module", "", "public import Durer.Lrat", "", "public section", "",
            f"namespace {namespace}", "", "open Durer.Cert", "",
            "set_option maxHeartbeats 2000000", "", "set_option maxRecDepth 2000", "",
        ]
        sub_trees = []
        for t_idx, s0 in enumerate(range(start, end, sub_ctree_size)):
            e0 = min(s0 + sub_ctree_size, end)
            tname = f"ctree_{file_idx}_{t_idx}"
            sub_trees.append((tname, s0, e0))
            cl_lines.append(f"@[expose] def {tname} : CTree := {alg.build_ctree_expr(packed_clauses[s0:e0], s0)}")
            cl_lines.append("")
        cl_lines.append(f"@[expose] def clauseTree_{file_idx} : CTree := {alg.build_ctree_from_names(sub_trees)}")
        cl_lines.extend(["", f"end {namespace}", "", "end"])
        alg.write_if_changed(os.path.join(strong_dir, f"{sub_name}.lean"), "\n".join(cl_lines) + "\n")
        build_order.append(f"{mod_prefix}.{sub_name}")

    cl_top = ["module", "", "public import Durer.Lrat"]
    for sub_name, _, _ in cl_submods:
        cl_top.append(f"public import {mod_prefix}.{sub_name}")
    cl_top.extend([
        "", "public section", "", f"namespace {namespace}", "", "open Durer.Cert", "",
        f"@[expose] def nOrig : Nat := {n_orig}",
        f"@[expose] def nTotal : Nat := {n_total}", "",
        f"@[expose] def clauseTree : CTree := {alg.build_ctree_from_names([(f'clauseTree_{i}', s, e) for i, (_, s, e) in enumerate(cl_submods)])}", "",
        "@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get", "",
        "theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel", "",
        f"end {namespace}", "", "end",
    ])
    alg.write_if_changed(os.path.join(strong_dir, "Clauses.lean"), "\n".join(cl_top) + "\n")
    build_order.append(f"{mod_prefix}.Clauses")

    # 4. Strong/OrigCert*.lean (using checkPolyOrigRange with capFlatEdges!)
    orig_kinds = proof["orig_kinds"]
    def _clause_cost(i: int) -> int:
        k = orig_kinds[i]
        if k.startswith("ovl_"):
            return 10
        if k == "struct_P_alo":
            return 12
        return 1

    sub_ranges: list[tuple[int, int]] = []
    cur_s, cur_c = 0, 0
    for i in range(n_orig):
        w = _clause_cost(i)
        if i > cur_s and cur_c + w > 400:
            sub_ranges.append((cur_s, i - cur_s))
            cur_s, cur_c = i, 0
        cur_c += w
    if cur_s < n_orig:
        sub_ranges.append((cur_s, n_orig - cur_s))

    orig_shards = []
    subs_per_file = 6
    for oi, si0 in enumerate(range(0, len(sub_ranges), subs_per_file)):
        group = sub_ranges[si0:si0 + subs_per_file]
        start = group[0][0]
        count = sum(c for _, c in group)
        sname = f"OrigCert{oi}"
        orig_shards.append((sname, start, count))
        olines = [
            "module", "",
            "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
            f"public import {mod_prefix}.Data",
            f"public import {mod_prefix}.Clauses",
            "", "public section", "", f"namespace {namespace}", "",
            "open Durer.AsymptoticCapBridge", "",
        ]
        if len(group) == 1:
            olines.extend([
                f"theorem hOrigChunk_{oi} :",
                f"    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB {start} {count} = true := by",
                "  decide +kernel",
            ])
        else:
            olines.extend([
                "private lemma checkPolyOrigRange_cat (s c1 c2 : ℕ)",
                "    (h1 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB s c1 = true)",
                "    (h2 : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB (s + c1) c2 = true) :",
                "    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB s (c1 + c2) = true := by",
                "  induction c1 generalizing s with",
                "  | zero => simpa using h2",
                "  | succ k ih =>",
                "    rw [Nat.succ_add]",
                "    simp only [checkPolyOrigRange, Bool.and_eq_true] at h1 ⊢",
                "    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩",
                "",
            ])
            for gi, (gs, gc) in enumerate(group):
                olines.append(
                    f"private lemma hSub_{oi}_{gi} : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB {gs} {gc} = true := by decide +kernel"
                )
            olines.extend([
                "",
                f"theorem hOrigChunk_{oi} :",
                f"    checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB {start} {count} = true := by",
                f"  have h0 := hSub_{oi}_0",
            ])
            acc_len = group[0][1]
            for gi in range(1, len(group)):
                gc = group[gi][1]
                olines.append(
                    f"  have h{gi} : checkPolyOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB {start} {acc_len + gc} = true :="
                )
                olines.append(
                    f"    checkPolyOrigRange_cat {start} {acc_len} {gc} h{gi - 1} hSub_{oi}_{gi}"
                )
                acc_len += gc
            olines.append(f"  exact h{len(group) - 1}")
        olines.extend(["", f"end {namespace}", "", "end"])
        alg.write_if_changed(os.path.join(strong_dir, f"{sname}.lean"), "\n".join(olines) + "\n")
        build_order.append(f"{mod_prefix}.{sname}")

    # 5. Strong/Replay*.lean (<= 12,000 hints/shard -> ~6 shards!)
    deriv_hints = proof["derived_hints_0based"]
    replay_shards = []
    cur_start, cur_packed, cur_hint_sum = n_orig, [], 0
    for hs in deriv_hints:
        h_len = max(1, len(hs))
        if cur_packed and cur_hint_sum + h_len > 12000:
            replay_shards.append((cur_start, cur_packed))
            cur_start += len(cur_packed)
            cur_packed, cur_hint_sum = [], 0
        cur_packed.append(alg.pack_hints(hs))
        cur_hint_sum += h_len
    if cur_packed:
        replay_shards.append((cur_start, cur_packed))
    assert replay_shards[-1][0] + len(replay_shards[-1][1]) == n_total

    for ri, (rstart, rpacked) in enumerate(replay_shards):
        rend = rstart + len(rpacked)
        sname = f"Replay{ri}"
        rlines = [
            "module", "", f"public import {mod_prefix}.Clauses", "",
            "public section", "", f"namespace {namespace}", "",
            "open Durer.Cert", "", "set_option maxHeartbeats 2000000", "",
        ]
        part_sz = 200
        pnames = []
        for pi in range(0, len(rpacked), part_sz):
            part = rpacked[pi:pi + part_sz]
            pn = f"hints_{ri}_p{pi // part_sz}"
            pnames.append(pn)
            rlines.append(f"@[expose] def {pn} : List Nat := [")
            for j, val in enumerate(part):
                sep = "," if j + 1 < len(part) else ""
                rlines.append(f"  {val}{sep}")
            rlines.extend(["]", ""])
        rlines.extend([
            f"@[expose] def hints_{ri} : List Nat := {' ++ '.join(pnames)}", "",
            f"theorem hReplay_{ri} (ν : Nat → Bool)",
            f"    (hprev : ∀ j, j < {rstart} → ClauseTrue ν (clauseOf clauseDB j)) :",
            f"    ∀ j, j < {rend} → ClauseTrue ν (clauseOf clauseDB j) := by",
            f"  have hc : checkR clauseDB {rstart} hints_{ri} = true := by decide +kernel",
            f"  have hlen : hints_{ri}.length = {len(rpacked)} := by decide +kernel",
            "  intro j hj",
            f"  exact checkR_sound clauseDB hints_{ri} {rstart} hc hprev j (by omega)",
            "", f"end {namespace}", "", "end",
        ])
        alg.write_if_changed(os.path.join(strong_dir, f"{sname}.lean"), "\n".join(rlines) + "\n")
        build_order.append(f"{mod_prefix}.{sname}")

    # 6. Strong/NoNet.lean
    nlines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.GeomCert",
        f"public import {mod_prefix}.Clauses",
    ]
    for sname, _, _ in orig_shards:
        nlines.append(f"public import {mod_prefix}.{sname}")
    for ri in range(len(replay_shards)):
        nlines.append(f"public import {mod_prefix}.Replay{ri}")
    nlines.extend([
        "", "public section", "", f"namespace {namespace}", "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge", "",
        "theorem hCap_noNet :",
        "    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →",
        "      ∀ φ : Finset E3 → E3 → E2,",
        "        ¬ IsNet (capPolyFinsets (capAC.pts CapFrame.vertical s) capPolys) φ := by",
        "  apply polygonal_asymptotic_cap_no_isNet_of_chunked_lrat capAC CapFrame.vertical",
        "    capPolys capOwner capFlatEdges hPolyComb",
        "    (fun s _ => capPolysPlanarConvex_of_checkCap0PolysGeomRaw hDen capPolyGrad hPolyGeom s)",
        "    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)",
        "  · intro par hrim hflat hnoA hnoB j hj",
        f"    have hnOrig : nOrig = {n_orig} := rfl",
        "    have hsc_pos : 0 < capEdgeScale := by decide",
        "    have hchunk := checkPolyOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)",
        "      (C := capC) (PR := capPR) (ZR := capZR)",
        "      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)",
        "      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo capFlatEdges clauseDB",
        "      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hflat hnoA hnoB",
    ])
    for oi, (_, start, count) in enumerate(orig_shards):
        end = start + count
        if oi + 1 < len(orig_shards):
            nlines.append(f"    by_cases h{oi} : j < {end}")
            nlines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) h{oi}")
        else:
            nlines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) (by omega)")
    nlines.append("  · intro ν h0")
    for ri in range(len(replay_shards)):
        prev = "h0" if ri == 0 else f"hr{ri - 1}"
        nlines.append(f"    have hr{ri} := hReplay_{ri} ν {prev}")
    nlines.append(f"    exact hr{len(replay_shards) - 1}")
    nlines.extend(["  · exact hEmptyClause", "", f"end {namespace}", "", "end"])
    alg.write_if_changed(os.path.join(strong_dir, "NoNet.lean"), "\n".join(nlines) + "\n")
    build_order.append(f"{mod_prefix}.NoNet")

    print(
        f"  [Strong] V={n}, P={n_polys}, F={n_faces}, flat={len(flat_edges)}, fans={n_fans}, "
        f"orig={n_orig} ({len(orig_shards)} shards), deriv={n_total - n_orig} ({len(replay_shards)} shards)"
    )
    return build_order


def emit_weak_modules(weak_dir: str, bundle: dict, pts0: list[tuple[F, F, F]]) -> list[str]:
    os.makedirs(weak_dir, exist_ok=True)
    mod_prefix = "Durer.Champions.Tet70Faces78.Weak"
    ns = mod_prefix
    w_order = [int(x) for x in bundle["w_order"]]
    n = len(w_order)
    n_rim = 5
    w_faces = [tuple(int(x) for x in f) for f in bundle["w_faces"]]
    n_faces = len(w_faces)
    w_flat_edges = [tuple(int(x) for x in e) for e in bundle["w_flat_edges"]]
    w_proof = bundle["weak_proof"]

    w_inv = {gv: i for i, gv in enumerate(w_order)}
    cw2_polys = [[w_inv[gv] for gv in bundle["g2_poly_glob"]]] + [
        [w_inv[gv] for gv in poly] for poly in bundle["cap2_polys_glob"]
    ]
    n_polys = len(cw2_polys)
    owners = compute_owner(cw2_polys, w_faces)

    int_edges, nbrs, rim_par, rim_dep, dual_par, dual_dep = et70.compute_weak_cap_combinatorics(n, n_rim, w_faces)

    pts0_w = [pts0[gv] for gv in w_order]
    ptsI_w = [tuple(et70.iv_of_frac(P_IVAL, c) for c in pt) for pt in pts0_w]
    dist3I_w = {}
    for u in range(n):
        for v in range(n):
            if u == v:
                dist3I_w[(u, v)] = (0, 0)
            else:
                dist3I_w[(u, v)] = et70.iv_sqrt_witness(
                    P_IVAL, et70.normSq3I(P_IVAL, et70.sub3I(ptsI_w[u], ptsI_w[v]))
                )

    used_path_indices = sorted(
        {int(m[0]) for k, m in zip(w_proof["orig_kinds"], w_proof["orig_meta"]) if k == "weak_path"}
    )
    print(f"  [Weak] Using {len(used_path_indices)} / {len(bundle['w_tri_paths'])} overlapping dual paths")

    certs = []
    for pi in used_path_indices:
        path = bundle["w_tri_paths"][pi]
        f0 = path[0]
        a0, b0, c0 = w_faces[f0]
        L0 = dist3I_w[(a0, b0)]
        pa0 = ((0, 0), (0, 0))
        pb0 = (L0, (0, 0))
        pc0, cy0 = et70.placeThird2DI(P_IVAL, ptsI_w[a0], ptsI_w[b0], ptsI_w[c0], pa0, pb0, L0)
        cur = (f0, a0, b0, c0, pa0, pb0, pc0)
        steps_data = []
        for k in range(len(path) - 1):
            fi, a, b, c, pa, pb, pc = cur
            nxt_f = path[k + 1]
            nf = w_faces[nxt_f]
            found = None
            for eidx, (u, v, pu, pv) in enumerate([(a, b, pa, pb), (b, c, pb, pc), (c, a, pc, pa)]):
                for rot in ((nf[0], nf[1], nf[2]), (nf[1], nf[2], nf[0]), (nf[2], nf[0], nf[1])):
                    if rot[0] == v and rot[1] == u:
                        found = (eidx, u, v, rot[2], pu, pv)
                        break
                if found is not None:
                    break
            assert found is not None
            eidx, u, v, w_prime, pu, pv = found
            L_vu = dist3I_w[(v, u)]
            pw, cy = et70.placeThird2DI(P_IVAL, ptsI_w[v], ptsI_w[u], ptsI_w[w_prime], pv, pu, L_vu)
            steps_data.append((eidx, nxt_f, w_prime, cy))
            cur = (nxt_f, v, u, w_prime, pv, pu, pw)

        def midpt(ptI):
            return (F(ptI[0][0] + ptI[0][1], 2 << P_IVAL), F(ptI[1][0] + ptI[1][1], 2 << P_IVAL))

        alpha_f, beta_f = et70.tri_overlap_bary(
            [midpt(pa0), midpt(pb0), midpt(pc0)], [midpt(cur[4]), midpt(cur[5]), midpt(cur[6])]
        )
        a_int = max(0, min(1 << P_IVAL, int(round(alpha_f * (1 << P_IVAL)))))
        b_int = max(0, min((1 << P_IVAL) - a_int, int(round(beta_f * (1 << P_IVAL)))))
        aI = (a_int, a_int)
        bI = (b_int, b_int)
        w0I = et70.iv_sub(et70.iv_sub((1 << P_IVAL, 1 << P_IVAL), aI), bI)
        qx = et70.iv_add(
            et70.iv_add(et70.iv_mul(P_IVAL, w0I, cur[4][0]), et70.iv_mul(P_IVAL, aI, cur[5][0])),
            et70.iv_mul(P_IVAL, bI, cur[6][0]),
        )
        qy = et70.iv_add(
            et70.iv_add(et70.iv_mul(P_IVAL, w0I, cur[4][1]), et70.iv_mul(P_IVAL, aI, cur[5][1])),
            et70.iv_mul(P_IVAL, bI, cur[6][1]),
        )
        qI = (qx, qy)
        dT = et70.det2I(P_IVAL, pa0, pb0, pc0)
        dL = et70.det2I(P_IVAL, cur[4], cur[5], cur[6])
        d1 = et70.det2I(P_IVAL, pa0, pb0, qI)
        d2 = et70.det2I(P_IVAL, pb0, pc0, qI)
        d3 = et70.det2I(P_IVAL, pc0, pa0, qI)
        assert dT[0] > 0 and dL[0] > 0 and d1[0] > 0 and d2[0] > 0 and d3[0] > 0
        certs.append((f0, path[-1], L0, cy0, steps_data, a_int, b_int))

    # 1. Weak/Data.lean
    dlines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Interval Durer.Finite3DCapBridge Durer.AsymptoticCapBridge", "",
        f"@[expose] def weakP : ℕ := {P_IVAL}", "",
        f"@[expose] def weakFaces : List (Fin {n} × Fin {n} × Fin {n}) := [",
    ]
    for i, (a, b, c) in enumerate(w_faces):
        sep = "," if i + 1 < n_faces else ""
        dlines.append(f"  ({a}, {b}, {c}){sep}")
    dlines.extend(["]", "", f"@[expose] def weakIntEdges : List (Fin {n} × Fin {n}) := ["])
    for i, (u, v) in enumerate(int_edges):
        sep = "," if i + 1 < len(int_edges) else ""
        dlines.append(f"  ({u}, {v}){sep}")
    dlines.extend(["]", "", f"@[expose] def weakRimPar (u : Fin {n}) : Fin {n} :=", "  match u.val with"])
    for i, p in enumerate(rim_par):
        dlines.append(f"  | {i} => ⟨{p}, by decide⟩")
    dlines.append("  | _ => ⟨0, by decide⟩")
    dlines.extend(["", f"@[expose] def weakRimDep (u : Fin {n}) : ℕ :=", "  match u.val with"])
    for i, d_v in enumerate(rim_dep):
        dlines.append(f"  | {i} => {d_v}")
    dlines.append("  | _ => 0")
    dlines.extend(["", f"@[expose] def weakDualPar (f : Fin {n_faces}) : Fin {n_faces} :=", "  match f.val with"])
    for i, p in enumerate(dual_par):
        dlines.append(f"  | {i} => ⟨{p}, by decide⟩")
    dlines.append("  | _ => ⟨0, by decide⟩")
    dlines.extend(["", f"@[expose] def weakDualDep (f : Fin {n_faces}) : ℕ :=", "  match f.val with"])
    for i, d_v in enumerate(dual_dep):
        dlines.append(f"  | {i} => {d_v}")
    dlines.append("  | _ => 0")
    dlines.extend([
        "",
        f"private lemma weak_rim_step_ok : ∀ u : Fin {n}, {n_rim} ≤ u.val →",
        "    primalAdj weakIntEdges u (weakRimPar u) ∧ weakRimDep (weakRimPar u) < weakRimDep u := by",
        f"  have hc : (List.finRange {n}).all (fun u : Fin {n} =>",
        f"    if u.val < {n_rim} then true else",
        "    weakIntEdges.any (fun e => (e.1 == u && e.2 == weakRimPar u) || (e.1 == weakRimPar u && e.2 == u)) &&",
        "    decide (weakRimDep (weakRimPar u) < weakRimDep u)) = true := by decide +kernel",
        "  intro u hu",
        "  have h := List.all_eq_true.mp hc u (List.mem_finRange u)",
        "  simp only [Nat.not_lt.mpr hu, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,",
        "    beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨e, he, hmatch⟩, hlt⟩ := h",
        "  refine ⟨?_, hlt⟩",
        "  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩",
        "  · have he' : e = (u, weakRimPar u) := Prod.ext h1 h2; exact Or.inl (he' ▸ he)",
        "  · have he' : e = (weakRimPar u, u) := Prod.ext h1 h2; exact Or.inr (he' ▸ he)",
        "",
        f"private lemma weak_int_connected_aux : ∀ k (u : Fin {n}), weakRimDep u ≤ k →",
        f"    ∃ r : Fin {n}, r.val < {n_rim} ∧ Relation.ReflTransGen (primalAdj weakIntEdges) u r := by",
        "  intro k; induction k with",
        "  | zero =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · exfalso; have ⟨_, hlt⟩ := weak_rim_step_ok u (Nat.le_of_not_lt hr); omega",
        "  | succ k ih =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · have ⟨hadj, hlt⟩ := weak_rim_step_ok u (Nat.le_of_not_lt hr)",
        "      obtain ⟨r, hr_lt, hpath⟩ := ih (weakRimPar u) (by omega)",
        "      exact ⟨r, hr_lt, Relation.ReflTransGen.head hadj hpath⟩",
        "",
        f"private lemma weak_dual_step_ok : ∀ f : Fin {n_faces}, f.val ≠ 0 →",
        "    dualAdj weakFaces weakIntEdges f (weakDualPar f) ∧ weakDualDep (weakDualPar f) < weakDualDep f := by",
        f"  have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} =>",
        "    if f.val == 0 then true else",
        "    let g := weakDualPar f",
        "    (f != g) &&",
        "    weakIntEdges.any (fun e =>",
        "      let f1 := weakFaces[f]; let f2 := weakFaces[g]",
        "      ((e.1 == f1.1 || e.1 == f1.2.1 || e.1 == f1.2.2) && (e.2 == f1.1 || e.2 == f1.2.1 || e.2 == f1.2.2)) &&",
        "      ((e.1 == f2.1 || e.1 == f2.2.1 || e.1 == f2.2.2) && (e.2 == f2.1 || e.2 == f2.2.1 || e.2 == f2.2.2))) &&",
        "    decide (weakDualDep g < weakDualDep f)) = true := by decide +kernel",
        "  intro f hf",
        "  have h := List.all_eq_true.mp hc f (List.mem_finRange f)",
        "  have hf0 : (f.val == 0) = false := beq_false_of_ne hf",
        "  simp only [hf0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,",
        "    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨hne, e, he, ⟨h11, h12⟩, ⟨h21, h22⟩⟩, hlt⟩ := h",
        f"  have hmem : ∀ {{v : Fin {n}}} {{f : Fin {n} × Fin {n} × Fin {n}}},",
        "      ((v = f.1 ∨ v = f.2.1) ∨ v = f.2.2) → memFace v f := by",
        "    intro v f hm; unfold memFace; rcases hm with (h | h) | h",
        "    · exact Or.inl h",
        "    · exact Or.inr (Or.inl h)",
        "    · exact Or.inr (Or.inr h)",
        "  exact ⟨⟨hne, e, he, ⟨hmem h11, hmem h12⟩, ⟨hmem h21, hmem h22⟩⟩, hlt⟩",
        "",
        f"private lemma weak_dual_to_zero : ∀ k (f : Fin {n_faces}), weakDualDep f ≤ k →",
        "    Relation.ReflTransGen (dualAdj weakFaces weakIntEdges) f ⟨0, by decide⟩ := by",
        "  intro k; induction k with",
        "  | zero =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · exfalso; have ⟨_, hlt⟩ := weak_dual_step_ok f h0; omega",
        "  | succ k ih =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · have ⟨hadj, hlt⟩ := weak_dual_step_ok f h0",
        "      exact Relation.ReflTransGen.head hadj (ih (weakDualPar f) (by omega))",
        "",
        f"private lemma weak_dual_symm {{i j : Fin {n_faces}}} (h : dualAdj weakFaces weakIntEdges i j) :",
        "    dualAdj weakFaces weakIntEdges j i := by",
        "  rcases h with ⟨hne, e, he, h1, h2⟩; exact ⟨hne.symm, e, he, h2, h1⟩",
        "",
        f"private lemma weak_dual_rtg_symm {{a b : Fin {n_faces}}}",
        "    (h : Relation.ReflTransGen (dualAdj weakFaces weakIntEdges) a b) :",
        "    Relation.ReflTransGen (dualAdj weakFaces weakIntEdges) b a := by",
        "  induction h with",
        "  | refl => exact Relation.ReflTransGen.refl",
        "  | @tail _ c _ hbc ih => exact Relation.ReflTransGen.head (weak_dual_symm hbc) ih",
        "",
        "@[expose] def weakC : CapComplex where",
        f"  n := {n}",
        f"  nRim := {n_rim}",
        "  faces := weakFaces",
        "  intEdges := weakIntEdges",
        "  nRim_ge := by decide",
        "  nRim_le := by decide",
        "  faces_nonempty := by decide",
        "  euler := by decide +kernel",
        "  intEdges_lt := capIntEdgesLt_sound weakIntEdges (by decide +kernel)",
        "  intEdges_nodup := capIntEdgesNodup_sound weakIntEdges (by decide +kernel)",
        "  edge_two_faces := capEdgeTwoFaces_sound weakFaces weakIntEdges (by decide +kernel)",
        f"  intVert_two_edges_in_face := capIntVertTwoEdges_sound {n} {n_rim} weakFaces weakIntEdges (by decide +kernel)",
        "  int_connected_to_rim := fun v => by",
        f"    have hle : (List.finRange {n}).all (fun u : Fin {n} => decide (weakRimDep u ≤ {n})) = true := by decide +kernel",
        f"    exact weak_int_connected_aux {n} v (of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_finRange v)))",
        "  dual_connected := fun i j => by",
        f"    have hle : (List.finRange {n_faces}).all (fun f : Fin {n_faces} => decide (weakDualDep f ≤ {n_faces})) = true := by decide +kernel",
        f"    have hi := weak_dual_to_zero {n_faces} i (of_decide_eq_true (List.all_eq_true.mp hle i (List.mem_finRange i)))",
        f"    have hj := weak_dual_to_zero {n_faces} j (of_decide_eq_true (List.all_eq_true.mp hle j (List.mem_finRange j)))",
        "    exact hi.trans (weak_dual_rtg_symm hj)",
        "",
        "@[expose] def weakPolys : List (List (Fin weakC.n)) := [",
    ])
    for pi, poly in enumerate(cw2_polys):
        sep = "," if pi + 1 < n_polys else ""
        vs = ", ".join(f"⟨{v}, by decide⟩" for v in poly)
        dlines.append(f"  [{vs}]{sep}")
    dlines.extend(["]", "", "@[expose] def weakOwner (fi : weakC.FaceIdx) : Fin weakPolys.length :=", "  match fi.val with"])
    for fi, pi in enumerate(owners):
        dlines.append(f"  | {fi} => ⟨{pi}, by decide⟩")
    dlines.append("  | _ => ⟨0, by decide⟩")
    dlines.extend(["", "@[expose] def weakFlatEdges : List (Fin weakC.n × Fin weakC.n) := ["])
    for i, (u, v) in enumerate(w_flat_edges):
        sep = "," if i + 1 < len(w_flat_edges) else ""
        dlines.append(f"  (⟨{u}, by decide⟩, ⟨{v}, by decide⟩){sep}")
    dlines.extend(["]", "", "@[expose] def weakNbrs (u : Fin weakC.n) : List (Fin weakC.n) :=", "  match u.val with"])
    for u in range(n):
        ns_str = ", ".join(f"⟨{v}, by decide⟩" for v in nbrs[u])
        dlines.append(f"  | {u} => [{ns_str}]")
    dlines.append("  | _ => []")
    dlines.extend(["", "@[expose] def weakPtsI (u : Fin weakC.n) : Pt3I weakP :=", "  match u.val with"])
    for u in range(n):
        dlines.append(f"  | {u} => {et70.pt3i_lit(ptsI_w[u])}")
    dlines.append(f"  | _ => {et70.pt3i_lit(ptsI_w[0])}")
    dlines.extend(["", "@[expose] def weakDist3I (u v : Fin weakC.n) : Ival weakP :=", "  match u.val, v.val with"])
    for u in range(n):
        for v in range(n):
            if u != v:
                dlines.append(f"  | {u}, {v} => {et70.iv_lit(dist3I_w[(u, v)])}")
    dlines.extend(["  | _, _ => Ival.zero weakP", ""])

    var_entries = ["none"]
    for entry in w_proof["var_table"]:
        if entry[0] == "P":
            var_entries.append(f"some (.varP ⟨{entry[1]}, by decide⟩ ⟨{entry[2]}, by decide⟩)")
        elif entry[0] == "D":
            var_entries.append(f"some (.varD ⟨{entry[1]}, by decide⟩ ⟨{entry[2]}, by decide⟩)")
        else:
            raise ValueError(f"Unexpected weak var: {entry}")
    dlines.append("@[expose] def weakVarTree : BitTree (Option (WeakVar weakC)) := BitTree.ofList [")
    for i, ve in enumerate(var_entries):
        sep = "," if i + 1 < len(var_entries) else ""
        dlines.append(f"  {ve}{sep}")
    dlines.extend([
        "]", "",
        "@[expose] def weakVarOf (v : ℕ) : Option (WeakVar weakC) := weakVarTree.getD v none", "",
        "@[expose] def weakCerts : List (WeakPathCert weakP weakC) := [",
    ])
    for ci, (f0, fEnd, L0, cy0, steps_data, a_int, b_int) in enumerate(certs):
        steps_strs = [
            f"⟨⟨{eidx}, by decide⟩, ⟨{nxt_f}, by decide⟩, ⟨{w_p}, by decide⟩, {et70.iv_lit(cy)}⟩"
            for eidx, nxt_f, w_p, cy in steps_data
        ]
        sep = "," if ci + 1 < len(certs) else ""
        dlines.append(
            f"  ⟨⟨{f0}, by decide⟩, ⟨{fEnd}, by decide⟩, {et70.iv_lit(L0)}, {et70.iv_lit(cy0)}, [{', '.join(steps_strs)}], {a_int}, {b_int}⟩{sep}"
        )
    dlines.extend([
        "]", "",
        "set_option maxHeartbeats 1000000", "",
        "theorem hWeakBasic : checkWeakGeomBasic weakC weakPtsI weakDist3I = true := by decide +kernel",
        "theorem hWeakFDist : checkCapFacesDistinct weakC = true := by decide +kernel",
        "theorem hWeakNbrs : checkWeakNbrs weakC weakNbrs = true := by decide +kernel",
        "theorem hWeakPolyComb : checkPolygonalCapComb weakC weakPolys weakOwner weakFlatEdges = true := by decide +kernel",
        "", f"end {ns}", "", "end",
    ])
    alg.write_if_changed(os.path.join(weak_dir, "Data.lean"), "\n".join(dlines) + "\n")
    build_order = [f"{mod_prefix}.Data"]

    # 2. Weak/PathCert0..1.lean
    n_certs = len(certs)
    chunk_sz = 20
    p_shards = []
    for si, start in enumerate(range(0, n_certs, chunk_sz)):
        cnt = min(chunk_sz, n_certs - start)
        p_shards.append((si, start, cnt))
        plines = [
            "module", "", f"public import {mod_prefix}.Data", "",
            "public section", "", f"namespace {ns}", "",
            "open Durer.AsymptoticCapBridge", "",
            "set_option maxHeartbeats 1000000", "",
            f"theorem hPathCert_{si} :",
            f"    ((weakCerts.drop {start}).take {cnt}).all (checkWeakPathCert weakC weakPtsI weakDist3I) = true := by decide +kernel",
            "", f"end {ns}", "", "end",
        ]
        alg.write_if_changed(os.path.join(weak_dir, f"PathCert{si}.lean"), "\n".join(plines) + "\n")
        build_order.append(f"{mod_prefix}.PathCert{si}")

    # 3. Weak/Clauses.lean
    orig_clauses = w_proof["orig_clauses_lrat"]
    deriv_clauses = w_proof["derived_clauses_lrat"]
    all_packed = [alg.pack_clause(cl) for cl in orig_clauses] + [alg.pack_clause(cl) for cl in deriv_clauses]
    n_orig = len(orig_clauses)
    n_total = len(all_packed)
    clines = [
        "module", "", "public import Durer.Lrat", "",
        "public section", "", f"namespace {ns}", "", "open Durer.Cert", "",
        f"@[expose] def nOrig : Nat := {n_orig}",
        f"@[expose] def nTotal : Nat := {n_total}", "",
        f"@[expose] def clauseTree : CTree := {alg.build_ctree_expr(all_packed, 0)}", "",
        "@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get", "",
        "theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel",
        "", f"end {ns}", "", "end",
    ]
    alg.write_if_changed(os.path.join(weak_dir, "Clauses.lean"), "\n".join(clines) + "\n")
    build_order.append(f"{mod_prefix}.Clauses")

    # 4. Weak/OrigCert.lean
    olines = [
        "module", "",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.Clauses",
        "", "public section", "", f"namespace {ns}", "",
        "open Durer.AsymptoticCapBridge", "",
        "set_option maxHeartbeats 1000000", "",
        "theorem hOrig : checkPolyWeakOrigRange weakC weakNbrs weakVarOf weakCerts weakFlatEdges clauseDB 0 nOrig = true := by decide +kernel",
        "", f"end {ns}", "", "end",
    ]
    alg.write_if_changed(os.path.join(weak_dir, "OrigCert.lean"), "\n".join(olines) + "\n")
    build_order.append(f"{mod_prefix}.OrigCert")

    # 5. Weak/Replay.lean
    packed_hints = [alg.pack_hints(hs) for hs in w_proof["derived_hints_0based"]]
    rlines = [
        "module", "", f"public import {mod_prefix}.Clauses", "",
        "public section", "", f"namespace {ns}", "", "open Durer.Cert", "",
        "set_option maxHeartbeats 1000000", "", "@[expose] def hints : List Nat := [",
    ]
    for i, val in enumerate(packed_hints):
        sep = "," if i + 1 < len(packed_hints) else ""
        rlines.append(f"  {val}{sep}")
    rlines.extend([
        "]", "",
        "theorem hReplay (ν : Nat → Bool)",
        "    (hprev : ∀ j, j < nOrig → ClauseTrue ν (clauseOf clauseDB j)) :",
        "    ∀ j, j < nTotal → ClauseTrue ν (clauseOf clauseDB j) := by",
        "  have hc : checkR clauseDB nOrig hints = true := by decide +kernel",
        f"  have hlen : hints.length = {len(packed_hints)} := by decide +kernel",
        "  have htot : nOrig + hints.length = nTotal := by rw [hlen]; decide",
        "  intro j hj",
        "  exact checkR_sound clauseDB hints nOrig hc hprev j (by omega)",
        "", f"end {ns}", "", "end",
    ])
    alg.write_if_changed(os.path.join(weak_dir, "Replay.lean"), "\n".join(rlines) + "\n")
    build_order.append(f"{mod_prefix}.Replay")

    # 6. Weak/NoNet.lean
    nlines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.PolygonalCapLift",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.Clauses",
        f"public import {mod_prefix}.OrigCert",
        f"public import {mod_prefix}.Replay",
    ]
    for si, _, _ in p_shards:
        nlines.append(f"public import {mod_prefix}.PathCert{si}")
    nlines.extend([
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Interval Durer.Finite3DCapBridge Durer.AsymptoticCapBridge", "",
        "theorem hAllPathCerts : ∀ cert ∈ weakCerts, checkWeakPathCert weakC weakPtsI weakDist3I cert = true := by",
        "  intro cert hc",
        "  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc",
        f"  have hlen : weakCerts.length = {n_certs} := by decide",
    ])
    for si, start, cnt in p_shards:
        end = start + cnt
        if si + 1 < len(p_shards):
            nlines.append(f"  by_cases h{si} : i < {end}")
        nlines.extend([
            f"  · have hm : weakCerts[i] ∈ (weakCerts.drop {start}).take {cnt} := by",
            "      rw [List.mem_iff_getElem]",
            f"      refine ⟨i - {start}, by simp; omega, ?_⟩",
            "      simp only [List.getElem_take, List.getElem_drop]; congr 1; omega",
            f"    exact List.all_eq_true.mp hPathCert_{si} _ hm",
        ])
    nlines.extend([
        "",
        "theorem hWeak_noNet (pts : ℝ → Fin weakC.n → E3)",
        "    (hcont : ∀ v : Fin weakC.n, ContinuousAt (fun s => pts s v) 0)",
        "    (hpts0 : ∀ v : Fin weakC.n, Mem3 weakP (pts 0 v) (weakPtsI v))",
        "    (hgeom : ∃ s_g > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_g → CapPolysPlanarConvex (pts s) weakPolys) :",
        "    ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →",
        "      ∀ φ : Finset E3 → E3 → E2, ¬ IsNet (capPolyFinsets (pts s) weakPolys) φ :=",
        "  polygonal_weakCap_no_isNet_near_zero weakC pts hcont weakPtsI weakDist3I hpts0",
        "    weakPolys weakOwner weakFlatEdges hWeakPolyComb hgeom",
        "    hWeakBasic hWeakFDist weakNbrs hWeakNbrs weakVarOf weakCerts",
        "    hAllPathCerts clauseDB nOrig nTotal (by decide) hOrig hReplay hEmptyClause",
        "", f"end {ns}", "", "end",
    ])
    alg.write_if_changed(os.path.join(weak_dir, "NoNet.lean"), "\n".join(nlines) + "\n")
    build_order.append(f"{mod_prefix}.NoNet")
    print(f"  [Weak] V={n}, P={n_polys}, F={n_faces}, flat={len(w_flat_edges)}, paths={n_certs}, orig={n_orig}, deriv={n_total - n_orig}")
    return build_order


def emit_poly_cert(champ_dir: str, bundle: dict, pts0: list[tuple[F, F, F]]) -> list[str]:
    ns = "Durer.Champions.Tet70Faces78.PolyCert"
    nV = bundle["nV"]
    m = tuple(F(c) for c in bundle["m"])
    u = tuple(F(c) for c in bundle["u"])
    invU2 = F(bundle["invU2"])
    q0 = tuple(F(c) for c in bundle["q0"])
    rho_perm = [int(x) for x in bundle["rho_perm"]]
    vmap0 = [int(x) for x in bundle["vmap0"]]
    ZR0 = [F(z) for z in bundle["ZR0"]]
    polys0_loc = [[int(x) for x in poly] for poly in bundle["polys0_loc"]]
    cap2_polys = [[int(x) for x in poly] for poly in bundle["cap2_polys_glob"]]
    g2_poly = [int(x) for x in bundle["g2_poly_glob"]]
    w2_poly = [int(x) for x in bundle["w2_poly_glob"]]
    w_order = [int(x) for x in bundle["w_order"]]

    cap0_polys = [[vmap0[v] for v in poly] for poly in polys0_loc]
    cap1_polys = [[rho_perm[v] for v in poly] for poly in cap0_polys]
    cap3_polys = [[rho_perm[v] for v in poly] for poly in cap2_polys]
    all_polys = cap0_polys + cap1_polys + cap2_polys + cap3_polys
    assert len(all_polys) == 78
    poly_dual_tree = compute_poly_dual_tree(all_polys)

    cap0Z = [F(0)] * nV
    for vi, gv in enumerate(vmap0):
        cap0Z[gv] = ZR0[vi]

    pts0I = [tuple(et70.iv_of_frac(P_IVAL, c) for c in p) for p in pts0]
    q0I = tuple(et70.iv_of_frac(P_IVAL, c) for c in q0)

    tSpan0 = poly_fan_tris(cap0_polys[0])[0]
    tSpan1 = poly_fan_tris(cap1_polys[0])[0]
    tSpan2 = poly_fan_tris(cap2_polys[0])[0]

    lines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.PolygonalTwoStrongTwoWeakBridge",
        "public import Durer.Champions.Tet70Faces78.Strong.GeomCert",
        "public import Durer.Champions.Tet70Faces78.Weak.Data",
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Interval Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "open Durer.Champions.Tet70Faces78", "",
        f"@[expose] def mR : RawRat3 := {et70.rawrat3_lit(m)}",
        f"@[expose] def uR : RawRat3 := {et70.rawrat3_lit(u)}",
        f"@[expose] def invU2 : RawRat := {et70.rawrat_lit(invU2)}",
        f"@[expose] def q0R : RawRat3 := {et70.rawrat3_lit(q0)}",
        f"@[expose] def q0I : Pt3I Weak.weakP := {et70.pt3i_lit(q0I)}", "",
        "@[expose] def pts0R (j : Fin 70) : RawRat3 :=", "  match j.val with",
    ]
    for j in range(nV):
        lines.append(f"  | {j} => {et70.rawrat3_lit(pts0[j])}")
    lines.append(f"  | _ => {et70.rawrat3_lit(pts0[0])}")
    lines.extend(["", "@[expose] def pts0I (j : Fin 70) : Pt3I Weak.weakP :=", "  match j.val with"])
    for j in range(nV):
        lines.append(f"  | {j} => {et70.pt3i_lit(pts0I[j])}")
    lines.append(f"  | _ => {et70.pt3i_lit(pts0I[0])}")
    lines.extend(["", "@[expose] def rhoPerm (j : Fin 70) : Fin 70 :=", "  match j.val with"])
    for j in range(nV):
        lines.append(f"  | {j} => ⟨{rho_perm[j]}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.extend(["", "@[expose] def vmap0 (v : Fin Strong.capC.n) : Fin 70 :=", "  match v.val with"])
    for vi, gv in enumerate(vmap0):
        lines.append(f"  | {vi} => ⟨{gv}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.extend(["", "@[expose] def vmapW2 (v : Fin Weak.weakC.n) : Fin 70 :=", "  match v.val with"])
    for vi, gv in enumerate(w_order):
        lines.append(f"  | {vi} => ⟨{gv}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.extend(["", "@[expose] def cap0Z (j : Fin 70) : RawRat :=", "  match j.val with"])
    for j in range(nV):
        lines.append(f"  | {j} => {et70.rawrat_lit(cap0Z[j])}")
    lines.append("  | _ => (0, 1)")
    lines.extend(["", "@[expose] def cap2Polys : List (List ℕ) := ["])
    for i, poly in enumerate(cap2_polys):
        sep = "," if i + 1 < len(cap2_polys) else ""
        lines.append(f"  {poly}{sep}")
    lines.extend([
        "]", "",
        f"@[expose] def g2Poly : List ℕ := {g2_poly}",
        f"@[expose] def w2Poly : List ℕ := {w2_poly}", "",
        "@[expose] def allPolys : List (List ℕ) := [",
    ])
    for i, poly in enumerate(all_polys):
        sep = "," if i + 1 < len(all_polys) else ""
        lines.append(f"  {poly}{sep}")
    lines.extend([
        "]", "",
        "@[expose] def polyDualTree : List (ℕ × ℕ) := [",
    ])
    for i, (p, d_v) in enumerate(poly_dual_tree):
        sep = "," if i + 1 < len(poly_dual_tree) else ""
        lines.append(f"  ({p}, {d_v}){sep}")
    lines.extend([
        "]", "",
        f"@[expose] def tSpan0 : ℕ × ℕ × ℕ := ({tSpan0[0]}, {tSpan0[1]}, {tSpan0[2]})",
        f"@[expose] def tSpan1 : ℕ × ℕ × ℕ := ({tSpan1[0]}, {tSpan1[1]}, {tSpan1[2]})",
        f"@[expose] def tSpan2 : ℕ × ℕ × ℕ := ({tSpan2[0]}, {tSpan2[1]}, {tSpan2[2]})", "",
        "set_option maxHeartbeats 2000000", "",
        "theorem hAllPolysLen : allPolys.length = 78 := by decide +kernel",
        "theorem htSpan0 : tSpan0 ∈ allPolys.flatMap polyFanTris := by decide +kernel",
        "theorem htSpan1 : tSpan1 ∈ allPolys.flatMap polyFanTris := by decide +kernel",
        "theorem htSpan2 : tSpan2 ∈ allPolys.flatMap polyFanTris := by decide +kernel", "",
        "theorem hClosed :",
        "    let tris := allPolys.flatMap polyFanTris",
        "    let sf := msort lePairNat (fwdEdges tris)",
        "    let sr := msort lePairNat (revEdges tris)",
        "    isStrictlySorted ltPairNat sf && (sf == sr) = true := by decide +kernel", "",
        "theorem hPolyDualTree : checkPolyDualTree allPolys polyDualTree = true := by decide +kernel", "",
        "private lemma range_all_chunk {p : ℕ → Bool} {a b : ℕ}",
        "    (h1 : (List.range a).all p = true)",
        "    (h2 : (List.range b).all (fun i => p (a + i)) = true) :",
        "    (List.range (a + b)).all p = true := by",
        "  rw [List.all_eq_true] at h1 h2 ⊢",
        "  intro x hx; have hx' := List.mem_range.mp hx",
        "  by_cases hxa : x < a",
        "  · exact h1 x (List.mem_range.mpr hxa)",
        "  · have := h2 (x - a) (List.mem_range.mpr (by omega))",
        "    rwa [show a + (x - a) = x by omega] at this", "",
        "private def sepFn (u : ℕ) : Bool :=",
        "  (List.range 70).all fun v =>",
        "    if u == v then true else allPolys.any fun P => P.contains v && !P.contains u", "",
        "private theorem hSep0 : (List.range 10).all (fun i => sepFn (0 + i)) = true := by decide +kernel",
        "private theorem hSep1 : (List.range 10).all (fun i => sepFn (10 + i)) = true := by decide +kernel",
        "private theorem hSep2 : (List.range 10).all (fun i => sepFn (20 + i)) = true := by decide +kernel",
        "private theorem hSep3 : (List.range 10).all (fun i => sepFn (30 + i)) = true := by decide +kernel",
        "private theorem hSep4 : (List.range 10).all (fun i => sepFn (40 + i)) = true := by decide +kernel",
        "private theorem hSep5 : (List.range 10).all (fun i => sepFn (50 + i)) = true := by decide +kernel",
        "private theorem hSep6 : (List.range 10).all (fun i => sepFn (60 + i)) = true := by decide +kernel", "",
        "private theorem hSepAll : (List.range 70).all sepFn = true := by",
        "  have h0 : (List.range 10).all sepFn = true := by simpa [Nat.zero_add] using hSep0",
        "  have h20 : (List.range 20).all sepFn = true := range_all_chunk (a := 10) (b := 10) h0 hSep1",
        "  have h30 : (List.range 30).all sepFn = true := range_all_chunk (a := 20) (b := 10) h20 hSep2",
        "  have h40 : (List.range 40).all sepFn = true := range_all_chunk (a := 30) (b := 10) h30 hSep3",
        "  have h50 : (List.range 50).all sepFn = true := range_all_chunk (a := 40) (b := 10) h40 hSep4",
        "  have h60 : (List.range 60).all sepFn = true := range_all_chunk (a := 50) (b := 10) h50 hSep5",
        "  exact range_all_chunk (a := 60) (b := 10) h60 hSep6", "",
        "theorem hPart4 : checkPolyTwoStrongTwoWeakPartition Strong.capC Weak.weakC vmap0 vmapW2 rhoPerm",
        "    allPolys Strong.capPolys cap2Polys Weak.weakPolys g2Poly w2Poly = true := by",
        "  unfold checkPolyTwoStrongTwoWeakPartition",
        "  dsimp only",
        "  simp only [Bool.and_eq_true]",
        "  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · exact hSepAll",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel",
        "  · decide +kernel", "",
        "theorem hHalfTurn : checkHalfTurnAndCap0Data Strong.capC Strong.capPR Strong.capZR",
        "    vmap0 cap0Z mR uR q0R invU2 pts0R pts0I q0I rhoPerm = true := by decide +kernel", "",
        "theorem hWeak2Const : checkWeak2Const cap2Polys cap0Z rhoPerm = true := by decide +kernel", "",
        "theorem hCap0PolyConcave : checkCap0PolyConcaveRaw Strong.capC Strong.capPR Strong.capZR",
        "    Strong.capPolys Strong.capPolyGrad = true := by decide +kernel", "",
        "theorem hWeak2Copl : checkWeak2PolyCoplRaw cap2Polys pts0R = true := by decide +kernel",
        "theorem hWeak2Conv : checkWeak2PolyConvexIval 70 cap2Polys pts0I q0I = true := by decide +kernel",
        "theorem hPts0Dist : checkPts0DistinctIval 70 pts0I = true := by decide +kernel",
        "theorem hSpan3 : checkThreeNormalsSpanIval 70 pts0I tSpan0 tSpan1 tSpan2 = true := by decide +kernel", "",
        "theorem hWeakPts0Mem : (List.finRange Weak.weakC.n).all (fun v =>",
        "    checkRawRat3MemIval (pts0R (vmapW2 v)) (Weak.weakPtsI v)) = true := by decide +kernel", "",
        "theorem hWeakMapEq : (Weak.weakPolys.map (mapCapPolyFin vmapW2) ==",
        "    (mapCapPolyFin vmap0 (Strong.capPolys[0]'(by decide))) :: cap2Polys) = true := by decide +kernel",
        "", f"end {ns}", "", "end",
    ])
    alg.write_if_changed(os.path.join(champ_dir, "PolyCert.lean"), "\n".join(lines) + "\n")
    return ["Durer.Champions.Tet70Faces78.PolyCert"]


def emit_top_module() -> None:
    lines = [
        "module", "",
        "public import Durer.PolygonalDefs",
        "public import Durer.AsymptoticCapBridge.PolygonalTwoStrongTwoWeakBridge",
        "public import Durer.Champions.Tet70Faces78.Strong.NoNet",
        "public import Durer.Champions.Tet70Faces78.Weak.NoNet",
        "public import Durer.Champions.Tet70Faces78.PolyCert",
        "", "public section", "",
        "/-!",
        "# Fewest-Face Closed 3D Counterexample to General Dürer's Conjecture (`Tet70Faces78`)",
        "",
        "Machine-verified, pure-kernel Lean 4 formalization of the **70-vertex, 78-face**",
        "(28 triangles, 42 quadrilaterals, 8 pentagons; 146 edges) finite-Z strictly convex",
        "rational non-triangulated ununfoldable polyhedron.",
        "",
        "- **2-Strong + 2-Weak Polygonal Half-Turn Tetrahedron Architecture:**",
        "  - Strong Cap 0 (`28v`, 3-rim, `29` polygons = `51` fan tris, `22` flat diagonals) &",
        "    half-turn image Cap 1: Mode A+B pure-RUP LRAT (`64,353` hints, `1,974` orig,",
        "    `4,226` derived, `1` fan).",
        "  - Weak Cap 2 + quad guard `g2` (`13v`, 5-rim, `11` polygons = `19` fan tris, `8` flat",
        "    diagonals) & half-turn image Cap 3 + `g3`: overlapping dual paths certified at `s = 0`",
        f"    in `Ival {P_IVAL}` lifted continuously + pure-RUP LRAT (`495` hints, `75` orig, `96` derived).",
        "- **Zero `sorry`, zero `admit`, zero `native_decide`, standard axioms only.**",
        "-/", "",
        "namespace Durer.Champions.Tet70Faces78", "",
        "open Durer Durer.Asymptotic Durer.AsymptoticCapBridge", "",
        "/-- **Fewest-Face Closed 3D Counterexample to General Dürer's Conjecture (70v / 78f):**",
        "Exists a 70-vertex, 78-face strictly convex rational (non-triangulated) polyhedron",
        "admitting no edge-unfolding net. -/",
        "theorem tet70_faces78_counterexample :",
        "    ∃ S : Finset E3, S.card = 70 ∧ Durer.IsRationalPolytope S ∧",
        "      Durer.IsConvexPolytope S ∧ (Durer.facets S).card = 78 ∧",
        "      Durer.HasNoNet (Durer.facets S) := by",
        "  have hCap0No : ∃ s_s > 0, ∀ s : ℝ, 0 < s → s ≤ s_s →",
        "      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>",
        "        CapFrame.vertical.embed s (anisoRawToE2 1 1 (Strong.capPR v)) (Strong.capZR v).toR)",
        "        Strong.capPolys) φ := Strong.hCap_noNet",
        "  have hWeak2No : ∃ s_w > 0, ∀ s : ℝ, 0 ≤ s → s ≤ s_w →",
        "      ∀ φ, ¬ IsNet (capPolyFinsets (fun v =>",
        "        let j := PolyCert.vmapW2 v",
        "        (PolyCert.pts0R j).toE3 + (s * (PolyCert.cap0Z j).toR) • mkE3 0 0 1 +",
        "          (s * (PolyCert.cap0Z (PolyCert.rhoPerm j)).toR) • halfTurnLin PolyCert.uR.toE3 (mkE3 0 0 1))",
        "        Weak.weakPolys) φ := by",
        "    apply Weak.hWeak_noNet",
        "    · intro v; fun_prop",
        "    · intro v",
        "      simp only [zero_mul, zero_smul, add_zero]",
        "      exact mem3_of_checkRawRat3MemIval (List.all_eq_true.mp PolyCert.hWeakPts0Mem v (List.mem_finRange v))",
        "    · refine ⟨1, one_pos, fun s _ _ => ?_⟩",
        "      exact capPolysPlanarConvex_cw2_of_checks Strong.capC Weak.weakC",
        "        Strong.capPR Strong.capZR Strong.hDen PolyCert.vmap0 PolyCert.vmapW2 PolyCert.cap0Z",
        "        PolyCert.mR PolyCert.uR PolyCert.q0R PolyCert.invU2 PolyCert.pts0R PolyCert.pts0I PolyCert.q0I",
        "        PolyCert.rhoPerm Strong.capPolys Strong.capPolyGrad PolyCert.cap2Polys Weak.weakPolys",
        "        PolyCert.hHalfTurn PolyCert.hWeak2Const Strong.hPolyGeom PolyCert.hWeak2Copl PolyCert.hWeak2Conv",
        "        (by decide) PolyCert.hWeakMapEq s",
        "  obtain ⟨S, hV, hRat, hPoly, hF, hNo⟩ :=",
        "    polygonal_twoStrongTwoWeak_counterexample (hnV := by decide)",
        "      Strong.capC Weak.weakC Strong.capPR Strong.capZR Strong.hDen",
        "      PolyCert.vmap0 PolyCert.vmapW2 PolyCert.cap0Z",
        "      PolyCert.mR PolyCert.uR PolyCert.q0R PolyCert.invU2",
        "      PolyCert.pts0R PolyCert.pts0I PolyCert.q0I PolyCert.rhoPerm",
        "      PolyCert.allPolys Strong.capPolys Strong.capPolyGrad PolyCert.cap2Polys Weak.weakPolys",
        "      PolyCert.g2Poly PolyCert.w2Poly PolyCert.polyDualTree",
        "      PolyCert.tSpan0 PolyCert.tSpan1 PolyCert.tSpan2",
        "      PolyCert.htSpan0 PolyCert.htSpan1 PolyCert.htSpan2",
        "      PolyCert.hClosed PolyCert.hPolyDualTree PolyCert.hPart4 PolyCert.hHalfTurn",
        "      PolyCert.hWeak2Const PolyCert.hCap0PolyConcave PolyCert.hWeak2Copl PolyCert.hWeak2Conv",
        "      PolyCert.hPts0Dist PolyCert.hSpan3 hCap0No hWeak2No",
        "  rw [PolyCert.hAllPolysLen] at hF",
        "  exact ⟨S, hV, hRat, hPoly, hF, hNo⟩",
        "",
        "/-- **Refutation of General Dürer's Conjecture (`¬ Durer.GeneralDurerConjecture`)**",
        "via the 70v/78f non-triangulated 2-strong + 2-weak tetrahedron. -/",
        "theorem not_generalDurerConjecture_by_tet70_faces78 : ¬ Durer.GeneralDurerConjecture := by",
        "  intro h",
        "  obtain ⟨S, _, _, hPoly, _, hNo⟩ := tet70_faces78_counterexample",
        "  obtain ⟨φ, hφ⟩ := h S hPoly",
        "  exact hNo.2 φ hφ",
        "",
        "end Durer.Champions.Tet70Faces78", "", "end",
    ]
    alg.write_if_changed(os.path.join(LEAN_DIR, "Durer", "Champions", "Tet70Faces78.lean"), "\n".join(lines) + "\n")


def main() -> None:
    with open(BUNDLE_PATH, "r", encoding="utf-8") as f:
        bundle = json.load(f)
    pts0 = [tuple(F(c) for c in p) for p in bundle["pts0"]]

    os.makedirs(CHAMP_DIR, exist_ok=True)
    bo_strong = emit_strong_modules(os.path.join(CHAMP_DIR, "Strong"), bundle)
    bo_weak = emit_weak_modules(os.path.join(CHAMP_DIR, "Weak"), bundle, pts0)
    bo_poly = emit_poly_cert(CHAMP_DIR, bundle, pts0)
    emit_top_module()
    print(f"Generated {len(bo_strong)} Strong modules, {len(bo_weak)} Weak modules, {len(bo_poly)} PolyCert + Tet70Faces78.lean!")


if __name__ == "__main__":
    main()
