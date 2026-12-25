"""Generate `Durer.Champions.Tet2116LowAngle` Lean 4 formalization.

Formalizes our all-time lowest-angle closed 3D rational counterexample to Dürer's conjecture:
- Champion: `polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json`
  (`V = 2116, E = 6342, F = 4228, min_deg = 4`, 4 congruent `531v / 1057f` `SNSF-Q86` caps
   on the regular tetrahedron, flat max angle `151.847407° < 151.85° < 152°`).
- Proof: `tet2116_151deg_compressed_dag_lrat.json`
  (322 bottom-up Mode-A pure-RUP LRAT DAG nodes, 2,312,283 hints — compressed 3.94× from 9,117,686).
- Zero `edgeWLo` tables (uses on-the-fly `edgeWeightInt` in `Durer.AsymptoticCapBridge.HierLrat`!).
- Discrete Local-to-Global Concavity (`checkBaryCap0LocalRaw` on 1,584 interior edges instead of 558,096 pairs!).
- Proves:
  1. `tet2116_lowAngle_15185` (`MaxFaceAngleLT (Durer.faces S) (3037 * Real.pi / 3600)`)
  2. `tet2116_lowAngle_counterexample` (`MaxFaceAngleLT (Durer.faces S) (152 * Real.pi / 180)`)
  3. `not_durerConjecture_by_tet2116 : ¬ Durer.DurerConjecture`
"""

import argparse
import json
import math
import os
import sys
from collections import deque
from fractions import Fraction

sys.set_int_max_str_digits(100000)

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
from asym_lean_gen import (
    build_ctree_expr,
    build_ctree_from_names,
    compute_cap_combinatorics,
    compute_grads_kappas,
    orient_faces_ccw,
    pack_clause,
    pack_hints,
    rawrat_lit,
    write_if_changed,
)

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.path.join(ROOT, "lean")
CHAMP_JSON = os.path.join(
    ROOT, "examples", "champions", "polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json"
)
DAG_JSON = os.path.join(LEAN_DIR, "scripts", "out", "tet2116_151deg_compressed_dag_lrat.json")
OUT_DIR = os.path.join(LEAN_DIR, "Durer", "Champions", "Tet2116LowAngle")
MOD_PREFIX = "Durer.Champions.Tet2116LowAngle"

A_ANISO = 2
B_ANISO = 6
P_SCALE = 10**45
KAP_SCALE = 10**55


def canon_tet_vmap(n_cap: int, k: int) -> list[int]:
    rims = [[0, 1, 2], [1, 0, 3], [2, 3, 0], [3, 2, 1]]
    m = n_cap - 3
    return rims[k] + [4 + k * m + r for r in range(m)]


def compute_dual_tree_for_tris(tris: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    m = len(tris)
    edge_to_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_to_faces.setdefault(e, []).append(fi)
    adj = [[] for _ in range(m)]
    for _, fs in edge_to_faces.items():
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
    assert all(d >= 0 for d in dep), "Dual graph of 4228f mesh not connected!"
    return [(par[i], dep[i]) for i in range(m)]


def compute_wing_sep2(n: int, n_rim: int, nbrs: list[list[int]]) -> list[tuple[int, int, set[int]]]:
    """Find the 6 wing interior vertex sets separated by {3,6}, {4,7}, {5,8}."""
    seps = []
    for s1, s2 in [(3, 6), (4, 7), (5, 8)]:
        blocked = {0, 1, 2, s1, s2}
        seen = set(blocked)
        comps = []
        for u in range(n_rim, n):
            if u in seen:
                continue
            comp = set()
            q = deque([u])
            seen.add(u)
            while q:
                v = q.popleft()
                comp.add(v)
                for w in nbrs[v]:
                    if w not in seen:
                        seen.add(w)
                        q.append(w)
            comps.append(comp)
        # Wing components are the ones of size ~86 (not containing the other hubs)
        wing_comps = [c for c in comps if len(c) < 150]
        assert len(wing_comps) == 2, f"Expected 2 wing components for ({s1},{s2}), got {[len(c) for c in comps]}"
        for wc in sorted(wing_comps, key=lambda c: min(c)):
            # Verify checkSep2Closed
            for u in wc:
                for w in nbrs[u]:
                    assert w < n_rim or w in wc or w == s1 or w == s2
            seps.append((s1, s2, wc))
    return seps


def edge_weight_int(px: list[int], py: list[int], kap: list[int], x: int, y: int, z: int) -> int:
    dxy = py_diff = None
    dxy = px[y] - px[x]
    ey = py[y] - py[x]
    dzx = px[z] - px[x]
    ez = py[z] - py[x]
    dot0 = A_ANISO * (dzx * dxy) + B_ANISO * (ez * ey)
    dot_err = A_ANISO * (abs(dzx) + abs(dxy) + 1) + B_ANISO * (abs(ez) + abs(ey) + 1)
    kz = kap[z]
    return kz * dot0 - (abs(kz) + 1) * dot_err - abs(dot0)


def min_set_score_int_on(
    px: list[int], py: list[int], kap: list[int],
    A_set: list[int], x: int, y: int, ins: set[int], outs: set[int]
) -> int:
    dxy = px[y] - px[x]
    ey = py[y] - py[x]
    adxy = abs(dxy)
    aey = abs(ey)
    tot = 0
    for z in A_set:
        if z == x:
            continue
        if z in ins:
            dzx = px[z] - px[x]
            ez = py[z] - py[x]
            dot0 = A_ANISO * (dzx * dxy) + B_ANISO * (ez * ey)
            dot_err = A_ANISO * (abs(dzx) + adxy + 1) + B_ANISO * (abs(ez) + aey + 1)
            kz = kap[z]
            tot += kz * dot0 - (abs(kz) + 1) * dot_err - abs(dot0)
        elif z in outs:
            continue
        else:
            dzx = px[z] - px[x]
            ez = py[z] - py[x]
            dot0 = A_ANISO * (dzx * dxy) + B_ANISO * (ez * ey)
            dot_err = A_ANISO * (abs(dzx) + adxy + 1) + B_ANISO * (abs(ez) + aey + 1)
            kz = kap[z]
            w = kz * dot0 - (abs(kz) + 1) * dot_err - abs(dot0)
            if w < 0:
                tot += w
    return tot


def compute_comp_guards_for_node(
    nd: dict,
    nbrs: list[list[int]],
    sep2: list[tuple[int, int, set[int]]],
    px: list[int], py: list[int], kap: list[int],
) -> list[tuple[list[int], list[int]]]:
    """Compute minimal verified (gs, A0) component guards for a node (only needed if U fails directly)."""
    U = [int(u) for u in nd["U"]]
    U_set = set(U)
    pr = nd["proof"]
    vt = pr["var_table"]
    guards_map: dict[tuple[tuple[int, ...], tuple[int, ...]], tuple[list[int], list[int]]] = {}

    for cl, knd in zip(pr["orig_clauses_lrat"], pr["orig_kinds"]):
        if not knd.startswith("ovl_"):
            continue
        e0 = vt[cl[0] // 2 - 1]
        assert e0[0] == "P"
        x, y = int(e0[1]), int(e0[2])
        ins, outs, sep_outs = [], [], []
        for l in cl[1:]:
            pos = (l % 2 == 0)
            e = vt[l // 2 - 1]
            assert e[0] == "D"
            u, x2 = int(e[1]), int(e[2])
            if x2 == x:
                if pos:
                    outs.append(u)
                else:
                    ins.append(u)
            else:
                assert pos
                sep_outs.append((u, x2))
        outs_all = set(outs) | {u for u, _ in sep_outs}
        ins_set = set(ins)
        if ins_set & outs_all:
            continue
        # Test if U itself already yields positive score
        if ins_set.issubset(U_set - {x}) and min_set_score_int_on(px, py, kap, U, x, y, ins_set, outs_all) > 0:
            continue
        # Compute BFS reachable component of x in U \ outs_all
        seen = {x}
        q = deque([x])
        while q:
            v = q.popleft()
            for w in nbrs[v]:
                if w in U_set and w not in outs_all and w not in seen:
                    seen.add(w)
                    q.append(w)
        A0 = sorted(seen)
        gs = sorted({w for v in seen for w in nbrs[v] if w in U_set and w not in seen})
        assert set(gs).issubset(outs_all)
        key = (tuple(gs), tuple(A0))
        guards_map[key] = (gs, A0)

    # Sort by len(A0) ascending so find? picks the tightest matching guard!
    guards = sorted(guards_map.values(), key=lambda ga: (len(ga[1]), len(ga[0]), ga[0], ga[1]))
    # Verify checkCompGuardClosed
    for gs, A0 in guards:
        gs_s, A0_s = set(gs), set(A0)
        for v in A0:
            assert v >= 3 and v in U_set
            for w in nbrs[v]:
                assert w < 3 or w not in U_set or w in A0_s or w in gs_s
    return guards


def verify_node_py(
    nm: str,
    nd: dict,
    nodes: dict[str, dict],
    n: int,
    n_rim: int,
    nbrs: list[list[int]],
    sep2: list[tuple[int, int, set[int]]],
    comp_guards: list[tuple[list[int], list[int]]],
    px: list[int],
    py: list[int],
    kap: list[int],
) -> None:
    """100% exact Python mirror of HierLrat.checkSubOrigClause + checkSubgraphCovers."""
    U = [int(u) for u in nd["U"]]
    U_set = set(U)
    assert len(U) == len(U_set) and all(u >= n_rim for u in U)
    fb = [(int(a), int(b)) for a, b in nd["fb"]]
    fb_set = set(fb)
    is_root = (nm == "L4_global")

    if not is_root:
        out_edges = [(int(a), int(b)) for a, b in nd["lemma_edges"]]
        out_set = set(out_edges)
        assert fb_set.issubset(out_set), f"{nm}: fb not covered by lemma_edges"
        for u in U:
            for b in nbrs[u]:
                assert b < n_rim or b in U_set or (b, u) in out_set, f"{nm}: entry ({b},{u}) not covered"
    else:
        assert fb == []
        assert U_set == set(range(n_rim, n))

    child_edge_lists = [[(int(a), int(b)) for a, b in nodes[d]["lemma_edges"]] for d in nd["deps"]]
    nbrs_set = [set(nb) for nb in nbrs]
    pr = nd["proof"]
    vt = pr["var_table"]
    assert pr["derived_clauses_lrat"][-1] == [], f"{nm}: last clause not empty"
    assert not pr["has_rat"] and pr["lrat_sim_ok"], f"{nm}: not verified pure RUP"

    def dec_lit(l: int):
        pos = (l % 2 == 0)
        vid = l // 2
        if vid < 1 or vid > len(vt):
            return (pos, None)
        e = vt[vid - 1]
        if e[0] == "P":
            return (pos, ("P", int(e[1]), int(e[2])))
        if e[0] == "D":
            return (pos, ("D", int(e[1]), int(e[2])))
        return (pos, None)

    for ci, (cl, knd) in enumerate(zip(pr["orig_clauses_lrat"], pr["orig_kinds"])):
        assert len(cl) >= 1
        p0, v0 = dec_lit(cl[0])
        rest = cl[1:]
        rest_dec = [dec_lit(l) for l in rest]

        # 1. checkSubStructClause
        ok_struct = False
        if p0 and v0 is not None and v0[0] == "P":
            z = v0[1]
            if z >= n_rim and z in U_set:
                pos_ps = {dec_lit(l)[1][2] for l in cl if dec_lit(l)[0] and dec_lit(l)[1] is not None and dec_lit(l)[1][0] == "P" and dec_lit(l)[1][1] == z}
                ok_struct = all((z, w) in fb_set or w in pos_ps for w in nbrs[z])
        elif (not p0) and v0 is not None and v0[0] == "D":
            z, x = v0[1], v0[2]
            if len(rest_dec) == 1:
                p1, v1 = rest_dec[0]
                if (not p1) and v1 is not None and v1[0] == "D":
                    ok_struct = (z == v1[2] and x == v1[1] and z != x)
        elif (not p0) and v0 is not None and v0[0] == "P":
            z, w = v0[1], v0[2]
            if len(rest_dec) == 1:
                p1, v1 = rest_dec[0]
                if v1 is not None:
                    if (not p1) and v1[0] == "P":
                        ok_struct = (z == v1[1] and w != v1[2])
                    elif p1 and v1[0] == "D":
                        ok_struct = (z >= n_rim and z == v1[1] and w == v1[2] and z != w)
                    elif (not p1) and v1[0] == "D":
                        zp, xp = v1[1], v1[2]
                        ok_struct = (
                            (z == zp and w < n_rim and xp >= n_rim)
                            or (z == zp and z in U_set and xp in U_set and w not in U_set)
                            or (z >= n_rim and zp == w and xp == z)
                        )
            elif len(rest_dec) == 2:
                (p1, v1), (p2, v2) = rest_dec
                if v1 is not None and v2 is not None and v1[0] == "D" and v2[0] == "D":
                    if (not p1) and p2:
                        a, b = v1[1], v1[2]
                        c, d = v2[1], v2[2]
                        ok_struct = (
                            (z >= n_rim and a == w and c == z and b == d and z != b)
                            or (z >= n_rim and a == z and c == w and b == d and w != b)
                            or (
                                a == z and b >= n_rim and any(
                                    (
                                        (s1 == z and ((c == s2 and d == b and s2 != b) or (c == w and d == s2 and w != s2)) and w in inA and b not in inA and b != s1 and b != s2)
                                        or (s2 == z and ((c == s1 and d == b and s1 != b) or (c == w and d == s1 and w != s1)) and w in inA and b not in inA and b != s1 and b != s2)
                                    )
                                    for s1, s2, inA in sep2
                                )
                            )
                        )
                    elif p1 and (not p2):
                        c, d = v1[1], v1[2]
                        a, b = v2[1], v2[2]
                        ok_struct = (
                            (z >= n_rim and a == w and c == z and b == d and z != b)
                            or (z >= n_rim and a == z and c == w and b == d and w != b)
                        )
        if ok_struct:
            continue

        # 2. checkSubOvlEdge
        ok_ovl = False
        if (not p0) and v0 is not None and v0[0] == "P":
            x, y = v0[1], v0[2]
            if x >= n_rim and x in U_set:
                ins, outs, sep_outs = [], [], []
                tail_ok = True
                for p, v in rest_dec:
                    if v is None or v[0] != "D":
                        tail_ok = False
                        break
                    z, xp = v[1], v[2]
                    if xp == x:
                        if p:
                            outs.append(z)
                        else:
                            ins.append(z)
                    elif p:
                        sep_outs.append((z, xp))
                    else:
                        tail_ok = False
                        break
                if tail_ok:
                    outs_s = set(outs)
                    sep_ok = all(
                        any(
                            ((a == s1 and b in outs_s) or (b == s1 and a in outs_s))
                            and (u in inA) and (x not in inA) and (x != a) and (x != b) and (u != s1)
                            for a, b, inA in sep2
                        )
                        for u, s1 in sep_outs
                    )
                    if sep_ok:
                        outs_all = outs_s | {u for u, _ in sep_outs}
                        ins_s = set(ins)
                        if ins_s & outs_all:
                            ok_ovl = True
                        else:
                            A_set = U
                            for gs, A0 in comp_guards:
                                if x in A0 and all(g in outs_all for g in gs):
                                    A_set = A0
                                    break
                            A_s = set(A_set)
                            if all(z in A_s and z != x for z in ins):
                                sc = min_set_score_int_on(px, py, kap, A_set, x, y, ins_s, outs_all)
                                ok_ovl = (sc > 0)
        if ok_ovl:
            continue

        # 3. checkChildLemmaClause
        dec_all = [(p0, v0)] + rest_dec
        ok_child = False
        for ce in child_edge_lists:
            if all(
                (u, w) in fb_set
                or (u >= n_rim and u not in U_set and w in U_set and u in nbrs_set[w])
                or any(
                    v is not None and v[0] == "P" and ((p and u == v[1] and w == v[2]) or ((not p) and u == v[1] and w != v[2]))
                    for p, v in dec_all
                )
                for u, w in ce
            ):
                ok_child = True
                break
        assert ok_child, f"Node {nm} clause {ci} ({knd}) FAILED Python mirror! dec={dec_all}"


def _build_bittree_expr(elems: list[str]) -> str:
    if not elems:
        return "BitTree.empty"
    x = elems[0]
    rest = elems[1:]
    l = _build_bittree_expr(rest[0::2])
    r = _build_bittree_expr(rest[1::2])
    return f"(BitTree.node ({x}) {l} {r})"


def chunked_bittree_lines(name: str, ty: str, elems: list[str], chunk_sz: int = 120, is_private: bool = False) -> list[str]:
    """Emit a direct literal `BitTree` (ZERO `BitTree.ofList` kernel overhead!), split into
    balanced sub-trees of <= `chunk_sz` nodes so elaboration stays tiny and fast."""
    vis = "private" if is_private else "@[expose]"
    lines: list[str] = []
    sub_idx = [0]

    def emit_sub(sub_elems: list[str]) -> str:
        if not sub_elems:
            return "BitTree.empty"
        if len(sub_elems) <= chunk_sz:
            k = sub_idx[0]
            sub_idx[0] += 1
            sname = f"{name}_s{k}"
            lines.append(f"{vis} def {sname} : BitTree ({ty}) := {_build_bittree_expr(sub_elems)}")
            return sname
        x = sub_elems[0]
        rest = sub_elems[1:]
        l_ref = emit_sub(rest[0::2])
        r_ref = emit_sub(rest[1::2])
        return f"(BitTree.node ({x}) {l_ref} {r_ref})"

    root = emit_sub(elems)
    lines.append(f"{vis} def {name} : BitTree ({ty}) := {root}")
    lines.append("")
    return lines


def lean_ident(nm: str) -> str:
    return nm.replace("-", "_")


def emit_base_data(
    n: int, n_rim: int, faces: list[tuple[int, int, int]],
    int_edges: list[tuple[int, int]], nbrs: list[list[int]],
    leftF: dict[tuple[int, int], int],
    rim_par: list[int], rim_dep: list[int],
    dual_par: list[int], dual_dep: list[int],
    px: list[int], py: list[int], kap: list[int],
    sep2: list[tuple[int, int, set[int]]],
) -> str:
    n_faces = len(faces)
    n_edges = len(int_edges)
    edge_idx_map: dict[tuple[int, int], int] = {}
    for ei, (u, v) in enumerate(int_edges):
        edge_idx_map[(u, v)] = ei
        edge_idx_map[(v, u)] = ei
    par_edge_idx = [edge_idx_map[(u, rim_par[u])] if u >= n_rim else 0 for u in range(n)]
    # For each face f > 0, find the shared interior edge between f and dual_par[f]
    face_vsets = [set(f) for f in faces]
    dual_edge_idx = [0] * n_faces
    for fi in range(1, n_faces):
        g = dual_par[fi]
        shared = sorted(face_vsets[fi] & face_vsets[g])
        assert len(shared) == 2
        dual_edge_idx[fi] = edge_idx_map[(shared[0], shared[1])]

    lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "public import Durer.AsymptoticCapBridge.HierLrat",
        "public import Durer.AsymptoticCapBridge.FastCap",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
        f"@[expose] def capN : ℕ := {n}",
        f"@[expose] def capNRim : ℕ := {n_rim}",
        "",
    ]
    # Faces & intEdges in chunks
    f_parts = []
    for ci in range(0, n_faces, 200):
        pn = f"capFaces_c{ci // 200}"
        f_parts.append(pn)
        part = faces[ci:ci + 200]
        lines.append(f"@[expose] def {pn} : List (Fin {n} × Fin {n} × Fin {n}) := [")
        for j, (a, b, c) in enumerate(part):
            sep = "," if j + 1 < len(part) else ""
            lines.append(f"  ({a}, {b}, {c}){sep}")
        lines.append("]")
        lines.append("")
    lines.append(f"@[expose] def capFacesList : List (Fin {n} × Fin {n} × Fin {n}) := {' ++ '.join(f_parts)}")
    lines.append("")

    e_parts = []
    for ci in range(0, n_edges, 250):
        pn = f"capIntEdges_c{ci // 250}"
        e_parts.append(pn)
        part = int_edges[ci:ci + 250]
        lines.append(f"@[expose] def {pn} : List (Fin {n} × Fin {n}) := [")
        for j, (u, v) in enumerate(part):
            sep = "," if j + 1 < len(part) else ""
            lines.append(f"  ({u}, {v}){sep}")
        lines.append("]")
        lines.append("")
    lines.append(f"@[expose] def capIntEdgesList : List (Fin {n} × Fin {n}) := {' ++ '.join(e_parts)}")
    lines.append("")

    # BitTree-backed O(log F) / O(log E) face & edge accessors (eliminates all O(F^2)/O(E^2) list indexing!)
    face_elems = [f"({a}, {b}, {c})" for a, b, c in faces]
    lines.extend(chunked_bittree_lines("capFacesTree", f"Fin {n} × Fin {n} × Fin {n}", face_elems, 120))
    lines.append(f"@[expose] def capFaceGet (fi : Fin {n_faces}) : Fin {n} × Fin {n} × Fin {n} := capFacesTree.getD fi.val (0, 0, 0)")
    lines.append("")

    edge_elems = [f"({u}, {v})" for u, v in int_edges]
    lines.extend(chunked_bittree_lines("capIntEdgesTree", f"Fin {n} × Fin {n}", edge_elems, 140))
    lines.append(f"@[expose] def capEdgeGet (ei : Fin {n_edges}) : Fin {n} × Fin {n} := capIntEdgesTree.getD ei.val (0, 0)")
    lines.append("")

    # nbrs, leftF, edgeIdx, BFS tree tables via direct literal BitTree (0 `by decide`, 0 `BitTree.ofList`!)
    nbr_elems = ["[" + ", ".join(str(w) for w in nbrs[v]) + "]" for v in range(n)]
    lines.extend(chunked_bittree_lines("capNbrsTree", f"List (Fin {n})", nbr_elems, 80))
    lines.append(f"@[expose] def capNbrs (v : Fin {n}) : List (Fin {n}) := capNbrsTree.getD v.val []")
    lines.append("")

    lf_full = dict(leftF)
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            lf_full[(u, v)] = fi
    lf_by_a: list[list[tuple[int, int]]] = [[] for _ in range(n)]
    for (a, b), fi in sorted(lf_full.items()):
        lf_by_a[a].append((b, fi))
    lf_elems = [
        "[" + ", ".join(f"({b}, {fi})" for b, fi in lf_by_a[a]) + "]"
        for a in range(n)
    ]
    lines.extend(chunked_bittree_lines("capLeftFTree", f"List (ℕ × Fin {n_faces})", lf_elems, 80))
    lines.extend([
        f"@[expose] def assocLookupF (b : ℕ) : List (ℕ × Fin {n_faces}) → Fin {n_faces}",
        "  | [] => 0",
        "  | (k, fi) :: rest => if k == b then fi else assocLookupF b rest",
        "",
        f"@[expose] def capLeftF (a b : Fin {n}) : Fin {n_faces} := assocLookupF b.val (capLeftFTree.getD a.val [])",
        "",
    ])

    eidx_elems = [
        "[" + ", ".join(f"({b}, {edge_idx_map[(a, b)]})" for b in nbrs[a]) + "]"
        for a in range(n)
    ]
    lines.extend(chunked_bittree_lines("capEdgeIdxTree", f"List (ℕ × Fin {n_edges})", eidx_elems, 80))
    lines.extend([
        f"@[expose] def assocLookupE (b : ℕ) : List (ℕ × Fin {n_edges}) → Fin {n_edges}",
        "  | [] => 0",
        "  | (k, ei) :: rest => if k == b then ei else assocLookupE b rest",
        "",
        f"@[expose] def capEdgeIdx (a b : Fin {n}) : Fin {n_edges} := assocLookupE b.val (capEdgeIdxTree.getD a.val [])",
        "",
    ])

    lines.extend(chunked_bittree_lines("capParRimTree", f"Fin {n}", [str(p) for p in rim_par], 140))
    lines.append(f"@[expose] def capParRim (u : Fin {n}) : Fin {n} := capParRimTree.getD u.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capDepRimTree", "ℕ", [str(d) for d in rim_dep], 140))
    lines.append(f"@[expose] def capDepRim (u : Fin {n}) : ℕ := capDepRimTree.getD u.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capParEdgeIdxTree", f"Fin {n_edges}", [str(ei) for ei in par_edge_idx], 140))
    lines.append(f"@[expose] def capParEdgeIdx (u : Fin {n}) : Fin {n_edges} := capParEdgeIdxTree.getD u.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capDualParTree", f"Fin {n_faces}", [str(p) for p in dual_par], 140))
    lines.append(f"@[expose] def capDualPar (f : Fin {n_faces}) : Fin {n_faces} := capDualParTree.getD f.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capDualDepTree", "ℕ", [str(d) for d in dual_dep], 140))
    lines.append(f"@[expose] def capDualDep (f : Fin {n_faces}) : ℕ := capDualDepTree.getD f.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capDualEdgeIdxTree", f"Fin {n_edges}", [str(ei) for ei in dual_edge_idx], 140))
    lines.append(f"@[expose] def capDualEdgeIdx (f : Fin {n_faces}) : Fin {n_edges} := capDualEdgeIdxTree.getD f.val 0")
    lines.append("")

    # Fast O(F log F) CapComplex construction using BitTree faceGet/edgeGet, split per conjunct so peak kernel RAM stays tiny!
    lines.extend([
        f"private lemma hFC_0 : decide (3 ≤ {n_rim} ∧ {n_rim} ≤ {n} ∧ 0 < capFacesList.length ∧ capIntEdgesList.length = ({n} - {n_rim}) + capFacesList.length - 1) = true := by decide +kernel",
        "private lemma hFC_1 : checkIdxTreeMatch capFacesList capFaceGet = true := by decide +kernel",
        "private lemma hFC_2 : checkIdxTreeMatch capIntEdgesList capEdgeGet = true := by decide +kernel",
        "private lemma hFC_3 : capIntEdgesList.all (fun e => decide (e.1.val < e.2.val)) = true := by decide +kernel",
        "private lemma hFC_4 : isStrictlySorted ltPairNat (capIntEdgesList.map fun e => (e.1.val, e.2.val)) = true := by decide +kernel",
        "private lemma hFC_5 : (List.finRange capFacesList.length).all (fun fi => let f := capFaceGet fi; capLeftF f.1 f.2.1 == fi && capLeftF f.2.1 f.2.2 == fi && capLeftF f.2.2 f.1 == fi) = true := by decide +kernel",
        "private lemma hFC_6 : capFacesList.all (fun f => f.1 != f.2.1 && f.2.1 != f.2.2 && f.2.2 != f.1) = true := by decide +kernel",
        "private lemma hFC_7 : capIntEdgesList.all (fun e => let f1 := capLeftF e.1 e.2; let f2 := capLeftF e.2 e.1; (f1 != f2) && hasDirEdgeB (capFaceGet f1) e.1 e.2 && hasDirEdgeB (capFaceGet f2) e.2 e.1) = true := by decide +kernel",
        f"private def fc8Pred (fi : Fin capFacesList.length) : Bool :=",
        "  let f := capFaceGet fi",
        f"  let chkV (v w1 w2 : Fin {n}) : Bool :=",
        f"    if v.val < {n_rim} then true",
        "    else",
        "      let i1 := capEdgeIdx v w1",
        "      let i2 := capEdgeIdx v w2",
        "      let e1 := capEdgeGet i1",
        "      let e2 := capEdgeGet i2",
        "      (i1 != i2) &&",
        "      ((e1.1 == v && e1.2 == w1) || (e1.1 == w1 && e1.2 == v)) &&",
        "      ((e2.1 == v && e2.2 == w2) || (e2.1 == w2 && e2.2 == v))",
        "  chkV f.1 f.2.1 f.2.2 && chkV f.2.1 f.2.2 f.1 && chkV f.2.2 f.1 f.2.1",
        "private lemma hFC_8a : finRangeSlice capFacesList.length 0 360 fc8Pred = true := by decide +kernel",
        "private lemma hFC_8b : finRangeSlice capFacesList.length 360 720 fc8Pred = true := by decide +kernel",
        f"private lemma hFC_8c : finRangeSlice capFacesList.length 720 {n_faces} fc8Pred = true := by decide +kernel",
        "private lemma hFC_8 : (List.finRange capFacesList.length).all fc8Pred = true := by",
        "  refine finRangeAll_of_slices fun fi => ?_",
        "  have hfi := fi.isLt",
        "  by_cases h0 : fi.val < 360",
        "  · exact finRangeSlice_sound hFC_8a fi (Nat.zero_le _) h0",
        "  · by_cases h1 : fi.val < 720",
        "    · exact finRangeSlice_sound hFC_8b fi (by omega) h1",
        "    · exact finRangeSlice_sound hFC_8c fi (by omega) hfi",
        f"private lemma hFC_9 : (List.finRange {n}).all (fun u => decide (capDepRim u ≤ {n}) && if u.val < {n_rim} then true else let p := capParRim u; let e := capEdgeGet (capParEdgeIdx u); ((e.1 == u && e.2 == p) || (e.1 == p && e.2 == u)) && decide (capDepRim p < capDepRim u)) = true := by decide +kernel",
        "private lemma hFC_10 : (List.finRange capFacesList.length).all (fun fi => decide (capDualDep fi ≤ capFacesList.length) && if fi.val == 0 then true else let g := capDualPar fi; let e := capEdgeGet (capDualEdgeIdx fi); let f1 := capFaceGet fi; let f2 := capFaceGet g; (fi != g) && ((e.1 == f1.1 || e.1 == f1.2.1 || e.1 == f1.2.2) && (e.2 == f1.1 || e.2 == f1.2.1 || e.2 == f1.2.2)) && ((e.1 == f2.1 || e.1 == f2.2.1 || e.1 == f2.2.2) && (e.2 == f2.1 || e.2 == f2.2.1 || e.2 == f2.2.2)) && decide (capDualDep g < capDualDep fi)) = true := by decide +kernel",
        "",
        f"lemma hFastCap : checkFastCapComplex {n} {n_rim} capFacesList capIntEdgesList",
        "    capFaceGet capEdgeGet capLeftF capEdgeIdx capParRim capDepRim capParEdgeIdx capDualPar capDualDep capDualEdgeIdx = true := by",
        "  unfold checkFastCapComplex",
        "  simp only [Bool.and_eq_true]",
        "  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hFC_0, hFC_1⟩, hFC_2⟩, hFC_3⟩, hFC_4⟩, hFC_5⟩, hFC_6⟩, hFC_7⟩, hFC_8⟩, hFC_9⟩, hFC_10⟩",
        "",
        f"@[expose] def capC : CapComplex :=",
        f"  mkFastCapComplex {n} {n_rim} capFacesList capIntEdgesList",
        "    capFaceGet capEdgeGet capLeftF capEdgeIdx capParRim capDepRim capParEdgeIdx capDualPar capDualDep capDualEdgeIdx hFastCap",
        "",
        "lemma hFaceGetMatch : checkIdxTreeMatch capC.faces capFaceGet = true := hFC_1",
        "lemma hEdgeGetMatch : checkIdxTreeMatch capC.intEdges capEdgeGet = true := hFC_2",
        "private lemma hNbrsFast : checkNbrsFast capC capEdgeGet capEdgeIdx capNbrs = true := by decide +kernel",
        "lemma hNbrs : checkNbrs capC capNbrs = true := checkNbrs_of_fast capC capEdgeGet capEdgeIdx capNbrs hEdgeGetMatch hNbrsFast",
        "private lemma hLeftFFast : checkLeftFFast capC capFaceGet capNbrs capLeftF = true := by decide +kernel",
        "lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := checkLeftF_of_fast capC capFaceGet capNbrs capLeftF hFaceGetMatch hLeftFFast",
        "private lemma hMeshFast : checkCapTriangulationMeshFast capC capFaceGet capNbrs capLeftF = true := by decide +kernel",
        "lemma hMesh : checkCapTriangulationMesh capC capNbrs = true := checkCapTriangulationMesh_of_fast capC capFaceGet capNbrs capLeftF hFaceGetMatch hMeshFast",
        "",
        f"@[expose] def capPScale : ℕ := {P_SCALE}",
        f"@[expose] def capKapScale : ℕ := {KAP_SCALE}",
        "",
    ])
    lines.extend(chunked_bittree_lines("capPxTree", "ℤ", [str(v) for v in px], 140))
    lines.append(f"@[expose] def capPx (v : Fin {n}) : ℤ := capPxTree.getD v.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capPyTree", "ℤ", [str(v) for v in py], 140))
    lines.append(f"@[expose] def capPy (v : Fin {n}) : ℤ := capPyTree.getD v.val 0")
    lines.append("")
    lines.extend(chunked_bittree_lines("capKapTree", "ℤ", [str(v) for v in kap], 140))
    lines.append(f"@[expose] def capKap (v : Fin {n}) : ℤ := capKapTree.getD v.val 0")
    lines.append("")

    # 6 sector 2-separators using direct literal BitTree Bool
    for idx, (s1, s2, wc) in enumerate(sep2):
        bits = ["true" if v in wc else "false" for v in range(n)]
        lines.extend(chunked_bittree_lines(f"sep2MaskTree_{idx}", "Bool", bits, 140))
        lines.append(f"@[expose] def sep2Mask_{idx} (v : Fin {n}) : Bool := sep2MaskTree_{idx}.getD v.val false")
        lines.append("")
    sep_entries = ", ".join(f"({s1}, {s2}, sep2Mask_{idx})" for idx, (s1, s2, _) in enumerate(sep2))
    lines.append(f"@[expose] def capSep2 : List (Fin {n} × Fin {n} × (Fin {n} → Bool)) := [{sep_entries}]")
    lines.append("")
    lines.append("lemma hSep2 : capSep2.all (fun (s1, s2, inA) => checkSep2Closed capC capNbrs s1 s2 inA) = true := by decide +kernel")
    lines.append("")
    lines.append(f"end {MOD_PREFIX}")
    lines.append("")
    lines.append("end")
    write_if_changed(os.path.join(OUT_DIR, "BaseData.lean"), "\n".join(lines) + "\n")
    return f"{MOD_PREFIX}.BaseData"


def emit_geom_and_kap_data(
    n: int, n_faces: int,
    bary: list[tuple[Fraction, Fraction, Fraction]],
    P: list[tuple[Fraction, Fraction]],
    Z: list[Fraction],
    grads: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    kap_dens: list[int],
) -> list[str]:
    pr_order = sorted(range(n), key=lambda v: (P[v][0], P[v][1]))
    # GeomData.lean
    glines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        f"public import {MOD_PREFIX}.BaseData",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
    ]
    ord_parts = []
    for ci in range(0, n, 150):
        pn = f"capPROrder_c{ci // 150}"
        ord_parts.append(pn)
        part = pr_order[ci:ci + 150]
        glines.append(f"@[expose] def {pn} : List (Fin {n}) := [{', '.join(str(v) for v in part)}]")
    glines.append(f"@[expose] def capPROrder : List (Fin {n}) := {' ++ '.join(ord_parts)}")
    glines.append("")
    bary_elems = [f"({rawrat_lit(b0)}, {rawrat_lit(b1)}, {rawrat_lit(b2)})" for b0, b1, b2 in bary]
    glines.extend(chunked_bittree_lines("capBaryTree", "RawRat × RawRat × RawRat", bary_elems, 60))
    glines.append(f"@[expose] def capBaryR (v : Fin {n}) : RawRat × RawRat × RawRat := capBaryTree.getD v.val ((0, 1), (0, 1), (0, 1))")
    glines.append(f"@[expose] def capPR (v : Fin {n}) : RawRat × RawRat := baryToPQRaw (capBaryR v)")
    glines.append("")
    z_elems = [rawrat_lit(z) for z in Z]
    glines.extend(chunked_bittree_lines("capZTree", "RawRat", z_elems, 80))
    glines.append(f"@[expose] def capZR (v : Fin {n}) : RawRat := capZTree.getD v.val (0, 1)")
    glines.append("")
    grad_elems = [f"({rawrat_lit(gx)}, {rawrat_lit(gy)})" for gx, gy in grads]
    glines.extend(chunked_bittree_lines("capGradTree", "RawRat × RawRat", grad_elems, 60))
    glines.append(f"@[expose] def capGradR (fi : Fin {n_faces}) : RawRat × RawRat := capGradTree.getD fi.val ((0, 1), (0, 1))")
    glines.append("")
    glines.append(f"end {MOD_PREFIX}")
    glines.append("")
    glines.append("end")
    write_if_changed(os.path.join(OUT_DIR, "GeomData.lean"), "\n".join(glines) + "\n")

    # KapData.lean (isolated because hub vertices have ~19k-bit kap & ~39k-bit kapDen)
    klines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        f"public import {MOD_PREFIX}.BaseData",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
    ]
    kap_elems = [rawrat_lit(k) for k in kaps]
    klines.extend(chunked_bittree_lines("capKapRTree", "RawRat", kap_elems, 40))
    klines.append(f"@[expose] def capKapR (v : Fin {n}) : RawRat := capKapRTree.getD v.val (0, 1)")
    klines.append("")
    kden_elems = [str(kd) for kd in kap_dens]
    klines.extend(chunked_bittree_lines("capKapDenTree", "ℕ", kden_elems, 40))
    klines.append(f"@[expose] def capKapDen (v : Fin {n}) : ℕ := capKapDenTree.getD v.val 1")
    klines.append("")
    klines.append(f"end {MOD_PREFIX}")
    klines.append("")
    klines.append("end")
    write_if_changed(os.path.join(OUT_DIR, "KapData.lean"), "\n".join(klines) + "\n")

    # GeomCert.lean (ZERO O(n^2) or O(F^2) kernel checks!)
    gclines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "public import Durer.AsymptoticCapBridge.FastCap",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.GeomData",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
        "lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel",
        "private lemma hDistFast : checkPRDistinctFast capPR capPROrder = true := by decide +kernel",
        "lemma hDist : checkPRDistinct capPR = true := checkPRDistinct_of_fast capPR capPROrder hDistFast",
        "private lemma hPosList : capC.faces.all (fun f => (det2Raw (capPR f.1) (capPR f.2.1) (capPR f.2.2)).pos) = true := by decide +kernel",
        "lemma hPos : checkFacesPosRaw capC capPR = true := checkFacesPosRaw_of_list capC capPR hPosList",
        "lemma hFDist : checkCapFacesDistinct capC = true := checkCapFacesDistinct_of_pos_mesh hDen hPos hMesh",
        "lemma hShared : checkCapSharedEdgesInt capC = true := checkCapSharedEdgesInt_of_mesh hDen hPos hMesh hNbrs",
        "lemma hOpp : checkEdgeOppOrient capC = true := checkEdgeOppOrient_of_mesh hDen hPos hMesh hNbrs hLeftF",
        "",
        "@[expose] noncomputable def capAC : AsymptoticCap :=",
        f"  ofAnisoRatCap {A_ANISO} {B_ANISO} (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp",
        "",
        f"private lemma hGrad_s0 : finRangeSlice {n_faces} 0 265 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel",
        f"private lemma hGrad_s1 : finRangeSlice {n_faces} 265 530 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel",
        f"private lemma hGrad_s2 : finRangeSlice {n_faces} 530 795 (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel",
        f"private lemma hGrad_s3 : finRangeSlice {n_faces} 795 {n_faces} (checkGradFaceFast capC capFaceGet capPR capZR capGradR) = true := by decide +kernel",
        "",
        "lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by",
        "  refine checkGradsRaw_of_fast capC capFaceGet capPR capZR capGradR hFaceGetMatch (fun i => ?_)",
        "  have hi := i.isLt",
        "  by_cases h0 : i.val < 265",
        "  · exact finRangeSlice_sound hGrad_s0 i (Nat.zero_le _) h0",
        "  · by_cases h1 : i.val < 530",
        "    · exact finRangeSlice_sound hGrad_s1 i (by omega) h1",
        "    · by_cases h2 : i.val < 795",
        "      · exact finRangeSlice_sound hGrad_s2 i (by omega) h2",
        "      · exact finRangeSlice_sound hGrad_s3 i (by omega) hi",
        "",
        f"end {MOD_PREFIX}",
        "",
        "end",
    ]
    write_if_changed(os.path.join(OUT_DIR, "GeomCert.lean"), "\n".join(gclines) + "\n")

    # KapCert.lean (isolate giant hub vertices 3, 4, 5 into their own slices!)
    kclines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "public import Durer.AsymptoticCapBridge.FastCap",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.GeomData",
        f"public import {MOD_PREFIX}.KapData",
        f"public import {MOD_PREFIX}.GeomCert",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
        f"private def kapVertPred (z : Fin {n}) : Bool :=",
        "  if z.val < capC.nRim then true",
        "  else",
        "    let D := capKapDen z",
        "    let kz := capKapR z",
        "    let terms := (capNbrs z).map fun w => det2Raw0 (capGradR (capLeftF w z)) (capGradR (capLeftF z w))",
        "    let divOk := terms.all fun t => decide (0 < t.2 ∧ D % t.2 = 0)",
        "    let sumNum : ℤ := (terms.map fun t => t.1 * Int.ofNat (D / t.2)).sum",
        "    decide (0 < D ∧ 0 < kz.2) && divOk &&",
        "      decide (2 * kz.1 * Int.ofNat D = sumNum * Int.ofNat kz.2)",
        "",
        f"private lemma hKap_0_3 : finRangeSlice {n} 0 3 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_3 : finRangeSlice {n} 3 4 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_4 : finRangeSlice {n} 4 5 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_5 : finRangeSlice {n} 5 6 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_6_180 : finRangeSlice {n} 6 180 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_180_360 : finRangeSlice {n} 180 360 kapVertPred = true := by decide +kernel",
        f"private lemma hKap_360_end : finRangeSlice {n} 360 {n} kapVertPred = true := by decide +kernel",
        "",
        "lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by",
        "  unfold checkKappasRaw",
        "  refine finRangeAll_of_slices fun z => ?_",
        "  change kapVertPred z = true",
        "  have hz := z.isLt",
        "  by_cases h0 : z.val < 3",
        "  · exact finRangeSlice_sound hKap_0_3 z (Nat.zero_le _) h0",
        "  · by_cases h1 : z.val < 4",
        "    · exact finRangeSlice_sound hKap_3 z (by omega) h1",
        "    · by_cases h2 : z.val < 5",
        "      · exact finRangeSlice_sound hKap_4 z (by omega) h2",
        "      · by_cases h3 : z.val < 6",
        "        · exact finRangeSlice_sound hKap_5 z (by omega) h3",
        "        · by_cases h4 : z.val < 180",
        "          · exact finRangeSlice_sound hKap_6_180 z (by omega) h4",
        "          · by_cases h5 : z.val < 360",
        "            · exact finRangeSlice_sound hKap_180_360 z (by omega) h5",
        "            · exact finRangeSlice_sound hKap_360_end z (by omega) hz",
        "",
        "lemma hCoordKapBnd : checkCoordKapFloor capPScale capKapScale capC capPR capKapR capPx capPy capKap = true := by decide +kernel",
        "",
        f"end {MOD_PREFIX}",
        "",
        "end",
    ]
    write_if_changed(os.path.join(OUT_DIR, "KapCert.lean"), "\n".join(kclines) + "\n")

    return [
        f"{MOD_PREFIX}.GeomData",
        f"{MOD_PREFIX}.KapData",
        f"{MOD_PREFIX}.GeomCert",
        f"{MOD_PREFIX}.KapCert",
    ]


def emit_regtet_cert(n: int, faces: list[tuple[int, int, int]]) -> list[str]:
    # 1. RegTetCapCert.lean: fast BitTree local concavity (4 slices) + fast list flat-angle checks
    cap_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.LargeTetBridge",
        "public import Durer.AsymptoticCapBridge.FastCap",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.GeomData",
        f"public import {MOD_PREFIX}.GeomCert",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
        "private lemma hBaryHdr : checkBaryCap0HeaderFast capC (by decide) capBaryR capZR = true := by decide +kernel",
        f"private lemma hLoc_s0 : finRangeSlice {n} 0 135 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel",
        f"private lemma hLoc_s1 : finRangeSlice {n} 135 270 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel",
        f"private lemma hLoc_s2 : finRangeSlice {n} 270 405 (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel",
        f"private lemma hLoc_s3 : finRangeSlice {n} 405 {n} (checkLocalConcaveVertFast capC capFaceGet capBaryR capZR capNbrs capLeftF) = true := by decide +kernel",
        "",
        "theorem hBaryCap0Local : checkBaryCap0LocalRaw capC (by decide) capBaryR capZR capNbrs capLeftF = true := by",
        "  refine checkBaryCap0LocalRaw_of_fast capC (by decide) capFaceGet capBaryR capZR capNbrs capLeftF hFaceGetMatch hBaryHdr hMesh hLeftF (fun u => ?_)",
        "  have hu := u.isLt",
        "  by_cases h0 : u.val < 135",
        "  · exact finRangeSlice_sound hLoc_s0 u (Nat.zero_le _) h0",
        "  · by_cases h1 : u.val < 270",
        "    · exact finRangeSlice_sound hLoc_s1 u (by omega) h1",
        "    · by_cases h2 : u.val < 405",
        "      · exact finRangeSlice_sound hLoc_s2 u (by omega) h2",
        "      · exact finRangeSlice_sound hLoc_s3 u (by omega) hu",
        "",
        f"private def flatAngPred (i : Fin {len(faces)}) : Bool :=",
        "  let f := capFaceGet i",
        "  let pa := capPR f.1; let pb := capPR f.2.1; let pc := capPR f.2.2",
        "  cosGtAniso26NegRaw (sub2Raw pb pa) (sub2Raw pc pa) (-88171) 100000 &&",
        "  cosGtAniso26NegRaw (sub2Raw pa pb) (sub2Raw pc pb) (-88171) 100000 &&",
        "  cosGtAniso26NegRaw (sub2Raw pa pc) (sub2Raw pb pc) (-88171) 100000",
        "",
        f"private lemma hFlat_s0 : finRangeSlice {len(faces)} 0 135 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s1 : finRangeSlice {len(faces)} 135 270 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s2 : finRangeSlice {len(faces)} 270 405 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s3 : finRangeSlice {len(faces)} 405 540 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s4 : finRangeSlice {len(faces)} 540 675 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s5 : finRangeSlice {len(faces)} 675 810 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s6 : finRangeSlice {len(faces)} 810 945 flatAngPred = true := by decide +kernel",
        f"private lemma hFlat_s7 : finRangeSlice {len(faces)} 945 {len(faces)} flatAngPred = true := by decide +kernel",
        "",
        "theorem hFlatMaxAngle15185 : checkCapFlatMaxAngleAniso26 capC capPR (-88171) 100000 = true := by",
        "  have hfg : ∀ i : Fin capC.faces.length, capFaceGet i = capC.faces[i] := idxTreeMatch_eq capC.faces capFaceGet hFaceGetMatch",
        "  unfold checkCapFlatMaxAngleAniso26",
        "  rw [List.all_eq_true]",
        "  intro i _",
        "  have hpi : flatAngPred i = true := by",
        "    have hi := i.isLt",
        "    by_cases h0 : i.val < 135",
        "    · exact finRangeSlice_sound hFlat_s0 i (Nat.zero_le _) h0",
        "    · by_cases h1 : i.val < 270",
        "      · exact finRangeSlice_sound hFlat_s1 i (by omega) h1",
        "      · by_cases h2 : i.val < 405",
        "        · exact finRangeSlice_sound hFlat_s2 i (by omega) h2",
        "        · by_cases h3 : i.val < 540",
        "          · exact finRangeSlice_sound hFlat_s3 i (by omega) h3",
        "          · by_cases h4 : i.val < 675",
        "            · exact finRangeSlice_sound hFlat_s4 i (by omega) h4",
        "            · by_cases h5 : i.val < 810",
        "              · exact finRangeSlice_sound hFlat_s5 i (by omega) h5",
        "              · by_cases h6 : i.val < 945",
        "                · exact finRangeSlice_sound hFlat_s6 i (by omega) h6",
        "                · exact finRangeSlice_sound hFlat_s7 i (by omega) hi",
        "  unfold flatAngPred at hpi",
        "  simpa only [hfg] using hpi",
        "",
        f"end {MOD_PREFIX}",
        "",
        "end",
    ]
    write_if_changed(os.path.join(OUT_DIR, "RegTetCapCert.lean"), "\n".join(cap_lines) + "\n")

    # 2. RegTetMeshCert.lean: zero-compute 4-cap tetrahedron mesh combinatorics via TetMeshCert
    n_faces = len(faces)
    dual_adj: list[list[int]] = [[] for _ in range(n_faces)]
    edge_faces: dict[tuple[int, int], list[int]] = {}
    rim01 = rim20 = rim12 = -1
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            edge_faces.setdefault((min(u, v), max(u, v)), []).append(fi)
            if (u, v) == (0, 1):
                rim01 = fi
            elif (u, v) == (2, 0):
                rim20 = fi
            elif (u, v) == (1, 2):
                rim12 = fi
    assert rim01 >= 0 and rim20 >= 0 and rim12 >= 0
    for fs in edge_faces.values():
        if len(fs) == 2:
            dual_adj[fs[0]].append(fs[1])
            dual_adj[fs[1]].append(fs[0])

    def cap_dual_bfs(root: int) -> tuple[list[int], list[int]]:
        par = [root] * n_faces
        dep = [-1] * n_faces
        dep[root] = 0
        q = deque([root])
        while q:
            f = q.popleft()
            for g in dual_adj[f]:
                if dep[g] == -1:
                    dep[g] = dep[f] + 1
                    par[g] = f
                    q.append(g)
        assert all(d >= 0 for d in dep)
        return par, dep

    dpar1, ddep1 = cap_dual_bfs(rim01)
    dpar2, ddep2 = cap_dual_bfs(rim20)
    dpar3, ddep3 = cap_dual_bfs(rim12)

    lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.LargeTetBridge",
        "public import Durer.AsymptoticCapBridge.TetMeshCert",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.GeomCert",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "set_option maxRecDepth 4000",
        "",
    ]
    for idx_k, (dpar, ddep) in enumerate([(dpar1, ddep1), (dpar2, ddep2), (dpar3, ddep3)], start=1):
        lines.extend(chunked_bittree_lines(f"capDualPar{idx_k}Tree", f"Fin {n_faces}", [str(p) for p in dpar], 140))
        lines.append(f"@[expose] def capDualPar{idx_k} (f : Fin {n_faces}) : Fin {n_faces} := capDualPar{idx_k}Tree.getD f.val 0")
        lines.append("")
        lines.extend(chunked_bittree_lines(f"capDualDep{idx_k}Tree", "ℕ", [str(d) for d in ddep], 140))
        lines.append(f"@[expose] def capDualDep{idx_k} (f : Fin {n_faces}) : ℕ := capDualDep{idx_k}Tree.getD f.val 0")
        lines.append("")

    lines.extend([
        f"@[expose] def rim01Idx : Fin capC.faces.length := ⟨{rim01}, by decide +kernel⟩",
        f"@[expose] def rim20Idx : Fin capC.faces.length := ⟨{rim20}, by decide +kernel⟩",
        f"@[expose] def rim12Idx : Fin capC.faces.length := ⟨{rim12}, by decide +kernel⟩",
        "",
        f"@[expose] def tetDualTree : List (ℕ × ℕ) :=",
        f"  canonTetDualTree capC capDualPar capDualPar1 capDualPar2 capDualPar3",
        f"    capDualDep capDualDep1 capDualDep2 capDualDep3 rim01Idx rim20Idx rim12Idx",
        "",
        "private lemma hFaceDist : capC.faces.all (fun (a, b, c) => a != b && b != c && c != a) = true := by decide +kernel",
        "private lemma hCapDeg : (List.finRange capC.n).all (fun u => decide ((if u.val < 3 then 2 else 4) ≤ (capNbrs u).length)) = true := by decide +kernel",
        "private lemma hDual0 : checkCapDualTreeRoot capC capFaceGet ⟨0, capC.faces_nonempty⟩ capDualPar capDualDep = true := by decide +kernel",
        "private lemma hDual1 : checkCapDualTreeRoot capC capFaceGet rim01Idx capDualPar1 capDualDep1 = true := by decide +kernel",
        "private lemma hDual2 : checkCapDualTreeRoot capC capFaceGet rim20Idx capDualPar2 capDualDep2 = true := by decide +kernel",
        "private lemma hDual3 : checkCapDualTreeRoot capC capFaceGet rim12Idx capDualPar3 capDualDep3 = true := by decide +kernel",
        "",
        "theorem hTrisValid : (canonTetTris capC).all (fun (a, b, c) =>",
        "    let nV := 4 + 4 * (capC.n - 3)",
        "    decide (a < nV) && decide (b < nV) && decide (c < nV) &&",
        "    decide (a ≠ b) && decide (b ≠ c) && decide (c ≠ a)) = true :=",
        "  canonTetTris_valid_of_cap capC hFaceDist",
        "",
        "theorem hClosed : (let sf := msort lePairNat (fwdEdges (canonTetTris capC));",
        "    let sr := msort lePairNat (revEdges (canonTetTris capC));",
        "    isStrictlySorted ltPairNat sf && (sf == sr)) = true :=",
        "  canonTetTris_closed_of_mesh capC capNbrs hMesh hFaceDist",
        "",
        "theorem hMinDeg4 : checkMinDegree (4 + 4 * (capC.n - 3)) (canonTetTris capC) 4 = true :=",
        "  canonTetTris_minDeg4_of_cap capC capNbrs capLeftF hNbrs hLeftF hFaceDist hCapDeg",
        "",
        "theorem hDualTree : checkDualTree (canonTetTris capC) tetDualTree = true :=",
        "  canonTetTris_dualTree_of_caps capC capFaceGet hFaceGetMatch",
        "    capDualPar capDualPar1 capDualPar2 capDualPar3",
        "    capDualDep capDualDep1 capDualDep2 capDualDep3 rim01Idx rim20Idx rim12Idx",
        "    hDual0 hDual1 hDual2 hDual3 (by decide +kernel) (by decide +kernel) (by decide +kernel)",
        "",
        "theorem hPart4 : checkFourCapPartitionTris (canonTetTris capC) (fun _ => capC) (canonTetVmap capC.n) = true :=",
        "  canonTetTris_part4_of_mesh capC capNbrs hMesh hFaceDist hFDist",
        "",
        f"end {MOD_PREFIX}",
        "",
        "end",
    ])
    write_if_changed(os.path.join(OUT_DIR, "RegTetMeshCert.lean"), "\n".join(lines) + "\n")
    return [f"{MOD_PREFIX}.RegTetCapCert", f"{MOD_PREFIX}.RegTetMeshCert"]


def emit_edge_defs(topo_order: list[str], nodes: dict[str, dict], n: int) -> str:
    """Put all 321 non-root lemma edge lists + fast `Fin 531` SubVar constructors in `EdgeDefs.lean`."""
    lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.HierLrat",
        f"public import {MOD_PREFIX}.BaseData",
        "",
        "public section",
        "",
        f"namespace {MOD_PREFIX}",
        "",
        "open Durer.AsymptoticCapBridge",
        "",
        f"@[expose] def mkVarP (a b : Fin {n}) : SubVar capC := .varP a b",
        f"@[expose] def mkVarD (a b : Fin {n}) : SubVar capC := .varD a b",
        "",
        "theorem checkSubOrigRange_append {A B : ℕ} {C : CapComplex} {nbrs : Fin C.n → List (Fin C.n)}",
        "    {px py kap : Fin C.n → ℤ} {U : List (Fin C.n)} {fb : List (Fin C.n × Fin C.n)}",
        "    {sep2 : List (Fin C.n × Fin C.n × (Fin C.n → Bool))}",
        "    {compGuards : List (List (Fin C.n) × List (Fin C.n))}",
        "    {childEdges : List (List (Fin C.n × Fin C.n))}",
        "    {varOf : ℕ → Option (SubVar C)} {db : ℕ → ℕ} :",
        "    ∀ (c1 c2 s : ℕ),",
        "      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf db s c1 = true →",
        "      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf db (s + c1) c2 = true →",
        "      checkSubOrigRange A B C nbrs px py kap U fb sep2 compGuards childEdges varOf db s (c1 + c2) = true",
        "  | 0, _, _, _, h2 => by simpa using h2",
        "  | c1 + 1, c2, s, h1, h2 => by",
        "    rw [Nat.succ_add]",
        "    unfold checkSubOrigRange at h1 ⊢",
        "    rw [Bool.and_eq_true] at h1 ⊢",
        "    refine ⟨h1.1, checkSubOrigRange_append c1 c2 (s + 1) h1.2 ?_⟩",
        "    have hs : s + 1 + c1 = s + (c1 + 1) := by omega",
        "    rwa [hs]",
        "",
    ]
    for nm in topo_order:
        if nm == "L4_global":
            continue
        nd = nodes[nm]
        es = ", ".join(f"({int(a)}, {int(b)})" for a, b in nd["lemma_edges"])
        lines.append(f"@[expose] def edges_{lean_ident(nm)} : List (Fin {n} × Fin {n}) := [{es}]")
    lines.extend(["", f"end {MOD_PREFIX}", "", "end"])
    write_if_changed(os.path.join(OUT_DIR, "EdgeDefs.lean"), "\n".join(lines) + "\n")
    return f"{MOD_PREFIX}.EdgeDefs"


def var_table_lines(prefix: str, vt: list, n: int, is_private: bool = False) -> list[str]:
    elems = ["none"]
    for e in vt:
        if e[0] == "P":
            elems.append(f"some (mkVarP {int(e[1])} {int(e[2])})")
        elif e[0] == "D":
            elems.append(f"some (mkVarD {int(e[1])} {int(e[2])})")
        else:
            raise ValueError(f"Unexpected var entry: {e}")
    vis = "private" if is_private else "@[expose]"
    lines = chunked_bittree_lines(f"{prefix}_varTree", "Option (SubVar capC)", elems, 200, is_private=is_private)
    lines.append(f"{vis} def {prefix}_varOf (vid : ℕ) : Option (SubVar capC) := {prefix}_varTree.getD vid none")
    lines.append("")
    return lines


def emit_inline_node_block(
    nm: str,
    nd: dict,
    n: int,
    comp_guards: list[tuple[list[int], list[int]]],
    thm_ref_of: dict[str, str],
) -> list[str]:
    """Emit all defs + proofs for a tiny/medium node inline inside a module."""
    idn = lean_ident(nm)
    pr = nd["proof"]
    all_clauses = pr["orig_clauses_lrat"] + pr["derived_clauses_lrat"]
    packed_clauses = [pack_clause(cl) for cl in all_clauses]
    n_orig = len(pr["orig_clauses_lrat"])
    n_total = len(packed_clauses)
    packed_hints = [pack_hints(h) for h in pr["derived_hints_0based"]]

    U_str = ", ".join(str(int(u)) for u in nd["U"])
    fb_str = ", ".join(f"({int(a)}, {int(b)})" for a, b in nd["fb"])
    deps_edges_str = ", ".join(f"edges_{lean_ident(d)}" for d in nd["deps"])
    guards_str = ", ".join(
        f"([{', '.join(str(g) for g in gs)}], [{', '.join(str(v) for v in A0)}])"
        for gs, A0 in comp_guards
    )

    lines = [
        f"private def {idn}_U : List (Fin {n}) := [{U_str}]",
        f"private def {idn}_fb : List (Fin {n} × Fin {n}) := [{fb_str}]",
        f"private def {idn}_guards : List (List (Fin {n}) × List (Fin {n})) := [{guards_str}]",
        f"private def {idn}_childEdges : List (List (Fin {n} × Fin {n})) := [{deps_edges_str}]",
        "",
    ]
    lines.extend(var_table_lines(f"{idn}", pr["var_table"], n, is_private=True))

    # Clause CTree in sub-trees of 256
    sub_trees = []
    for t_idx, s0 in enumerate(range(0, n_total, 256)):
        e0 = min(s0 + 256, n_total)
        tname = f"{idn}_ct{t_idx}"
        sub_trees.append((tname, s0, e0))
        lines.append(f"private def {tname} : CTree := {build_ctree_expr(packed_clauses[s0:e0], s0)}")
    root_expr = build_ctree_from_names(sub_trees)
    lines.append(f"private def {idn}_dbTree : CTree := {root_expr}")
    lines.append(f"private noncomputable def {idn}_db (i : ℕ) : ℕ := {idn}_dbTree.get i")
    lines.append("")

    # Hint list (chunked in 200-element sublists for fast elaboration)
    if len(packed_hints) > 0:
        h_parts = []
        for t_idx, s0 in enumerate(range(0, len(packed_hints), 200)):
            e0 = min(s0 + 200, len(packed_hints))
            hname = f"{idn}_hp{t_idx}"
            h_parts.append(hname)
            hs = ", ".join(str(x) for x in packed_hints[s0:e0])
            lines.append(f"private def {hname} : List ℕ := [{hs}]")
        lines.append(f"private def {idn}_hints : List ℕ := {' ++ '.join(h_parts)}")
        lines.append("")

    # Check lemmas (sub-chunk checkSubOrigRange into <= 150 clauses per `decide +kernel` for tiny peak RAM!)
    lines.append(f"private lemma {idn}_hU : checkValidSubU capC {idn}_U = true := by decide +kernel")
    lines.append(
        f"private lemma {idn}_hGuards : {idn}_guards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs {idn}_U gs A0) = true := by decide +kernel"
    )
    orig_sub_sz = 150
    if n_orig <= orig_sub_sz:
        lines.append(
            f"private lemma {idn}_hOrig : checkSubOrigRange {A_ANISO} {B_ANISO} capC capNbrs capPx capPy capKap "
            f"{idn}_U {idn}_fb capSep2 {idn}_guards {idn}_childEdges {idn}_varOf {idn}_db 0 {n_orig} = true := by decide +kernel"
        )
    else:
        sub_parts = []
        for k, s0 in enumerate(range(0, n_orig, orig_sub_sz)):
            c0 = min(orig_sub_sz, n_orig - s0)
            lines.append(
                f"private lemma {idn}_hOrig_p{k} : checkSubOrigRange {A_ANISO} {B_ANISO} capC capNbrs capPx capPy capKap "
                f"{idn}_U {idn}_fb capSep2 {idn}_guards {idn}_childEdges {idn}_varOf {idn}_db {s0} {c0} = true := by decide +kernel"
            )
            sub_parts.append((f"{idn}_hOrig_p{k}", s0, c0))
        acc_expr, acc_c = sub_parts[0][0], sub_parts[0][2]
        for pname, s0, c0 in sub_parts[1:]:
            acc_expr = f"checkSubOrigRange_append {acc_c} {c0} 0 ({acc_expr}) {pname}"
            acc_c += c0
        lines.append(
            f"private lemma {idn}_hOrig : checkSubOrigRange {A_ANISO} {B_ANISO} capC capNbrs capPx capPy capKap "
            f"{idn}_U {idn}_fb capSep2 {idn}_guards {idn}_childEdges {idn}_varOf {idn}_db 0 {n_orig} = true := {acc_expr}"
        )
    lines.append(f"private lemma {idn}_hEmpty : clauseOf {idn}_db ({n_total} - 1) = [] := by decide +kernel")
    if len(packed_hints) > 0:
        lines.append(
            f"private lemma {idn}_hReplay : checkR {idn}_db {n_orig} {idn}_hints = true := by decide +kernel"
        )
        lines.append(
            f"private lemma {idn}_hHlen : {idn}_hints.length = {len(packed_hints)} := by decide +kernel"
        )

    is_root = (nm == "L4_global")
    if not is_root:
        lines.append(
            f"private lemma {idn}_hCov : checkSubgraphCovers capC capNbrs {idn}_U {idn}_fb edges_{idn} = true := by decide +kernel"
        )
        lines.append(
            f"theorem thm_{idn} : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_{idn} := by"
        )
        lines.append(
            f"  apply subgraph_disj_of_chunked_lrat capAC capNbrs {idn}_U {idn}_fb edges_{idn} "
            f"(valOfSubForest capC {idn}_varOf) {idn}_db {n_orig} {n_total} (by decide) {idn}_hCov"
        )
    else:
        lines.append(
            f"private lemma {idn}_hU_all : ∀ v : Fin capC.n, capC.nRim ≤ v.val → v ∈ {idn}_U := by"
        )
        lines.append(
            f"  have hc : (List.finRange capC.n).all (fun v => decide (v.val < capC.nRim) || {idn}_U.contains v) = true := by decide +kernel"
        )
        lines.append("  intro v hv")
        lines.append("  have h := List.all_eq_true.mp hc v (List.mem_finRange v)")
        lines.append("  simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h")
        lines.append("  exact h.resolve_left (by omega)")
        lines.append(
            "theorem hCap_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets regTetFrame0 s) := by"
        )
        lines.append(
            f"  apply asymptotic_cap_hasNoNet_of_hier_lrat capAC regTetFrame0 capNbrs {idn}_U {idn}_hU_all "
            f"(valOfSubForest capC {idn}_varOf) {idn}_db {n_orig} {n_total} (by decide)"
        )

    # hOrig goal
    lines.append("  · intro par hrim hnoA hnoExit j hj")
    if len(nd["deps"]) == 0:
        lines.append("    have hCh : ∀ ce ∈ " + f"{idn}_childEdges" + ", SubgraphDisj par ce := by intro ce hce; cases hce")
    else:
        lines.append(f"    have hCh : ∀ ce ∈ {idn}_childEdges, SubgraphDisj par ce := by")
        lines.append(f"      intro ce hce; simp only [{idn}_childEdges, List.mem_cons, List.not_mem_nil, or_false] at hce")
        if len(nd["deps"]) == 1:
            lines.append(f"      subst hce; exact {thm_ref_of[nd['deps'][0]]} par hrim hnoA")
        else:
            # rcases chain
            pats = []
            for k in range(len(nd["deps"])):
                pats.append("rfl")
            lines.append("      rcases hce with " + " | ".join(pats))
            for d in nd["deps"]:
                lines.append(f"      · exact {thm_ref_of[d]} par hrim hnoA")
    lines.append(
        f"    exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) "
        f"capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap "
        f"{idn}_U {idn}_fb capSep2 {idn}_guards {idn}_childEdges {idn}_varOf {idn}_db "
        f"hGrad hNbrs hLeftF hKap hCoordKapBnd {idn}_hU hSep2 {idn}_hGuards hrim hnoA hnoExit hCh "
        f"{n_orig} 0 {idn}_hOrig j (Nat.zero_le j) (by omega)"
    )
    # hReplay goal
    if len(packed_hints) > 0:
        lines.append("  · intro ν h0")
        lines.append(
            f"    have hUp := checkR_sound (ν := ν) {idn}_db {idn}_hints {n_orig} {idn}_hReplay h0"
        )
        lines.append(f"    intro j hj; exact hUp j (by rw [{idn}_hHlen]; omega)")
    else:
        lines.append("  · intro ν h0 j hj; exact h0 j (by omega)")
    # hEmpty goal
    lines.append(f"  · exact {idn}_hEmpty")
    lines.append("")
    return lines


def emit_large_node(
    nm: str,
    nd: dict,
    n: int,
    comp_guards: list[tuple[list[int], list[int]]],
    thm_ref_of: dict[str, str],
    thm_mod_of: dict[str, str],
    orig_chunk_size: int = 1200,
    max_hints_per_shard: int = 12000,
    clauses_per_file: int = 10000,
) -> tuple[list[str], str, str]:
    """Emit a large (>= 50k hints) DAG node as sharded sub-modules under `<OUT_DIR>/<idn>/`."""
    idn = lean_ident(nm)
    nd_dir = os.path.join(OUT_DIR, idn)
    os.makedirs(nd_dir, exist_ok=True)
    nd_mod = f"{MOD_PREFIX}.{idn}"
    nd_ns = f"{MOD_PREFIX}.{idn}"
    bo: list[str] = []

    pr = nd["proof"]
    all_clauses = pr["orig_clauses_lrat"] + pr["derived_clauses_lrat"]
    packed_clauses = [pack_clause(cl) for cl in all_clauses]
    n_orig = len(pr["orig_clauses_lrat"])
    n_total = len(packed_clauses)
    packed_hints = [pack_hints(h) for h in pr["derived_hints_0based"]]
    hint_lens = [len(h) for h in pr["derived_hints_0based"]]

    # 1. Meta.lean
    U_str = ", ".join(str(int(u)) for u in nd["U"])
    fb_str = ", ".join(f"({int(a)}, {int(b)})" for a, b in nd["fb"])
    deps_edges_str = ", ".join(f"edges_{lean_ident(d)}" for d in nd["deps"])
    guards_str = ", ".join(
        f"([{', '.join(str(g) for g in gs)}], [{', '.join(str(v) for v in A0)}])"
        for gs, A0 in comp_guards
    )
    mlines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.HierLrat",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.EdgeDefs",
        "",
        "public section",
        "",
        f"namespace {nd_ns}",
        "",
        f"open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge {MOD_PREFIX}",
        "",
        "set_option maxRecDepth 4000",
        "",
        f"@[expose] def nodeU : List (Fin {n}) := [{U_str}]",
        f"@[expose] def nodeFb : List (Fin {n} × Fin {n}) := [{fb_str}]",
        f"@[expose] def nodeGuards : List (List (Fin {n}) × List (Fin {n})) := [{guards_str}]",
        f"@[expose] def nodeChildEdges : List (List (Fin {n} × Fin {n})) := [{deps_edges_str}]",
        "",
    ]
    mlines.extend(var_table_lines("node", pr["var_table"], n))
    mlines.append("lemma hU : checkValidSubU capC nodeU = true := by decide +kernel")
    if nm == "L4_global" and len(comp_guards) > 1:
        for gi, (gs, A0) in enumerate(comp_guards):
            gs_s = ", ".join(str(g) for g in gs)
            a0_s = ", ".join(str(v) for v in A0)
            mlines.append(
                f"private lemma hG_{gi} : checkCompGuardClosed capC capNbrs nodeU ([{gs_s}] : List (Fin {n})) ([{a0_s}] : List (Fin {n})) = true := by decide +kernel"
            )
        mlines.append("lemma hGuards : nodeGuards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs nodeU gs A0) = true := by")
        mlines.append("  simp only [nodeGuards, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]")
        mlines.append("  exact ⟨" + ", ".join(f"hG_{gi}" for gi in range(len(comp_guards))) + "⟩")
    else:
        mlines.append(
            "lemma hGuards : nodeGuards.all (fun (gs, A0) => checkCompGuardClosed capC capNbrs nodeU gs A0) = true := by decide +kernel"
        )
    if nm != "L4_global":
        mlines.append(f"lemma hCov : checkSubgraphCovers capC capNbrs nodeU nodeFb edges_{idn} = true := by decide +kernel")
    mlines.extend([
        "",
        f"end {nd_ns}",
        "",
        "end",
    ])
    write_if_changed(os.path.join(nd_dir, "Meta.lean"), "\n".join(mlines) + "\n")
    bo.append(f"{nd_mod}.Meta")

    # 2. Clauses*.lean + Clauses.lean
    cl_submods = []
    sub_ctree_size = 384
    for file_idx, start in enumerate(range(0, n_total, clauses_per_file)):
        end = min(start + clauses_per_file, n_total)
        sname = f"Clauses{file_idx}"
        cl_submods.append((sname, start, end))
        clines = [
            "module",
            "",
            "public import Durer.Lrat",
            "",
            "public section",
            "",
            f"namespace {nd_ns}",
            "",
            "open Durer.Cert",
            "",
            "set_option maxHeartbeats 2000000",
            "set_option maxRecDepth 2000",
            "",
        ]
        sub_trees = []
        for t_idx, s0 in enumerate(range(start, end, sub_ctree_size)):
            e0 = min(s0 + sub_ctree_size, end)
            tname = f"ct_{file_idx}_{t_idx}"
            sub_trees.append((tname, s0, e0))
            clines.append(f"@[expose] def {tname} : CTree := {build_ctree_expr(packed_clauses[s0:e0], s0)}")
            clines.append("")
        clines.append(f"@[expose] def ctreePart_{file_idx} : CTree := {build_ctree_from_names(sub_trees)}")
        clines.extend(["", f"end {nd_ns}", "", "end"])
        write_if_changed(os.path.join(nd_dir, f"{sname}.lean"), "\n".join(clines) + "\n")
        bo.append(f"{nd_mod}.{sname}")

    cr_lines = ["module", "", "public import Durer.Lrat"]
    for sname, _, _ in cl_submods:
        cr_lines.append(f"public import {nd_mod}.{sname}")
    cr_lines.extend([
        "",
        "public section",
        "",
        f"namespace {nd_ns}",
        "",
        "open Durer.Cert",
        "",
        f"@[expose] def nOrig : Nat := {n_orig}",
        f"@[expose] def nTotal : Nat := {n_total}",
        "",
        f"@[expose] def clauseTree : CTree := {build_ctree_from_names([(f'ctreePart_{i}', s, e) for i, (_, s, e) in enumerate(cl_submods)])}",
        "",
        "@[expose] noncomputable def clauseDB (i : Nat) : Nat := clauseTree.get i",
        "",
        "theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel",
        "",
        f"end {nd_ns}",
        "",
        "end",
    ])
    write_if_changed(os.path.join(nd_dir, "Clauses.lean"), "\n".join(cr_lines) + "\n")
    bo.append(f"{nd_mod}.Clauses")

    # 3. OrigCert0..m.lean
    orig_kinds = pr["orig_kinds"]
    first_ovl = next((idx for idx, k in enumerate(orig_kinds) if k.startswith("ovl_")), n_orig)
    orig_plan: list[tuple[int, int, int]] = []  # (start, count, sub_sz)
    if nm == "L4_global":
        for s0 in range(0, first_ovl, 750):
            orig_plan.append((s0, min(750, first_ovl - s0), 150))
        for s0 in range(first_ovl, n_orig, 100):
            orig_plan.append((s0, min(100, n_orig - s0), 15))
    elif nm.startswith("L3_"):
        for s0 in range(0, first_ovl, orig_chunk_size):
            orig_plan.append((s0, min(orig_chunk_size, first_ovl - s0), 150))
        for s0 in range(first_ovl, n_orig, 400):
            orig_plan.append((s0, min(400, n_orig - s0), 40))
    else:
        for s0 in range(0, n_orig, orig_chunk_size):
            orig_plan.append((s0, min(orig_chunk_size, n_orig - s0), 150))

    orig_shards = []
    for si, (start, count, orig_sub_sz) in enumerate(orig_plan):
        oname = f"OrigCert{si}"
        orig_shards.append((oname, start, count))
        olines = [
            "module",
            "",
            "public import Durer.AsymptoticCapBridge.HierLrat",
            f"public import {MOD_PREFIX}.BaseData",
            f"public import {MOD_PREFIX}.EdgeDefs",
            f"public import {nd_mod}.Meta",
            f"public import {nd_mod}.Clauses",
            "",
            "public section",
            "",
            f"namespace {nd_ns}",
            "",
            f"open Durer Durer.Cert Durer.AsymptoticCapBridge {MOD_PREFIX}",
            "",
            "set_option maxRecDepth 4000",
            "",
        ]
        sub_parts = []
        for k, s0 in enumerate(range(start, start + count, orig_sub_sz)):
            c0 = min(orig_sub_sz, start + count - s0)
            olines.append(
                f"private lemma hOrig_{si}_p{k} : checkSubOrigRange {A_ANISO} {B_ANISO} capC capNbrs capPx capPy capKap "
                f"nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB {s0} {c0} = true := by decide +kernel"
            )
            sub_parts.append((f"hOrig_{si}_p{k}", s0, c0))
        acc_expr, acc_c = sub_parts[0][0], sub_parts[0][2]
        for pname, s0, c0 in sub_parts[1:]:
            acc_expr = f"checkSubOrigRange_append {acc_c} {c0} {start} ({acc_expr}) {pname}"
            acc_c += c0
        olines.extend([
            "",
            f"theorem hOrig_{si} : checkSubOrigRange {A_ANISO} {B_ANISO} capC capNbrs capPx capPy capKap "
            f"nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB {start} {count} = true := {acc_expr}",
            "",
            f"end {nd_ns}",
            "",
            "end",
        ])
        write_if_changed(os.path.join(nd_dir, f"{oname}.lean"), "\n".join(olines) + "\n")
        bo.append(f"{nd_mod}.{oname}")

    # 4. Replay0..r.lean (<= max_hints_per_shard hints per shard!)
    replay_shards = []
    n_der = len(packed_hints)
    cur = 0
    while cur < n_der:
        s0 = cur
        h_sum = 0
        while cur < n_der and (cur == s0 or h_sum + hint_lens[cur] <= max_hints_per_shard):
            h_sum += hint_lens[cur]
            cur += 1
        replay_shards.append((s0, cur - s0))

    for ri, (rel_start, count) in enumerate(replay_shards):
        abs_start = n_orig + rel_start
        rname = f"Replay{ri}"
        rlines = [
            "module",
            "",
            "public import Durer.Lrat",
            f"public import {nd_mod}.Clauses",
            "",
            "public section",
            "",
            f"namespace {nd_ns}",
            "",
            "open Durer.Cert",
            "",
            "set_option maxHeartbeats 2000000",
            "set_option maxRecDepth 2000",
            "",
        ]
        h_parts = []
        for t_idx, off in enumerate(range(0, count, 200)):
            e0 = min(off + 200, count)
            hname = f"hp_{ri}_{t_idx}"
            h_parts.append(hname)
            hs = ", ".join(str(x) for x in packed_hints[rel_start + off : rel_start + e0])
            rlines.append(f"private def {hname} : List Nat := [{hs}]")
        rlines.extend([
            f"private def hints_{ri} : List Nat := {' ++ '.join(h_parts)}",
            "",
            f"private theorem hCheckR_{ri} : checkR clauseDB {abs_start} hints_{ri} = true := by decide +kernel",
            f"private theorem hHlen_{ri} : hints_{ri}.length = {count} := by decide +kernel",
            "",
            f"theorem replay_{ri} (ν : Nat → Bool) (h : ∀ j < {abs_start}, ClauseTrue ν (clauseOf clauseDB j)) :",
            f"    ∀ j < {abs_start + count}, ClauseTrue ν (clauseOf clauseDB j) := by",
            f"  have hUp := checkR_sound (ν := ν) clauseDB hints_{ri} {abs_start} hCheckR_{ri} h",
            f"  intro j hj; exact hUp j (by rw [hHlen_{ri}]; exact hj)",
            "",
            f"end {nd_ns}",
            "",
            "end",
        ])
        write_if_changed(os.path.join(nd_dir, f"{rname}.lean"), "\n".join(rlines) + "\n")
        bo.append(f"{nd_mod}.{rname}")

    # 5. Thm.lean (or Global.lean for L4_global!)
    dep_mods = sorted({thm_mod_of[d] for d in nd["deps"]})
    is_root = (nm == "L4_global")
    tlines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.HierLrat",
        f"public import {MOD_PREFIX}.BaseData",
        f"public import {MOD_PREFIX}.GeomData",
        f"public import {MOD_PREFIX}.KapData",
        f"public import {MOD_PREFIX}.GeomCert",
        f"public import {MOD_PREFIX}.KapCert",
        f"public import {MOD_PREFIX}.EdgeDefs",
        f"public import {nd_mod}.Meta",
        f"public import {nd_mod}.Clauses",
    ]
    for oname, _, _ in orig_shards:
        tlines.append(f"public import {nd_mod}.{oname}")
    for ri in range(len(replay_shards)):
        tlines.append(f"public import {nd_mod}.Replay{ri}")
    for dm in dep_mods:
        tlines.append(f"public import {dm}")
    if is_root:
        tlines.extend([
            "",
            "public section",
            "",
            f"namespace {MOD_PREFIX}",
            "",
            f"open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge {nd_ns}",
            "",
            "set_option maxRecDepth 4000",
            "",
            "private lemma hU_all : ∀ v : Fin capC.n, capC.nRim ≤ v.val → v ∈ nodeU := by",
            "  have hc : (List.finRange capC.n).all (fun v => decide (v.val < capC.nRim) || nodeU.any (· == v)) = true := by decide +kernel",
            "  intro v hv",
            "  have h := List.all_eq_true.mp hc v (List.mem_finRange v)",
            "  simp only [Bool.or_eq_true, decide_eq_true_eq] at h",
            "  obtain ⟨w, hw, hwe⟩ := List.any_eq_true.mp (h.resolve_left (by omega))",
            "  exact (beq_iff_eq.mp hwe) ▸ hw",
            "",
            "theorem hCap_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets regTetFrame0 s) := by",
            "  apply asymptotic_cap_hasNoNet_of_hier_lrat capAC regTetFrame0 capNbrs nodeU hU_all "
            "(valOfSubForest capC node_varOf) clauseDB nOrig nTotal (by decide)",
            "  · intro par hrim hnoA hnoExit j hj",
            "    dsimp only [nOrig] at hj",
        ])
    else:
        tlines.extend([
            "",
            "public section",
            "",
            f"namespace {nd_ns}",
            "",
            f"open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge {MOD_PREFIX}",
            "",
            "set_option maxRecDepth 4000",
            "",
            f"theorem thm : ∀ par : Fin capC.n → Fin capC.n, capC.IsRimForest par → NoModeA capAC par → SubgraphDisj par edges_{idn} := by",
            f"  apply subgraph_disj_of_chunked_lrat capAC capNbrs nodeU nodeFb edges_{idn} "
            f"(valOfSubForest capC node_varOf) clauseDB nOrig nTotal (by decide) hCov",
            "  · intro par hrim hnoA hnoExit j hj",
            "    dsimp only [nOrig] at hj",
        ])
    if len(nd["deps"]) == 0:
        tlines.append("    have hCh : ∀ ce ∈ nodeChildEdges, SubgraphDisj par ce := by intro ce hce; cases hce")
    else:
        tlines.append("    have hCh : ∀ ce ∈ nodeChildEdges, SubgraphDisj par ce := by")
        tlines.append("      intro ce hce; simp only [nodeChildEdges, List.mem_cons, List.not_mem_nil, or_false] at hce")
        if len(nd["deps"]) == 1:
            tlines.append(f"      subst hce; exact {thm_ref_of[nd['deps'][0]]} par hrim hnoA")
        else:
            tlines.append("      rcases hce with " + " | ".join("rfl" for _ in nd["deps"]))
            for d in nd["deps"]:
                tlines.append(f"      · exact {thm_ref_of[d]} par hrim hnoA")

    # Dispatch j < nOrig across orig_shards
    for si, (oname, start, count) in enumerate(orig_shards):
        end = start + count
        if si + 1 < len(orig_shards):
            tlines.append(f"    by_cases hs{si} : j < {end}")
            tlines.append(
                f"    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) "
                f"capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap "
                f"nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB "
                f"hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh "
                f"{count} {start} hOrig_{si} j (by omega) hs{si}"
            )
        else:
            tlines.append(
                f"    · exact checkSubOrigRange_sound (C := capC) (PR := capPR) (ZR := capZR) "
                f"capGradR capNbrs capLeftF capKapR capKapDen capPx capPy capKap "
                f"nodeU nodeFb capSep2 nodeGuards nodeChildEdges node_varOf clauseDB "
                f"hGrad hNbrs hLeftF hKap hCoordKapBnd hU hSep2 hGuards hrim hnoA hnoExit hCh "
                f"{count} {start} hOrig_{si} j (by omega) (by omega)"
            )
    # Chain replay shards
    tlines.append("  · intro ν h0")
    tlines.append("    dsimp only [nOrig] at h0")
    cur_var = "h0"
    for ri in range(len(replay_shards)):
        nxt = f"hR{ri}"
        tlines.append(f"    have {nxt} := replay_{ri} ν {cur_var}")
        cur_var = nxt
    tlines.append(f"    intro j hj; dsimp only [nTotal] at hj; exact {cur_var} j hj")
    tlines.append("  · exact hEmptyClause")
    if is_root:
        tlines.extend(["", f"end {MOD_PREFIX}", "", "end"])
        write_if_changed(os.path.join(OUT_DIR, "Global.lean"), "\n".join(tlines) + "\n")
        bo.append(f"{MOD_PREFIX}.Global")
        return bo, f"{MOD_PREFIX}.hCap_noNet", f"{MOD_PREFIX}.Global"
    else:
        tlines.extend(["", f"end {nd_ns}", "", "end"])
        write_if_changed(os.path.join(nd_dir, "Thm.lean"), "\n".join(tlines) + "\n")
        bo.append(f"{nd_mod}.Thm")
        return bo, f"{nd_mod}.thm", f"{nd_mod}.Thm"


def emit_top_level() -> str:
    top_path = os.path.join(LEAN_DIR, "Durer", "Champions", "Tet2116LowAngle.lean")
    content = f"""module

public import Durer.Defs
public import Durer.AsymptoticCapBridge.LargeTetBridge
public import {MOD_PREFIX}.BaseData
public import {MOD_PREFIX}.GeomData
public import {MOD_PREFIX}.GeomCert
public import {MOD_PREFIX}.RegTetCapCert
public import {MOD_PREFIX}.RegTetMeshCert
public import {MOD_PREFIX}.Global

public section

/-!
# Flagship All-Time Lowest-Angle Closed 3D Counterexample (`Tet2116LowAngle`)

Machine-verified, zero-`sorry`, zero-`native_decide` Lean 4 formalization of our all-time
lowest-angle closed 3D rational counterexample to Dürer's conjecture (`SNSF-Q86`, `k = 16`, `d = 6`):
- **Combinatorics**: `V = 2,116`, `E = 6,342`, `F = 4,228`, `MinVertexDegreeGE S 4`
  (4 `V_4`-congruent `531v / 1,057f` equilateral caps on a regular tetrahedron).
- **Maximum face angle**: flat limit `151.847407° < 151.85° < 152°`, transferred to the closed
  strictly convex rational 3D polyhedron via `regTet_asymptotic_counterexample_with_angle`.
- **Non-unfoldability**: 322-node bottom-up hierarchical Mode-A pure-RUP LRAT DAG
  (`2,312,283` total hints, compressed `3.94×` from `9,117,686`).
- **Convexity**: Discrete Local-to-Global Concavity (`checkBaryCap0LocalRaw` on `1,584` interior
  edges instead of `558,096` face-vertex pairs).
-/

namespace {MOD_PREFIX}

open Durer Durer.Asymptotic Durer.AsymptoticCapBridge

set_option maxRecDepth 4000

private lemma hClosed_cast (C0 : CapComplex)
    (h : (let sf := msort lePairNat (fwdEdges (canonTetTris C0))
          let sr := msort lePairNat (revEdges (canonTetTris C0))
          isStrictlySorted ltPairNat sf && (sf == sr)) = true) :
    (let sf := msort lePairNat (fwdEdges (canonTetTris C0))
     let sr := msort lePairNat (revEdges (canonTetTris C0))
     isStrictlySorted ltPairNat sf && (sf == sr) = true) := h

private lemma tet2116_core (θ : ℝ) (hθ_pos : 0 < θ) (hθ_lt : θ < Real.pi)
    (num : ℤ) (den : ℕ) (hden_pos : 0 < den)
    (hcos_le : Real.cos θ ≤ (num : ℝ) / (den : ℝ))
    (hflat : checkCapFlatMaxAngleAniso26 capC capPR num den = true) :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧ Durer.MaxFaceAngleLT (Durer.faces S) θ ∧
      Durer.HasNoNet (Durer.faces S) := by
  have hbden : ∀ v : Fin capC.n,
      0 < (capBaryR v).1.2 ∧ 0 < (capBaryR v).2.1.2 ∧ 0 < (capBaryR v).2.2.2 := by
    have h := hBaryCap0Local
    unfold checkBaryCap0LocalRaw at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro v
    have hv := h.1.1.1.1.1.1.1 v (List.mem_finRange v)
    exact ⟨hv.1, hv.2.1, hv.2.2.1⟩
  have hsum_pre : ∀ v : Fin capC.n,
      (capBaryR v).1.toQ + (capBaryR v).2.1.toQ + (capBaryR v).2.2.toQ = 1 := by
    have h := hBaryCap0Local
    unfold checkBaryCap0LocalRaw at h
    simp only [Bool.and_eq_true, List.all_eq_true] at h
    intro v
    have hs := RawRat.eqB_sound (h.1.1.1.1.1.2 v (List.mem_finRange v))
    have h1 : 0 < (capBaryR v).1.2 := (hbden v).1
    have h2 : 0 < (capBaryR v).2.1.2 := (hbden v).2.1
    have h3 : 0 < (capBaryR v).2.2.2 := (hbden v).2.2
    rw [RawRat.toR_add (Nat.mul_pos h1 h2) h3, RawRat.toR_add h1 h2] at hs
    have h01 : RawRat.toR (1, (1 : ℕ)) = (1 : ℝ) := by simp [RawRat.toR]
    rw [h01, ← RawRat.toQ_cast, ← RawRat.toQ_cast, ← RawRat.toQ_cast] at hs
    exact_mod_cast hs
  have hinj : Function.Injective (fun v : Fin capC.n =>
      ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ)) :=
    baryQ_injective_of_anisoPR capBaryR hbden hsum_pre capAC.P_inj
  have hb := checkBaryCap0LocalRaw_sound capC (by decide) capBaryR capZR capNbrs capLeftF hinj hBaryCap0Local
  rcases hb with ⟨hr0, hr1, hr2, hz0, hz1, hz2, hsum, hint, hinj', hccw, hconc⟩
  have hflat_ang := cap0_flat_angle_lt_of_check capC capBaryR hbden hsum
    (le_of_lt hθ_pos) (le_of_lt hθ_lt) hcos_le hflat
  obtain ⟨s₀, hs₀, hno⟩ := hCap_noNet
  have hcap0_noNet : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ ψ, ¬ IsNet (capC.faceFinsets (fun v =>
        regTetCap0Pt ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ)
          (capZR v).toQ (s / Real.sqrt 3))) ψ := by
    refine ⟨s₀, hs₀, fun s hs0 hs => ?_⟩
    have hEq := baryToPQRaw_capFaceFinsets_eq capC capBaryR capZR
      (hden := hDen) (hdist := hDist) (hpos := hPos)
      (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)
      hbden hsum s
    rw [← hEq]
    exact (hno s hs0 hs).2
  have hflen : capC.faces.length = 1057 := by decide +kernel
  have hClosed' := hClosed_cast capC hClosed
  have hres := regTet_asymptotic_counterexample_with_angle capC rfl (by decide)
    (fun v => ((capBaryR v).1.toQ, (capBaryR v).2.1.toQ, (capBaryR v).2.2.toQ))
    (fun v => (capZR v).toQ)
    tetDualTree 4 (by decide) θ
    hTrisValid hClosed' hMinDeg4 hDualTree hPart4
    hr0 hr1 hr2 hz0 hz1 hz2 hsum hint hinj' hccw hconc
    hflat_ang hcap0_noNet
  obtain ⟨S, hcard, hrat, htri, hfc, hdeg, hang, hno⟩ := hres
  refine ⟨S, ?_, hrat, htri, ?_, hdeg, hang, hno⟩
  · have hn : capC.n = 531 := rfl; omega
  · rw [hfc, hflen]

/-- **Flagship 2,116v / 4,228f Counterexample with Max Face Angle `< 151.85°`**
(`3037 * π / 3600`, flat limit `151.847407°`). -/
theorem tet2116_lowAngle_15185 :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧
      Durer.MaxFaceAngleLT (Durer.faces S) (3037 * Real.pi / 3600) ∧
      Durer.HasNoNet (Durer.faces S) :=
  tet2116_core (3037 * Real.pi / 3600) (by positivity) (by linarith [Real.pi_pos])
    (-88171) 100000 (by decide) cos_15185_deg_le hFlatMaxAngle15185

/-- **Flagship 2,116v / 4,228f Lowest-Angle Counterexample (`< 152°`):**
Exists a 2,116-vertex, 4,228-face strictly convex rational triangulated polyhedron with
minimum vertex degree `≥ 4` and every face angle strictly `< 152°` admitting no edge-unfolding net. -/
theorem tet2116_lowAngle_counterexample :
    ∃ S : Finset E3, S.card = 2116 ∧ Durer.IsRationalPolytope S ∧
      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 4228 ∧
      Durer.MinVertexDegreeGE S 4 ∧
      Durer.MaxFaceAngleLT (Durer.faces S) (152 * Real.pi / 180) ∧
      Durer.HasNoNet (Durer.faces S) := by
  obtain ⟨S, hcard, hrat, htri, hfc, hdeg, hang, hno⟩ := tet2116_lowAngle_15185
  refine ⟨S, hcard, hrat, htri, hfc, hdeg, fun T hT p hp q hq r hr hpq hpr hqr => ?_, hno⟩
  exact lt_trans (hang T hT p hp q hq r hr hpq hpr hqr) (by linarith [Real.pi_pos])

/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**
via the 2,116v / 4,228f `< 151.85°` regular tetrahedron. -/
theorem not_durerConjecture_by_tet2116 : ¬ Durer.DurerConjecture := by
  intro h
  obtain ⟨S, _, _, hpoly, _, _, _, hno⟩ := tet2116_lowAngle_counterexample
  obtain ⟨φ, hφ⟩ := h S hpoly
  exact hno.2 φ hφ

end {MOD_PREFIX}

end
"""
    write_if_changed(top_path, content)
    return MOD_PREFIX


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--verify-only", action="store_true", help="Run Python mirror check without emitting files")
    args = parser.parse_args()

    print("Loading champion JSON and compressed DAG LRAT...")
    champ = json.load(open(CHAMP_JSON, encoding="utf-8"))
    dag = json.load(open(DAG_JSON, encoding="utf-8"))

    bary = [(Fraction(b[0]), Fraction(b[1]), Fraction(b[2])) for b in champ["cap_template_barycentric_exact"]]
    Z = [Fraction(z) for z in champ["cap_template_Z_exact"]]
    P = [(b[2] - b[1], b[0] - Fraction(1, 3)) for b in bary]
    n = len(bary)
    n_rim = 3
    faces = orient_faces_ccw(P, champ["cap_template_faces"])
    n_faces = len(faces)
    assert n == 531 and n_faces == 1057

    print("Computing combinatorics, gradients, curvatures, integer floors, and 2-separators...")
    int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep = compute_cap_combinatorics(n, n_rim, faces)
    grads, kaps, kap_dens = compute_grads_kappas(n, n_rim, faces, P, Z, nbrs, leftF)
    px = [math.floor(P[v][0] * P_SCALE) for v in range(n)]
    py = [math.floor(P[v][1] * P_SCALE) for v in range(n)]
    kap_int = [math.floor(kaps[v] * KAP_SCALE) if v >= n_rim else 0 for v in range(n)]
    for v in range(n):
        assert Fraction(px[v], P_SCALE) <= P[v][0] <= Fraction(px[v] + 1, P_SCALE)
        assert Fraction(py[v], P_SCALE) <= P[v][1] <= Fraction(py[v] + 1, P_SCALE)
        if v >= n_rim:
            assert Fraction(kap_int[v], KAP_SCALE) <= kaps[v] <= Fraction(kap_int[v] + 1, KAP_SCALE)

    sep2 = compute_wing_sep2(n, n_rim, nbrs)
    print(f"Found {len(sep2)} verified 2-separator wings: {[(s1, s2, len(wc)) for s1, s2, wc in sep2]}")

    nodes = dag["nodes"]
    topo_order = dag["topo_order"]

    print(f"Computing component guards & verifying ALL {len(topo_order)} DAG nodes in Python mirror...")
    guards_by_node: dict[str, list[tuple[list[int], list[int]]]] = {}
    total_orig = 0
    total_hints = 0
    for idx, nm in enumerate(topo_order):
        nd = nodes[nm]
        gs = compute_comp_guards_for_node(nd, nbrs, sep2, px, py, kap_int)
        guards_by_node[nm] = gs
        verify_node_py(nm, nd, nodes, n, n_rim, nbrs, sep2, gs, px, py, kap_int)
        total_orig += len(nd["proof"]["orig_clauses_lrat"])
        total_hints += nd["proof"]["total_hints"]
        if gs:
            print(f"  [{idx+1:3d}/{len(topo_order)}] {nm:22s}: {len(gs)} compGuards, {len(nd['proof']['orig_clauses_lrat'])} orig, {nd['proof']['total_hints']:,} hints -> PASS")
    print(f"PYTHON MIRROR VERIFICATION PASSED 100%: {len(topo_order)} nodes, {total_orig:,} orig clauses, {total_hints:,} hints, 0 failures!")

    if args.verify_only:
        return

    os.makedirs(OUT_DIR, exist_ok=True)
    build_order: list[str] = []

    print("Emitting BaseData, GeomData, KapData, GeomCert, KapCert, RegTetCert, EdgeDefs...")
    build_order.append(
        emit_base_data(n, n_rim, faces, int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep, px, py, kap_int, sep2)
    )
    build_order.extend(emit_geom_and_kap_data(n, n_faces, bary, P, Z, grads, kaps, kap_dens))
    build_order.extend(emit_regtet_cert(n, faces))
    build_order.append(emit_edge_defs(topo_order, nodes, n))

    # Partition DAG nodes into:
    # - Tiny (< 1000 hints): group sequentially by wing into bundles of <= 15 nodes & <= 5000 hints
    # - Medium (1000..49999 hints, excluding L4_global): 1 file per node (`Node_<nm>.lean`)
    # - Large (>= 50000 hints): sharded sub-directory (`<nm>/Meta, Clauses*, OrigCert*, Replay*, Thm`)
    # - Root (`L4_global`): `Global.lean`
    thm_ref_of: dict[str, str] = {}
    thm_mod_of: dict[str, str] = {}

    # Emit in strict topological order, batching consecutive tiny nodes from the same wing!
    i = 0
    bundle_counters: dict[str, int] = {}
    while i < len(topo_order):
        nm = topo_order[i]
        nd = nodes[nm]
        nh = nd["proof"]["total_hints"]

        if nm == "L4_global":
            # Emit sharded L4_global/* + Global.lean (|U|=528 overlap clauses split into 100/shard!)
            bo_nd, tref, tmod = emit_large_node(
                nm, nd, n, guards_by_node[nm], thm_ref_of, thm_mod_of,
                orig_chunk_size=750, max_hints_per_shard=12000, clauses_per_file=10000,
            )
            build_order.extend(bo_nd)
            thm_ref_of[nm] = tref
            thm_mod_of[nm] = tmod
            i += 1
            continue

        if nh >= 50000:
            orig_cs = 1200 if nm.startswith("L3_") else 1800
            bo_nd, tref, tmod = emit_large_node(
                nm, nd, n, guards_by_node[nm], thm_ref_of, thm_mod_of,
                orig_chunk_size=orig_cs, max_hints_per_shard=12000, clauses_per_file=10000,
            )
            build_order.extend(bo_nd)
            thm_ref_of[nm] = tref
            thm_mod_of[nm] = tmod
            i += 1
            continue

        if nh >= 1000:
            # Medium standalone module
            idn = lean_ident(nm)
            mname = f"Node_{idn}"
            mod_full = f"{MOD_PREFIX}.{mname}"
            dep_mods = sorted({thm_mod_of[d] for d in nd["deps"]})
            mlines = [
                "module",
                "",
                "public import Durer.AsymptoticCapBridge.HierLrat",
                f"public import {MOD_PREFIX}.BaseData",
                f"public import {MOD_PREFIX}.GeomData",
                f"public import {MOD_PREFIX}.KapData",
                f"public import {MOD_PREFIX}.GeomCert",
                f"public import {MOD_PREFIX}.KapCert",
                f"public import {MOD_PREFIX}.EdgeDefs",
            ]
            for dm in dep_mods:
                mlines.append(f"public import {dm}")
            mlines.extend([
                "",
                "public section",
                "",
                f"namespace {MOD_PREFIX}",
                "",
                "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge",
                "",
                "set_option maxRecDepth 4000",
                "",
            ])
            mlines.extend(emit_inline_node_block(nm, nd, n, guards_by_node[nm], thm_ref_of))
            mlines.extend([f"end {MOD_PREFIX}", "", "end"])
            write_if_changed(os.path.join(OUT_DIR, f"{mname}.lean"), "\n".join(mlines) + "\n")
            build_order.append(mod_full)
            thm_ref_of[nm] = f"thm_{idn}"
            thm_mod_of[nm] = mod_full
            i += 1
            continue

        # Tiny node (< 1000 hints): batch consecutive tiny nodes in topo_order (same prefix W0..W5)
        grp = nm.split("_")[0]
        batch = []
        batch_hints = 0
        batch_orig = 0
        while i < len(topo_order):
            nm2 = topo_order[i]
            nd2 = nodes[nm2]
            nh2 = nd2["proof"]["total_hints"]
            no2 = len(nd2["proof"]["orig_clauses_lrat"])
            if nm2 == "L4_global" or nh2 >= 1000 or nm2.split("_")[0] != grp:
                break
            if batch and (len(batch) >= 15 or batch_hints + nh2 > 5000 or batch_orig + no2 > 2200):
                break
            batch.append(nm2)
            batch_hints += nh2
            batch_orig += no2
            i += 1

        bidx = bundle_counters.get(grp, 0)
        bundle_counters[grp] = bidx + 1
        bname = f"{grp}_Tiny{bidx}"
        mod_full = f"{MOD_PREFIX}.{bname}"
        batch_set = set(batch)
        dep_mods = sorted({thm_mod_of[d] for nm2 in batch for d in nodes[nm2]["deps"] if d not in batch_set})

        blines = [
            "module",
            "",
            "public import Durer.AsymptoticCapBridge.HierLrat",
            f"public import {MOD_PREFIX}.BaseData",
            f"public import {MOD_PREFIX}.GeomData",
            f"public import {MOD_PREFIX}.KapData",
            f"public import {MOD_PREFIX}.GeomCert",
            f"public import {MOD_PREFIX}.KapCert",
            f"public import {MOD_PREFIX}.EdgeDefs",
        ]
        for dm in dep_mods:
            blines.append(f"public import {dm}")
        blines.extend([
            "",
            "public section",
            "",
            f"namespace {MOD_PREFIX}",
            "",
            "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge",
            "",
            "set_option maxRecDepth 4000",
            "",
        ])
        for nm2 in batch:
            blines.extend(emit_inline_node_block(nm2, nodes[nm2], n, guards_by_node[nm2], thm_ref_of))
            thm_ref_of[nm2] = f"thm_{lean_ident(nm2)}"
            thm_mod_of[nm2] = mod_full
        blines.extend([f"end {MOD_PREFIX}", "", "end"])
        write_if_changed(os.path.join(OUT_DIR, f"{bname}.lean"), "\n".join(blines) + "\n")
        build_order.append(mod_full)

    # Top-level Tet2116LowAngle.lean
    build_order.append(emit_top_level())

    bo_path = os.path.join(OUT_DIR, "build_order.txt")
    write_if_changed(bo_path, "\n".join(build_order) + "\n")
    print(f"Emitted {len(build_order)} Lean modules! Build order written to {bo_path}")


if __name__ == "__main__":
    main()
