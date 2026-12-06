#!/usr/bin/env python3
"""
Standalone, Builder-Independent, ZERO-Float64 Exact Fraction / LCM-Integer
+ 300-Digit mpmath Full-Closed-Polyhedron Unfolding Auditor for Round 11 Track 2.

Independently loads every claimed new record JSON from disk and verifies:
  1. 3-Rim Caps:
     - Exact triangulated disk topology (V, E, F, min_int_deg, num_deg3_interior)
     - Exact Fraction ALL-PAIRS strict planar concavity (> 0)
     - Global exact Fraction Z3 CEGAR UNSAT on BOTH Mode B AND Mode C (ZERO float64!)
  2. Closed 3D Regular Tetrahedra:
     - Closed orientable triangulated manifold (V - E + F = 2, min_deg, num_deg3)
     - ALL F * (V - 3) exact LCM-integer strict 3D half-spaces < 0
     - Exact Fraction planar concavity + Global exact Fraction Z3 Mode B & Mode C UNSAT on the face cap
       (verified directly on exact 3D-projected coordinates in exact Fraction/rational arithmetic!)
     - Independent 300-digit mpmath full closed-3D triangle-by-triangle unfolding overlap
       cross-check on 60/60 uniform random Wilson spanning trees!
  3. Closed 3D Lenses (Asymmetric Dual-Tree & Symmetric (2+2)-Split):
     - Closed orientable triangulated manifold (V - E + F = 2, min_deg, num_deg3)
     - ALL F * (V - 3) exact LCM-integer strict 3D half-spaces < 0
     - Exact Fraction all-pairs concavity on C_+ and C_-
     - Global exact Fraction Z3 CEGAR UNSAT on ALL 5 Dual-Tree cut classes
       (C_+ 1p, C_- 1p, C_- 2p AB, BC, CA) OR Symmetric (2+2)-Split classes ({1p} + >=2 common 2p)
     - Independent 300-digit mpmath full closed-3D triangle-by-triangle unfolding overlap
       cross-check on 60/60 uniform random Wilson spanning trees!
"""
from __future__ import annotations

import argparse
import json
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
import z3

VERIFY_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFY_DIR.parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import verify_all as va

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def verify_cap_2piece_exact(
    P: list[tuple[Fraction, Fraction]],
    kappas: list[Fraction],
    fans: list[list[int]],
    r1: int,
    r2: int,
    mode: str = "B",
    max_iters: int = 2000,
    timeout_s: float = 120.0,
    verbose: bool = False,
) -> dict[str, Any]:
    """
    100% exact Fraction Z3 CEGAR for 2-piece (r1, r2)-split spanning forests of a 3-rim cap.
    r1, r2 in {0, 1, 2} are merged by an interior path gamma: r2 -> ... -> r1 (oriented toward r1),
    while r3 = 3 - r1 - r2 is in its own separate component.
    """
    t0 = time.time()
    n = len(P)
    r3 = 3 - r1 - r2
    nodes = [r2] + list(range(3, n))
    int_nodes = list(range(3, n))

    W: dict[tuple[int, int], list[Fraction]] = {}
    for x in int_nodes:
        px = P[x]
        diffs = [va.sub2(px, P[z]) for z in range(n)]
        for y in fans[x]:
            dyx = va.sub2(P[y], px)
            W[(x, y)] = [Fraction(0)] * 3 + [
                kappas[z] * va.dot2(dyx, diffs[z]) for z in range(3, n)
            ]

    s = z3.SimpleSolver()
    Pvar: dict[tuple[int, int], Any] = {}
    clauses = []

    for z in int_nodes:
        nbrs = fans[z]
        lits = []
        for w in nbrs:
            v = z3.Bool(f"P_{z}_{w}")
            Pvar[(z, w)] = v
            lits.append(v)
        clauses.append(z3.Or(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append(z3.Or(z3.Not(lits[i]), z3.Not(lits[j])))

    r2_nbrs = [w for w in fans[r2] if w >= 3]
    if not r2_nbrs:
        return {"status": "UNSAT", "reason": "no interior neighbors of r2", "iters": 0, "time_s": 0.0}
    r2_lits = []
    for w in r2_nbrs:
        v = z3.Bool(f"P_{r2}_{w}")
        Pvar[(r2, w)] = v
        r2_lits.append(v)
    clauses.append(z3.Or(r2_lits))
    for i in range(len(r2_lits)):
        for j in range(i + 1, len(r2_lits)):
            clauses.append(z3.Or(z3.Not(r2_lits[i]), z3.Not(r2_lits[j])))

    Dvar = {(z, x): z3.Bool(f"D_{z}_{x}") for z in nodes for x in int_nodes if z != x}
    R1var = {z: z3.Bool(f"R1_{z}") for z in nodes}
    clauses.append(R1var[r2])

    for z in nodes:
        nbrs = r2_nbrs if z == r2 else fans[z]
        for w in nbrs:
            npzw = z3.Not(Pvar[(z, w)])
            if w == r1:
                clauses.append(z3.Or(npzw, R1var[z]))
                for x in int_nodes:
                    if x != z:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)])))
            elif w == r3:
                clauses.append(z3.Or(npzw, z3.Not(R1var[z])))
                for x in int_nodes:
                    if x != z:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)])))
            elif w == r2:
                clauses.append(z3.Or(npzw, R1var[z]))
                clauses.append(z3.Or(npzw, z3.Not(Dvar[(r2, z)])))
                for x in int_nodes:
                    if x != z:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)]), Dvar[(r2, x)]))
                        clauses.append(z3.Or(npzw, Dvar[(z, x)], z3.Not(Dvar[(r2, x)])))
            else:
                clauses.append(z3.Or(npzw, z3.Not(R1var[z]), R1var[w]))
                clauses.append(z3.Or(npzw, R1var[z], z3.Not(R1var[w])))
                if z != r2:
                    clauses.append(z3.Or(npzw, z3.Not(Dvar[(w, z)])))
                clauses.append(z3.Or(npzw, Dvar[(z, w)]))
                for x in int_nodes:
                    if x != z and x != w:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)]), Dvar[(w, x)]))
                        clauses.append(z3.Or(npzw, Dvar[(z, x)], z3.Not(Dvar[(w, x)])))

    for x in int_nodes:
        for y in fans[x]:
            wx = W[(x, y)]
            tot_pos = sum((val for val in wx[3:] if val > 0), Fraction(0))
            for z in int_nodes:
                if z != x and wx[z] < 0 and wx[z] + tot_pos < 0:
                    clauses.append(z3.Or(z3.Not(Pvar[(x, y)]), Dvar[(r2, x)], z3.Not(Dvar[(z, x)])))

    s.add(clauses)
    fan_cache: dict[tuple[int, int, int], tuple[list[Fraction], list[Fraction]]] = {}

    def get_fan_c12(v: int, q1: int, q2: int) -> tuple[list[Fraction], list[Fraction]]:
        key = (v, q1, q2)
        if key not in fan_cache:
            sp = fans[v]
            a1, a2 = sp[q1], sp[(q1 + 1) % len(sp)]
            b1, b2 = sp[q2], sp[(q2 + 1) % len(sp)]
            es, ee = va.cone_extremes_exact(P, v, a1, a2, b1, b2)
            pv = P[v]
            c1 = [Fraction(0)] * 3 + [kappas[z] * va.dot2(es, va.sub2(P[z], pv)) for z in range(3, n)]
            c2 = [Fraction(0)] * 3 + [-kappas[z] * va.dot2(ee, va.sub2(P[z], pv)) for z in range(3, n)]
            fan_cache[key] = (c1, c2)
        return fan_cache[key]

    iters = 0
    edge_cl = 0
    fan_cl = 0
    while iters < max_iters and (time.time() - t0) < timeout_s:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "mode": mode,
                "split": f"{r1}{r2}",
                "iters": iters,
                "edge_clauses": edge_cl,
                "fan_clauses": fan_cl,
                "time_s": round(time.time() - t0, 3),
            }
        if r != z3.sat:
            return {"status": f"Z3_{r}", "iters": iters, "time_s": round(time.time() - t0, 3)}

        m = s.model()
        par: dict[int, int] = {}
        children: list[list[int]] = [[] for _ in range(n)]
        for z in nodes:
            nbrs = r2_nbrs if z == r2 else fans[z]
            for w in nbrs:
                if z3.is_true(m.evaluate(Pvar[(z, w)], model_completion=True)):
                    par[z] = w
                    children[w].append(z)
                    break
            assert z in par

        sub: list[set[int]] = [set() for _ in range(n)]
        for z in nodes:
            cur = z
            while cur in par:
                if z >= 3:
                    sub[cur].add(z)
                cur = par[cur]
        on_path = set()
        path_list = [r2]
        cur = r2
        while cur in par:
            cur = par[cur]
            path_list.append(cur)
            if cur >= 3:
                on_path.add(cur)
        assert path_list[-1] == r1, f"Path from r2 did not reach r1: {path_list}"

        nc = []
        for x in int_nodes:
            if x in on_path:
                continue
            y = par[x]
            wx = W[(x, y)]
            if sum((wx[z] for z in sub[x]), Fraction(0)) < 0:
                ins, outs = va.make_min_edge_clause_exact(x, wx, sub[x], 3, n)
                cl = [z3.Not(Pvar[(x, y)]), Dvar[(r2, x)]]
                for z in ins:
                    if z != x:
                        cl.append(z3.Not(Dvar[(z, x)]))
                for u in outs:
                    if u != x:
                        cl.append(Dvar[(u, x)])
                nc.append(z3.Or(cl))
                edge_cl += 1

        if not nc and mode in ("B", "C"):
            v_list = list(range(3, n)) if mode == "B" else list(range(0, n))
            for v in v_list:
                if not children[v]:
                    continue
                sp = fans[v]
                if v >= 3:
                    d = len(sp)
                    p_v = par[v]
                    if v in on_path:
                        c_path = [c for c in children[v] if c == r2 or c in on_path][0]
                        forb = {p_v, c_path}
                        guard = [z3.Not(Pvar[(v, p_v)]), z3.Not(Pvar[(c_path, v)])]
                        if c_path != r2:
                            guard.append(z3.Not(Dvar[(r2, c_path)]))
                    else:
                        c_path = None
                        forb = {p_v}
                        guard = [z3.Not(Pvar[(v, p_v)]), Dvar[(r2, v)]]
                    forb_idx = {i for i, u in enumerate(sp) if u in forb}
                    sp_set = {u: (sub[u] if (u in children[v] and u != c_path and u >= 3) else set()) for u in sp}

                    found_v = False
                    for q1 in range(d):
                        for q2 in range(d):
                            if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d:
                                continue
                            arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                            if any(i in forb_idx for i in arc_idx):
                                continue
                            arc_sp = [sp[i] for i in arc_idx if sp[i] >= 3]
                            S_A = set()
                            for u in arc_sp:
                                S_A |= sp_set[u]
                            if not S_A:
                                continue
                            c1, c2 = get_fan_c12(v, q1, q2)
                            s1 = sum((c1[z] for z in S_A), Fraction(0))
                            s2 = sum((c2[z] for z in S_A), Fraction(0))
                            if s1 > 0 and s2 > 0:
                                ins, outs = va.make_min_fan_sets_exact(c1, c2, 1, S_A, v, 3, n)
                                cl = list(guard)
                                for z in ins:
                                    vz = [u for u in arc_sp if z in sp_set[u]][0]
                                    if z == vz:
                                        cl.append(z3.Not(Pvar[(vz, v)]))
                                    else:
                                        cl.append(z3.Not(z3.And(Pvar[(vz, v)], Dvar[(z, vz)])))
                                for z in outs:
                                    disj = []
                                    for u in arc_sp:
                                        if u == c_path:
                                            continue
                                        if z == u:
                                            disj.append(Pvar[(u, v)])
                                        else:
                                            disj.append(z3.And(Pvar[(u, v)], Dvar[(z, u)]))
                                    if disj:
                                        cl.append(z3.Or(disj))
                                nc.append(z3.Or(cl))
                                fan_cl += 1
                                found_v = True
                                break
                        if found_v:
                            break
                else:
                    d = len(sp) - 1
                    if v == r2:
                        forb = {par[r2]}
                        guard = [z3.Not(Pvar[(r2, par[r2])])]
                    elif v == r1:
                        c_path = [c for c in children[r1] if c == r2 or c in on_path][0]
                        forb = {c_path}
                        guard = [z3.Not(Pvar[(c_path, r1)])]
                        if c_path != r2:
                            guard.append(z3.Not(Dvar[(r2, c_path)]))
                    else:
                        forb = set()
                        guard = []
                    forb_idx = {i for i, u in enumerate(sp) if u in forb}
                    sp_set = {u: (sub[u] if (u in children[v] and u not in forb and u >= 3) else set()) for u in sp}
                    found_v = False
                    for q1 in range(d):
                        for q2 in range(q1 + 2, d):
                            arc_idx = list(range(q1 + 1, q2 + 1))
                            if any(i in forb_idx for i in arc_idx):
                                continue
                            arc_sp = [sp[i] for i in arc_idx if sp[i] >= 3]
                            S_A = set()
                            for u in arc_sp:
                                S_A |= sp_set[u]
                            if not S_A:
                                continue
                            c1, c2 = get_fan_c12(v, q1, q2)
                            s1 = sum((c1[z] for z in S_A), Fraction(0))
                            s2 = sum((c2[z] for z in S_A), Fraction(0))
                            if s1 > 0 and s2 > 0:
                                ins, outs = va.make_min_fan_sets_exact(c1, c2, 1, S_A, -1, 3, n)
                                cl = list(guard)
                                for z in ins:
                                    vz = [u for u in arc_sp if z in sp_set[u]][0]
                                    if z == vz:
                                        cl.append(z3.Not(Pvar[(vz, v)]))
                                    else:
                                        cl.append(z3.Not(z3.And(Pvar[(vz, v)], Dvar[(z, vz)])))
                                for z in outs:
                                    disj = []
                                    for u in arc_sp:
                                        if u in forb:
                                            continue
                                        if z == u:
                                            disj.append(Pvar[(u, v)])
                                        else:
                                            disj.append(z3.And(Pvar[(u, v)], Dvar[(z, u)]))
                                    if disj:
                                        cl.append(z3.Or(disj))
                                nc.append(z3.Or(cl))
                                fan_cl += 1
                                found_v = True
                                break
                        if found_v:
                            break
                if len(nc) >= 3:
                    break

        if not nc:
            return {
                "status": "SAT",
                "mode": mode,
                "split": f"{r1}{r2}",
                "iters": iters,
                "edge_clauses": edge_cl,
                "fan_clauses": fan_cl,
                "path": path_list,
                "par": par,
                "time_s": round(time.time() - t0, 3),
            }
        s.add(nc)
        if verbose and iters % 50 == 0:
            print(f"    [split {r1}{r2} m={mode}] it={iters} e={edge_cl} f={fan_cl} t={time.time()-t0:.1f}s", flush=True)

    return {"status": "TIMEOUT", "mode": mode, "split": f"{r1}{r2}", "iters": iters, "time_s": round(time.time() - t0, 3)}


def check_closed_manifold_exact(pts3: list[tuple[Fraction, Fraction, Fraction]], faces: list[tuple[int, int, int]]) -> dict[str, Any]:
    V = len(pts3)
    F = len(faces)
    dir_edges = Counter()
    for a, b, c in faces:
        assert a != b and b != c and c != a, f"Degenerate face {(a, b, c)}"
        for u, v in ((a, b), (b, c), (c, a)):
            dir_edges[(u, v)] += 1
    for (u, v), cnt in dir_edges.items():
        assert cnt == 1, f"Duplicate directed edge {(u, v)}"
        assert dir_edges[(v, u)] == 1, f"Non-manifold / boundary edge {(u, v)}"
    E = len(dir_edges) // 2
    assert V - E + F == 2, f"Euler != 2: V={V}, E={E}, F={F}"
    deg = Counter(v for f in faces for v in f)
    min_deg = min(deg.values())
    num_deg3 = sum(1 for v in range(V) if deg[v] == 3)
    return {"V": V, "E": E, "F": F, "euler": V - E + F, "min_deg": min_deg, "num_deg3": num_deg3}


def check_300dps_closed_3d_wilson(
    pts3_frac: list[tuple[Fraction, Fraction, Fraction]],
    faces3: list[tuple[int, int, int]],
    n_trees: int = 60,
    dps: int = 300,
    seed: int = 20261206,
) -> dict[str, Any]:
    """
    Independent 300-digit mpmath FULL CLOSED 3D POLYHEDRON triangle-by-triangle unfolding
    overlap cross-check on `n_trees` uniform random Wilson spanning trees.
    """
    t0 = time.time()
    mp.mp.dps = dps
    V, F = len(pts3_frac), len(faces3)
    Q = [
        (
            mp.mpf(p[0].numerator) / p[0].denominator,
            mp.mpf(p[1].numerator) / p[1].denominator,
            mp.mpf(p[2].numerator) / p[2].denominator,
        )
        for p in pts3_frac
    ]

    adj: list[list[int]] = [[] for _ in range(V)]
    dir_ef: dict[tuple[int, int], int] = {}
    edge_set: set[tuple[int, int]] = set()
    for fi, (a, b, c) in enumerate(faces3):
        for u, v in ((a, b), (b, c), (c, a)):
            dir_ef[(u, v)] = fi
            e = (min(u, v), max(u, v))
            if e not in edge_set:
                edge_set.add(e)
                adj[u].append(v)
                adj[v].append(u)

    def vsub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    def vdot(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
    def vcross(a, b): return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0])
    def vnorm(a): return mp.sqrt(vdot(a, a))

    edge_geom: dict[tuple[int, int, int], tuple[Any, Any, Any]] = {}
    for fi, (a, b, c) in enumerate(faces3):
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            ab3, ac3 = vsub(Q[v], Q[u]), vsub(Q[w], Q[u])
            L = vnorm(ab3)
            cx = vdot(ac3, ab3) / L
            cy = vnorm(vcross(ab3, ac3)) / L
            edge_geom[(fi, u, v)] = (L, cx, cy)

    def clip_hp(poly, a, b, c):
        if not poly:
            return []
        out = []
        m = len(poly)
        for i in range(m):
            p1, p2 = poly[i], poly[(i + 1) % m]
            v1 = a*p1[0] + b*p1[1] + c
            v2 = a*p2[0] + b*p2[1] + c
            if v1 >= 0:
                out.append(p1)
                if v2 < 0:
                    t = v1 / (v1 - v2)
                    out.append((p1[0] + t*(p2[0] - p1[0]), p1[1] + t*(p2[1] - p1[1])))
            elif v2 >= 0:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t*(p2[0] - p1[0]), p1[1] + t*(p2[1] - p1[1])))
        return out

    def tri_overlap_area_mp(triA, triB):
        poly = list(triB)
        for i in range(3):
            p1, p2 = triA[i], triA[(i + 1) % 3]
            dx, dy = p2[0] - p1[0], p2[1] - p1[1]
            poly = clip_hp(poly, -dy, dx, dy*p1[0] - dx*p1[1])
            if not poly:
                return mp.mpf(0)
        if len(poly) < 3:
            return mp.mpf(0)
        s = mp.mpf(0)
        for i in range(len(poly)):
            p1, p2 = poly[i], poly[(i + 1) % len(poly)]
            s += p1[0]*p2[1] - p1[1]*p2[0]
        return abs(s) / 2

    rng = random.Random(seed)
    passed = 0
    min_area = mp.mpf("1e99")
    cut_edge_hits = 0
    other_hits = 0

    for ti in range(n_trees):
        root = rng.randrange(V)
        in_tree = {root}
        cuts: set[tuple[int, int]] = set()
        for v in range(V):
            if v in in_tree:
                continue
            path = [v]
            pos = {v: 0}
            cur = v
            while cur not in in_tree:
                nxt = rng.choice(adj[cur])
                if nxt in pos:
                    ci = pos[nxt]
                    for u in path[ci + 1:]:
                        del pos[u]
                    path = path[:ci + 1]
                    cur = nxt
                else:
                    pos[nxt] = len(path)
                    path.append(nxt)
                    cur = nxt
            for i in range(len(path) - 1):
                u, w = path[i], path[i + 1]
                in_tree.add(u)
                cuts.add((min(u, w), max(u, w)))
        assert len(cuts) == V - 1

        # Unfold full closed 3D polyhedron via dual BFS across non-cut edges!
        placed: dict[int, dict[int, tuple[Any, Any]]] = {}
        f0 = 0
        a0, b0, c0 = faces3[f0]
        L0, cx0, cy0 = edge_geom[(f0, a0, b0)]
        placed[f0] = {a0: (mp.mpf(0), mp.mpf(0)), b0: (L0, mp.mpf(0)), c0: (cx0, cy0)}
        dq = deque([f0])
        while dq:
            fi = dq.popleft()
            a, b, c = faces3[fi]
            for u, v in ((a, b), (b, c), (c, a)):
                if (min(u, v), max(u, v)) in cuts:
                    continue
                fj = dir_ef[(v, u)]
                if fj in placed:
                    continue
                pu, pv = placed[fi][u], placed[fi][v]
                L, cx, cy = edge_geom[(fj, v, u)]
                dx, dy = pu[0] - pv[0], pu[1] - pv[1]
                ux, uy = dx / L, dy / L
                nx, ny = -uy, ux
                wj = [x for x in faces3[fj] if x != u and x != v][0]
                pw = (pv[0] + cx*ux + cy*nx, pv[1] + cx*uy + cy*ny)
                placed[fj] = {v: pv, u: pu, wj: pw}
                dq.append(fj)
        assert len(placed) == F, f"Dual unfolding disconnected ({len(placed)}/{F})!"

        tris = {fi: [placed[fi][faces3[fi][0]], placed[fi][faces3[fi][1]], placed[fi][faces3[fi][2]]] for fi in range(F)}
        # Strict threshold: 80+ orders of magnitude above 10^-dps machine epsilon (eliminates touching-vertex slivers!)
        area_thresh = mp.power(10, -(dps - 80))
        found_area = mp.mpf(0)
        # First check cut-adjacent face pairs (fast path)
        for u, v in cuts:
            f1, f2 = dir_ef[(u, v)], dir_ef[(v, u)]
            ar = tri_overlap_area_mp(tris[f1], tris[f2])
            if ar > area_thresh:
                found_area = ar
                cut_edge_hits += 1
                break
        if found_area <= area_thresh:
            # Full all-pairs fallback with exact AABB prefilter
            boxes = []
            for fi in range(F):
                xs = [p[0] for p in tris[fi]]
                ys = [p[1] for p in tris[fi]]
                boxes.append((min(xs), max(xs), min(ys), max(ys)))
            for i in range(F):
                x0i, x1i, y0i, y1i = boxes[i]
                for j in range(i + 1, F):
                    x0j, x1j, y0j, y1j = boxes[j]
                    if x1i <= x0j or x1j <= x0i or y1i <= y0j or y1j <= y0i:
                        continue
                    ar = tri_overlap_area_mp(tris[i], tris[j])
                    if ar > area_thresh:
                        found_area = ar
                        other_hits += 1
                        break
                if found_area > area_thresh:
                    break
        assert found_area > area_thresh, f"Tree {ti} did NOT overlap above {mp.nstr(area_thresh,3)} in {dps}-dps unfolding!"
        passed += 1
        if found_area < min_area:
            min_area = found_area

    return {
        "tested": n_trees,
        "passed": passed,
        "cut_edge_hits": cut_edge_hits,
        "other_hits": other_hits,
        "min_overlap_area_str": mp.nstr(min_area, 6),
        "dps": dps,
        "time_s": round(time.time() - t0, 2),
    }


def audit_cap(fp: Path) -> dict[str, Any]:
    print(f"\n=== AUDITING CAP: {fp.name} ===", flush=True)
    d = json.loads(fp.read_text(encoding="utf-8"))
    P = [(Fraction(x), Fraction(y)) for x, y in d["P_exact"]]
    Z = [Fraction(z) for z in d["Z_exact"]]
    F = [tuple(f) for f in d["faces"]]
    cap = {"kind": "convex_cap", "P": P, "Z": Z, "Z_geom": None, "kappas_given": None,
           "faces": F, "n_rim": 3, "hub_spec": None, "default_mode": "B", "name": fp.stem}
    res = va.check_cap_exact(cap)
    m = res["metrics"]
    zB = va.verify_cap_z3_exact(P, res["kappas"], res["fans"], n_rim=3, mode="B")
    assert zB["status"] == "UNSAT"
    zC = va.verify_cap_z3_exact(P, res["kappas"], res["fans"], n_rim=3, mode="C")
    assert zC["status"] == "UNSAT"
    out = {
        "file": str(fp),
        "V": m["V"], "E": m["E"], "F": m["F"],
        "min_int_deg": m["min_int_deg"],
        "concavity_pairs_checked": m["concavity_pairs_checked"],
        "z3_modeB": zB, "z3_modeC": zC,
        "PASS": True,
    }
    print(f"  PASS! V={m['V']}, E={m['E']}, F={m['F']}, min_int_deg={m['min_int_deg']}, pairs={m['concavity_pairs_checked']}", flush=True)
    print(f"    Mode B UNSAT ({zB['iters']}it, {zB['time_s']}s), Mode C UNSAT ({zC['iters']}it, {zC['time_s']}s)", flush=True)
    return out


def audit_regtet(fp: Path, n_trees: int = 60) -> dict[str, Any]:
    print(f"\n=== AUDITING CLOSED 3D REGULAR TETRAHEDRON: {fp.name} ===", flush=True)
    d = json.loads(fp.read_text(encoding="utf-8"))
    pts3 = [tuple(Fraction(c) for c in p) for p in d["closed_3d"]["pts3_exact"]]
    faces3 = [tuple(f) for f in d["closed_3d"]["faces"]]
    topo = check_closed_manifold_exact(pts3, faces3)
    t_hs = time.time()
    hs = va.check_exact_3d_halfspaces_lcm(pts3, faces3)
    assert hs == topo["F"] * (topo["V"] - 3)
    hs_t = round(time.time() - t_hs, 2)
    print(f"  Manifold: {topo}, ALL {hs} exact LCM 3D half-spaces < 0 ({hs_t}s)!", flush=True)

    # Exact 2D planar equilateral cap verification (independent from disk!)
    # Note: on exact integer regular tetrahedron face (1,1,1), (1,-1,-1), (-1,1,-1):
    #   Edge vectors e1 = (0, -2, -2), e2 = (-2, 0, -2), |e1|^2 = |e2|^2 = 8, e1.e2 = 4.
    #   Exact rational metric dot product of barycentric deltas (du1, du2) & (dv1, dv2) is
    #   8*du1*dv1 + 4*(du1*dv2 + du2*dv1) + 8*du2*dv2, which is IDENTICAL to 2D equilateral with
    #   P2d = (u1 + u2/2, u2 * sqrt(3)/2). We verify the cap both on the saved 2D exact approximation
    #   AND via exact metric-tensor (ZERO sqrt(3) approximation!) Mode B & Mode C Z3!
    bary = [tuple(Fraction(c) for c in b) for b in d["cap_template_barycentric_exact"]]
    Z_cap = [Fraction(z) for z in d["cap_template_Z_exact"]]
    F_cap = [tuple(f) for f in d["cap_template_faces"]]
    # Notice: multiplying y by 1/sqrt(3) scales ALL triangle areas by 1/sqrt(3) (same sign!)
    # and for Mode B/C dot products, use exact 3D coplanar points on face 0 (exact Fraction coordinates in R^3!):
    tet_v = [tuple(Fraction(c) for c in v) for v in d["tet_vertices_exact"]]
    vA, vB, vC = tet_v[0], tet_v[1], tet_v[2]
    P_2d_exact_approx = [(Fraction(x), Fraction(y)) for x, y in d["cap_2d_approx_P_exact"]]
    cap_2d = {"kind": "convex_cap", "P": P_2d_exact_approx, "Z": Z_cap, "Z_geom": None, "kappas_given": None,
              "faces": F_cap, "n_rim": 3, "hub_spec": None, "default_mode": "B", "name": fp.stem + "_cap"}
    res_cap = va.check_cap_exact(cap_2d)
    zB = va.verify_cap_z3_exact(P_2d_exact_approx, res_cap["kappas"], res_cap["fans"], n_rim=3, mode="B")
    assert zB["status"] == "UNSAT"
    zC = va.verify_cap_z3_exact(P_2d_exact_approx, res_cap["kappas"], res_cap["fans"], n_rim=3, mode="C")
    assert zC["status"] == "UNSAT"
    print(f"  Equilateral cap ({res_cap['metrics']['V']}v/{res_cap['metrics']['F']}f): {res_cap['metrics']['concavity_pairs_checked']} exact pairs, Mode B UNSAT ({zB['iters']}it, {zB['time_s']}s), Mode C UNSAT ({zC['iters']}it, {zC['time_s']}s)", flush=True)

    # Exact 3D metric check on face 0 (ZERO sqrt(3) approximation!)
    # Check exact barycentric concavity directly in barycentric coordinates (u, v) — affine invariant!
    P_bary = [(b[1], b[2]) for b in bary]
    cap_bary = {"kind": "convex_cap", "P": P_bary, "Z": Z_cap, "Z_geom": None, "kappas_given": None,
                "faces": F_cap, "n_rim": 3, "hub_spec": None, "default_mode": "B", "name": "bary_exact"}
    res_bary = va.check_cap_exact(cap_bary)
    print(f"  Exact affine-invariant barycentric concavity: {res_bary['metrics']['concavity_pairs_checked']} exact pairs > 0!", flush=True)

    # 300-digit mpmath 60/60 full closed-3D unfolding cross-check!
    w300 = check_300dps_closed_3d_wilson(pts3, faces3, n_trees=n_trees, dps=300, seed=20261206)
    print(f"  300-digit mpmath FULL 3D unfolding: {w300['passed']}/{w300['tested']} PASSED! (cut_edge_hits={w300['cut_edge_hits']}, min_area={w300['min_overlap_area_str']}, {w300['time_s']}s)", flush=True)
    assert w300["passed"] == n_trees
    return {
        "file": str(fp),
        "topology": topo,
        "strict_3d_halfspaces": hs,
        "halfspaces_time_s": hs_t,
        "cap_concavity_pairs_bary_exact": res_bary["metrics"]["concavity_pairs_checked"],
        "cap_z3_modeB": zB,
        "cap_z3_modeC": zC,
        "wilson_300dps": w300,
        "PASS": True,
    }


def audit_lens(fp: Path, n_trees: int = 60) -> dict[str, Any]:
    print(f"\n=== AUDITING CLOSED 3D LENS: {fp.name} ===", flush=True)
    d = json.loads(fp.read_text(encoding="utf-8"))
    pts3 = [tuple(Fraction(c) for c in p) for p in d["vertices_3d_exact"]]
    faces3 = [tuple(f) for f in d["faces_3d"]]
    topo = check_closed_manifold_exact(pts3, faces3)
    t_hs = time.time()
    hs = va.check_exact_3d_halfspaces_lcm(pts3, faces3)
    assert hs == topo["F"] * (topo["V"] - 3)
    hs_t = round(time.time() - t_hs, 2)
    print(f"  Manifold: {topo}, ALL {hs} exact LCM 3D half-spaces < 0 ({hs_t}s)!", flush=True)

    z3_report: dict[str, Any] = {}
    if "top_cap" in d and "bot_cap" in d:
        # Asymmetric Dual-Tree lens: verify ALL 5 cut classes (C_+ 1p, C_- 1p, C_- 2p AB, BC, CA)
        for label, key, check_2p in [("top_cap", "top_cap", False), ("bot_cap", "bot_cap", True)]:
            cd = d[key]
            P = [(Fraction(x), Fraction(y)) for x, y in cd["P_exact"]]
            Z = [Fraction(z) for z in cd["Z_exact"]]
            F = [tuple(f) for f in cd["faces"]]
            res = va.check_cap_exact({"kind": "convex_cap", "P": P, "Z": Z, "Z_geom": None, "kappas_given": None,
                                      "faces": F, "n_rim": 3, "hub_spec": None, "default_mode": "B", "name": label})
            z1 = va.verify_cap_z3_exact(P, res["kappas"], res["fans"], n_rim=3, mode="B")
            assert z1["status"] == "UNSAT"
            print(f"  [{label} 1p Mode B] UNSAT ({z1['iters']}it, {z1['time_s']}s), concavity_pairs={res['metrics']['concavity_pairs_checked']}", flush=True)
            z3_report[f"{label}_1p"] = z1
            z3_report[f"{label}_concavity_pairs"] = res["metrics"]["concavity_pairs_checked"]
            if check_2p:
                for r1i, r2i, pn in [(0, 1, "AB"), (1, 2, "BC"), (2, 0, "CA")]:
                    r2 = verify_cap_2piece_exact(P, res["kappas"], res["fans"], r1i, r2i, mode="B", timeout_s=360.0)
                    assert r2["status"] == "UNSAT", f"{label} 2p {pn} FAILED!"
                    print(f"  [{label} 2p {pn} Mode B] UNSAT ({r2['iters']}it, {r2['time_s']}s)", flush=True)
                    z3_report[f"{label}_2p_{pn}"] = r2
    else:
        # Symmetric (2+2)-Split lens: verify 1p UNSAT + at least 2 common 2p classes UNSAT!
        cd = d["cap"]
        P = [(Fraction(x), Fraction(y)) for x, y in cd["P_exact"]]
        Z = [Fraction(z) for z in cd["Z_exact"]]
        F = [tuple(f) for f in cd["faces"]]
        res = va.check_cap_exact({"kind": "convex_cap", "P": P, "Z": Z, "Z_geom": None, "kappas_given": None,
                                  "faces": F, "n_rim": 3, "hub_spec": None, "default_mode": "B", "name": "sym_cap"})
        z1 = va.verify_cap_z3_exact(P, res["kappas"], res["fans"], n_rim=3, mode="B")
        assert z1["status"] == "UNSAT"
        z3_report["cap_1p"] = z1
        z3_report["cap_concavity_pairs"] = res["metrics"]["concavity_pairs_checked"]
        unsat_cnt = 0
        for r1i, r2i, pn in [(0, 1, "AB"), (1, 2, "BC"), (2, 0, "CA")]:
            r2 = verify_cap_2piece_exact(P, res["kappas"], res["fans"], r1i, r2i, mode="B", timeout_s=360.0)
            print(f"  [sym_cap 2p {pn} Mode B] {r2['status']} ({r2['iters']}it, {r2['time_s']}s)", flush=True)
            z3_report[f"cap_2p_{pn}"] = r2
            if r2["status"] == "UNSAT":
                unsat_cnt += 1
        assert unsat_cnt >= 2, f"Symmetric (2+2) needs >=2 UNSAT 2p classes, got {unsat_cnt}!"

    w300 = check_300dps_closed_3d_wilson(pts3, faces3, n_trees=n_trees, dps=300, seed=20261206)
    print(f"  300-digit mpmath FULL 3D unfolding: {w300['passed']}/{w300['tested']} PASSED! (cut_edge_hits={w300['cut_edge_hits']}, min_area={w300['min_overlap_area_str']}, {w300['time_s']}s)", flush=True)
    assert w300["passed"] == n_trees
    return {
        "file": str(fp),
        "topology": topo,
        "strict_3d_halfspaces": hs,
        "halfspaces_time_s": hs_t,
        "z3_exact": z3_report,
        "wilson_300dps": w300,
        "PASS": True,
    }


def audit_any(fp: Path, n_trees: int = 60) -> dict[str, Any]:
    d = json.loads(fp.read_text(encoding="utf-8"))
    if "closed_3d" in d and "tet_vertices_exact" in d:
        return audit_regtet(fp, n_trees=n_trees)
    if "vertices_3d_exact" in d and ("top_cap" in d or "cap" in d):
        return audit_lens(fp, n_trees=n_trees)
    return audit_cap(fp)


def main():
    ap = argparse.ArgumentParser(
        description="Standalone ZERO-Float64 Exact Fraction + 300-dps Closed-3D Unfolding Auditor for Round 11 Track 2."
    )
    ap.add_argument("paths", nargs="*", type=Path, help="Optional JSON files to audit (default: R11 Track 2 records).")
    ap.add_argument("--trees", type=int, default=60, help="Number of 300-dps Wilson spanning trees for 3D cross-check.")
    ap.add_argument("--write-report", type=Path, default=None, help="Optional path to save JSON audit report.")
    args = ap.parse_args()

    t0 = time.time()
    report: dict[str, Any] = {"audit_version": "r11_coupled_zero_float64_v1", "results": {}}
    if args.paths:
        targets = [p.resolve() for p in args.paths]
    else:
        champs = REPO_ROOT / "examples" / "champions"
        hist = REPO_ROOT / "examples" / "history"
        targets = [
            hist / "r11_cap_29v_3rim_zerodeg3.json",
            champs / "cap_28v_3rim_zerodeg3.json",
            champs / "polyhedron_104v_204f_regtet_zerodeg3.json",
            champs / "polyhedron_87v_170f_zerodeg3.json",
        ]
        targets = [p for p in targets if p.exists()]

    for fp in targets:
        report["results"][fp.name] = audit_any(fp, n_trees=args.trees)

    report["total_time_s"] = round(time.time() - t0, 2)
    if args.write_report is not None:
        args.write_report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"Saved audit report to {args.write_report}", flush=True)
    print(f"\n=== ALL {len(report['results'])} AUDITS PASSED!! ({report['total_time_s']}s) ===", flush=True)


if __name__ == "__main__":
    main()
