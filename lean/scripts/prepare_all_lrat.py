#!/usr/bin/env python3
"""
Master Pure-RUP LRAT Proof Generation, Multi-Pass Core Trimming, Variable Pruning,
& Bit-Packing Pipeline for ALL 5 Flagship Durer Counterexamples.

Outputs written strictly inside `lean/scripts/out/`:
  1. `tet196_superdome_lrat.json`     -- 196v / 388f Sub-200v Super-Dome (51v cap, finite-Z 65-dps iv)
  2. `tet104_finitez_lrat.json`       -- 104v / 204f Zero-Deg-3 RegTet (28v cap, finite-Z 80-dps iv)
     `tet104_asymptotic_lrat.json`    -- 104v / 204f Zero-Deg-3 RegTet (28v planar cap, s->0+ Mode B)
  3. `lens87_finitez_5cases_lrat.json`-- 87v / 170f Zero-Deg-3 2-Cap Lens (all 5 Dual-Tree cases, 80-dps iv)
     `lens87_asymptotic_5cases_lrat.json` -- 87v / 170f Lens (all 5 cases, s->0+ Mode B)
  4. `cap57_spread_lrat.json`         -- 57v 6-Rim Ultra-Spread Cap (pure Mode A exact Fraction)
     `cap57_spread_closed.json`       -- 58v strictly convex closed 3D polyhedron (q_bot + q0) + flat-rim companions
  5. `tet2116_151deg_lrat.json`       -- 2116v / 4228f 151.848 deg SNSF-Q86 RegTet (531v cap, pure Mode A)

Every generated LRAT proof is independently verified with the exact Python mirror of
`lean/Durer/Lrat.lean` (`scanR` / `initR` / `rupR` / `rupCheck` / `checkR`), enforcing:
  has_rat == False, lrat_sim_ok == True, last_clause == [],
  max_lit < 65536, max_clause_id < 1048575, max_hints <= 1024, max_clause_len <= 256.
"""
from __future__ import annotations

import argparse
import json
import math
import sys
import time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any

import z3

SCRIPTS_DIR = Path(__file__).resolve().parent
LEAN_DIR = SCRIPTS_DIR.parent
REPO_ROOT = LEAN_DIR.parent
VERIFY_DIR = REPO_ROOT / "verify"
CHAMPIONS_DIR = REPO_ROOT / "examples" / "champions"
OUT_DIR = SCRIPTS_DIR / "out"
R9_TURBO_DIR = Path(r"O:\Projects\durer-verification-v2\smaller-examples\round9\break-150")

for p in (SCRIPTS_DIR, VERIFY_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

import lrat_core as lc
import verify_all as va
import verify_r8_finite_z as vr8
import verify_r12_superdome as vr12


# ==================== Shared 1-Piece & 2-Piece CNF Builders ====================

def add_1piece_structural_cnf(cnf: lc.CNFBuilder, fans: list[list[int]], n: int, n_rim: int) -> None:
    """Add 1-piece rim-rooted spanning forest structural clauses (P and D)."""
    P = {(z, w): cnf.var(("P", z, w)) for z in range(n_rim, n) for w in fans[z]}
    D = {(z, x): cnf.var(("D", z, x)) for z in range(n_rim, n) for x in range(n_rim, n) if z != x}

    for z in range(n_rim, n):
        nbrs = fans[z]
        cnf.add_clause([P[(z, w)] for w in nbrs], "struct_P_alo", [z])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                cnf.add_clause([-P[(z, nbrs[i])], -P[(z, nbrs[j])]], "struct_P_amo", [z, nbrs[i], nbrs[j]])

    for z in range(n_rim, n):
        for w in fans[z]:
            npzw = -P[(z, w)]
            if w < n_rim:
                for x in range(n_rim, n):
                    if x != z:
                        cnf.add_clause([npzw, -D[(z, x)]], "struct_D_rim", [z, w, x])
            else:
                cnf.add_clause([npzw, -D[(w, z)]], "struct_D_asym", [z, w])
                cnf.add_clause([npzw, D[(z, w)]], "struct_D_child", [z, w])
                for x in range(n_rim, n):
                    if x != z and x != w:
                        cnf.add_clause([npzw, -D[(z, x)], D[(w, x)]], "struct_D_up", [z, w, x])
                        cnf.add_clause([npzw, D[(z, x)], -D[(w, x)]], "struct_D_dn", [z, w, x])


def add_fan_structural_cnf(
    cnf: lc.CNFBuilder,
    fans: list[list[int]],
    n: int,
    n_rim: int,
    v: int,
    q1: int,
    q2: int,
    active_verts: list[int] | None = None,
    roots_set: set[int] | None = None,
    forbid_edges: set[tuple[int, int]] | None = None,
) -> tuple[int, dict[int, int]]:
    """
    Add PA(v, q1, q2) and FA(v, q1, q2, z) structural clauses (works for BOTH 1-piece and 2-piece!).
    arc_s = {sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)}.
    """
    sp = fans[v]
    d = len(sp)
    arc_s = {sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)}
    active = active_verts if active_verts is not None else list(range(n_rim, n))
    roots = roots_set if roots_set is not None else set(range(n_rim))
    forb = forbid_edges or set()

    vPA = cnf.var(("PA", v, q1, q2))
    for w in sp:
        if (v, w) in forb:
            continue
        pvw = cnf.var(("P", v, w))
        if w in arc_s:
            cnf.add_clause([-pvw, vPA], "struct_PA_pos", [v, q1, q2, w])
        else:
            cnf.add_clause([-pvw, -vPA], "struct_PA_neg", [v, q1, q2, w])

    FA: dict[int, int] = {z: cnf.var(("FA", v, q1, q2, z)) for z in active if z != v}
    for z in active:
        if z == v:
            continue
        az = FA[z]
        for w in fans[z]:
            if (z, w) in forb:
                continue
            npzw = -cnf.var(("P", z, w))
            if w == v:
                if z in arc_s:
                    cnf.add_clause([npzw, az], "struct_FA_in", [v, q1, q2, z])
                else:
                    cnf.add_clause([npzw, -az], "struct_FA_out", [v, q1, q2, z])
            elif w in roots:
                cnf.add_clause([npzw, -az], "struct_FA_rim", [v, q1, q2, z, w])
            else:
                aw = FA[w]
                cnf.add_clause([npzw, -az, aw], "struct_FA_up", [v, q1, q2, z, w])
                cnf.add_clause([npzw, az, -aw], "struct_FA_dn", [v, q1, q2, z, w])
    return vPA, FA


def add_2piece_structural_cnf(
    cnf: lc.CNFBuilder, fans: list[list[int]], n: int, r1: int, r2: int
) -> tuple[list[int], set[int], set[tuple[int, int]]]:
    """Add 2-piece (r1, r2)-split structural clauses (P, D, R1)."""
    r3 = ({0, 1, 2} - {r1, r2}).pop()
    active = [r2] + list(range(3, n))
    roots = {r1, r3}
    forb = {(r2, u) for u in fans[r2] if u < 3}

    P = {(v, u): cnf.var(("P", v, u)) for v in active for u in fans[v] if (v, u) not in forb}
    D = {(z, x): cnf.var(("D", z, x)) for x in active for z in active if x != z}
    R1 = {v: cnf.var(("R1", v)) for v in active}

    for v in active:
        allowed = [u for u in fans[v] if (v, u) not in forb]
        cnf.add_clause([P[(v, u)] for u in allowed], "struct_P_alo", [v])
        for i in range(len(allowed)):
            for j in range(i + 1, len(allowed)):
                cnf.add_clause([-P[(v, allowed[i])], -P[(v, allowed[j])]], "struct_P_amo", [v, allowed[i], allowed[j]])

    for i, x in enumerate(active):
        for z in active[i + 1 :]:
            cnf.add_clause([-D[(z, x)], -D[(x, z)]], "struct_D_asym2", [x, z])

    for z in active:
        for u in fans[z]:
            if (z, u) in forb:
                continue
            npzu = -P[(z, u)]
            if u in roots:
                for x in active:
                    if x != z:
                        cnf.add_clause([npzu, -D[(z, x)]], "struct_D_rim", [z, u, x])
            else:
                cnf.add_clause([npzu, D[(z, u)]], "struct_D_child", [z, u])
                for x in active:
                    if x != z and x != u:
                        cnf.add_clause([npzu, -D[(u, x)], D[(z, x)]], "struct_D_dn", [z, u, x])
                        cnf.add_clause([npzu, D[(u, x)], -D[(z, x)]], "struct_D_up", [z, u, x])

    for v in active:
        for u in fans[v]:
            if (v, u) in forb:
                continue
            npvu = -P[(v, u)]
            if u == r1:
                cnf.add_clause([npvu, R1[v]], "struct_R1_r1", [v, u])
            elif u in roots:
                cnf.add_clause([npvu, -R1[v]], "struct_R1_r3", [v, u])
            else:
                cnf.add_clause([npvu, -R1[u], R1[v]], "struct_R1_dn", [v, u])
                cnf.add_clause([npvu, R1[u], -R1[v]], "struct_R1_up", [v, u])
    cnf.add_clause([R1[r2]], "struct_R1_bridge", [r2])
    return active, roots, forb


# ==================== Exact Fraction Asymptotic Mode A / Mode B Solvers ====================

def cone_extremes_3d_or_2d(
    P: list[Any],
    v: int,
    a1: int,
    a2: int,
    b1: int,
    b2: int,
    n0: tuple[Fraction, Fraction, Fraction] | None = None,
) -> tuple[Any, Any]:
    """Exact Fraction cone extremes for either 2D points P or 3D planar points P with normal n0."""
    if n0 is None:
        return va.cone_extremes_exact(P, v, a1, a2, b1, b2)
    r1 = va.sub3(P[a1], P[v])
    r2 = va.sub3(P[a2], P[v])
    r3 = va.sub3(P[v], P[b1])
    r4 = va.sub3(P[v], P[b2])
    R = [r1, r2, r3, r4]

    def det_p(u, w):
        return va.dot3(n0, va.cross3(u, w))

    e_start = None
    e_end = None
    for r in R:
        ds = [det_p(r, x) for x in R]
        if all(d >= 0 for d in ds) and any(d > 0 for d in ds):
            e_start = r
            break
    for r in R:
        ds = [det_p(x, r) for x in R]
        if all(d >= 0 for d in ds) and any(d > 0 for d in ds):
            e_end = r
            break
    assert e_start is not None and e_end is not None, f"Failed 3D planar cone_extremes at v={v}"
    return e_start, e_end


def mine_asymptotic_1piece_clauses(
    P: list[Any],
    kappas: list[Fraction],
    fans: list[list[int]],
    n_rim: int = 3,
    allow_fans: bool = True,
    n0: tuple[Fraction, Fraction, Fraction] | None = None,
    use_eager: bool = True,
) -> dict[str, Any]:
    """
    Exact Fraction Z3 CEGAR returning the exact list of sound edge & vertex-fan overlap clauses
    (using canonical `(v, q1, q2, ins, outs)` fan indexing matching `ExactR8Certifier`!).
    """
    t0 = time.time()
    n = len(P)
    is_3d = len(P[0]) == 3
    if is_3d:
        assert n0 is not None or not allow_fans

    # Exact Fraction edgeScore weights W[(x, y)][z]
    W: dict[tuple[int, int], list[Fraction]] = {}
    for x in range(n_rim, n):
        px = P[x]
        if is_3d:
            diffs3 = [va.sub3(px, P[z]) for z in range(n)]
            for y in fans[x]:
                dyx3 = va.sub3(P[y], px)
                W[(x, y)] = [Fraction(0)] * n_rim + [
                    kappas[z] * va.dot3(dyx3, diffs3[z]) for z in range(n_rim, n)
                ]
        else:
            diffs2 = [va.sub2(px, P[z]) for z in range(n)]
            for y in fans[x]:
                dyx2 = va.sub2(P[y], px)
                W[(x, y)] = [Fraction(0)] * n_rim + [
                    kappas[z] * va.dot2(dyx2, diffs2[z]) for z in range(n_rim, n)
                ]

    # Build directed interior fan tests (v, q1, q2) matching ExactR8Certifier's CCW arc_s!
    fan_tests: list[tuple[int, int, int, list[int], Any, Any]] = []
    if allow_fans:
        for v in range(n_rim, n):
            sp = fans[v]
            d = len(sp)
            for q1 in range(d):
                for q2 in range(d):
                    if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d:
                        continue
                    a1, a2 = sp[q1], sp[(q1 + 1) % d]
                    b1, b2 = sp[q2], sp[(q2 + 1) % d]
                    arc = [sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)]
                    es, ee = cone_extremes_3d_or_2d(P, v, a1, a2, b1, b2, n0=n0)
                    fan_tests.append((v, q1, q2, arc, es, ee))

    fc_cache: dict[int, tuple[list[Fraction], list[Fraction]]] = {}

    def get_fc(idx: int) -> tuple[list[Fraction], list[Fraction]]:
        if idx not in fc_cache:
            v, _q1, _q2, _arc, es, ee = fan_tests[idx]
            pv = P[v]
            if is_3d:
                c1 = [Fraction(0)] * n_rim + [kappas[z] * va.dot3(es, va.sub3(P[z], pv)) for z in range(n_rim, n)]
                c2 = [Fraction(0)] * n_rim + [-kappas[z] * va.dot3(ee, va.sub3(P[z], pv)) for z in range(n_rim, n)]
            else:
                c1 = [Fraction(0)] * n_rim + [kappas[z] * va.dot2(es, va.sub2(P[z], pv)) for z in range(n_rim, n)]
                c2 = [Fraction(0)] * n_rim + [-kappas[z] * va.dot2(ee, va.sub2(P[z], pv)) for z in range(n_rim, n)]
            fc_cache[idx] = (c1, c2)
        return fc_cache[idx]

    s = z3.SimpleSolver()
    Pvar = {(z, w): z3.Bool(f"P_{z}_{w}") for z in range(n_rim, n) for w in fans[z]}
    Dvar = {(z, x): z3.Bool(f"D_{z}_{x}") for z in range(n_rim, n) for x in range(n_rim, n) if z != x}

    clauses = []
    for z in range(n_rim, n):
        nbrs = fans[z]
        clauses.append(z3.Or([Pvar[(z, w)] for w in nbrs]))
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                clauses.append(z3.Or(z3.Not(Pvar[(z, nbrs[i])]), z3.Not(Pvar[(z, nbrs[j])])))
    for z in range(n_rim, n):
        for w in fans[z]:
            npzw = z3.Not(Pvar[(z, w)])
            if w < n_rim:
                for x in range(n_rim, n):
                    if x != z:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)])))
            else:
                clauses.append(z3.Or(npzw, z3.Not(Dvar[(w, z)])))
                clauses.append(z3.Or(npzw, Dvar[(z, w)]))
                for x in range(n_rim, n):
                    if x != z and x != w:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)]), Dvar[(w, x)]))
                        clauses.append(z3.Or(npzw, Dvar[(z, x)], z3.Not(Dvar[(w, x)])))

    edge_clauses: list[tuple[int, int, list[int], list[int]]] = []
    fan_clauses: list[tuple[int, int, int, list[int], list[int]]] = []

    if use_eager:
        for x in range(n_rim, n):
            for y in fans[x]:
                wx = W[(x, y)]
                tot_pos = sum((val for val in wx[n_rim:] if val > 0), Fraction(0))
                for z in range(n_rim, n):
                    if z != x and wx[z] < 0 and wx[z] + tot_pos < 0:
                        clauses.append(z3.Or(z3.Not(Pvar[(x, y)]), z3.Not(Dvar[(z, x)])))
                        edge_clauses.append((x, y, [z], []))
    s.add(clauses)

    fan_vars: dict[tuple[int, int, int], tuple[Any, dict[int, Any]]] = {}

    def ensure_fv(v: int, q1: int, q2: int, arc_s: set[int]) -> tuple[Any, dict[int, Any]]:
        key = (v, q1, q2)
        if key in fan_vars:
            return fan_vars[key]
        nc = []
        vPA = z3.Bool(f"PA_{v}_{q1}_{q2}")
        for w in fans[v]:
            nc.append(z3.Or(z3.Not(Pvar[(v, w)]), vPA if w in arc_s else z3.Not(vPA)))
        A = {z: z3.Bool(f"FA_{v}_{q1}_{q2}_{z}") for z in range(n_rim, n) if z != v}
        for z in range(n_rim, n):
            if z == v:
                continue
            az = A[z]
            for w in fans[z]:
                npzw = z3.Not(Pvar[(z, w)])
                if w == v:
                    nc.append(z3.Or(npzw, az if z in arc_s else z3.Not(az)))
                elif w < n_rim:
                    nc.append(z3.Or(npzw, z3.Not(az)))
                else:
                    aw = A[w]
                    nc.append(z3.Or(npzw, z3.Not(az), aw))
                    nc.append(z3.Or(npzw, az, z3.Not(aw)))
        s.add(nc)
        fan_vars[key] = (vPA, A)
        return fan_vars[key]

    iters = 0
    while True:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "iters": iters,
                "edges": edge_clauses,
                "fans": fan_clauses,
                "W": W,
                "time_s": round(time.time() - t0, 3),
            }
        assert r == z3.sat, f"Unexpected Z3 result: {r}"
        m = s.model()
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        for z in range(n_rim, n):
            for w in fans[z]:
                if z3.is_true(m.evaluate(Pvar[(z, w)], model_completion=True)):
                    par[z] = w
                    break
            assert par[z] != -1
        sub = [set() for _ in range(n)]
        ch: list[list[int]] = [[] for _ in range(n)]
        for z in range(n_rim, n):
            ch[par[z]].append(z)
            cur = z
            while cur >= n_rim:
                sub[cur].add(z)
                cur = par[cur]

        nc = []
        for x in range(n_rim, n):
            y = par[x]
            wx = W[(x, y)]
            if sum((wx[z] for z in sub[x]), Fraction(0)) < 0:
                ins, outs = va.make_min_edge_clause_exact(x, wx, sub[x], n_rim, n)
                nc.append(
                    z3.Or(
                        [z3.Not(Pvar[(x, y)])]
                        + [z3.Not(Dvar[(z, x)]) for z in ins]
                        + [Dvar[(u, x)] for u in outs]
                    )
                )
                edge_clauses.append((x, y, ins, outs))

        if not nc and allow_fans:
            # Prefer already-created fan vars first
            ft_by_key = {(t[0], t[1], t[2]): i for i, t in enumerate(fan_tests)}
            order = [ft_by_key[k] for k in fan_vars if k in ft_by_key] + [
                i for i, t in enumerate(fan_tests) if (t[0], t[1], t[2]) not in fan_vars
            ]
            for idx in order:
                v, q1, q2, arc, _es, _ee = fan_tests[idx]
                if not ch[v] or par[v] in arc:
                    continue
                zs: set[int] = set()
                for w in arc:
                    if w >= n_rim and par[w] == v:
                        zs |= sub[w]
                if not zs:
                    continue
                c1, c2 = get_fc(idx)
                s1 = sum((c1[z] for z in zs), Fraction(0))
                s2 = sum((c2[z] for z in zs), Fraction(0))
                if s1 > 0 and s2 > 0:
                    vPA, A = ensure_fv(v, q1, q2, set(arc))
                    ins, outs = va.make_min_fan_sets_exact(c1, c2, 1, zs, v, n_rim, n)
                    nc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                    fan_clauses.append((v, q1, q2, ins, outs))
                    if len(nc) >= 3:
                        break
        assert nc, f"SAT in asymptotic 1-piece CEGAR! par={par}"
        s.add(nc)


def mine_asymptotic_2piece_clauses(
    P: list[tuple[Fraction, Fraction]],
    kappas: list[Fraction],
    fans: list[list[int]],
    r1: int,
    r2: int,
    allow_fans: bool = True,
) -> dict[str, Any]:
    """
    Exact Fraction 2-piece (r1, r2)-split Z3 CEGAR using clean CNF `PA(v,q1,q2) ∨ FA(v,q1,q2,r2) ∨ ...`
    fan clauses (strictly right-bank off-bridge)!
    """
    t0 = time.time()
    n = len(P)
    r3 = ({0, 1, 2} - {r1, r2}).pop()
    active = [r2] + list(range(3, n))
    roots = {r1, r3}
    forb = {(r2, u) for u in fans[r2] if u < 3}

    W: dict[tuple[int, int], list[Fraction]] = {}
    for x in range(3, n):
        px = P[x]
        diffs2 = [va.sub2(px, P[z]) for z in range(n)]
        for y in fans[x]:
            dyx2 = va.sub2(P[y], px)
            W[(x, y)] = [Fraction(0)] * 3 + [kappas[z] * va.dot2(dyx2, diffs2[z]) for z in range(3, n)]

    fan_tests: list[tuple[int, int, int, list[int], Any, Any]] = []
    if allow_fans:
        for v in range(3, n):
            sp = fans[v]
            d = len(sp)
            for q1 in range(d):
                for q2 in range(d):
                    if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d:
                        continue
                    a1, a2 = sp[q1], sp[(q1 + 1) % d]
                    b1, b2 = sp[q2], sp[(q2 + 1) % d]
                    arc = [sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)]
                    es, ee = va.cone_extremes_exact(P, v, a1, a2, b1, b2)
                    fan_tests.append((v, q1, q2, arc, es, ee))

    fc_cache: dict[int, tuple[list[Fraction], list[Fraction]]] = {}

    def get_fc(idx: int) -> tuple[list[Fraction], list[Fraction]]:
        if idx not in fc_cache:
            v, _q1, _q2, _arc, es, ee = fan_tests[idx]
            pv = P[v]
            c1 = [Fraction(0)] * 3 + [kappas[z] * va.dot2(es, va.sub2(P[z], pv)) for z in range(3, n)]
            c2 = [Fraction(0)] * 3 + [-kappas[z] * va.dot2(ee, va.sub2(P[z], pv)) for z in range(3, n)]
            fc_cache[idx] = (c1, c2)
        return fc_cache[idx]

    s = z3.SimpleSolver()
    Pvar = {(v, u): z3.Bool(f"P2_{v}_{u}") for v in active for u in fans[v] if (v, u) not in forb}
    Dvar = {(z, x): z3.Bool(f"D2_{z}_{x}") for x in active for z in active if x != z}
    R1 = {v: z3.Bool(f"R1_{v}") for v in active}

    clauses = []
    for v in active:
        allowed = [u for u in fans[v] if (v, u) not in forb]
        clauses.append(z3.Or([Pvar[(v, u)] for u in allowed]))
        for i in range(len(allowed)):
            for j in range(i + 1, len(allowed)):
                clauses.append(z3.Or(z3.Not(Pvar[(v, allowed[i])]), z3.Not(Pvar[(v, allowed[j])])))
    for i, x in enumerate(active):
        for z in active[i + 1 :]:
            clauses.append(z3.Or(z3.Not(Dvar[(z, x)]), z3.Not(Dvar[(x, z)])))
    for z in active:
        for u in fans[z]:
            if (z, u) in forb:
                continue
            npzu = z3.Not(Pvar[(z, u)])
            if u in roots:
                for x in active:
                    if x != z:
                        clauses.append(z3.Or(npzu, z3.Not(Dvar[(z, x)])))
            else:
                clauses.append(z3.Or(npzu, Dvar[(z, u)]))
                for x in active:
                    if x != z and x != u:
                        clauses.append(z3.Or(npzu, z3.Not(Dvar[(u, x)]), Dvar[(z, x)]))
                        clauses.append(z3.Or(npzu, Dvar[(u, x)], z3.Not(Dvar[(z, x)])))
    for v in active:
        for u in fans[v]:
            if (v, u) in forb:
                continue
            npvu = z3.Not(Pvar[(v, u)])
            if u == r1:
                clauses.append(z3.Or(npvu, R1[v]))
            elif u in roots:
                clauses.append(z3.Or(npvu, z3.Not(R1[v])))
            else:
                clauses.append(z3.Or(npvu, z3.Not(R1[u]), R1[v]))
                clauses.append(z3.Or(npvu, R1[u], z3.Not(R1[v])))
    clauses.append(R1[r2])
    s.add(clauses)

    fan_vars: dict[tuple[int, int, int], tuple[Any, dict[int, Any]]] = {}

    def ensure_fv2(v: int, q1: int, q2: int, arc_s: set[int]) -> tuple[Any, dict[int, Any]]:
        key = (v, q1, q2)
        if key in fan_vars:
            return fan_vars[key]
        nc = []
        vPA = z3.Bool(f"PA2_{v}_{q1}_{q2}")
        for w in fans[v]:
            if (v, w) in forb:
                continue
            nc.append(z3.Or(z3.Not(Pvar[(v, w)]), vPA if w in arc_s else z3.Not(vPA)))
        A = {z: z3.Bool(f"FA2_{v}_{q1}_{q2}_{z}") for z in active if z != v}
        for z in active:
            if z == v:
                continue
            az = A[z]
            for w in fans[z]:
                if (z, w) in forb:
                    continue
                npzw = z3.Not(Pvar[(z, w)])
                if w == v:
                    nc.append(z3.Or(npzw, az if z in arc_s else z3.Not(az)))
                elif w in roots:
                    nc.append(z3.Or(npzw, z3.Not(az)))
                else:
                    aw = A[w]
                    nc.append(z3.Or(npzw, z3.Not(az), aw))
                    nc.append(z3.Or(npzw, az, z3.Not(aw)))
        s.add(nc)
        fan_vars[key] = (vPA, A)
        return fan_vars[key]

    edge_clauses: list[tuple[int, int, list[int], list[int]]] = []
    fan_clauses: list[tuple[int, int, int, list[int], list[int]]] = []
    iters = 0
    while True:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "iters": iters,
                "edges": edge_clauses,
                "fans": fan_clauses,
                "time_s": round(time.time() - t0, 3),
            }
        assert r == z3.sat
        m = s.model()
        par: dict[int, int] = {}
        children: list[list[int]] = [[] for _ in range(n)]
        for v in active:
            for u in fans[v]:
                if (v, u) not in forb and z3.is_true(m.evaluate(Pvar[(v, u)], model_completion=True)):
                    par[v] = u
                    children[u].append(v)
                    break
        on_path = set()
        cur = r2
        while cur != r1:
            on_path.add(cur)
            cur = par[cur]
        on_path.add(r1)

        Sx: list[set[int] | None] = [None] * n

        def get_sub(v: int) -> set[int]:
            if Sx[v] is not None:
                return Sx[v]  # type: ignore[return-value]
            st = {v} if v >= 3 else set()
            for c in children[v]:
                st |= get_sub(c)
            Sx[v] = st
            return st

        for v in range(3, n):
            get_sub(v)

        nc = []
        for x in range(3, n):
            if x in on_path:
                continue
            y = par[x]
            wx = W[(x, y)]
            sx = Sx[x]
            assert sx is not None
            if sum((wx[z] for z in sx), Fraction(0)) < 0:
                ins, outs = va.make_min_edge_clause_exact(x, wx, sx, 3, n)
                nc.append(
                    z3.Or(
                        [z3.Not(Pvar[(x, y)]), Dvar[(r2, x)]]
                        + [z3.Not(Dvar[(z, x)]) for z in ins]
                        + [Dvar[(u, x)] for u in outs]
                    )
                )
                edge_clauses.append((x, y, ins, outs))

        if not nc and allow_fans:
            ft_by_key = {(t[0], t[1], t[2]): i for i, t in enumerate(fan_tests)}
            order = [ft_by_key[k] for k in fan_vars if k in ft_by_key] + [
                i for i, t in enumerate(fan_tests) if (t[0], t[1], t[2]) not in fan_vars
            ]
            for idx in order:
                v, q1, q2, arc, _es, _ee = fan_tests[idx]
                if not children[v]:
                    continue
                c_path = [c for c in children[v] if c in on_path][0] if v in on_path else None
                if par[v] in arc or (c_path is not None and c_path in arc):
                    continue
                zs: set[int] = set()
                for w in arc:
                    if w >= 3 and par[w] == v:
                        zs |= get_sub(w)
                if not zs:
                    continue
                c1, c2 = get_fc(idx)
                s1 = sum((c1[z] for z in zs), Fraction(0))
                s2 = sum((c2[z] for z in zs), Fraction(0))
                if s1 > 0 and s2 > 0:
                    vPA, A = ensure_fv2(v, q1, q2, set(arc))
                    ins, outs = va.make_min_fan_sets_exact(c1, c2, 1, zs, v, 3, n)
                    nc.append(z3.Or([vPA, A[r2]] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                    fan_clauses.append((v, q1, q2, ins, outs))
                    if len(nc) >= 3:
                        break
        assert nc, f"SAT in asymptotic 2-piece ({r1},{r2}) CEGAR!"
        s.add(nc)


# ==================== Clean CNF 2-Piece Finite-Z IV Solver ====================

def solve_z3_2piece_iv_cnf(
    cert: vr8.ExactR8Certifier,
    r1: int,
    r2: int,
    hint_edge_clauses: list[tuple[int, int, list[int], list[int]]] | None = None,
    hint_fan_clauses: list[tuple[int, int, int, list[int], list[int]]] | None = None,
    label: str = "2p_iv",
    verbose: bool = True,
) -> dict[str, Any]:
    """
    100% pure-CNF 2-piece (r1, r2)-split mpmath.iv Z3 CEGAR (strictly right-bank allow_global=False!).
    Uses clean PA(v, q1, q2) v FA(v, q1, q2, r2) fan clauses!
    """
    t0 = time.time()
    n = cert.n
    fans = cert.fans
    r3 = ({0, 1, 2} - {r1, r2}).pop()
    active = [r2] + list(range(3, n))
    roots = {r1, r3}
    forb = {(r2, u) for u in fans[r2] if u < 3}

    s = z3.SimpleSolver()
    Pvar = {(v, u): z3.Bool(f"P2_{v}_{u}") for v in active for u in fans[v] if (v, u) not in forb}
    Dvar = {(z, x): z3.Bool(f"D2_{z}_{x}") for x in active for z in active if x != z}
    R1 = {v: z3.Bool(f"R1_{v}") for v in active}

    clauses = []
    for v in active:
        allowed = [u for u in fans[v] if (v, u) not in forb]
        clauses.append(z3.Or([Pvar[(v, u)] for u in allowed]))
        for i in range(len(allowed)):
            for j in range(i + 1, len(allowed)):
                clauses.append(z3.Or(z3.Not(Pvar[(v, allowed[i])]), z3.Not(Pvar[(v, allowed[j])])))
    for i, x in enumerate(active):
        for z in active[i + 1 :]:
            clauses.append(z3.Or(z3.Not(Dvar[(z, x)]), z3.Not(Dvar[(x, z)])))
    for z in active:
        for u in fans[z]:
            if (z, u) in forb:
                continue
            npzu = z3.Not(Pvar[(z, u)])
            if u in roots:
                for x in active:
                    if x != z:
                        clauses.append(z3.Or(npzu, z3.Not(Dvar[(z, x)])))
            else:
                clauses.append(z3.Or(npzu, Dvar[(z, u)]))
                for x in active:
                    if x != z and x != u:
                        clauses.append(z3.Or(npzu, z3.Not(Dvar[(u, x)]), Dvar[(z, x)]))
                        clauses.append(z3.Or(npzu, Dvar[(u, x)], z3.Not(Dvar[(z, x)])))
    for v in active:
        for u in fans[v]:
            if (v, u) in forb:
                continue
            npvu = z3.Not(Pvar[(v, u)])
            if u == r1:
                clauses.append(z3.Or(npvu, R1[v]))
            elif u in roots:
                clauses.append(z3.Or(npvu, z3.Not(R1[v])))
            else:
                clauses.append(z3.Or(npvu, z3.Not(R1[u]), R1[v]))
                clauses.append(z3.Or(npvu, R1[u], z3.Not(R1[v])))
    clauses.append(R1[r2])
    s.add(clauses)

    fan_vars: dict[tuple[int, int, int], tuple[Any, dict[int, Any]]] = {}

    def ensure_fv2(v: int, q1: int, q2: int) -> tuple[Any, dict[int, Any]]:
        key = (v, q1, q2)
        if key in fan_vars:
            return fan_vars[key]
        sp = fans[v]
        d = len(sp)
        arc_s = {sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)}
        nc = []
        vPA = z3.Bool(f"PA2_{v}_{q1}_{q2}")
        for w in sp:
            if (v, w) in forb:
                continue
            nc.append(z3.Or(z3.Not(Pvar[(v, w)]), vPA if w in arc_s else z3.Not(vPA)))
        A = {z: z3.Bool(f"FA2_{v}_{q1}_{q2}_{z}") for z in active if z != v}
        for z in active:
            if z == v:
                continue
            az = A[z]
            for w in fans[z]:
                if (z, w) in forb:
                    continue
                npzw = z3.Not(Pvar[(z, w)])
                if w == v:
                    nc.append(z3.Or(npzw, az if z in arc_s else z3.Not(az)))
                elif w in roots:
                    nc.append(z3.Or(npzw, z3.Not(az)))
                else:
                    aw = A[w]
                    nc.append(z3.Or(npzw, z3.Not(az), aw))
                    nc.append(z3.Or(npzw, az, z3.Not(aw)))
        s.add(nc)
        fan_vars[key] = (vPA, A)
        return fan_vars[key]

    cert_edges: list[tuple[int, int, list[int], list[int]]] = []
    cert_fans: list[tuple[int, int, int, list[int], list[int]]] = []
    worst_ratio = 0.0

    # Zero-trust verification of untrusted hint clauses in outward-rounded mpmath.iv (allow_global=False!)
    if hint_edge_clauses:
        hc = []
        for hx, hy, hins, houts in hint_edge_clauses:
            if (hx, hy) not in Pvar or hx < 3:
                continue
            ins_s = {int(z) for z in hins if int(z) != hx and int(z) >= 3}
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= 3 and int(u) not in ins_s}
            ok, diag = cert.certify_edge_clause(hx, hy, ins_s, outs_s, allow_global=False)
            if ok:
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                hc.append(
                    z3.Or(
                        [z3.Not(Pvar[(hx, hy)]), Dvar[(r2, hx)]]
                        + [z3.Not(Dvar[(z, hx)]) for z in ins_s]
                        + [Dvar[(u, hx)] for u in outs_s]
                    )
                )
                cert_edges.append((hx, hy, sorted(ins_s), sorted(outs_s)))
        if hc:
            s.add(hc)

    if hint_fan_clauses:
        hc = []
        for hv, hq1, hq2, hins, houts in hint_fan_clauses:
            ins_s = {int(z) for z in hins if int(z) != hv and int(z) >= 3}
            outs_s = {int(u) for u in houts if int(u) != hv and int(u) >= 3 and int(u) not in ins_s}
            ok, diag = cert.certify_fan_clause(hv, hq1, hq2, ins_s, outs_s, allow_global=False)
            if ok:
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                vPA, A = ensure_fv2(hv, hq1, hq2)
                hc.append(z3.Or([vPA, A[r2]] + [z3.Not(A[z]) for z in ins_s] + [A[u] for u in outs_s]))
                cert_fans.append((hv, hq1, hq2, sorted(ins_s), sorted(outs_s)))
        if hc:
            s.add(hc)

    if verbose and (hint_edge_clauses or hint_fan_clauses):
        print(
            f"    [{label}] verified iv hints (allow_global=False): "
            f"edge={len(cert_edges)}/{len(hint_edge_clauses or [])}, "
            f"fan={len(cert_fans)}/{len(hint_fan_clauses or [])}, wr={worst_ratio:.4f} ({time.time()-t0:.1f}s)",
            flush=True,
        )

    iters = 0
    while True:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "iters": iters,
                "edges": cert_edges,
                "fans": cert_fans,
                "worst_err_over_sig": worst_ratio,
                "time_s": round(time.time() - t0, 3),
            }
        assert r == z3.sat
        m = s.model()
        par: dict[int, int] = {}
        children: list[list[int]] = [[] for _ in range(n)]
        for v in active:
            for u in fans[v]:
                if (v, u) not in forb and z3.is_true(m.evaluate(Pvar[(v, u)], model_completion=True)):
                    par[v] = u
                    children[u].append(v)
                    break
        on_path = set()
        cur = r2
        while cur != r1:
            on_path.add(cur)
            cur = par[cur]
        on_path.add(r1)

        Sx: list[set[int] | None] = [None] * n

        def get_sub(v: int) -> set[int]:
            if Sx[v] is not None:
                return Sx[v]  # type: ignore[return-value]
            st = {v} if v >= 3 else set()
            for c in children[v]:
                st |= get_sub(c)
            Sx[v] = st
            return st

        for v in range(3, n):
            get_sub(v)

        nc = []
        x_ord = sorted((x for x in range(3, n) if x not in on_path and len(get_sub(x)) >= 2), key=lambda x: (len(get_sub(x)), -x))
        for x in x_ord:
            y = par[x]
            rc = cert.find_certified_edge_clause(x, y, get_sub(x), allow_global=False)
            if rc is not None:
                ins, outs, diag = rc
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                nc.append(
                    z3.Or(
                        [z3.Not(Pvar[(x, y)]), Dvar[(r2, x)]]
                        + [z3.Not(Dvar[(z, x)]) for z in ins]
                        + [Dvar[(u, x)] for u in outs]
                    )
                )
                cert_edges.append((x, y, ins, outs))
                if len(nc) >= 24:
                    break

        if not nc:
            for v in range(3, n):
                if not children[v]:
                    continue
                sp = fans[v]
                d = len(sp)
                c_path = [c for c in children[v] if c in on_path][0] if v in on_path else None
                forb_sp = {par[v]} | ({c_path} if c_path is not None else set())
                forb_idx = {i for i, u in enumerate(sp) if u in forb_sp}
                for q1 in range(d):
                    for q2 in range(d):
                        if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d:
                            continue
                        arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                        if any(i in forb_idx for i in arc_idx):
                            continue
                        S_A = set()
                        for i in arc_idx:
                            u = sp[i]
                            if u >= 3 and par[u] == v:
                                S_A |= get_sub(u)
                        if not S_A or not cert.fast_fan_screen(v, q1, q2, S_A):
                            continue
                        rc = cert.find_certified_fan_clause(v, q1, q2, S_A, allow_global=False)
                        if rc is not None:
                            ins, outs, diag = rc
                            worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                            vPA, A = ensure_fv2(v, q1, q2)
                            nc.append(z3.Or([vPA, A[r2]] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                            cert_fans.append((v, q1, q2, ins, outs))
                            break
                    if nc:
                        break
                if len(nc) >= 2:
                    break

        assert nc, f"SAT_UNCERTIFIED in 2-piece IV CEGAR [{label}]!"
        s.add(nc)


# ==================== Flagship 1: 196v / 388f Super-Dome ====================

def build_tet196_superdome() -> dict[str, Any]:
    print("\n======================================================================")
    print("  FLAGSHIP 1: 196v / 388f Sub-200v Super-Dome (51v Cap, 65-dps iv)")
    print("======================================================================", flush=True)
    t0 = time.time()
    d_poly = json.loads((CHAMPIONS_DIR / "polyhedron_196v_ns7_r12_sub200_zm2360_certified.json").read_text(encoding="utf-8"))
    d_cap = json.loads((CHAMPIONS_DIR / "cap_51v_ns7_r12_sub200_zm2360_certified.json").read_text(encoding="utf-8"))

    Q0 = [tuple(vr12.parse_frac(c) for c in q) for q in d_cap["Q3_exact"]]
    F0 = [tuple(int(i) for i in f) for f in d_cap["faces"]]
    use_dps = int(d_poly.get("required_dps", 65))
    cert = vr12.ExactR8Certifier(Q0, F0, n_rim=3, dps=use_dps)
    n = cert.n
    fans = cert.fans

    ivc = d_poly["iv_certificate"]
    edges = ivc["edges"]
    ext_edges = ivc["ext_edges"]
    assert len(ivc.get("fans", [])) == 0 and len(ivc.get("subtree_edges", [])) == 0

    cnf = lc.CNFBuilder()
    add_1piece_structural_cnf(cnf, fans, n, 3)

    P_exists = {(z, w) for z in range(3, n) for w in fans[z]}
    for idx, (x, y, ins, outs) in enumerate(edges):
        lits = [-cnf.var(("P", x, y))]
        lits += [-cnf.var(("D", z, x)) for z in ins]
        lits += [cnf.var(("D", u, x)) for u in outs]
        cnf.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})

    for idx, (x, y, ins, outs, pe, fT, fLp) in enumerate(ext_edges):
        lits = [-cnf.var(("P", x, y))]
        lits += [-cnf.var(("D", z, x)) for z in ins]
        lits += [cnf.var(("D", u, x)) for u in outs]
        for u, v in pe:
            if (u, v) in P_exists:
                lits.append(cnf.var(("P", u, v)))
            if (v, u) in P_exists:
                lits.append(cnf.var(("P", v, u)))
        cnf.add_clause(
            lits,
            "ovl_ext_edge",
            {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs, "pe": pe, "fT": fT, "fLp": fLp},
        )

    proof = lc.multipass_trim_cnf(cnf, max_passes=5, try_configs=True, label="tet196")

    # Zero-trust re-verification of EVERY kept edge & ext_edge clause in 65-dps mpmath.iv!
    used_edges = []
    used_ext_edges = []
    worst_ratio = 0.0
    for k, meta in zip(proof["orig_kinds"], proof["orig_meta"]):
        if k == "ovl_edge":
            ok, diag = cert.certify_edge_clause(meta["x"], meta["y"], set(meta["ins"]), set(meta["outs"]), allow_global=True)
            assert ok, f"Kept edge clause failed iv check: {meta}"
            worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
            used_edges.append([meta["x"], meta["y"], meta["ins"], meta["outs"]])
        elif k == "ovl_ext_edge":
            pe_t = [(int(u), int(v)) for u, v in meta["pe"]]
            ok, diag = cert.certify_ext_edge_clause(
                meta["x"], meta["y"], set(meta["ins"]), set(meta["outs"]), pe_t, int(meta["fT"]), int(meta["fLp"]), allow_global=True
            )
            assert ok, f"Kept ext_edge clause failed iv check: {meta}"
            worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
            used_ext_edges.append([meta["x"], meta["y"], meta["ins"], meta["outs"], meta["pe"], meta["fT"], meta["fLp"]])

    print(
        f"  [tet196] Re-verified ALL {len(used_edges)} kept edges + {len(used_ext_edges)} kept ext_edges in {use_dps}-dps iv "
        f"(worst err/sig={worst_ratio:.4f}, total {time.time()-t0:.1f}s)!",
        flush=True,
    )

    out_obj = {
        "flagship": "tet196_superdome",
        "source": "polyhedron_196v_ns7_r12_sub200_zm2360_certified.json",
        "cap_V": n,
        "cap_F": len(F0),
        "n_rim": 3,
        "cert_dps": use_dps,
        "worst_err_over_sig_kept": worst_ratio,
        "input_edge_clauses": len(edges),
        "input_ext_edge_clauses": len(ext_edges),
        "used_edges": used_edges,
        "used_ext_edges": used_ext_edges,
        "proof": proof,
    }
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_p = OUT_DIR / "tet196_superdome_lrat.json"
    out_p.write_text(json.dumps(out_obj), encoding="utf-8")
    print(f"  Saved {out_p} ({out_p.stat().st_size:,} bytes)", flush=True)
    return out_obj


# ==================== Flagship 2: 104v / 204f Zero-Deg-3 RegTet ====================

def build_tet104() -> dict[str, Any]:
    print("\n======================================================================")
    print("  FLAGSHIP 2: 104v / 204f Zero-Deg-3 RegTet (28v Cap, Finite-Z & Asymp)")
    print("======================================================================", flush=True)
    t0 = time.time()
    d = json.loads((CHAMPIONS_DIR / "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json").read_text(encoding="utf-8"))

    # --- 2A. Exact Asymptotic (s -> 0+) Mode A + Mode B ---
    tet_v = [tuple(va.parse_frac(c) for c in pt) for pt in d["tet_vertices_exact"]]
    va_, vb_, vc_ = d["tet_faces"][0]
    n0 = va.cross3(va.sub3(tet_v[vb_], tet_v[va_]), va.sub3(tet_v[vc_], tet_v[va_]))
    bary = [tuple(va.parse_frac(c) for c in bc) for bc in d["cap_barycentric_exact"]]
    Z_cap = [va.parse_frac(z) for z in d["cap_Z_exact"]]
    F_cap = [tuple(int(i) for i in f) for f in d["cap_faces"]]
    P3 = [
        va.add3(va.add3(va.scale3(l0, tet_v[va_]), va.scale3(l1, tet_v[vb_])), va.scale3(l2, tet_v[vc_]))
        for l0, l1, l2 in bary
    ]
    pl = va._check_planar_3d_cap_exact(P3, Z_cap, n0, F_cap, n_rim=3)
    fans = pl["fans"]
    n = len(P3)

    asymp_res = mine_asymptotic_1piece_clauses(P3, pl["kappas"], fans, n_rim=3, allow_fans=True, n0=n0, use_eager=True)
    print(
        f"  [tet104_asymp] Z3 Mode B UNSAT in {asymp_res['iters']} iters: "
        f"edges={len(asymp_res['edges'])}, fans={len(asymp_res['fans'])} ({asymp_res['time_s']}s)",
        flush=True,
    )

    cnf_a = lc.CNFBuilder()
    add_1piece_structural_cnf(cnf_a, fans, n, 3)
    added_fa: set[tuple[int, int, int]] = set()
    for idx, (x, y, ins, outs) in enumerate(asymp_res["edges"]):
        lits = [-cnf_a.var(("P", x, y))] + [-cnf_a.var(("D", z, x)) for z in ins] + [cnf_a.var(("D", u, x)) for u in outs]
        cnf_a.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})
    for idx, (v, q1, q2, ins, outs) in enumerate(asymp_res["fans"]):
        if (v, q1, q2) not in added_fa:
            add_fan_structural_cnf(cnf_a, fans, n, 3, v, q1, q2)
            added_fa.add((v, q1, q2))
        lits = [cnf_a.var(("PA", v, q1, q2))] + [-cnf_a.var(("FA", v, q1, q2, z)) for z in ins] + [cnf_a.var(("FA", v, q1, q2, u)) for u in outs]
        cnf_a.add_clause(lits, "ovl_fan", {"idx": idx, "v": v, "q1": q1, "q2": q2, "ins": ins, "outs": outs})

    proof_a = lc.multipass_trim_cnf(cnf_a, max_passes=5, try_configs=True, label="tet104_asymp")
    used_edges_a = [[m["x"], m["y"], m["ins"], m["outs"]] for k, m in zip(proof_a["orig_kinds"], proof_a["orig_meta"]) if k == "ovl_edge"]
    used_fans_a = [[m["v"], m["q1"], m["q2"], m["ins"], m["outs"]] for k, m in zip(proof_a["orig_kinds"], proof_a["orig_meta"]) if k == "ovl_fan"]

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_a = {
        "flagship": "tet104_asymptotic",
        "source": "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json",
        "cap_V": n,
        "cap_F": len(F_cap),
        "n_rim": 3,
        "mode": "Mode A + Mode B (exact Fraction 3D planar)",
        "used_edges": used_edges_a,
        "used_fans": used_fans_a,
        "proof": proof_a,
    }
    p_a = OUT_DIR / "tet104_asymptotic_lrat.json"
    p_a.write_text(json.dumps(out_a), encoding="utf-8")
    print(f"  Saved {p_a} ({p_a.stat().st_size:,} bytes)", flush=True)

    # --- 2B. Exact Finite-Z 80-dps mpmath.iv ---
    pts3 = [tuple(va.parse_frac(c) for c in pt) for pt in d["pts3_exact"]]
    faces3 = [tuple(int(i) for i in f) for f in d["faces"]]
    Q0, F0 = vr12.verify_tet_4cap_congruence_exact(pts3, faces3)
    use_dps = int(d["required_dps"])
    cert = vr8.ExactR8Certifier(Q0, F0, n_rim=3, dps=use_dps)

    # Warm-start with the exact asymptotic clauses (ZERO trust: every hint is strictly verified in 80-dps iv!)
    res_iv = vr8.solve_z3_1piece_iv(
        cert,
        allow_fans=True,
        max_iters=2000,
        verbose=True,
        label="tet104_fz",
        hint_edge_clauses=[(x, y, ins, outs) for x, y, ins, outs in used_edges_a],
        hint_fan_clauses=[(v, q1, q2, ins, outs) for v, q1, q2, ins, outs in used_fans_a],
    )
    assert res_iv["status"] == "UNSAT" and res_iv["worst_err_over_sig"] < 1.0

    cnf_f = lc.CNFBuilder()
    add_1piece_structural_cnf(cnf_f, cert.fans, n, 3)
    added_ff: set[tuple[int, int, int]] = set()
    for idx, (x, y, ins, outs) in enumerate(res_iv["certified_edge_clauses"]):
        lits = [-cnf_f.var(("P", x, y))] + [-cnf_f.var(("D", z, x)) for z in ins] + [cnf_f.var(("D", u, x)) for u in outs]
        cnf_f.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})
    for idx, (v, q1, q2, ins, outs) in enumerate(res_iv["certified_fan_clauses"]):
        if (v, q1, q2) not in added_ff:
            add_fan_structural_cnf(cnf_f, cert.fans, n, 3, v, q1, q2)
            added_ff.add((v, q1, q2))
        lits = [cnf_f.var(("PA", v, q1, q2))] + [-cnf_f.var(("FA", v, q1, q2, z)) for z in ins] + [cnf_f.var(("FA", v, q1, q2, u)) for u in outs]
        cnf_f.add_clause(lits, "ovl_fan", {"idx": idx, "v": v, "q1": q1, "q2": q2, "ins": ins, "outs": outs})

    proof_f = lc.multipass_trim_cnf(cnf_f, max_passes=5, try_configs=True, label="tet104_finitez")

    # Re-verify EVERY kept edge & fan clause in 80-dps mpmath.iv
    used_edges_f = []
    used_fans_f = []
    wr_f = 0.0
    for k, m in zip(proof_f["orig_kinds"], proof_f["orig_meta"]):
        if k == "ovl_edge":
            ok, diag = cert.certify_edge_clause(m["x"], m["y"], set(m["ins"]), set(m["outs"]), allow_global=True)
            assert ok
            wr_f = max(wr_f, diag.get("ratio", 0.0))
            used_edges_f.append([m["x"], m["y"], m["ins"], m["outs"]])
        elif k == "ovl_fan":
            ok, diag = cert.certify_fan_clause(m["v"], m["q1"], m["q2"], set(m["ins"]), set(m["outs"]), allow_global=True)
            assert ok
            wr_f = max(wr_f, diag.get("ratio", 0.0))
            used_fans_f.append([m["v"], m["q1"], m["q2"], m["ins"], m["outs"]])

    out_f = {
        "flagship": "tet104_finitez",
        "source": "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json",
        "cap_V": n,
        "cap_F": len(F0),
        "n_rim": 3,
        "cert_dps": use_dps,
        "worst_err_over_sig_kept": wr_f,
        "used_edges": used_edges_f,
        "used_fans": used_fans_f,
        "proof": proof_f,
    }
    p_f = OUT_DIR / "tet104_finitez_lrat.json"
    p_f.write_text(json.dumps(out_f), encoding="utf-8")
    print(f"  Saved {p_f} ({p_f.stat().st_size:,} bytes, wr={wr_f:.4f}, total {time.time()-t0:.1f}s)", flush=True)
    return {"asymptotic": out_a, "finitez": out_f}


# ==================== Flagship 3: 87v / 170f Zero-Deg-3 2-Cap Lens ====================

def _pack_1p_case(fans_c: list[list[int]], n_c: int, edges_c, fans_cl_c, label: str):
    cnf = lc.CNFBuilder()
    add_1piece_structural_cnf(cnf, fans_c, n_c, 3)
    added_f: set[tuple[int, int, int]] = set()
    for idx, (x, y, ins, outs) in enumerate(edges_c):
        lits = [-cnf.var(("P", x, y))] + [-cnf.var(("D", z, x)) for z in ins] + [cnf.var(("D", u, x)) for u in outs]
        cnf.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})
    for idx, (v, q1, q2, ins, outs) in enumerate(fans_cl_c):
        if (v, q1, q2) not in added_f:
            add_fan_structural_cnf(cnf, fans_c, n_c, 3, v, q1, q2)
            added_f.add((v, q1, q2))
        lits = [cnf.var(("PA", v, q1, q2))] + [-cnf.var(("FA", v, q1, q2, z)) for z in ins] + [cnf.var(("FA", v, q1, q2, u)) for u in outs]
        cnf.add_clause(lits, "ovl_fan", {"idx": idx, "v": v, "q1": q1, "q2": q2, "ins": ins, "outs": outs})
    pr = lc.multipass_trim_cnf(cnf, max_passes=4, try_configs=True, label=label)
    ue = [[m["x"], m["y"], m["ins"], m["outs"]] for k, m in zip(pr["orig_kinds"], pr["orig_meta"]) if k == "ovl_edge"]
    uf = [[m["v"], m["q1"], m["q2"], m["ins"], m["outs"]] for k, m in zip(pr["orig_kinds"], pr["orig_meta"]) if k == "ovl_fan"]
    return pr, ue, uf


def _pack_2p_case(fans_c: list[list[int]], n_c: int, r1: int, r2: int, edges_c, fans_cl_c, label: str):
    cnf = lc.CNFBuilder()
    active, roots, forb = add_2piece_structural_cnf(cnf, fans_c, n_c, r1, r2)
    added_f: set[tuple[int, int, int]] = set()
    for idx, (x, y, ins, outs) in enumerate(edges_c):
        lits = [-cnf.var(("P", x, y)), cnf.var(("D", r2, x))] + [-cnf.var(("D", z, x)) for z in ins] + [cnf.var(("D", u, x)) for u in outs]
        cnf.add_clause(lits, "ovl_edge2", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})
    for idx, (v, q1, q2, ins, outs) in enumerate(fans_cl_c):
        if (v, q1, q2) not in added_f:
            add_fan_structural_cnf(cnf, fans_c, n_c, 3, v, q1, q2, active_verts=active, roots_set=roots, forbid_edges=forb)
            added_f.add((v, q1, q2))
        lits = [cnf.var(("PA", v, q1, q2)), cnf.var(("FA", v, q1, q2, r2))] + [-cnf.var(("FA", v, q1, q2, z)) for z in ins] + [cnf.var(("FA", v, q1, q2, u)) for u in outs]
        cnf.add_clause(lits, "ovl_fan2", {"idx": idx, "v": v, "q1": q1, "q2": q2, "ins": ins, "outs": outs})
    pr = lc.multipass_trim_cnf(cnf, max_passes=4, try_configs=True, label=label)
    ue = [[m["x"], m["y"], m["ins"], m["outs"]] for k, m in zip(pr["orig_kinds"], pr["orig_meta"]) if k == "ovl_edge2"]
    uf = [[m["v"], m["q1"], m["q2"], m["ins"], m["outs"]] for k, m in zip(pr["orig_kinds"], pr["orig_meta"]) if k == "ovl_fan2"]
    return pr, ue, uf


def _worker_lens87_case(args):
    """Run one of the 5 Dual-Tree cases of 87v (both asymptotic and 80-dps finite-Z) in an isolated process."""
    cname, kind, r1, r2 = args
    d = json.loads((CHAMPIONS_DIR / "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json").read_text(encoding="utf-8"))
    cap_dict = d["top_cap"] if kind == "top" else d["bot_cap"]
    s_val = va.parse_frac(d["s_top"] if kind == "top" else d["s_bot"])
    P_c = [(va.parse_frac(x), va.parse_frac(y)) for x, y in cap_dict["P"]]
    Z_c = [va.parse_frac(z) for z in cap_dict["Z"]]
    F_c = [tuple(int(i) for i in f) for f in cap_dict["faces"]]
    chk_c = va.check_cap_exact(va.load_cap_dict(cap_dict))
    Q_c = [(p[0], p[1], s_val * z) for p, z in zip(P_c, Z_c)]
    use_dps = int(d["required_dps"])
    cert_c = vr8.ExactR8Certifier(Q_c, F_c, n_rim=3, dps=use_dps)

    if r1 is None:
        ar = mine_asymptotic_1piece_clauses(P_c, chk_c["kappas"], chk_c["fans"], n_rim=3, allow_fans=True, use_eager=True)
        pr_a, ue_a, uf_a = _pack_1p_case(chk_c["fans"], len(P_c), ar["edges"], ar["fans"], f"lens87_a_{cname}")
        asymp_entry = {"used_edges": ue_a, "used_fans": uf_a, "proof": pr_a}

        fr = vr8.solve_z3_1piece_iv(
            cert_c,
            allow_fans=True,
            max_iters=2000,
            verbose=True,
            label=f"lens87_fz_{cname}",
            hint_edge_clauses=[(x, y, ins, outs) for x, y, ins, outs in ue_a],
            hint_fan_clauses=[(v, q1, q2, ins, outs) for v, q1, q2, ins, outs in uf_a],
        )
        assert fr["status"] == "UNSAT" and fr["worst_err_over_sig"] < 1.0
        pr_f, ue_f, uf_f = _pack_1p_case(cert_c.fans, cert_c.n, fr["certified_edge_clauses"], fr["certified_fan_clauses"], f"lens87_fz_{cname}")
        wr = 0.0
        for x, y, ins, outs in ue_f:
            ok, dg = cert_c.certify_edge_clause(x, y, set(ins), set(outs), allow_global=True)
            assert ok
            wr = max(wr, dg.get("ratio", 0.0))
        for v, q1, q2, ins, outs in uf_f:
            ok, dg = cert_c.certify_fan_clause(v, q1, q2, set(ins), set(outs), allow_global=True)
            assert ok
            wr = max(wr, dg.get("ratio", 0.0))
        fz_entry = {"worst_err_over_sig_kept": wr, "used_edges": ue_f, "used_fans": uf_f, "proof": pr_f}
    else:
        ar = mine_asymptotic_2piece_clauses(P_c, chk_c["kappas"], chk_c["fans"], r1, r2, allow_fans=True)
        pr_a, ue_a, uf_a = _pack_2p_case(chk_c["fans"], len(P_c), r1, r2, ar["edges"], ar["fans"], f"lens87_a_{cname}")
        asymp_entry = {"r1": r1, "r2": r2, "used_edges": ue_a, "used_fans": uf_a, "proof": pr_a}

        fr = solve_z3_2piece_iv_cnf(
            cert_c,
            r1,
            r2,
            hint_edge_clauses=[(x, y, ins, outs) for x, y, ins, outs in ue_a],
            hint_fan_clauses=[(v, q1, q2, ins, outs) for v, q1, q2, ins, outs in uf_a],
            label=f"lens87_fz_{cname}",
            verbose=True,
        )
        assert fr["status"] == "UNSAT" and fr["worst_err_over_sig"] < 1.0
        pr_f, ue_f, uf_f = _pack_2p_case(cert_c.fans, cert_c.n, r1, r2, fr["edges"], fr["fans"], f"lens87_fz_{cname}")
        wr = 0.0
        for x, y, ins, outs in ue_f:
            ok, dg = cert_c.certify_edge_clause(x, y, set(ins), set(outs), allow_global=False)
            assert ok
            wr = max(wr, dg.get("ratio", 0.0))
        for v, q1, q2, ins, outs in uf_f:
            ok, dg = cert_c.certify_fan_clause(v, q1, q2, set(ins), set(outs), allow_global=False)
            assert ok
            wr = max(wr, dg.get("ratio", 0.0))
        fz_entry = {"r1": r1, "r2": r2, "worst_err_over_sig_kept": wr, "used_edges": ue_f, "used_fans": uf_f, "proof": pr_f}
    return cname, asymp_entry, fz_entry


def build_lens87() -> dict[str, Any]:
    print("\n======================================================================")
    print("  FLAGSHIP 3: 87v / 170f Zero-Deg-3 2-Cap Lens (ALL 5 Dual-Tree Cases)")
    print("======================================================================", flush=True)
    t0 = time.time()
    d = json.loads((CHAMPIONS_DIR / "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json").read_text(encoding="utf-8"))
    use_dps = int(d["required_dps"])
    tasks = [
        ("C+_1p", "top", None, None),
        ("C-_1p", "bot", None, None),
        ("C-_AB", "bot", 0, 1),
        ("C-_BC", "bot", 1, 2),
        ("C-_CA", "bot", 2, 0),
    ]
    asymp_cases: dict[str, Any] = {}
    finitez_cases: dict[str, Any] = {}
    with ProcessPoolExecutor(max_workers=5) as pool:
        for cname, a_ent, f_ent in pool.map(_worker_lens87_case, tasks):
            asymp_cases[cname] = a_ent
            finitez_cases[cname] = f_ent

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_f = {
        "flagship": "lens87_finitez_5cases",
        "source": "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json",
        "V": 87,
        "F": 170,
        "top_V": len(d["top_cap"]["P"]),
        "bot_V": len(d["bot_cap"]["P"]),
        "cert_dps": use_dps,
        "cases": finitez_cases,
    }
    p_f = OUT_DIR / "lens87_finitez_5cases_lrat.json"
    p_f.write_text(json.dumps(out_f), encoding="utf-8")
    print(f"  Saved {p_f} ({p_f.stat().st_size:,} bytes)", flush=True)

    out_a = {
        "flagship": "lens87_asymptotic_5cases",
        "source": "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json",
        "V": 87,
        "F": 170,
        "top_V": len(d["top_cap"]["P"]),
        "bot_V": len(d["bot_cap"]["P"]),
        "mode": "Mode A + Mode B (exact Fraction)",
        "cases": asymp_cases,
    }
    p_a = OUT_DIR / "lens87_asymptotic_5cases_lrat.json"
    p_a.write_text(json.dumps(out_a), encoding="utf-8")
    print(f"  Saved {p_a} ({p_a.stat().st_size:,} bytes, total {time.time()-t0:.1f}s)", flush=True)
    return {"finitez": out_f, "asymptotic": out_a}


# ==================== Flagship 4: 57v 6-Rim Ultra-Spread Cap + Closed 58v ====================

def compute_closed_pyramid_exact(
    P: list[tuple[Fraction, Fraction]],
    Z: list[Fraction],
    faces: list[tuple[int, int, int]],
    n_rim: int,
) -> dict[str, Any]:
    """
    Construct an explicit rational bottom apex `q_bot = (xb, yb, zb)` and interior point `q0`
    turning an open strictly concave cap (P, Z, faces) into a strictly convex closed 3D
    polyhedron S (V + 1 vertices, F + n_rim faces), verifying ALL (F + n_rim)*(V - 2)
    exact LCM-integer strict 3D half-space inequalities < 0 AND q0 strictly inside every face!
    """
    n = len(P)
    # Centroid of rim vertices for (xb, yb)
    xb = sum((P[i][0] for i in range(n_rim)), Fraction(0)) / n_rim
    yb = sum((P[i][1] for i in range(n_rim)), Fraction(0)) / n_rim

    # Snap (xb, yb) to a clean simple rational strictly inside the 2D rim polygon
    def in_rim_2d(qx: Fraction, qy: Fraction) -> bool:
        for i in range(n_rim):
            j = (i + 1) % n_rim
            if va.det2(va.sub2(P[j], P[i]), (qx - P[i][0], qy - P[i][1])) <= 0:
                return False
        return True

    if in_rim_2d(Fraction(0), Fraction(0)):
        xb, yb = Fraction(0), Fraction(0)
    else:
        assert in_rim_2d(xb, yb)

    # Side faces oriented outward (downward): (i+1, i, n) for i = 0 .. n_rim-1
    side_faces = [((i + 1) % n_rim, i, n) for i in range(n_rim)]
    faces3 = list(faces) + side_faces

    # Find smallest simple integer z_bot = -H such that ALL 3D half-spaces are strictly < 0!
    z_min_cap = min(Z)
    q_bot = None
    pts3 = None
    for exp in range(1, 30):
        H = Fraction(1 << exp)
        zb = z_min_cap - H
        cand_pts = [(P[i][0], P[i][1], Z[i]) for i in range(n)] + [(xb, yb, zb)]
        try:
            hs = va.check_exact_3d_halfspaces_lcm(cand_pts, faces3)
            q_bot = (xb, yb, zb)
            pts3 = cand_pts
            hs_checks = hs
            break
        except AssertionError:
            continue
    assert q_bot is not None and pts3 is not None, "Failed to find strictly convex bottom apex q_bot!"

    # Find an explicit simple rational interior point q0 strictly inside ALL F + n_rim half-spaces!
    # Try centroid of vertices first, then midpoint between cap centroid and q_bot
    cands_q0 = [
        (xb, yb, (z_min_cap + q_bot[2]) / 2),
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
    assert q0 is not None, "Failed to find rational interior point q0!"

    # Check if rim is flat (all rim Z equal -> IsCap S e_3 c holds literally!)
    rim_Z = [Z[i] for i in range(n_rim)]
    is_flat_rim = len(set(rim_Z)) == 1
    cap_plane_c = rim_Z[0] if is_flat_rim else None

    # Verify closed manifold (V - E + F = 2)
    m3 = vr8.verify_closed_3d_exact(pts3, faces3)
    assert m3["halfspace_checks"] == len(faces3) * (len(pts3) - 3)

    return {
        "V": len(pts3),
        "E": m3["E"],
        "F": len(faces3),
        "n_rim": n_rim,
        "halfspace_checks": hs_checks,
        "min_deg": m3["min_deg"],
        "q_bot_exact": [str(c) for c in q_bot],
        "q0_exact": [str(c) for c in q0],
        "is_flat_rim": is_flat_rim,
        "is_cap_e3_c_valid": is_flat_rim,
        "cap_plane_n": [0, 0, 1] if is_flat_rim else None,
        "cap_plane_c": str(cap_plane_c) if cap_plane_c is not None else None,
        "rim_Z_exact": [str(z) for z in rim_Z],
        "pts3_exact": [[str(c) for c in pt] for pt in pts3],
        "faces": [list(f) for f in faces3],
    }


def build_cap57_spread() -> dict[str, Any]:
    print("\n======================================================================")
    print("  FLAGSHIP 4: 57v 6-Rim Ultra-Spread Cap (Mode A + Closed 58v)")
    print("======================================================================", flush=True)
    t0 = time.time()
    d = json.loads((CHAMPIONS_DIR / "cap_57v_6rim_s8_ultra_spread.json").read_text(encoding="utf-8"))
    cap = va.load_cap_dict(d)
    chk = va.check_cap_exact(cap)
    P, Z, faces, n_rim = cap["P"], cap["Z"], cap["faces"], cap["n_rim"]
    fans = chk["fans"]
    n = len(P)

    res = mine_asymptotic_1piece_clauses(P, chk["kappas"], fans, n_rim=n_rim, allow_fans=False, use_eager=True)
    print(
        f"  [cap57_spread] Pure Mode A UNSAT in {res['iters']} iters: "
        f"edges={len(res['edges'])}, fans=0 ({res['time_s']}s)",
        flush=True,
    )

    cnf = lc.CNFBuilder()
    add_1piece_structural_cnf(cnf, fans, n, n_rim)
    for idx, (x, y, ins, outs) in enumerate(res["edges"]):
        lits = [-cnf.var(("P", x, y))] + [-cnf.var(("D", z, x)) for z in ins] + [cnf.var(("D", u, x)) for u in outs]
        cnf.add_clause(lits, "ovl_edge", {"idx": idx, "x": x, "y": y, "ins": ins, "outs": outs})

    proof = lc.multipass_trim_cnf(cnf, max_passes=5, try_configs=True, label="cap57_spread")

    # Independent exact-Fraction re-check of EVERY kept edgeScore clause!
    W = res["W"]
    used_edges = []
    for k, m in zip(proof["orig_kinds"], proof["orig_meta"]):
        if k == "ovl_edge":
            x, y, ins, outs = m["x"], m["y"], m["ins"], m["outs"]
            wx = W[(x, y)]
            ins_s, outs_s = set(ins), set(outs)
            # Upper bound on sum_{z in S_x} W[(x,y)][z] over all S_x with ins <= S_x and outs disjoint S_x:
            ub = sum((wx[z] for z in ins_s), Fraction(0)) + sum(
                (wx[u] for u in range(n_rim, n) if u != x and u not in ins_s and u not in outs_s and wx[u] > 0),
                Fraction(0),
            )
            assert ub < 0, f"Kept edgeScore clause failed exact Fraction check: {m}, ub={ub}"
            used_edges.append([x, y, ins, outs])

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_lrat = {
        "flagship": "cap57_spread",
        "source": "cap_57v_6rim_s8_ultra_spread.json",
        "cap_V": n,
        "cap_F": len(faces),
        "n_rim": n_rim,
        "mode": "Pure Mode A (exact Fraction edgeScore)",
        "used_edges": used_edges,
        "proof": proof,
    }
    p_lrat = OUT_DIR / "cap57_spread_lrat.json"
    p_lrat.write_text(json.dumps(out_lrat), encoding="utf-8")
    print(f"  Saved {p_lrat} ({p_lrat.stat().st_size:,} bytes)", flush=True)

    # Compute explicit closed 58v polyhedron for cap_57v_6rim_s8_ultra_spread.json
    closed_ultra = compute_closed_pyramid_exact(P, Z, faces, n_rim)
    print(
        f"  [cap57_closed] ultra_spread 58v closed polyhedron: V={closed_ultra['V']}, F={closed_ultra['F']}, "
        f"hs={closed_ultra['halfspace_checks']:,} PASSED! q_bot={closed_ultra['q_bot_exact']}, "
        f"is_flat_rim={closed_ultra['is_flat_rim']} (NOTE: rim Z alternates 0 and {closed_ultra['rim_Z_exact'][0]})",
        flush=True,
    )

    # Also build closed 58v companions for the flat-rim 57v spread champions (where IsCap S e_3 0 holds literally!)
    companions = {}
    for cname, fn in [
        ("equil_3rim_spread_101", "cap_57v_3rim_s8_equil_spread.json"),
        ("flatrim_6rim_spread_181", "cap_57v_6rim_s8_flatrim.json"),
    ]:
        dc = json.loads((CHAMPIONS_DIR / fn).read_text(encoding="utf-8"))
        cc = va.load_cap_dict(dc)
        va.check_cap_exact(cc)
        cl = compute_closed_pyramid_exact(cc["P"], cc["Z"], cc["faces"], cc["n_rim"])
        assert cl["is_cap_e3_c_valid"], f"Expected flat rim for {fn}"
        companions[cname] = {"source": fn, **cl}
        print(
            f"  [cap57_closed] flat-rim companion {cname}: V={cl['V']}, F={cl['F']}, "
            f"hs={cl['halfspace_checks']:,} PASSED, IsCap(S, e3, 0)=True!",
            flush=True,
        )

    out_closed = {
        "flagship": "cap57_spread_closed",
        "source": "cap_57v_6rim_s8_ultra_spread.json",
        "note": (
            "cap_57v_6rim_s8_ultra_spread.json has flat_rim=False (rim Z alternates between 0 and "
            "119166194087/68719476736), so the 58v pyramid S is strictly convex with ALL 6,160 exact "
            "half-spaces < 0, but IsCap S e3 c cannot isolate the 106 cap faces by a single plane "
            "because the 6 rim vertices are non-coplanar. Flat-rim 58v companions where IsCap S e3 0 "
            "holds literally (cap_57v_3rim_s8_equil_spread.json, d_min/D=1/101.12; and "
            "cap_57v_6rim_s8_flatrim.json, d_min/D=1/181.32) are also included."
        ),
        "ultra_spread_58v": closed_ultra,
        "flat_rim_companions": companions,
    }
    p_closed = OUT_DIR / "cap57_spread_closed.json"
    p_closed.write_text(json.dumps(out_closed), encoding="utf-8")
    print(f"  Saved {p_closed} ({p_closed.stat().st_size:,} bytes, total {time.time()-t0:.1f}s)", flush=True)
    return {"lrat": out_lrat, "closed": out_closed}


# ==================== Independent Audit & Summary Printer ====================

def audit_and_summarize(paths: list[Path] | None = None) -> None:
    print("\n==========================================================================================================")
    print("  INDEPENDENT Durer.Lrat SIMULATOR VERIFICATION & SUMMARY TABLE")
    print("==========================================================================================================")
    hdr = f"{'Proof Name':32s} | {'Vars':>6s} | {'Orig (Str+Ovl)':>18s} | {'Deriv':>7s} | {'Hints':>9s} | {'MaxH':>4s} | {'MaxL':>4s} | {'RAT':>5s} | {'Sim':>4s} | {'EstLean':>7s}"
    print(hdr)
    print("-" * len(hdr))

    def check_one(name: str, pr: dict[str, Any]):
        sim = lc.verify_packed_lrat(
            pr["orig_clauses_lrat"],
            pr["derived_clauses_lrat"],
            pr["derived_hints_0based"],
            has_rat=pr["has_rat"],
        )
        assert sim["lrat_sim_ok"], f"SIMULATOR FAILED on {name}: {sim}"
        assert not sim["has_rat"], f"RAT detected on {name}"
        assert sim["max_lit"] < 65536 and sim["max_clause_id"] < 1048575
        assert sim["max_hints"] <= 1024 and sim["max_clause_len"] <= 256
        orig_s = f"{pr['used_orig_clauses']} ({pr['used_struct_clauses']}+{pr['used_overlap_clauses']})"
        est_s = f"{lc.estimate_lean_replay_s(sim['total_hints']):.1f}s"
        print(
            f"{name:32s} | {pr['num_vars']:6d} | {orig_s:>18s} | {sim['num_derived']:7d} | "
            f"{sim['total_hints']:9,d} | {sim['max_hints']:4d} | {sim['max_clause_len']:4d} | "
            f"{str(sim['has_rat']):>5s} | {'OK':>4s} | {est_s:>7s}"
        )

    files = paths if paths else sorted(OUT_DIR.glob("*_lrat.json"))
    for fp in files:
        if not fp.exists():
            continue
        obj = json.loads(fp.read_text(encoding="utf-8"))
        if "proof" in obj:
            check_one(obj.get("flagship", fp.stem), obj["proof"])
        elif "cases" in obj:
            for cname, cobj in obj["cases"].items():
                check_one(f"{obj.get('flagship', fp.stem)}:{cname}", cobj["proof"])
        elif "subproofs" in obj:
            for sname, sobj in obj["subproofs"].items():
                check_one(f"{obj.get('flagship', fp.stem)}:{sname}", sobj["proof"])


def main() -> None:
    ap = argparse.ArgumentParser(description="Master Pure-RUP LRAT Pipeline for Flagship Durer Counterexamples")
    ap.add_argument(
        "--only",
        choices=["tet196", "tet104", "lens87", "cap57", "tet2116", "all", "audit"],
        default="all",
    )
    args = ap.parse_args()

    if args.only in ("tet196", "all"):
        build_tet196_superdome()
    if args.only in ("tet104", "all"):
        build_tet104()
    if args.only in ("lens87", "all"):
        build_lens87()
    if args.only in ("cap57", "all"):
        build_cap57_spread()
    if args.only in ("tet2116", "all"):
        import build_tet2116_lrat
        build_tet2116_lrat.build_tet2116_151deg()
    audit_and_summarize()


if __name__ == "__main__":
    main()
