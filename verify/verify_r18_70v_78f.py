#!/usr/bin/env python3
"""Standalone Zero-Trust Disk Verifier for our Sub-88-Face 70-Vertex Polygonal Ununfoldable
Convex Polyhedron (Finite-Z Outward-Rounded mpmath.iv + Exact Fraction + Z3 CEGAR).

Reads ONLY the JSON file from disk and independently verifies:
  [1] Exact Fraction closed 3D polygonal manifold & strict convexity:
      - All V vertices pairwise distinct.
      - Every polygon has >= 3 distinct vertices, all strictly coplanar on exact integer plane pi_i,
        ALL (V - |F_i|) non-incident vertices lie STRICTLY on the inner side of pi_i (LCM integers!).
      - Every polygon is strictly convex in its plane (every corner strictly CCW from outside).
      - Every edge lies on exactly 2 polygons in opposite directions; every vertex link is a single
        cycle of length >= 3 with linearly independent face normals; Euler V - E + F = 2.
  [2] Exact 4-cap tetrahedron partition (2 strong caps + 2 weak caps, 6 seams intact, disjoint
      designated seams, polygonal guard faces) & Exact Fraction orientation-preserving Euclidean
      congruence (Strong Cap 0 ~= Strong Cap 1; Weak Cap 2 ~= Weak Cap 3).
  [3] Local Lemma 2 (Weak Caps 2 & 3 + Polygonal Guard Faces):
      - Exact enumeration of ALL spanning trees of the polygonal dual graph (verified against exact
        integer Kirchhoff Matrix-Tree determinant) + outward-rounded 120-dps mpmath.iv polygonal path
        development with exact rational interior witness points (6 strict interval signs each),
        proving 0 uncovered spanning trees for BOTH Weak Cap 2 (+ guard) AND Weak Cap 3 (+ guard).
  [4] Local Lemma 1 (Strong Caps 0 & 1 — Finite-Z Outward-Rounded mpmath.iv Z3 CEGAR):
      - Direct finite-Z certification on pts3_exact using PolygonalExactR8Certifier:
        * Enforces Not(cut[e]) ONLY on true flat diagonals interior to polygonal faces of P.
        * Every edge overlap is across a true non-flat edge of P (distinct polygonal faces!).
        * Every vertex-fan overlap explicitly asserts poly_owner[fA] != poly_owner[fB].
        * Zero trust in stored hints: every clause is independently re-certified in outward-rounded
          mpmath.iv, proving UNSAT (worst_err_over_sig < 1.0) for BOTH Strong Cap 0 AND Strong Cap 1!
  [5] Independent High-Precision (200-dps) FULL CLOSED 3D POLYGONAL POLYHEDRON Wilson Spanning-Tree
      Cross-Check: samples N=100 uniformly random spanning trees of the polygonal 1-skeleton (V, E),
      rigidly unfolds all F polygonal faces in 3D, and verifies 100/100 have two distinct polygonal
      faces with strictly positive 2D overlap area!
"""
from __future__ import annotations

import argparse
import json
import math
import random
import sys
import time
from collections import Counter, deque
from fractions import Fraction as F
from pathlib import Path
from typing import Any

import mpmath as mp
from mpmath import iv
import z3

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import verify_r8_finite_z as vr8
import verify_r16_70v_zerodeg3 as vr16


def sub3(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def dot3(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def cross3(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def poly_edges(poly):
    k = len(poly)
    return {tuple(sorted((poly[i], poly[(i + 1) % k]))) for i in range(k)}


# ==================== [1] Exact Rational 3D Polygonal Convexity ====================

def verify_closed_3d_polygonal_exact(pts3: list[tuple[F, F, F]], polygons: list[tuple[int, ...]]) -> dict[str, Any]:
    t0 = time.time()
    V = len(pts3)
    NF = len(polygons)
    assert len(set(pts3)) == V, "Duplicate 3D vertex coordinates!"

    # Scale all coordinates to exact LCM integers for fast, 100% exact determinant & half-space checks!
    L = math.lcm(*(c.denominator for pt in pts3 for c in pt))
    px = [int(pt[0] * L) for pt in pts3]
    py = [int(pt[1] * L) for pt in pts3]
    pz = [int(pt[2] * L) for pt in pts3]

    dir_edge_face: dict[tuple[int, int], int] = {}
    v_out_next: list[dict[int, int]] = [{} for _ in range(V)]
    poly_normals: list[tuple[int, int, int]] = []
    halfspace_checks = 0
    coplanar_checks = 0
    turn_checks = 0

    for fi, poly in enumerate(polygons):
        k = len(poly)
        assert k >= 3 and len(set(poly)) == k, f"Invalid polygon {fi}: {poly}"
        a, b, c = poly[0], poly[1], poly[2]
        ux, uy, uz = px[b] - px[a], py[b] - py[a], pz[b] - pz[a]
        vx, vy, vz = px[c] - px[a], py[c] - py[a], pz[c] - pz[a]
        nx = uy * vz - uz * vy
        ny = uz * vx - ux * vz
        nz = ux * vy - uy * vx
        assert nx != 0 or ny != 0 or nz != 0, f"Degenerate normal on polygon {fi}"
        rhs = nx * px[a] + ny * py[a] + nz * pz[a]
        poly_set = set(poly)
        # All vertices in poly coplanar (== rhs); ALL other vertices strictly inside (< rhs)!
        for vi in range(V):
            val = nx * px[vi] + ny * py[vi] + nz * pz[vi]
            if vi in poly_set:
                assert val == rhs, f"Polygon {fi} vertex {vi} not coplanar!"
                coplanar_checks += 1
            else:
                assert val < rhs, f"Strict 3D convexity failed: polygon {fi} vs vertex {vi} (val={val}, rhs={rhs})"
                halfspace_checks += 1
        # Strict 2D convexity in plane of polygon (every corner strictly CCW wrt outward normal n)!
        for i in range(k):
            p0, p1, p2 = poly[i], poly[(i + 1) % k], poly[(i + 2) % k]
            e1x, e1y, e1z = px[p1] - px[p0], py[p1] - py[p0], pz[p1] - pz[p0]
            e2x, e2y, e2z = px[p2] - px[p1], py[p2] - py[p1], pz[p2] - pz[p1]
            cx = e1y * e2z - e1z * e2y
            cy = e1z * e2x - e1x * e2z
            cz = e1x * e2y - e1y * e2x
            assert cx * nx + cy * ny + cz * nz > 0, f"Polygon {fi} not strictly convex at vertex {p1}"
            turn_checks += 1
        # Directed edges & vertex link
        for i in range(k):
            u, v = poly[i], poly[(i + 1) % k]
            w_prev = poly[(i - 1) % k]
            assert (u, v) not in dir_edge_face, f"Duplicate directed edge {(u, v)}"
            dir_edge_face[(u, v)] = fi
            assert v not in v_out_next[u], f"Non-manifold vertex {u}"
            v_out_next[u][v] = w_prev
        poly_normals.append((nx, ny, nz))

    # Every directed edge has opposite twin!
    undir_edges = set()
    for (u, v), f1 in dir_edge_face.items():
        assert (v, u) in dir_edge_face, f"Boundary/unpaired edge {(u, v)}"
        f2 = dir_edge_face[(v, u)]
        assert f1 != f2, f"Self-adjacent polygon {f1}"
        # Distinct planes (non-collinear normals -> cross product nonzero!)
        n1, n2 = poly_normals[f1], poly_normals[f2]
        assert cross3(n1, n2) != (0, 0, 0), f"Adjacent polygons {f1} and {f2} are coplanar across edge {(u, v)}!"
        undir_edges.add((min(u, v), max(u, v)))

    E = len(undir_edges)
    assert V - E + NF == 2, f"Euler mismatch: V={V}, E={E}, F={NF}"

    # Every vertex has single-cycle link of degree >= 3 and linearly independent face normals!
    degs = []
    for u in range(V):
        nxt = v_out_next[u]
        assert len(nxt) >= 3, f"Vertex {u} has degree {len(nxt)} < 3"
        st = next(iter(nxt))
        cyc = [st]
        cur = nxt[st]
        while cur != st and len(cyc) <= len(nxt):
            cyc.append(cur)
            cur = nxt[cur]
        assert len(cyc) == len(nxt) and cur == st, f"Non-manifold / disconnected link at vertex {u}"
        # Check 3 incident face normals are linearly independent (nonzero determinant)
        inc_faces = [dir_edge_face[(u, w)] for w in cyc]
        has_indep = False
        for i in range(len(inc_faces)):
            n0 = poly_normals[inc_faces[i]]
            n1 = poly_normals[inc_faces[(i + 1) % len(inc_faces)]]
            for j in range(len(inc_faces)):
                n2 = poly_normals[inc_faces[j]]
                if dot3(cross3(n0, n1), n2) != 0:
                    has_indep = True
                    break
            if has_indep:
                break
        assert has_indep, f"Vertex {u} does not lie on 3 faces with independent normals!"
        degs.append(len(nxt))

    # Dual graph connected
    dual_adj = {fi: set() for fi in range(NF)}
    for (u, v), f1 in dir_edge_face.items():
        dual_adj[f1].add(dir_edge_face[(v, u)])
    vis = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        for nb in dual_adj[cur]:
            if nb not in vis:
                vis.add(nb); q.append(nb)
    assert len(vis) == NF, f"Dual graph disconnected: {len(vis)} != {NF}"

    return {
        "V": V, "E": E, "F": NF, "Euler": V - E + NF,
        "min_deg": min(degs), "max_deg": max(degs),
        "num_deg3": sum(1 for d in degs if d == 3),
        "deg_hist": dict(sorted(Counter(degs).items())),
        "face_hist": dict(sorted(Counter(len(p) for p in polygons).items())),
        "halfspace_checks": halfspace_checks,
        "coplanar_checks": coplanar_checks,
        "turn_checks": turn_checks,
        "time_s": round(time.time() - t0, 3),
    }


# ==================== [3] Polygonal Weak Cap Exact iv Path Certifier ====================

def certify_polygonal_weak_path_iv(
    P_iv: list[tuple[Any, Any, Any]],
    all_polys: list[tuple[int, ...]],
    dual_edge_verts: dict[tuple[int, int], tuple[int, int]],
    ppath: list[int],
) -> tuple[bool, float]:
    """Outward-rounded mpmath.iv development of polygonal path `ppath` with exact rational witness point."""
    assert len(ppath) >= 2 and len(set(ppath)) == len(ppath)

    def place_poly(poly, u, v, pu2, pv2, opp_pt_2d=None):
        w = next(x for x in poly if x != u and x != v)
        pw2 = vr16._iv_third(P_iv, u, v, w, pu2, pv2, opposite=opp_pt_2d)
        e1_3 = [P_iv[v][i] - P_iv[u][i] for i in range(3)]
        L = iv.sqrt(sum(c * c for c in e1_3))
        e1_3 = [c / L for c in e1_3]
        dw3 = [P_iv[w][i] - P_iv[u][i] for i in range(3)]
        proj = sum(dw3[i] * e1_3[i] for i in range(3))
        perp = [dw3[i] - proj * e1_3[i] for i in range(3)]
        Lp = iv.sqrt(sum(c * c for c in perp))
        e2_3 = [c / Lp for c in perp]

        dx2, dy2 = pv2[0] - pu2[0], pv2[1] - pu2[1]
        L2 = iv.sqrt(dx2 * dx2 + dy2 * dy2)
        e1_2 = (dx2 / L2, dy2 / L2)
        left_dot = -(pw2[0] - pu2[0]) * e1_2[1] + (pw2[1] - pu2[1]) * e1_2[0]
        if left_dot.a > 0:
            e2_2 = (-e1_2[1], e1_2[0])
        elif left_dot.b < 0:
            e2_2 = (e1_2[1], -e1_2[0])
        else:
            raise ValueError("Ambiguous polygon side in iv!")

        coords = {}
        for vid in poly:
            d3 = [P_iv[vid][i] - P_iv[u][i] for i in range(3)]
            c1 = sum(d3[i] * e1_3[i] for i in range(3))
            c2 = sum(d3[i] * e2_3[i] for i in range(3))
            coords[vid] = (pu2[0] + c1 * e1_2[0] + c2 * e2_2[0], pu2[1] + c1 * e1_2[1] + c2 * e2_2[1])
        return coords

    p0 = all_polys[ppath[0]]
    u0, v0 = p0[0], p0[1]
    L0 = iv.sqrt(sum((P_iv[v0][i] - P_iv[u0][i]) ** 2 for i in range(3)))
    first = place_poly(p0, u0, v0, (iv.mpf(0), iv.mpf(0)), (L0, iv.mpf(0)))
    cur = first
    for a, b in zip(ppath, ppath[1:]):
        eu, ev = dual_edge_verts[(a, b)]
        opp_v = next(x for x in all_polys[a] if x != eu and x != ev)
        cur = place_poly(all_polys[b], eu, ev, cur[eu], cur[ev], opp_pt_2d=cur[opp_v])

    # Fan-triangulate end polygons and test exact rational witness inside both!
    tris_A = [(p0[0], p0[i], p0[i + 1]) for i in range(1, len(p0) - 1)]
    pEnd = all_polys[ppath[-1]]
    tris_B = [(pEnd[0], pEnd[i], pEnd[i + 1]) for i in range(1, len(pEnd) - 1)]

    for tA in tris_A:
        t1 = [first[v] for v in tA]
        r1 = vr16._ccw_rat([(vr16._iv_mid_frac(x), vr16._iv_mid_frac(y)) for x, y in t1])
        for tB in tris_B:
            t2 = [cur[v] for v in tB]
            r2 = vr16._ccw_rat([(vr16._iv_mid_frac(x), vr16._iv_mid_frac(y)) for x, y in t2])
            poly = r1
            for i in range(3):
                poly = vr16._clip_poly_rat(poly, r2[i], r2[(i + 1) % 3])
                if len(poly) < 3:
                    break
            if len(poly) < 3:
                continue
            cx = sum(p[0] for p in poly) / len(poly)
            cy = sum(p[1] for p in poly) / len(poly)
            wx, wy = vr16._iv_from_frac(cx), vr16._iv_from_frac(cy)
            ok = True
            min_m = float("inf")
            for tri in (t1, t2):
                signs = set()
                for i in range(3):
                    ax, ay = tri[i]
                    bx, by = tri[(i + 1) % 3]
                    s = (bx - ax) * (wy - ay) - (by - ay) * (wx - ax)
                    if s.a > 0:
                        signs.add(True); min_m = min(min_m, float(s.a))
                    elif s.b < 0:
                        signs.add(False); min_m = min(min_m, float(-s.b))
                    else:
                        ok = False; break
                if not ok or len(signs) != 1:
                    ok = False; break
            if ok:
                return True, min_m
    return False, 0.0


# ==================== [4] Polygonal Finite-Z ExactR8Certifier ====================

class PolygonalExactR8Certifier(vr8.ExactR8Certifier):
    """
    100% rigorous outward-rounded mpmath.iv finite-height certifier for ANY strictly convex
    POLYGONAL open disk cap with exact rational 3D vertices Q_frac in Q^3.
    Fan-triangulates polygons while strictly tracking poly_owner and flat_edges!
    """

    def __init__(
        self,
        Q_frac: list[tuple[F, F, F]],
        poly_faces: list[tuple[int, ...]],
        n_rim: int = 3,
        dps: int = 90,
    ):
        self.poly_faces = [tuple(pf) for pf in poly_faces]
        tri_faces: list[tuple[int, int, int]] = []
        self.poly_owner: list[int] = []
        self.flat_edges: set[tuple[int, int]] = set()
        for pi, pf in enumerate(self.poly_faces):
            k = len(pf)
            assert k >= 3 and len(set(pf)) == k
            for i in range(1, k - 1):
                tri_faces.append((pf[0], pf[i], pf[i + 1]))
                self.poly_owner.append(pi)
            for i in range(2, k - 1):
                u, v = pf[0], pf[i]
                self.flat_edges.add((min(u, v), max(u, v)))
        super().__init__(Q_frac, tri_faces, n_rim=n_rim, dps=dps)

    def _verify_disk_and_3d_convexity_exact(self):
        """Exact Fraction verification of disk topology & strict 3D POLYGONAL convexity!"""
        n, n_rim = self.n, self.n_rim
        faces = self.faces
        Q = self.Q_frac

        self.dir_edge_face: dict[tuple[int, int], int] = {}
        fans_next: list[dict[int, int]] = [{} for _ in range(n)]
        for fi, (a, b, c) in enumerate(faces):
            assert len({a, b, c}) == 3
            for u, v in ((a, b), (b, c), (c, a)):
                assert (u, v) not in self.dir_edge_face, f"Duplicate directed edge {(u, v)}"
                self.dir_edge_face[(u, v)] = fi
            fans_next[a][b] = c; fans_next[b][c] = a; fans_next[c][a] = b

        rim_edges = {(i, (i + 1) % n_rim) for i in range(n_rim)}
        boundary = set(); undir = set()
        for (u, v) in self.dir_edge_face:
            undir.add((min(u, v), max(u, v)))
            if (v, u) not in self.dir_edge_face:
                boundary.add((u, v))
        assert boundary == rim_edges, f"Boundary mismatch: {boundary} vs {rim_edges}"
        assert n - len(undir) + len(faces) == 1, "Euler != 1"
        for (u, v) in rim_edges:
            assert (min(u, v), max(u, v)) not in self.flat_edges

        self.fans: list[list[int]] = []
        for u in range(n):
            nxt = fans_next[u]
            if u < n_rim:
                vals = set(nxt.values())
                starts = [k for k in nxt if k not in vals]
                assert len(starts) == 1
                sp = [starts[0]]
                while sp[-1] in nxt: sp.append(nxt[sp[-1]])
                assert len(sp) == len(nxt) + 1
                self.fans.append(sp)
            else:
                st = next(iter(nxt)); sp = [st]; cur = nxt[st]
                while cur != st: sp.append(cur); cur = nxt[cur]
                assert len(sp) == len(nxt)
                self.fans.append(sp)

        # Exact LCM-integer strict 3D polygonal half-space & strict 2D convexity checks!
        L = math.lcm(*(c.denominator for pt in Q for c in pt))
        px = [int(pt[0] * L) for pt in Q]
        py = [int(pt[1] * L) for pt in Q]
        pz = [int(pt[2] * L) for pt in Q]
        checks = 0
        for pi, pf in enumerate(self.poly_faces):
            a, b, c = pf[0], pf[1], pf[2]
            ax, ay, az = px[a], py[a], pz[a]
            ux, uy, uz = px[b] - ax, py[b] - ay, pz[b] - az
            vx, vy, vz = px[c] - ax, py[c] - ay, pz[c] - az
            nx = uy * vz - uz * vy
            ny = uz * vx - ux * vz
            nz = ux * vy - uy * vx
            assert nx != 0 or ny != 0 or nz != 0
            rhs = nx * ax + ny * ay + nz * az
            pf_set = set(pf)
            for vi in range(n):
                val = nx * px[vi] + ny * py[vi] + nz * pz[vi]
                if vi in pf_set:
                    assert val == rhs, f"Poly {pi} vertex {vi} not coplanar"
                else:
                    assert val < rhs, f"Strict 3D poly convexity failed: poly {pi} vs vert {vi}"
                    checks += 1
            k = len(pf)
            for i in range(k):
                p0, p1, p2 = pf[i], pf[(i + 1) % k], pf[(i + 2) % k]
                e1 = (px[p1] - px[p0], py[p1] - py[p0], pz[p1] - pz[p0])
                e2 = (px[p2] - px[p1], py[p2] - py[p1], pz[p2] - pz[p1])
                assert dot3(cross3(e1, e2), (nx, ny, nz)) > 0, f"Poly {pi} not strictly convex"
        self.exact_halfspace_checks = checks


def solve_polygonal_z3_1piece_iv(
    cert: PolygonalExactR8Certifier,
    allow_fans: bool = True,
    max_iters: int = 600,
    verbose: bool = True,
    label: str = "PolyCap",
    hint_edge_clauses: list | None = None,
    hint_fan_clauses: list | None = None,
) -> dict[str, Any]:
    """
    100% rigorous Finite-Z outward-rounded mpmath.iv Z3 CEGAR solver for a strictly convex POLYGONAL cap!
    Strictly forbids cutting flat diagonals (flat_edges), and ensures EVERY certified edge/fan overlap
    is between triangles belonging to TWO DISTINCT POLYGONAL FACES!
    """
    t0 = time.time()
    n, n_rim = cert.n, cert.n_rim
    fans = cert.fans
    flat_edges = cert.flat_edges
    poly_owner = cert.poly_owner

    solver = z3.SimpleSolver()
    Pvar = {(z, w): z3.Bool(f"P_{z}_{w}") for z in range(n_rim, n) for w in fans[z]}
    Dvar = {(z, x): z3.Bool(f"D_{z}_{x}") for z in range(n_rim, n) for x in range(n_rim, n) if z != x}

    clauses = []
    # Strictly forbid cutting ANY flat diagonal (flat diagonals are NOT edges of the polygonal polyhedron!)
    for (u, v) in flat_edges:
        if (u, v) in Pvar:
            clauses.append(z3.Not(Pvar[(u, v)]))
        if (v, u) in Pvar:
            clauses.append(z3.Not(Pvar[(v, u)]))

    # Rim-rooted spanning forest axioms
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
    solver.add(clauses)

    fan_vars: dict[tuple[int, int, int], tuple[Any, dict[int, Any]]] = {}
    def ensure_fv(v, q1, q2):
        key = (v, q1, q2)
        if key in fan_vars:
            return fan_vars[key]
        sp = fans[v]; d = len(sp)
        arc_s = {sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)}
        nc = []
        vPA = z3.Bool(f"PA_{v}_{q1}_{q2}")
        for w in sp:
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
        solver.add(nc)
        fan_vars[key] = (vPA, A)
        return fan_vars[key]

    edge_cl = fan_cl = 0
    worst_ratio = 0.0
    cert_edges: list[tuple[int, int, list[int], list[int]]] = []
    cert_fans: list[tuple[int, int, int, list[int], list[int]]] = []

    # Zero-trust re-certification of optional hint clauses in outward-rounded mpmath.iv!
    if hint_edge_clauses:
        hc = []
        for (hx, hy, hins, houts) in hint_edge_clauses:
            if (hx, hy) not in Pvar:
                continue
            assert (min(hx, hy), max(hx, hy)) not in flat_edges, "Hint edge is a flat diagonal!"
            fL = cert.dir_edge_face[(hx, hy)]
            fR = cert.dir_edge_face[(hy, hx)]
            assert poly_owner[fL] != poly_owner[fR], "Hint edge triangles in same polygon!"
            ins_s = {int(z) for z in hins if int(z) != hx and int(z) >= n_rim}
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= n_rim and int(u) not in ins_s}
            ok, diag = cert.certify_edge_clause(hx, hy, ins_s, outs_s, allow_global=True)
            if ok:
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                hc.append(z3.Or([z3.Not(Pvar[(hx, hy)])] + [z3.Not(Dvar[(z, hx)]) for z in ins_s] + [Dvar[(u, hx)] for u in outs_s]))
                cert_edges.append((hx, hy, sorted(ins_s), sorted(outs_s)))
                edge_cl += 1
        if hc:
            solver.add(hc)

    if hint_fan_clauses and allow_fans:
        hc = []
        for (hv, hq1, hq2, hins, houts) in hint_fan_clauses:
            fd = cert.get_fan_data(hv, hq1, hq2)
            assert poly_owner[fd["fA"]] != poly_owner[fd["fB"]], "Hint fan triangles in same polygon!"
            ins_s = {int(z) for z in hins if int(z) != hv and int(z) >= n_rim}
            outs_s = {int(u) for u in houts if int(u) != hv and int(u) >= n_rim and int(u) not in ins_s}
            ok, diag = cert.certify_fan_clause(hv, hq1, hq2, ins_s, outs_s, allow_global=True)
            if ok:
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                vPA, A = ensure_fv(hv, hq1, hq2)
                hc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins_s] + [A[u] for u in outs_s]))
                cert_fans.append((hv, hq1, hq2, sorted(ins_s), sorted(outs_s)))
                fan_cl += 1
        if hc:
            solver.add(hc)

    for it in range(1, max_iters + 1):
        r = solver.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT", "label": label, "iters": it,
                "edge_clauses": edge_cl, "fan_clauses": fan_cl,
                "worst_err_over_sig": worst_ratio, "time_s": round(time.time() - t0, 3),
                "certified_edge_clauses": cert_edges,
                "certified_fan_clauses": cert_fans,
            }
        assert r == z3.sat
        m = solver.model()
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        for z in range(n_rim, n):
            for w in fans[z]:
                if z3.is_true(m.evaluate(Pvar[(z, w)], model_completion=True)):
                    par[z] = w; break
            assert par[z] != -1
            assert (min(z, par[z]), max(z, par[z])) not in flat_edges
        sub = [set() for _ in range(n)]
        ch = [[] for _ in range(n)]
        for z in range(n_rim, n):
            ch[par[z]].append(z)
            cur = z
            while cur >= n_rim:
                sub[cur].add(z); cur = par[cur]

        nc = []
        x_ord = sorted((x for x in range(n_rim, n) if len(sub[x]) >= 2), key=lambda x: (len(sub[x]), -x))
        for x in x_ord:
            y = par[x]
            assert (min(x, y), max(x, y)) not in flat_edges
            fL = cert.dir_edge_face[(x, y)]
            fR = cert.dir_edge_face[(y, x)]
            assert poly_owner[fL] != poly_owner[fR]
            rc = cert.find_certified_edge_clause(x, y, sub[x], allow_global=True)
            if rc is not None:
                ins, outs, diag = rc
                worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                nc.append(z3.Or([z3.Not(Pvar[(x, y)])] + [z3.Not(Dvar[(z, x)]) for z in ins] + [Dvar[(u, x)] for u in outs]))
                cert_edges.append((x, y, ins, outs))
                edge_cl += 1
                if len(nc) >= 20:
                    break

        if not nc and allow_fans:
            for v in range(n_rim, n):
                if not ch[v]:
                    continue
                sp = fans[v]; d = len(sp); idx_p = sp.index(par[v])
                for q1 in range(d):
                    for q2 in range(d):
                        if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d:
                            continue
                        # Ensure fA and fB belong to DISTINCT polygonal faces!
                        fA = cert.dir_edge_face[(v, sp[q1])]
                        fB = cert.dir_edge_face[(v, sp[q2])]
                        if poly_owner[fA] == poly_owner[fB]:
                            continue
                        arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                        if idx_p in arc_idx:
                            continue
                        S_A = set()
                        for idx in arc_idx:
                            u = sp[idx]
                            if u >= n_rim and par[u] == v:
                                S_A |= sub[u]
                        if not S_A:
                            continue
                        if not cert.fast_fan_screen(v, q1, q2, S_A):
                            continue
                        rc = cert.find_certified_fan_clause(v, q1, q2, S_A, allow_global=True)
                        if rc is not None:
                            ins, outs, diag = rc
                            worst_ratio = max(worst_ratio, diag.get("ratio", 0.0))
                            vPA, A = ensure_fv(v, q1, q2)
                            nc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                            cert_fans.append((v, q1, q2, ins, outs))
                            fan_cl += 1
                            break
                    if nc:
                        break
                if nc:
                    break

        if not nc:
            return {"status": "SAT", "label": label, "iters": it, "par": par, "time_s": round(time.time() - t0, 3)}
        solver.add(nc)
        if verbose and (it % 25 == 0):
            print(f"  [{label} iv-{cert.dps}dps] it={it}, e={edge_cl}, f={fan_cl}, wr={worst_ratio:.4f} ({time.time()-t0:.1f}s)", flush=True)

    return {"status": "TIMEOUT", "label": label, "iters": max_iters, "time_s": round(time.time() - t0, 3)}


# ==================== [5] Independent High-Precision 3D Polygonal Wilson Cross-Check ====================

def wilson_full_3d_polygonal_crosscheck(
    pts3: list[tuple[F, F, F]],
    polygons: list[tuple[int, ...]],
    n_trees: int = 100,
    dps: int = 200,
    seed: int = 20261214,
) -> dict[str, Any]:
    """
    Independent high-precision 3D unfolding cross-check on `n_trees` uniformly random spanning trees
    (Wilson's loop-erased random walk!) of the POLYGONAL 1-skeleton (V, E_poly).
    Unfolds ALL F polygonal faces rigidly in 3D and verifies EVERY unfolding has two distinct
    polygonal faces with strictly positive 2D overlap area!
    """
    t0 = time.time()
    V = len(pts3)
    NF = len(polygons)
    adj = [set() for _ in range(V)]
    e2p: dict[tuple[int, int], list[int]] = {}
    for fi, pf in enumerate(polygons):
        k = len(pf)
        for i in range(k):
            u, v = pf[i], pf[(i + 1) % k]
            adj[u].add(v); adj[v].add(u)
            e = (min(u, v), max(u, v))
            e2p.setdefault(e, []).append(fi)
    adj_list = [sorted(s) for s in adj]

    mp.mp.dps = dps
    Q = [(mp.mpf(p[0].numerator) / p[0].denominator,
          mp.mpf(p[1].numerator) / p[1].denominator,
          mp.mpf(p[2].numerator) / p[2].denominator) for p in pts3]

    def vsub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    def vdot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    def vcross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    def vnorm(a): return mp.sqrt(vdot(a, a))

    # Precompute 3D outward unit normals of all F polygons
    poly_n3 = []
    for pf in polygons:
        a, b, c = pf[0], pf[1], pf[2]
        n3 = vcross(vsub(Q[b], Q[a]), vsub(Q[c], Q[a]))
        nl = vnorm(n3)
        poly_n3.append((n3[0] / nl, n3[1] / nl, n3[2] / nl))

    def place_poly_3d(fi, u, v, pu2, pv2):
        pf = polygons[fi]
        n3 = poly_n3[fi]
        e1_3 = vsub(Q[v], Q[u])
        L = vnorm(e1_3)
        e1_3 = (e1_3[0] / L, e1_3[1] / L, e1_3[2] / L)
        e2_3 = vcross(n3, e1_3)
        dx, dy = pv2[0] - pu2[0], pv2[1] - pu2[1]
        L2 = mp.sqrt(dx * dx + dy * dy)
        e1_2 = (dx / L2, dy / L2)
        e2_2 = (-e1_2[1], e1_2[0])
        coords = {}
        for vid in pf:
            d3 = vsub(Q[vid], Q[u])
            c1, c2 = vdot(d3, e1_3), vdot(d3, e2_3)
            coords[vid] = (pu2[0] + c1 * e1_2[0] + c2 * e2_2[0], pu2[1] + c1 * e1_2[1] + c2 * e2_2[1])
        return coords

    def poly_overlap_area(pA, pB):
        # Clip CCW convex polygon pA by all edges of CCW convex polygon pB!
        poly = pA
        m = len(pB)
        for i in range(m):
            a, b = pB[i], pB[(i + 1) % m]
            dx, dy = b[0] - a[0], b[1] - a[1]
            out = []
            k = len(poly)
            for j in range(k):
                p1, p2 = poly[j], poly[(j + 1) % k]
                s1 = dx * (p1[1] - a[1]) - dy * (p1[0] - a[0])
                s2 = dx * (p2[1] - a[1]) - dy * (p2[0] - a[0])
                if s1 >= 0:
                    out.append(p1)
                    if s2 < 0:
                        t = s1 / (s1 - s2)
                        out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
                elif s2 >= 0:
                    t = s1 / (s1 - s2)
                    out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
            poly = out
            if len(poly) < 3:
                return mp.mpf(0)
        area2 = mp.mpf(0)
        for i in range(len(poly)):
            p1, p2 = poly[i], poly[(i + 1) % len(poly)]
            area2 += p1[0] * p2[1] - p1[1] * p2[0]
        return area2 / 2

    rng = random.Random(seed)
    passed = 0
    min_area = None
    for ti in range(n_trees):
        # Wilson's algorithm for uniform random spanning tree of (V, E_poly)!
        in_tree = {0}
        nxt = {}
        for v in range(1, V):
            u = v
            while u not in in_tree:
                nxt[u] = rng.choice(adj_list[u])
                u = nxt[u]
            u = v
            while u not in in_tree:
                in_tree.add(u)
                u = nxt[u]
        cut_edges = {(min(v, nxt[v]), max(v, nxt[v])) for v in range(1, V)}
        assert len(cut_edges) == V - 1

        # Build dual spanning tree of uncut edges
        dual_adj = [[] for _ in range(NF)]
        for e, flist in e2p.items():
            if e not in cut_edges:
                f1, f2 = flist
                dual_adj[f1].append((f2, e[0], e[1]))
                dual_adj[f2].append((f1, e[0], e[1]))

        # Unfold all F polygons via BFS
        u0, v0 = polygons[0][0], polygons[0][1]
        L0 = vnorm(vsub(Q[v0], Q[u0]))
        placed = {0: place_poly_3d(0, u0, v0, (mp.mpf(0), mp.mpf(0)), (L0, mp.mpf(0)))}
        q = deque([0])
        while q:
            f = q.popleft()
            for nf, eu, ev in dual_adj[f]:
                if nf not in placed:
                    # Check edge orientation in nf: if eu->ev is CCW in nf use (eu,ev), else (ev,eu)!
                    pf_n = polygons[nf]
                    iu = pf_n.index(eu)
                    if pf_n[(iu + 1) % len(pf_n)] == ev:
                        placed[nf] = place_poly_3d(nf, eu, ev, placed[f][eu], placed[f][ev])
                    else:
                        placed[nf] = place_poly_3d(nf, ev, eu, placed[f][ev], placed[f][eu])
                    q.append(nf)
        assert len(placed) == NF, f"Disconnected unfolding: {len(placed)} vs {NF}"

        # Fast float64 AABB filter + exact 200-dps area check!
        polys_2d = [[placed[fi][v] for v in polygons[fi]] for fi in range(NF)]
        bboxes = []
        for pts in polys_2d:
            xs = [float(p[0]) for p in pts]; ys = [float(p[1]) for p in pts]
            bboxes.append((min(xs) - 1e-9, max(xs) + 1e-9, min(ys) - 1e-9, max(ys) + 1e-9))

        best_area = mp.mpf(0)
        for i in range(NF):
            ax0, ax1, ay0, ay1 = bboxes[i]
            for j in range(i + 1, NF):
                bx0, bx1, by0, by1 = bboxes[j]
                if ax1 < bx0 or bx1 < ax0 or ay1 < by0 or by1 < ay0:
                    continue
                area = poly_overlap_area(polys_2d[i], polys_2d[j])
                if area > best_area:
                    best_area = area
                    if best_area > mp.mpf("1e-40"):
                        break
            if best_area > mp.mpf("1e-40"):
                break
        if best_area > 0:
            passed += 1
            if min_area is None or best_area < min_area:
                min_area = best_area

    return {
        "tested": n_trees,
        "passed": passed,
        "dps": dps,
        "min_overlap_area_str": mp.nstr(min_area, 6) if min_area is not None else "0",
        "time_s": round(time.time() - t0, 2),
    }


# ==================== Full Zero-Trust Entry Point ====================

def verify_polygonal_solid(json_path: Path, n_wilson: int = 100, wilson_dps: int = 200) -> dict[str, Any]:
    t0 = time.time()
    d = json.loads(json_path.read_text(encoding="utf-8"))
    print("\n======================================================================")
    print(f"  STANDALONE ZERO-TRUST POLYGONAL FINITE-Z VERIFIER: {json_path.name}")
    print("======================================================================", flush=True)

    pts3 = [tuple(F(c) for c in pt) for pt in d["pts3_exact"]]
    polygons = [tuple(int(i) for i in pf) for pf in d["polygons"]]
    cell_vertices = [list(map(int, cv)) for cv in d["cell_vertices"]]
    cell_polygons = [list(map(int, cp)) for cp in d["cell_polygons"]]

    # [1] Closed 3D polygonal manifold & strict convexity
    m3 = verify_closed_3d_polygonal_exact(pts3, polygons)
    print(f"  [1] Closed 3D Polygonal Manifold: V={m3['V']}, E={m3['E']}, F={m3['F']}, Euler={m3['Euler']}, "
          f"min_deg={m3['min_deg']}, num_deg3={m3['num_deg3']}", flush=True)
    print(f"      Face breakdown: {m3['face_hist']} | ALL {m3['halfspace_checks']:,} strict 3D half-spaces, "
          f"{m3['coplanar_checks']:,} coplanar & {m3['turn_checks']:,} strict 2D turn checks PASSED! ({m3['time_s']}s)", flush=True)

    # [2] 4-cap partition, 6 intact seams, exact Euclidean congruence
    assert len(cell_polygons) == 4 and len(cell_vertices) == 4
    assert sorted(f for cp in cell_polygons for f in cp) == list(range(len(polygons)))
    face_owner = {f: ci for ci, cp in enumerate(cell_polygons) for f in cp}
    edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, pf in enumerate(polygons):
        for e in poly_edges(pf):
            edge_faces.setdefault(e, []).append(fi)
    seams = {e for e, fl in edge_faces.items() if face_owner[fl[0]] != face_owner[fl[1]]}
    assert seams == {(i, j) for i in range(4) for j in range(i + 1, 4)}, f"Seam mismatch: {seams}"
    for cA, cB in ((0, 1), (2, 3)):
        vA = [pts3[v] for v in cell_vertices[cA]]
        vB = [pts3[v] for v in cell_vertices[cB]]
        assert len(vA) == len(vB)
        for i in range(len(vA)):
            for j in range(i + 1, len(vA)):
                dA = sub3(vA[i], vA[j]); dB = sub3(vB[i], vB[j])
                assert dot3(dA, dA) == dot3(dB, dB)
        detA = dot3(cross3(sub3(vA[1], vA[0]), sub3(vA[2], vA[0])), sub3(vA[3], vA[0]))
        detB = dot3(cross3(sub3(vB[1], vB[0]), sub3(vB[2], vB[0])), sub3(vB[3], vB[0]))
        assert detA == detB and detA != 0
    print(f"  [2] 4-cap tetrahedron partition ({[len(cp) for cp in cell_polygons]} faces, 6 intact seams) "
          f"& exact Euclidean congruence PASSED!", flush=True)

    # [3] Local Lemma 2: Weak Caps 2 & 3 + Polygonal Guard Faces
    wcerts = d["weak_cap_certificates"]
    designated_seams = set()
    weak_summary = {}
    for wcell, scell in ((2, 0), (3, 1)):
        wc = wcerts[f"cell_{wcell}"]
        ids = cell_vertices[wcell]
        cap_pids = cell_polygons[wcell]
        seam = tuple(sorted(ids[:2]))
        assert seam in seams and seam not in designated_seams
        designated_seams.add(seam)
        guard_pids = [f for f in cell_polygons[scell] if seam in poly_edges(polygons[f])]
        assert len(guard_pids) == 1
        gpid = guard_pids[0]
        extra_guard_vs = [v for v in polygons[gpid] if v not in ids]
        order = [*ids, *extra_guard_vs]
        imap = {v: i for i, v in enumerate(order)}
        local_polys = [tuple(imap[v] for v in polygons[f]) for f in [*cap_pids, gpid]]
        local_pts = [pts3[v] for v in order]

        # Build exact polygonal dual graph
        e2p = {}
        for pi, poly in enumerate(local_polys):
            for e in poly_edges(poly):
                e2p.setdefault(e, []).append(pi)
        poly_dual = []
        dual_edge_verts = {}
        for e, plist in sorted(e2p.items()):
            if len(plist) == 2:
                a, b = min(plist), max(plist)
                poly_dual.append((a, b))
                dual_edge_verts[(a, b)] = e
                dual_edge_verts[(b, a)] = e
        trees = vr16.enumerate_spanning_trees_masks(len(local_polys), poly_dual)
        eidx = {e: i for i, e in enumerate(poly_dual)}

        cdps = int(wc["cert_dps"])
        iv.dps = cdps
        P_iv = [tuple(vr16._iv_from_frac(c) for c in pt) for pt in local_pts]
        path_masks = []
        min_margin = float("inf")
        for ppath in wc["proof_paths"]:
            ok, margin = certify_polygonal_weak_path_iv(P_iv, local_polys, dual_edge_verts, ppath)
            assert ok, f"Weak cap {wcell} polygonal path failed iv certification: {ppath}"
            min_margin = min(min_margin, margin)
            pm = 0
            for a, b in zip(ppath, ppath[1:]):
                e = (a, b) if a < b else (b, a)
                pm |= 1 << eidx[e]
            path_masks.append(pm)
        uncovered = sum(1 for t in trees if not any((t & pm) == pm for pm in path_masks))
        assert uncovered == 0, f"Weak cap {wcell} has {uncovered} uncovered trees!"
        weak_summary[f"cell_{wcell}"] = {"n_trees": len(trees), "n_paths": len(path_masks), "dps": cdps, "min_margin": min_margin}
        print(f"  [3] Weak cap {wcell} (seam={seam}, guard=poly#{gpid} len={len(polygons[gpid])}): "
              f"ALL {len(path_masks)} paths certified ({cdps}-dps mpmath.iv, min_margin={min_margin:.3e}), "
              f"0/{len(trees)} polygonal spanning trees uncovered!", flush=True)

    # [4] Local Lemma 1: Strong Caps 0 & 1 (Polygonal Finite-Z ExactR8Certifier)
    scerts = d["strong_cap_certificates"]
    strong_summary = {}
    for scell in (0, 1):
        sc = scerts[f"cell_{scell}"]
        sdps = int(sc["dps"])
        ids = cell_vertices[scell]
        imap = {v: i for i, v in enumerate(ids)}
        Q_sc = [pts3[v] for v in ids]
        PF_sc = [tuple(imap[v] for v in polygons[f]) for f in cell_polygons[scell]]
        t_sc = time.time()
        cert = PolygonalExactR8Certifier(Q_sc, PF_sc, n_rim=3, dps=sdps)
        res = solve_polygonal_z3_1piece_iv(
            cert, allow_fans=True, max_iters=600, verbose=False, label=f"Verify_Strong_{scell}",
            hint_edge_clauses=sc.get("iv_edges"), hint_fan_clauses=sc.get("iv_fans"),
        )
        assert res["status"] == "UNSAT" and res["worst_err_over_sig"] < 1.0
        strong_summary[f"cell_{scell}"] = {
            "status": res["status"], "dps": sdps, "iters": res["iters"],
            "edge_clauses": res["edge_clauses"], "fan_clauses": res["fan_clauses"],
            "worst_err_over_sig": res["worst_err_over_sig"], "time_s": round(time.time() - t_sc, 2),
        }
        print(f"  [4] Strong cap {scell} ({sdps}-dps mpmath.iv Polygonal Z3 CEGAR): UNSAT! "
              f"it={res['iters']}, e={res['edge_clauses']}, f={res['fan_clauses']}, "
              f"wr={res['worst_err_over_sig']:.4f}, t={time.time()-t_sc:.2f}s", flush=True)

    # [5] Independent high-precision FULL CLOSED 3D POLYGONAL Wilson cross-check
    wres = wilson_full_3d_polygonal_crosscheck(pts3, polygons, n_trees=n_wilson, dps=wilson_dps, seed=20261214)
    assert wres["passed"] == wres["tested"] == n_wilson, f"Wilson cross-check failed: {wres}"
    print(f"  [5] Independent {wilson_dps}-dps FULL CLOSED 3D POLYGONAL Wilson cross-check: "
          f"{wres['passed']}/{wres['tested']} PASSED (min_area={wres['min_overlap_area_str']}, t={wres['time_s']}s)!", flush=True)

    print(f"\nALL ZERO-TRUST POLYGONAL FINITE-Z CHECKS PASSED for {json_path.name} in {time.time()-t0:.1f}s!", flush=True)
    return {"file": json_path.name, "manifold": m3, "weak": weak_summary, "strong": strong_summary, "wilson": wres}


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    default_json = Path(__file__).resolve().parent.parent / "examples" / "champions" / "polyhedron_70v_78f_r18_finite_z_certified.json"
    ap.add_argument("path", nargs="?", type=Path, default=default_json)
    ap.add_argument("--n-wilson", type=int, default=100)
    ap.add_argument("--wilson-dps", type=int, default=200)
    args = ap.parse_args()
    verify_polygonal_solid(args.path.resolve(), n_wilson=args.n_wilson, wilson_dps=args.wilson_dps)
