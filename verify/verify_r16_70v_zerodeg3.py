#!/usr/bin/env python3
"""Standalone Zero-Trust Disk Verifier for our 70-Vertex, 136-Triangle,
Zero-Degree-3 (min_deg = 4), Finite-Z Ununfoldable Convex Polyhedron.

Reads ONLY the JSON file from disk and independently verifies:
  [1] Exact Fraction closed 3D manifold (V=70, E=204, F=136, Euler=2, min_deg=4, num_deg3=0)
      & ALL 9,112 = 136*67 exact LCM-integer strict 3D half-spaces < 0.
  [2] Exact 4-cap tetrahedron decomposition (2 strong caps + 2 weak caps, 6 seams, disjoint
      designated edges, exact guard faces) & Exact Fraction orientation-preserving Euclidean
      congruence (Cap 0 ~= Cap 1: 378 pairs; Cap 2 ~= Cap 3: 55 pairs).
  [3] Local Lemma 2 (weak caps): Exact enumeration of ALL 63,800 local dual spanning trees
      (checked against exact matrix-tree determinant) + outward-rounded mpmath.iv path
      development with exact rational interior witness points (6 strict signs each), verifying
      0/63,800 uncovered trees for BOTH Weak Cap 2 (+ guard) AND Weak Cap 3 (+ guard).
  [4] Local Lemma 1 (strong caps): Outward-rounded mpmath.iv Z3 CEGAR UNSAT
      (worst_err_over_sig < 1.0) for BOTH Strong Cap 0 AND Strong Cap 1 directly at pts3_exact.
  [5] Independent 160-dps exact 3D cap unfolding cross-check (60/60 forests of Strong Cap 0).
  [6] Independent 300-dps FULL CLOSED 3D POLYHEDRON Wilson spanning tree cross-check (60/60).
"""
from __future__ import annotations

import argparse
import json
import sys
import time
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path

from mpmath import iv

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

VERIFY_DIR = Path(__file__).resolve().parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import audit_r10_noncap_small_v as aud10
import verify_all as va
import verify_r8_finite_z as vr8


def sub3(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot3(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross3(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def face_edges(f):
    return {tuple(sorted((f[i], f[(i + 1) % 3]))) for i in range(3)}


def exact_det(matrix: list[list[F]]) -> F:
    m = [row[:] for row in matrix]
    d = F(1)
    for c in range(len(m)):
        p = next((i for i in range(c, len(m)) if m[i][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            m[c], m[p] = m[p], m[c]
            d = -d
        d *= m[c][c]
        for i in range(c + 1, len(m)):
            if m[i][c] != 0:
                fac = m[i][c] / m[c][c]
                m[i] = [x - fac * y for x, y in zip(m[i], m[c])]
    return d


def build_dual(faces: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    n = len(faces)
    return sorted(
        (i, j)
        for i in range(n)
        for j in range(i + 1, n)
        if len(set(faces[i]) & set(faces[j])) == 2
    )


def enumerate_spanning_trees_masks(n: int, dual: list[tuple[int, int]]) -> list[int]:
    m = len(dual)
    lap = [[F(0)] * n for _ in range(n)]
    for a, b in dual:
        lap[a][a] += 1
        lap[b][b] += 1
        lap[a][b] -= 1
        lap[b][a] -= 1
    expected = int(exact_det([row[1:] for row in lap[1:]]))

    trees: list[int] = []

    def dfs(idx: int, edges_used: int, mask: int, parent: list[int]):
        if edges_used == n - 1:
            trees.append(mask)
            return
        if edges_used + (m - idx) < n - 1:
            return
        a, b = dual[idx]
        ra = a
        while parent[ra] != ra:
            ra = parent[ra]
        rb = b
        while parent[rb] != rb:
            rb = parent[rb]
        if ra != rb:
            old_rb = parent[rb]
            parent[rb] = ra
            dfs(idx + 1, edges_used + 1, mask | (1 << idx), parent)
            parent[rb] = old_rb
        dfs(idx + 1, edges_used, mask, parent)

    dfs(0, 0, 0, list(range(n)))
    assert len(trees) == expected, f"Tree count mismatch: {len(trees)} != {expected}"
    return trees


def _iv_from_frac(f: F):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def _iv_third(P_iv, a, b, c, pa, pb, opposite=None):
    u = [P_iv[b][i] - P_iv[a][i] for i in range(3)]
    v = [P_iv[c][i] - P_iv[a][i] for i in range(3)]
    uu = u[0] * u[0] + u[1] * u[1] + u[2] * u[2]
    t = (u[0] * v[0] + u[1] * v[1] + u[2] * v[2]) / uu
    w = (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])
    h = iv.sqrt(w[0] * w[0] + w[1] * w[1] + w[2] * w[2]) / uu
    dx, dy = pb[0] - pa[0], pb[1] - pa[1]
    fx, fy = pa[0] + t * dx, pa[1] + t * dy
    left = (fx - h * dy, fy + h * dx)
    right = (fx + h * dy, fy - h * dx)
    if opposite is None:
        return left
    side = dx * (opposite[1] - pa[1]) - dy * (opposite[0] - pa[0])
    if side.a > 0:
        return right
    if side.b < 0:
        return left
    raise ValueError(f"Ambiguous side in iv_third: {side}")


def _clip_poly_rat(poly, a, b):
    dx, dy = b[0] - a[0], b[1] - a[1]
    out = []
    n = len(poly)
    for i in range(n):
        p, q = poly[i], poly[(i + 1) % n]
        sp = dx * (p[1] - a[1]) - dy * (p[0] - a[0])
        sq = dx * (q[1] - a[1]) - dy * (q[0] - a[0])
        if sp >= 0:
            out.append(p)
        if (sp > 0 and sq < 0) or (sp < 0 and sq > 0):
            t = sp / (sp - sq)
            out.append((p[0] + t * (q[0] - p[0]), p[1] + t * (q[1] - p[1])))
    return out


def _ccw_rat(tri):
    a, b, c = tri
    return tri if (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0]) > 0 else [a, c, b]


def _iv_mid_frac(x) -> F:
    sign, man, exp, _bc = x.mid._mpi_[0]
    if man == 0:
        return F(0)
    val = F(man) * (F(2) ** exp) if exp >= 0 else F(man, 1 << (-exp))
    return -val if sign else val


def certify_path_iv(P_iv, faces, path) -> tuple[bool, tuple[F, F] | None, float]:
    assert len(path) >= 2 and len(set(path)) == len(path)
    a, b, c = faces[path[0]]
    L = iv.sqrt(sum((P_iv[b][i] - P_iv[a][i]) ** 2 for i in range(3)))
    first = {a: (iv.mpf(0), iv.mpf(0)), b: (L, iv.mpf(0))}
    first[c] = _iv_third(P_iv, a, b, c, first[a], first[b])
    cur = first
    for f, g in pairwise(path):
        shared = [v for v in faces[g] if v in faces[f]]
        assert len(shared) == 2
        sa, sb = shared
        (sc,) = [v for v in faces[g] if v not in shared]
        (so,) = [v for v in faces[f] if v not in shared]
        cur = {sa: cur[sa], sb: cur[sb], sc: _iv_third(P_iv, sa, sb, sc, cur[sa], cur[sb], cur[so])}

    t1 = list(first.values())
    t2 = list(cur.values())
    p1 = _ccw_rat([(_iv_mid_frac(x), _iv_mid_frac(y)) for x, y in t1])
    p2 = _ccw_rat([(_iv_mid_frac(x), _iv_mid_frac(y)) for x, y in t2])
    poly = p1
    for i in range(3):
        poly = _clip_poly_rat(poly, p2[i], p2[(i + 1) % 3])
        if len(poly) < 3:
            return False, None, 0.0
    cx = sum(p[0] for p in poly) / len(poly)
    cy = sum(p[1] for p in poly) / len(poly)
    wx, wy = _iv_from_frac(cx), _iv_from_frac(cy)

    min_margin = float("inf")
    for tri in (t1, t2):
        signs = set()
        for i in range(3):
            ax, ay = tri[i]
            bx, by = tri[(i + 1) % 3]
            s = (bx - ax) * (wy - ay) - (by - ay) * (wx - ax)
            if s.a > 0:
                signs.add(True)
                min_margin = min(min_margin, float(s.a))
            elif s.b < 0:
                signs.add(False)
                min_margin = min(min_margin, float(-s.b))
            else:
                return False, None, 0.0
        if len(signs) != 1:
            return False, None, 0.0
    return True, (cx, cy), min_margin


def verify_70v(json_path: Path, n_wilson: int = 60, wilson_dps: int = 300) -> dict:
    t0 = time.time()
    d = json.loads(json_path.read_text(encoding="utf-8"))
    print(f"\n======================================================================")
    print(f"  STANDALONE ZERO-TRUST VERIFIER (70v ZERO-DEG-3 FINITE-Z): {json_path.name}")
    print(f"======================================================================", flush=True)

    pts3 = [tuple(va.parse_frac(c) for c in pt) for pt in d["pts3_exact"]]
    faces3 = [tuple(int(i) for i in f) for f in d["faces"]]
    cell_vertices = [list(map(int, cv)) for cv in d["cell_vertices"]]
    cell_faces = [list(map(int, cf)) for cf in d["cell_faces"]]

    # [1] Closed 3D manifold & strict convexity
    m3 = vr8.verify_closed_3d_exact(pts3, faces3)
    assert m3["V"] == 70 and m3["E"] == 204 and m3["F"] == 136
    assert m3["min_deg"] == 4 and m3["num_deg3"] == 0
    assert m3["halfspace_checks"] == 9112
    print(f"  [1] Closed 3D Manifold: V={m3['V']}, E={m3['E']}, F={m3['F']}, Euler=2, "
          f"min_deg={m3['min_deg']}, num_deg3={m3['num_deg3']}", flush=True)
    print(f"      ALL {m3['halfspace_checks']:,} exact LCM-integer strict 3D half-spaces < 0 PASSED! ({m3['time_s']}s)", flush=True)

    # [2] 4-cap partition, disjoint seams, exact congruence
    assert len(cell_faces) == 4 and len(cell_vertices) == 4
    assert sorted(f for cf in cell_faces for f in cf) == list(range(136))
    assert [len(cf) for cf in cell_faces] == [51, 51, 17, 17]
    assert [len(cv) for cv in cell_vertices] == [28, 28, 11, 11]
    face_owner = {f: ci for ci, cf in enumerate(cell_faces) for f in cf}
    edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, f in enumerate(faces3):
        for e in face_edges(f):
            edge_faces.setdefault(e, []).append(fi)
    seams = {e for e, fl in edge_faces.items() if face_owner[fl[0]] != face_owner[fl[1]]}
    assert seams == {(i, j) for i in range(4) for j in range(i + 1, 4)}
    for cA, cB in ((0, 1), (2, 3)):
        vA = [pts3[v] for v in cell_vertices[cA]]
        vB = [pts3[v] for v in cell_vertices[cB]]
        for i in range(len(vA)):
            for j in range(i + 1, len(vA)):
                dA = sub3(vA[i], vA[j])
                dB = sub3(vB[i], vB[j])
                assert dot3(dA, dA) == dot3(dB, dB)
        detA = dot3(cross3(sub3(vA[1], vA[0]), sub3(vA[2], vA[0])), sub3(vA[3], vA[0]))
        detB = dot3(cross3(sub3(vB[1], vB[0]), sub3(vB[2], vB[0])), sub3(vB[3], vB[0]))
        assert detA == detB and detA != 0
    print("  [2] 4-cap tetrahedron partition (6 seams, 51+51+17+17 faces) & exact Euclidean congruence PASSED!", flush=True)

    # [3] Local Lemma 2: Weak caps + guards
    wcerts = d["weak_cap_certificates"]
    designated_seams = set()
    for wcell, scell in ((2, 0), (3, 1)):
        wc = wcerts[f"cell_{wcell}"]
        ids = cell_vertices[wcell]
        cap_fids = cell_faces[wcell]
        seam = tuple(sorted(ids[:2]))
        assert seam in seams and seam not in designated_seams
        designated_seams.add(seam)
        guard_fids = [f for f in cell_faces[scell] if seam in face_edges(faces3[f])]
        assert len(guard_fids) == 1
        gfid = guard_fids[0]
        tip = (set(faces3[gfid]) - set(seam)).pop()
        assert tip not in ids
        order = [*ids, tip]
        imap = {v: i for i, v in enumerate(order)}
        local_faces = [tuple(imap[v] for v in faces3[f]) for f in [*cap_fids, gfid]]
        local_pts = [pts3[v] for v in order]

        dual = build_dual(local_faces)
        assert len(local_faces) == 18 and len(dual) == 25
        trees = enumerate_spanning_trees_masks(18, dual)
        assert len(trees) == 63800
        eidx = {e: i for i, e in enumerate(dual)}

        cdps = int(wc["cert_dps"])
        iv.dps = cdps
        P_iv = [tuple(_iv_from_frac(c) for c in pt) for pt in local_pts]
        path_masks = []
        min_margin = float("inf")
        for path in wc["proof_paths"]:
            ok, _witness, margin = certify_path_iv(P_iv, local_faces, path)
            assert ok, f"Weak cap {wcell} path failed iv certification: {path}"
            min_margin = min(min_margin, margin)
            pm = 0
            for a, b in pairwise(path):
                e = (a, b) if a < b else (b, a)
                pm |= 1 << eidx[e]
            path_masks.append(pm)
        uncovered = sum(1 for t in trees if not any((t & pm) == pm for pm in path_masks))
        assert uncovered == 0, f"Weak cap {wcell} has {uncovered} uncovered trees!"
        print(f"  [3] Weak cap {wcell} (seam={seam}, guard=f{gfid}): ALL {len(path_masks)} paths certified ({cdps}-dps mpmath.iv, "
              f"min_margin={min_margin:.3e}), 0/{len(trees)} spanning trees uncovered!", flush=True)

    # [4] Local Lemma 1: Strong caps 0 & 1
    scerts = d["strong_cap_certificates"]
    cap0_samples = None
    for scell in (0, 1):
        sc = scerts[f"cell_{scell}"]
        sdps = int(sc["dps"])
        ids = cell_vertices[scell]
        imap = {v: i for i, v in enumerate(ids)}
        Q_sc = [pts3[v] for v in ids]
        F_sc = [tuple(imap[v] for v in faces3[f]) for f in cell_faces[scell]]
        t_sc = time.time()
        cert = vr8.ExactR8Certifier(Q_sc, F_sc, n_rim=3, dps=sdps)
        res = vr8.solve_z3_1piece_iv(
            cert, allow_fans=True, max_iters=600, verbose=False, label=f"Verify_Strong_{scell}",
            hint_edge_clauses=sc.get("iv_edges"), hint_fan_clauses=sc.get("iv_fans"),
        )
        assert res["status"] == "UNSAT" and res["worst_err_over_sig"] < 1.0
        print(f"  [4] Strong cap {scell} ({sdps}-dps mpmath.iv Z3 CEGAR): UNSAT! "
              f"it={res['iters']}, e={res['edge_clauses']}, f={res['fan_clauses']}, "
              f"wr={res['worst_err_over_sig']:.4f}, t={time.time()-t_sc:.2f}s", flush=True)
        if scell == 0:
            cap0_samples = list(res["sample_forests"][:30])
            if len(cap0_samples) < 60:
                cap0_samples.extend(vr8.sample_random_valid_forests(cert, 60 - len(cap0_samples), seed=70004))
            Q0_cap, F0_cap = Q_sc, F_sc

    # [5] 160-dps Strong Cap 0 cross-check
    xchk = vr8.verify_exact_3d_unfolding_overlaps(Q0_cap, F0_cap, cap0_samples[:60], dps=160)
    assert xchk["passed"] == xchk["tested"] == 60
    print(f"  [5] Independent 160-dps Strong Cap 0 exact 3D cross-check: {xchk['passed']}/{xchk['tested']} PASSED "
          f"(min_area={xchk['min_overlap_area_str']})!", flush=True)

    # [6] 300-dps FULL CLOSED 3D POLYHEDRON Wilson cross-check
    wres_full = aud10.check_300dps_full_closed_polyhedron_wilson(pts3, faces3, n_trees=n_wilson, dps=wilson_dps, seed=20261212)
    assert wres_full["passed"] == wres_full["tested"] == n_wilson
    print(f"  [6] Independent {wilson_dps}-dps FULL CLOSED 3D POLYHEDRON Wilson cross-check: "
          f"{wres_full['passed']}/{wres_full['tested']} PASSED (min_area={wres_full['min_overlap_area_str']}, t={wres_full['time_s']}s)!", flush=True)

    print(f"\nALL ZERO-TRUST CHECKS PASSED for {json_path.name} in {time.time()-t0:.1f}s!", flush=True)
    return {"file": json_path.name, "status": "ALL CHECKS PASSED"}


if __name__ == "__main__":
    default_json = VERIFY_DIR.parent / "examples" / "champions" / "polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json"
    ap = argparse.ArgumentParser()
    ap.add_argument("path", nargs="?", type=Path, default=default_json)
    ap.add_argument("--n-wilson", type=int, default=60)
    args = ap.parse_args()
    verify_70v(args.path.resolve(), n_wilson=args.n_wilson)
