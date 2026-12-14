#!/usr/bin/env python3
"""
Standalone, 100% Exact-Fraction Verifier for Dürer Conjecture Counterexamples.

Zero float64 screening anywhere in topology, strict convexity/concavity, Gaussian
curvature, 3D half-spaces, or Z3 CEGAR cut-forest proofs.

Dependencies:
  - `--quick` mode: Python 3.10+ standard library ONLY (zero third-party packages).
  - `--full`  mode: Python 3.10+ standard library + `z3-solver`.

Supports all three object types in `examples/`:
  1. Strictly convex open caps (P, Z, faces) — checks valid CCW triangulated disk
     (V - E + F = 1), strict interior edge concavity, ALL F*(V-3) global strict
     concavity inequalities, exact Gaussian curvatures kappa_z > 0, and (in --full)
     exact Fraction Z3 CEGAR UNSAT over all rim-rooted cut forests.
  2. Abstract flat caps (P, kappas, faces) — checks valid CCW triangulated disk,
     exact positive Gaussian curvatures kappa_z > 0, and (in --full) exact Fraction
     Z3 CEGAR UNSAT.
  3. Closed 3D strictly convex polyhedra (closed_3d_s1 + top_cap + bot_cap) — checks
     closed orientable triangulated manifold (V - E + F = 2), ALL F*(V-3) exact 3D
     strict half-space inequalities, exact cap-to-3D coordinate consistency, full
     exact concavity on top_cap and bot_cap, and (in --full) exact Fraction Z3 CEGAR
     UNSAT on top_cap and bot_cap (plus optional --with-2piece split verification).

Usage:
  python verify/verify_all.py --quick
  python verify/verify_all.py --quick --write-catalog catalog.json
  python verify/verify_all.py --full examples/champions/cap_28v_3rim_stacked.json
"""

from __future__ import annotations

import argparse
import json
import math
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path
from typing import Any

# Allow arbitrarily large exact integers in JSON / Fraction conversions
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# ---------------------------------------------------------------------------
# Exact 2D / 3D Fraction Vector Primitives
# ---------------------------------------------------------------------------

def sub2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> tuple[Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1])


def dot2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * b[0] + a[1] * b[1]


def det2(a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return a[0] * b[1] - a[1] * b[0]


def add3(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def scale3(
    s: Fraction,
    a: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (s * a[0], s * a[1], s * a[2])


def sub3(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dot3(
    a: tuple[Fraction, Fraction, Fraction],
    b: tuple[Fraction, Fraction, Fraction],
) -> Fraction:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross3(
    u: tuple[Fraction, Fraction, Fraction],
    v: tuple[Fraction, Fraction, Fraction],
) -> tuple[Fraction, Fraction, Fraction]:
    return (
        u[1] * v[2] - u[2] * v[1],
        u[2] * v[0] - u[0] * v[2],
        u[0] * v[1] - u[1] * v[0],
    )


# ---------------------------------------------------------------------------
# Overflow/Underflow-Safe High-Precision Metric Helpers from Exact Fractions
# ---------------------------------------------------------------------------

LOG10_2 = math.log10(2.0)


def frac_log10(f: Fraction) -> float:
    """Compute log10(f) accurately for any positive Fraction (even 10^-500 to 10^+500)."""
    assert f > 0, f"Expected positive Fraction, got {f}"
    n = f.numerator
    d = f.denominator
    shift = n.bit_length() - d.bit_length()
    if shift >= 0:
        mant = float(n) / float(d << shift) if n.bit_length() < 900 else float(n >> (n.bit_length() - 60)) / float(d >> max(0, d.bit_length() - 60))
        if n.bit_length() >= 900:
            # Exact shift-corrected ratio using top 60 bits of n and d
            nb = n.bit_length()
            db = d.bit_length()
            k = 60
            n_top = n >> max(0, nb - k)
            d_top = d >> max(0, db - k)
            n_top_b = n_top.bit_length()
            d_top_b = d_top.bit_length()
            val = float(n_top) / float(d_top)
            exp2 = (nb - n_top_b) - (db - d_top_b)
            return math.log10(val) + exp2 * LOG10_2
        return math.log10(mant) + shift * LOG10_2
    else:
        s = -shift
        if d.bit_length() >= 900 or (n.bit_length() + s) >= 900:
            nb = n.bit_length()
            db = d.bit_length()
            k = 60
            n_top = n >> max(0, nb - k)
            d_top = d >> max(0, db - k)
            n_top_b = n_top.bit_length()
            d_top_b = d_top.bit_length()
            val = float(n_top) / float(d_top)
            exp2 = (nb - n_top_b) - (db - d_top_b)
            return math.log10(val) + exp2 * LOG10_2
        mant = float(n << s) / float(d)
        return math.log10(mant) + shift * LOG10_2


def frac_to_float_approx(f: Fraction) -> float:
    """Safe float conversion for arbitrary-magnitude Fractions."""
    if f == 0:
        return 0.0
    sign = -1.0 if f < 0 else 1.0
    lg = frac_log10(abs(f))
    if lg < -305.0:
        return 0.0
    if lg > 305.0:
        return sign * float("inf")
    return sign * (10.0 ** lg)


def exact_angle_deg(
    u: tuple[Fraction, Fraction],
    v: tuple[Fraction, Fraction],
) -> float:
    """Compute angle in degrees between two exact 2D Fraction vectors without cancellation."""
    dp = dot2(u, v)
    cr = abs(det2(u, v))
    if cr == 0:
        return 0.0 if dp > 0 else 180.0
    if dp == 0:
        return 90.0
    # Compute ratio |cr / dp| using exact log10 so even 2^-200 vectors keep full precision
    lg_ratio = frac_log10(cr) - frac_log10(abs(dp))
    if lg_ratio > 20.0:
        ang = 90.0
    elif lg_ratio < -20.0:
        ratio = 10.0 ** lg_ratio
        ang = math.degrees(ratio) if dp > 0 else 180.0 - math.degrees(ratio)
    else:
        ratio = 10.0 ** lg_ratio
        ang = math.degrees(math.atan2(ratio, 1.0 if dp > 0 else -1.0))
    return ang


def _exact_feature_size_sq_2d(
    P: list[tuple[Fraction, Fraction]],
    faces: list[tuple[int, int, int]],
) -> Fraction:
    """
    100% exact Fraction minimum squared Euclidean distance between any vertex v
    and any non-incident edge segment (u, w) in 2D. Uses exact LCM integer scaling
    and exact integer bounding-box pruning (zero floating-point screening).
    """
    n = len(P)
    L = 1
    for x, y in P:
        L = math.lcm(L, x.denominator, y.denominator)
    I = [(int(x * L), int(y * L)) for x, y in P]

    edges_set: set[tuple[int, int]] = set()
    for a, b, c in faces:
        for u, w in ((a, b), (b, c), (c, a)):
            edges_set.add((u, w) if u < w else (w, u))
    edges = sorted(edges_set)

    best_num: int | None = None
    best_den = 1

    def update_seg(vx: int, vy: int, ax: int, ay: int, bx: int, by: int) -> None:
        nonlocal best_num, best_den
        dx = bx - ax
        dy = by - ay
        l2 = dx * dx + dy * dy
        apx = vx - ax
        apy = vy - ay
        t_num = apx * dx + apy * dy
        if t_num <= 0:
            num, den = apx * apx + apy * apy, 1
        elif t_num >= l2:
            bpx = vx - bx
            bpy = vy - by
            num, den = bpx * bpx + bpy * bpy, 1
        else:
            cr = apx * dy - apy * dx
            num, den = cr * cr, l2
        if best_num is None or num * best_den < best_num * den:
            best_num = num
            best_den = den

    for a, b, c in faces:
        pa, pb, pc = I[a], I[b], I[c]
        update_seg(pa[0], pa[1], pb[0], pb[1], pc[0], pc[1])
        update_seg(pb[0], pb[1], pc[0], pc[1], pa[0], pa[1])
        update_seg(pc[0], pc[1], pa[0], pa[1], pb[0], pb[1])

    assert best_num is not None and best_num > 0

    for u, w in edges:
        ax, ay = I[u]
        bx, by = I[w]
        min_x = ax if ax < bx else bx
        max_x = bx if ax < bx else ax
        min_y = ay if ay < by else by
        max_y = by if ay < by else ay
        dx = bx - ax
        dy = by - ay
        l2 = dx * dx + dy * dy
        for v in range(n):
            if v == u or v == w:
                continue
            vx, vy = I[v]
            bx_d = min_x - vx if vx < min_x else (vx - max_x if vx > max_x else 0)
            by_d = min_y - vy if vy < min_y else (vy - max_y if vy > max_y else 0)
            if (bx_d * bx_d + by_d * by_d) * best_den >= best_num:
                continue
            apx = vx - ax
            apy = vy - ay
            t_num = apx * dx + apy * dy
            if t_num <= 0:
                num, den = apx * apx + apy * apy, 1
            elif t_num >= l2:
                bpx = vx - bx
                bpy = vy - by
                num, den = bpx * bpx + bpy * bpy, 1
            else:
                cr = apx * dy - apy * dx
                num, den = cr * cr, l2
            if num * best_den < best_num * den:
                best_num = num
                best_den = den

    return Fraction(best_num, best_den * L * L)


def _exact_feature_size_sq_3d(
    Q: list[tuple[Fraction, Fraction, Fraction]],
    faces: list[tuple[int, int, int]],
) -> tuple[Fraction, Fraction]:
    """
    100% exact Fraction minimum squared Euclidean distance between any vertex v
    and any non-incident edge segment (u, w) in 3D, together with exact 3D
    diameter squared (using exact LCM integer scaling + bounding-box pruning).
    """
    n = len(Q)
    L = 1
    for x, y, z in Q:
        L = math.lcm(L, x.denominator, y.denominator, z.denominator)
    I = [(int(x * L), int(y * L), int(z * L)) for x, y, z in Q]

    edges_set: set[tuple[int, int]] = set()
    for a, b, c in faces:
        for u, w in ((a, b), (b, c), (c, a)):
            edges_set.add((u, w) if u < w else (w, u))
    edges = sorted(edges_set)

    cx = sum(p[0] for p in I) // n
    cy = sum(p[1] for p in I) // n
    cz = sum(p[2] for p in I) // n
    radii_sq = [(p[0] - cx) ** 2 + (p[1] - cy) ** 2 + (p[2] - cz) ** 2 for p in I]
    order = sorted(range(n), key=lambda idx: radii_sq[idx], reverse=True)
    diam_sq_int = 0
    for a_pos in range(n):
        i = order[a_pos]
        ri2 = radii_sq[i]
        pi = I[i]
        if 4 * ri2 <= diam_sq_int:
            break
        px, py, pz = pi
        for b_pos in range(a_pos + 1, n):
            j = order[b_pos]
            rj2 = radii_sq[j]
            rem = diam_sq_int - ri2 - rj2
            if rem >= 0 and rem * rem >= 4 * ri2 * rj2:
                break
            qx, qy, qz = I[j]
            d2 = (px - qx) ** 2 + (py - qy) ** 2 + (pz - qz) ** 2
            if d2 > diam_sq_int:
                diam_sq_int = d2
    assert diam_sq_int > 0

    best_num: int | None = None
    best_den = 1

    def update_seg(
        vx: int, vy: int, vz: int,
        ax: int, ay: int, az: int,
        bx: int, by: int, bz: int,
    ) -> None:
        nonlocal best_num, best_den
        dx = bx - ax
        dy = by - ay
        dz = bz - az
        l2 = dx * dx + dy * dy + dz * dz
        apx = vx - ax
        apy = vy - ay
        apz = vz - az
        t_num = apx * dx + apy * dy + apz * dz
        if t_num <= 0:
            num, den = apx * apx + apy * apy + apz * apz, 1
        elif t_num >= l2:
            bpx = vx - bx
            bpy = vy - by
            bpz = vz - bz
            num, den = bpx * bpx + bpy * bpy + bpz * bpz, 1
        else:
            cx_ = apy * dz - apz * dy
            cy_ = apz * dx - apx * dz
            cz_ = apx * dy - apy * dx
            num, den = cx_ * cx_ + cy_ * cy_ + cz_ * cz_, l2
        if best_num is None or num * best_den < best_num * den:
            best_num = num
            best_den = den

    for a, b, c in faces:
        pa, pb, pc = I[a], I[b], I[c]
        update_seg(pa[0], pa[1], pa[2], pb[0], pb[1], pb[2], pc[0], pc[1], pc[2])
        update_seg(pb[0], pb[1], pb[2], pc[0], pc[1], pc[2], pa[0], pa[1], pa[2])
        update_seg(pc[0], pc[1], pc[2], pa[0], pa[1], pa[2], pb[0], pb[1], pb[2])

    assert best_num is not None and best_num > 0

    if n > 250:
        import bisect
        xs_sorted = sorted((I[v][0], v) for v in range(n))
        x_vals = [t[0] for t in xs_sorted]
        for u, w in edges:
            ax, ay, az = I[u]
            bx, by, bz = I[w]
            min_x, max_x = (ax, bx) if ax < bx else (bx, ax)
            min_y, max_y = (ay, by) if ay < by else (by, ay)
            min_z, max_z = (az, bz) if az < bz else (bz, az)
            dx, dy, dz = bx - ax, by - ay, bz - az
            l2 = dx * dx + dy * dy + dz * dz
            r_bound = math.isqrt(best_num // best_den) + 1
            lo_idx = bisect.bisect_left(x_vals, min_x - r_bound)
            hi_idx = bisect.bisect_right(x_vals, max_x + r_bound)
            for pos in range(lo_idx, hi_idx):
                v = xs_sorted[pos][1]
                if v == u or v == w:
                    continue
                vx, vy, vz = I[v]
                bx_d = min_x - vx if vx < min_x else (vx - max_x if vx > max_x else 0)
                by_d = min_y - vy if vy < min_y else (vy - max_y if vy > max_y else 0)
                bz_d = min_z - vz if vz < min_z else (vz - max_z if vz > max_z else 0)
                if (bx_d * bx_d + by_d * by_d + bz_d * bz_d) * best_den >= best_num:
                    continue
                apx, apy, apz = vx - ax, vy - ay, vz - az
                t_num = apx * dx + apy * dy + apz * dz
                if t_num <= 0:
                    num, den = apx * apx + apy * apy + apz * apz, 1
                elif t_num >= l2:
                    bpx, bpy, bpz = vx - bx, vy - by, vz - bz
                    num, den = bpx * bpx + bpy * bpy + bpz * bpz, 1
                else:
                    cx_ = apy * dz - apz * dy
                    cy_ = apz * dx - apx * dz
                    cz_ = apx * dy - apy * dx
                    num, den = cx_ * cx_ + cy_ * cy_ + cz_ * cz_, l2
                if num * best_den < best_num * den:
                    best_num = num
                    best_den = den
    else:
        for u, w in edges:
            ax, ay, az = I[u]
            bx, by, bz = I[w]
            min_x, max_x = (ax, bx) if ax < bx else (bx, ax)
            min_y, max_y = (ay, by) if ay < by else (by, ay)
            min_z, max_z = (az, bz) if az < bz else (bz, az)
            dx, dy, dz = bx - ax, by - ay, bz - az
            l2 = dx * dx + dy * dy + dz * dz
            for v in range(n):
                if v == u or v == w:
                    continue
                vx, vy, vz = I[v]
                bx_d = min_x - vx if vx < min_x else (vx - max_x if vx > max_x else 0)
                by_d = min_y - vy if vy < min_y else (vy - max_y if vy > max_y else 0)
                bz_d = min_z - vz if vz < min_z else (vz - max_z if vz > max_z else 0)
                if (bx_d * bx_d + by_d * by_d + bz_d * bz_d) * best_den >= best_num:
                    continue
                apx, apy, apz = vx - ax, vy - ay, vz - az
                t_num = apx * dx + apy * dy + apz * dz
                if t_num <= 0:
                    num, den = apx * apx + apy * apy + apz * apz, 1
                elif t_num >= l2:
                    bpx, bpy, bpz = vx - bx, vy - by, vz - bz
                    num, den = bpx * bpx + bpy * bpy + bpz * bpz, 1
                else:
                    cx_ = apy * dz - apz * dy
                    cy_ = apz * dx - apx * dz
                    cz_ = apx * dy - apy * dx
                    num, den = cx_ * cx_ + cy_ * cy_ + cz_ * cz_, l2
                if num * best_den < best_num * den:
                    best_num = num
                    best_den = den

    L2 = L * L
    return Fraction(best_num, best_den * L2), Fraction(diam_sq_int, L2)


def exact_angle_3d_deg(
    u: tuple[Fraction, Fraction, Fraction],
    v: tuple[Fraction, Fraction, Fraction],
) -> float:
    """Compute angle in degrees between two exact 3D Fraction vectors without cancellation."""
    dp = dot3(u, v)
    cr = cross3(u, v)
    cr_sq = dot3(cr, cr)
    if cr_sq == 0:
        return 0.0 if dp > 0 else 180.0
    if dp == 0:
        return 90.0
    lg_ratio = 0.5 * frac_log10(cr_sq) - frac_log10(abs(dp))
    if lg_ratio > 20.0:
        ang = 90.0
    elif lg_ratio < -20.0:
        ratio = 10.0 ** lg_ratio
        ang = math.degrees(ratio) if dp > 0 else 180.0 - math.degrees(ratio)
    else:
        ratio = 10.0 ** lg_ratio
        ang = math.degrees(math.atan2(ratio, 1.0 if dp > 0 else -1.0))
    return ang


def check_exact_3d_halfspaces_lcm(
    pts3: list[tuple[Fraction, Fraction, Fraction]],
    faces3: list[tuple[int, int, int]],
) -> int:
    """
    Verify ALL F * (V - 3) exact 3D strict half-space inequalities n_f . (p_v - p_a) < 0
    using exact arbitrary-precision LCM integer arithmetic (ZERO float64 / ZERO rounding).
    """
    V = len(pts3)
    L = math.lcm(*(c.denominator for pt in pts3 for c in pt))
    px = [int(pt[0] * L) for pt in pts3]
    py = [int(pt[1] * L) for pt in pts3]
    pz = [int(pt[2] * L) for pt in pts3]
    checks = 0
    for fi, (a, b, c) in enumerate(faces3):
        ax, ay, az = px[a], py[a], pz[a]
        ux, uy, uz = px[b] - ax, py[b] - ay, pz[b] - az
        vx, vy, vz = px[c] - ax, py[c] - ay, pz[c] - az
        nx = uy * vz - uz * vy
        ny = uz * vx - ux * vz
        nz = ux * vy - uy * vx
        if nx == 0 and ny == 0 and nz == 0:
            raise AssertionError(f"Collinear 3D face {fi}")
        rhs = nx * ax + ny * ay + nz * az
        for vi in range(V):
            if vi == a or vi == b or vi == c:
                continue
            if not (nx * px[vi] + ny * py[vi] + nz * pz[vi] < rhs):
                raise AssertionError(f"3D strict convexity failed at face {fi}, vertex {vi}")
            checks += 1
    return checks


def is_purely_stacked(n: int, n_rim: int, faces: list[tuple[int, int, int]]) -> bool:
    """
    Check if a triangulated cap is purely stacked: iteratively peel interior
    degree-3 vertices (replacing their 3 incident triangles by the enclosing triangle)
    until no interior vertices remain.
    """
    active_faces = set(faces)
    interior = set(range(n_rim, n))
    while interior:
        # Build incidence map for interior vertices
        inc: dict[int, list[tuple[int, int, int]]] = {v: [] for v in interior}
        for f in active_faces:
            for v in f:
                if v in inc:
                    inc[v].append(f)
        peeled = None
        for v, flist in inc.items():
            if len(flist) == 3:
                peeled = (v, flist)
                break
        if peeled is None:
            return False
        v, flist = peeled
        # Collect the 3 boundary edges opposite v to form the enclosing CCW triangle
        opp_edges: dict[int, int] = {}
        for a, b, c in flist:
            if a == v:
                opp_edges[b] = c
            elif b == v:
                opp_edges[c] = a
            else:
                opp_edges[a] = b
        start = next(iter(opp_edges))
        u1 = start
        u2 = opp_edges[u1]
        u3 = opp_edges[u2]
        if opp_edges.get(u3) != u1:
            return False
        for f in flist:
            active_faces.remove(f)
        active_faces.add((u1, u2, u3))
        interior.remove(v)
    return True


def parse_frac(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(str(x))


# ---------------------------------------------------------------------------
# Unified JSON Loader (handles all schemas across Rounds 0-6)
# ---------------------------------------------------------------------------

def load_cap_dict(d: dict[str, Any]) -> dict[str, Any]:
    """Normalize any open-cap JSON dict into a canonical exact-Fraction representation."""
    z_geom: list[Fraction] | None = None
    if "verts" in d and "denom_P" in d:
        # Barish 71v integer-dyadic format
        dp = int(d["denom_P"])
        dz = int(d["denom_Z"])
        verts = d["verts"]
        P = [(Fraction(int(v["X"]), 1 << dp), Fraction(int(v["Y"]), 1 << dp)) for v in verts]
        Z = [Fraction(int(v["H"]), 1 << dz) for v in verts]
        kappas_given = None
        n_rim = sum(1 for v in verts if v.get("kind") == "corner")
    else:
        p_raw = d.get("P_exact") or d.get("P") or d.get("P_str")
        if p_raw is None:
            raise ValueError("Missing 2D coordinates (expected P_exact, P, P_str, or verts)")
        P = [(parse_frac(x), parse_frac(y)) for x, y in p_raw]

        z_raw = d.get("Z_exact") or d.get("Z") or d.get("Z_str")
        zg_raw = d.get("Z_geom_exact")
        k_raw = d.get("kappas_exact") or d.get("kappa_str")
        Z = [parse_frac(z) for z in z_raw] if z_raw is not None else None
        z_geom = [parse_frac(z) for z in zg_raw] if zg_raw is not None else None
        kappas_given = [parse_frac(k) for k in k_raw] if k_raw is not None else None
        if Z is None and kappas_given is None:
            raise ValueError("Missing heights Z or curvatures kappas")
        n_rim = int(d.get("n_rim", 3))

    faces = [tuple(int(i) for i in f) for f in d["faces"]]

    # Extract optional hub_spec
    hub_spec = None
    if "hub_spec" in d and d["hub_spec"] is not None:
        hub_spec = [(int(v), (int(e1[0]), int(e1[1])), (int(e2[0]), int(e2[1]))) for v, e1, e2 in d["hub_spec"]]
    elif "hub" in d and "f_face" in d and "fp_face" in d:
        hub = int(d["hub"])
        f1 = [int(x) for x in d["f_face"]]
        f2 = [int(x) for x in d["fp_face"]]
        # Convert CCW face triples around hub to spoke pairs (a1, a2), (b1, b2)
        def face_to_spoke_pair(face_set: set[int]) -> tuple[int, int]:
            for a, b, c in faces:
                if {a, b, c} == face_set:
                    if a == hub:
                        return (b, c)
                    if b == hub:
                        return (c, a)
                    return (a, b)
            raise ValueError(f"Face {face_set} not found in faces")
        hub_spec = [(hub, face_to_spoke_pair(set(f1)), face_to_spoke_pair(set(f2)))]

    # Determine natural default Z3 verification mode from metadata
    has_mode_b_claim = (
        isinstance(d.get("mode_B_exact_z3"), dict)
        or isinstance(d.get("z3_1piece_modeB"), dict)
        or "Mode B" in str(d.get("architecture", ""))
        or z_geom is not None
    )
    has_pure_edge_claim = (
        d.get("cdcl_mode") == "A"
        or isinstance(d.get("z3_global_modeA"), dict)
        or (isinstance(d.get("z3_results"), dict) and "mode_A_pure_edgeScore" in d["z3_results"])
        or (isinstance(d.get("audit"), dict) and ("z3_pure_exact" in d["audit"] or d["audit"].get("status") == "UNSAT"))
        or (Z is None and hub_spec is None and not has_mode_b_claim)
    )
    if hub_spec is not None:
        default_mode = "A"
    elif has_pure_edge_claim:
        default_mode = "A"  # empty hub_spec -> pure edgeScore UNSAT
    else:
        default_mode = "B"

    return {
        "kind": "convex_cap" if Z is not None else "abstract_cap",
        "P": P,
        "Z": Z,
        "Z_geom": z_geom,
        "kappas_given": kappas_given,
        "faces": faces,
        "n_rim": n_rim,
        "hub_spec": hub_spec,
        "default_mode": default_mode,
        "name": d.get("name", ""),
    }


# ---------------------------------------------------------------------------
# Exact Cap Geometry, Concavity, Curvature, and Metric Verification
# ---------------------------------------------------------------------------

def check_cap_exact(cap: dict[str, Any]) -> dict[str, Any]:
    """
    100% exact Fraction verification of an open cap (convex or abstract).
    Returns exact kappas, CCW fans, and comprehensive exact metrics.
    """
    P: list[tuple[Fraction, Fraction]] = cap["P"]
    Z: list[Fraction] | None = cap["Z"]
    kappas_given: list[Fraction] | None = cap["kappas_given"]
    faces: list[tuple[int, int, int]] = cap["faces"]
    n_rim: int = cap["n_rim"]
    n = len(P)

    # 1. Exact CCW face orientation & directed edge manifoldness
    edge_left: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(faces):
        if len({a, b, c}) != 3:
            raise AssertionError(f"Degenerate face {fi}: {(a, b, c)}")
        if det2(sub2(P[b], P[a]), sub2(P[c], P[a])) <= 0:
            raise AssertionError(f"Face {fi} {(a, b, c)} is not strictly CCW")
        for u, v in ((a, b), (b, c), (c, a)):
            if (u, v) in edge_left:
                raise AssertionError(f"Duplicate directed edge {(u, v)}")
            edge_left[(u, v)] = fi

    bdry = {(u, v) for (u, v) in edge_left if (v, u) not in edge_left}
    # Verify boundary is a single simple cycle on {0, ..., n_rim - 1}
    if len(bdry) != n_rim:
        raise AssertionError(f"Expected {n_rim} boundary edges, found {len(bdry)}")
    bdry_next: dict[int, int] = {}
    for u, v in bdry:
        if u >= n_rim or v >= n_rim:
            raise AssertionError(f"Boundary edge {(u, v)} touches non-rim vertex (n_rim={n_rim})")
        if u in bdry_next:
            raise AssertionError(f"Non-manifold boundary at vertex {u}")
        bdry_next[u] = v
    cur = 0
    seen_rim = []
    for _ in range(n_rim):
        seen_rim.append(cur)
        cur = bdry_next[cur]
    if cur != 0 or len(set(seen_rim)) != n_rim:
        raise AssertionError(f"Boundary is not a single cycle on 0..{n_rim-1}")
    # Verify boundary rim polygon is strictly convex in 2D
    for idx_r in range(n_rim):
        r_prev = seen_rim[(idx_r - 1) % n_rim]
        r_curr = seen_rim[idx_r]
        r_next = seen_rim[(idx_r + 1) % n_rim]
        if det2(sub2(P[r_curr], P[r_prev]), sub2(P[r_next], P[r_curr])) <= 0:
            raise AssertionError(f"Non-convex boundary rim at vertex {r_curr}")

    E = (len(edge_left) + len(bdry)) // 2
    F = len(faces)
    if n - E + F != 1:
        raise AssertionError(f"Euler characteristic != 1: V={n}, E={E}, F={F}")

    # 2. Convex lift checks (if Z is provided, or optional Z_geom for abstract caps)
    concavity_pairs_checked = 0
    geom_concavity_pairs_checked = 0
    z_lift = Z if Z is not None else cap.get("Z_geom")
    if z_lift is not None:
        grads: list[tuple[Fraction, Fraction]] = []
        for a, b, c in faces:
            d1 = sub2(P[b], P[a])
            d2 = sub2(P[c], P[a])
            h1 = z_lift[b] - z_lift[a]
            h2 = z_lift[c] - z_lift[a]
            D = det2(d1, d2)
            grads.append(((h1 * d2[1] - h2 * d1[1]) / D, (h2 * d1[0] - h1 * d2[0]) / D))

        # Local strict interior edge concavity
        for (u, v), fL in edge_left.items():
            if (v, u) in edge_left and u < v:
                fR = edge_left[(v, u)]
                d = sub2(P[v], P[u])
                fold = dot2(sub2(grads[fL], grads[fR]), (-d[1], d[0]))
                if fold >= 0:
                    raise AssertionError(f"Non-concave interior edge {(u, v)}: fold={fold}")

        # Global strict concavity: ALL F * (V - 3) face-vertex pairs via exact LCM integer math!
        Lp = math.lcm(*(c.denominator for pt in P for c in pt))
        Lz = math.lcm(*(z.denominator for z in z_lift))
        px = [int(pt[0] * Lp) for pt in P]
        py = [int(pt[1] * Lp) for pt in P]
        pz = [int(z * Lz) for z in z_lift]
        pairs_checked = 0
        for fi, (a, b, c) in enumerate(faces):
            ax, ay, az = px[a], py[a], pz[a]
            ux, uy, uz = px[b] - ax, py[b] - ay, pz[b] - az
            vx, vy, vz = px[c] - ax, py[c] - ay, pz[c] - az
            nx = uy * vz - uz * vy
            ny = uz * vx - ux * vz
            nz = ux * vy - uy * vx  # strictly > 0 because face is CCW
            assert nz > 0
            rhs = nx * ax + ny * ay + nz * az
            for w in range(n):
                if w == a or w == b or w == c:
                    continue
                if not (nx * px[w] + ny * py[w] + nz * pz[w] < rhs):
                    raise AssertionError(f"Global strict concavity violated at face {fi}, vertex {w}")
                pairs_checked += 1

        if Z is not None:
            concavity_pairs_checked = pairs_checked
            # Exact Gaussian curvatures kappa_z = (1/2) sum det(g_R, g_L) > 0
            kappas = [Fraction(0)] * n
            for z in range(n_rim, n):
                s = Fraction(0)
                for fi, (a, b, c) in enumerate(faces):
                    if z == a or z == b or z == c:
                        succ = b if z == a else (c if z == b else a)
                        fR = edge_left[(succ, z)]
                        s += det2(grads[fR], grads[fi])
                kappas[z] = s / 2
                if kappas[z] <= 0:
                    raise AssertionError(f"Non-positive Gaussian curvature kappa[{z}] = {kappas[z]}")
        else:
            geom_concavity_pairs_checked = pairs_checked
            assert kappas_given is not None and len(kappas_given) == n
            kappas = list(kappas_given)
            for z in range(n_rim, n):
                if kappas[z] <= 0:
                    raise AssertionError(f"Non-positive abstract curvature kappa[{z}] = {kappas[z]}")
    else:
        assert kappas_given is not None and len(kappas_given) == n
        kappas = list(kappas_given)
        for z in range(n_rim, n):
            if kappas[z] <= 0:
                raise AssertionError(f"Non-positive abstract curvature kappa[{z}] = {kappas[z]}")

    # 3. Build CCW vertex fans
    fans: list[list[int]] = []
    for v in range(n):
        out_next: dict[int, int] = {}
        in_prev: dict[int, int] = {}
        for a, b, c in faces:
            if v == a:
                w1, w2 = b, c
            elif v == b:
                w1, w2 = c, a
            elif v == c:
                w1, w2 = a, b
            else:
                continue
            out_next[w1] = w2
            in_prev[w2] = w1
        if v >= n_rim:
            start = next(iter(out_next))
            sp = [start]
            cur = out_next[start]
            while cur != start:
                sp.append(cur)
                cur = out_next[cur]
            if len(sp) != len(out_next):
                raise AssertionError(f"Disconnected fan at interior vertex {v}")
            fans.append(sp)
        else:
            starts = [w for w in out_next if w not in in_prev]
            if len(starts) != 1:
                raise AssertionError(f"Non-manifold fan at rim vertex {v}")
            sp = [starts[0]]
            cur = starts[0]
            while cur in out_next:
                cur = out_next[cur]
                sp.append(cur)
            if len(sp) != len(out_next) + 1:
                raise AssertionError(f"Disconnected fan at rim vertex {v}")
            fans.append(sp)

    # 4. Exact high-precision geometric & combinatorial metrics
    int_degs = [len(fans[v]) for v in range(n_rim, n)]
    min_int_deg = min(int_degs) if int_degs else 0
    num_deg3_int = sum(1 for d in int_degs if d == 3)
    stacked = is_purely_stacked(n, n_rim, faces)

    dmin_sq: Fraction | None = None
    diam_sq = Fraction(0)
    for i in range(n):
        pi = P[i]
        for j in range(i + 1, n):
            dx = pi[0] - P[j][0]
            dy = pi[1] - P[j][1]
            d2 = dx * dx + dy * dy
            if dmin_sq is None or d2 < dmin_sq:
                dmin_sq = d2
            if d2 > diam_sq:
                diam_sq = d2
    assert dmin_sq is not None and dmin_sq > 0 and diam_sq > 0
    log10_dmin_D = 0.5 * (frac_log10(dmin_sq) - frac_log10(diam_sq))

    alt_min_sq: Fraction | None = None
    theta_min = 180.0
    theta_max = 0.0
    for a, b, c in faces:
        pa, pb, pc = P[a], P[b], P[c]
        ab = sub2(pb, pa)
        bc = sub2(pc, pb)
        ca = sub2(pa, pc)
        area2 = abs(det2(ab, sub2(pc, pa)))
        e_max_sq = max(dot2(ab, ab), dot2(bc, bc), dot2(ca, ca))
        alt_sq = (area2 * area2) / e_max_sq
        if alt_min_sq is None or alt_sq < alt_min_sq:
            alt_min_sq = alt_sq
        for u, v in (
            (sub2(pb, pa), sub2(pc, pa)),
            (sub2(pa, pb), sub2(pc, pb)),
            (sub2(pa, pc), sub2(pb, pc)),
        ):
            ang = exact_angle_deg(u, v)
            if ang < theta_min:
                theta_min = ang
            if ang > theta_max:
                theta_max = ang
    assert alt_min_sq is not None and alt_min_sq > 0
    log10_altmin_D = 0.5 * (frac_log10(alt_min_sq) - frac_log10(diam_sq))

    feat_min_sq = _exact_feature_size_sq_2d(P, faces)
    assert feat_min_sq > 0
    log10_feat_D = 0.5 * (frac_log10(feat_min_sq) - frac_log10(diam_sq))

    k_int = [kappas[z] for z in range(n_rim, n)]
    k_max = max(k_int)
    k_min = min(k_int)
    log10_k_ratio = frac_log10(k_max) - frac_log10(k_min)

    max_p_denom_bits = max(max(x.denominator.bit_length(), y.denominator.bit_length()) for x, y in P)
    is_int_grid = all(x.denominator == 1 and y.denominator == 1 for x, y in P)
    int_grid_max = max(max(abs(x.numerator), abs(y.numerator)) for x, y in P) if is_int_grid else None

    metrics: dict[str, Any] = {
        "kind": cap["kind"],
        "V": n,
        "E": E,
        "F": F,
        "n_rim": n_rim,
        "min_int_deg": min_int_deg,
        "num_deg3_int": num_deg3_int,
        "purely_stacked": stacked,
        "theta_min_deg": round(theta_min, 6),
        "theta_max_deg": round(theta_max, 6),
        "d_min_over_D": float(f"{10.0 ** log10_dmin_D:.6e}") if log10_dmin_D > -300 else 0.0,
        "log10_d_min_over_D": round(log10_dmin_D, 4),
        "alt_min_over_D": float(f"{10.0 ** log10_altmin_D:.6e}") if log10_altmin_D > -300 else 0.0,
        "log10_alt_min_over_D": round(log10_altmin_D, 4),
        "feature_size_over_D": float(f"{10.0 ** log10_feat_D:.6e}") if log10_feat_D > -300 else 0.0,
        "log10_feature_size_over_D": round(log10_feat_D, 4),
        "kappa_ratio": float(f"{10.0 ** log10_k_ratio:.6e}") if log10_k_ratio < 300 else float("inf"),
        "log10_kappa_ratio": round(log10_k_ratio, 4),
        "max_p_denom_bits": max_p_denom_bits,
        "is_integer_grid_P": is_int_grid,
    }
    if int_grid_max is not None:
        metrics["int_grid_max_coord"] = int_grid_max
    if Z is not None:
        metrics["max_z_denom_bits"] = max(z.denominator.bit_length() for z in Z)
        metrics["concavity_pairs_checked"] = concavity_pairs_checked
    else:
        metrics["max_kappa_denom_bits"] = max(k.denominator.bit_length() for k in k_int)
        if geom_concavity_pairs_checked > 0:
            metrics["geom_concave_lift_verified"] = True
            metrics["geom_concavity_pairs_checked"] = geom_concavity_pairs_checked

    return {
        "kappas": kappas,
        "fans": fans,
        "metrics": metrics,
    }


# ---------------------------------------------------------------------------
# Exact Closed 3D Polyhedron Verification
# ---------------------------------------------------------------------------

def check_closed_3d_exact(d: dict[str, Any]) -> dict[str, Any]:
    """
    100% exact Fraction verification of a closed 3D strictly convex polyhedron:
      1. Closed orientable triangulated manifold (V - E + F = 2, zero boundary edges)
      2. ALL F * (V - 3) exact 3D strict half-space checks dot(n_f, p_v - p_a) < 0
      3. Exact coordinate consistency between closed_3d_s1 / closed_3d_finite_z and (top_cap, bot_cap)
      4. Full exact cap concavity & curvature checks on both top_cap and bot_cap
    """
    is_finite_z_lens = "closed_3d_finite_z" in d
    if is_finite_z_lens:
        c3 = d["closed_3d_finite_z"]
        pts3 = [(parse_frac(x), parse_frac(y), parse_frac(z)) for x, y, z in c3["pts3"]]
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
    elif "closed_3d_s1" in d:
        c3 = d["closed_3d_s1"]
        pts3 = [(parse_frac(x), parse_frac(y), parse_frac(z)) for x, y, z in c3["pts3"]]
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
    else:
        pts3 = [(parse_frac(x), parse_frac(y), parse_frac(z)) for x, y, z in d["vertices_3d_exact"]]
        faces3 = [tuple(int(i) for i in f) for f in d["faces_3d"]]
    V = len(pts3)
    F = len(faces3)

    dir_edges: set[tuple[int, int]] = set()
    adj3: list[set[int]] = [set() for _ in range(V)]
    for fi, (a, b, c) in enumerate(faces3):
        if len({a, b, c}) != 3:
            raise AssertionError(f"Degenerate 3D face {fi}: {(a, b, c)}")
        for u, v in ((a, b), (b, c), (c, a)):
            if (u, v) in dir_edges:
                raise AssertionError(f"Duplicate 3D directed edge {(u, v)}")
            dir_edges.add((u, v))
            adj3[u].add(v)
            adj3[v].add(u)
    for u, v in dir_edges:
        if (v, u) not in dir_edges:
            raise AssertionError(f"Unmatched 3D boundary edge {(u, v)}")
    E = len(dir_edges) // 2
    if V - E + F != 2:
        raise AssertionError(f"3D Euler != 2: V={V}, E={E}, F={F}")

    # ALL exact 3D strict half-space inequalities (exact LCM integer arithmetic)
    halfspace_checks = check_exact_3d_halfspaces_lcm(pts3, faces3)

    # Verify top_cap and bot_cap
    top_cap = load_cap_dict(d["top_cap"])
    bot_cap = load_cap_dict(d["bot_cap"])
    top_res = check_cap_exact(top_cap)
    bot_res = check_cap_exact(bot_cap)

    n_rim = top_cap["n_rim"]
    assert bot_cap["n_rim"] == n_rim
    Vt = len(top_cap["P"])
    Vb = len(bot_cap["P"])
    if V != Vt + Vb - n_rim:
        raise AssertionError(f"Vertex mismatch: 3D V={V} != Vt({Vt}) + Vb({Vb}) - n_rim({n_rim})")
    if F != len(top_cap["faces"]) + len(bot_cap["faces"]):
        raise AssertionError(f"Face mismatch: 3D F={F} != Ft + Fb")

    # Exact 3D-to-cap vertex coordinate matching (honoring s_top / s_bot if present)
    pts3_set = set(pts3)
    top_Z = top_cap["Z"]
    bot_Z = bot_cap["Z"]
    assert top_Z is not None and bot_Z is not None
    s_default = parse_frac(d.get("s_z", 1))
    s_top = parse_frac(d.get("s_top", s_default))
    s_bot = parse_frac(d.get("s_bot", s_default))
    for i in range(Vt):
        p3 = (top_cap["P"][i][0], top_cap["P"][i][1], s_top * top_Z[i])
        if p3 not in pts3_set:
            raise AssertionError(f"top_cap vertex {i} missing from closed 3D mesh")
    for i in range(Vb):
        p3 = (bot_cap["P"][i][0], bot_cap["P"][i][1], -s_bot * bot_Z[i])
        if p3 not in pts3_set:
            raise AssertionError(f"bot_cap vertex {i} missing from closed 3D mesh")

    degs = [len(s) for s in adj3]
    tm = top_res["metrics"]
    bm = bot_res["metrics"]

    metrics: dict[str, Any] = {
        "kind": "closed_polyhedron",
        "V": V,
        "E": E,
        "F": F,
        "n_rim": n_rim,
        "min_deg": min(degs),
        "num_deg3": sum(1 for deg in degs if deg == 3),
        "halfspace_checks": halfspace_checks,
        "top_V": tm["V"],
        "top_F": tm["F"],
        "bot_V": bm["V"],
        "bot_F": bm["F"],
        "theta_min_deg": min(tm["theta_min_deg"], bm["theta_min_deg"]),
        "theta_max_deg": max(tm["theta_max_deg"], bm["theta_max_deg"]),
        "top_d_min_over_D": tm["d_min_over_D"],
        "top_log10_d_min_over_D": tm["log10_d_min_over_D"],
        "bot_d_min_over_D": bm["d_min_over_D"],
        "bot_log10_d_min_over_D": bm["log10_d_min_over_D"],
        "top_feature_size_over_D": tm["feature_size_over_D"],
        "top_log10_feature_size_over_D": tm["log10_feature_size_over_D"],
        "bot_feature_size_over_D": bm["feature_size_over_D"],
        "bot_log10_feature_size_over_D": bm["log10_feature_size_over_D"],
        "max_p_denom_bits": max(tm["max_p_denom_bits"], bm["max_p_denom_bits"]),
        "max_z_denom_bits": max(tm["max_z_denom_bits"], bm["max_z_denom_bits"]),
    }
    if is_finite_z_lens:
        tmin_3d, tmax_3d = _angle_stats_3d_exact(pts3, faces3)
        rim_pts = top_cap["P"][:n_rim]
        diam_sq = max(
            dot2(sub2(rim_pts[i], rim_pts[j]), sub2(rim_pts[i], rim_pts[j]))
            for i in range(n_rim)
            for j in range(i + 1, n_rim)
        )
        z_top_max = s_top * max(top_Z)
        z_bot_max = s_bot * max(bot_Z)
        h_total = z_top_max + z_bot_max
        metrics["finite_z_certified"] = True
        metrics["theta_min_deg"] = round(tmin_3d, 6)
        metrics["theta_max_deg"] = round(tmax_3d, 6)
        metrics["Z_top_over_D"] = float(f"{10.0 ** (frac_log10(z_top_max) - 0.5 * frac_log10(diam_sq)):.6e}")
        metrics["Z_bot_over_D"] = float(f"{10.0 ** (frac_log10(z_bot_max) - 0.5 * frac_log10(diam_sq)):.6e}")
        metrics["H_total_over_D"] = float(f"{10.0 ** (frac_log10(h_total) - 0.5 * frac_log10(diam_sq)):.6e}")
        metrics["max_q3_denom_bits"] = max(c.denominator.bit_length() for pt in pts3 for c in pt)
        feat3_sq, diam3_sq = _exact_feature_size_sq_3d(pts3, faces3)
        log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
        metrics["feature_size_over_D"] = float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0
        metrics["log10_feature_size_over_D"] = round(log10_feat3_D, 4)

    return {
        "metrics": metrics,
        "top_cap": top_cap,
        "bot_cap": bot_cap,
        "top_res": top_res,
        "bot_res": bot_res,
    }


# ---------------------------------------------------------------------------
# Exact 3D Planar-Equilateral Cap & 4-Cap Regular-Tetrahedron Verification
# ---------------------------------------------------------------------------

def _check_planar_3d_cap_exact(
    P3: list[tuple[Fraction, Fraction, Fraction]],
    Z: list[Fraction],
    n0: tuple[Fraction, Fraction, Fraction],
    faces: list[tuple[int, int, int]],
    n_rim: int = 3,
) -> dict[str, Any]:
    """
    100% exact Fraction verification of an open cap embedded in a 3D plane with
    outward normal n0 (e.g. an equilateral face of the integer regular tetrahedron).
    """
    n = len(P3)
    edge_left: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(faces):
        if len({a, b, c}) != 3:
            raise AssertionError(f"Degenerate face {fi}: {(a, b, c)}")
        d1 = sub3(P3[b], P3[a])
        d2 = sub3(P3[c], P3[a])
        if dot3(n0, cross3(d1, d2)) <= 0:
            raise AssertionError(f"Planar 3D face {fi} {(a, b, c)} is not strictly CCW")
        for u, v in ((a, b), (b, c), (c, a)):
            if (u, v) in edge_left:
                raise AssertionError(f"Duplicate directed edge {(u, v)}")
            edge_left[(u, v)] = fi

    bdry = {(u, v) for (u, v) in edge_left if (v, u) not in edge_left}
    if len(bdry) != n_rim:
        raise AssertionError(f"Expected {n_rim} boundary edges, found {len(bdry)}")
    bdry_next: dict[int, int] = {}
    for u, v in bdry:
        if u >= n_rim or v >= n_rim:
            raise AssertionError(f"Boundary edge {(u, v)} touches non-rim vertex (n_rim={n_rim})")
        if u in bdry_next:
            raise AssertionError(f"Non-manifold boundary at vertex {u}")
        bdry_next[u] = v
    cur = 0
    seen_rim = []
    for _ in range(n_rim):
        seen_rim.append(cur)
        cur = bdry_next[cur]
    if cur != 0 or len(set(seen_rim)) != n_rim:
        raise AssertionError(f"Boundary is not a single cycle on 0..{n_rim - 1}")

    E = (len(edge_left) + len(bdry)) // 2
    F = len(faces)
    if n - E + F != 1:
        raise AssertionError(f"Euler characteristic != 1: V={n}, E={E}, F={F}")

    # Exact in-plane gradients & ALL F*(V-3) strict concavity gaps > 0 (exact LCM integer arithmetic!)
    grads: list[tuple[Fraction, Fraction, Fraction]] = []
    for fi, (a, b, c) in enumerate(faces):
        d1 = sub3(P3[b], P3[a])
        d2 = sub3(P3[c], P3[a])
        h1 = Z[b] - Z[a]
        h2 = Z[c] - Z[a]
        D = dot3(n0, cross3(d1, d2))
        num = cross3(sub3(scale3(h1, d2), scale3(h2, d1)), n0)
        gf = (num[0] / D, num[1] / D, num[2] / D)
        if dot3(gf, n0) != 0 or dot3(gf, d1) != h1 or dot3(gf, d2) != h2:
            raise AssertionError(f"Exact in-plane gradient identity failed at face {fi}")
        grads.append(gf)

    Lp0 = math.lcm(*(c.denominator for pt in P3 for c in pt))
    Lz0 = math.lcm(*(z.denominator for z in Z))
    Ln0 = math.lcm(*(c.denominator for c in n0))
    P0i = [(int(pt[0] * Lp0), int(pt[1] * Lp0), int(pt[2] * Lp0)) for pt in P3]
    Z0i = [int(z * Lz0) for z in Z]
    n0i = (int(n0[0] * Ln0), int(n0[1] * Ln0), int(n0[2] * Ln0))
    concavity_pairs_checked = 0
    for fi, (a, b, c) in enumerate(faces):
        ax, ay, az = P0i[a]
        d1x, d1y, d1z = P0i[b][0] - ax, P0i[b][1] - ay, P0i[b][2] - az
        d2x, d2y, d2z = P0i[c][0] - ax, P0i[c][1] - ay, P0i[c][2] - az
        h1i = Z0i[b] - Z0i[a]
        h2i = Z0i[c] - Z0i[a]
        c12x = d1y * d2z - d1z * d2y
        c12y = d1z * d2x - d1x * d2z
        c12z = d1x * d2y - d1y * d2x
        Di = n0i[0] * c12x + n0i[1] * c12y + n0i[2] * c12z
        if Di <= 0:
            raise AssertionError(f"Planar 3D face {fi} non-CCW integer det {Di}")
        vhx = h1i * d2x - h2i * d1x
        vhy = h1i * d2y - h2i * d1y
        vhz = h1i * d2z - h2i * d1z
        gnx = vhy * n0i[2] - vhz * n0i[1]
        gny = vhz * n0i[0] - vhx * n0i[2]
        gnz = vhx * n0i[1] - vhy * n0i[0]
        za_D = Z0i[a] * Di
        for w in range(n):
            if w == a or w == b or w == c:
                continue
            wx, wy, wz = P0i[w]
            gap_D = za_D + gnx * (wx - ax) + gny * (wy - ay) + gnz * (wz - az) - Z0i[w] * Di
            if not (gap_D > 0):
                raise AssertionError(f"Global strict concavity violated at face {fi}, vertex {w}")
            concavity_pairs_checked += 1

    # Exact proportional positive Gaussian curvatures kappa_z > 0
    kappas = [Fraction(0)] * n
    for z in range(n_rim, n):
        s = Fraction(0)
        for fi, (a, b, c) in enumerate(faces):
            if z == a or z == b or z == c:
                succ = b if z == a else (c if z == b else a)
                fR = edge_left[(succ, z)]
                s += dot3(n0, cross3(grads[fR], grads[fi]))
        if s <= 0:
            raise AssertionError(f"Non-positive planar 3D curvature kappa[{z}] = {s}")
        kappas[z] = s

    # Build CCW vertex fans
    fans: list[list[int]] = []
    for v in range(n):
        out_next: dict[int, int] = {}
        in_prev: dict[int, int] = {}
        for a, b, c in faces:
            if v == a:
                w1, w2 = b, c
            elif v == b:
                w1, w2 = c, a
            elif v == c:
                w1, w2 = a, b
            else:
                continue
            out_next[w1] = w2
            in_prev[w2] = w1
        if v >= n_rim:
            start = next(iter(out_next))
            sp = [start]
            cur = out_next[start]
            while cur != start:
                sp.append(cur)
                cur = out_next[cur]
            if len(sp) != len(out_next):
                raise AssertionError(f"Disconnected fan at interior vertex {v}")
            fans.append(sp)
        else:
            starts = [w for w in out_next if w not in in_prev]
            if len(starts) != 1:
                raise AssertionError(f"Non-manifold fan at rim vertex {v}")
            sp = [starts[0]]
            cur = starts[0]
            while cur in out_next:
                cur = out_next[cur]
                sp.append(cur)
            if len(sp) != len(out_next) + 1:
                raise AssertionError(f"Disconnected fan at rim vertex {v}")
            fans.append(sp)

    # Exact metrics on planar base
    dmin_sq: Fraction | None = None
    diam_sq = Fraction(0)
    for i in range(n):
        for j in range(i + 1, n):
            diff = sub3(P3[i], P3[j])
            d2 = dot3(diff, diff)
            if dmin_sq is None or d2 < dmin_sq:
                dmin_sq = d2
            if d2 > diam_sq:
                diam_sq = d2
    assert dmin_sq is not None and dmin_sq > 0 and diam_sq > 0
    log10_dmin_D = 0.5 * (frac_log10(dmin_sq) - frac_log10(diam_sq))

    alt_min_sq: Fraction | None = None
    theta_min_flat = 180.0
    theta_max_flat = 0.0
    for a, b, c in faces:
        pa, pb, pc = P3[a], P3[b], P3[c]
        ab = sub3(pb, pa)
        bc = sub3(pc, pb)
        ca = sub3(pa, pc)
        cr = cross3(ab, sub3(pc, pa))
        area2_sq = dot3(cr, cr)
        e_max_sq = max(dot3(ab, ab), dot3(bc, bc), dot3(ca, ca))
        alt_sq = area2_sq / e_max_sq
        if alt_min_sq is None or alt_sq < alt_min_sq:
            alt_min_sq = alt_sq
        for u, v in (
            (sub3(pb, pa), sub3(pc, pa)),
            (sub3(pa, pb), sub3(pc, pb)),
            (sub3(pa, pc), sub3(pb, pc)),
        ):
            ang = exact_angle_3d_deg(u, v)
            if ang < theta_min_flat:
                theta_min_flat = ang
            if ang > theta_max_flat:
                theta_max_flat = ang
    assert alt_min_sq is not None and alt_min_sq > 0
    log10_altmin_D = 0.5 * (frac_log10(alt_min_sq) - frac_log10(diam_sq))

    feat_min_sq, _ = _exact_feature_size_sq_3d(P3, faces)
    assert feat_min_sq > 0
    log10_feat_D = 0.5 * (frac_log10(feat_min_sq) - frac_log10(diam_sq))

    k_int = [kappas[z] for z in range(n_rim, n)]
    log10_k_ratio = frac_log10(max(k_int)) - frac_log10(min(k_int))
    int_degs = [len(fans[v]) for v in range(n_rim, n)]

    return {
        "kappas": kappas,
        "fans": fans,
        "E": E,
        "F": F,
        "concavity_pairs_checked": concavity_pairs_checked,
        "min_int_deg": min(int_degs),
        "num_deg3_int": sum(1 for deg in int_degs if deg == 3),
        "purely_stacked": is_purely_stacked(n, n_rim, faces),
        "theta_min_flat_deg": round(theta_min_flat, 6),
        "theta_max_flat_deg": round(theta_max_flat, 6),
        "d_min_over_D": float(f"{10.0 ** log10_dmin_D:.6e}") if log10_dmin_D > -300 else 0.0,
        "log10_d_min_over_D": round(log10_dmin_D, 4),
        "alt_min_over_D": float(f"{10.0 ** log10_altmin_D:.6e}") if log10_altmin_D > -300 else 0.0,
        "log10_alt_min_over_D": round(log10_altmin_D, 4),
        "feature_size_over_D": float(f"{10.0 ** log10_feat_D:.6e}") if log10_feat_D > -300 else 0.0,
        "log10_feature_size_over_D": round(log10_feat_D, 4),
        "kappa_ratio": float(f"{10.0 ** log10_k_ratio:.6e}") if log10_k_ratio < 300 else float("inf"),
        "log10_kappa_ratio": round(log10_k_ratio, 4),
        "diam_sq": diam_sq,
    }


def _angle_stats_3d_exact(
    pts3: list[tuple[Fraction, Fraction, Fraction]],
    faces3: list[tuple[int, int, int]],
) -> tuple[float, float]:
    tmin = 180.0
    tmax = 0.0
    for a, b, c in faces3:
        pa, pb, pc = pts3[a], pts3[b], pts3[c]
        for u, v in (
            (sub3(pb, pa), sub3(pc, pa)),
            (sub3(pa, pb), sub3(pc, pb)),
            (sub3(pa, pc), sub3(pb, pc)),
        ):
            ang = exact_angle_3d_deg(u, v)
            if ang < tmin:
                tmin = ang
            if ang > tmax:
                tmax = ang
    return tmin, tmax


def check_finite_z_cap_exact(d: dict[str, Any]) -> dict[str, Any]:
    """
    100% exact Fraction verification of a finite-height 3D cap mounted on an
    equilateral triangle (Q3_exact + barycentric_exact/lambdas_exact + h_normal_exact/h_exact + faces).
    """
    Q3 = [tuple(parse_frac(c) for c in q) for q in d["Q3_exact"]]
    bary_raw = d.get("barycentric_exact") or d.get("lambdas_exact") or d["barycentric_lambdas"]
    h_raw = d.get("h_normal_exact") or d.get("h_exact") or d["normal_heights_h"]
    bary = [tuple(parse_frac(c) for c in b) for b in bary_raw]
    H = [parse_frac(h) for h in h_raw]
    faces = [tuple(int(i) for i in f) for f in d["faces"]]
    n = len(Q3)
    assert len(bary) == n and len(H) == n
    if H[0] != 0 or H[1] != 0 or H[2] != 0:
        raise AssertionError("Rim vertices of finite-z cap must have h_normal == 0")

    T0, T1, T2 = Q3[0], Q3[1], Q3[2]
    cr_rim = cross3(sub3(T1, T0), sub3(T2, T0))
    if cr_rim == (0, 0, 0):
        raise AssertionError("Degenerate rim triangle in finite-z cap")

    # Verify exact barycentric + normal consistency and recover exact normal step vector
    P3_base: list[tuple[Fraction, Fraction, Fraction]] = []
    n_step: tuple[Fraction, Fraction, Fraction] | None = None
    for i, (l0, l1, l2) in enumerate(bary):
        if l0 + l1 + l2 != 1:
            raise AssertionError(f"Barycentric coords at vertex {i} do not sum to 1")
        base_pt = (
            l0 * T0[0] + l1 * T1[0] + l2 * T2[0],
            l0 * T0[1] + l1 * T1[1] + l2 * T2[1],
            l0 * T0[2] + l1 * T1[2] + l2 * T2[2],
        )
        P3_base.append(base_pt)
        diff = sub3(Q3[i], base_pt)
        if H[i] == 0:
            if diff != (0, 0, 0):
                raise AssertionError(f"Vertex {i} has h=0 but Q3 != base_pt")
        else:
            step = (diff[0] / H[i], diff[1] / H[i], diff[2] / H[i])
            if n_step is None:
                if cross3(step, cr_rim) != (0, 0, 0) or dot3(step, cr_rim) <= 0:
                    raise AssertionError(f"Normal step vector {step} not outward normal to rim")
                n_step = step
            elif step != n_step:
                raise AssertionError(f"Inconsistent normal step at vertex {i}: {step} vs {n_step}")
    assert n_step is not None

    # 1. Exact planar equilateral concavity & positive Gaussian curvatures
    planar = _check_planar_3d_cap_exact(P3_base, H, n_step, faces, n_rim=3)

    # 2. ALL F*(V-3) exact 3D strict half-space checks on Q3_exact
    halfspace_checks = check_exact_3d_halfspaces_lcm(Q3, faces)

    # 3. Exact 3D triangle angles and exact Z_max / D height ratio
    tmin_3d, tmax_3d = _angle_stats_3d_exact(Q3, faces)
    feat3_sq, diam3_sq = _exact_feature_size_sq_3d(Q3, faces)
    log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
    h_max = max(H)
    zmax_sq_over_d_sq = (h_max * h_max * dot3(n_step, n_step)) / planar["diam_sq"]
    z_max_over_D = 10.0 ** (0.5 * frac_log10(zmax_sq_over_d_sq))

    metrics: dict[str, Any] = {
        "kind": "convex_cap",
        "finite_z_certified": True,
        "V": n,
        "E": planar["E"],
        "F": planar["F"],
        "n_rim": 3,
        "min_int_deg": planar["min_int_deg"],
        "num_deg3_int": planar["num_deg3_int"],
        "purely_stacked": planar["purely_stacked"],
        "theta_min_deg": round(tmin_3d, 6),
        "theta_max_deg": round(tmax_3d, 6),
        "theta_min_flat_deg": planar["theta_min_flat_deg"],
        "theta_max_flat_deg": planar["theta_max_flat_deg"],
        "d_min_over_D": planar["d_min_over_D"],
        "log10_d_min_over_D": planar["log10_d_min_over_D"],
        "alt_min_over_D": planar["alt_min_over_D"],
        "log10_alt_min_over_D": planar["log10_alt_min_over_D"],
        "feature_size_over_D": float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0,
        "log10_feature_size_over_D": round(log10_feat3_D, 4),
        "feature_size_flat_over_D": planar["feature_size_over_D"],
        "log10_feature_size_flat_over_D": planar["log10_feature_size_over_D"],
        "Z_max_over_D": round(z_max_over_D, 6) if z_max_over_D >= 1e-4 else float(f"{z_max_over_D:.6e}"),
        "kappa_ratio": planar["kappa_ratio"],
        "log10_kappa_ratio": planar["log10_kappa_ratio"],
        "max_p_denom_bits": max(c.denominator.bit_length() for pt in bary for c in pt),
        "max_z_denom_bits": max(h.denominator.bit_length() for h in H),
        "max_q3_denom_bits": max(c.denominator.bit_length() for pt in Q3 for c in pt),
        "is_integer_grid_P": False,
        "concavity_pairs_checked": planar["concavity_pairs_checked"],
        "halfspace_checks": halfspace_checks,
    }
    return {
        "P3_base": P3_base,
        "kappas": planar["kappas"],
        "fans": planar["fans"],
        "metrics": metrics,
    }


def check_regtet_closed_3d_exact(d: dict[str, Any]) -> dict[str, Any]:
    """
    100% exact Fraction verification of a 4-congruent-cap regular-tetrahedron closed 3D
    strictly convex polyhedron — supports BOTH:
      - Track 3 schema (`closed_3d` + `tet_vertices_exact` + `cap_template_*`), and
      - Track 1 finite-height certified schema (`pts3_exact` + `faces`, 4 congruent 57v caps).
    """
    is_template_regtet = ("closed_3d" in d) or ("tet_vertices_exact" in d and "vertices_3d_exact" in d)
    if "closed_3d" in d:
        c3 = d["closed_3d"]
        pts3 = [tuple(parse_frac(c) for c in pt) for pt in c3["pts3_exact"]]
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
    elif "vertices_3d_exact" in d:
        pts3 = [tuple(parse_frac(c) for c in pt) for pt in d["vertices_3d_exact"]]
        faces3 = [tuple(int(i) for i in f) for f in d["faces_3d"]]
    else:
        pts3 = [tuple(parse_frac(c) for c in pt) for pt in d["pts3_exact"]]
        faces3 = [tuple(int(i) for i in f) for f in d["faces"]]

    V = len(pts3)
    F = len(faces3)

    # 1. Exact closed orientable triangulated manifold (V - E + F = 2)
    dir_edges: set[tuple[int, int]] = set()
    adj3: list[set[int]] = [set() for _ in range(V)]
    for fi, (a, b, c) in enumerate(faces3):
        if len({a, b, c}) != 3:
            raise AssertionError(f"Degenerate 3D face {fi}: {(a, b, c)}")
        for u, v in ((a, b), (b, c), (c, a)):
            if (u, v) in dir_edges:
                raise AssertionError(f"Duplicate 3D directed edge {(u, v)}")
            dir_edges.add((u, v))
            adj3[u].add(v)
            adj3[v].add(u)
    for u, v in dir_edges:
        if (v, u) not in dir_edges:
            raise AssertionError(f"Unmatched 3D boundary edge {(u, v)}")
    E = len(dir_edges) // 2
    if V - E + F != 2:
        raise AssertionError(f"3D Euler != 2: V={V}, E={E}, F={F}")

    # 2. ALL F*(V-3) exact 3D strict half-space inequalities < 0 (exact LCM integer math)
    halfspace_checks = check_exact_3d_halfspaces_lcm(pts3, faces3)
    tmin_3d, tmax_3d = _angle_stats_3d_exact(pts3, faces3)
    degs = [len(s) for s in adj3]

    if is_template_regtet:
        # 3. Exact 4-cap T_d decomposition, coordinate consistency & Euclidean congruence
        tet_v = [tuple(parse_frac(c) for c in pt) for pt in d["tet_vertices_exact"]]
        tet_faces = d["tet_faces"]
        bary_raw = d.get("cap_template_barycentric_exact") or d["cap_barycentric_exact"]
        z_raw = d.get("cap_template_Z_exact") or d["cap_Z_exact"]
        f_raw = d.get("cap_template_faces") or d["cap_faces"]
        eps_raw = d.get("eps") if "eps" in d else d["eps_normal_scale"]
        bary = [tuple(parse_frac(c) for c in bc) for bc in bary_raw]
        Z_cap = [parse_frac(z) for z in z_raw]
        F_cap_list = [tuple(int(i) for i in f) for f in f_raw]
        eps = parse_frac(eps_raw)
        if not (eps > 0 and Z_cap[0] == 0 and Z_cap[1] == 0 and Z_cap[2] == 0):
            raise AssertionError("Invalid eps or non-zero rim Z on regtet template")
        n_cap = len(bary)
        F_cap = len(F_cap_list)
        if V != 4 + 4 * (n_cap - 3) or F != 4 * F_cap:
            raise AssertionError(f"4-cap vertex/face count mismatch: V={V}, F={F}, cap={n_cap}/{F_cap}")

        edge_sq = {
            dot3(sub3(tet_v[i], tet_v[j]), sub3(tet_v[i], tet_v[j]))
            for i in range(4)
            for j in range(i + 1, 4)
        }
        if len(edge_sq) != 1:
            raise AssertionError(f"Base tetrahedron is not regular: edge_sq={edge_sq}")

        pts3_idx = {pt: idx for idx, pt in enumerate(pts3)}
        f_set_3d = set(faces3)
        cap_planes = []
        for k_f, tf in enumerate(tet_faces):
            if isinstance(tf, dict):
                va, vb, vc = [int(i) for i in tf["rim_indices"]]
                nv = tuple(parse_frac(c) for c in tf["outward_normal"])
            else:
                va, vb, vc = [int(i) for i in tf]
                nv = cross3(sub3(tet_v[vb], tet_v[va]), sub3(tet_v[vc], tet_v[va]))
            cr = cross3(sub3(tet_v[vb], tet_v[va]), sub3(tet_v[vc], tet_v[va]))
            if dot3(cr, nv) <= 0 or cross3(cr, nv) != (0, 0, 0):
                raise AssertionError(f"Invalid outward normal on tet face {k_f}")
            P3_k = []
            vmap = {}
            for i, (l0, l1, l2) in enumerate(bary):
                if l0 + l1 + l2 != 1:
                    raise AssertionError(f"Barycentric sum != 1 at vertex {i}")
                base_pt = (
                    l0 * tet_v[va][0] + l1 * tet_v[vb][0] + l2 * tet_v[vc][0],
                    l0 * tet_v[va][1] + l1 * tet_v[vb][1] + l2 * tet_v[vc][1],
                    l0 * tet_v[va][2] + l1 * tet_v[vb][2] + l2 * tet_v[vc][2],
                )
                P3_k.append(base_pt)
                lifted_pt = add3(base_pt, scale3(eps * Z_cap[i], nv))
                if lifted_pt not in pts3_idx:
                    raise AssertionError(f"Cap {k_f} vertex {i} missing from closed_3d")
                vmap[i] = pts3_idx[lifted_pt]
            for a, b, c in F_cap_list:
                if (vmap[a], vmap[b], vmap[c]) not in f_set_3d:
                    raise AssertionError(f"Cap {k_f} face {(a, b, c)} missing from closed_3d")
            cap_planes.append((P3_k, nv))

        P3_0, n0 = cap_planes[0]
        nv_norm2 = dot3(n0, n0)
        for k_f in range(1, 4):
            P3_k, nk = cap_planes[k_f]
            if dot3(nk, nk) != nv_norm2:
                raise AssertionError(f"Normal length mismatch on tet face {k_f}")
            for i in range(3):
                for j in range(i + 1, 3):
                    d0 = sub3(P3_0[i], P3_0[j])
                    dk = sub3(P3_k[i], P3_k[j])
                    if dot3(d0, d0) != dot3(dk, dk):
                        raise AssertionError(f"Rim congruence mismatch on tet face {k_f}")

        planar = _check_planar_3d_cap_exact(P3_0, Z_cap, n0, F_cap_list, n_rim=3)
        feat3_sq, diam3_sq = _exact_feature_size_sq_3d(pts3, faces3)
        log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
        metrics: dict[str, Any] = {
            "kind": "closed_polyhedron",
            "architecture": "regular_tetrahedron_4_congruent_equilateral_caps",
            "V": V,
            "E": E,
            "F": F,
            "n_rim": 3,
            "cap_V": n_cap,
            "cap_F": F_cap,
            "min_deg": min(degs),
            "num_deg3": sum(1 for deg in degs if deg == 3),
            "halfspace_checks": halfspace_checks,
            "cap_concavity_pairs_checked": planar["concavity_pairs_checked"],
            "theta_min_deg": round(tmin_3d, 6),
            "theta_max_deg": round(tmax_3d, 6),
            "theta_min_flat_deg": planar["theta_min_flat_deg"],
            "theta_max_flat_deg": planar["theta_max_flat_deg"],
            "top_d_min_over_D": planar["d_min_over_D"],
            "top_log10_d_min_over_D": planar["log10_d_min_over_D"],
            "feature_size_over_D": float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0,
            "log10_feature_size_over_D": round(log10_feat3_D, 4),
            "top_feature_size_over_D": planar["feature_size_over_D"],
            "top_log10_feature_size_over_D": planar["log10_feature_size_over_D"],
            "max_p_denom_bits": max(c.denominator.bit_length() for pt in pts3 for c in pt),
            "max_z_denom_bits": max(z.denominator.bit_length() for z in Z_cap),
        }
        return {
            "metrics": metrics,
            "cap0_P3": P3_0,
            "cap0_kappas": planar["kappas"],
            "cap0_fans": planar["fans"],
        }
    elif "cell_vertices" in d and "cell_faces" in d:
        # 2-strong + 2-weak half-turn asymmetric tetrahedron (e.g. R16 70v zero-deg-3 finite-Z)
        cell_vertices = [list(map(int, cv)) for cv in d["cell_vertices"]]
        cell_faces = [list(map(int, cf)) for cf in d["cell_faces"]]
        if len(cell_vertices) != 4 or len(cell_faces) != 4:
            raise AssertionError(f"Expected 4 cells, got {len(cell_vertices)}/{len(cell_faces)}")
        if sorted(fi for cf in cell_faces for fi in cf) != list(range(F)):
            raise AssertionError("cell_faces must partition all faces of the closed polyhedron")
        face_owner = {fi: ci for ci, cf in enumerate(cell_faces) for fi in cf}
        edge_owners: dict[tuple[int, int], list[int]] = {}
        for fi, (a, b, c) in enumerate(faces3):
            for u, v in ((a, b), (b, c), (c, a)):
                e = (u, v) if u < v else (v, u)
                edge_owners.setdefault(e, []).append(face_owner[fi])
        seams = {e for e, owners in edge_owners.items() if owners[0] != owners[1]}
        if seams != {(i, j) for i in range(4) for j in range(i + 1, 4)}:
            raise AssertionError(f"Expected 6 tetrahedron seams on {{0,1,2,3}}, got {seams}")

        # Exact orientation-preserving Euclidean congruence: Cap 0 ~= Cap 1, Cap 2 ~= Cap 3
        for cA, cB in ((0, 1), (2, 3)):
            cvA, cvB = cell_vertices[cA], cell_vertices[cB]
            if len(cvA) != len(cvB):
                raise AssertionError(f"Cell {cA} and {cB} vertex counts differ")
            vA = [pts3[v] for v in cvA]
            vB = [pts3[v] for v in cvB]
            for i in range(len(vA)):
                for j in range(i + 1, len(vA)):
                    dA = sub3(vA[i], vA[j])
                    dB = sub3(vB[i], vB[j])
                    if dot3(dA, dA) != dot3(dB, dB):
                        raise AssertionError(f"Congruence distance mismatch between cells {cA} & {cB} pair ({i},{j})")
            detA = dot3(cross3(sub3(vA[1], vA[0]), sub3(vA[2], vA[0])), sub3(vA[3], vA[0]))
            detB = dot3(cross3(sub3(vB[1], vB[0]), sub3(vB[2], vB[0])), sub3(vB[3], vB[0]))
            if not (detA == detB and detA != 0):
                raise AssertionError(f"Congruence orientation mismatch between cells {cA} & {cB}")

        # Project Strong Cap 0 and Weak Cap 2 onto their base planes to verify planar concavity
        def _proj_cell(ci: int) -> tuple[dict[str, Any], list[tuple[Fraction, Fraction, Fraction]], list[Fraction], Fraction]:
            cv = cell_vertices[ci]
            imap = {gv: lv for lv, gv in enumerate(cv)}
            Qc = [pts3[gv] for gv in cv]
            Fc = [(imap[faces3[fi][0]], imap[faces3[fi][1]], imap[faces3[fi][2]]) for fi in cell_faces[ci]]
            T0, T1, T2 = Qc[0], Qc[1], Qc[2]
            nc = cross3(sub3(T1, T0), sub3(T2, T0))
            # Orient normal outward (towards interior vertices)
            if dot3(sub3(Qc[3], T0), nc) < 0:
                nc = (-nc[0], -nc[1], -nc[2])
            nc_sq = dot3(nc, nc)
            P3_c: list[tuple[Fraction, Fraction, Fraction]] = []
            H_c: list[Fraction] = []
            for q in Qc:
                h_val = dot3(sub3(q, T0), nc) / nc_sq
                H_c.append(h_val)
                P3_c.append(sub3(q, scale3(h_val, nc)))
            # Ensure local faces are CCW wrt nc
            Fc_ccw = []
            for a, b, c in Fc:
                if dot3(cross3(sub3(P3_c[b], P3_c[a]), sub3(P3_c[c], P3_c[a])), nc) < 0:
                    Fc_ccw.append((a, c, b))
                else:
                    Fc_ccw.append((a, b, c))
            pl = _check_planar_3d_cap_exact(P3_c, H_c, nc, Fc_ccw, n_rim=3)
            return pl, P3_c, H_c, nc_sq

        planar0, P3_0, H0, n0_sq = _proj_cell(0)
        planar2, _P3_2, H2, n2_sq = _proj_cell(2)
        feat3_sq, diam3_sq = _exact_feature_size_sq_3d(pts3, faces3)
        log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
        h0_max = max(H0)
        z0_over_D = 10.0 ** (0.5 * (frac_log10(h0_max * h0_max * n0_sq) - frac_log10(diam3_sq)))
        h2_max = max(H2)
        z2_over_D = 10.0 ** (0.5 * (frac_log10(h2_max * h2_max * n2_sq) - frac_log10(diam3_sq)))

        metrics = {
            "kind": "closed_polyhedron",
            "architecture": str(d.get("architecture", "half_turn_asymmetric_tet_2strong_2weak")),
            "finite_z_certified": True,
            "V": V,
            "E": E,
            "F": F,
            "n_rim": 3,
            "cap_V": len(cell_vertices[0]),
            "cap_F": len(cell_faces[0]),
            "weak_cap_V": len(cell_vertices[2]),
            "weak_cap_F": len(cell_faces[2]),
            "min_deg": min(degs),
            "num_deg3": sum(1 for deg in degs if deg == 3),
            "halfspace_checks": halfspace_checks,
            "cap_concavity_pairs_checked": planar0["concavity_pairs_checked"] + planar2["concavity_pairs_checked"],
            "theta_min_deg": round(tmin_3d, 6),
            "theta_max_deg": round(tmax_3d, 6),
            "theta_min_flat_deg": planar0["theta_min_flat_deg"],
            "theta_max_flat_deg": planar0["theta_max_flat_deg"],
            "Z_max_over_D": float(f"{z0_over_D:.6e}"),
            "Z_weak_over_D": float(f"{z2_over_D:.6e}"),
            "top_d_min_over_D": planar0["d_min_over_D"],
            "top_log10_d_min_over_D": planar0["log10_d_min_over_D"],
            "feature_size_over_D": float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0,
            "log10_feature_size_over_D": round(log10_feat3_D, 4),
            "top_feature_size_over_D": planar0["feature_size_over_D"],
            "top_log10_feature_size_over_D": planar0["log10_feature_size_over_D"],
            "max_p_denom_bits": max(c.denominator.bit_length() for pt in pts3 for c in pt),
            "max_z_denom_bits": max(h.denominator.bit_length() for h in H0),
        }
        return {
            "metrics": metrics,
            "cap0_P3": P3_0,
            "cap0_kappas": planar0["kappas"],
            "cap0_fans": planar0["fans"],
        }
    else:
        # Track 1 finite-height 4-congruent-cap regular tetrahedron (pts3_exact + faces)
        if (V - 4) % 4 != 0 or F % 4 != 0:
            raise AssertionError(f"Expected 4-cap regular tet counts, got V={V}, F={F}")
        int_per_cap = (V - 4) // 4
        F_cap = F // 4
        n_cap = int_per_cap + 3
        tet_rims = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
        caps = []
        for m in range(4):
            f_slice = faces3[m * F_cap : (m + 1) * F_cap]
            r0, r1, r2 = tet_rims[m]
            chosen = None
            for rot in ((r0, r1, r2), (r1, r2, r0), (r2, r0, r1)):
                vlist = list(rot) + list(range(4 + int_per_cap * m, 4 + int_per_cap * (m + 1)))
                inv_map = {gv: lv for lv, gv in enumerate(vlist)}
                local_faces = [(inv_map[a], inv_map[b], inv_map[c]) for (a, b, c) in f_slice]
                if m == 0 or local_faces == caps[0][1]:
                    chosen = ([pts3[gv] for gv in vlist], local_faces)
                    break
            if chosen is None:
                vlist = [r0, r1, r2] + list(range(4 + int_per_cap * m, 4 + int_per_cap * (m + 1)))
                inv_map = {gv: lv for lv, gv in enumerate(vlist)}
                chosen = ([pts3[gv] for gv in vlist], [(inv_map[a], inv_map[b], inv_map[c]) for (a, b, c) in f_slice])
            caps.append(chosen)

        Q0, F0 = caps[0]
        # Verify exact orientation-preserving Euclidean congruence of all 4 caps
        for m in range(1, 4):
            Qm, Fm = caps[m]
            if Fm != F0:
                raise AssertionError(f"Cap {m} face topology differs from Cap 0")
            for i in range(n_cap):
                for j in range(i + 1, n_cap):
                    d0 = sub3(Q0[i], Q0[j])
                    dm = sub3(Qm[i], Qm[j])
                    if dot3(d0, d0) != dot3(dm, dm):
                        raise AssertionError(f"Distance mismatch on cap {m} pair ({i},{j})")
            det0 = dot3(cross3(sub3(Q0[1], Q0[0]), sub3(Q0[2], Q0[0])), sub3(Q0[3], Q0[0]))
            detm = dot3(cross3(sub3(Qm[1], Qm[0]), sub3(Qm[2], Qm[0])), sub3(Qm[3], Qm[0]))
            if not (det0 == detm and det0 > 0):
                raise AssertionError(f"Orientation mismatch on cap {m}: {det0} vs {detm}")

        # Project Cap 0 orthogonally onto its equilateral base face to verify planar concavity + curvatures
        T0, T1, T2 = Q0[0], Q0[1], Q0[2]
        n0 = cross3(sub3(T1, T0), sub3(T2, T0))
        n0_sq = dot3(n0, n0)
        P3_0: list[tuple[Fraction, Fraction, Fraction]] = []
        H0: list[Fraction] = []
        for q in Q0:
            h_val = dot3(sub3(q, T0), n0) / n0_sq
            H0.append(h_val)
            P3_0.append(sub3(q, scale3(h_val, n0)))

        planar = _check_planar_3d_cap_exact(P3_0, H0, n0, F0, n_rim=3)
        feat3_sq, diam3_sq = _exact_feature_size_sq_3d(pts3, faces3)
        log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
        h_max = max(H0)
        zmax_sq_over_d_sq = (h_max * h_max * n0_sq) / planar["diam_sq"]
        z_max_over_D = 10.0 ** (0.5 * frac_log10(zmax_sq_over_d_sq))

        metrics = {
            "kind": "closed_polyhedron",
            "architecture": "regular_tetrahedron_4_congruent_equilateral_caps",
            "finite_z_certified": True,
            "V": V,
            "E": E,
            "F": F,
            "n_rim": 3,
            "cap_V": n_cap,
            "cap_F": F_cap,
            "min_deg": min(degs),
            "num_deg3": sum(1 for deg in degs if deg == 3),
            "halfspace_checks": halfspace_checks,
            "cap_concavity_pairs_checked": planar["concavity_pairs_checked"],
            "theta_min_deg": round(tmin_3d, 6),
            "theta_max_deg": round(tmax_3d, 6),
            "theta_min_flat_deg": planar["theta_min_flat_deg"],
            "theta_max_flat_deg": planar["theta_max_flat_deg"],
            "Z_max_over_D": round(z_max_over_D, 6) if z_max_over_D >= 1e-4 else float(f"{z_max_over_D:.6e}"),
            "top_d_min_over_D": planar["d_min_over_D"],
            "top_log10_d_min_over_D": planar["log10_d_min_over_D"],
            "feature_size_over_D": float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0,
            "log10_feature_size_over_D": round(log10_feat3_D, 4),
            "top_feature_size_over_D": planar["feature_size_over_D"],
            "top_log10_feature_size_over_D": planar["log10_feature_size_over_D"],
            "max_p_denom_bits": max(c.denominator.bit_length() for pt in pts3 for c in pt),
            "max_z_denom_bits": max(h.denominator.bit_length() for h in H0),
        }
        return {
            "metrics": metrics,
            "cap0_P3": P3_0,
            "cap0_kappas": planar["kappas"],
            "cap0_fans": planar["fans"],
        }


def _exact_feature_size_sq_3d_polygons(
    Q: list[tuple[Fraction, Fraction, Fraction]],
    polygons: list[tuple[int, ...]],
) -> tuple[Fraction, Fraction, Fraction]:
    """
    100% exact Fraction minimum squared Euclidean distance between any vertex v
    and any non-incident polygon edge segment (u, w) in 3D, together with exact
    minimum vertex-vertex squared distance and exact 3D diameter squared.
    """
    n = len(Q)
    L = 1
    for x, y, z in Q:
        L = math.lcm(L, x.denominator, y.denominator, z.denominator)
    I = [(int(x * L), int(y * L), int(z * L)) for x, y, z in Q]

    edges_set: set[tuple[int, int]] = set()
    for poly in polygons:
        k = len(poly)
        for idx in range(k):
            u, w = poly[idx], poly[(idx + 1) % k]
            edges_set.add((u, w) if u < w else (w, u))
    edges = sorted(edges_set)

    diam_sq_int = 0
    min_vv_sq_int: int | None = None
    for i in range(n):
        px, py, pz = I[i]
        for j in range(i + 1, n):
            qx, qy, qz = I[j]
            d2 = (px - qx) ** 2 + (py - qy) ** 2 + (pz - qz) ** 2
            if d2 > diam_sq_int:
                diam_sq_int = d2
            if min_vv_sq_int is None or d2 < min_vv_sq_int:
                min_vv_sq_int = d2
    assert diam_sq_int > 0 and min_vv_sq_int is not None and min_vv_sq_int > 0

    best_num = min_vv_sq_int
    best_den = 1
    for u, w in edges:
        ax, ay, az = I[u]
        bx, by, bz = I[w]
        min_x, max_x = (ax, bx) if ax < bx else (bx, ax)
        min_y, max_y = (ay, by) if ay < by else (by, ay)
        min_z, max_z = (az, bz) if az < bz else (bz, az)
        dx, dy, dz = bx - ax, by - ay, bz - az
        l2 = dx * dx + dy * dy + dz * dz
        for v in range(n):
            if v == u or v == w:
                continue
            vx, vy, vz = I[v]
            bx_d = min_x - vx if vx < min_x else (vx - max_x if vx > max_x else 0)
            by_d = min_y - vy if vy < min_y else (vy - max_y if vy > max_y else 0)
            bz_d = min_z - vz if vz < min_z else (vz - max_z if vz > max_z else 0)
            if (bx_d * bx_d + by_d * by_d + bz_d * bz_d) * best_den >= best_num:
                continue
            apx, apy, apz = vx - ax, vy - ay, vz - az
            t_num = apx * dx + apy * dy + apz * dz
            if t_num <= 0:
                num, den = apx * apx + apy * apy + apz * apz, 1
            elif t_num >= l2:
                bpx, bpy, bpz = vx - bx, vy - by, vz - bz
                num, den = bpx * bpx + bpy * bpy + bpz * bpz, 1
            else:
                cx_ = apy * dz - apz * dy
                cy_ = apz * dx - apx * dz
                cz_ = apx * dy - apy * dx
                num, den = cx_ * cx_ + cy_ * cy_ + cz_ * cz_, l2
            if num * best_den < best_num * den:
                best_num = num
                best_den = den

    L2 = L * L
    return Fraction(best_num, best_den * L2), Fraction(min_vv_sq_int, L2), Fraction(diam_sq_int, L2)


def check_polygonal_closed_3d_exact(d: dict[str, Any]) -> dict[str, Any]:
    """100% Exact Fraction verifier for a closed strictly convex polygonal 3D polyhedron."""
    pts3 = [
        (Fraction(pt[0]), Fraction(pt[1]), Fraction(pt[2]))
        for pt in d["pts3_exact"]
    ]
    polygons = [tuple(int(i) for i in pf) for pf in d["polygons"]]
    V = len(pts3)
    F = len(polygons)
    if len(set(pts3)) != V:
        raise AssertionError("Duplicate 3D vertex coordinates in polygonal polyhedron")

    L = 1
    for x, y, z in pts3:
        L = math.lcm(L, x.denominator, y.denominator, z.denominator)
    I = [(int(x * L), int(y * L), int(z * L)) for x, y, z in pts3]

    dir_edge_face: dict[tuple[int, int], int] = {}
    v_out_next: list[dict[int, int]] = [{} for _ in range(V)]
    poly_normals: list[tuple[int, int, int]] = []
    halfspace_checks = 0
    coplanar_checks = 0
    turn_checks = 0
    tmin_3d = 180.0
    tmax_3d = 0.0
    face_hist: dict[str, int] = {}

    for fi, poly in enumerate(polygons):
        k = len(poly)
        if k < 3 or len(set(poly)) != k:
            raise AssertionError(f"Invalid polygon {fi}: {poly}")
        face_hist[str(k)] = face_hist.get(str(k), 0) + 1
        a, b, c = poly[0], poly[1], poly[2]
        ux, uy, uz = I[b][0] - I[a][0], I[b][1] - I[a][1], I[b][2] - I[a][2]
        vx, vy, vz = I[c][0] - I[a][0], I[c][1] - I[a][1], I[c][2] - I[a][2]
        nx = uy * vz - uz * vy
        ny = uz * vx - ux * vz
        nz = ux * vy - uy * vx
        if nx == 0 and ny == 0 and nz == 0:
            raise AssertionError(f"Degenerate normal on polygon {fi}")
        rhs = nx * I[a][0] + ny * I[a][1] + nz * I[a][2]
        poly_set = set(poly)
        for vi in range(V):
            val = nx * I[vi][0] + ny * I[vi][1] + nz * I[vi][2]
            if vi in poly_set:
                if val != rhs:
                    raise AssertionError(f"Polygon {fi} vertex {vi} not coplanar")
                coplanar_checks += 1
            else:
                if val >= rhs:
                    raise AssertionError(f"Strict 3D convexity failed: polygon {fi} vs vertex {vi}")
                halfspace_checks += 1
        for i in range(k):
            p0, p1, p2 = poly[i], poly[(i + 1) % k], poly[(i + 2) % k]
            e1x, e1y, e1z = I[p1][0] - I[p0][0], I[p1][1] - I[p0][1], I[p1][2] - I[p0][2]
            e2x, e2y, e2z = I[p2][0] - I[p1][0], I[p2][1] - I[p1][1], I[p2][2] - I[p1][2]
            cx = e1y * e2z - e1z * e2y
            cy = e1z * e2x - e1x * e2z
            cz = e1x * e2y - e1y * e2x
            if cx * nx + cy * ny + cz * nz <= 0:
                raise AssertionError(f"Polygon {fi} not strictly convex at vertex {p1}")
            turn_checks += 1
            ang = exact_angle_3d_deg(sub3(pts3[p0], pts3[p1]), sub3(pts3[p2], pts3[p1]))
            if ang < tmin_3d:
                tmin_3d = ang
            if ang > tmax_3d:
                tmax_3d = ang
        for i in range(k):
            u, v = poly[i], poly[(i + 1) % k]
            w_prev = poly[(i - 1) % k]
            if (u, v) in dir_edge_face:
                raise AssertionError(f"Duplicate directed edge {(u, v)}")
            dir_edge_face[(u, v)] = fi
            if v in v_out_next[u]:
                raise AssertionError(f"Non-manifold vertex {u}")
            v_out_next[u][v] = w_prev
        poly_normals.append((nx, ny, nz))

    undir_edges: set[tuple[int, int]] = set()
    for (u, v), f1 in dir_edge_face.items():
        if (v, u) not in dir_edge_face:
            raise AssertionError(f"Unpaired directed edge {(u, v)}")
        f2 = dir_edge_face[(v, u)]
        if f1 == f2:
            raise AssertionError(f"Self-adjacent polygon {f1}")
        n1, n2 = poly_normals[f1], poly_normals[f2]
        if (
            n1[1] * n2[2] - n1[2] * n2[1] == 0
            and n1[2] * n2[0] - n1[0] * n2[2] == 0
            and n1[0] * n2[1] - n1[1] * n2[0] == 0
        ):
            raise AssertionError(f"Adjacent polygons {f1} and {f2} are coplanar across {(u, v)}")
        undir_edges.add((u, v) if u < v else (v, u))

    E = len(undir_edges)
    if V - E + F != 2:
        raise AssertionError(f"Euler mismatch: V={V}, E={E}, F={F}")

    degs = []
    for u in range(V):
        nxt = v_out_next[u]
        if len(nxt) < 3:
            raise AssertionError(f"Vertex {u} has degree {len(nxt)} < 3")
        st = next(iter(nxt))
        cyc = [st]
        cur = nxt[st]
        while cur != st and len(cyc) <= len(nxt):
            cyc.append(cur)
            cur = nxt[cur]
        if len(cyc) != len(nxt) or cur != st:
            raise AssertionError(f"Disconnected vertex link at {u}")
        degs.append(len(nxt))

    dual_adj: list[set[int]] = [set() for _ in range(F)]
    for (u, v), f1 in dir_edge_face.items():
        dual_adj[f1].add(dir_edge_face[(v, u)])
    vis = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        for nb in dual_adj[cur]:
            if nb not in vis:
                vis.add(nb)
                q.append(nb)
    if len(vis) != F:
        raise AssertionError(f"Dual graph disconnected: {len(vis)} != {F}")

    # Optional 4-cap partition & congruence verification
    cell_vertices = d.get("cell_vertices")
    cell_polygons = d.get("cell_polygons")
    z0_over_D = None
    z2_over_D = None
    top_d_min_over_D = None
    top_log10_d = None
    top_feat_over_D = None
    top_log10_feat = None
    max_z_denom_bits = 0
    if cell_vertices and cell_polygons and len(cell_vertices) == 4 and len(cell_polygons) == 4:
        if sorted(fi for cp in cell_polygons for fi in cp) != list(range(F)):
            raise AssertionError("cell_polygons does not partition 0..F-1")
        for cA, cB in ((0, 1), (2, 3)):
            vA = [pts3[v] for v in cell_vertices[cA]]
            vB = [pts3[v] for v in cell_vertices[cB]]
            if len(vA) != len(vB):
                raise AssertionError(f"Cell size mismatch {cA} vs {cB}")
            for i in range(len(vA)):
                for j in range(i + 1, len(vA)):
                    dA = sub3(vA[i], vA[j])
                    dB = sub3(vB[i], vB[j])
                    if dot3(dA, dA) != dot3(dB, dB):
                        raise AssertionError(f"Congruence distance mismatch between cells {cA} & {cB}")
            detA = dot3(cross3(sub3(vA[1], vA[0]), sub3(vA[2], vA[0])), sub3(vA[3], vA[0]))
            detB = dot3(cross3(sub3(vB[1], vB[0]), sub3(vB[2], vB[0])), sub3(vB[3], vB[0]))
            if not (detA == detB and detA != 0):
                raise AssertionError(f"Congruence orientation mismatch between cells {cA} & {cB}")

    feat3_sq, min_vv3_sq, diam3_sq = _exact_feature_size_sq_3d_polygons(pts3, polygons)
    log10_feat3_D = 0.5 * (frac_log10(feat3_sq) - frac_log10(diam3_sq))
    log10_dmin3_D = 0.5 * (frac_log10(min_vv3_sq) - frac_log10(diam3_sq))

    if cell_vertices and cell_polygons and len(cell_vertices) == 4:
        def _cap_height_and_metrics(ci: int):
            cv = cell_vertices[ci]
            imap = {gv: lv for lv, gv in enumerate(cv)}
            Qc = [pts3[gv] for gv in cv]
            T0, T1, T2 = Qc[0], Qc[1], Qc[2]
            nc = cross3(sub3(T1, T0), sub3(T2, T0))
            if dot3(sub3(Qc[3], T0), nc) < 0:
                nc = (-nc[0], -nc[1], -nc[2])
            nc_sq = dot3(nc, nc)
            H_c = [dot3(sub3(q, T0), nc) / nc_sq for q in Qc]
            P3_c = [sub3(q, scale3(h, nc)) for q, h in zip(Qc, H_c)]
            local_polys = [tuple(imap[v] for v in polygons[fi]) for fi in cell_polygons[ci]]
            f_sq, vv_sq, d_sq = _exact_feature_size_sq_3d_polygons(P3_c, local_polys)
            h_max = max(H_c)
            z_over_d = 10.0 ** (0.5 * (frac_log10(h_max * h_max * nc_sq) - frac_log10(diam3_sq)))
            return z_over_d, H_c, f_sq, vv_sq, d_sq

        z0_over_D, H0, f0_sq, vv0_sq, d0_sq = _cap_height_and_metrics(0)
        z2_over_D, _H2, _f2, _vv2, _d2 = _cap_height_and_metrics(2)
        top_log10_d = 0.5 * (frac_log10(vv0_sq) - frac_log10(d0_sq))
        top_log10_feat = 0.5 * (frac_log10(f0_sq) - frac_log10(d0_sq))
        top_d_min_over_D = float(f"{10.0 ** top_log10_d:.6e}")
        top_feat_over_D = float(f"{10.0 ** top_log10_feat:.6e}")
        max_z_denom_bits = max(h.denominator.bit_length() for h in H0)

    metrics: dict[str, Any] = {
        "kind": "closed_polyhedron",
        "architecture": str(d.get("architecture", "polygonal_closed_3d")),
        "polygonal": True,
        "finite_z_certified": True,
        "V": V,
        "E": E,
        "F": F,
        "face_breakdown": dict(sorted(face_hist.items(), key=lambda kv: int(kv[0]))),
        "n_rim": 3,
        "cap_V": len(cell_vertices[0]) if cell_vertices else None,
        "cap_F": len(cell_polygons[0]) if cell_polygons else None,
        "weak_cap_V": len(cell_vertices[2]) if cell_vertices else None,
        "weak_cap_F": len(cell_polygons[2]) if cell_polygons else None,
        "min_deg": min(degs),
        "max_deg": max(degs),
        "num_deg3": sum(1 for deg in degs if deg == 3),
        "halfspace_checks": halfspace_checks,
        "coplanar_checks": coplanar_checks,
        "turn_checks": turn_checks,
        "theta_min_deg": round(tmin_3d, 6),
        "theta_max_deg": round(tmax_3d, 6),
        "d_min_over_D": float(f"{10.0 ** log10_dmin3_D:.6e}") if log10_dmin3_D > -300 else 0.0,
        "log10_d_min_over_D": round(log10_dmin3_D, 4),
        "feature_size_over_D": float(f"{10.0 ** log10_feat3_D:.6e}") if log10_feat3_D > -300 else 0.0,
        "log10_feature_size_over_D": round(log10_feat3_D, 4),
        "max_p_denom_bits": max(c.denominator.bit_length() for pt in pts3 for c in pt),
    }
    if z0_over_D is not None:
        metrics["Z_max_over_D"] = float(f"{z0_over_D:.6e}")
        metrics["Z_weak_over_D"] = float(f"{z2_over_D:.6e}")
        metrics["top_d_min_over_D"] = top_d_min_over_D
        metrics["top_log10_d_min_over_D"] = round(top_log10_d, 4)
        metrics["top_feature_size_over_D"] = top_feat_over_D
        metrics["top_log10_feature_size_over_D"] = round(top_log10_feat, 4)
        metrics["max_z_denom_bits"] = max_z_denom_bits
    return {"metrics": metrics}


# ---------------------------------------------------------------------------
# 100% Exact Fraction Z3 CEGAR Cut-Forest Verifier (ZERO Float64 Screening!)
# ---------------------------------------------------------------------------

def cone_extremes_exact(
    P: list[tuple[Fraction, Fraction]],
    v: int,
    a1: int,
    a2: int,
    b1: int,
    b2: int,
) -> tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]:
    r1 = sub2(P[a1], P[v])
    r2 = sub2(P[a2], P[v])
    r3 = sub2(P[v], P[b1])
    r4 = sub2(P[v], P[b2])
    R = [r1, r2, r3, r4]
    e_start = None
    e_end = None
    for r in R:
        ds = [det2(r, x) for x in R]
        if all(d >= 0 for d in ds) and any(d > 0 for d in ds):
            e_start = r
            break
    for r in R:
        ds = [det2(x, r) for x in R]
        if all(d >= 0 for d in ds) and any(d > 0 for d in ds):
            e_end = r
            break
    if e_start is None or e_end is None:
        raise AssertionError(f"Failed exact cone_extremes at v={v}")
    return e_start, e_end


def build_fan_tests_exact(
    P: list[tuple[Fraction, Fraction]],
    fans: list[list[int]],
    n_rim: int = 3,
    mode: str = "A",
    hub_spec: list[tuple[int, tuple[int, int], tuple[int, int]]] | None = None,
) -> list[tuple[int, bool, list[int], list[int], tuple[Fraction, Fraction], tuple[Fraction, Fraction]]]:
    n = len(P)
    tests = []
    if mode == "A":
        for v, (a1, a2), (b1, b2) in (hub_spec or []):
            sp = fans[v]
            d = len(sp)
            q1 = sp.index(a1)
            assert sp[(q1 + 1) % d] == a2
            q2 = sp.index(b1)
            assert sp[(q2 + 1) % d] == b2
            arc = []
            idx = (q1 + 1) % d
            while True:
                arc.append(sp[idx])
                if idx == q2:
                    break
                idx = (idx + 1) % d
            comp = [w for w in sp if w not in arc]
            es, ee = cone_extremes_exact(P, v, a1, a2, b1, b2)
            tests.append((v, False, arc, comp, es, ee))
        return tests

    v_start = n_rim if mode == "B" else 0
    for v in range(v_start, n):
        sp = fans[v]
        if v >= n_rim:
            d = len(sp)
            for q1 in range(d):
                for q2 in range(q1 + 1, d):
                    if q2 == q1 + 1 or (q1 == 0 and q2 == d - 1):
                        continue
                    a1, a2 = sp[q1], sp[(q1 + 1) % d]
                    b1, b2 = sp[q2], sp[(q2 + 1) % d]
                    arc = [sp[k] for k in range(q1 + 1, q2 + 1)]
                    comp = [sp[k] for k in range(d) if not (q1 < k <= q2)]
                    es, ee = cone_extremes_exact(P, v, a1, a2, b1, b2)
                    tests.append((v, False, arc, comp, es, ee))
        else:
            d = len(sp) - 1
            for q1 in range(d):
                for q2 in range(q1 + 1, d):
                    if q2 == q1 + 1:
                        continue
                    a1, a2 = sp[q1], sp[q1 + 1]
                    b1, b2 = sp[q2], sp[q2 + 1]
                    arc = [sp[k] for k in range(q1 + 1, q2 + 1)]
                    es, ee = cone_extremes_exact(P, v, a1, a2, b1, b2)
                    tests.append((v, True, arc, [], es, ee))
    return tests


def make_min_edge_clause_exact(
    x: int,
    W_xy: list[Fraction],
    sub_x: set[int],
    n_rim: int,
    n: int,
) -> tuple[list[int], list[int]]:
    neg_in = sorted([z for z in sub_x if z != x and W_xy[z] < 0], key=lambda z: W_xy[z])
    pos_out = sorted([u for u in range(n_rim, n) if u not in sub_x and W_xy[u] > 0], key=lambda u: -W_xy[u])
    pos_in_sum = sum((W_xy[u] for u in sub_x if u != x and W_xy[u] > 0), Fraction(0))

    ins: list[int] = []
    neg_sum = Fraction(0)
    for z in neg_in:
        ins.append(z)
        neg_sum += W_xy[z]
        if neg_sum + pos_in_sum < 0:
            break
    assert neg_sum + pos_in_sum < 0

    rem_pos = sum((W_xy[u] for u in pos_out), Fraction(0))
    outs: list[int] = []
    for u in pos_out:
        if neg_sum + pos_in_sum + rem_pos < 0:
            break
        outs.append(u)
        rem_pos -= W_xy[u]
    assert neg_sum + pos_in_sum + rem_pos < 0

    for i in range(len(ins) - 1, -1, -1):
        if neg_sum - W_xy[ins[i]] + pos_in_sum + rem_pos < 0:
            neg_sum -= W_xy[ins[i]]
            ins.pop(i)
    for i in range(len(outs) - 1, -1, -1):
        if neg_sum + pos_in_sum + rem_pos + W_xy[outs[i]] < 0:
            rem_pos += W_xy[outs[i]]
            outs.pop(i)
    return ins, outs


def make_min_fan_sets_exact(
    c1: list[Fraction],
    c2: list[Fraction],
    sign: int,
    zs_in: set[int],
    excluded_v: int,
    n_rim: int,
    n: int,
) -> tuple[list[int], list[int]]:
    v1 = [sign * c1[z] for z in range(n)]
    v2 = [sign * c2[z] for z in range(n)]
    in_pos = sorted(
        [z for z in zs_in if v1[z] > 0 or v2[z] > 0],
        key=lambda z: -(abs(v1[z]) + abs(v2[z])),
    )

    def check(ins_s: set[int], outs_s: set[int]) -> bool:
        lb1 = Fraction(0)
        lb2 = Fraction(0)
        for z in range(n_rim, n):
            if z == excluded_v:
                continue
            if z in ins_s:
                lb1 += v1[z]
                lb2 += v2[z]
            elif z not in outs_s:
                if v1[z] < 0:
                    lb1 += v1[z]
                if v2[z] < 0:
                    lb2 += v2[z]
        return lb1 > 0 and lb2 > 0

    all_neg_out = {
        u
        for u in range(n_rim, n)
        if u != excluded_v and u not in zs_in and (v1[u] < 0 or v2[u] < 0)
    }
    ins_s: set[int] = set()
    for z in in_pos:
        ins_s.add(z)
        if check(ins_s, all_neg_out):
            break
    assert check(ins_s, all_neg_out)
    for z in sorted(ins_s, key=lambda z: abs(v1[z]) + abs(v2[z])):
        ins_s.remove(z)
        if not check(ins_s, all_neg_out):
            ins_s.add(z)

    outs_s: set[int] = set()
    if not check(ins_s, outs_s):
        for u in sorted(
            all_neg_out,
            key=lambda u: -(max(-v1[u], Fraction(0)) + max(-v2[u], Fraction(0))),
        ):
            outs_s.add(u)
            if check(ins_s, outs_s):
                break
    assert check(ins_s, outs_s)
    for u in sorted(outs_s, key=lambda u: max(-v1[u], Fraction(0)) + max(-v2[u], Fraction(0))):
        outs_s.remove(u)
        if not check(ins_s, outs_s):
            outs_s.add(u)
    return sorted(ins_s), sorted(outs_s)


def _compute_interior_cut_dominators(
    fans: list[list[int]],
    n: int,
    n_rim: int,
) -> dict[int, tuple[int, set[int]]]:
    """Find smallest interior cut-vertex dominator (c, component) for each interior vertex."""
    int_adj = {v: [w for w in fans[v] if w >= n_rim] for v in range(n_rim, n)}
    all_int = set(range(n_rim, n))
    best_cut: dict[int, tuple[int, set[int]]] = {}
    for c in range(n_rim, n):
        rem = all_int - {c}
        seen: set[int] = set()
        comps: list[set[int]] = []
        for s in rem:
            if s in seen:
                continue
            comp = {s}
            q = deque([s])
            seen.add(s)
            while q:
                u = q.popleft()
                for w in int_adj[u]:
                    if w != c and w not in seen:
                        seen.add(w)
                        comp.add(w)
                        q.append(w)
            comps.append(comp)
        if len(comps) > 1:
            for comp in comps:
                if len(comp) < len(all_int) - 1:
                    for x in comp:
                        if x not in best_cut or len(comp) < len(best_cut[x][1]):
                            best_cut[x] = (c, comp)
    return best_cut


def _make_min_edge_clause_cut(
    x: int,
    W_xy: list[int],
    sub_x: set[int],
    n_rim: int,
    n: int,
    local_cut: dict[int, tuple[int, set[int]]],
) -> tuple[list[int], list[int]]:
    forced_outs: list[int] = []
    allowed_pos: set[int] | None = None
    if x in local_cut:
        c, comp = local_cut[x]
        if c not in sub_x:
            forced_outs.append(c)
            allowed_pos = comp
    neg_in = sorted([z for z in sub_x if z != x and W_xy[z] < 0], key=lambda z: W_xy[z])
    if allowed_pos is not None:
        pos_out = sorted([u for u in allowed_pos if u not in sub_x and W_xy[u] > 0], key=lambda u: -W_xy[u])
    else:
        pos_out = sorted([u for u in range(n_rim, n) if u not in sub_x and W_xy[u] > 0], key=lambda u: -W_xy[u])
    pos_in_sum = sum(W_xy[u] for u in sub_x if u != x and W_xy[u] > 0)
    ins: list[int] = []
    neg_sum = 0
    for z in neg_in:
        ins.append(z)
        neg_sum += W_xy[z]
        if neg_sum + pos_in_sum < 0:
            break
    assert neg_sum + pos_in_sum < 0
    rem_pos = sum(W_xy[u] for u in pos_out)
    outs: list[int] = []
    for u in pos_out:
        if neg_sum + pos_in_sum + rem_pos < 0:
            break
        outs.append(u)
        rem_pos -= W_xy[u]
    assert neg_sum + pos_in_sum + rem_pos < 0
    for i in range(len(ins) - 1, -1, -1):
        z = ins[i]
        if neg_sum - W_xy[z] + pos_in_sum + rem_pos < 0:
            neg_sum -= W_xy[z]
            ins.pop(i)
    for i in range(len(outs) - 1, -1, -1):
        u = outs[i]
        if neg_sum + pos_in_sum + rem_pos + W_xy[u] < 0:
            rem_pos += W_xy[u]
            outs.pop(i)
    all_outs = list(forced_outs)
    for u in outs:
        if u not in all_outs:
            all_outs.append(u)
    if forced_outs:
        assert allowed_pos is not None
        ext_pos = sum(W_xy[u] for u in range(n_rim, n) if u != x and u not in allowed_pos and W_xy[u] > 0)
        if neg_sum + pos_in_sum + rem_pos + ext_pos < 0:
            all_outs = outs
    return ins, all_outs


def _verify_cap_z3_pure_cut_factorized(
    P: list[Any],
    kappas: list[Fraction],
    fans: list[list[int]],
    n_rim: int,
    t0: float,
) -> dict[str, Any]:
    """
    100% exact arbitrary-precision LCM integer cut-factorized Z3 CEGAR for large
    pure-edgeScore caps (mode='A', zero vertex-fan witnesses).
    """
    import z3

    n = len(P)
    is_3d = len(P[0]) == 3
    Lp = math.lcm(*(c.denominator for pt in P for c in pt))
    Lk = math.lcm(*(k.denominator for k in kappas[n_rim:]))
    P_int = [tuple(int(c * Lp) for c in pt) for pt in P]
    K_int = [0] * n_rim + [int(k * Lk) for k in kappas[n_rim:]]

    best_cut = _compute_interior_cut_dominators(fans, n, n_rim)
    cut_verts = {c for (c, _) in best_cut.values()}
    C_global = {v for v in range(n_rim, n) if (v not in best_cut) or (v in cut_verts)}
    local_cut = {x: (c, comp) for x, (c, comp) in best_cut.items() if x not in C_global and c in C_global}

    W: dict[tuple[int, int], list[int]] = {}
    for x in range(n_rim, n):
        px = P_int[x]
        if is_3d:
            diffs3 = [(px[0] - P_int[z][0], px[1] - P_int[z][1], px[2] - P_int[z][2]) for z in range(n)]
            for y in fans[x]:
                dyx3 = (P_int[y][0] - px[0], P_int[y][1] - px[1], P_int[y][2] - px[2])
                W[(x, y)] = [0] * n_rim + [
                    K_int[z] * (dyx3[0] * diffs3[z][0] + dyx3[1] * diffs3[z][1] + dyx3[2] * diffs3[z][2])
                    for z in range(n_rim, n)
                ]
        else:
            diffs2 = [(px[0] - P_int[z][0], px[1] - P_int[z][1]) for z in range(n)]
            for y in fans[x]:
                dyx2 = (P_int[y][0] - px[0], P_int[y][1] - px[1])
                W[(x, y)] = [0] * n_rim + [
                    K_int[z] * (dyx2[0] * diffs2[z][0] + dyx2[1] * diffs2[z][1])
                    for z in range(n_rim, n)
                ]

    s = z3.SimpleSolver()
    clauses = []
    e: dict[tuple[int, int], Any] = {}
    for x in range(n_rim, n):
        lits = []
        for y in fans[x]:
            var = z3.Bool(f"e_{x}_{y}")
            e[(x, y)] = var
            lits.append(var)
        clauses.append(z3.Or(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append(z3.Or(z3.Not(lits[i]), z3.Not(lits[j])))

    pa: dict[tuple[int, int], Any] = {}
    scope: dict[int, set[int]] = {}
    for x in range(n_rim, n):
        sc = (local_cut[x][1] | {local_cut[x][0]}) if x in local_cut else set(range(n_rim, n))
        scope[x] = sc
        for z in sc:
            if z != x:
                pa[(x, z)] = z3.Bool(f"pa_{x}_{z}")
    for (x, z), v_xz in pa.items():
        if x < z and (z, x) in pa:
            clauses.append(z3.Or(z3.Not(v_xz), z3.Not(pa[(z, x)])))
    for x in range(n_rim, n):
        sc = scope[x]
        for z in sc:
            if z == x:
                continue
            for y in fans[z]:
                ne = z3.Not(e[(z, y)])
                if y < n_rim:
                    clauses.append(z3.Or(ne, z3.Not(pa[(x, z)])))
                elif y == x:
                    clauses.append(z3.Or(ne, pa[(x, z)]))
                elif y in sc:
                    clauses.append(z3.Or(ne, z3.Not(pa[(x, y)]), pa[(x, z)]))
                    clauses.append(z3.Or(ne, pa[(x, y)], z3.Not(pa[(x, z)])))
                else:
                    assert x in local_cut and z == local_cut[x][0]
                    clauses.append(z3.Or(ne, z3.Not(pa[(x, z)])))

    for x in range(n_rim, n):
        has_cut = x in local_cut
        c_cut, comp_cut = local_cut[x] if has_cut else (None, None)
        for y in fans[x]:
            row = W[(x, y)]
            if has_cut:
                assert c_cut is not None and comp_cut is not None
                pos = sorted([u for u in comp_cut if u != x and row[u] > 0], key=lambda u: -row[u])
                base_outs = [c_cut]
                z_iter = comp_cut
            else:
                pos = sorted([u for u in range(n_rim, n) if u != x and row[u] > 0], key=lambda u: -row[u])
                base_outs = []
                z_iter = range(n_rim, n)
            max_pos = sum(row[u] for u in pos)
            for z in z_iter:
                if z == x or row[z] >= 0:
                    continue
                rem = max_pos
                outs = []
                for u in pos:
                    if row[z] + rem < 0:
                        break
                    outs.append(u)
                    rem -= row[u]
                    if len(outs) > 4:
                        break
                if row[z] + rem < 0 and len(outs) <= 4:
                    clauses.append(
                        z3.Or([z3.Not(e[(x, y)]), z3.Not(pa[(x, z)])] + [pa[(x, u)] for u in base_outs + outs])
                    )
    s.add(clauses)

    iters = 0
    edge_clauses = 0
    while True:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "mode": "A",
                "iters": iters,
                "edge_clauses": edge_clauses,
                "fan_clauses": 0,
                "time_s": round(time.time() - t0, 3),
            }
        if r != z3.sat:
            raise AssertionError(f"Unexpected Z3 result: {r}")
        m = s.model()
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        children: list[list[int]] = [[] for _ in range(n)]
        for x in range(n_rim, n):
            for y in fans[x]:
                if z3.is_true(m.evaluate(e[(x, y)], model_completion=True)):
                    par[x] = y
                    children[y].append(x)
                    break
            assert par[x] != -1
        sub: list[set[int] | None] = [None] * n

        def get_sub(v: int) -> set[int]:
            if sub[v] is not None:
                return sub[v]  # type: ignore[return-value]
            st = {v} if v >= n_rim else set()
            for ch_v in children[v]:
                st |= get_sub(ch_v)
            sub[v] = st
            return st

        for v in range(n_rim, n):
            get_sub(v)

        nc = []
        for x in range(n_rim, n):
            y = par[x]
            row = W[(x, y)]
            sx = sub[x]
            assert sx is not None
            if sum(row[z] for z in sx) < 0:
                ins, outs = _make_min_edge_clause_cut(x, row, sx, n_rim, n, local_cut)
                cl = [z3.Not(e[(x, y)])]
                sc = scope[x]
                c_x = local_cut[x][0] if x in local_cut else None
                for z in ins:
                    if z == x:
                        continue
                    if z in sc:
                        cl.append(z3.Not(pa[(x, z)]))
                    else:
                        assert c_x is not None
                        cl.append(z3.Not(pa[(x, c_x)]))
                        cl.append(z3.Not(pa[(c_x, z)]))
                for u in outs:
                    if u == x:
                        continue
                    if u in sc:
                        cl.append(pa[(x, u)])
                    else:
                        assert c_x is not None
                        cl.append(pa[(c_x, u)])
                nc.append(z3.Or(cl))
                edge_clauses += 1
        if not nc:
            raise AssertionError(f"SAT (surviving cut forest found under mode=A): par={par}")
        s.add(nc)


def verify_cap_z3_exact(
    P: list[tuple[Fraction, Fraction]],
    kappas: list[Fraction],
    fans: list[list[int]],
    n_rim: int = 3,
    mode: str = "A",
    hub_spec: list[tuple[int, tuple[int, int], tuple[int, int]]] | None = None,
) -> dict[str, Any]:
    """
    100% exact Fraction Z3 CEGAR verification over ALL rim-rooted spanning forests.
    Proves UNSAT (every rim-rooted cut forest has an exact first-order overlap witness).
    """
    import z3  # Lazy import so --quick requires stdlib only

    t0 = time.time()
    n = len(P)
    is_3d = len(P[0]) == 3
    if is_3d and (mode != "A" or hub_spec):
        raise AssertionError("3D planar embedding Z3 verification supports pure edgeScore (mode='A', hub_spec=None)")
    fan_tests = [] if is_3d else build_fan_tests_exact(P, fans, n_rim=n_rim, mode=mode, hub_spec=hub_spec)
    if mode == "A" and not fan_tests and (n - n_rim) > 65:
        return _verify_cap_z3_pure_cut_factorized(P, kappas, fans, n_rim, t0)

    # Precompute exact Fraction edgeScore weights W[(x, y)][z]
    W: dict[tuple[int, int], list[Fraction]] = {}
    for x in range(n_rim, n):
        px = P[x]
        if is_3d:
            diffs3 = [sub3(px, P[z]) for z in range(n)]
            for y in fans[x]:
                dyx3 = sub3(P[y], px)
                W[(x, y)] = [Fraction(0)] * n_rim + [
                    kappas[z] * dot3(dyx3, diffs3[z]) for z in range(n_rim, n)
                ]
        else:
            diffs = [sub2(px, P[z]) for z in range(n)]
            for y in fans[x]:
                dyx = sub2(P[y], px)
                W[(x, y)] = [Fraction(0)] * n_rim + [
                    kappas[z] * dot2(dyx, diffs[z]) for z in range(n_rim, n)
                ]

    fc_cache: dict[int, tuple[list[Fraction], list[Fraction]]] = {}

    def get_fc(idx: int) -> tuple[list[Fraction], list[Fraction]]:
        if idx not in fc_cache:
            v, _is_rim, _arc, _comp, es, ee = fan_tests[idx]
            pv = P[v]
            c1 = [Fraction(0)] * n_rim + [
                kappas[z] * dot2(es, sub2(P[z], pv)) for z in range(n_rim, n)
            ]
            c2 = [Fraction(0)] * n_rim + [
                -kappas[z] * dot2(ee, sub2(P[z], pv)) for z in range(n_rim, n)
            ]
            fc_cache[idx] = (c1, c2)
        return fc_cache[idx]

    s = z3.SimpleSolver()
    Pvar = {(z, w): z3.Bool(f"P_{z}_{w}") for z in range(n_rim, n) for w in fans[z]}
    Dvar = {
        (z, x): z3.Bool(f"D_{z}_{x}")
        for z in range(n_rim, n)
        for x in range(n_rim, n)
        if z != x
    }

    clauses = []
    # Exactly one parent per interior vertex
    for z in range(n_rim, n):
        nbrs = fans[z]
        clauses.append(z3.Or([Pvar[(z, w)] for w in nbrs]))
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                clauses.append(z3.Or(z3.Not(Pvar[(z, nbrs[i])]), z3.Not(Pvar[(z, nbrs[j])])))
    # Acyclicity & exact descendant relation D(z, x) ("z is strict descendant of x")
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

    # Sound exact-Fraction eager binary clauses
    for x in range(n_rim, n):
        for y in fans[x]:
            wx = W[(x, y)]
            tot_pos = sum((val for val in wx[n_rim:] if val > 0), Fraction(0))
            for z in range(n_rim, n):
                if z != x and wx[z] < 0 and wx[z] + tot_pos < 0:
                    clauses.append(z3.Or(z3.Not(Pvar[(x, y)]), z3.Not(Dvar[(z, x)])))
    s.add(clauses)

    fan_vars: dict[int, tuple[Any, dict[int, dict[int, Any]]]] = {}

    def ensure_fv(idx: int) -> tuple[Any, dict[int, dict[int, Any]]]:
        if idx in fan_vars:
            return fan_vars[idx]
        v, is_rim, arc, comp, _es, _ee = fan_tests[idx]
        arc_s, comp_s = set(arc), set(comp)
        nc = []
        vPS = None
        if not is_rim:
            vPS = z3.Bool(f"PS_{idx}")
            for w in fans[v]:
                nc.append(z3.Or(z3.Not(Pvar[(v, w)]), vPS if w in arc_s else z3.Not(vPS)))
        A: dict[int, dict[int, Any]] = {1: {}, 2: {}}
        for side in ((1,) if is_rim else (1, 2)):
            sp = arc_s if side == 1 else comp_s
            for z in range(n_rim, n):
                if z != v:
                    A[side][z] = z3.Bool(f"A_{idx}_{side}_{z}")
            for z in range(n_rim, n):
                if z == v:
                    continue
                az = A[side][z]
                for w in fans[z]:
                    npzw = z3.Not(Pvar[(z, w)])
                    if w == v:
                        nc.append(z3.Or(npzw, az if z in sp else z3.Not(az)))
                    elif w < n_rim:
                        nc.append(z3.Or(npzw, z3.Not(az)))
                    else:
                        aw = A[side][w]
                        nc.append(z3.Or(npzw, z3.Not(az), aw))
                        nc.append(z3.Or(npzw, az, z3.Not(aw)))
        s.add(nc)
        fan_vars[idx] = (vPS, A)
        return fan_vars[idx]

    if mode == "A":
        for idx in range(len(fan_tests)):
            ensure_fv(idx)

    iters = 0
    edge_clauses = 0
    fan_clauses = 0
    while True:
        iters += 1
        r = s.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT",
                "mode": mode,
                "iters": iters,
                "edge_clauses": edge_clauses,
                "fan_clauses": fan_clauses,
                "time_s": round(time.time() - t0, 3),
            }
        if r != z3.sat:
            raise AssertionError(f"Unexpected Z3 result: {r}")

        m = s.model()
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        for z in range(n_rim, n):
            for w in fans[z]:
                if z3.is_true(m.evaluate(Pvar[(z, w)], model_completion=True)):
                    par[z] = w
                    break
            assert par[z] != -1

        sub: list[set[int]] = [set() for _ in range(n)]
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
                ins, outs = make_min_edge_clause_exact(x, wx, sub[x], n_rim, n)
                nc.append(
                    z3.Or(
                        [z3.Not(Pvar[(x, y)])]
                        + [z3.Not(Dvar[(z, x)]) for z in ins]
                        + [Dvar[(u, x)] for u in outs]
                    )
                )
                edge_clauses += 1

        if not nc:
            order = list(fan_vars.keys()) + [i for i in range(len(fan_tests)) if i not in fan_vars]
            for idx in order:
                v, is_rim, arc, comp, _es, _ee = fan_tests[idx]
                if not ch[v]:
                    continue
                use_comp = (not is_rim) and (par[v] in arc)
                spokes = comp if use_comp else arc
                side = 2 if use_comp else 1
                sign = -1 if use_comp else 1
                zs: set[int] = set()
                for w in spokes:
                    if w >= n_rim and par[w] == v:
                        zs |= sub[w]
                if not zs:
                    continue
                c1, c2 = get_fc(idx)
                s1 = sign * sum((c1[z] for z in zs), Fraction(0))
                s2 = sign * sum((c2[z] for z in zs), Fraction(0))
                if s1 > 0 and s2 > 0:
                    vPS, A = ensure_fv(idx)
                    ins, outs = make_min_fan_sets_exact(
                        c1, c2, sign, zs, -1 if is_rim else v, n_rim, n
                    )
                    lits = (
                        ([] if is_rim else [vPS if side == 1 else z3.Not(vPS)])
                        + [z3.Not(A[side][z]) for z in ins]
                        + [A[side][u] for u in outs]
                    )
                    nc.append(z3.Or(lits))
                    fan_clauses += 1
                    if len(nc) >= 3:
                        break

        if not nc:
            raise AssertionError(
                f"SAT (surviving cut forest found under mode={mode}): par={par}"
            )
        s.add(nc)


# ---------------------------------------------------------------------------
# Entrypoint & Catalog Generator
# ---------------------------------------------------------------------------

def verify_file(
    path: Path,
    repo_root: Path,
    run_full: bool = False,
    mode_override: str = "auto",
) -> dict[str, Any]:
    t0 = time.time()
    d = json.loads(path.read_text(encoding="utf-8"))
    rel = path.relative_to(repo_root).as_posix()
    group = "champions" if "champions" in path.parts else ("history" if "history" in path.parts else "other")

    if "closed_3d_s1" in d or "closed_3d_finite_z" in d or ("vertices_3d_exact" in d and "top_cap" in d and "bot_cap" in d):
        res3 = check_closed_3d_exact(d)
        entry: dict[str, Any] = {
            "id": path.stem,
            "path": rel,
            "group": group,
            **res3["metrics"],
            "geometry_verified": True,
            "geometry_time_s": round(time.time() - t0, 3),
        }
        if run_full:
            top_cap = res3["top_cap"]
            bot_cap = res3["bot_cap"]
            top_mode = top_cap["default_mode"] if mode_override == "auto" else mode_override
            bot_mode = bot_cap["default_mode"] if mode_override == "auto" else mode_override
            z3_top = verify_cap_z3_exact(
                top_cap["P"],
                res3["top_res"]["kappas"],
                res3["top_res"]["fans"],
                n_rim=top_cap["n_rim"],
                mode=top_mode,
                hub_spec=top_cap["hub_spec"],
            )
            z3_bot = verify_cap_z3_exact(
                bot_cap["P"],
                res3["bot_res"]["kappas"],
                res3["bot_res"]["fans"],
                n_rim=bot_cap["n_rim"],
                mode=bot_mode,
                hub_spec=bot_cap["hub_spec"],
            )
            entry["z3_verified"] = True
            entry["z3_top"] = z3_top
            entry["z3_bot"] = z3_bot
        return entry
    elif "pts3_exact" in d and "polygons" in d:
        res_poly = check_polygonal_closed_3d_exact(d)
        entry = {
            "id": path.stem,
            "path": rel,
            "group": group,
            **res_poly["metrics"],
            "geometry_verified": True,
            "geometry_time_s": round(time.time() - t0, 3),
        }
        return entry
    elif "closed_3d" in d or ("pts3_exact" in d and "faces" in d) or ("vertices_3d_exact" in d and "tet_vertices_exact" in d):
        res_tet = check_regtet_closed_3d_exact(d)
        entry = {
            "id": path.stem,
            "path": rel,
            "group": group,
            **res_tet["metrics"],
            "geometry_verified": True,
            "geometry_time_s": round(time.time() - t0, 3),
        }
        if run_full:
            z3_cap = verify_cap_z3_exact(
                res_tet["cap0_P3"],
                res_tet["cap0_kappas"],
                res_tet["cap0_fans"],
                n_rim=3,
                mode="A",
                hub_spec=None,
            )
            entry["z3_verified"] = True
            entry["z3_cap0"] = z3_cap
        return entry
    elif "Q3_exact" in d and ("barycentric_exact" in d or "lambdas_exact" in d or "barycentric_lambdas" in d):
        res_fz = check_finite_z_cap_exact(d)
        entry = {
            "id": path.stem,
            "path": rel,
            "group": group,
            **res_fz["metrics"],
            "geometry_verified": True,
            "geometry_time_s": round(time.time() - t0, 3),
        }
        if run_full:
            z3_res = verify_cap_z3_exact(
                res_fz["P3_base"],
                res_fz["kappas"],
                res_fz["fans"],
                n_rim=3,
                mode="A",
                hub_spec=None,
            )
            entry["z3_verified"] = True
            entry["z3"] = z3_res
        return entry
    else:
        cap = load_cap_dict(d)
        res = check_cap_exact(cap)
        entry = {
            "id": path.stem,
            "path": rel,
            "group": group,
            **res["metrics"],
            "geometry_verified": True,
            "geometry_time_s": round(time.time() - t0, 3),
        }
        if run_full:
            mode = cap["default_mode"] if mode_override == "auto" else mode_override
            z3_res = verify_cap_z3_exact(
                cap["P"],
                res["kappas"],
                res["fans"],
                n_rim=cap["n_rim"],
                mode=mode,
                hub_spec=cap["hub_spec"],
            )
            entry["z3_verified"] = True
            entry["z3"] = z3_res
        return entry


def format_summary_line(entry: dict[str, Any]) -> str:
    kind = entry["kind"]
    if kind == "closed_polyhedron":
        base = (
            f"[PASS] {entry['path']:58s} | 3D V={entry['V']:3d} F={entry['F']:3d} "
            f"min_deg={entry['min_deg']} HS={entry['halfspace_checks']:6d} "
            f"tmax={entry['theta_max_deg']:8.4f}d ({entry['geometry_time_s']:.2f}s)"
        )
        if entry.get("z3_verified"):
            if "z3_top" in entry:
                zt = entry["z3_top"]
                zb = entry["z3_bot"]
                base += f" | Z3: top={zt['status']}({zt['mode']},{zt['time_s']}s) bot={zb['status']}({zb['mode']},{zb['time_s']}s)"
            elif "z3_cap0" in entry:
                zc = entry["z3_cap0"]
                base += f" | Z3(4xCap0): {zc['status']}({zc['mode']},it={zc['iters']},{zc['time_s']}s)"
        return base
    else:
        tag = "CVX" if kind == "convex_cap" else "ABS"
        stk = "S" if entry["purely_stacked"] else "N"
        base = (
            f"[PASS] {entry['path']:58s} | {tag} V={entry['V']:2d}({entry['n_rim']}r,{stk}) F={entry['F']:3d} "
            f"d>={entry['min_int_deg']} tmax={entry['theta_max_deg']:8.4f}d "
            f"log10(d/D)={entry['log10_d_min_over_D']:7.2f} ({entry['geometry_time_s']:.2f}s)"
        )
        if entry.get("z3_verified"):
            zr = entry["z3"]
            base += f" | Z3={zr['status']}({zr['mode']},it={zr['iters']},{zr['time_s']}s)"
        return base


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Standalone 100% Exact Fraction + Z3 Verifier for Dürer Counterexamples."
    )
    mode_grp = parser.add_mutually_exclusive_group()
    mode_grp.add_argument(
        "--quick",
        action="store_true",
        help="Verify exact topology, strict convexity/concavity, 3D half-spaces, curvatures, and metrics (no Z3).",
    )
    mode_grp.add_argument(
        "--full",
        action="store_true",
        help="Run all --quick checks PLUS 100% exact Fraction Z3 CEGAR UNSAT proofs.",
    )
    parser.add_argument(
        "--mode",
        choices=["auto", "A", "B", "C"],
        default="auto",
        help="Fan-witness mode for --full Z3 verification (default: auto).",
    )
    parser.add_argument(
        "--write-catalog",
        type=Path,
        default=None,
        help="Write machine-computed metrics catalog JSON to this path.",
    )
    parser.add_argument(
        "paths",
        nargs="*",
        type=Path,
        help="Optional JSON files or directories to verify (default: examples/champions + examples/history).",
    )
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent
    run_full = bool(args.full)

    targets: list[Path] = []
    if args.paths:
        for p in args.paths:
            rp = p.resolve()
            if rp.is_dir():
                targets.extend(sorted(rp.rglob("*.json")))
            else:
                targets.append(rp)
    else:
        for sub in ("examples/champions", "examples/history"):
            d = repo_root / sub
            if d.is_dir():
                targets.extend(sorted(d.glob("*.json")))

    if not targets:
        print("No JSON files found to verify.", file=sys.stderr)
        return 1

    t_all = time.time()
    results: list[dict[str, Any]] = []
    failures: list[tuple[Path, str]] = []

    mode_label = "FULL (Exact Fraction + Z3 UNSAT)" if run_full else "QUICK (Exact Fraction Geometry + Convexity + Metrics)"
    print(f"=== verify_all.py: {mode_label} on {len(targets)} file(s) ===")

    for path in targets:
        try:
            entry = verify_file(path, repo_root=repo_root, run_full=run_full, mode_override=args.mode)
            results.append(entry)
            print(format_summary_line(entry))
        except Exception as exc:
            failures.append((path, f"{type(exc).__name__}: {exc}"))
            print(f"[FAIL] {path}: {type(exc).__name__}: {exc}", file=sys.stderr)

    print(
        f"=== Summary: {len(results)} passed, {len(failures)} failed in {time.time() - t_all:.2f}s ==="
    )

    if args.write_catalog is not None and not failures:
        catalog = {
            "generated_by": "verify/verify_all.py",
            "verification_mode": "full" if run_full else "quick",
            "count": len(results),
            "champions_count": sum(1 for r in results if r["group"] == "champions"),
            "history_count": sum(1 for r in results if r["group"] == "history"),
            "entries": results,
        }
        out_path = args.write_catalog
        if not out_path.is_absolute():
            out_path = repo_root / out_path
        out_path.write_text(json.dumps(catalog, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote exact catalog ({len(results)} entries) to {out_path}")

    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
