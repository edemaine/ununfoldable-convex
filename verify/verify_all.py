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
        or "Mode B" in str(d.get("architecture", ""))
        or z_geom is not None
    )
    has_pure_edge_claim = (
        isinstance(d.get("z3_global_modeA"), dict)
        or (isinstance(d.get("z3_results"), dict) and "mode_A_pure_edgeScore" in d["z3_results"])
        or (isinstance(d.get("audit"), dict) and "z3_pure_exact" in d["audit"])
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

        # Global strict concavity: ALL F * (V - 3) face-vertex pairs!
        pairs_checked = 0
        for fi, (a, b, c) in enumerate(faces):
            pa, pb, pc = P[a], P[b], P[c]
            za, zb, zc = z_lift[a], z_lift[b], z_lift[c]
            d1 = sub2(pb, pa)
            d2 = sub2(pc, pa)
            D = det2(d1, d2)
            for w in range(n):
                if w == a or w == b or w == c:
                    continue
                dw = sub2(P[w], pa)
                lb = det2(dw, d2) / D
                lc = det2(d1, dw) / D
                zp = (Fraction(1) - lb - lc) * za + lb * zb + lc * zc
                if not (z_lift[w] < zp):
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
      3. Exact coordinate consistency between closed_3d_s1 and (top_cap, bot_cap)
      4. Full exact cap concavity & curvature checks on both top_cap and bot_cap
    """
    c3 = d["closed_3d_s1"]
    pts3 = [(parse_frac(x), parse_frac(y), parse_frac(z)) for x, y, z in c3["pts3"]]
    faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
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

    # ALL exact 3D strict half-space inequalities
    halfspace_checks = 0
    for fi, (a, b, c) in enumerate(faces3):
        pa, pb, pc = pts3[a], pts3[b], pts3[c]
        nvec = cross3(sub3(pb, pa), sub3(pc, pa))
        if nvec == (0, 0, 0):
            raise AssertionError(f"Collinear 3D face {fi}")
        for vi in range(V):
            if vi == a or vi == b or vi == c:
                continue
            if not (dot3(nvec, sub3(pts3[vi], pa)) < 0):
                raise AssertionError(f"3D strict convexity failed at face {fi}, vertex {vi}")
            halfspace_checks += 1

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

    # Exact 3D-to-cap vertex coordinate matching
    pts3_set = set(pts3)
    top_Z = top_cap["Z"]
    bot_Z = bot_cap["Z"]
    assert top_Z is not None and bot_Z is not None
    for i in range(Vt):
        p3 = (top_cap["P"][i][0], top_cap["P"][i][1], top_Z[i])
        if p3 not in pts3_set:
            raise AssertionError(f"top_cap vertex {i} missing from closed_3d_s1")
    for i in range(Vb):
        p3 = (bot_cap["P"][i][0], bot_cap["P"][i][1], -bot_Z[i])
        if p3 not in pts3_set:
            raise AssertionError(f"bot_cap vertex {i} missing from closed_3d_s1")

    degs = [len(s) for s in adj3]
    tm = top_res["metrics"]
    bm = bot_res["metrics"]

    metrics = {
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
        "max_p_denom_bits": max(tm["max_p_denom_bits"], bm["max_p_denom_bits"]),
        "max_z_denom_bits": max(tm["max_z_denom_bits"], bm["max_z_denom_bits"]),
    }

    return {
        "metrics": metrics,
        "top_cap": top_cap,
        "bot_cap": bot_cap,
        "top_res": top_res,
        "bot_res": bot_res,
    }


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
    fan_tests = build_fan_tests_exact(P, fans, n_rim=n_rim, mode=mode, hub_spec=hub_spec)

    # Precompute exact Fraction edgeScore weights W[(x, y)][z]
    W: dict[tuple[int, int], list[Fraction]] = {}
    for x in range(n_rim, n):
        px = P[x]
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

    if "closed_3d_s1" in d:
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
            zt = entry["z3_top"]
            zb = entry["z3_bot"]
            base += f" | Z3: top={zt['status']}({zt['mode']},{zt['time_s']}s) bot={zb['status']}({zb['mode']},{zb['time_s']}s)"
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
