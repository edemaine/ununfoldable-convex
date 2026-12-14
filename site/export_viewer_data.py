#!/usr/bin/env python3
"""
Export compact, fast-loading 3D viewer JSON bundles for all 28 examples in README.md
into _site/viewer/data/<stem>.json plus _site/viewer/data/manifest.json.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = REPO_ROOT / "_site" / "viewer" / "data"

# Import shared parsing helpers from figures/render_example_figures.py
sys.path.insert(0, str(REPO_ROOT / "figures"))
import render_example_figures as ref  # noqa: E402

STL_MAP: dict[str, str] = {
    "polyhedron_70v_78f_r18_finite_z_certified": "models/polyhedron_70v_78f_r18_finite_z_certified_1to1_100mm.stl",
    "polyhedron_70v_136f_zerodeg3_r16_finite_z_certified": "models/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified_1to1_100mm.stl",
    "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified": "models/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified_1to1_100mm.stl",
    "polyhedron_97v_190f_zerodeg3_r8_finite_z_certified": "models/polyhedron_97v_190f_zerodeg3_r8_1to1_100mm.stl",
    "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified": "models/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified_1to1_100mm.stl",
    "polyhedron_196v_ns7_r12_sub200_zm2360_certified": "models/polyhedron_196v_ns7_r12_sub200_zm2360_1to1_100mm.stl",
    "polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified": "models/polyhedron_208v_r11_54v_nosplitter_zm08_1to1_100mm.stl",
    "polyhedron_220v_436f_r11_ns8_tactile_zm09_certified": "models/polyhedron_220v_r11_ns8_tactile_zm09_1to1_100mm.stl",
    "polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified": "models/polyhedron_220v_r11_ns8_lowkappa_zm05_1to1_100mm.stl",
    "polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified": "models/polyhedron_220v_r15_tp7_maxfmin_zm015_1to1_100mm.stl",
    "polyhedron_220v_436f_r15_tp7_domed_zm050_certified": "models/polyhedron_220v_r15_tp7_domed_zm050_1to1_100mm.stl",
    "polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified": "models/polyhedron_220v_r14_t3_maxfmin_zm050_1to1_100mm.stl",
    "polyhedron_220v_436f_r14_t3_domed_zm080_certified": "models/polyhedron_220v_r14_t3_domed_zm080_1to1_100mm.stl",
    "polyhedron_220v_436f_r14_t3_domed_zm100_certified": "models/polyhedron_220v_r14_t3_domed_zm100_1to1_100mm.stl",
    "polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified": "models/polyhedron_220v_r13_ns8_maxfmin_zm040_1to1_100mm.stl",
    "polyhedron_220v_436f_r13_ns8_macro_zm080_certified": "models/polyhedron_220v_r13_ns8_macro_zm080_1to1_100mm.stl",
    "polyhedron_220v_436f_r13_ns8_onering_zm090_certified": "models/polyhedron_220v_r13_ns8_onering_zm090_1to1_100mm.stl",
    "polyhedron_220v_436f_r13_f8_maxfmin_zm050_certified": "models/polyhedron_220v_r13_f8_maxfmin_zm050_1to1_100mm.stl",
    "polyhedron_220v_436f_ns8_r9_physical_zm12_certified": "models/polyhedron_220v_ns8_r9_physical_zm12_1to1_100mm.stl",
    "polyhedron_220v_436f_f8_r9_physical_certified": "models/polyhedron_220v_f8_r9_physical_1to1_100mm.stl",
    "polyhedron_flagship2_93v_364v_sub165_certified": "models/polyhedron_flagship2_93v_364v_sub165_truescale_1to1.stl",
    "cap_51v_ns7_r12_sub200_zm2360_certified": "models/cap_51v_ns7_r12_sub200_zm2360_1to1_100mm.stl",
}

METRICS_TEXT: dict[str, str] = {
    "polyhedron_70v_78f_r18_finite_z_certified": "V = 70, F = 78 (28 tri, 42 quad, 8 pent), E = 146, Z_strong/D = 6.21e-16, Z_weak/D = 9.81e-7 (polygonal 2-strong + 2-weak tet, finite-Z)",
    "polyhedron_70v_136f_zerodeg3_r16_finite_z_certified": "V = 70, F = 136, min deg = 4, Z_strong/D = 7.78e-14, Z_weak/D = 9.81e-7 (2-strong + 2-weak tet, finite-Z)",
    "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified": "V = 87, F = 170, min deg = 4, H/D = 2.51e-10 (2-cap lens, finite-Z)",
    "polyhedron_97v_190f_zerodeg3_r8_finite_z_certified": "V = 97, F = 190, min deg = 4, H/D = 1/17,751 (2-cap lens, finite-Z)",
    "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified": "V = 104, F = 204, min deg = 4, Z_max/D = 4.90e-10 (4x 28-vertex caps)",
    "polyhedron_196v_ns7_r12_sub200_zm2360_certified": "V = 196, F = 388, min deg = 4, Z_max/D = 1/4.24, 2.174x tet volume",
    "polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified": "V = 208, F = 412, min deg = 4, Z_max/D = 1/12.5, d/D = 1/415",
    "polyhedron_220v_436f_r11_ns8_tactile_zm09_certified": "V = 220, F = 436, min deg = 4, min dihedral bend = 2.80e-3 deg, Z_max/D = 1/11.1",
    "polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified": "V = 220, F = 436, min deg = 4, curvature ratio = 10^6.19, Z_max/D = 1/20.0",
    "polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/124, d/D = 1/84.3, Z_max/D = 1/66.7 (1.08x vol)",
    "polyhedron_220v_436f_r15_tp7_domed_zm050_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/135, d/D = 1/83.5, Z_max/D = 1/20.0 (1.25x vol, min angle = 1.01 deg)",
    "polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/388, d/D = 1/114, Z_max/D = 1/20.0 (1.25x vol)",
    "polyhedron_220v_436f_r14_t3_domed_zm080_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/455, d/D = 1/78.0, Z_max/D = 1/12.5 (1.41x vol)",
    "polyhedron_220v_436f_r14_t3_domed_zm100_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/528, d/D = 1/102, Z_max/D = 1/10.0 (1.52x vol)",
    "polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified": "V = 220, F = 436, min deg = 4, f_min/D = 1/1,467, d/D = 1/229, Z_max/D = 1/25.0",
    "polyhedron_220v_436f_r13_ns8_macro_zm080_certified": "V = 220, F = 436, min deg = 4, f_min/D = 1/2,192, d/D = 1/249, Z_max/D = 1/12.5",
    "polyhedron_220v_436f_r13_ns8_onering_zm090_certified": "V = 220, F = 436, min deg = 4, f_min/D = 1/2,505, d/D = 1/285, Z_max/D = 1/11.1, 1.47x vol",
    "polyhedron_220v_436f_r13_f8_maxfmin_zm050_certified": "V = 220, F = 436, min deg = 3, f_min/D = 1/3,533, d/D = 1/369, Z_max/D = 1/20.0",
    "polyhedron_220v_436f_ns8_r9_physical_zm12_certified": "V = 220, F = 436, min deg = 4, d/D = 1/293, Z_max/D = 1/8.33, min angle = 1.06 deg",
    "polyhedron_220v_436f_f8_r9_physical_certified": "V = 220, F = 436, min deg = 3, min angle = 2.17 deg, Z_max/D = 1/13.5",
    "polyhedron_flagship2_93v_364v_sub165_certified": "V = 364, F = 724, min deg = 4, max angle = 164.59 deg, Z_max/D = 1/51.7",
    "polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg": "V = 2,116, F = 4,228, min deg = 4, max angle = 151.85 deg",
    "cap_28v_3rim_zerodeg3": "V = 28 (3-rim), F = 51, min int deg = 4, d_min/D = 2.8e-41",
    "cap_28v_3rim_stacked": "V = 28 (3-rim), F = 51, min int deg = 3, d_min/D = 2.2e-33",
    "cap_51v_ns7_r12_sub200_zm2360_certified": "V = 51 (3-rim), F = 97, min int deg = 4, Z_max/D = 1/4.24 (finite-Z)",
    "cap_54v_3rim_nosplitter_ns8_spread": "V = 54 (3-rim), F = 103, min int deg = 4, d_min/D = 1/396",
    "cap_51v_6rim_nosplitter_barish7": "V = 51 (6-rim), F = 94, min int deg = 3, d_min/D = 1/483",
    "cap_57v_12rim_tp7_max_feature": "V = 57 (12-rim), F = 100, min int deg = 3, f_min/D = 1/70.9, d_min/D = 1/46.6, angles 2.04-172.8 deg",
    "cap_57v_3rim_tp7_flatrim_max_feature": "V = 57 (3-rim), F = 109, min int deg = 3, f_min/D = 1/123, d_min/D = 1/85.5 (flat rim)",
    "cap_57v_3rim_tp7_flatrim_spread": "V = 57 (3-rim), F = 109, min int deg = 3, f_min/D = 1/127, d_min/D = 1/83.5 (flat rim)",
    "cap_57v_12rim_barish7_max_feature": "V = 57 (12-rim), F = 100, min int deg = 3, f_min/D = 1/209, d_min/D = 1/83.0",
    "cap_57v_6rim_barish7_flatrim_max_feature": "V = 57 (6-rim), F = 106, min int deg = 3, f_min/D = 1/357, d_min/D = 1/168 (flat rim)",
    "cap_57v_3rim_barish7_flatrim_max_feature": "V = 57 (3-rim), F = 109, min int deg = 3, f_min/D = 1/369, d_min/D = 1/144 (flat rim)",
    "cap_57v_3rim_barish7_flatrim_spread": "V = 57 (3-rim), F = 109, min int deg = 3, f_min/D = 1/371, d_min/D = 1/100.0 (flat rim)",
    "cap_57v_6rim_s8_max_feature": "V = 57 (6-rim), F = 106, min int deg = 3, f_min/D = 1/382, d_min/D = 1/192",
    "cap_57v_3rim_s8_flatrim_max_feature": "V = 57 (3-rim), F = 109, min int deg = 3, f_min/D = 1/615, d_min/D = 1/210",
    "cap_57v_6rim_ns8_zerodeg3_max_feature": "V = 57 (6-rim), F = 106, min int deg = 4, f_min/D = 1/916, d_min/D = 1/167",
    "cap_57v_3rim_ns8_zerodeg3_max_feature": "V = 57 (3-rim), F = 109, min int deg = 4, f_min/D = 1/1,287, d_min/D = 1/225",
    "cap_57v_6rim_f8_max_feature": "V = 57 (6-rim), F = 106, min int deg = 3, f_min/D = 1/1,721, d_min/D = 1/194",
    "cap_57v_6rim_s8_ultra_spread": "V = 57 (6-rim), F = 106, min int deg = 3, d_min/D = 1/60.5",
    "cap_57v_6rim_ns8_zerodeg3_spread": "V = 57 (6-rim), F = 106, min int deg = 4, d_min/D = 1/75.4",
    "cap_57v_3rim_s8_equil_spread": "V = 57 (3-rim), F = 109, min int deg = 3, d_min/D = 1/101.1",
    "cap_57v_3rim_f8_max_thetamin": "V = 57 (3-rim), F = 109, min int deg = 3, min angle = 2.532 deg",
    "cap_57v_3rim_drawable_3digit_int": "V = 57 (3-rim), F = 109, min int deg = 3, 3-digit integer grid, d_min/D = 1/240",
    "cap_57v_6rim_drawable_3digit_int": "V = 57 (6-rim), F = 106, min int deg = 3, 3-digit integer grid, d_min/D = 1/77.6",
    "cap_480v_99rim_6xmwf63_k15d6_151deg": "V = 480 (99-rim), F = 859, min int deg = 4, max angle = 151.95 deg",
    "r0_barish_71v_3rim": "V = 71 (3-rim), F = 137, min int deg = 3, d_min/D = 1.5e-35 (Barish 2026 baseline)",
    "abstract_cap_22v_4rim_spread_deg4": "V = 22 (4-rim), F = 38, min int deg = 4, d_min/D = 1/49.8 (abstract curvature)",
    "abstract_cap_42v_3rim_blind_deg4": "V = 42 (3-rim), F = 79, min int deg = 4, d_min/D = 1/153 (abstract curvature)",
    "abstract_cap_55v_4rim_clamshell_spiral": "V = 55 (4-rim), F = 104, min int deg = 3, angles 1.01-169.89 deg (abstract curvature)",
    "abstract_cap_63v_9rim_140deg": "V = 63 (9-rim), F = 115, min int deg = 4, max angle = 140.25 deg (abstract curvature)",
}


def r6(v: float) -> float:
    if not math.isfinite(v):
        return 0.0
    return round(float(v), 6)


def r_pts(arr: np.ndarray) -> list[list[float]]:
    return [[r6(x), r6(y), r6(z)] for x, y, z in arr]


def face_angles_deg(pts: np.ndarray, faces: list[tuple[int, int, int]]) -> tuple[list[float], list[float]]:
    mins, maxs = [], []
    for a, b, c in faces:
        pa, pb, pc = pts[a], pts[b], pts[c]
        angs = []
        for u, v, w in ((pa, pb, pc), (pb, pc, pa), (pc, pa, pb)):
            e1 = v - u
            e2 = w - u
            n1 = float(np.linalg.norm(e1))
            n2 = float(np.linalg.norm(e2))
            if n1 < 1e-18 or n2 < 1e-18:
                angs.append(0.0)
            else:
                cos_t = max(-1.0, min(1.0, float(np.dot(e1, e2)) / (n1 * n2)))
                angs.append(math.degrees(math.acos(cos_t)))
        mins.append(round(min(angs), 3))
        maxs.append(round(max(angs), 3))
    return mins, maxs


def orient_faces_outward(pts3: np.ndarray, faces: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    """Preserve manifold orientation; flip ALL faces only if signed volume is negative."""
    center = pts3.mean(axis=0)
    vol6 = 0.0
    for a, b, c in faces:
        pa, pb, pc = pts3[a] - center, pts3[b] - center, pts3[c] - center
        vol6 += float(np.dot(pa, np.cross(pb, pc)))
    if vol6 < 0:
        return [(a, c, b) for (a, b, c) in faces]
    return list(faces)


def orient_cap_upward(pts3: np.ndarray, faces: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
    """Preserve manifold orientation; flip ALL faces only if total projected XY area is negative."""
    area2 = 0.0
    for a, b, c in faces:
        pa, pb, pc = pts3[a], pts3[b], pts3[c]
        area2 += float((pb[0] - pa[0]) * (pc[1] - pa[1]) - (pb[1] - pa[1]) * (pc[0] - pa[0]))
    if area2 < 0:
        return [(a, c, b) for (a, b, c) in faces]
    return list(faces)


def build_closed_3d_bundle(path_rel: str, title: str) -> dict[str, Any]:
    d = json.loads((REPO_ROOT / path_rel).read_text(encoding="utf-8"))
    stem = Path(path_rel).stem

    if "closed_3d_finite_z" in d:
        c3 = d["closed_3d_finite_z"]
        pts3 = np.array([[ref.pf(c) for c in pt] for pt in c3["pts3"]], dtype=float)
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]

        # Center XY and scale to radius ~1
        xy_c = pts3[:, :2].mean(axis=0)
        pts3[:, 0] -= xy_c[0]
        pts3[:, 1] -= xy_c[1]
        xy_r = float(np.max(np.linalg.norm(pts3[:, :2], axis=1)))
        if xy_r > 0:
            pts3 /= xy_r

        base3 = pts3.copy()
        base3[:, 2] = 0.0

        # Compute normalized height vector (independently scale top/bottom so exaggeration shows lens cleanly)
        z_pos = float(np.max(pts3[:, 2]))
        z_neg = float(-np.min(pts3[:, 2]))
        hvec = np.zeros_like(pts3)
        if z_pos > 0:
            hvec[pts3[:, 2] > 0, 2] = pts3[pts3[:, 2] > 0, 2] / z_pos * 0.35
        if z_neg > 0:
            hvec[pts3[:, 2] < 0, 2] = pts3[pts3[:, 2] < 0, 2] / z_neg * 0.35

        # Face groups: 0=top, 3=bottom
        face_groups = [0 if (pts3[a, 2] + pts3[b, 2] + pts3[c, 2]) >= 0 else 3 for a, b, c in faces3]
        rim_edges = [[0, 1], [1, 2], [0, 2]]
        z_norm = np.abs(hvec[:, 2]) / max(float(np.max(np.abs(hvec[:, 2]))), 1e-12)

        # Orient outward using exaggerated geometry so tiny Z doesn't flip normals
        vis_pts = base3 + hvec
        faces_ord = orient_faces_outward(vis_pts, faces3)
        fmin, fmax = face_angles_deg(pts3, faces_ord)
        degs = ref.vertex_degrees(len(pts3), faces_ord).tolist()

        return {
            "id": stem,
            "title": title,
            "group": "Closed 3D Polyhedra",
            "kind": "lens",
            "source_json": path_rel,
            "stl": STL_MAP.get(stem),
            "svg": f"figures/examples/{stem}.svg",
            "metrics": METRICS_TEXT.get(stem, ""),
            "V": len(pts3),
            "F": len(faces_ord),
            "min_deg": int(min(degs)),
            "closed": True,
            "has_height_slider": True,
            "true_scale_visible": False,
            "default_height": 1.0,
            "height_label": "Normalized Lens Thickness",
            "base_vertices": r_pts(base3),
            "height_vectors": r_pts(hvec),
            "true_vertices": r_pts(pts3),
            "faces": [list(f) for f in faces_ord],
            "face_groups": face_groups,
            "rim_edges": rim_edges,
            "degrees": degs,
            "z_norm": [r6(v) for v in z_norm],
            "face_min_angle": fmin,
            "face_max_angle": fmax,
        }

    # Regular tetrahedron 4-cap closed 3D polyhedron (triangulated or polygonal)
    is_polygonal = "polygons" in d
    if "closed_3d" in d:
        pts3 = np.array([[ref.pf(c) for c in pt] for pt in d["closed_3d"]["pts3_exact"]], dtype=float)
        faces3 = [tuple(int(i) for i in f) for f in d["closed_3d"]["faces"]]
        poly_list = faces3
        tri_poly_cell = None
    elif is_polygonal:
        pts3 = np.array([[ref.pf(c) for c in pt] for pt in d["pts3_exact"]], dtype=float)
        poly_list = [tuple(int(i) for i in f) for f in d["polygons"]]
        poly_cell = [0] * len(poly_list)
        if "cell_polygons" in d:
            for ci, cp in enumerate(d["cell_polygons"]):
                for fi in cp:
                    poly_cell[fi] = ci
        faces3 = []
        tri_poly_cell = []
        for pi, pf_ in enumerate(poly_list):
            for k in range(1, len(pf_) - 1):
                faces3.append((pf_[0], pf_[k], pf_[k + 1]))
                tri_poly_cell.append(poly_cell[pi])
    else:
        pts3 = np.array([[ref.pf(c) for c in pt] for pt in d["pts3_exact"]], dtype=float)
        faces3 = [tuple(int(i) for i in f) for f in d["faces"]]
        poly_list = faces3
        tri_poly_cell = None

    center = pts3[:4].mean(axis=0)
    pts3 = pts3 - center
    rad = float(np.max(np.linalg.norm(pts3, axis=1)))
    if rad > 0:
        pts3 = pts3 / rad

    # Partition into 4 caps and compute base projection onto each tetrahedron face
    tet_faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    tet_normals = []
    tet_origins = []
    for a, b, c in tet_faces:
        nrm = np.cross(pts3[b] - pts3[a], pts3[c] - pts3[a])
        nrm /= np.linalg.norm(nrm)
        if np.dot(nrm, pts3[a] + pts3[b] + pts3[c]) < 0:
            nrm = -nrm
        tet_normals.append(nrm)
        tet_origins.append(pts3[a])

    faces_ord = orient_faces_outward(pts3, faces3)
    if ("cell_faces" in d or "cell_polygons" in d) and "cell_vertices" in d:
        if tri_poly_cell is not None:
            face_groups = list(tri_poly_cell)
        else:
            face_groups = [0] * len(faces_ord)
            for ci, cf in enumerate(d["cell_faces"]):
                for fi in cf:
                    face_groups[fi] = ci
        vert_cap = [-1] * len(pts3)
        tet_normals = []
        tet_origins = []
        cent_all = pts3[:4].mean(axis=0)
        for ci, cv in enumerate(d["cell_vertices"]):
            a, b, c = cv[0], cv[1], cv[2]
            nrm = np.cross(pts3[b] - pts3[a], pts3[c] - pts3[a])
            nrm = nrm / max(float(np.linalg.norm(nrm)), 1e-12)
            if float(np.dot(nrm, cent_all - pts3[a])) > 0:
                nrm = -nrm
            tet_normals.append(nrm)
            tet_origins.append(pts3[a])
            for v in cv:
                if v >= 4:
                    vert_cap[v] = ci
    else:
        face_groups = []
        vert_cap = [-1] * len(pts3)
        for a, b, c in faces_ord:
            cent = (pts3[a] + pts3[b] + pts3[c]) / 3.0
            g = int(np.argmax([float(np.dot(cent, nrm)) for nrm in tet_normals]))
            face_groups.append(g)
            for v in (a, b, c):
                if v >= 4:
                    vert_cap[v] = g

    base3 = pts3.copy()
    hvec_true = np.zeros_like(pts3)
    heights = np.zeros(len(pts3), dtype=float)
    for v in range(4, len(pts3)):
        g = vert_cap[v]
        if g >= 0:
            h = float(np.dot(pts3[v] - tet_origins[g], tet_normals[g]))
            heights[v] = max(0.0, h)
            base3[v] = pts3[v] - h * tet_normals[g]
            hvec_true[v] = h * tet_normals[g]

    max_h = float(np.max(heights)) if len(heights) else 0.0
    z_norm = heights / max(max_h, 1e-300) if max_h > 0 else np.zeros_like(heights)
    # Is true scale already macroscopically visible? (Z_max/D >= 1/100)
    tet_edge = float(np.linalg.norm(pts3[1] - pts3[0]))
    z_over_d = max_h / max(tet_edge, 1e-12)
    true_visible = z_over_d >= 0.01

    if true_visible:
        hvec = hvec_true
        default_h = 1.0
        h_label = "Dome Height Scale (1.0 = True Scale)"
    else:
        # Normalize height vectors to 0.16 * tet_edge so slider can reveal ultra-shallow caps
        scale_up = (0.16 * tet_edge / max_h) if max_h > 1e-300 else 0.0
        hvec = hvec_true * scale_up
        default_h = 0.0 if scale_up == 0.0 else 1.0
        h_label = "Exaggerated Dome Height"

    rim_edges = [[i, j] for i in range(4) for j in range(i + 1, 4)]
    fmin, fmax = face_angles_deg(pts3, faces_ord)
    degs = ref.vertex_degrees(len(pts3), poly_list).tolist()

    return {
        "id": stem,
        "title": title,
        "group": "Closed 3D Polyhedra",
        "kind": "regtet",
        "source_json": path_rel,
        "stl": STL_MAP.get(stem),
        "svg": f"figures/examples/{stem}.svg",
        "metrics": METRICS_TEXT.get(stem, ""),
        "V": len(pts3),
        "F": len(poly_list),
        "min_deg": int(min(degs)),
        "closed": True,
        "has_height_slider": max_h > 1e-300,
        "true_scale_visible": true_visible,
        "default_height": default_h,
        "height_label": h_label,
        "base_vertices": r_pts(base3),
        "height_vectors": r_pts(hvec),
        "true_vertices": r_pts(pts3),
        "faces": [list(f) for f in faces_ord],
        "face_groups": face_groups,
        "rim_edges": rim_edges,
        "degrees": degs,
        "z_norm": [r6(v) for v in z_norm],
        "face_min_angle": fmin,
        "face_max_angle": fmax,
    }


def build_cap_bundle(path_rel: str, title: str, group: str) -> dict[str, Any]:
    d = json.loads((REPO_ROOT / path_rel).read_text(encoding="utf-8"))
    stem = Path(path_rel).stem
    pts2, z_vals, kappas, faces, pts3_opt = ref.load_cap_data(d)
    n = len(pts2)
    cyc = ref.extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_edges = [[cyc[i], cyc[(i + 1) % n_rim]] for i in range(n_rim)]
    dmin_ratio = ref.compute_dmin_over_D(pts2)
    degs = ref.vertex_degrees(n, faces).tolist()
    min_int_deg = min(degs[n_rim:]) if n > n_rim else min(degs)

    # Normalize XY to radius ~1 centered at rim centroid
    c2 = pts2[cyc].mean(axis=0)
    p2 = pts2 - c2
    rad = float(np.max(np.linalg.norm(p2, axis=1)))
    if rad > 0:
        p2 = p2 / rad

    base3 = np.column_stack([p2[:, 0], p2[:, 1], np.zeros(n)])

    # Optional geometric lift for clamshell abstract cap
    if z_vals is None and "Z_geom_exact" in d:
        z_vals = np.array([ref.pf(z) for z in d["Z_geom_exact"]], dtype=float)

    if pts3_opt is not None:
        # Finite-Z macroscopic 3D cap (51v)
        p0, p1, p2v = pts3_opt[0], pts3_opt[1], pts3_opt[2]
        e1 = p1 - p0; e1 /= np.linalg.norm(e1)
        nrm = np.cross(p1 - p0, p2v - p0); nrm /= np.linalg.norm(nrm)
        if ((pts3_opt - p0) @ nrm).max() < abs(((pts3_opt - p0) @ nrm).min()):
            nrm = -nrm
        e2 = np.cross(nrm, e1)
        raw3 = np.column_stack([(pts3_opt - p0) @ e1, (pts3_opt - p0) @ e2, (pts3_opt - p0) @ nrm])
        raw3[:, :2] -= raw3[cyc, :2].mean(axis=0)
        r3 = float(np.max(np.linalg.norm(raw3[:, :2], axis=1)))
        raw3 /= r3
        base3 = raw3.copy(); base3[:, 2] = 0.0
        hvec = np.zeros_like(raw3); hvec[:, 2] = raw3[:, 2]
        z_norm = raw3[:, 2] / max(float(np.max(raw3[:, 2])), 1e-12)
        true_visible = True
        has_slider = True
        default_h = 1.0
        h_label = "Dome Height Scale (1.0 = True Scale)"
        kind = "cap_3d"
        true_pts = raw3
    elif z_vals is not None:
        zn = z_vals - float(np.min(z_vals))
        zmax = float(np.max(zn))
        z_norm = zn / max(zmax, 1e-300) if zmax > 0 else np.zeros(n)
        hvec = np.zeros((n, 3), dtype=float)
        hvec[:, 2] = z_norm * 0.45
        true_visible = False
        has_slider = True
        default_h = 1.0
        h_label = "Normalized Dome Height"
        kind = "cap_shallow" if kappas is None else "abstract_cap"
        true_pts = base3 + hvec
    else:
        z_norm = np.zeros(n, dtype=float)
        hvec = np.zeros((n, 3), dtype=float)
        true_visible = False
        has_slider = False
        default_h = 0.0
        h_label = "Flat Abstract Cap"
        kind = "abstract_cap"
        true_pts = base3

    faces_ord = orient_cap_upward(base3 + hvec, faces)
    fmin, fmax = face_angles_deg(true_pts if true_visible else base3, faces_ord)

    # Always include Tutte embedding for caps so deeply nested ones can toggle cleanly!
    tutte2 = ref.tutte_embedding(n, faces_ord)
    tutte3 = np.column_stack([tutte2[:, 0], tutte2[:, 1], np.zeros(n)])

    bundle: dict[str, Any] = {
        "id": stem,
        "title": title,
        "group": group,
        "kind": kind,
        "source_json": path_rel,
        "stl": STL_MAP.get(stem),
        "svg": f"figures/examples/{stem}.svg",
        "metrics": METRICS_TEXT.get(stem, ""),
        "V": n,
        "F": len(faces_ord),
        "n_rim": n_rim,
        "min_deg": int(min_int_deg),
        "closed": False,
        "has_height_slider": has_slider,
        "true_scale_visible": true_visible,
        "default_height": default_h,
        "height_label": h_label,
        "default_tutte": dmin_ratio < 1e-3,
        "base_vertices": r_pts(base3),
        "tutte_vertices": r_pts(tutte3),
        "height_vectors": r_pts(hvec),
        "true_vertices": r_pts(true_pts),
        "faces": [list(f) for f in faces_ord],
        "face_groups": [0] * len(faces_ord),
        "rim_edges": rim_edges,
        "degrees": degs,
        "z_norm": [r6(v) for v in z_norm],
        "face_min_angle": fmin,
        "face_max_angle": fmax,
    }
    if kappas is not None:
        lk = np.array([math.log10(max(float(k), 1e-300)) for k in kappas])
        int_lk = lk[n_rim:]
        lo, hi = float(np.min(int_lk)), float(np.max(int_lk))
        kn = np.clip((lk - lo) / max(hi - lo, 1e-12), 0.0, 1.0)
        kn[:n_rim] = 0.0
        bundle["kappa_norm"] = [r6(v) for v in kn]
    return bundle


def main() -> None:
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    manifest: list[dict[str, Any]] = []

    for rel, title, _ in ref.CLOSED_3D_SPECS:
        b = build_closed_3d_bundle(rel, title)
        (OUT_DIR / f"{b['id']}.json").write_text(json.dumps(b, separators=(",", ":")), encoding="utf-8")
        manifest.append({
            "id": b["id"],
            "title": b["title"],
            "group": b["group"],
            "V": b["V"],
            "F": b["F"],
            "source_json": b["source_json"],
            "stl": b["stl"],
        })

    for rel, title, _ in ref.CAP_SPECS:
        b = build_cap_bundle(rel, title, "Strictly Convex Caps")
        (OUT_DIR / f"{b['id']}.json").write_text(json.dumps(b, separators=(",", ":")), encoding="utf-8")
        manifest.append({
            "id": b["id"],
            "title": b["title"],
            "group": b["group"],
            "V": b["V"],
            "F": b["F"],
            "source_json": b["source_json"],
            "stl": b["stl"],
        })

    for rel, title, _ in ref.ABSTRACT_SPECS:
        b = build_cap_bundle(rel, title, "Abstract Curvature Benchmarks")
        (OUT_DIR / f"{b['id']}.json").write_text(json.dumps(b, separators=(",", ":")), encoding="utf-8")
        manifest.append({
            "id": b["id"],
            "title": b["title"],
            "group": b["group"],
            "V": b["V"],
            "F": b["F"],
            "source_json": b["source_json"],
            "stl": b["stl"],
        })

    (OUT_DIR / "manifest.json").write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    print(f"Exported {len(manifest)} viewer data bundles to {OUT_DIR}")


if __name__ == "__main__":
    main()
