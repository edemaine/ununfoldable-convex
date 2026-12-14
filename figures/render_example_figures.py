#!/usr/bin/env python3
"""
Generate a uniform, clean SVG figure in figures/examples/<stem>.svg for every
example featured in the three summary tables of README.md (28 examples total):
  - 11 closed strictly convex 3D polyhedra
  - 13 strictly convex caps (including Barish's 71v baseline)
  - 4 abstract curvature benchmarks (non-lifted)

Visual conventions:
  - Closed 3D polyhedra:
      Left panel  : 3D shaded convex polyhedron (exact back-face culling +
                    Lambertian shading; true 1:1 scale for macroscopic domes,
                    labeled height exaggeration for ultra-thin lenses).
      Right panel : Single-cap triangulation (true-scale 2D projection when
                    d_min/D >= 1e-3, or crossing-free Tutte spring embedding
                    when deeply nested; for asymmetric 2-cap lenses, both top
                    and bottom caps are shown).
  - Strictly convex caps:
      - Finite-height 3D cap (51v super-dome): true-scale 3D dome + Tutte cap.
      - Well-spread shallow caps (d_min/D >= 1e-3): true-scale 2D triangulation
        shaded by height Z + normalized 3D dome view.
      - Deeply nested shallow caps (d_min/D < 1e-3): true-scale 2D projection +
        Tutte combinatorial triangulation.
  - Abstract curvature benchmarks:
      - Well-spread (d_min/D >= 1e-3): true-scale 2D triangulation with vertex
        color/size encoding log10(kappa_z / kappa_min).
      - Deeply nested (63v 140 deg): true-scale 2D projection + Tutte
        combinatorial triangulation with curvature coloring.
"""

from __future__ import annotations

import json
import math
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PolyCollection
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.lines import Line2D
import numpy as np

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

REPO_ROOT = Path(__file__).resolve().parent.parent
OUT_DIR = REPO_ROOT / "figures" / "examples"

# Exact list of the 28 examples appearing in the three tables of README.md
CLOSED_3D_SPECS: list[tuple[str, str, str]] = [
    (
        "examples/champions/polyhedron_70v_78f_r18_finite_z_certified.json",
        "Fewest Faces Overall (70v / 78f Non-Triangulated Tet)",
        r"$V=70,\; F=78\ (28\ \mathrm{tri},\; 42\ \mathrm{quad},\; 8\ \mathrm{pent}),\; E=146,\; Z_{\mathrm{strong}}/D = 6.21\times 10^{-16},\; Z_{\mathrm{weak}}/D = 9.81\times 10^{-7}$",
    ),
    (
        "examples/champions/polyhedron_70v_136f_zerodeg3_r16_finite_z_certified.json",
        "Smallest Zero-Deg-3 Closed 3D Polyhedron (2-Strong + 2-Weak Tet)",
        r"$V=70,\; F=136,\; \min\,\deg=4,\; Z_{\mathrm{strong}}/D = 7.78\times 10^{-14},\; Z_{\mathrm{weak}}/D = 9.81\times 10^{-7}$",
    ),
    (
        "examples/champions/polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json",
        "Smallest Closed 3D Polyhedron (2-Cap Lens)",
        r"$V=87,\; F=170,\; \min\,\deg=4,\; H/D = 2.51\times 10^{-10}$",
    ),
    (
        "examples/champions/polyhedron_97v_190f_zerodeg3_r8_finite_z_certified.json",
        "Tallest Sub-100 Closed Polyhedron (2-Cap Lens)",
        r"$V=97,\; F=190,\; \min\,\deg=4,\; H/D = 1/17{,}751$",
    ),
    (
        "examples/champions/polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json",
        "Smallest Regular Tetrahedron (4 × 28-Vertex Caps)",
        r"$V=104,\; F=204,\; \min\,\deg=4,\; Z_{\max}/D = 4.90\times 10^{-10}$",
    ),
    (
        "examples/champions/polyhedron_196v_ns7_r12_sub200_zm2360_certified.json",
        "Tallest Macroscopic 3D Dome (Under 200 Vertices)",
        r"$V=196,\; F=388,\; \min\,\deg=4,\; Z_{\max}/D = 1/4.24,\; 2.174\times\ \mathrm{vol}$",
    ),
    (
        "examples/champions/polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified.json",
        "Smallest Macroscopic Zero-Splitter Tetrahedron",
        r"$V=208,\; F=412,\; \min\,\deg=4,\; Z_{\max}/D = 1/12.5,\; d/D = 1/415$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r11_ns8_tactile_zm09_certified.json",
        "Largest Minimum Dihedral Bend (Most Tactile)",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; \delta_{\min}=2.80\times 10^{-3\circ},\; Z_{\max}/D = 1/11.1$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r11_ns8_lowkappa_zm05_certified.json",
        "Lowest Finite-Z Curvature Ratio (Pure Edge-Only)",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; \kappa = 10^{6.19},\; Z_{\max}/D = 1/20.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json",
        "Largest 3D Feature Size Overall (Flipped-Collar TwinPeak7)",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/124,\; d/D = 1/84.3,\; Z_{\max}/D = 1/66.7$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r15_tp7_domed_zm050_certified.json",
        "Domed 1/20-Height TwinPeak7 Feature-Size Polyhedron",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/135,\; d/D = 1/83.5,\; Z_{\max}/D = 1/20.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r14_t3_maxfmin_zm050_certified.json",
        "Largest 3D Feature Size (Exact-Isosceles Barish7)",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/388,\; d/D = 1/114,\; Z_{\max}/D = 1/20.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r14_t3_domed_zm080_certified.json",
        "Domed High-Feature-Size & Largest 3D Vertex Separation",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/455,\; d/D = 1/78.0,\; Z_{\max}/D = 1/12.5$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r14_t3_domed_zm100_certified.json",
        "Super-Visible 1/10-Height High-Feature-Size Dome",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/528,\; d/D = 1/102,\; Z_{\max}/D = 1/10.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r13_ns8_maxfmin_zm040_certified.json",
        "Largest 3D Feature Size & Vertex Separation (Zero-Deg-3)",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; f_{\min}/D = 1/1{,}467,\; d/D = 1/229,\; Z_{\max}/D = 1/25.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r13_ns8_macro_zm080_certified.json",
        "Domed High-Feature-Size 3D Polyhedron (Zero-Deg-3)",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; f_{\min}/D = 1/2{,}192,\; d/D = 1/249,\; Z_{\max}/D = 1/12.5$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r13_ns8_onering_zm090_certified.json",
        "Balanced 3D-Printable Feature-Size Combo (Zero-Deg-3)",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; f_{\min}/D = 1/2{,}505,\; d/D = 1/285,\; Z_{\max}/D = 1/11.1$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_r13_f8_maxfmin_zm050_certified.json",
        "Symmetric Twin-Wing Feature-Size 3D Polyhedron",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; f_{\min}/D = 1/3{,}533,\; d/D = 1/369,\; Z_{\max}/D = 1/20.0$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_ns8_r9_physical_zm12_certified.json",
        "Most Spread-Out Macroscopic 3D Polyhedron",
        r"$V=220,\; F=436,\; \min\,\deg=4,\; d/D = 1/293,\; Z_{\max}/D = 1/8.33$",
    ),
    (
        "examples/champions/polyhedron_220v_436f_f8_r9_physical_certified.json",
        "Largest Minimum Face Angle in Macroscopic 3D",
        r"$V=220,\; F=436,\; \min\,\deg=3,\; \theta_{\min}=2.17^\circ,\; Z_{\max}/D = 1/13.5$",
    ),
    (
        "examples/champions/polyhedron_flagship2_93v_364v_sub165_certified.json",
        "Lowest Maximum Face Angle (Macroscopic Finite-Z)",
        r"$V=364,\; F=724,\; \min\,\deg=4,\; \theta_{\max}^{3\mathrm{D}} = 164.59^\circ,\; Z_{\max}/D = 1/51.7$",
    ),
    (
        "examples/champions/polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json",
        "Lowest Maximum Face Angle Overall (4 × 531-Vertex Caps)",
        r"$V=2{,}116,\; F=4{,}228,\; \min\,\deg=4,\; \theta_{\max}^{3\mathrm{D}} = 151.85^\circ$",
    ),
]

CAP_SPECS: list[tuple[str, str, str]] = [
    (
        "examples/champions/cap_28v_3rim_zerodeg3.json",
        "Smallest 3-Rim Cap (Zero-Deg-3, Proved Sharp)",
        r"$V=28\ (n_{\mathrm{rim}}=3),\; F=51,\; \min\,d_{\mathrm{int}}=4,\; d_{\min}/D = 2.8\times 10^{-41}$",
    ),
    (
        "examples/champions/cap_28v_3rim_stacked.json",
        "Smallest Purely Stacked 3-Rim Cap",
        r"$V=28\ (n_{\mathrm{rim}}=3),\; F=51,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 2.2\times 10^{-33}$",
    ),
    (
        "examples/champions/cap_51v_ns7_r12_sub200_zm2360_certified.json",
        "Tallest Macroscopic Finite-Z Cap",
        r"$V=51\ (n_{\mathrm{rim}}=3),\; F=97,\; \min\,d_{\mathrm{int}}=4,\; Z_{\max}/D = 1/4.24$",
    ),
    (
        "examples/champions/cap_54v_3rim_nosplitter_ns8_spread.json",
        "Smallest Zero-Splitter Cap (Zero-Deg-3)",
        r"$V=54\ (n_{\mathrm{rim}}=3),\; F=103,\; \min\,d_{\mathrm{int}}=4,\; d_{\min}/D = 1/396$",
    ),
    (
        "examples/champions/cap_51v_6rim_nosplitter_barish7.json",
        "Smallest Zero-Splitter Cap (6-Rim)",
        r"$V=51\ (n_{\mathrm{rim}}=6),\; F=94,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1/483$",
    ),
    (
        "examples/champions/cap_57v_12rim_tp7_max_feature.json",
        "Largest Feature Size & Vertex Separation Cap Overall (12-Rim TwinPeak7)",
        r"$V=57\ (n_{\mathrm{rim}}=12),\; F=100,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/70.9,\; d_{\min}/D = 1/46.6$",
    ),
    (
        "examples/champions/cap_57v_3rim_tp7_flatrim_max_feature.json",
        "Largest Feature Size 3-Rim Flat-Rim Cap (Flipped-Collar TwinPeak7)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/123,\; d_{\min}/D = 1/85.5$",
    ),
    (
        "examples/champions/cap_57v_3rim_tp7_flatrim_spread.json",
        "Largest Vertex Separation 3-Rim Flat-Rim Cap (TwinPeak7)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/127,\; d_{\min}/D = 1/83.5$",
    ),
    (
        "examples/champions/cap_57v_12rim_barish7_max_feature.json",
        "Largest Feature Size Cap Overall (12-Rim Exact-Isosceles Barish7)",
        r"$V=57\ (n_{\mathrm{rim}}=12),\; F=100,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/209,\; d_{\min}/D = 1/83.0$",
    ),
    (
        "examples/champions/cap_57v_6rim_barish7_flatrim_max_feature.json",
        "Largest Feature Size 6-Rim Flat-Rim Cap (Barish7)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/357,\; d_{\min}/D = 1/168$",
    ),
    (
        "examples/champions/cap_57v_3rim_barish7_flatrim_max_feature.json",
        "Largest Feature Size 3-Rim Flat-Rim Cap (Barish7)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/369,\; d_{\min}/D = 1/144$",
    ),
    (
        "examples/champions/cap_57v_3rim_barish7_flatrim_spread.json",
        "Largest Vertex Separation 3-Rim Flat-Rim Cap (Barish7)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/371,\; d_{\min}/D = 1/100.0$",
    ),
    (
        "examples/champions/cap_57v_6rim_s8_max_feature.json",
        "Largest Feature Size Cap Overall (6-Rim)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/382,\; d_{\min}/D = 1/192$",
    ),
    (
        "examples/champions/cap_57v_3rim_s8_flatrim_max_feature.json",
        "Largest Feature Size 3-Rim Flat-Rim Cap",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/615,\; d_{\min}/D = 1/210$",
    ),
    (
        "examples/champions/cap_57v_6rim_ns8_zerodeg3_max_feature.json",
        "Largest Feature Size Zero-Deg-3 Cap (6-Rim)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=4,\; f_{\min}/D = 1/916,\; d_{\min}/D = 1/167$",
    ),
    (
        "examples/champions/cap_57v_3rim_ns8_zerodeg3_max_feature.json",
        "Largest Feature Size Zero-Deg-3 3-Rim Cap (Flat-Rim)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=4,\; f_{\min}/D = 1/1{,}287,\; d_{\min}/D = 1/225$",
    ),
    (
        "examples/champions/cap_57v_6rim_f8_max_feature.json",
        "Largest Feature Size Twin-Wing Cap (6-Rim)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=3,\; f_{\min}/D = 1/1{,}721,\; d_{\min}/D = 1/194$",
    ),
    (
        "examples/champions/cap_57v_6rim_s8_ultra_spread.json",
        "Most Spread-Out Cap Overall (6-Rim)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1/60.5$",
    ),
    (
        "examples/champions/cap_57v_6rim_ns8_zerodeg3_spread.json",
        "Most Spread-Out Zero-Deg-3 Cap (6-Rim, Integer 2D)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=4,\; d_{\min}/D = 1/75.4$",
    ),
    (
        "examples/champions/cap_57v_3rim_s8_equil_spread.json",
        "Most Spread-Out 3-Rim Flat-Rim Cap",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1/101.1$",
    ),
    (
        "examples/champions/cap_57v_3rim_f8_max_thetamin.json",
        "Largest Minimum Face Angle Cap (Integer 2D)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; \theta_{\min}=2.532^\circ$",
    ),
    (
        "examples/champions/cap_57v_3rim_drawable_3digit_int.json",
        "Smallest 3-Digit Integer Grid Cap (3-Rim, coords ≤ 500)",
        r"$V=57\ (n_{\mathrm{rim}}=3),\; F=109,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1/240$",
    ),
    (
        "examples/champions/cap_57v_6rim_drawable_3digit_int.json",
        "Smallest 3-Digit Integer Grid Cap (6-Rim, coords ≤ 950)",
        r"$V=57\ (n_{\mathrm{rim}}=6),\; F=106,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1/77.6$",
    ),
    (
        "examples/champions/cap_480v_99rim_6xmwf63_k15d6_151deg.json",
        "Lowest Maximum Angle Multi-Rim Cap",
        r"$V=480\ (n_{\mathrm{rim}}=99),\; F=859,\; \min\,d_{\mathrm{int}}=4,\; \theta_{\max}=151.95^\circ$",
    ),
    (
        "examples/history/r0_barish_71v_3rim.json",
        "Baseline: Barish (2026) 3-Rim Cap",
        r"$V=71\ (n_{\mathrm{rim}}=3),\; F=137,\; \min\,d_{\mathrm{int}}=3,\; d_{\min}/D = 1.5\times 10^{-35}$",
    ),
]

ABSTRACT_SPECS: list[tuple[str, str, str]] = [
    (
        "examples/champions/abstract_cap_22v_4rim_spread_deg4.json",
        "Smallest & Most Spread-Out Abstract Cap",
        r"$V=22\ (n_{\mathrm{rim}}=4),\; F=38,\; \min\,d_{\mathrm{int}}=4,\; d_{\min}/D = 1/49.8$",
    ),
    (
        "examples/champions/abstract_cap_42v_3rim_blind_deg4.json",
        "Blind-Discovered Pocket-Free 3-Rim Abstract Cap",
        r"$V=42\ (n_{\mathrm{rim}}=3),\; F=79,\; \min\,d_{\mathrm{int}}=4,\; d_{\min}/D = 1/153$",
    ),
    (
        "examples/champions/abstract_cap_55v_4rim_clamshell_spiral.json",
        "Clamshell Open-Spiral Abstract Cap (Convex-Liftable)",
        r"$V=55\ (n_{\mathrm{rim}}=4),\; F=104,\; \min\,d_{\mathrm{int}}=3,\; \theta_{\min}=1.008^\circ,\; \theta_{\max}=169.89^\circ$",
    ),
    (
        "examples/champions/abstract_cap_63v_9rim_140deg.json",
        "Lowest Maximum Angle Overall (Abstract Cap)",
        r"$V=63\ (n_{\mathrm{rim}}=9),\; F=115,\; \min\,d_{\mathrm{int}}=4,\; \theta_{\max}=140.25^\circ$",
    ),
]


def setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "text.color": "#0f172a",
            "axes.edgecolor": "#cbd5e1",
            "axes.linewidth": 0.8,
        }
    )


def pf(x: Any) -> float:
    if isinstance(x, (int, float)):
        return float(x)
    return float(Fraction(str(x)))


def pf_frac(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(str(x))


def extract_boundary_cycle(faces: list[tuple[int, ...]]) -> list[int]:
    de = set()
    for f in faces:
        k = len(f)
        for i in range(k):
            de.add((f[i], f[(i + 1) % k]))
    nxt = {u: v for (u, v) in de if (v, u) not in de}
    start = min(nxt)
    cyc = [start]
    while nxt[cyc[-1]] != start:
        cyc.append(nxt[cyc[-1]])
    return cyc


def compute_dmin_over_D(pts2: np.ndarray) -> float:
    n = len(pts2)
    if n < 2:
        return 1.0
    diff = pts2[:, None, :] - pts2[None, :, :]
    d2 = np.sum(diff * diff, axis=-1)
    np.fill_diagonal(d2, np.inf)
    dmin = float(np.sqrt(np.min(d2)))
    np.fill_diagonal(d2, 0.0)
    diam = float(np.sqrt(np.max(d2)))
    return dmin / diam if diam > 0 else 0.0


def tutte_embedding(n: int, faces: list[tuple[int, ...]]) -> np.ndarray:
    """Crossing-free Tutte spring embedding placing the boundary cycle on a regular polygon."""
    cyc = extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_set = set(cyc)
    adj: list[set[int]] = [set() for _ in range(n)]
    for f in faces:
        k = len(f)
        for i in range(k):
            u, v = f[i], f[(i + 1) % k]
            adj[u].add(v)
            adj[v].add(u)

    pos = np.zeros((n, 2), dtype=float)
    # Place rim vertices on a regular polygon (start at bottom-left for triangles)
    offset = -math.pi / 2.0 + math.pi / n_rim if n_rim == 3 else math.pi / 2.0
    if n_rim == 3:
        angles = [math.radians(210), math.radians(330), math.radians(90)]
    else:
        angles = [offset + 2.0 * math.pi * k / n_rim for k in range(n_rim)]
    for k, v in enumerate(cyc):
        pos[v] = [math.cos(angles[k]), math.sin(angles[k])]

    interior = [v for v in range(n) if v not in rim_set]
    m = len(interior)
    if m == 0:
        return pos
    idx_map = {v: i for i, v in enumerate(interior)}
    A = np.zeros((m, m), dtype=float)
    bx = np.zeros(m, dtype=float)
    by = np.zeros(m, dtype=float)
    for v, i in idx_map.items():
        nbrs = adj[v]
        A[i, i] = float(len(nbrs))
        for u in nbrs:
            if u in idx_map:
                A[i, idx_map[u]] = -1.0
            else:
                bx[i] += pos[u, 0]
                by[i] += pos[u, 1]
    sol_x = np.linalg.solve(A, bx)
    sol_y = np.linalg.solve(A, by)
    for v, i in idx_map.items():
        pos[v] = [sol_x[i], sol_y[i]]
    return pos


def vertex_degrees(n: int, faces: list[tuple[int, ...]]) -> np.ndarray:
    adj = [set() for _ in range(n)]
    for f in faces:
        k = len(f)
        for i in range(k):
            u, v = f[i], f[(i + 1) % k]
            adj[u].add(v)
            adj[v].add(u)
    return np.array([len(s) for s in adj], dtype=int)


def normalize_z_for_color(z_vals: np.ndarray) -> np.ndarray:
    zmin, zmax = float(np.min(z_vals)), float(np.max(z_vals))
    if zmax - zmin < 1e-30:
        return np.zeros_like(z_vals)
    t = (z_vals - zmin) / (zmax - zmin)
    # Gentle gamma for subtle dome gradients
    return np.power(np.clip(t, 0.0, 1.0), 0.75)


HEIGHT_CMAP = LinearSegmentedColormap.from_list(
    "cap_height", ["#f8fafc", "#e0f2fe", "#7dd3fc", "#0284c7", "#075985"]
)

KAPPA_CMAP = LinearSegmentedColormap.from_list(
    "cap_kappa", ["#e2e8f0", "#60a5fa", "#2563eb", "#7c3aed", "#be123c"]
)

CAP_BASE_COLORS = [
    np.array([0.42, 0.65, 0.86]),  # slate blue
    np.array([0.36, 0.74, 0.72]),  # muted teal
    np.array([0.58, 0.56, 0.82]),  # soft indigo
    np.array([0.85, 0.68, 0.45]),  # warm sand
]


def camera_basis(elev_deg: float, azim_deg: float) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    el = math.radians(elev_deg)
    az = math.radians(azim_deg)
    # Camera direction (pointing from origin toward viewer)
    cam = np.array([math.cos(el) * math.cos(az), math.cos(el) * math.sin(az), math.sin(el)])
    up_ref = np.array([0.0, 0.0, 1.0])
    right = np.cross(up_ref, cam)
    if np.linalg.norm(right) < 1e-8:
        right = np.array([1.0, 0.0, 0.0])
    else:
        right /= np.linalg.norm(right)
    up = np.cross(cam, right)
    up /= np.linalg.norm(up)
    return right, up, cam


def render_3d_mesh(
    ax: plt.Axes,
    pts3: np.ndarray,
    faces: list[tuple[int, int, int]],
    face_groups: list[int],
    rim_edges: set[tuple[int, int]],
    elev_deg: float = 24.0,
    azim_deg: float = 34.0,
    closed_convex: bool = True,
    title: str = "",
) -> None:
    """Clean exact-visibility 3D rendering of a convex polyhedron or cap."""
    center = pts3.mean(axis=0)
    P = pts3 - center
    radius = float(np.max(np.linalg.norm(P, axis=1)))
    if radius > 0:
        P = P / radius

    right, up, cam = camera_basis(elev_deg, azim_deg)
    # Key light from upper-left-front + soft fill
    light1 = np.array([-0.45, 0.35, 0.82])
    light1 = light1[0] * right + light1[1] * up + light1[2] * cam
    light1 /= np.linalg.norm(light1)

    proj_x = P @ right
    proj_y = P @ up
    depth = P @ cam
    pts2 = np.column_stack([proj_x, proj_y])

    # Ensure outward orientation for closed convex polyhedra using centroid
    polys = []
    colors = []
    depths = []
    visible_edges: set[tuple[int, int]] = set()
    visible_rim_edges: set[tuple[int, int]] = set()

    for fi, face in enumerate(faces):
        a, b, c = face[0], face[1], face[2]
        pa, pb, pc = P[a], P[b], P[c]
        nvec = np.cross(pb - pa, pc - pa)
        nlen = float(np.linalg.norm(nvec))
        if nlen < 1e-18:
            continue
        nvec /= nlen
        if closed_convex:
            centroid = P[list(face)].mean(axis=0)
            if float(np.dot(nvec, centroid)) < 0:
                nvec = -nvec
            if float(np.dot(nvec, cam)) <= -1e-6:
                continue
        else:
            if float(np.dot(nvec, cam)) < 0:
                nvec = -nvec

        ndotl = max(0.0, float(np.dot(nvec, light1)))
        ndotc = max(0.0, float(np.dot(nvec, cam)))
        shade = 0.38 + 0.46 * ndotl + 0.16 * ndotc
        base = CAP_BASE_COLORS[face_groups[fi] % len(CAP_BASE_COLORS)]
        rgb = np.clip(base * shade + 0.08 * (1.0 - base) * ndotl, 0.0, 1.0)
        polys.append(pts2[list(face)])
        colors.append((*rgb, 1.0))
        depths.append(float(depth[list(face)].mean()))

        kf = len(face)
        for i in range(kf):
            u, v = face[i], face[(i + 1) % kf]
            e = (min(u, v), max(u, v))
            if e in rim_edges:
                visible_rim_edges.add(e)
            else:
                visible_edges.add(e)

    order = np.argsort(depths)
    polys_sorted = [polys[i] for i in order]
    colors_sorted = [colors[i] for i in order]

    n_vis = len(polys_sorted)
    edge_lw = 0.55 if n_vis < 300 else (0.32 if n_vis < 1000 else 0.16)
    edge_alpha = 0.65 if n_vis < 300 else (0.50 if n_vis < 1000 else 0.35)

    pc = PolyCollection(
        polys_sorted,
        facecolors=colors_sorted,
        edgecolors=(0.06, 0.09, 0.16, edge_alpha),
        linewidths=edge_lw,
        joinstyle="round",
        zorder=2,
    )
    ax.add_collection(pc)

    if visible_rim_edges:
        segs = [(pts2[u], pts2[v]) for (u, v) in visible_rim_edges]
        lc = LineCollection(segs, colors="#0f172a", linewidths=1.55, zorder=4)
        ax.add_collection(lc)

    xs, ys = pts2[:, 0], pts2[:, 1]
    cx, cy = 0.5 * (xs.min() + xs.max()), 0.5 * (ys.min() + ys.max())
    half = 0.525 * max(xs.max() - xs.min(), ys.max() - ys.min(), 1e-6)
    ax.set_xlim(cx - half, cx + half)
    ax.set_ylim(cy - half, cy + half)
    ax.set_aspect("equal")
    ax.axis("off")
    if title:
        ax.set_title(title, fontsize=10.5, fontweight="bold", pad=4, color="#1e293b")


def render_2d_cap(
    ax: plt.Axes,
    pts2: np.ndarray,
    faces: list[tuple[int, int, int]],
    z_vals: np.ndarray | None = None,
    kappas: np.ndarray | None = None,
    title: str = "",
    show_legend: bool = True,
) -> None:
    """Clean 2D rendering of a triangulated cap (true-scale or Tutte)."""
    n = len(pts2)
    cyc = extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_set = set(cyc)
    degs = vertex_degrees(n, faces)

    # Compute face fills
    polys = [pts2[list(f)] for f in faces]
    if z_vals is not None:
        zn = normalize_z_for_color(z_vals)
        face_t = [float(np.mean(zn[list(f)])) for f in faces]
        fcolors = [(*HEIGHT_CMAP(t)[:3], 0.85) for t in face_t]
    else:
        fcolors = ["#f8fafc"] * len(faces)

    edge_lw = 0.72 if len(faces) < 160 else (0.38 if len(faces) < 400 else 0.20)
    pc = PolyCollection(
        polys,
        facecolors=fcolors,
        edgecolors="#334155",
        linewidths=edge_lw,
        joinstyle="round",
        zorder=2,
    )
    ax.add_collection(pc)

    # Rim polygon in bold dark navy
    rim_segs = [(pts2[cyc[i]], pts2[cyc[(i + 1) % n_rim]]) for i in range(n_rim)]
    ax.add_collection(LineCollection(rim_segs, colors="#0f172a", linewidths=2.0, zorder=4))

    # Plot vertices cleanly (small, translucent so dense clusters stay legible)
    if n <= 140:
        rim_pts = pts2[cyc]
        rim_s = 12 if n <= 75 else 8
        ax.scatter(
            rim_pts[:, 0], rim_pts[:, 1], s=rim_s, c="#0f172a", alpha=0.85, zorder=6, linewidths=0.0
        )
        int_idx = [v for v in range(n) if v not in rim_set]
        if kappas is not None:
            int_k = np.array([max(float(kappas[v]), 1e-300) for v in int_idx])
            lk = np.log10(int_k)
            lk_norm = (lk - lk.min()) / max(lk.max() - lk.min(), 1e-12)
            sizes = 8.0 + 18.0 * lk_norm
            ax.scatter(
                pts2[int_idx, 0],
                pts2[int_idx, 1],
                s=sizes,
                c=lk_norm,
                cmap=KAPPA_CMAP,
                vmin=0.0,
                vmax=1.0,
                alpha=0.78,
                edgecolors="#0f172a",
                linewidths=0.30,
                zorder=6,
            )
            # Highlight degree-3 interior vertices with a subtle coral ring if any
            deg3 = [v for v in int_idx if degs[v] == 3]
            if deg3:
                ax.scatter(
                    pts2[deg3, 0],
                    pts2[deg3, 1],
                    s=16,
                    facecolors="none",
                    edgecolors="#dc2626",
                    alpha=0.80,
                    linewidths=0.7,
                    zorder=7,
                )
        else:
            deg3 = [v for v in int_idx if degs[v] == 3]
            deg4 = [v for v in int_idx if degs[v] >= 4]
            s4 = 4.0 if n <= 75 else 2.8
            s3 = 4.5 if n <= 75 else 3.2
            if deg4:
                ax.scatter(
                    pts2[deg4, 0],
                    pts2[deg4, 1],
                    s=s4,
                    c="#1e3a8a",
                    alpha=0.65,
                    edgecolors="white",
                    linewidths=0.15,
                    zorder=6,
                )
            if deg3:
                ax.scatter(
                    pts2[deg3, 0],
                    pts2[deg3, 1],
                    s=s3,
                    c="#dc2626",
                    alpha=0.72,
                    edgecolors="white",
                    linewidths=0.15,
                    zorder=7,
                )
            if show_legend and (deg3 or deg4):
                handles = []
                if deg4:
                    handles.append(
                        Line2D(
                            [0], [0], marker="o", color="w",
                            markerfacecolor="#1e3a8a", alpha=0.8, markersize=4.2, label=r"$\deg \geq 4$"
                        )
                    )
                if deg3:
                    handles.append(
                        Line2D(
                            [0], [0], marker="o", color="w",
                            markerfacecolor="#dc2626", alpha=0.82, markersize=4.4, label=r"$\deg = 3$"
                        )
                    )
                ax.legend(
                    handles=handles,
                    loc="lower right",
                    frameon=True,
                    facecolor="white",
                    edgecolor="#e2e8f0",
                    fontsize=8.0,
                    handletextpad=0.3,
                    borderpad=0.35,
                )

    xs, ys = pts2[:, 0], pts2[:, 1]
    cx, cy = 0.5 * (xs.min() + xs.max()), 0.5 * (ys.min() + ys.max())
    half = 0.525 * max(xs.max() - xs.min(), ys.max() - ys.min(), 1e-6)
    ax.set_xlim(cx - half, cx + half)
    ax.set_ylim(cy - half, cy + half)
    ax.set_aspect("equal")
    ax.axis("off")
    if title:
        ax.set_title(title, fontsize=10.5, fontweight="bold", pad=4, color="#1e293b")


def load_cap_data(d: dict[str, Any]) -> tuple[np.ndarray, np.ndarray | None, np.ndarray | None, list[tuple[int, int, int]], np.ndarray | None]:
    """Return (pts2, z_vals, kappas, faces, pts3_optional)."""
    faces = [tuple(int(i) for i in f) for f in d["faces"]]
    if "Q3_exact" in d:
        pts3 = np.array([[pf(c) for c in q] for q in d["Q3_exact"]], dtype=float)
        # Project onto the rim plane (vertices 0, 1, 2)
        p0, p1, p2 = pts3[0], pts3[1], pts3[2]
        e1 = p1 - p0
        e1 /= np.linalg.norm(e1)
        nrm = np.cross(p1 - p0, p2 - p0)
        nrm /= np.linalg.norm(nrm)
        # Ensure interior vertices have positive height along nrm
        heights = (pts3 - p0) @ nrm
        if heights.max() < abs(heights.min()):
            nrm = -nrm
            heights = -heights
        e2 = np.cross(nrm, e1)
        pts2 = np.column_stack([(pts3 - p0) @ e1, (pts3 - p0) @ e2])
        return pts2, heights, None, faces, pts3

    if "verts" in d and "denom_P" in d:
        dp = int(d["denom_P"])
        dz = int(d["denom_Z"])
        verts = d["verts"]
        pts2 = np.array(
            [[float(Fraction(int(v["X"]), 1 << dp)), float(Fraction(int(v["Y"]), 1 << dp))] for v in verts],
            dtype=float,
        )
        z_vals = np.array([float(Fraction(int(v["H"]), 1 << dz)) for v in verts], dtype=float)
        return pts2, z_vals, None, faces, None

    p_raw = d.get("P_exact") or d.get("P")
    pts2 = np.array([[pf(x), pf(y)] for x, y in p_raw], dtype=float)
    z_raw = d.get("Z_exact") or d.get("Z")
    z_vals = np.array([pf(z) for z in z_raw], dtype=float) if z_raw is not None else None
    k_raw = d.get("kappas_exact") or d.get("kappa_str")
    kappas = np.array([pf(k) for k in k_raw], dtype=float) if k_raw is not None else None
    return pts2, z_vals, kappas, faces, None


def extract_regtet_cap0(
    pts3: np.ndarray, faces: list[tuple[int, int, int]]
) -> tuple[np.ndarray, np.ndarray, list[tuple[int, int, int]], list[int], set[tuple[int, int]]]:
    """Partition a 4-cap regular tetrahedron into its 4 caps and extract Cap 0 projected to 2D."""
    # Vertices 0..3 are the 4 tetrahedron corners
    tet_faces = [(0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2)]
    tet_normals = []
    for a, b, c in tet_faces:
        nrm = np.cross(pts3[b] - pts3[a], pts3[c] - pts3[a])
        nrm /= np.linalg.norm(nrm)
        if np.dot(nrm, pts3[a] + pts3[b] + pts3[c]) < 0:
            nrm = -nrm
        tet_normals.append(nrm)

    face_groups = []
    cap0_faces_raw = []
    for a, b, c in faces:
        cent = (pts3[a] + pts3[b] + pts3[c]) / 3.0
        g = int(np.argmax([float(np.dot(cent, nrm)) for nrm in tet_normals]))
        face_groups.append(g)
        if g == 0:
            cap0_faces_raw.append((a, b, c))

    # Build local indexing for cap 0 with rim vertices (0, 1, 2) first
    rim = list(tet_faces[0])
    used = sorted({v for f in cap0_faces_raw for v in f} - set(rim))
    local_verts = rim + used
    vmap = {v: i for i, v in enumerate(local_verts)}
    cap0_faces = [(vmap[a], vmap[b], vmap[c]) for (a, b, c) in cap0_faces_raw]
    Q = pts3[local_verts]

    p0, p1, p2 = Q[0], Q[1], Q[2]
    e1 = p1 - p0
    e1 /= np.linalg.norm(e1)
    nrm = tet_normals[0]
    e2 = np.cross(nrm, e1)
    pts2 = np.column_stack([(Q - p0) @ e1, (Q - p0) @ e2])
    z_vals = (Q - p0) @ nrm

    rim_edges = {(min(i, j), max(i, j)) for i in range(4) for j in range(i + 1, 4)}
    return pts2, z_vals, cap0_faces, face_groups, rim_edges


def render_closed_3d(path_rel: str, title: str, subtitle: str) -> None:
    d = json.loads((REPO_ROOT / path_rel).read_text(encoding="utf-8"))
    stem = Path(path_rel).stem

    if "closed_3d_finite_z" in d:
        # 2-cap asymmetric lens -> 3-panel figure (3D lens, Top cap, Bottom cap)
        c3 = d["closed_3d_finite_z"]
        pts3 = np.array([[pf(c) for c in pt] for pt in c3["pts3"]], dtype=float)
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]

        # Exaggerate top & bottom domes independently if asymmetric so both are visible
        xy_span = max(float(np.ptp(pts3[:, 0])), float(np.ptp(pts3[:, 1])), 1e-12)
        z_pos = float(np.max(pts3[:, 2]))
        z_neg = float(-np.min(pts3[:, 2]))
        pts3_vis = pts3.copy()
        if max(z_pos, z_neg) / xy_span < 0.12:
            if z_pos > 0:
                pts3_vis[pts3[:, 2] > 0, 2] *= 0.22 * xy_span / z_pos
            if z_neg > 0:
                pts3_vis[pts3[:, 2] < 0, 2] *= 0.22 * xy_span / z_neg
            label_3d = "3D Lens (height exaggerated)"
        else:
            label_3d = "3D Lens (1:1 true scale)"

        # Group faces into top (z >= 0) vs bottom (z < 0)
        face_groups = []
        for a, b, c in faces3:
            zc = (pts3[a, 2] + pts3[b, 2] + pts3[c, 2]) / 3.0
            face_groups.append(0 if zc >= 0 else 3)
        rim_edges = {(0, 1), (1, 2), (0, 2)}

        top_pts2, top_z, _, top_faces, _ = load_cap_data(d["top_cap"])
        bot_pts2, bot_z, _, bot_faces, _ = load_cap_data(d["bot_cap"])
        top_tutte = tutte_embedding(len(top_pts2), top_faces)
        bot_tutte = tutte_embedding(len(bot_pts2), bot_faces)

        fig, axes = plt.subplots(1, 3, figsize=(12.2, 4.6), dpi=180)
        fig.patch.set_facecolor("white")
        render_3d_mesh(axes[0], pts3_vis, faces3, face_groups, rim_edges, elev_deg=8, azim_deg=35, closed_convex=True, title=label_3d)
        render_2d_cap(axes[1], top_tutte, top_faces, z_vals=top_z, title=f"Top Cap ({len(top_pts2)} vertices, Tutte embedding)")
        render_2d_cap(axes[2], bot_tutte, bot_faces, z_vals=bot_z, title=f"Bottom Cap ({len(bot_pts2)} vertices, Tutte embedding)")
    elif "cell_vertices" in d and "cell_polygons" in d:
        # 2-strong + 2-weak polygonal half-turn asymmetric tetrahedron -> 3-panel figure
        pts3 = np.array([[pf(c) for c in pt] for pt in d["pts3_exact"]], dtype=float)
        polys3 = [tuple(int(i) for i in f) for f in d["polygons"]]
        cell_vertices = [list(map(int, cv)) for cv in d["cell_vertices"]]
        cell_polygons = [list(map(int, cp)) for cp in d["cell_polygons"]]
        face_groups = [0] * len(polys3)
        for ci, cp in enumerate(cell_polygons):
            for fi in cp:
                face_groups[fi] = ci
        rim_edges = {(i, j) for i in range(4) for j in range(i + 1, 4)}

        mid = 0.5 * (pts3[0] + pts3[3])
        ex = pts3[3] - pts3[0]
        D_len = float(np.linalg.norm(ex))
        ex = ex / D_len
        v12 = pts3[2] - pts3[1]
        ey = v12 - float(np.dot(v12, ex)) * ex
        ey = ey / float(np.linalg.norm(ey))
        ez = np.cross(ex, ey)
        R = np.vstack([ex, ey, ez])
        Q = ((pts3 - mid) @ R.T) / (0.5 * D_len)
        yspan = float(Q[:, 1].max() - Q[:, 1].min())
        zspan = float(Q[:, 2].max() - Q[:, 2].min())
        scale_yz = 0.42 / max(yspan, zspan, 1e-12)
        Q[:, 1] *= scale_yz
        Q[:, 2] *= scale_yz

        def _cap_poly_tutte(ci: int):
            cv = cell_vertices[ci]
            imap = {gv: lv for lv, gv in enumerate(cv)}
            cp_loc = [tuple(imap[v] for v in polys3[fi]) for fi in cell_polygons[ci]]
            Qc = pts3[cv]
            nrm = np.cross(Qc[1] - Qc[0], Qc[2] - Qc[0])
            if float(np.dot(Qc[3] - Qc[0], nrm)) < 0:
                nrm = -nrm
            nrm = nrm / float(np.linalg.norm(nrm))
            zc = (Qc - Qc[0]) @ nrm
            cp_ccw = []
            for pf_loc in cp_loc:
                a, b, c = pf_loc[0], pf_loc[1], pf_loc[2]
                if float(np.dot(np.cross(Qc[b] - Qc[a], Qc[c] - Qc[a]), nrm)) < 0:
                    cp_ccw.append(tuple(reversed(pf_loc)))
                else:
                    cp_ccw.append(pf_loc)
            emb = tutte_embedding(len(cv), cp_ccw)
            return emb, cp_ccw, zc

        s_emb, s_polys, s_z = _cap_poly_tutte(0)
        w_emb, w_polys, w_z = _cap_poly_tutte(2)
        fig, axes = plt.subplots(1, 3, figsize=(12.2, 4.6), dpi=180)
        fig.patch.set_facecolor("white")
        render_3d_mesh(axes[0], Q, polys3, face_groups, rim_edges, elev_deg=24, azim_deg=-35, closed_convex=True, title="3D Polygonal Tet (waist expanded)")
        render_2d_cap(axes[1], s_emb, s_polys, z_vals=s_z, title=f"Strong Cap ×2 ({len(s_emb)}v, {len(s_polys)}f, Tutte)")
        render_2d_cap(axes[2], w_emb, w_polys, z_vals=w_z, title=f"Weak Cap ×2 ({len(w_emb)}v, {len(w_polys)}f, Tutte)")
    elif "cell_vertices" in d and "cell_faces" in d:
        # 2-strong + 2-weak half-turn asymmetric tetrahedron -> 3-panel figure
        pts3 = np.array([[pf(c) for c in pt] for pt in d["pts3_exact"]], dtype=float)
        faces3 = [tuple(int(i) for i in f) for f in d["faces"]]
        cell_vertices = [list(map(int, cv)) for cv in d["cell_vertices"]]
        cell_faces = [list(map(int, cf)) for cf in d["cell_faces"]]
        face_groups = [0] * len(faces3)
        for ci, cf in enumerate(cell_faces):
            for fi in cf:
                face_groups[fi] = ci
        rim_edges = {(i, j) for i in range(4) for j in range(i + 1, 4)}

        # Align along spindle axis c->d and expand narrow waist so all 4 caps are clearly visible
        mid = 0.5 * (pts3[0] + pts3[3])
        ex = pts3[3] - pts3[0]
        D_len = float(np.linalg.norm(ex))
        ex = ex / D_len
        v12 = pts3[2] - pts3[1]
        ey = v12 - float(np.dot(v12, ex)) * ex
        ey = ey / float(np.linalg.norm(ey))
        ez = np.cross(ex, ey)
        R = np.vstack([ex, ey, ez])
        Q = ((pts3 - mid) @ R.T) / (0.5 * D_len)
        yspan = float(Q[:, 1].max() - Q[:, 1].min())
        zspan = float(Q[:, 2].max() - Q[:, 2].min())
        scale_yz = 0.42 / max(yspan, zspan, 1e-12)
        Q[:, 1] *= scale_yz
        Q[:, 2] *= scale_yz

        def _cap_tutte(ci: int):
            cv = cell_vertices[ci]
            imap = {gv: lv for lv, gv in enumerate(cv)}
            cf_loc = [(imap[faces3[fi][0]], imap[faces3[fi][1]], imap[faces3[fi][2]]) for fi in cell_faces[ci]]
            Qc = pts3[cv]
            nrm = np.cross(Qc[1] - Qc[0], Qc[2] - Qc[0])
            if float(np.dot(Qc[3] - Qc[0], nrm)) < 0:
                nrm = -nrm
            nrm = nrm / float(np.linalg.norm(nrm))
            zc = (Qc - Qc[0]) @ nrm
            cf_ccw = []
            for a, b, c in cf_loc:
                if float(np.dot(np.cross(Qc[b] - Qc[a], Qc[c] - Qc[a]), nrm)) < 0:
                    cf_ccw.append((a, c, b))
                else:
                    cf_ccw.append((a, b, c))
            emb = tutte_embedding(len(cv), cf_ccw)
            return emb, cf_ccw, zc

        s_emb, s_faces, s_z = _cap_tutte(0)
        w_emb, w_faces, w_z = _cap_tutte(2)
        fig, axes = plt.subplots(1, 3, figsize=(12.2, 4.6), dpi=180)
        fig.patch.set_facecolor("white")
        render_3d_mesh(axes[0], Q, faces3, face_groups, rim_edges, elev_deg=24, azim_deg=-35, closed_convex=True, title="3D Tetrahedron (waist expanded)")
        render_2d_cap(axes[1], s_emb, s_faces, z_vals=s_z, title=f"Strong Cap ×2 ({len(s_emb)}v, Tutte)")
        render_2d_cap(axes[2], w_emb, w_faces, z_vals=w_z, title=f"Weak Cap ×2 ({len(w_emb)}v, Tutte)")
    else:
        if "closed_3d" in d:
            pts3 = np.array([[pf(c) for c in pt] for pt in d["closed_3d"]["pts3_exact"]], dtype=float)
            faces3 = [tuple(int(i) for i in f) for f in d["closed_3d"]["faces"]]
        else:
            pts3 = np.array([[pf(c) for c in pt] for pt in d["pts3_exact"]], dtype=float)
            faces3 = [tuple(int(i) for i in f) for f in d["faces"]]

        cap_pts2, cap_z, cap_faces, face_groups, rim_edges = extract_regtet_cap0(pts3, faces3)
        dmin_ratio = compute_dmin_over_D(cap_pts2)

        fig, axes = plt.subplots(1, 2, figsize=(8.8, 4.9), dpi=180)
        fig.patch.set_facecolor("white")

        render_3d_mesh(
            axes[0], pts3, faces3, face_groups, rim_edges,
            elev_deg=22, azim_deg=32, closed_convex=True,
            title="Closed 3D Polyhedron (1:1 true scale)",
        )
        if dmin_ratio < 1e-3:
            emb = tutte_embedding(len(cap_pts2), cap_faces)
            render_2d_cap(
                axes[1], emb, cap_faces, z_vals=cap_z,
                title=f"One Cap ({len(cap_pts2)} vertices, Tutte embedding)",
            )
        else:
            render_2d_cap(
                axes[1], cap_pts2, cap_faces, z_vals=cap_z,
                title=f"One Cap ({len(cap_pts2)} vertices, true-scale 2D)",
            )

    fig.suptitle(title, fontsize=12.8, fontweight="bold", y=0.975, color="#0f172a")
    fig.text(0.5, 0.91, subtitle, ha="center", va="center", fontsize=9.8, color="#475569")
    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.02, top=0.83, wspace=0.04)
    out = OUT_DIR / f"{stem}.svg"
    fig.savefig(out, format="svg", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def render_cap_example(path_rel: str, title: str, subtitle: str) -> None:
    d = json.loads((REPO_ROOT / path_rel).read_text(encoding="utf-8"))
    stem = Path(path_rel).stem
    pts2, z_vals, kappas, faces, pts3_opt = load_cap_data(d)
    n = len(pts2)
    dmin_ratio = compute_dmin_over_D(pts2)
    cyc = extract_boundary_cycle(faces)
    n_rim = len(cyc)
    rim_edges = {(min(cyc[i], cyc[(i + 1) % n_rim]), max(cyc[i], cyc[(i + 1) % n_rim])) for i in range(n_rim)}

    if pts3_opt is not None:
        # Macroscopic finite-Z cap (51v super-dome): true-scale 3D dome + Tutte cap
        fig, axes = plt.subplots(1, 2, figsize=(8.8, 4.9), dpi=180)
        fig.patch.set_facecolor("white")
        # Align rim plane horizontally for the 3D view
        p0, p1, p2 = pts3_opt[0], pts3_opt[1], pts3_opt[2]
        e1 = p1 - p0; e1 /= np.linalg.norm(e1)
        nrm = np.cross(p1 - p0, p2 - p0); nrm /= np.linalg.norm(nrm)
        if ((pts3_opt - p0) @ nrm).max() < abs(((pts3_opt - p0) @ nrm).min()):
            nrm = -nrm
        e2 = np.cross(nrm, e1)
        pts3_aligned = np.column_stack([(pts3_opt - p0) @ e1, (pts3_opt - p0) @ e2, (pts3_opt - p0) @ nrm])
        render_3d_mesh(
            axes[0], pts3_aligned, faces, [0] * len(faces), rim_edges,
            elev_deg=26, azim_deg=35, closed_convex=False,
            title="3D Cap Dome (1:1 true scale)",
        )
        emb = tutte_embedding(n, faces)
        render_2d_cap(axes[1], emb, faces, z_vals=z_vals, title="Combinatorial Triangulation (Tutte embedding)")
    elif dmin_ratio < 1e-3:
        # Deeply nested cap: True-scale 2D + Tutte combinatorial embedding
        fig, axes = plt.subplots(1, 2, figsize=(8.8, 4.9), dpi=180)
        fig.patch.set_facecolor("white")
        render_2d_cap(axes[0], pts2, faces, z_vals=z_vals, kappas=kappas, title="True-Scale 2D Projection", show_legend=False)
        emb = tutte_embedding(n, faces)
        render_2d_cap(axes[1], emb, faces, z_vals=z_vals, kappas=kappas, title="Combinatorial Triangulation (Tutte embedding)")
    elif z_vals is not None:
        # Well-spread strictly convex shallow cap: True-scale 2D + normalized 3D dome
        fig, axes = plt.subplots(1, 2, figsize=(8.8, 4.9), dpi=180)
        fig.patch.set_facecolor("white")
        render_2d_cap(axes[0], pts2, faces, z_vals=z_vals, title="True-Scale 2D Triangulation")
        xy_span = max(float(np.ptp(pts2[:, 0])), float(np.ptp(pts2[:, 1])), 1e-12)
        zn = z_vals - z_vals.min()
        z_max = max(float(zn.max()), 1e-300)
        pts3_lift = np.column_stack([pts2[:, 0], pts2[:, 1], zn * (0.28 * xy_span / z_max)])
        render_3d_mesh(
            axes[1], pts3_lift, faces, [0] * len(faces), rim_edges,
            elev_deg=30, azim_deg=38, closed_convex=False,
            title="3D Convex Cap (height normalized)",
        )
    else:
        # Well-spread abstract curvature benchmark: clean single-panel 2D triangulation
        fig, ax = plt.subplots(1, 1, figsize=(5.0, 5.4), dpi=180)
        fig.patch.set_facecolor("white")
        render_2d_cap(ax, pts2, faces, z_vals=None, kappas=kappas, title="True-Scale 2D Triangulation (color/size = log κ)")

    fig.suptitle(title, fontsize=12.4, fontweight="bold", y=0.975, color="#0f172a")
    fig.text(0.5, 0.91, subtitle, ha="center", va="center", fontsize=9.6, color="#475569")
    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.02, top=0.83, wspace=0.04)
    out = OUT_DIR / f"{stem}.svg"
    fig.savefig(out, format="svg", bbox_inches="tight", pad_inches=0.06)
    plt.close(fig)


def main() -> None:
    setup_style()
    OUT_DIR.mkdir(parents=True, exist_ok=True)
    total = len(CLOSED_3D_SPECS) + len(CAP_SPECS) + len(ABSTRACT_SPECS)
    done = 0
    for rel, title, sub in CLOSED_3D_SPECS:
        render_closed_3d(rel, title, sub)
        done += 1
        print(f"[{done:2d}/{total}] {Path(rel).stem}.svg")
    for rel, title, sub in CAP_SPECS:
        render_cap_example(rel, title, sub)
        done += 1
        print(f"[{done:2d}/{total}] {Path(rel).stem}.svg")
    for rel, title, sub in ABSTRACT_SPECS:
        render_cap_example(rel, title, sub)
        done += 1
        print(f"[{done:2d}/{total}] {Path(rel).stem}.svg")
    print(f"Done: wrote {done} SVGs to {OUT_DIR}")


if __name__ == "__main__":
    main()
