#!/usr/bin/env python3
"""
Render publication-grade PNG + SVG figures for the Dürer counterexamples repo:
  1. figures/cap_28v_3rim_stacked.{png,svg}
     Clean 2-panel diagram of the record 28-vertex / 51-face purely stacked
     strictly convex 3-rim cap:
       - Panel (a): Full 28v cap at 1x true scale with macro double-gadget
         (s_l, GlA, GlB) and rim triangle (A, C, B).
       - Panel (b): Asymptotic core zoom (x2^80 around hub r) revealing the
         single bent-arm hub mechanism (r, l, w_H2, 7v gadget H) and Mode-A
         hub-fan witness faces f1=(r,B,A) and f2=(r,l,H_A1).
  2. figures/progression_pareto.{png,svg}
     Clean 2x2 multi-panel chart showing verified progress across Rounds 0-12:
       (a) Closed 3D Polyhedron Vertices V (276 -> 87; R12 266-bit finite-Z 87v Lens & 104v RegTet d>=4!) + R12 196v Sub-200 Super-Dome (Z/D=0.236, 2.174x vol, 0 fans!)
       (b) Strictly Convex 3-Rim Cap Vertices V (71 -> 28; R12 28v Sharpness & 3 Exact Obstruction Theorems + R12 51v NS7 Super-Dome Cap!)
       (c) Strictly Convex Max Angle theta_max (Closed 3D & Cap -> 151.85 deg SNSF-Q86; R8-R11 Sealed 150.00 deg Barrier)
       (d) True-Scale Drawability log10(d_min / D) (-34.82 -> -1.78 = 1/60.5) & R12 Physical-3D Super-Dome (1/4.24, 41.02 deg) + Rim-Subtension Dichotomy (PENT5 72 deg)
"""

from __future__ import annotations

import json
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import FancyBboxPatch, Polygon
import numpy as np

REPO_ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = REPO_ROOT / "figures"
CATALOG_PATH = REPO_ROOT / "catalog.json"
CAP28_PATH = REPO_ROOT / "examples" / "champions" / "cap_28v_3rim_stacked.json"


def _setup_style() -> None:
    plt.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "axes.edgecolor": "#334155",
            "axes.linewidth": 0.9,
            "xtick.color": "#334155",
            "ytick.color": "#334155",
            "text.color": "#0f172a",
        }
    )


def render_cap_28v() -> None:
    d = json.loads(CAP28_PATH.read_text(encoding="utf-8"))
    P_ex = [(Fraction(x), Fraction(y)) for x, y in d["P"]]
    faces = [tuple(f) for f in d["faces"]]
    meta = d["meta"]
    rho_pow = int(d["params"]["rho_pow"])
    metrics = d["metrics"]

    pts = np.array([[float(p[0]), float(p[1])] for p in P_ex])
    scale_core = Fraction(1 << rho_pow)
    r0 = P_ex[3]
    pts_core = np.array(
        [[float((p[0] - r0[0]) * scale_core), float((p[1] - r0[1]) * scale_core)] for p in P_ex]
    )

    edges = set()
    for a, b, c in faces:
        for u, v in ((a, b), (b, c), (c, a)):
            edges.add((min(u, v), max(u, v)))

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(13.6, 6.2), dpi=240, gridspec_kw={"width_ratios": [1.05, 1.0]}
    )
    fig.patch.set_facecolor("white")

    # ---- Panel (a): Full 28v cap at 1x true scale ----
    # Soft background fill of rim triangle
    ax1.add_patch(
        Polygon(pts[[0, 1, 2]], closed=True, facecolor="#f8fafc", edgecolor="none", zorder=0)
    )
    # Highlight the Mode-A witness face f1 = (r, B, A) = (3, 2, 0)
    ax1.add_patch(
        Polygon(
            pts[[3, 2, 0]],
            closed=True,
            facecolor="#fde68a",
            alpha=0.45,
            edgecolor="none",
            zorder=0.5,
        )
    )

    rim_e = [(pts[u], pts[v]) for (u, v) in edges if u < 3 and v < 3]
    gad_e = [
        (pts[u], pts[v])
        for (u, v) in edges
        if not (u < 3 and v < 3) and (u in range(5, 20) or v in range(5, 20))
    ]
    core_macro_e = [
        (pts[u], pts[v])
        for (u, v) in edges
        if not (u < 3 and v < 3) and not (u in range(5, 20) or v in range(5, 20))
    ]

    ax1.add_collection(
        LineCollection(gad_e, colors="#3b82f6", linewidths=0.95, alpha=0.82, zorder=2)
    )
    ax1.add_collection(
        LineCollection(core_macro_e, colors="#dc2626", linewidths=1.35, alpha=0.85, zorder=2.5)
    )
    ax1.add_collection(LineCollection(rim_e, colors="#0f172a", linewidths=2.2, zorder=3))

    # Plot vertices cleanly
    ax1.scatter(pts[:3, 0], pts[:3, 1], c="#0f172a", s=55, marker="s", zorder=5)
    ax1.scatter(pts[5, 0], pts[5, 1], c="#ea580c", s=52, marker="D", edgecolors="white", lw=0.6, zorder=5)
    ax1.scatter(pts[6:13, 0], pts[6:13, 1], c="#16a34a", s=26, edgecolors="white", lw=0.4, zorder=4.5)
    ax1.scatter(pts[13:20, 0], pts[13:20, 1], c="#7c3aed", s=26, edgecolors="white", lw=0.4, zorder=4.5)
    ax1.scatter(pts[3, 0], pts[3, 1], c="#dc2626", s=64, edgecolors="white", lw=0.8, zorder=6)

    # Clean non-clipping annotations
    ax1.annotate("A (rim 0)", pts[0], xytext=(-46, -16), textcoords="offset points", fontsize=9.5, fontweight="bold")
    ax1.annotate("C (rim 1)", pts[1], xytext=(-30, 9), textcoords="offset points", fontsize=9.5, fontweight="bold")
    ax1.annotate("B (rim 2)", pts[2], xytext=(8, 8), textcoords="offset points", fontsize=9.5, fontweight="bold")
    ax1.annotate(
        "s_l (splitter)",
        pts[5],
        xytext=(-12, 12),
        textcoords="offset points",
        fontsize=9.0,
        fontweight="bold",
        color="#c2410c",
    )
    ax1.annotate(
        "GlA & GlB\n(14v double-gadget\nblocking l -> rim)",
        pts[6],
        xytext=(-122, -40),
        textcoords="offset points",
        fontsize=8.3,
        color="#1e40af",
        bbox=dict(boxstyle="round,pad=0.3", fc="#eff6ff", ec="#93c5fd", lw=0.8),
        arrowprops=dict(arrowstyle="->", color="#2563eb", lw=1.1, connectionstyle="arc3,rad=0.15"),
    )
    ax1.annotate(
        f"Asymptotic core\n(r, l, w_H2, 7v H)\nscale rho = 2^(-{rho_pow})\n[see Panel (b)]",
        pts[3],
        xytext=(34, -56),
        textcoords="offset points",
        fontsize=8.3,
        fontweight="bold",
        color="#991b1b",
        bbox=dict(boxstyle="round,pad=0.32", fc="#fef2f2", ec="#fca5a5", lw=0.9),
        arrowprops=dict(arrowstyle="->", color="#dc2626", lw=1.2, connectionstyle="arc3,rad=-0.15"),
    )
    ax1.annotate(
        "Witness face f1 = (r, B, A)",
        xy=(1.5, -2.5),
        xytext=(-4.8, -7.2),
        fontsize=8.3,
        style="italic",
        color="#92400e",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.25", fc="#fffbeb", ec="#fcd34d", lw=0.8),
        arrowprops=dict(arrowstyle="->", color="#b45309", lw=1.0),
    )

    ax1.set_aspect("equal", adjustable="box")
    ax1.set_xlim(-12.2, 12.2)
    ax1.set_ylim(-10.2, 7.6)
    ax1.set_xlabel("x (1x true scale)", fontsize=9.5)
    ax1.set_ylabel("y (1x true scale)", fontsize=9.5)
    ax1.set_title("(a) Full 28-Vertex / 51-Face Purely Stacked Cap", fontsize=11.0, fontweight="bold", pad=10)
    ax1.grid(True, linestyle=":", alpha=0.35)

    # ---- Panel (b): Asymptotic Core Zoom (x 2^80 around hub r) ----
    core_idx = [3, 4] + list(range(20, 28))
    cx_min, cx_max = pts_core[core_idx, 0].min(), pts_core[core_idx, 0].max()
    cy_min, cy_max = pts_core[core_idx, 1].min(), pts_core[core_idx, 1].max()
    xmin, xmax = -0.045, 0.238
    ymin, ymax = -0.048, 0.168

    # Shade witness face f2 = (r, l, H_A1) = (3, 4, 23)
    ax2.add_patch(
        Polygon(
            pts_core[[3, 4, 23]],
            closed=True,
            facecolor="#bfdbfe",
            alpha=0.72,
            edgecolor="none",
            zorder=0.5,
        )
    )
    # Shade clip of witness face f1 = (r, B, A) in core coords
    ray_B = pts[2] / np.linalg.norm(pts[2])
    ray_A = pts[0] / np.linalg.norm(pts[0])
    ray_C = pts[1] / np.linalg.norm(pts[1])
    f1_poly = np.array([[0.0, 0.0], 0.5 * ray_B, 0.5 * (ray_B + ray_A), 0.5 * ray_A])
    ax2.add_patch(
        Polygon(f1_poly, closed=True, facecolor="#fde68a", alpha=0.45, edgecolor="none", zorder=0.4)
    )

    # Draw edges intersecting core box (clip long rays from r/l/w_H2 toward macro vertices)
    core_edges = []
    bent_arm_edges = []
    for u, v in edges:
        in_u = u in core_idx
        in_v = v in core_idx
        if not (in_u or in_v):
            continue
        p_u = pts_core[u]
        p_v = pts_core[v]
        if in_u and in_v:
            if {u, v} in ({3, 4}, {3, 20}, {4, 20}):
                bent_arm_edges.append((p_u, p_v))
            else:
                core_edges.append((p_u, p_v))
        else:
            # Ray from core vertex toward macro vertex
            src = p_u if in_u else p_v
            dst = p_v if in_u else p_u
            vec = dst - src
            nrm = np.linalg.norm(vec)
            if nrm > 0:
                core_edges.append((src, src + 0.40 * vec / nrm))

    ax2.add_collection(
        LineCollection(core_edges, colors="#475569", linewidths=0.95, alpha=0.80, zorder=2)
    )
    ax2.add_collection(
        LineCollection(bent_arm_edges, colors="#dc2626", linewidths=2.0, alpha=0.92, zorder=3)
    )

    # Forced cut-forest direction arrows along bent arm: l -> r and H -> r
    ax2.annotate(
        "",
        xy=(0.012, 0.0056),
        xytext=(0.158, 0.0748),
        arrowprops=dict(arrowstyle="-|>,head_width=0.35,head_length=0.55", color="#b91c1c", lw=2.2, ls="--"),
        zorder=4,
    )
    ax2.text(
        0.112,
        0.025,
        "forced l -> r\n(blocked by GlA, GlB)",
        fontsize=8.3,
        fontweight="bold",
        color="#991b1b",
        ha="center",
    )

    # Vertices in core
    ax2.scatter(pts_core[21:28, 0], pts_core[21:28, 1], c="#2563eb", s=34, edgecolors="white", lw=0.5, zorder=5)
    ax2.scatter(pts_core[20, 0], pts_core[20, 1], c="#ea580c", s=62, marker="D", edgecolors="white", lw=0.7, zorder=6)
    ax2.scatter(pts_core[[3, 4], 0], pts_core[[3, 4], 1], c="#dc2626", s=74, edgecolors="white", lw=0.8, zorder=7)

    ax2.annotate("r (hub)", pts_core[3], xytext=(-24, -17), textcoords="offset points", fontsize=9.8, fontweight="bold", color="#991b1b")
    ax2.annotate("l (bent-arm\npivot)", pts_core[4], xytext=(8, -10), textcoords="offset points", fontsize=9.2, fontweight="bold", color="#991b1b")
    ax2.annotate("w_H2 (helper)", pts_core[20], xytext=(7, 7), textcoords="offset points", fontsize=9.0, fontweight="bold", color="#c2410c")
    ax2.annotate(
        "H (7v pocket\ngadget)",
        pts_core[21],
        xytext=(-62, 20),
        textcoords="offset points",
        fontsize=8.6,
        fontweight="bold",
        color="#1d4ed8",
        arrowprops=dict(arrowstyle="->", color="#2563eb", lw=1.0),
    )
    ax2.text(0.088, 0.068, "f2", fontsize=9.0, fontweight="bold", color="#1e40af")
    ax2.text(-0.012, -0.032, "f1 = (r, B, A)", fontsize=8.4, style="italic", color="#92400e")

    # Ray direction indicators near border
    ax2.text(0.118, 0.153, "to s_l, GlA, GlB ->", fontsize=8.0, color="#475569", ha="center")
    ax2.text(-0.039, 0.130, "to B", fontsize=8.0, color="#475569")

    # Summary badge in upper-left/lower-right clear area
    badge = (
        "Exact Fraction + Z3 UNSAT (Modes A/B/C)\n"
        f"V = 28 (3 rim, 25 int), F = 51, purely stacked\n"
        f"theta_max = {metrics['theta_max_deg']:.4f} deg | 1,275 concavity checks < 0\n"
        "4 copies -> 104v / 204f closed 3D polyhedron"
    )
    ax2.text(
        0.97,
        0.04,
        badge,
        transform=ax2.transAxes,
        fontsize=7.9,
        va="bottom",
        ha="right",
        family="monospace",
        bbox=dict(boxstyle="round,pad=0.38", fc="white", ec="#64748b", alpha=0.95, lw=0.8),
        zorder=8,
    )

    ax2.set_aspect("equal", adjustable="box")
    ax2.set_xlim(xmin, xmax)
    ax2.set_ylim(ymin, ymax)
    ax2.set_xlabel(f"(x - x_r) * 2^{rho_pow}", fontsize=9.5)
    ax2.set_ylabel(f"(y - y_r) * 2^{rho_pow}", fontsize=9.5)
    ax2.set_title(f"(b) Asymptotic Core Zoom (x 2^{rho_pow}): Single Bent-Arm Hub", fontsize=11.0, fontweight="bold", pad=10)
    ax2.grid(True, linestyle=":", alpha=0.35)

    fig.suptitle(
        "Record Smallest Strictly Convex 3-Rim Cap: 28 Vertices, 51 Faces (Purely Stacked)",
        fontsize=13.0,
        fontweight="bold",
        y=0.98,
    )
    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.935])

    for ext in ("png", "svg"):
        out = FIG_DIR / f"cap_28v_3rim_stacked.{ext}"
        fig.savefig(out, dpi=240 if ext == "png" else None)
    plt.close(fig)
    print(f"Rendered {FIG_DIR / 'cap_28v_3rim_stacked.png'} and .svg")


def render_progression_pareto() -> None:
    cat = json.loads(CATALOG_PATH.read_text(encoding="utf-8"))
    by_id = {e["id"]: e for e in cat["entries"]}

    fig, axes = plt.subplots(2, 2, figsize=(15.0, 10.6), dpi=240)
    fig.patch.set_facecolor("white")

    # Palette
    c_blue = "#1d4ed8"
    c_teal = "#0f766e"
    c_amber = "#d97706"
    c_red = "#dc2626"
    c_purple = "#7c3aed"
    c_slate = "#475569"
    c_emerald = "#059669"

    # ---- (a) Closed 3D Polyhedron Vertices V + R12 266-Bit Finite-Z 87v/104v & 196v Sub-200 Super-Dome ----
    ax = axes[0, 0]
    labels_a = [
        "Barish\n(2026)",
        "R2\nTet",
        "R3\nLens",
        "R10 Cert\nRegTet\n(d>=4)",
        "R12 Cert\nRegTet\n(d>=4)",
        "R10 Cert\nLens\n(d>=4)",
        "R8 Cert\nLens\n(d>=3)",
        "R12 Cert\nLens\n(d>=4)",
    ]
    vals_a = [
        276,
        by_id["r2_polyhedron_196v_388f"]["V"],
        by_id["r3_polyhedron_156v_308f_lens"]["V"],
        by_id["r10_polyhedron_112v_220f_regtet_zerodeg3_r10_finite_z_certified"]["V"],
        by_id["polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified"]["V"],
        by_id["r10_polyhedron_94v_184f_zerodeg3_r10_finite_z_certified"]["V"],
        by_id["r8_polyhedron_87v_170f_lens_r8_finite_z_certified"]["V"],
        by_id["polyhedron_87v_170f_zerodeg3_r12_finite_z_certified"]["V"],
    ]
    xs_a = np.arange(len(labels_a))
    colors_a = [c_slate, "#64748b", "#0ea5e9", "#0d9488", c_emerald, c_teal, "#6366f1", c_red]
    bars = ax.bar(xs_a, vals_a, width=0.58, color=colors_a, edgecolor="#0f172a", lw=0.8, zorder=3)
    ax.plot(xs_a, vals_a, color="#0f172a", lw=1.1, ls="--", alpha=0.45, zorder=2)
    for i, (b, v) in enumerate(zip(bars, vals_a)):
        is_best = i == len(vals_a) - 1
        is_r12 = i in (4, 7)
        is_cert = i in (3, 5, 6)
        ax.text(
            b.get_x() + b.get_width() / 2,
            v + 5.0,
            f"{v}v",
            ha="center",
            va="bottom",
            fontsize=8.4,
            fontweight="bold" if (is_r12 or is_cert) else "normal",
            color=c_red if is_best else (c_emerald if i == 4 else (c_teal if i in (3, 5) else ("#4338ca" if i == 6 else "#0f172a"))),
        )
    ax.axhline(100, color="#94a3b8", ls=":", lw=1.1, zorder=1)
    ax.annotate(
        "R12: 266-bit finite-Z certified!\n87v Lens (H/D=2.50e-10, 245× R8)\n& 104v RegTet (Z/D=4.90e-10, d≥4)",
        xy=(7.0, 108),
        xytext=(5.15, 200),
        fontsize=7.15,
        fontweight="bold",
        color="#991b1b",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.3", fc="#fef2f2", ec="#fca5a5", lw=0.9),
        arrowprops=dict(arrowstyle="->", color=c_red, lw=1.2, connectionstyle="arc3,rad=0.14"),
    )
    fz_tall = by_id["polyhedron_196v_ns7_r12_sub200_zm2360_certified"]
    fz_208 = by_id["polyhedron_208v_412f_r11_54v_nosplitter_zm08_certified"]
    or_364 = by_id["polyhedron_flagship2_93v_364v_sub165_certified"]
    ax.text(
        0.985,
        0.968,
        f"R12 Physical-3D Finite-Z Breakthroughs (216b iv, 1:1 STL):\n"
        f"• R12 196v Sub-200 Super-Dome (d≥4): Z/D = 1/{1.0/fz_tall['Z_max_over_D']:.2f} (0.236, 2.174× vol, 0 fans!)\n"
        f"• R11 220v Tactile (d≥4): δ_min = 2.80e-3° (101.5× R9!), κ = 10^6.185\n"
        f"• R11 208v 54v Zero-Splitter Tet (d≥4): Z/D = 1/{1.0/fz_208['Z_max_over_D']:.1f} (1.485× vol)",
        transform=ax.transAxes,
        fontsize=6.75,
        fontweight="bold",
        color="#065f46",
        ha="right",
        va="top",
        bbox=dict(boxstyle="round,pad=0.32", fc="#ecfdf5", ec="#6ee7b7", lw=0.95),
        zorder=6,
    )
    ax.set_xticks(xs_a)
    ax.set_xticklabels(labels_a, fontsize=7.0)
    ax.set_ylim(0, 398)
    ax.set_ylabel("Closed Polyhedron Vertices (V)", fontsize=9.5)
    ax.set_title("(a) Closed 3D Polyhedra (R12 266b 87v/104v!) & 196v Sub-200 Super-Dome", fontsize=9.4, fontweight="bold", pad=8)
    ax.grid(axis="y", linestyle=":", alpha=0.4, zorder=0)

    # ---- (b) Strictly Convex 3-Rim Cap Vertices V + R12 28v Sharpness & 51v NS7 Super-Dome ----
    ax = axes[0, 1]
    labels_b = [
        "Barish\n(2026)",
        "R2\nStacked",
        "R12 NS7\nDome (d≥4)",
        "R3\nCycle",
        "R9 NS8\n(d≥4)",
        "R4\nStacked",
        "R11/12 NS7\n(d≥4)",
    ]
    vals_b = [
        by_id["r0_barish_71v_3rim"]["V"],
        by_id["r2_cap_68v_3rim_stacked"]["V"],
        by_id["cap_51v_ns7_r12_sub200_zm2360_certified"]["V"],
        by_id["r3_cap_50v_3rim_stacked_cycle"]["V"],
        by_id["r9_cap_30v_3rim_zerodeg3"]["V"],
        by_id["cap_28v_3rim_stacked"]["V"],
        by_id["cap_28v_3rim_zerodeg3"]["V"],
    ]
    xs_b = np.arange(len(labels_b))
    colors_b = [c_slate, "#64748b", c_emerald, c_blue, c_teal, "#6366f1", c_red]
    bars_b = ax.bar(xs_b, vals_b, width=0.56, color=colors_b, edgecolor="#0f172a", lw=0.8, zorder=3)
    ax.plot(xs_b, vals_b, color="#0f172a", lw=1.15, ls="--", alpha=0.45, zorder=2)
    for i, (b, v) in enumerate(zip(bars_b, vals_b)):
        is_best = i == 6
        is_stk = i == 5
        is_dome = i == 2
        is_zd3 = i == 4
        ax.text(
            b.get_x() + b.get_width() / 2,
            v + 1.6,
            f"{v}v",
            ha="center",
            va="bottom",
            fontsize=8.7,
            fontweight="bold" if (is_best or is_stk or is_dome or is_zd3) else "normal",
            color=c_red if is_best else (c_emerald if is_dome else ("#4338ca" if is_stk else (c_teal if is_zd3 else "#0f172a"))),
        )
    abs22 = by_id["r1_abstract_22v_3rim"]["V"]
    ax.axhline(abs22, color=c_purple, ls="--", lw=1.4, zorder=4)
    ax.text(
        2.35,
        abs22 - 10.5,
        f"Abstract 3-rim cap benchmark: {abs22}v (no convex lift)",
        fontsize=7.9,
        color="#6b21a8",
        fontweight="bold",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="#c084fc", alpha=0.95, lw=0.8),
        zorder=5,
    )
    ax.annotate(
        "R12 SHARPNESS (3 Exact Theorems):\n2,530 6v acute + 800 7v obtuse + 43\ncontractions → 0 (<28v); 3+2+2+3×7 tight!",
        xy=(6, 35.5),
        xytext=(4.60, 77.5),
        fontsize=7.1,
        fontweight="bold",
        color="#991b1b",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.28", fc="#fef2f2", ec="#fca5a5", lw=0.95),
        arrowprops=dict(arrowstyle="->", color=c_red, lw=1.2, connectionstyle="arc3,rad=-0.16"),
    )
    ax.annotate(
        "R12: 51v NS7 Super-Dome!\n1st sub-200v (196v) macro Tet\nZ/D=0.236, Θ=41.0°, 0 fans",
        xy=(2.0, 60.5),
        xytext=(1.55, 81.5),
        fontsize=6.95,
        fontweight="bold",
        color="#065f46",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.24", fc="#ecfdf5", ec="#6ee7b7", lw=0.85),
        arrowprops=dict(arrowstyle="->", color=c_emerald, lw=1.05, connectionstyle="arc3,rad=0.10"),
    )
    ax.set_xticks(xs_b)
    ax.set_xticklabels(labels_b, fontsize=7.6)
    ax.set_ylim(0, 98)
    ax.set_ylabel("3-Rim Convex Cap Vertices (V)", fontsize=9.5)
    ax.set_title("(b) Strictly Convex 3-Rim Caps (R12 28v Sharpness & 51v NS7 Super-Dome)", fontsize=9.5, fontweight="bold", pad=8)
    ax.grid(axis="y", linestyle=":", alpha=0.4, zorder=0)

    # ---- (c) Strictly Convex Max Angle theta_max (Caps, Closed 3D, & Finite-Z) ----
    ax = axes[1, 0]
    labels_c = [
        "Barish\n71v",
        "R3 NS8\n57v (3r)",
        "R4 NS8\n57v (3r)",
        "R5 NS18\n123v (3r)",
        "R7 MWF31\n240v (51r)",
        "R8 MWF39\n300v (63r)",
        "R8 MWF63\n480v (99r)",
        "R9 SNSF-Q86\n531v (3r)",
    ]
    snsfq86 = by_id["polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg"]
    snsfq46 = by_id["polyhedron_1156v_2308f_regtet_snsfq46_k8d2_153deg"]
    vals_c = [
        by_id["r0_barish_71v_3rim"]["theta_max_deg"],
        by_id["r3_cap_57v_3rim_167deg_zerodeg3"]["theta_max_deg"],
        by_id["r4_cap_57v_3rim_165deg_zerodeg3"]["theta_max_deg"],
        by_id["cap_123v_3rim_158deg_zerodeg3"]["theta_max_deg"],
        by_id["r7_cap_240v_51rim_6xmwf31_k7d2_154deg"]["theta_max_deg"],
        by_id["cap_300v_63rim_6xmwf39_k9d3_153deg"]["theta_max_deg"],
        by_id["cap_480v_99rim_6xmwf63_k15d6_151deg"]["theta_max_deg"],
        snsfq86["theta_max_flat_deg"],
    ]
    xs_c = np.arange(len(labels_c))
    ax.plot(
        xs_c,
        vals_c,
        color=c_teal,
        lw=2.2,
        marker="o",
        markersize=6.6,
        markeredgecolor="white",
        markeredgewidth=0.9,
        zorder=4,
        label="Open convex caps (asymptotic)",
    )
    ax.scatter([6], [vals_c[6]], color=c_blue, s=78, zorder=5, edgecolors="white", lw=0.9)

    # Closed 3D theta_max milestones (asymptotic, diamond markers)
    closed_x = [1.0, 3.5, 5.5, 6.25, 7.0]
    closed_y = [
        by_id["r3_polyhedron_220v_436f_167deg_zerodeg3"]["theta_max_deg"],
        by_id["r7_polyhedron_484v_964f_regtet_158deg"]["theta_max_deg"],
        by_id["r8_polyhedron_868v_1732f_regtet_snsf34_154deg"]["theta_max_deg"],
        snsfq46["theta_max_deg"],
        snsfq86["theta_max_deg"],
    ]
    ax.plot(
        closed_x,
        closed_y,
        color="#4f46e5",
        lw=1.9,
        ls="--",
        marker="D",
        markersize=6.8,
        markeredgecolor="white",
        markeredgewidth=0.9,
        zorder=5,
        label="Closed 3D RegTet polyhedra (d>=4)",
    )
    ax.scatter([7.0], [closed_y[-1]], color=c_red, s=175, marker="*", edgecolors="#7f1d1d", lw=0.8, zorder=8)

    # R8 Finite-Z One Ring closed 3D milestone (emerald star)
    fz_or_x = 2.45
    fz_or_y = or_364["theta_max_deg"]
    ax.scatter(
        [fz_or_x],
        [fz_or_y],
        color=c_emerald,
        s=135,
        marker="*",
        edgecolors="#064e3b",
        lw=0.8,
        zorder=7,
        label="R8 Finite-Z One Ring 3D (1/51.7)",
    )

    offsets_c = [(6, 9), (-16, -15), (-18, -14), (-14, -15), (0, -14), (0, -14), (-6, -14), (0, 12)]
    for i, (x, y, (dx, dy)) in enumerate(zip(xs_c, vals_c, offsets_c)):
        if i in (6, 7):
            continue  # 151.95° and 151.85° are labeled cleanly in the R9 record callout box
        ax.annotate(
            f"{y:.2f}°",
            (x, y),
            xytext=(dx, dy),
            textcoords="offset points",
            ha="center",
            fontsize=7.6,
            fontweight="bold" if i == 6 else "normal",
            color=c_blue if i == 6 else "#0f172a",
        )

    ax.annotate(
        f"R8 Finite-Z One Ring:\n{fz_or_y:.2f}° (364v, Z/D=1/51.7)",
        xy=(fz_or_x, fz_or_y + 0.8),
        xytext=(2.35, 174.8),
        fontsize=7.4,
        fontweight="bold",
        color="#065f46",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.26", fc="#ecfdf5", ec="#6ee7b7", lw=0.9),
        arrowprops=dict(arrowstyle="->", color=c_emerald, lw=1.1, connectionstyle="arc3,rad=0.10"),
    )

    ax.annotate(
        f"R8 3D: {closed_y[2]:.2f}°\n(868v SNSF34)",
        xy=(closed_x[2], closed_y[2] + 0.7),
        xytext=(4.95, 166.5),
        fontsize=7.3,
        fontweight="bold",
        color="#3730a3",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.24", fc="#eef2ff", ec="#a5b4fc", lw=0.85),
        arrowprops=dict(arrowstyle="->", color="#4f46e5", lw=1.1, connectionstyle="arc3,rad=0.14"),
    )

    ax.annotate(
        f"R9 ALL-TIME 3D & CAP RECORD!\n{closed_y[-1]:.2f}° (2,116v SNSF-Q86)\nBeats even R8 99-rim cap (151.95°)!",
        xy=(7.0, closed_y[-1] - 0.8),
        xytext=(5.45, 141.6),
        fontsize=7.35,
        fontweight="bold",
        color="#991b1b",
        ha="center",
        bbox=dict(boxstyle="round,pad=0.26", fc="#fef2f2", ec="#fca5a5", lw=0.95),
        arrowprops=dict(arrowstyle="->", color=c_red, lw=1.25, connectionstyle="arc3,rad=0.18"),
    )

    # Reference lines
    ax.axhline(157.5, color=c_amber, ls=":", lw=1.35, zorder=2)
    ax.text(-0.48, 158.2, "R5 single-layer floor: 157.50°", fontsize=7.3, color="#b45309", fontweight="bold")

    ax.axhline(150.0, color=c_teal, ls="-.", lw=1.4, alpha=0.92, zorder=2)
    ax.text(-0.48, 146.0, "R8–R11 Sealed 150.00° barrier\n(Inside-Out A1–A2 + Swing-Door B1–B2)", fontsize=6.9, color="#0f766e", fontweight="bold", va="center")

    abs140 = by_id["abstract_cap_63v_9rim_140deg"]["theta_max_deg"]
    ax.axhline(abs140, color=c_purple, ls="--", lw=1.25, zorder=2)
    ax.text(
        -0.48,
        abs140 - 3.0,
        f"Abstract 63v: {abs140:.2f}° (Stokes-Amp ≥1,960×; single 3D Swing-Door 128.3°)",
        fontsize=6.9,
        color=c_purple,
        fontweight="bold",
    )

    ax.legend(loc="upper right", fontsize=7.2, frameon=True, framealpha=0.95)
    ax.set_xlim(-0.58, 7.62)
    ax.set_xticks(xs_c)
    ax.set_xticklabels(labels_c, fontsize=7.2)
    ax.set_ylim(135.5, 189.5)
    ax.set_ylabel("Max Triangle Angle theta_max (deg)", fontsize=9.5)
    ax.set_title("(c) Strict Convex Angle Floor (3D → 151.85°; R11 Seals 150° A1–A2 & B1–B2)", fontsize=9.5, fontweight="bold", pad=8)
    ax.grid(True, linestyle=":", alpha=0.4, zorder=0)

    # ---- (d) True-Scale Drawability log10(d_min / D) & R11 Physical-3D Records ----
    ax = axes[1, 1]
    labels_d = [
        "Barish\n71v (3r)",
        "R1 Clean\n63v (4r)",
        "R2 Stack\n68v (3r)",
        "R2 Draw\n67v (6r)",
        "R11 Tact\n57v (3r)",
        "R7 Equil\n57v (3r)",
        "R7 Ultra\n57v (6r)",
    ]
    vals_d = [
        by_id["r0_barish_71v_3rim"]["log10_d_min_over_D"],
        by_id["r1_cap_63v_4rim_clean"]["log10_d_min_over_D"],
        by_id["r2_cap_68v_3rim_stacked"]["log10_d_min_over_D"],
        by_id["r2_cap_67v_6rim_drawable"]["log10_d_min_over_D"],
        by_id["cap_57v_r11_ns8_tactile_zm09_certified"]["log10_d_min_over_D"],
        by_id["cap_57v_3rim_s8_equil_spread"]["log10_d_min_over_D"],
        by_id["cap_57v_6rim_s8_ultra_spread"]["log10_d_min_over_D"],
    ]
    xs_d = np.arange(len(labels_d))
    ax.plot(xs_d, vals_d, color=c_amber, lw=2.3, marker="s", markersize=7.5, markeredgecolor="white", markeredgewidth=1.0, zorder=4)
    ax.scatter([4], [vals_d[4]], color=c_emerald, s=110, marker="D", zorder=6, edgecolors="white", lw=1.0)
    ax.scatter([5], [vals_d[5]], color=c_blue, s=86, marker="s", zorder=5, edgecolors="white", lw=1.0)
    ax.scatter([6], [vals_d[6]], color=c_red, s=96, marker="s", zorder=6, edgecolors="white", lw=1.0)

    # Shade printable zero-zoom zone (>= -2.8)
    ax.axhspan(-2.8, 1.8, color="#dcfce7", alpha=0.55, zorder=1)
    ax.text(-0.38, -0.5, "1x printable zero-zoom zone (d_min / D > 1/600)", fontsize=8.0, color="#166534", fontweight="bold")

    offsets_d = [(22, -4), (-14, 10), (-12, 10), (-4, -16), (0, 11), (0, -16), (0, 11)]
    for i, (x, y, (dx, dy)) in enumerate(zip(xs_d, vals_d, offsets_d)):
        ax.annotate(
            f"{y:.2f}",
            (x, y),
            xytext=(dx, dy),
            textcoords="offset points",
            ha="center",
            fontsize=8.2,
            fontweight="bold" if i >= 4 else "normal",
            color=c_red if i == 6 else (c_blue if i == 5 else (c_emerald if i == 4 else "#0f172a")),
        )
    ax.set_xlim(-0.52, 6.52)

    ax.annotate(
        "R12 Super-Dome Record & Rim-Subtension Dichotomy:\n"
        "• R12 196v/388f Sub-200 Dome (51v NS7, d≥4, 0 fans):\n"
        "  Z/D = 0.2360 = 1/4.24, Vol = 2.174×, Θ_cap = 41.02°!\n"
        "• R12 Rim-Subtension Dichotomy: 3-rim 120° > 90° blocks\n"
        "  k≥4 cores (0/250); 5-rim PENT5 72° opens 17.61° window!\n"
        "• R11 Tactile & Low-κ (220v): δ_min=2.80e-3°, κ=10^6.185",
        xy=(4, vals_d[4] - 1.2),
        xytext=(0.75, -33.2),
        fontsize=6.85,
        fontweight="bold",
        color="#065f46",
        ha="left",
        bbox=dict(boxstyle="round,pad=0.35", fc="#ecfdf5", ec="#6ee7b7", lw=0.95),
        arrowprops=dict(arrowstyle="->", color=c_emerald, lw=1.2, connectionstyle="arc3,rad=-0.16"),
    )
    ax.set_xticks(xs_d)
    ax.set_xticklabels(labels_d, fontsize=7.9)
    ax.set_ylim(-39.5, 2.6)
    ax.set_ylabel("log10(d_min / D)   [higher = more drawable]", fontsize=9.5)
    ax.set_title("(d) True-Scale Spread (-34.82 → -1.78) & R12 196v Super-Dome (1/4.24)", fontsize=9.5, fontweight="bold", pad=8)
    ax.grid(True, linestyle=":", alpha=0.4, zorder=0)

    fig.suptitle(
        "Dürer Conjecture Counterexamples: Verified Record Progression (Rounds 0–12)",
        fontsize=13.5,
        fontweight="bold",
        y=0.985,
    )
    plt.tight_layout(rect=[0.0, 0.0, 1.0, 0.945], h_pad=2.3, w_pad=2.0)

    for ext in ("png", "svg"):
        out = FIG_DIR / f"progression_pareto.{ext}"
        fig.savefig(out, dpi=240 if ext == "png" else None)
    plt.close(fig)
    print(f"Rendered {FIG_DIR / 'progression_pareto.png'} and .svg")


def main() -> None:
    _setup_style()
    render_cap_28v()
    render_progression_pareto()


if __name__ == "__main__":
    main()
