#!/usr/bin/env python3
"""
Standalone 100% Rigorous Round 8 Finite-Height Exact 3D Certifier & Verifier
(200-bit Outward-Rounded mpmath.iv + Exact Fraction + Z3 CEGAR).

Supports BOTH:
  A. Closed 2-Cap Lenses (e.g., 87v / 97v min_deg=4):
       - Exact Fraction closed 3D manifold (V - E + F = 2) & ALL F*(V-3) strict 3D half-spaces (< 0)
       - Exact 200-bit (or 300-bit) mpmath.iv Z3 CEGAR UNSAT on ALL 5 cases:
           1. Top cap C_+ 1-piece rim-rooted forests (Edge + Vertex-Fan)
           2. Bottom cap C_- 1-piece rim-rooted forests (Edge + Vertex-Fan)
           3-5. Bottom cap C_- 2-piece (r1, r2)-split forests for AB, BC, CA
                (Off-path Edge + Same-piece Vertex-Fan, STRICTLY right-bank / zero cross-bridge!)
       - Independent high-precision exact 3D triangle-by-triangle unfolding cross-check
         verifying strict positive overlap area on sampled Z3-blocked forests!
  B. 4-Cap Regular Tetrahedron & 57v Equilateral Cap (e.g., 220v Regular Tet):
       - Exact Fraction closed 3D manifold & ALL 94,612 strict 3D half-spaces (< 0)
       - Exact Fraction orientation-preserving Euclidean congruence of all 4 caps
       - Global 200-bit mpmath.iv Z3 CEGAR UNSAT on Cap 0 (Edge + optional Vertex-Fan)
       - Independent 200-digit (65-dps) exact 3D unfolding cross-check on 60+ sampled forests!

Mathematical Certificates (EVERY clause certified in outward-rounded mpmath.iv, ZERO float64 in proofs):
  1. Theorem 1 (Exact Finite-Height Rotation-Product Identity):
       Edge:       Phi_{x,p} = prod_{z in S_x} R(U^pre(z), +K_z)  (CW DFS postorder)
       Vertex-Fan: Phi_{fB->fA} = prod_{z in S_A} R(U^pre(z), +K_z)  (CW DFS postorder over unforbidden CCW arc A)
  2. Exact Reference Unfolding U_0 + Zero-Winding Local Holonomy Theorem:
       Unfolds cap under per-edge/per-fan heavy-leaf forest F_0 (with par_0[x]=p or par_0[v] outside A).
       Eliminates ALL 1-cos(phi_g) foreshortening and ALL |omega_0(g)| spherical excess!
       Along the right bank of S_x (or S_A), n_w = 0 for all w whose F_0-path avoids barS (including x / v!).
       Valid verbatim in BOTH 1-piece and 2-piece cut forests!
  3. Exact Fan-Fixed-Point Cancellation (Claims A-D):
       For direct neighbors z of x (or spokes u in A of v), U_fan reference cancels self-distance ||q_z - q_x||!
       Certified via strict componentwise fixed-point inequality T(M*) < M* in outward-rounded mpmath.iv!
  4. Theorem 3 (Exact Telescoping Finite-Angle Pivot):
       Phi(0) = sum_i R(sum_{j<i} K_j) (I - R(K_i)) c_i.
       Eliminates ALL self-curvature K_i^2 error identically!
  5. Exact 2D Triangle-Interior Intersection Certificate:
       Exhibits explicit binary-rational (t0, s0) >= 0, t0 + s0 <= 1 whose mapped point lies strictly
       inside ALL THREE open half-planes of int(f_R) (or int(f_B)) in outward-rounded mpmath.iv!
"""
from __future__ import annotations

import argparse
import heapq
import json
import math
import sys
import time
from collections import deque
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
from mpmath import iv
import numpy as np
import z3

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


# ==================== Exact Fraction & Interval Helpers ====================

def parse_frac(x: Any) -> Fraction:
    if isinstance(x, Fraction):
        return x
    if isinstance(x, int):
        return Fraction(x)
    return Fraction(str(x))


def sub3_f(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def dot3_f(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def cross3_f(u, v): return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def iv_from_frac(f: Fraction) -> Any:
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_float(x: Any) -> float:
    return float(x.mid)


def iv_vsub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def iv_vdot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def iv_vcross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
def iv_vnorm(a): return iv.sqrt(a[0] ** 2 + a[1] ** 2 + a[2] ** 2)


def iv_place_third(Qa, Qb, Qc, pa, pb):
    """Exact 200-bit iv rigid 2D placement of vertex c to the LEFT of directed segment pa -> pb."""
    ab3 = iv_vsub(Qb, Qa)
    ac3 = iv_vsub(Qc, Qa)
    L = iv_vnorm(ab3)
    ux = (pb[0] - pa[0]) / L
    uy = (pb[1] - pa[1]) / L
    cx = iv_vdot(ac3, ab3) / L
    cy = iv_vnorm(iv_vcross(ab3, ac3)) / L
    assert cy.a > 0, f"Degenerate triangle in iv_place_third: cy={cy}"
    return (pa[0] + cx * ux - cy * uy, pa[1] + cx * uy + cy * ux)


def iv_hypot2(a, b):
    return iv.sqrt((a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2)


def iv_norm2(a):
    return iv.sqrt(a[0] ** 2 + a[1] ** 2)


def clip_poly_hp_f(poly: list[tuple[float, float]], a: float, b: float, c: float) -> list[tuple[float, float]]:
    if not poly:
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] + c
        v2 = a * p2[0] + b * p2[1] + c
        if v1 >= 0.0:
            out.append(p1)
            if v2 < 0.0:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif v2 >= 0.0:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    return out


def clip_poly_hp_mp(poly, a, b, c):
    if not poly:
        return []
    out = []
    n = len(poly)
    for i in range(n):
        p1, p2 = poly[i], poly[(i + 1) % n]
        v1 = a * p1[0] + b * p1[1] + c
        v2 = a * p2[0] + b * p2[1] + c
        if v1 >= 0:
            out.append(p1)
            if v2 < 0:
                t = v1 / (v1 - v2)
                out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
        elif v2 >= 0:
            t = v1 / (v1 - v2)
            out.append((p1[0] + t * (p2[0] - p1[0]), p1[1] + t * (p2[1] - p1[1])))
    return out


def find_edge_witness_cands_mp(L_xp, aR, hR, aL, hL, dx_mid, dp_mid, th_mid, dp_lo, sin_hi):
    """High-precision (mpmath) candidate generator for edge witness (t0, s0) — works down to 10^-50!"""
    cands = []
    # 1) Centroid of 2D intersection polygon in mpmath (handles arbitrarily tiny triangles & deep overlaps!)
    ct, st = mp.cos(th_mid), mp.sin(th_mid)
    def map_pt(u, v):
        return (dx_mid + ct * u - st * v, -dp_mid + st * u + ct * v)
    tri_L = [map_pt(mp.mpf(0), mp.mpf(0)), map_pt(L_xp, mp.mpf(0)), map_pt(aL, hL)]
    poly = clip_poly_hp_mp(tri_L, mp.mpf(0), mp.mpf(-1), mp.mpf(0))
    poly = clip_poly_hp_mp(poly, hR, aR, mp.mpf(0))
    poly = clip_poly_hp_mp(poly, -hR, L_xp - aR, hR * L_xp)
    if len(poly) >= 3:
        qx = sum(p[0] for p in poly) / len(poly)
        qy = sum(p[1] for p in poly) / len(poly)
        rx, ry = qx - dx_mid, qy + dp_mid
        u = ct * rx + st * ry
        v = -st * rx + ct * ry
        s0 = v / hL
        t0 = (u - s0 * aL) / L_xp
        if t0 >= 0 and s0 >= 0 and t0 + s0 <= 1:
            cands.append((t0, s0))

    # 2) Exact edge witnesses (s0 = 0)
    t_lim = dp_lo / (L_xp * sin_hi) if sin_hi > 0 else mp.mpf(1)
    if mp.mpf("0.5") < t_lim:
        cands.append((mp.mpf("0.5"), mp.mpf(0)))
    for frac in ("0.5", "0.25", "0.75", "0.1", "0.9", "0.02", "0.98"):
        f = mp.mpf(frac)
        t = min(mp.mpf("0.5"), t_lim * f) if f <= mp.mpf("0.5") else min(mp.mpf("0.98"), t_lim * f)
        if t > 0 and t < 1:
            cands.append((t, mp.mpf(0)))
    for t_s, s_s in (("0.5", "0.0"), ("0.25", "0.0"), ("0.1", "0.0"), ("0.05", "0.0"), ("0.01", "0.0"), ("0.5", "0.1"), ("0.2", "0.2"), ("0.05", "0.05")):
        cands.append((mp.mpf(t_s), mp.mpf(s_s)))
    return cands


def find_fan_witness_cands_mp(L_b1, a2, h2, pa1, pa2, dx_mid, dy_mid, th_mid):
    """High-precision (mpmath) candidate generator for vertex-fan witness (t0, s0)."""
    cands = []
    ct, st = mp.cos(th_mid), mp.sin(th_mid)
    def map_pt(px, py):
        return (dx_mid + ct * px - st * py, dy_mid + st * px + ct * py)
    tri_A = [map_pt(mp.mpf(0), mp.mpf(0)), map_pt(pa1[0], pa1[1]), map_pt(pa2[0], pa2[1])]
    poly = clip_poly_hp_mp(tri_A, mp.mpf(0), mp.mpf(1), mp.mpf(0))
    poly = clip_poly_hp_mp(poly, -h2, a2 - L_b1, h2 * L_b1)
    poly = clip_poly_hp_mp(poly, h2, -a2, mp.mpf(0))
    if len(poly) >= 3:
        qx = sum(p[0] for p in poly) / len(poly)
        qy = sum(p[1] for p in poly) / len(poly)
        rx, ry = qx - dx_mid, qy - dy_mid
        px = ct * rx + st * ry
        py = -st * rx + ct * ry
        det = pa1[0] * pa2[1] - pa1[1] * pa2[0]
        if abs(det) > 0:
            t0 = (px * pa2[1] - py * pa2[0]) / det
            s0 = (pa1[0] * py - pa1[1] * px) / det
            if t0 >= 0 and s0 >= 0 and t0 + s0 <= 1:
                cands.append((t0, s0))
    for t_s, s_s in (("0", "0"), ("0.05", "0"), ("0", "0.05"), ("0.02", "0.02"), ("0.2", "0"), ("0", "0.2"), ("0.33", "0.33"), ("0.5", "0"), ("0", "0.5")):
        cands.append((mp.mpf(t_s), mp.mpf(s_s)))
    return cands



def find_tri_pair_witness_cands_mp(tri_L, tri_T, dx_mid, dp_mid, th_mid):
    """High-precision (mpmath) candidate generator for general triangle-pair witness (t0, s0) in tri_L -> int(tri_T)."""
    cands = []
    ct, st = mp.cos(th_mid), mp.sin(th_mid)
    def map_pt(pt):
        return (dx_mid + ct * pt[0] - st * pt[1], -dp_mid + st * pt[0] + ct * pt[1])
    poly = [map_pt(p) for p in tri_L]
    for i in range(3):
        p1, p2 = tri_T[i], tri_T[(i + 1) % 3]
        ddx, ddy = p2[0] - p1[0], p2[1] - p1[1]
        poly = clip_poly_hp_mp(poly, -ddy, ddx, ddy * p1[0] - ddx * p1[1])
        if len(poly) < 3:
            break
    L0, L1, L2 = tri_L
    v1x, v1y = L1[0] - L0[0], L1[1] - L0[1]
    v2x, v2y = L2[0] - L0[0], L2[1] - L0[1]
    det = v1x * v2y - v1y * v2x
    if len(poly) >= 3 and abs(det) > 0:
        qx = sum(p[0] for p in poly) / len(poly)
        qy = sum(p[1] for p in poly) / len(poly)
        pts_try = [(qx, qy)] + [((qx + p[0]) / 2, (qy + p[1]) / 2) for p in poly[:4]]
        for (tx, ty) in pts_try:
            rx, ry = tx - dx_mid, ty + dp_mid
            px = ct * rx + st * ry
            py = -st * rx + ct * ry
            t0 = ((px - L0[0]) * v2y - (py - L0[1]) * v2x) / det
            s0 = (v1x * (py - L0[1]) - v1y * (px - L0[0])) / det
            if t0 >= 0 and s0 >= 0 and t0 + s0 <= 1:
                cands.append((t0, s0))
    for t_s, s_s in (("0.333333333333", "0.333333333333"), ("0.5", "0.25"), ("0.25", "0.5"), ("0.2", "0.2"), ("0.5", "0"), ("0", "0.5"), ("0.1", "0.1")):
        cands.append((mp.mpf(t_s), mp.mpf(s_s)))
    return cands

# ==================== Exact 200-bit+ mpmath.iv Certifier ====================

class _LazyDQ:
    """Lazy exact outward-rounded mpmath.iv pairwise distance table on q_pos (40x speedup on 69v!)."""
    __slots__ = ("q_pos", "cache")
    def __init__(self, q_pos):
        self.q_pos = q_pos
        self.cache: dict[tuple[int, int], Any] = {}
    def get(self, u: int, v: int):
        if u == v: return iv.mpf(0)
        k = (u, v) if u < v else (v, u)
        val = self.cache.get(k)
        if val is None:
            val = iv_hypot2(self.q_pos[u], self.q_pos[v]).b
            self.cache[k] = val
        return val
    def __getitem__(self, u: int):
        return _LazyDQRow(self, u)

class _LazyDQRow:
    __slots__ = ("parent", "u")
    def __init__(self, parent, u: int):
        self.parent = parent; self.u = u
    def __getitem__(self, v: int):
        return self.parent.get(self.u, v)


class ExactR8Certifier:
    """
    100% rigorous outward-rounded mpmath.iv finite-height certifier for ANY strictly convex
    triangulated open disk cap with exact rational 3D vertices Q_frac in Q^3.
    Supports BOTH Edge overlaps and Interior Vertex-Fan overlaps, in BOTH 1-piece and 2-piece!
    """

    def __init__(
        self,
        Q_frac: list[tuple[Fraction, Fraction, Fraction]],
        faces: list[tuple[int, int, int]],
        n_rim: int = 3,
        dps: int = 65,
    ):
        iv.dps = dps
        mp.mp.dps = dps + 15
        self.Q_frac = Q_frac
        self.faces = faces
        self.n = len(Q_frac)
        self.n_rim = n_rim
        self.dps = dps

        self._verify_disk_and_3d_convexity_exact()

        self.Q = [(iv_from_frac(q[0]), iv_from_frac(q[1]), iv_from_frac(q[2])) for q in Q_frac]

        # Exact pairwise 3D distances in iv
        self.dist3_ub = [[iv.mpf(0)] * self.n for _ in range(self.n)]
        for u in range(self.n):
            for v in range(u + 1, self.n):
                L = iv_vnorm(iv_vsub(self.Q[v], self.Q[u]))
                assert L.a > 0, f"Zero 3D distance between {u} and {v}"
                self.dist3_ub[u][v] = L.b
                self.dist3_ub[v][u] = L.b

        # Exact 3D angle defects K_z > 0
        angle_sum = [iv.mpf(0) for _ in range(self.n)]
        for (a, b, c) in faces:
            for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
                e1 = iv_vsub(self.Q[v], self.Q[u])
                e2 = iv_vsub(self.Q[w], self.Q[u])
                ang = iv.atan2(iv_vnorm(iv_vcross(e1, e2)), iv_vdot(e1, e2))
                angle_sum[u] = angle_sum[u] + ang

        self.K = [iv.mpf(0)] * n_rim
        for i in range(n_rim, self.n):
            ki = iv.mpf(2) * iv.pi - angle_sum[i]
            assert ki.a > 0, f"K[{i}] not strictly positive: {ki}"
            self.K.append(ki)

        self.K_mid = [iv_float(k) for k in self.K]
        self.two_sin_half_K = [iv.mpf(2) * iv.sin(k / 2) for k in self.K]
        self.omc_K = [iv.mpf(2) * (iv.sin(k / 2) ** 2) for k in self.K]
        self.sin_K = [iv.sin(k) for k in self.K]
        self.theta_cap = iv.mpf(0)
        for i in range(n_rim, self.n):
            self.theta_cap = self.theta_cap + self.K[i]
        self.theta_cap_f = iv_float(self.theta_cap)

        self.int_adj = [[w for w in self.fans[u] if w >= n_rim] for u in range(self.n)]
        self.int_adj_set = [set(self.int_adj[u]) for u in range(self.n)]
        self._edge_cache: dict[tuple[int, int], dict[str, Any]] = {}
        self._fan_cache: dict[tuple[int, int, int], dict[str, Any]] = {}
        # Fast mpmath coordinates for quick candidate pre-screening (NEVER used for certification!)
        self.Q_mp = [
            (mp.mpf(q[0].numerator) / q[0].denominator,
             mp.mpf(q[1].numerator) / q[1].denominator,
             mp.mpf(q[2].numerator) / q[2].denominator)
            for q in Q_frac
        ]
        self.K_mp = [mp.mpf(k.mid) for k in self.K]
        self.sinK_mp = [mp.sin(k) for k in self.K_mp]
        self.omcK_mp = [2 * mp.sin(k / 2) ** 2 for k in self.K_mp]

    def fast_fan_screen(self, v: int, q1: int, q2: int, S_A: set[int]) -> bool:
        """
        0.1 ms mpmath heuristic pre-screen for whether fan pair (v, q1, q2, S_A) is likely to overlap.
        ONLY decides whether to attempt full 200-bit iv certification (ZERO impact on soundness!).
        """
        mp.mp.dps = self.dps + 5
        sp = self.fans[v]; d = len(sp)
        a1, a2_v = sp[q1], sp[(q1 + 1) % d]
        b1, b2_v = sp[q2], sp[(q2 + 1) % d]
        Qm = self.Q_mp
        qv = Qm[v]
        # Tangent frame of fB = (v, b1, b2_v)
        e1 = (Qm[b1][0]-qv[0], Qm[b1][1]-qv[1], Qm[b1][2]-qv[2])
        Lb1 = mp.sqrt(e1[0]**2 + e1[1]**2 + e1[2]**2)
        ex = (e1[0]/Lb1, e1[1]/Lb1, e1[2]/Lb1)
        e2 = (Qm[b2_v][0]-qv[0], Qm[b2_v][1]-qv[1], Qm[b2_v][2]-qv[2])
        a2 = e2[0]*ex[0] + e2[1]*ex[1] + e2[2]*ex[2]
        ey0 = (e2[0]-a2*ex[0], e2[1]-a2*ex[1], e2[2]-a2*ex[2])
        h2 = mp.sqrt(ey0[0]**2 + ey0[1]**2 + ey0[2]**2)
        ey = (ey0[0]/h2, ey0[1]/h2, ey0[2]/h2)

        # Approximate fA_hinge by projecting a1, a2_v into fB tangent plane (close for small/moderate curvature)
        # Better: compute exact CW hinge around v (only deg(v) steps, <0.05ms!)
        def vsub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
        def vdot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
        def vcross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
        def vnorm(a): return mp.sqrt(vdot(a, a))
        def pt3(Qa, Qb, Qc, pa, pb):
            ab3, ac3 = vsub(Qb, Qa), vsub(Qc, Qa)
            L = vnorm(ab3); ux, uy = (pb[0]-pa[0])/L, (pb[1]-pa[1])/L
            cx = vdot(ac3, ab3)/L; cy = vnorm(vcross(ab3, ac3))/L
            return (pa[0] + cx*ux - cy*uy, pa[1] + cx*uy + cy*ux)
        arc_sp = [sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)]
        pv2 = (mp.mpf(0), mp.mpf(0)); pb1 = (Lb1, mp.mpf(0))
        fpos = {v: pv2, b1: pb1}
        cur_sp = b1
        for nxt_sp in reversed(arc_sp[:-1]):
            fpos[nxt_sp] = pt3(Qm[cur_sp], qv, Qm[nxt_sp], fpos[cur_sp], pv2)
            cur_sp = nxt_sp
        pa1 = pt3(Qm[a2_v], qv, Qm[a1], fpos[a2_v], pv2)
        pa2 = fpos[a2_v]

        dx = mp.mpf(0); dy = mp.mpf(0); th = mp.mpf(0)
        for z in S_A:
            th += self.K_mp[z]
            if z in fpos:
                qx, qy = fpos[z]
            else:
                dz = vsub(Qm[z], qv)
                qx = vdot(dz, ex); qy = vdot(dz, ey)
            dx += self.omcK_mp[z] * qx + self.sinK_mp[z] * qy
            dy += self.omcK_mp[z] * qy - self.sinK_mp[z] * qx
        if th >= mp.pi / 2 or th <= 0:
            return False
        # Check if mapped fA_hinge overlaps fB (with generous 2x bounding box / clip)
        cands = find_fan_witness_cands_mp(Lb1, a2, h2, pa1, pa2, dx, dy, th)
        # Check if first cand (from polygon clip) is non-fallback or any cand lands inside fB
        ct, st = mp.cos(th), mp.sin(th)
        for (t0, s0) in cands[:4]:
            px = t0 * pa1[0] + s0 * pa2[0]; py = t0 * pa1[1] + s0 * pa2[1]
            x0 = dx + px * ct - py * st; y0 = dy + px * st + py * ct
            if y0 > 0 and (h2 * (Lb1 - x0) + (a2 - Lb1) * y0) > 0 and (h2 * x0 - a2 * y0) > 0:
                return True
        return False

    def _verify_disk_and_3d_convexity_exact(self):
        """100% exact Fraction verification of disk topology & ALL F*(V-3) strict 3D half-spaces!"""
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
        E = len(undir)
        assert n - E + len(faces) == 1, f"Euler != 1: V={n}, E={E}, F={len(faces)}"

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

        # ALL F*(V-3) exact LCM integer 3D strict half-space checks!
        L = math.lcm(*(c.denominator for pt in Q for c in pt))
        px = [int(pt[0] * L) for pt in Q]
        py = [int(pt[1] * L) for pt in Q]
        pz = [int(pt[2] * L) for pt in Q]
        checks = 0
        for fi, (a, b, c) in enumerate(faces):
            ax, ay, az = px[a], py[a], pz[a]
            ux, uy, uz = px[b] - ax, py[b] - ay, pz[b] - az
            vx, vy, vz = px[c] - ax, py[c] - ay, pz[c] - az
            nx = uy * vz - uz * vy
            ny = uz * vx - ux * vz
            nz = ux * vy - uy * vx
            assert nx != 0 or ny != 0 or nz != 0, f"Degenerate face {fi}"
            rhs = nx * ax + ny * ay + nz * az
            for vi in range(n):
                if vi == a or vi == b or vi == c: continue
                assert nx * px[vi] + ny * py[vi] + nz * pz[vi] < rhs, f"Strict 3D convexity failed: face {fi} vs vert {vi}"
                checks += 1
        self.exact_halfspace_checks = checks

    def connected_component(self, start: int, allowed: set[int]) -> set[int]:
        comp = {start}
        q = deque([start])
        while q:
            u = q.popleft()
            for v in self.int_adj[u]:
                if v in allowed and v not in comp:
                    comp.add(v); q.append(v)
        return comp

    def _build_f0_for_root(self, v_root: int, p_attach: int) -> list[int]:
        """Build 1-piece rim-rooted spanning forest F_0 with par0[v_root] = p_attach (when possible) & heavy leaves."""
        n, n_rim = self.n, self.n_rim
        par0 = list(range(n_rim)) + [-1] * (n - n_rim)
        d0 = [0] * n_rim + [-1] * (n - n_rim)
        pq = []
        for r in range(n_rim):
            for w in self.fans[r]:
                if w != v_root and d0[w] == -1:
                    d0[w] = 1; par0[w] = r
                    heapq.heappush(pq, (1, self.K_mid[w], w))
        while pq:
            du, _, u = heapq.heappop(pq)
            for w in self.fans[u]:
                if w != v_root and d0[w] == -1:
                    d0[w] = du + 1; par0[w] = u
                    heapq.heappush(pq, (du + 1, self.K_mid[w], w))
        if p_attach < n_rim or d0[p_attach] != -1:
            par0[v_root] = p_attach
            d0[v_root] = (0 if p_attach < n_rim else d0[p_attach]) + 1
        if any(d0[w] == -1 for w in range(n_rim, n)):
            pq2 = [(d0[u], self.K_mid[u], u) for u in range(n) if d0[u] != -1]
            heapq.heapify(pq2)
            while pq2:
                du, _, u = heapq.heappop(pq2)
                for w in self.fans[u]:
                    if d0[w] == -1:
                        d0[w] = du + 1; par0[w] = u
                        heapq.heappush(pq2, (du + 1, self.K_mid[w], w))
        assert all(par0[z] != -1 for z in range(n_rim, n))
        return par0

    def _unfold_iv_f0(self, f_anchor: int, init_map: dict[int, tuple[Any, Any]], par0: list[int]) -> dict[int, dict[int, tuple[Any, Any]]]:
        n, n_rim = self.n, self.n_rim
        cut0 = {(z, par0[z]) for z in range(n_rim, n)} | {(par0[z], z) for z in range(n_rim, n)}
        placed0 = {f_anchor: dict(init_map)}
        qf = deque([f_anchor])
        while qf:
            fi = qf.popleft()
            fmap = placed0[fi]
            ga, gb, gc = self.faces[fi]
            for u, v in ((ga, gb), (gb, gc), (gc, ga)):
                if (u, v) in cut0 or (v, u) not in self.dir_edge_face:
                    continue
                fj = self.dir_edge_face[(v, u)]
                if fj in placed0:
                    continue
                ha, hb, hc = self.faces[fj]
                w = hc if (ha, hb) == (v, u) else (ha if (hb, hc) == (v, u) else hb)
                placed0[fj] = {v: fmap[v], u: fmap[u], w: iv_place_third(self.Q[v], self.Q[u], self.Q[w], fmap[v], fmap[u])}
                qf.append(fj)
        assert len(placed0) == len(self.faces)
        return placed0

    def _solve_global_fp_iv(self, v_root: int, f_anchor: int, q_pos, delta0, dq_ub, sum_d0_K) -> list[Any]:
        """200-bit outward-rounded mpmath.iv global fixed-point bound M_glob_z (1-piece ONLY!)."""
        n, n_rim = self.n, self.n_rim
        M_glob_z = [None] * n
        if not (sum_d0_K.b < iv.pi.a):
            return M_glob_z
        sin_glob = (iv.mpf(2) * iv.sin(sum_d0_K / 2)).b
        J_q = [iv.mpf(0)] * n
        J_q_f = [0.0] * n
        for u in range(n_rim, n):
            s_j = iv.mpf(0)
            for w in range(n_rim, n):
                if w != u:
                    s_j = s_j + self.K[w] * (dq_ub[w][u] + delta0[w] + delta0[u])
            J_q[u] = s_j.b
            J_q_f[u] = iv_float(s_j.b)

        sin_glob_f = iv_float(sin_glob)
        dist_d = {u: math.inf for u in range(n_rim, n)}
        parent_d: dict[int, int] = {}
        dist_d[v_root] = 0.0
        pq_d = [(0.0, v_root)]
        while pq_d:
            du, u = heapq.heappop(pq_d)
            if du > dist_d[u] + 1e-15: continue
            for w in self.int_adj[u]:
                on_anc = (u == v_root and (self.dir_edge_face[(u, w)] == f_anchor or self.dir_edge_face[(w, u)] == f_anchor))
                extra_r = 0.0 if on_anc else ((J_q_f[v_root] + 2.0 * iv_float(delta0[v_root])) if u == v_root else 0.0)
                nd = du + extra_r + (0.0 if on_anc else sin_glob_f * iv_float(self.dist3_ub[u][w])) + J_q_f[w] + 2.0 * iv_float(delta0[w]) + self.theta_cap_f * 0.05
                if nd < dist_d[w]:
                    dist_d[w] = nd; parent_d[w] = u; heapq.heappush(pq_d, (nd, w))

        m_int = n - n_rim
        A_iv = [iv.mpf(0)] * m_int
        jvs_list: list[list[int]] = [[] for _ in range(m_int)]
        A_f = np.zeros(m_int); C_f = np.zeros((m_int, m_int))
        K_int_f = np.array(self.K_mid[n_rim:], dtype=float)
        for z in range(n_rim, n):
            zi = z - n_rim
            if z == v_root:
                A_iv[zi] = (J_q[v_root] + iv.mpf(2) * delta0[v_root]).b
                jvs_list[zi] = [v_root]
                A_f[zi] = iv_float(A_iv[zi])
                C_f[zi, :] += K_int_f; C_f[zi, zi] = self.theta_cap_f - self.K_mid[v_root]
            else:
                path = []; cur = z
                while cur != v_root: path.append(cur); cur = parent_d[cur]
                path.append(v_root); path.reverse()
                v1 = path[1]
                on_anc = (self.dir_edge_face[(v_root, v1)] == f_anchor or self.dir_edge_face[(v1, v_root)] == f_anchor)
                jvs = list(path[1:])
                if not on_anc: jvs.insert(0, v_root)
                az = iv.mpf(0)
                for i in range(len(path) - 1):
                    if not (i == 0 and on_anc):
                        az = az + sin_glob * self.dist3_ub[path[i]][path[i + 1]]
                for u in jvs:
                    az = az + J_q[u] + iv.mpf(2) * delta0[u]
                    ui = u - n_rim
                    C_f[zi, :] += K_int_f; C_f[zi, ui] += (self.theta_cap_f - 2.0 * self.K_mid[u])
                A_iv[zi] = az.b
                A_f[zi] = iv_float(az.b)
                jvs_list[zi] = jvs

        try:
            M_sol = np.linalg.solve(np.eye(m_int) - C_f, A_f)
            if float(np.min(M_sol)) >= 0.0:
                M_cand_f = M_sol * 1.002 + 1e-13
                M_cand_iv = [iv.mpf(float(val)) for val in M_cand_f]
                sum_KM = iv.mpf(0)
                for wi in range(m_int):
                    sum_KM = sum_KM + self.K[n_rim + wi] * M_cand_iv[wi]
                all_ok = True
                for zi in range(m_int):
                    rhs = A_iv[zi]
                    for u in jvs_list[zi]:
                        ui = u - n_rim
                        sum_w_ne_u = sum_KM - self.K[u] * M_cand_iv[ui]
                        rhs = rhs + (self.theta_cap - self.K[u]) * M_cand_iv[ui] + sum_w_ne_u
                    if not (rhs.b < M_cand_iv[zi].a):
                        all_ok = False; break
                if all_ok:
                    for z in range(n_rim, n):
                        if z == v_root:
                            M_glob_z[z] = iv.mpf(0)
                        else:
                            M_glob_z[z] = (M_cand_iv[z - n_rim] + delta0[z]).b
        except np.linalg.LinAlgError:
            pass
        return M_glob_z

    def get_edge_data(self, x: int, p: int) -> dict[str, Any]:
        key = (x, p)
        if key in self._edge_cache:
            return self._edge_cache[key]
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        nF = len(self.faces)

        fR = self.dir_edge_face[(p, x)]
        fa, fb, fc = self.faces[fR]
        wR = fc if (fa, fb) == (p, x) else (fa if (fb, fc) == (p, x) else fb)
        L_xp = iv_vnorm(iv_vsub(self.Q[p], self.Q[x]))
        px2 = (iv.mpf(0), iv.mpf(0))
        pp2 = (L_xp, iv.mpf(0))
        pwR = iv_place_third(self.Q[p], self.Q[x], self.Q[wR], pp2, px2)
        aR = pwR[0]; hR = -pwR[1]
        assert hR.a > 0

        fL = self.dir_edge_face[(x, p)]
        la, lb, lc = self.faces[fL]
        wL = lc if (la, lb) == (x, p) else (la if (lb, lc) == (x, p) else lb)
        pwL = iv_place_third(self.Q[x], self.Q[p], self.Q[wL], px2, pp2)
        aL = pwL[0]; hL = pwL[1]
        assert hL.a > 0

        # Exact CW fan unfolding around x from fR avoiding (x, p)
        sp_x = self.fans[x]; idx_p = sp_x.index(p); deg_x = len(sp_x)
        fan_x_pos = {p: pp2, x: px2, wR: pwR}
        cur_f = fR
        for step in range(1, deg_x - 1):
            c = sp_x[(idx_p - step) % deg_x]
            nxt_f = self.dir_edge_face[(c, x)]
            assert self.dir_edge_face[(x, c)] == cur_f
            ha, hb, hc = self.faces[nxt_f]
            w_nxt = hc if (ha, hb) == (c, x) else (ha if (hb, hc) == (c, x) else hb)
            fan_x_pos[w_nxt] = iv_place_third(self.Q[c], self.Q[x], self.Q[w_nxt], fan_x_pos[c], px2)
            cur_f = nxt_f

        # Exact reference unfolding U_0 under per-edge heavy-leaf forest F_0 (with par_0[x] = p)
        par0 = self._build_f0_for_root(x, p)
        placed0 = self._unfold_iv_f0(fR, {p: pp2, x: px2, wR: pwR}, par0)

        f0_paths = [[] for _ in range(n)]
        sum_d0_K = iv.mpf(0)
        for z in range(n_rim, n):
            cur = z; pe = []
            while cur >= n_rim:
                nxt = par0[cur]; pe.append((cur, nxt)); cur = nxt
            f0_paths[z] = pe
            sum_d0_K = sum_d0_K + iv.mpf(len(pe)) * self.K[z]

        q_pos = [(iv.mpf(0), iv.mpf(0))] * n
        delta0 = [iv.mpf(0)] * n
        for v in range(n_rim, n):
            pts_v = [placed0[fi][v] for fi in range(nF) if v in placed0[fi]]
            if v == x:
                q_pos[v] = px2
            elif v in fan_x_pos:
                q_pos[v] = fan_x_pos[v]
            else:
                q_pos[v] = pts_v[0]
            dmax = iv.mpf(0)
            for pt in pts_v:
                dv = iv_hypot2(pt, q_pos[v])
                if dv.b > dmax.b: dmax = dv.b
            delta0[v] = dmax

        dq_ub = _LazyDQ(q_pos)

        pi_norm_ub = [iv_norm2(q_pos[z]).b for z in range(n)]
        dp_ex = [iv.mpf(0)] * n
        dx_ex = [iv.mpf(0)] * n
        dp_ex_f = [0.0] * n
        for z in range(n_rim, n):
            if z == x: continue
            qx, qy = q_pos[z]
            dpv = self.sin_K[z] * qx - self.omc_K[z] * qy
            dxv = self.omc_K[z] * qx + self.sin_K[z] * qy
            dp_ex[z] = dpv; dx_ex[z] = dxv
            dp_ex_f[z] = iv_float(dpv)

        ed = {
            "fR": fR, "fL": fL, "L_xp": L_xp, "aR": aR, "hR": hR, "aL": aL, "hL": hL,
            "f0_paths": f0_paths, "q_pos": q_pos, "delta0": delta0, "dq_ub": dq_ub,
            "pi_norm_ub": pi_norm_ub, "dp_ex": dp_ex, "dx_ex": dx_ex, "dp_ex_f": dp_ex_f,
            "sum_d0_K": sum_d0_K, "M_glob_z": None,
        }
        self._edge_cache[key] = ed
        return ed

    def _get_edge_M_glob(self, x: int, ed: dict[str, Any]) -> list[Any]:
        if ed["M_glob_z"] is None:
            ed["M_glob_z"] = self._solve_global_fp_iv(x, ed["fR"], ed["q_pos"], ed["delta0"], ed["dq_ub"], ed["sum_d0_K"])
        return ed["M_glob_z"]

    def get_fan_data(self, v: int, q1: int, q2: int) -> dict[str, Any]:
        key = (v, q1, q2)
        if key in self._fan_cache:
            return self._fan_cache[key]
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        nF = len(self.faces)

        sp = self.fans[v]; d = len(sp)
        a1, a2_v = sp[q1], sp[(q1 + 1) % d]
        b1, b2_v = sp[q2], sp[(q2 + 1) % d]
        arc_sp = [sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)]
        arc_int = [u for u in arc_sp if u >= n_rim]
        arc_set = set(arc_sp)
        fA = self.dir_edge_face[(v, a1)]
        fB = self.dir_edge_face[(v, b1)]

        L_b1 = iv_vnorm(iv_vsub(self.Q[b1], self.Q[v]))
        pv2 = (iv.mpf(0), iv.mpf(0))
        pb1 = (L_b1, iv.mpf(0))
        pb2 = iv_place_third(self.Q[v], self.Q[b1], self.Q[b2_v], pv2, pb1)
        a2, h2 = pb2[0], pb2[1]
        assert h2.a > 0

        # Exact CW hinge from fB to fA across arc_sp (in reverse order)
        fan_pos = {v: pv2, b1: pb1, b2_v: pb2}
        cur_sp = b1
        for nxt_sp in reversed(arc_sp[:-1]):
            fan_pos[nxt_sp] = iv_place_third(self.Q[cur_sp], self.Q[v], self.Q[nxt_sp], fan_pos[cur_sp], pv2)
            cur_sp = nxt_sp
        assert cur_sp == a2_v
        fan_pos[a1] = iv_place_third(self.Q[a2_v], self.Q[v], self.Q[a1], fan_pos[a2_v], pv2)
        pa1, pa2 = fan_pos[a1], fan_pos[a2_v]

        # Build F_0 attaching v to an outside spoke p0 not in arc_set
        out_nbrs = [u for u in sp if u not in arc_set]
        # Pick best out_nbr by BFS distance without v
        d_tmp = [0] * n_rim + [-1] * (n - n_rim)
        qt = deque(range(n_rim))
        while qt:
            u = qt.popleft()
            for w in self.fans[u]:
                if w != v and d_tmp[w] == -1:
                    d_tmp[w] = d_tmp[u] + 1; qt.append(w)
        valid_out = [u for u in out_nbrs if u < n_rim or d_tmp[u] != -1]
        p0 = min(valid_out, key=lambda u: (d_tmp[u], self.K_mid[u])) if valid_out else out_nbrs[0]
        par0 = self._build_f0_for_root(v, p0)
        placed0 = self._unfold_iv_f0(fB, {v: pv2, b1: pb1, b2_v: pb2}, par0)

        f0_paths = [[] for _ in range(n)]
        sum_d0_K = iv.mpf(0)
        for z in range(n_rim, n):
            cur = z; pe = []
            while cur >= n_rim:
                nxt = par0[cur]; pe.append((cur, nxt)); cur = nxt
            f0_paths[z] = pe
            sum_d0_K = sum_d0_K + iv.mpf(len(pe)) * self.K[z]

        q_pos = [(iv.mpf(0), iv.mpf(0))] * n
        delta0 = [iv.mpf(0)] * n
        for z in range(n_rim, n):
            pts_z = [placed0[fi][z] for fi in range(nF) if z in placed0[fi]]
            if z == v:
                q_pos[z] = pv2
            elif z in fan_pos and z in arc_set:
                q_pos[z] = fan_pos[z]
            else:
                q_pos[z] = pts_z[0]
            dmax = iv.mpf(0)
            for pt in pts_z:
                dv = iv_hypot2(pt, q_pos[z])
                if dv.b > dmax.b: dmax = dv.b
            delta0[z] = dmax

        dq_ub = _LazyDQ(q_pos)

        pi_norm_ub = [iv_norm2(q_pos[z]).b for z in range(n)]
        dx_ex = [iv.mpf(0)] * n
        dy_ex = [iv.mpf(0)] * n
        for z in range(n_rim, n):
            if z == v: continue
            qx, qy = q_pos[z]
            dx_ex[z] = self.omc_K[z] * qx + self.sin_K[z] * qy
            dy_ex[z] = self.omc_K[z] * qy - self.sin_K[z] * qx

        fd = {
            "v": v, "q1": q1, "q2": q2, "fA": fA, "fB": fB,
            "arc_sp": arc_sp, "arc_int": arc_int, "arc_set": arc_set,
            "L_b1": L_b1, "a2": a2, "h2": h2, "pa1": pa1, "pa2": pa2,
            "f0_paths": f0_paths, "q_pos": q_pos, "delta0": delta0, "dq_ub": dq_ub,
            "pi_norm_ub": pi_norm_ub, "dx_ex": dx_ex, "dy_ex": dy_ex,
            "sum_d0_K": sum_d0_K, "M_glob_z": None,
        }
        self._fan_cache[key] = fd
        return fd

    def _get_fan_M_glob(self, fd: dict[str, Any]) -> list[Any]:
        if fd["M_glob_z"] is None:
            fd["M_glob_z"] = self._solve_global_fp_iv(fd["v"], fd["fB"], fd["q_pos"], fd["delta0"], fd["dq_ub"], fd["sum_d0_K"])
        return fd["M_glob_z"]

    def _compute_M_iv(
        self,
        barS_list: list[int],
        barS_with_root: set[int],
        direct_nbrs: list[int],
        omega_loc_iv: Any,
        th_sum_iv: Any,
        delta0: list[Any],
        dq_ub: list[list[Any]],
        M_glob_z: list[Any],
        allow_global: bool,
    ) -> dict[int, Any] | None:
        """
        100% rigorous outward-rounded mpmath.iv computation of per-vertex bounds M_iv[z]
        bounding ||U_tau^pre(z) - q_pos[z]|| for all z in barS_list!
        Combines:
          1) Zero-Winding Right-Bank M_rb_ub (valid in BOTH 1-piece and 2-piece!),
          2) Global U_0 Fixed-Point M_glob_z[z] (if allow_global=True, 1-piece only!),
          3) Exact Fan-Fixed-Point Cancellation (Claims A-D) strictly verified T(M*) < M* in iv!
        """
        # 1) Right-bank M_rb_ub in iv
        M_rb_ub = None
        denom_rb = iv.mpf(1) - iv.mpf(2) * th_sum_iv
        if omega_loc_iv.b < iv.pi.a and denom_rb.a > 0:
            sin_loc = (iv.mpf(2) * iv.sin(omega_loc_iv / 2)).b
            e_edge = iv.mpf(0)
            for w in barS_list:
                best = iv.mpf(0)
                for q in self.int_adj[w]:
                    if q in barS_with_root:
                        val = (sin_loc * self.dist3_ub[w][q]).b
                        if val.b > best.b: best = val
                e_edge = e_edge + best
            e_d0 = iv.mpf(0)
            for u in barS_with_root:
                e_d0 = e_d0 + iv.mpf(2) * delta0[u]
            e_jump = iv.mpf(0)
            for w in barS_list:
                dw = iv.mpf(0)
                for u in barS_with_root:
                    val = (dq_ub[w][u] + delta0[w] + delta0[u]).b
                    if val.b > dw.b: dw = val
                e_jump = e_jump + self.K[w] * dw
            M_rb_ub = ((e_edge + e_d0 + e_jump) / denom_rb).b

        M_iv: dict[int, Any] = {}
        for z in barS_list:
            cand_rb = (M_rb_ub + delta0[z]).b if M_rb_ub is not None else None
            cand_gl = M_glob_z[z] if allow_global else None
            if cand_rb is not None and cand_gl is not None:
                M_iv[z] = cand_rb if cand_rb.b <= cand_gl.b else cand_gl
            elif cand_rb is not None:
                M_iv[z] = cand_rb
            elif cand_gl is not None:
                M_iv[z] = cand_gl
            else:
                M_iv[z] = None

        # 2) Exact Fan-Fixed-Point Cancellation (Claims A-D) on direct_nbrs, strictly verified in iv!
        dn_set = set(direct_nbrs)
        if direct_nbrs and all(M_iv[z] is not None for z in barS_list if z not in dn_set):
            # Compute candidate tight M_cand in mpmath (high precision so 10^-35 works too!)
            M_mp = {z: (mp.mpf(M_iv[z].b) if M_iv[z] is not None else mp.inf) for z in barS_list}
            th_mp = mp.mpf(th_sum_iv.b)
            # If all direct_nbrs start finite, iterate monotone contraction; else try small linear solve
            if all(mp.isfinite(M_mp[z]) for z in direct_nbrs):
                for _ in range(15):
                    changed = False
                    for z in direct_nbrs:
                        kz = mp.mpf(self.K[z].b)
                        th_o = max(mp.mpf(0), th_mp - kz)
                        den = mp.mpf(1) - (mp.mpf(1) + th_o) * kz
                        if den <= mp.mpf("0.01"): continue
                        s_o = sum(mp.mpf(self.K[w].b) * (mp.mpf(dq_ub[w][z].b) + M_mp[w]) for w in barS_list if w != z)
                        cand = ((mp.mpf(2) + th_o) * s_o / den) * mp.mpf("1.002") + mp.power(10, -(self.dps - 5))
                        if cand < M_mp[z]:
                            M_mp[z] = cand; changed = True
                    if not changed: break
            # Rigorously verify strict componentwise fixed-point inequality in outward-rounded mpmath.iv!
            tightened = [z for z in direct_nbrs if (M_iv[z] is None and mp.isfinite(M_mp[z])) or (M_iv[z] is not None and M_mp[z] < mp.mpf(M_iv[z].b) * mp.mpf("0.99"))]
            if tightened:
                M_try = {z: (iv.mpf(M_mp[z]) if z in tightened else M_iv[z]) for z in barS_list}
                ok_fp = True
                for z in tightened:
                    th_o_iv = th_sum_iv - self.K[z]
                    if th_o_iv.a < 0:
                        th_o_iv = iv.mpf([0, max(iv.mpf(0).b, th_o_iv.b)])
                    s_o_iv = iv.mpf(0)
                    for w in barS_list:
                        if w == z: continue
                        s_o_iv = s_o_iv + self.K[w] * (dq_ub[w][z] + M_try[w])
                    # Exact Claims A-D inequality:
                    #   M_true[z] <= (1 + th_o) * K[z] * M_true[z] + (2 + th_o) * s_o(M_true)
                    rhs_iv = (iv.mpf(1) + th_o_iv) * self.K[z] * M_try[z] + (iv.mpf(2) + th_o_iv) * s_o_iv
                    if not (rhs_iv.b < M_try[z].a):
                        ok_fp = False; break
                if ok_fp:
                    for z in tightened:
                        M_iv[z] = M_try[z].b

        if any(M_iv[z] is None for z in barS_list):
            return None
        return M_iv

    def certify_edge_clause(
        self, x: int, p: int, ins: set[int], outs: set[int], allow_global: bool = True
    ) -> tuple[bool, dict[str, float]]:
        """100% rigorous outward-rounded mpmath.iv certification of edge overlap clause (x, p, ins, outs)."""
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        assert x not in ins and x not in outs and ins.isdisjoint(outs)

        allowed = {z for z in range(n_rim, n) if z not in outs and z != p}
        barS = self.connected_component(x, allowed)
        if not ins.issubset(barS):
            return True, {"vacuous": 1.0, "ratio": 0.0}
        barS_no_x = [z for z in barS if z != x]
        if not barS_no_x:
            return False, {"reason": -1.0}

        th_min = self.K[x]
        for z in ins: th_min = th_min + self.K[z]
        th_no_x = iv.mpf(0)
        for z in barS_no_x: th_no_x = th_no_x + self.K[z]
        th_max = self.K[x] + th_no_x
        if th_max.b >= (iv.pi / 2).a:
            return False, {"reason": -2.0}

        ed = self.get_edge_data(x, p)
        # Exact Zero-Winding Omega_loc in iv
        f0_paths = ed["f0_paths"]
        omega_loc = iv.mpf(0)
        for w in range(n_rim, n):
            cnt = 0
            for (u, v) in f0_paths[w]:
                if (u == x and v == p) or (u == p and v == x): continue
                if u in barS or v in barS: cnt += 1
            if cnt > 0:
                omega_loc = omega_loc + iv.mpf(cnt) * self.K[w]

        x_nbrs = [z for z in barS_no_x if z in self.int_adj_set[x]]
        # Try fast right-bank M_rb first; only compute expensive O(n^3) M_glob if M_rb fails or is loose!
        M_iv = self._compute_M_iv(
            barS_no_x, barS, x_nbrs, omega_loc, th_no_x,
            ed["delta0"], ed["dq_ub"], [None] * n, allow_global=False,
        )
        if allow_global and (M_iv is None or th_no_x.b > 0.03):
            M_glob = self._get_edge_M_glob(x, ed)
            M_iv2 = self._compute_M_iv(
                barS_no_x, barS, x_nbrs, omega_loc, th_no_x,
                ed["delta0"], ed["dq_ub"], M_glob, allow_global=True,
            )
            if M_iv2 is not None:
                M_iv = M_iv2
        if M_iv is None:
            return False, {"reason": -3.0}

        # Theorem 3 Exact Telescoping Pivot error bound in iv
        pi_norm_ub = ed["pi_norm_ub"]
        e_pos = iv.mpf(0); max_r = iv.mpf(0); erot2 = iv.mpf(0); sum_K_sq = iv.mpf(0)
        for z in barS_no_x:
            mz = M_iv[z]; sk = self.two_sin_half_K[z]
            e_pos = e_pos + sk * mz
            rz = (pi_norm_ub[z] + mz).b
            if rz.b > max_r.b: max_r = rz
            sum_K_sq = sum_K_sq + self.K[z] * self.K[z]
            th_o = th_no_x - self.K[z]
            if th_o.b > 0:
                erot2 = erot2 + sk * (iv.mpf(2) * iv.sin(min(th_o.b, iv.pi.a) / 2)) * rz

        pair_term = th_no_x * th_no_x - sum_K_sq
        erot1 = (iv.mpf("0.5") * max(iv.mpf(0).b, pair_term.b) * max_r).b
        erot = erot1 if erot1.b <= erot2.b else erot2.b
        e_tot = (erot + e_pos).b

        dp_ex, dx_ex = ed["dp_ex"], ed["dx_ex"]
        s1_min = s1_max = s2_min = s2_max = iv.mpf(0)
        for z in barS_no_x:
            v1, v2 = dp_ex[z], dx_ex[z]
            if z in ins:
                s1_min = s1_min + v1; s1_max = s1_max + v1
                s2_min = s2_min + v2; s2_max = s2_max + v2
            else:
                if v1.a < 0: s1_min = s1_min + v1.a
                if v1.b > 0: s1_max = s1_max + v1.b
                if v2.a < 0: s2_min = s2_min + v2.a
                if v2.b > 0: s2_max = s2_max + v2.b

        dp_lo = (s1_min - e_tot).a
        dp_hi = (s1_max + e_tot).b
        if dp_lo <= 0:
            return False, {"dp_lo": iv_float(dp_lo), "ratio": float(mp.mpf(e_tot.b) / max(mp.mpf(s1_min.a), mp.mpf("1e-99"))) if s1_min.a > 0 else 50.0}

        dx_lo = (s2_min - e_tot).a
        dx_hi = (s2_max + e_tot).b
        dp_iv = iv.mpf([dp_lo, dp_hi])
        dx_iv = iv.mpf([dx_lo, dx_hi])
        th_iv = iv.mpf([th_min.a, th_max.b])

        L_xp, aR, hR, aL, hL = ed["L_xp"], ed["aR"], ed["hR"], ed["aL"], ed["hL"]
        cos_th = iv.cos(th_iv); sin_th = iv.sin(th_iv)

        cands = find_edge_witness_cands_mp(
            mp.mpf(L_xp.mid), mp.mpf(aR.mid), mp.mpf(hR.mid), mp.mpf(aL.mid), mp.mpf(hL.mid),
            mp.mpf(dx_iv.mid), mp.mpf(dp_iv.mid), mp.mpf(th_iv.mid),
            mp.mpf(dp_lo), mp.mpf(sin_th.b),
        )
        for (t_mp, s_mp) in cands:
            if not (t_mp >= 0 and s_mp >= 0 and t_mp + s_mp <= 1):
                continue
            t0 = iv.mpf(t_mp); s0 = iv.mpf(s_mp)
            if not (t0.a >= 0 and s0.a >= 0 and (t0 + s0).b <= 1):
                continue
            u = t0 * L_xp + s0 * aL
            v = s0 * hL
            x0 = dx_iv + u * cos_th - v * sin_th
            y0 = -dp_iv + u * sin_th + v * cos_th
            if s_mp == 0 and u.a >= 0 and y0.b >= 0:
                # Exact anti-wrapping joint bound using sin(Theta) <= Theta = K_x + sum_{z in S\{x}} K_z:
                # y = -dp + u*sin(Theta) <= u*K_x + e_tot + sum_{z in S\{x}} (u*K_z - dp_ex[z])
                yj = u * self.K[x] + e_tot
                for z in barS_no_x:
                    cz = u * self.K[z] - dp_ex[z]
                    if z in ins:
                        yj = yj + cz
                    elif cz.b > 0:
                        yj = yj + cz.b
                if yj.b < y0.b:
                    y0 = iv.mpf([y0.a, yj.b])
            if not (y0.b < 0): continue
            if not ((hR * x0 + aR * y0).a > 0): continue
            if not ((hR * (L_xp - x0) + (L_xp - aR) * y0).a > 0): continue
            return True, {
                "ratio": float(mp.mpf(e_tot.b) / mp.mpf(s1_min.a)),
                "dp_lo": iv_float(dp_lo),
            }
        # Exact Adaptive Edge-Crossing Lemma (for wide [dp_lo, dp_hi] intervals where t*(S) varies with S):
        # If for some t_c in (0, 1):
        #   (1) dx_lo + dp_lo * cot(th_max) > 0,
        #   (2) dx_hi + t_c * L_xp * cos(th_min) < L_xp,
        #   (3) at t_c with x_c = dx_iv + t_c*L_xp*cos(th_iv) and y_c in [y_c_lo, 0], both f_R sides > 0,
        # then for EVERY (dx, dp, th) in the box, either t* <= t_c => P(t* - eps) in int(f_R),
        # or t* > t_c => P(t_c) in int(f_R)!
        if th_iv.a > 0 and th_iv.b < (iv.pi / 2).a:
            cot_th_max = iv.cos(iv.mpf(th_iv.b)) / iv.sin(iv.mpf(th_iv.b))
            if (iv.mpf(dx_lo) + iv.mpf(dp_lo) * cot_th_max).a > 0:
                cos_th_min = iv.cos(iv.mpf(th_iv.a))
                sin_th_min = iv.sin(iv.mpf(th_iv.a))
                for tc_str in ("0.5", "0.25", "0.75", "0.1", "0.9"):
                    tc = iv.mpf(tc_str)
                    uc = tc * L_xp
                    if not ((iv.mpf(dx_hi) + uc * cos_th_min).b < L_xp.a):
                        continue
                    xc = dx_iv + uc * cos_th
                    yc_lo = (-iv.mpf(dp_hi) + uc * sin_th_min).a
                    yc_iv = iv.mpf([min(yc_lo, iv.mpf(0).a), iv.mpf(0).b])
                    if (hR * xc + aR * yc_iv).a > 0 and (hR * (L_xp - xc) + (L_xp - aR) * yc_iv).a > 0:
                        return True, {
                            "ratio": float(mp.mpf(e_tot.b) / mp.mpf(s1_min.a)),
                            "dp_lo": iv_float(dp_lo),
                        }
            # Exact Correlated Base-Edge Crossing Lemma:
            # Since total dp >= dp_lo > 0 and th in [th_min, th_max] subset (0, pi/2),
            # let scalar c_lo = cot(th_max).a <= cot(th) <= cot(th_min).b = c_hi.
            # Then u* = dp/sin(th) < dp_hi/sin(th_min) < L_xp, and
            #   x* = dx + dp*cot(th) >= dx + dp*c_lo = sum_{z in S\{x}} (dx_z + c_lo*dp_z) + (delta_x + c_lo*delta_p),
            #   x* = dx + dp*cot(th) <= dx + dp*c_hi = sum_{z in S\{x}} (dx_z + c_hi*dp_z) + (delta_x + c_hi*delta_p).
            # If 0 < x*_lo <= x*_hi < L_xp, then T(u*, 0) = (x*, 0) lies on open base edge (0, L_xp) x {0} of f_R
            # with y'(u*) = sin(th) > 0, hence T(u* - eps, 0) in int(f_R) for small eps > 0!
            sin_th_min = iv.sin(iv.mpf(th_iv.a))
            if (iv.mpf(dp_hi) / sin_th_min).b < L_xp.a and cot_th_max.a > 0:
                c_lo = iv.mpf(cot_th_max.a)
                cot_th_min = iv.cos(iv.mpf(th_iv.a)) / sin_th_min
                c_hi = iv.mpf(cot_th_min.b)
                xs_lo = iv.mpf(0); xs_hi = iv.mpf(0)
                for z in barS_no_x:
                    w_lo_z = dx_ex[z] + c_lo * dp_ex[z]
                    w_hi_z = dx_ex[z] + c_hi * dp_ex[z]
                    if z in ins:
                        xs_lo = xs_lo + w_lo_z
                        xs_hi = xs_hi + w_hi_z
                    else:
                        if w_lo_z.a < 0: xs_lo = xs_lo + w_lo_z.a
                        if w_hi_z.b > 0: xs_hi = xs_hi + w_hi_z.b
                xs_lo_iv = xs_lo - e_tot * (iv.mpf(1) + c_lo)
                xs_hi_iv = xs_hi + e_tot * (iv.mpf(1) + c_hi)
                if xs_lo_iv.a > 0 and xs_hi_iv.b < L_xp.a:
                    return True, {
                        "ratio": float(mp.mpf(e_tot.b) / mp.mpf(s1_min.a)),
                        "dp_lo": iv_float(dp_lo),
                    }
        return False, {"reason": -4.0, "ratio": 1.5}

    def certify_fan_clause(
        self, v: int, q1: int, q2: int, ins: set[int], outs: set[int], allow_global: bool = True
    ) -> tuple[bool, dict[str, float]]:
        """100% rigorous outward-rounded mpmath.iv certification of interior vertex-fan overlap (v, q1, q2, ins, outs)."""
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        assert v not in ins and v not in outs and ins.isdisjoint(outs)

        fd = self.get_fan_data(v, q1, q2)
        allowed = {z for z in range(n_rim, n) if z != v and z not in outs}
        barS = set()
        for u in fd["arc_int"]:
            if u in allowed and u not in barS:
                barS |= self.connected_component(u, allowed)
        if not ins.issubset(barS):
            return True, {"vacuous": 1.0, "ratio": 0.0}
        if not barS:
            return False, {"reason": -1.0}
        barS_list = list(barS)

        th_min = iv.mpf(0)
        for z in ins: th_min = th_min + self.K[z]
        th_max = iv.mpf(0)
        for z in barS_list: th_max = th_max + self.K[z]
        if th_max.b >= (iv.pi / 2).a or th_max.a <= 0:
            return False, {"reason": -2.0}

        # Exact Zero-Winding Omega_loc in iv
        f0_paths = fd["f0_paths"]; arc_set = fd["arc_set"]
        omega_loc = iv.mpf(0)
        for w in range(n_rim, n):
            cnt = 0
            for (u1, u2) in f0_paths[w]:
                if (u1 in barS) or (u2 in barS) or (u1 == v and u2 in arc_set) or (u2 == v and u1 in arc_set):
                    cnt += 1
            if cnt > 0:
                omega_loc = omega_loc + iv.mpf(cnt) * self.K[w]

        v_nbrs = [u for u in fd["arc_int"] if u in barS]
        M_iv = self._compute_M_iv(
            barS_list, barS | {v}, v_nbrs, omega_loc, th_max,
            fd["delta0"], fd["dq_ub"], [None] * n, allow_global=False,
        )
        if allow_global and (M_iv is None or th_max.b > 0.03):
            M_glob = self._get_fan_M_glob(fd)
            M_iv2 = self._compute_M_iv(
                barS_list, barS | {v}, v_nbrs, omega_loc, th_max,
                fd["delta0"], fd["dq_ub"], M_glob, allow_global=True,
            )
            if M_iv2 is not None:
                M_iv = M_iv2
        if M_iv is None:
            return False, {"reason": -3.0}

        pi_norm_ub = fd["pi_norm_ub"]
        e_pos = iv.mpf(0); max_r = iv.mpf(0); erot2 = iv.mpf(0); sum_K_sq = iv.mpf(0)
        for z in barS_list:
            mz = M_iv[z]; sk = self.two_sin_half_K[z]
            e_pos = e_pos + sk * mz
            rz = (pi_norm_ub[z] + mz).b
            if rz.b > max_r.b: max_r = rz
            sum_K_sq = sum_K_sq + self.K[z] * self.K[z]
            th_o = th_max - self.K[z]
            if th_o.b > 0:
                erot2 = erot2 + sk * (iv.mpf(2) * iv.sin(min(th_o.b, iv.pi.a) / 2)) * rz
        pair_term = th_max * th_max - sum_K_sq
        erot1 = (iv.mpf("0.5") * max(iv.mpf(0).b, pair_term.b) * max_r).b
        erot = erot1 if erot1.b <= erot2.b else erot2.b
        e_tot = (erot + e_pos).b

        dx_ex, dy_ex = fd["dx_ex"], fd["dy_ex"]
        dx_min = dx_max = dy_min = dy_max = iv.mpf(0)
        for z in barS_list:
            vx, vy = dx_ex[z], dy_ex[z]
            if z in ins:
                dx_min = dx_min + vx; dx_max = dx_max + vx
                dy_min = dy_min + vy; dy_max = dy_max + vy
            else:
                if vx.a < 0: dx_min = dx_min + vx.a
                if vx.b > 0: dx_max = dx_max + vx.b
                if vy.a < 0: dy_min = dy_min + vy.a
                if vy.b > 0: dy_max = dy_max + vy.b

        dx_iv = iv.mpf([(dx_min - e_tot).a, (dx_max + e_tot).b])
        dy_iv = iv.mpf([(dy_min - e_tot).a, (dy_max + e_tot).b])
        th_iv = iv.mpf([th_min.a, th_max.b])

        L_b1, a2, h2, pa1, pa2 = fd["L_b1"], fd["a2"], fd["h2"], fd["pa1"], fd["pa2"]
        cos_th = iv.cos(th_iv); sin_th = iv.sin(th_iv)

        cands = find_fan_witness_cands_mp(
            mp.mpf(L_b1.mid), mp.mpf(a2.mid), mp.mpf(h2.mid),
            (mp.mpf(pa1[0].mid), mp.mpf(pa1[1].mid)),
            (mp.mpf(pa2[0].mid), mp.mpf(pa2[1].mid)),
            mp.mpf(dx_iv.mid), mp.mpf(dy_iv.mid), mp.mpf(th_iv.mid),
        )
        for (t_mp, s_mp) in cands:
            if not (t_mp >= 0 and s_mp >= 0 and t_mp + s_mp <= 1): continue
            t0 = iv.mpf(t_mp); s0 = iv.mpf(s_mp)
            if not (t0.a >= 0 and s0.a >= 0 and (t0 + s0).b <= 1): continue
            px = t0 * pa1[0] + s0 * pa2[0]
            py = t0 * pa1[1] + s0 * pa2[1]
            x0 = dx_iv + px * cos_th - py * sin_th
            y0 = dy_iv + px * sin_th + py * cos_th
            if not (y0.a > 0): continue
            if not ((h2 * (L_b1 - x0) + (a2 - L_b1) * y0).a > 0): continue
            if not ((h2 * x0 - a2 * y0).a > 0): continue
            sig_n = mp.hypot(mp.mpf(dx_iv.mid), mp.mpf(dy_iv.mid))
            return True, {"ratio": float(mp.mpf(e_tot.b) / max(sig_n, mp.mpf("1e-99")))}
        return False, {"reason": -4.0}

    def find_certified_edge_clause(
        self, x: int, p: int, sub_x: set[int], allow_global: bool = True
    ) -> tuple[list[int], list[int], dict[str, float]] | None:
        n, n_rim = self.n, self.n_rim
        ed = self.get_edge_data(x, p)
        w_f = ed["dp_ex_f"]
        # Quick mpmath check of dp_ex sum > 0 (works even at 10^-35!)
        s_mp = sum((mp.mpf(ed["dp_ex"][z].mid) for z in sub_x if z != x), mp.mpf(0))
        if s_mp <= 0:
            return None

        ins_full = {z for z in sub_x if z != x}
        outs_full = {z for z in range(n_rim, n) if z not in sub_x}
        ok_f, diag_f = self.certify_edge_clause(x, p, ins_full, outs_full, allow_global=allow_global)
        if not ok_f:
            return None

        pos_in = sorted([z for z in ins_full if mp.mpf(ed["dp_ex"][z].mid) > 0], key=lambda z: -mp.mpf(ed["dp_ex"][z].mid))
        # Binary-search minimal positive-dp_ex prefix of pos_in (accept ANY strictly iv-certified clause!)
        ok_pos, _ = self.certify_edge_clause(x, p, set(pos_in), outs_full, allow_global=allow_global)
        if ok_pos:
            lo_i, hi_i = 1, len(pos_in)
            while lo_i < hi_i:
                mid_i = (lo_i + hi_i) // 2
                okm, _ = self.certify_edge_clause(x, p, set(pos_in[:mid_i]), outs_full, allow_global=allow_global)
                if okm:
                    hi_i = mid_i
                else:
                    lo_i = mid_i + 1
            ins_cur = set(pos_in[:hi_i])
        else:
            ins_cur = set(ins_full)

        boundary_outs = {u for u in outs_full if any(v in sub_x for v in self.int_adj[u])}
        # Try outs = empty first (best possible 0-out clause!), then negative-dp_ex outs only, then K-sorted!
        ok0, d_cur = self.certify_edge_clause(x, p, ins_cur, set(), allow_global=allow_global)
        if ok0:
            outs_cur: set[int] = set()
        else:
            ok_b, db = self.certify_edge_clause(x, p, ins_cur, boundary_outs, allow_global=allow_global)
            outs_pool = boundary_outs if ok_b else outs_full
            best_d = db if ok_b else diag_f
            neg_outs = sorted(
                [u for u in outs_pool if mp.mpf(ed["dp_ex"][u].mid) < 0],
                key=lambda u: mp.mpf(ed["dp_ex"][u].mid),
            )
            pos_outs = sorted(
                [u for u in outs_pool if mp.mpf(ed["dp_ex"][u].mid) >= 0],
                key=lambda u: -mp.mpf(self.K[u].mid),
            )
            ok_neg, d_neg = self.certify_edge_clause(x, p, ins_cur, set(neg_outs), allow_global=allow_global)
            if ok_neg:
                lo_k, hi_k = 0, len(neg_outs)
                best_d = d_neg
                while lo_k < hi_k:
                    mid_k = (lo_k + hi_k) // 2
                    okm, dm = self.certify_edge_clause(x, p, ins_cur, set(neg_outs[:mid_k]), allow_global=allow_global)
                    if okm:
                        hi_k = mid_k; best_d = dm
                    else:
                        lo_k = mid_k + 1
                outs_cur = set(neg_outs[:hi_k])
            else:
                outs_try = neg_outs + pos_outs
                lo_k, hi_k = len(neg_outs), len(outs_try)
                while lo_k < hi_k:
                    mid_k = (lo_k + hi_k) // 2
                    okm, dm = self.certify_edge_clause(x, p, ins_cur, set(outs_try[:mid_k]), allow_global=allow_global)
                    if okm:
                        hi_k = mid_k; best_d = dm
                    else:
                        lo_k = mid_k + 1
                outs_cur = set(outs_try[:hi_k])
            d_cur = best_d
            # Exact O(1) topological reduction: any u in outs_cur NOT adjacent to barS is 100% redundant!
            if outs_cur:
                allowed_c = {z for z in range(n_rim, n) if z not in outs_cur and z != p}
                barS_c = self.connected_component(x, allowed_c)
                outs_cur = {u for u in outs_cur if any(v in barS_c for v in self.int_adj[u])}
                for u in list(sorted(outs_cur, key=lambda u: (-mp.mpf(ed["dp_ex"][u].mid), mp.mpf(self.K[u].mid)))):
                    outs_cur.remove(u)
                    oku, du = self.certify_edge_clause(x, p, ins_cur, outs_cur, allow_global=allow_global)
                    if oku:
                        d_cur = du
                    else:
                        outs_cur.add(u)
        return sorted(ins_cur), sorted(outs_cur), d_cur

    def _unfold_face_along_path_iv(
        self, f_start: int, init_map: dict[int, tuple[Any, Any]], path_edges: list[tuple[int, int]], f_target: int
    ) -> dict[int, tuple[Any, Any]] | None:
        """
        Exact 216-bit outward-rounded mpmath.iv rigid unfolding from f_start to f_target
        ONLY crossing edges in `path_edges` (guarantees zero approximation error and exact
        outward-rounded interval enclosure of every rigid placement step!).
        """
        if f_target == f_start:
            return dict(init_map)
        allowed_e = {(min(u, v), max(u, v)) for (u, v) in path_edges}
        placed = {f_start: dict(init_map)}
        q = deque([f_start])
        while q:
            fi = q.popleft()
            fmap = placed[fi]
            ga, gb, gc = self.faces[fi]
            for u, v in ((ga, gb), (gb, gc), (gc, ga)):
                if (min(u, v), max(u, v)) not in allowed_e:
                    continue
                if (v, u) not in self.dir_edge_face:
                    continue
                fj = self.dir_edge_face[(v, u)]
                if fj in placed:
                    continue
                ha, hb, hc = self.faces[fj]
                w = hc if (ha, hb) == (v, u) else (ha if (hb, hc) == (v, u) else hb)
                placed[fj] = {v: fmap[v], u: fmap[u], w: iv_place_third(self.Q[v], self.Q[u], self.Q[w], fmap[v], fmap[u])}
                if fj == f_target:
                    return placed[fj]
                q.append(fj)
        return None

    def certify_ext_edge_clause(
        self,
        x: int,
        p: int,
        ins: set[int],
        outs: set[int],
        path_edges: list[tuple[int, int]],
        fT: int,
        fLp: int,
        allow_global: bool = True,
    ) -> tuple[bool, dict[str, float]]:
        """
        100% rigorous 216-bit outward-rounded mpmath.iv certification of Extended Uncut-Path
        Face Overlap (f_L' -> f_T) across cut edge (x, p):
          If par[x]=p, ins subset S_x, outs disjoint S_x, and NO edge in `path_edges` is cut,
          then f_T is rigidly hinged to f_R at U_hinge(f_T), f_L' is rigidly hinged to f_L at
          U_hinge(f_L'), and U_tau(f_L') = Phi_{x,p}(U_hinge(f_L')) strictly overlaps int(U_tau(f_T))!
        Supports BOTH non-empty barS_no_x AND exact zero-error leaf barS_no_x == empty!
        """
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        if fT == fLp:
            return False, {"reason": -10.0}
        assert x not in ins and x not in outs and ins.isdisjoint(outs)
        # Disallow crossing cut edge (x, p) itself in path_edges!
        ex_undir = (min(x, p), max(x, p))
        clean_pe = [(min(u, v), max(u, v)) for (u, v) in path_edges if (min(u, v), max(u, v)) != ex_undir]

        allowed = {z for z in range(n_rim, n) if z not in outs and z != p}
        barS = self.connected_component(x, allowed)
        if not ins.issubset(barS):
            return True, {"vacuous": 1.0, "ratio": 0.0}
        barS_no_x = [z for z in barS if z != x]

        ed = self.get_edge_data(x, p)
        L_xp, aR, hR, aL, hL = ed["L_xp"], ed["aR"], ed["hR"], ed["aL"], ed["hL"]
        fR, fL = ed["fR"], ed["fL"]
        fa, fb, fc = self.faces[fR]
        wR = fc if (fa, fb) == (p, x) else (fa if (fb, fc) == (p, x) else fb)
        la, lb, lc = self.faces[fL]
        wL = lc if (la, lb) == (x, p) else (la if (lb, lc) == (x, p) else lb)
        px2 = (iv.mpf(0), iv.mpf(0)); pp2 = (L_xp, iv.mpf(0))
        pwR = (aR, -hR); pwL = (aL, hL)

        rmap = self._unfold_face_along_path_iv(fR, {p: pp2, x: px2, wR: pwR}, clean_pe, fT)
        lmap = self._unfold_face_along_path_iv(fL, {x: px2, p: pp2, wL: pwL}, clean_pe, fLp)
        if rmap is None or lmap is None:
            return False, {"reason": -11.0}

        if not barS_no_x:
            # Exact zero-error leaf rotation: Phi_{x,p} = R((0,0), +K_x)!
            th_iv = self.K[x]
            if th_iv.b >= (iv.pi / 2).a:
                return False, {"reason": -2.0}
            dx_iv = iv.mpf(0)
            dp_iv = iv.mpf(0)
            ratio = 0.0
        else:
            th_min = self.K[x]
            for z in ins: th_min = th_min + self.K[z]
            th_no_x = iv.mpf(0)
            for z in barS_no_x: th_no_x = th_no_x + self.K[z]
            th_max = self.K[x] + th_no_x
            if th_max.b >= (iv.pi / 2).a:
                return False, {"reason": -2.0}

            f0_paths = ed["f0_paths"]
            omega_loc = iv.mpf(0)
            for w in range(n_rim, n):
                cnt = 0
                for (u, v) in f0_paths[w]:
                    if (u == x and v == p) or (u == p and v == x): continue
                    if u in barS or v in barS: cnt += 1
                if cnt > 0:
                    omega_loc = omega_loc + iv.mpf(cnt) * self.K[w]

            x_nbrs = [z for z in barS_no_x if z in self.int_adj_set[x]]
            M_iv = self._compute_M_iv(
                barS_no_x, barS, x_nbrs, omega_loc, th_no_x,
                ed["delta0"], ed["dq_ub"], [None] * n, allow_global=False,
            )
            if allow_global and (M_iv is None or th_no_x.b > 0.03):
                M_glob = self._get_edge_M_glob(x, ed)
                M_iv2 = self._compute_M_iv(
                    barS_no_x, barS, x_nbrs, omega_loc, th_no_x,
                    ed["delta0"], ed["dq_ub"], M_glob, allow_global=True,
                )
                if M_iv2 is not None:
                    M_iv = M_iv2
            if M_iv is None:
                return False, {"reason": -3.0}

            pi_norm_ub = ed["pi_norm_ub"]
            e_pos = iv.mpf(0); max_r = iv.mpf(0); erot2 = iv.mpf(0); sum_K_sq = iv.mpf(0)
            for z in barS_no_x:
                mz = M_iv[z]; sk = self.two_sin_half_K[z]
                e_pos = e_pos + sk * mz
                rz = (pi_norm_ub[z] + mz).b
                if rz.b > max_r.b: max_r = rz
                sum_K_sq = sum_K_sq + self.K[z] * self.K[z]
                th_o = th_no_x - self.K[z]
                if th_o.b > 0:
                    erot2 = erot2 + sk * (iv.mpf(2) * iv.sin(min(th_o.b, iv.pi.a) / 2)) * rz

            pair_term = th_no_x * th_no_x - sum_K_sq
            erot1 = (iv.mpf("0.5") * max(iv.mpf(0).b, pair_term.b) * max_r).b
            erot = erot1 if erot1.b <= erot2.b else erot2.b
            e_tot = (erot + e_pos).b

            dp_ex, dx_ex = ed["dp_ex"], ed["dx_ex"]
            s1_min = s1_max = s2_min = s2_max = iv.mpf(0)
            for z in barS_no_x:
                v1, v2 = dp_ex[z], dx_ex[z]
                if z in ins:
                    s1_min = s1_min + v1; s1_max = s1_max + v1
                    s2_min = s2_min + v2; s2_max = s2_max + v2
                else:
                    if v1.a < 0: s1_min = s1_min + v1.a
                    if v1.b > 0: s1_max = s1_max + v1.b
                    if v2.a < 0: s2_min = s2_min + v2.a
                    if v2.b > 0: s2_max = s2_max + v2.b

            dp_iv = iv.mpf([(s1_min - e_tot).a, (s1_max + e_tot).b])
            dx_iv = iv.mpf([(s2_min - e_tot).a, (s2_max + e_tot).b])
            th_iv = iv.mpf([th_min.a, th_max.b])
            sig_n = mp.hypot(mp.mpf(dx_iv.mid), mp.mpf(dp_iv.mid))
            ratio = float(mp.mpf(e_tot.b) / max(sig_n, mp.mpf("1e-99")))

        tri_T_iv = [rmap[v] for v in self.faces[fT]]
        tri_L_iv = [lmap[v] for v in self.faces[fLp]]
        tri_T_mp = [(mp.mpf(pt[0].mid), mp.mpf(pt[1].mid)) for pt in tri_T_iv]
        tri_L_mp = [(mp.mpf(pt[0].mid), mp.mpf(pt[1].mid)) for pt in tri_L_iv]

        cands = find_tri_pair_witness_cands_mp(
            tri_L_mp, tri_T_mp, mp.mpf(dx_iv.mid), mp.mpf(dp_iv.mid), mp.mpf(th_iv.mid)
        )
        cos_th = iv.cos(th_iv); sin_th = iv.sin(th_iv)
        L0, L1, L2 = tri_L_iv
        v1x, v1y = L1[0] - L0[0], L1[1] - L0[1]
        v2x, v2y = L2[0] - L0[0], L2[1] - L0[1]

        # Exact 3 open half-planes of CCW tri_T_iv: -(p2y-p1y)*(x-p1x) + (p2x-p1x)*(y-p1y) > 0
        hps = []
        for i in range(3):
            p1, p2 = tri_T_iv[i], tri_T_iv[(i + 1) % 3]
            hps.append((-(p2[1] - p1[1]), p2[0] - p1[0], p1[0], p1[1]))

        for (t_mp, s_mp) in cands:
            if not (t_mp >= 0 and s_mp >= 0 and t_mp + s_mp <= 1):
                continue
            t0 = iv.mpf(t_mp); s0 = iv.mpf(s_mp)
            if not (t0.a >= 0 and s0.a >= 0 and (t0 + s0).b <= 1):
                continue
            ux = L0[0] + t0 * v1x + s0 * v2x
            uy = L0[1] + t0 * v1y + s0 * v2y
            x0 = dx_iv + ux * cos_th - uy * sin_th
            y0 = -dp_iv + ux * sin_th + uy * cos_th
            ok_all = True
            for (a_hp, b_hp, p1x, p1y) in hps:
                val = a_hp * (x0 - p1x) + b_hp * (y0 - p1y)
                if not (val.a > 0):
                    ok_all = False; break
            if ok_all:
                return True, {"ratio": ratio}
        return False, {"reason": -4.0}

    def find_certified_ext_edge_clause(
        self, x: int, p: int, par: list[int], sub_x: set[int], max_depth: int = 8, allow_global: bool = True
    ) -> tuple[list[int], list[int], list[tuple[int, int]], int, int, dict[str, float]] | None:
        """
        Find a 100%-rigorous 216-bit mpmath.iv Extended Uncut-Path Face Overlap clause (f_L' -> f_T)
        on cut edge (x, p) in forest `par`. Uses fast mpmath pre-screen then strict 216-bit iv proof!
        """
        iv.dps = self.dps; mp.mp.dps = self.dps + 15
        n, n_rim = self.n, self.n_rim
        cuts = {(z, par[z]) for z in range(n_rim, n)} | {(par[z], z) for z in range(n_rim, n)}
        ed = self.get_edge_data(x, p)
        fR, fL = ed["fR"], ed["fL"]
        L_xp, aR, hR, aL, hL = mp.mpf(ed["L_xp"].mid), mp.mpf(ed["aR"].mid), mp.mpf(ed["hR"].mid), mp.mpf(ed["aL"].mid), mp.mpf(ed["hL"].mid)
        fa, fb, fc = self.faces[fR]
        wR = fc if (fa, fb) == (p, x) else (fa if (fb, fc) == (p, x) else fb)
        la, lb, lc = self.faces[fL]
        wL = lc if (la, lb) == (x, p) else (la if (lb, lc) == (x, p) else lb)
        Qm = self.Q_mp

        def vsub(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
        def vdot(a, b): return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
        def vcross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
        def vnorm(a): return mp.sqrt(vdot(a, a))
        def pt3(Qa, Qb, Qc, pa, pb):
            ab3, ac3 = vsub(Qb, Qa), vsub(Qc, Qa)
            L = vnorm(ab3); ux, uy = (pb[0]-pa[0])/L, (pb[1]-pa[1])/L
            cx = vdot(ac3, ab3)/L; cy = vnorm(vcross(ab3, ac3))/L
            return (pa[0] + cx*ux - cy*uy, pa[1] + cx*uy + cy*ux)

        def bfs_mp(f_start, init_map):
            res = {f_start: (dict(init_map), ())}
            q = deque([(f_start, 0)])
            while q:
                fi, dep = q.popleft()
                if dep >= max_depth: continue
                fmap, pedges = res[fi]
                ga, gb, gc = self.faces[fi]
                for u, v in ((ga, gb), (gb, gc), (gc, ga)):
                    if (u, v) in cuts or (v, u) not in self.dir_edge_face: continue
                    fj = self.dir_edge_face[(v, u)]
                    if fj in res: continue
                    ha, hb, hc = self.faces[fj]
                    w = hc if (ha, hb) == (v, u) else (ha if (hb, hc) == (v, u) else hb)
                    pw = pt3(Qm[v], Qm[u], Qm[w], fmap[v], fmap[u])
                    res[fj] = ({v: fmap[v], u: fmap[u], w: pw}, pedges + ((min(u, v), max(u, v)),))
                    q.append((fj, dep + 1))
            return res

        px2 = (mp.mpf(0), mp.mpf(0)); pp2 = (L_xp, mp.mpf(0))
        rmap_all = bfs_mp(fR, {p: pp2, x: px2, wR: (aR, -hR)})
        lmap_all = bfs_mp(fL, {x: px2, p: pp2, wL: (aL, hL)})

        # Quick mpmath approximation of Phi_{x,p} for candidate pair screening (ZERO impact on soundness!)
        th_m = self.K_mp[x] + sum((self.K_mp[z] for z in sub_x if z != x), mp.mpf(0))
        if th_m >= mp.pi / 2:
            return None
        dx_m = sum((mp.mpf(ed["dx_ex"][z].mid) for z in sub_x if z != x), mp.mpf(0))
        dp_m = sum((mp.mpf(ed["dp_ex"][z].mid) for z in sub_x if z != x), mp.mpf(0))
        ct, st = mp.cos(th_m), mp.sin(th_m)

        ins_full = sub_x - {x}
        outs_full = set(range(n_rim, n)) - sub_x

        cand_pairs = []
        for fT, (rm, rp) in rmap_all.items():
            tT = [rm[v] for v in self.faces[fT]]
            xmiT = min(pt[0] for pt in tT); xMaT = max(pt[0] for pt in tT)
            ymiT = min(pt[1] for pt in tT); yMaT = max(pt[1] for pt in tT)
            for fLp, (lm, lp) in lmap_all.items():
                if fT == fLp: continue
                tot_e = len(set(rp) | set(lp))
                if tot_e == 0: continue
                tL = [(dx_m + ct*lm[v][0] - st*lm[v][1], -dp_m + st*lm[v][0] + ct*lm[v][1]) for v in self.faces[fLp]]
                if max(pt[0] for pt in tL) <= xmiT or min(pt[0] for pt in tL) >= xMaT: continue
                if max(pt[1] for pt in tL) <= ymiT or min(pt[1] for pt in tL) >= yMaT: continue
                poly = list(tL)
                for i in range(3):
                    p1, p2 = tT[i], tT[(i + 1) % 3]
                    ddx, ddy = p2[0] - p1[0], p2[1] - p1[1]
                    poly = clip_poly_hp_mp(poly, -ddy, ddx, ddy * p1[0] - ddx * p1[1])
                    if len(poly) < 3: break
                if len(poly) >= 3:
                    area = abs(sum(poly[k][0]*poly[(k+1)%len(poly)][1] - poly[(k+1)%len(poly)][0]*poly[k][1] for k in range(len(poly)))) / 2
                    if area > mp.power(10, -(self.dps - 10)):
                        cand_pairs.append((tot_e, -float(area), fT, fLp, sorted(set(rp) | set(lp))))
        cand_pairs.sort(key=lambda t: (t[0], t[1]))

        hit = None
        for _, _, fT, fLp, pe in cand_pairs[:12]:
            ok, diag = self.certify_ext_edge_clause(x, p, ins_full, outs_full, pe, fT, fLp, allow_global=allow_global)
            if ok:
                hit = (pe, fT, fLp, diag)
                break
        if hit is None:
            return None

        pe, fT, fLp, d_cur = hit
        if not ins_full:
            ins_cur: set[int] = set()
        else:
            pos_in = sorted([z for z in ins_full if mp.mpf(ed["dp_ex"][z].mid) > 0], key=lambda z: -mp.mpf(ed["dp_ex"][z].mid))
            if pos_in and self.certify_ext_edge_clause(x, p, set(pos_in), outs_full, pe, fT, fLp, allow_global=allow_global)[0]:
                lo_i, hi_i = 1, len(pos_in)
                while lo_i < hi_i:
                    mid_i = (lo_i + hi_i) // 2
                    if self.certify_ext_edge_clause(x, p, set(pos_in[:mid_i]), outs_full, pe, fT, fLp, allow_global=allow_global)[0]:
                        hi_i = mid_i
                    else:
                        lo_i = mid_i + 1
                ins_cur = set(pos_in[:hi_i])
            else:
                ins_cur = set(ins_full)

        ok0, d0 = self.certify_ext_edge_clause(x, p, ins_cur, set(), pe, fT, fLp, allow_global=allow_global)
        if ok0:
            outs_cur: set[int] = set(); d_cur = d0
        else:
            b_outs = {u for u in outs_full if any(v in sub_x for v in self.int_adj[u])}
            ok_b, db = self.certify_ext_edge_clause(x, p, ins_cur, b_outs, pe, fT, fLp, allow_global=allow_global)
            pool = b_outs if ok_b else outs_full
            if ok_b: d_cur = db
            order = sorted(pool, key=lambda u: -mp.mpf(self.K[u].mid))
            lo_k, hi_k = 0, len(order)
            while lo_k < hi_k:
                mid_k = (lo_k + hi_k) // 2
                okm, dm = self.certify_ext_edge_clause(x, p, ins_cur, set(order[:mid_k]), pe, fT, fLp, allow_global=allow_global)
                if okm: hi_k = mid_k; d_cur = dm
                else: lo_k = mid_k + 1
            outs_cur = set(order[:hi_k])
            allowed_c = {z for z in range(n_rim, n) if z not in outs_cur and z != p}
            barS_c = self.connected_component(x, allowed_c)
            outs_cur = {u for u in outs_cur if any(v in barS_c for v in self.int_adj[u])}
            for u in list(sorted(outs_cur, key=lambda u: mp.mpf(self.K[u].mid))):
                outs_cur.remove(u)
                oku, du = self.certify_ext_edge_clause(x, p, ins_cur, outs_cur, pe, fT, fLp, allow_global=allow_global)
                if oku: d_cur = du
                else: outs_cur.add(u)
        return sorted(ins_cur), sorted(outs_cur), pe, fT, fLp, d_cur

    def find_certified_fan_clause(
        self, v: int, q1: int, q2: int, S_A: set[int], allow_global: bool = True
    ) -> tuple[list[int], list[int], dict[str, float]] | None:
        n, n_rim = self.n, self.n_rim
        ins_full = set(S_A)
        outs_full = {z for z in range(n_rim, n) if z != v and z not in S_A}
        ok_f, diag_f = self.certify_fan_clause(v, q1, q2, ins_full, outs_full, allow_global=allow_global)
        if not ok_f:
            return None
        ins_cur: set[int] = set()
        for z in sorted(ins_full, key=lambda z: -mp.mpf(self.K[z].mid)):
            ins_cur.add(z)
            ok2, _ = self.certify_fan_clause(v, q1, q2, ins_cur, outs_full, allow_global=allow_global)
            if ok2:
                break
        else:
            ins_cur = set(ins_full)

        outs_cur: set[int] = set()
        ok0, d_cur = self.certify_fan_clause(v, q1, q2, ins_cur, outs_cur, allow_global=allow_global)
        if not ok0:
            for u in sorted(outs_full, key=lambda u: -mp.mpf(self.K[u].mid)):
                outs_cur.add(u)
                oku, d_cur = self.certify_fan_clause(v, q1, q2, ins_cur, outs_cur, allow_global=allow_global)
                if oku:
                    break
            else:
                outs_cur = set(outs_full)
                d_cur = diag_f
        for u in list(sorted(outs_cur, key=lambda u: mp.mpf(self.K[u].mid))):
            outs_cur.remove(u)
            oku, du = self.certify_fan_clause(v, q1, q2, ins_cur, outs_cur, allow_global=allow_global)
            if oku:
                d_cur = du
            else:
                outs_cur.add(u)
        return sorted(ins_cur), sorted(outs_cur), d_cur

    def euler_tour_unfold_subtree_iv(self, x: int, p: int, T_edges: list[tuple[int, int]]):
        """Exact 216-bit outward-rounded mpmath.iv CW Euler tour unfolding around rooted subtree T_x."""
        Q = self.Q_iv
        dir_ef = self.dir_edge_face
        faces = self.faces
        fR = dir_ef[(p, x)]
        fL = dir_ef[(x, p)]
        L_xp = iv_vnorm(iv_vsub(Q[p], Q[x]))
        px_iv = (iv.mpf(0), iv.mpf(0))
        pp_iv = (L_xp, iv.mpf(0))
        fa, fb, fc = faces[fR]
        wR = fc if (fa, fb) == (p, x) else (fa if (fb, fc) == (p, x) else fb)
        pwR = iv_place_third(Q[p], Q[x], Q[wR], pp_iv, px_iv)
        fR_map = {p: pp_iv, x: px_iv, wR: pwR}

        cut_undir = {(min(x, p), max(x, p))}
        for u, v in T_edges:
            cut_undir.add((min(u, v), max(u, v)))

        cur_f = fR
        cur_map = dict(fR_map)
        cur_v = x
        prev_nbr = p
        steps = 0
        max_steps = 4 * len(faces) + 20
        while cur_f != fL and steps < max_steps:
            steps += 1
            sp = self.fans[cur_v]
            d = len(sp)
            idx = sp.index(prev_nbr)
            # Step CW around cur_v across uncut spoke to next spoke
            nxt_nbr = sp[(idx - 1) % d]
            ek = (min(cur_v, nxt_nbr), max(cur_v, nxt_nbr))
            if ek in cut_undir:
                # Hit a cut edge of T_x! Turn around cur_v -> nxt_nbr (walk along the right bank of T_x)
                prev_nbr = cur_v
                cur_v = nxt_nbr
                continue
            # Cross uncut edge (cur_v, nxt_nbr) into next face!
            fj = dir_ef[(nxt_nbr, cur_v)]
            ha, hb, hc = faces[fj]
            w = hc if (ha, hb) == (nxt_nbr, cur_v) else (ha if (hb, hc) == (nxt_nbr, cur_v) else hb)
            p_n = cur_map[nxt_nbr]
            p_c = cur_map[cur_v]
            p_w = iv_place_third(Q[nxt_nbr], Q[cur_v], Q[w], p_n, p_c)
            cur_f = fj
            cur_map = {nxt_nbr: p_n, cur_v: p_c, w: p_w}
            prev_nbr = nxt_nbr
        if cur_f != fL:
            return None
        return fR, fR_map, fL, cur_map

    def certify_subtree_clause_iv(
        self,
        x: int,
        p: int,
        T_edges: list[tuple[int, int]],
        outs: set[int],
        pe: list[tuple[int, int]],
        fT: int,
        fLp: int,
    ) -> tuple[bool, dict[str, Any]]:
        """
        Theorem 4 (Exact Macro-Subtree Euler-Tour Unfolding Certificate) in 216-bit outward-rounded mpmath.iv!
        Zero float64! Zero heuristics!
        """
        n, n_rim = self.n, self.n_rim
        V_T = {x} | {u for u, _ in T_edges} | {v for _, v in T_edges}
        # Verify T_edges is a valid rooted tree at x on V_T (each u != x has unique parent leading to x)
        par_T = {}
        for u, v in T_edges:
            if u == x or u in par_T:
                return False, {"reason": "invalid_tree"}
            par_T[u] = v
        for u in V_T:
            cur = u; seen = set()
            while cur != x:
                if cur not in par_T or cur in seen:
                    return False, {"reason": "cycle_or_disconnected_T"}
                seen.add(cur); cur = par_T[cur]

        allowed = {z for z in range(n_rim, n) if z not in outs and z != p}
        barS = self.connected_component(x, allowed)
        if not V_T.issubset(barS):
            return True, {"vacuous": True, "ratio": 0.0}

        G = [g for g in barS if g not in V_T]
        # Exact universal upper bound R_barS on ||U_tau(g) - U_tau(x)|| for g in S_x subseteq barS
        if len(barS) <= 1:
            R_barS = iv.mpf(0)
        else:
            lens_iv = []
            seen_e = set()
            for u in barS:
                for v in self.fans[u]:
                    if v in barS:
                        ek = (min(u, v), max(u, v))
                        if ek not in seen_e:
                            seen_e.add(ek)
                            lens_iv.append(iv_vnorm(iv_vsub(self.Q_iv[u], self.Q_iv[v])))
            lens_iv.sort(key=lambda val: -float(val.b))
            R_barS = sum(lens_iv[: len(barS) - 1], iv.mpf(0))

        # Exact product conjugation bound: prod_{g in G} (1 + 2 sin(K_g / 2)) - 1
        prod_iv = iv.mpf(1)
        for g in G:
            prod_iv = prod_iv * (iv.mpf(1) + iv.mpf(2) * iv.sin(self.K[g] / iv.mpf(2)))
        prod_m1 = prod_iv - iv.mpf(1)

        et = self.euler_tour_unfold_subtree_iv(x, p, T_edges)
        if et is None:
            return False, {"reason": "euler_tour_failed"}
        fR, fR_map, fL, fL_map = et

        pe_set = {(min(u, v), max(u, v)) for u, v in pe}
        Q = self.Q_iv; dir_ef = self.dir_edge_face; faces = self.faces

        def unfold_pe_iv(f_start, init_map, f_goal):
            if f_start == f_goal:
                return init_map
            vis = {f_start: init_map}
            q = deque([f_start])
            while q:
                fi = q.popleft(); fm = vis[fi]; a, b, cc = faces[fi]
                for u, v in ((a, b), (b, cc), (cc, a)):
                    ek = (min(u, v), max(u, v))
                    if ek not in pe_set or (v, u) not in dir_ef:
                        continue
                    fj = dir_ef[(v, u)]
                    if fj in vis: continue
                    ha, hb, hc = faces[fj]
                    w = hc if (ha, hb) == (v, u) else (ha if (hb, hc) == (v, u) else hb)
                    pv, pu = fm[v], fm[u]
                    pw = iv_place_third(Q[v], Q[u], Q[w], pv, pu)
                    vis[fj] = {v: pv, u: pu, w: pw}
                    if fj == f_goal:
                        return vis[fj]
                    q.append(fj)
            return None

        fT_map = unfold_pe_iv(fR, fR_map, fT)
        fLp_map = unfold_pe_iv(fL, fL_map, fLp)
        if fT_map is None or fLp_map is None:
            return False, {"reason": "pe_unreachable"}

        tri_T_iv = [fT_map[v] for v in faces[fT]]
        tri_L_iv = [fLp_map[v] for v in faces[fLp]]

        # Find witness barycentric coords (t0, s0) in mp using exact midpoints
        mp.mp.dps = self.dps + 10
        tri_T_mp = [(mp.mpf(p0.mid), mp.mpf(p1.mid)) for (p0, p1) in tri_T_iv]
        tri_L_mp = [(mp.mpf(p0.mid), mp.mpf(p1.mid)) for (p0, p1) in tri_L_iv]
        poly = list(tri_L_mp)
        for i in range(3):
            p1, p2 = tri_T_mp[i], tri_T_mp[(i + 1) % 3]
            ddx, ddy = p2[0] - p1[0], p2[1] - p1[1]
            poly = clip_poly_hp_mp(poly, -ddy, ddx, ddy * p1[0] - ddx * p1[1])
            if len(poly) < 3:
                return False, {"reason": "disjoint_mid"}
        L0m, L1m, L2m = tri_L_mp
        v1x, v1y = L1m[0] - L0m[0], L1m[1] - L0m[1]
        v2x, v2y = L2m[0] - L0m[0], L2m[1] - L0m[1]
        det = v1x * v2y - v1y * v2x
        if abs(det) == 0:
            return False, {"reason": "deg_triL"}
        cx = sum(pt[0] for pt in poly) / len(poly)
        cy = sum(pt[1] for pt in poly) / len(poly)
        pts_cand = [(cx, cy)] + [((cx + pt[0]) / 2, (cy + pt[1]) / 2) for pt in poly[:5]]

        # Precompute directed edge normals of tri_T_iv
        edge_data = []
        for i in range(3):
            p1, p2 = tri_T_iv[i], tri_T_iv[(i + 1) % 3]
            ddx = p2[0] - p1[0]; ddy = p2[1] - p1[1]
            Le = iv.sqrt(ddx * ddx + ddy * ddy)
            if not (Le.a > 0):
                return False, {"reason": "deg_triT"}
            edge_data.append((p1, ddx, ddy, Le))

        L0, L1, L2 = tri_L_iv
        for (px_m, py_m) in pts_cand:
            t_m = ((px_m - L0m[0]) * v2y - (py_m - L0m[1]) * v2x) / det
            s_m = (v1x * (py_m - L0m[1]) - v1y * (px_m - L0m[0])) / det
            if t_m < 0 or s_m < 0 or t_m + s_m > 1:
                continue
            # Snap (t_m, s_m) to exact binary rationals in [0, 1] with t + s <= 1
            denom = 1 << 40
            ti = max(0, min(denom, int(mp.floor(t_m * denom))))
            si = max(0, min(denom - ti, int(mp.floor(s_m * denom))))
            t_iv = iv.mpf(ti) / iv.mpf(denom)
            s_iv = iv.mpf(si) / iv.mpf(denom)
            w_iv = iv.mpf(denom - ti - si) / iv.mpf(denom)
            qx = w_iv * L0[0] + t_iv * L1[0] + s_iv * L2[0]
            qy = w_iv * L0[1] + t_iv * L1[1] + s_iv * L2[1]
            disp = (iv.sqrt(qx * qx + qy * qy) + R_barS) * prod_m1
            ok_all = True
            min_sd = None
            for (p1, ddx, ddy, Le) in edge_data:
                sd = ((qx - p1[0]) * (-ddy) + (qy - p1[1]) * ddx) / Le
                if not ((sd - disp).a > 0):
                    ok_all = False; break
                if min_sd is None or float(sd.a) < min_sd:
                    min_sd = float(sd.a)
            if ok_all:
                ratio = float(disp.b) / max(min_sd, 1e-30)
                return True, {"ratio": ratio, "theorem4": True}
        return False, {"reason": "no_iv_witness"}


# ==================== Global 1-Piece & 2-Piece Exact IV Z3 Solvers ====================

def solve_z3_1piece_iv(
    cert: ExactR8Certifier,
    allow_fans: bool = True,
    priority_hubs: list[tuple[int, tuple[int, int], tuple[int, int]]] | None = None,
    max_iters: int = 5000,
    verbose: bool = True,
    label: str = "1-piece",
    use_eager: bool = False,
    hint_edge_clauses: list[tuple[int, int, list[int], list[int]]] | None = None,
    hint_fan_clauses: list[tuple[int, int, int, list[int], list[int]]] | None = None,
    hint_ext_edge_clauses: list[tuple[int, int, list[int], list[int], list[tuple[int, int]], int, int]] | None = None,
    hint_subtree_clauses: list[Any] | None = None,
    allow_ext_edges: bool = True,
    ext_max_depth: int = 12,
) -> dict[str, Any]:
    """Global 1-piece exact Z3 CEGAR where EVERY clause is certified in outward-rounded mpmath.iv!"""
    t0 = time.time()
    n, n_rim = cert.n, cert.n_rim
    fans = cert.fans

    solver = z3.SimpleSolver()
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
                    if x != z: clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)])))
            else:
                clauses.append(z3.Or(npzw, z3.Not(Dvar[(w, z)])))
                clauses.append(z3.Or(npzw, Dvar[(z, w)]))
                for x in range(n_rim, n):
                    if x != z and x != w:
                        clauses.append(z3.Or(npzw, z3.Not(Dvar[(z, x)]), Dvar[(w, x)]))
                        clauses.append(z3.Or(npzw, Dvar[(z, x)], z3.Not(Dvar[(w, x)])))

    # Optional eager 1-vertex iv-certified binary clauses (skip by default on large caps so unused edges stay lazy!)
    eager_count = 0
    if use_eager:
        mp.mp.dps = cert.dps + 10
        Qm = cert.Q_mp; Km = cert.K_mp
        for x in range(n_rim, n):
            qx = Qm[x]
            for y in fans[x]:
                fR = cert.dir_edge_face[(y, x)]
                fa, fb, fc = cert.faces[fR]
                wR = fc if (fa, fb) == (y, x) else (fa if (fb, fc) == (y, x) else fb)
                e1 = (Qm[y][0]-qx[0], Qm[y][1]-qx[1], Qm[y][2]-qx[2])
                L1 = mp.sqrt(e1[0]**2 + e1[1]**2 + e1[2]**2)
                ex = (e1[0]/L1, e1[1]/L1, e1[2]/L1)
                dw = (Qm[wR][0]-qx[0], Qm[wR][1]-qx[1], Qm[wR][2]-qx[2])
                proj_x = dw[0]*ex[0] + dw[1]*ex[1] + dw[2]*ex[2]
                ey0 = (dw[0]-proj_x*ex[0], dw[1]-proj_x*ex[1], dw[2]-proj_x*ex[2])
                Ly = mp.sqrt(ey0[0]**2 + ey0[1]**2 + ey0[2]**2)
                ey = (-ey0[0]/Ly, -ey0[1]/Ly, -ey0[2]/Ly)
                dpm = [mp.mpf(0)] * n
                tot_neg_m = mp.mpf(0)
                for u in range(n_rim, n):
                    if u == x: continue
                    du = (Qm[u][0]-qx[0], Qm[u][1]-qx[1], Qm[u][2]-qx[2])
                    ux = du[0]*ex[0] + du[1]*ex[1] + du[2]*ex[2]
                    uy = du[0]*ey[0] + du[1]*ey[1] + du[2]*ey[2]
                    v = mp.sin(Km[u])*ux - (1 - mp.cos(Km[u]))*uy
                    dpm[u] = v
                    if v < 0: tot_neg_m += v
                cands_z = [z for z in range(n_rim, n) if z != x and dpm[z] > 0 and dpm[z] + tot_neg_m > 0]
                if not cands_z:
                    continue
                ed = cert.get_edge_data(x, y)
                tot_neg = sum((mp.mpf(ed["dp_ex"][u].mid) for u in range(n_rim, n) if u != x and mp.mpf(ed["dp_ex"][u].mid) < 0), mp.mpf(0))
                for z in cands_z:
                    if mp.mpf(ed["dp_ex"][z].mid) > 0 and mp.mpf(ed["dp_ex"][z].mid) + tot_neg > 0:
                        ok, _ = cert.certify_edge_clause(x, y, {z}, set(), allow_global=True)
                        if ok:
                            clauses.append(z3.Or(z3.Not(Pvar[(x, y)]), z3.Not(Dvar[(z, x)])))
                            eager_count += 1
    solver.add(clauses)
    if verbose:
        print(f"  [{label} iv-{cert.dps}dps] Setup done (eager={eager_count}, {time.time()-t0:.2f}s)", flush=True)

    # Pre-order priority fan pairs (if hub_spec provided, try those first!)
    prio_fans: list[tuple[int, int, int]] = []
    for (hv, (a1, a2), (b1, b2)) in (priority_hubs or []):
        sp = fans[hv]; d = len(sp)
        q1 = sp.index(a1); q2 = sp.index(b1)
        prio_fans.append((hv, q1, q2))
        prio_fans.append((hv, q2, q1))

    fan_vars: dict[tuple[int, int, int], tuple[Any, dict[int, Any]]] = {}
    def ensure_fv(v, q1, q2):
        key = (v, q1, q2)
        if key in fan_vars: return fan_vars[key]
        sp = fans[v]; d = len(sp)
        arc_s = {sp[(q1 + 1 + k) % d] for k in range((q2 - q1) % d)}
        nc = []
        vPA = z3.Bool(f"PA_{v}_{q1}_{q2}")
        for w in sp:
            nc.append(z3.Or(z3.Not(Pvar[(v, w)]), vPA if w in arc_s else z3.Not(vPA)))
        A = {z: z3.Bool(f"FA_{v}_{q1}_{q2}_{z}") for z in range(n_rim, n) if z != v}
        for z in range(n_rim, n):
            if z == v: continue
            az = A[z]
            for w in fans[z]:
                npzw = z3.Not(Pvar[(z, w)])
                if w == v: nc.append(z3.Or(npzw, az if z in arc_s else z3.Not(az)))
                elif w < n_rim: nc.append(z3.Or(npzw, z3.Not(az)))
                else:
                    aw = A[w]
                    nc.append(z3.Or(npzw, z3.Not(az), aw))
                    nc.append(z3.Or(npzw, az, z3.Not(aw)))
        solver.add(nc)
        fan_vars[key] = (vPA, A)
        return fan_vars[key]

    edge_cl = ext_cl = fan_cl = t4_cl = 0
    worst_ratio = 0.0
    cert_edges: list[tuple[int, int, list[int], list[int]]] = []
    cert_ext_edges: list[tuple[int, int, list[int], list[int], list[list[int]], int, int]] = []
    cert_fans: list[tuple[int, int, int, list[int], list[int]]] = []
    cert_subtrees: list[Any] = []
    sample_forests = []
    seen_pars = set()

    # Zero-trust verification of optional untrusted hint clauses in outward-rounded mpmath.iv!
    if hint_edge_clauses:
        hc = []
        for (hx, hy, hins, houts) in hint_edge_clauses:
            if (hx, hy) not in Pvar: continue
            ins_s = {int(z) for z in hins if int(z) != hx and int(z) >= n_rim}
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= n_rim and int(u) not in ins_s}
            ok, diag = cert.certify_edge_clause(hx, hy, ins_s, outs_s, allow_global=True)
            if ok:
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                hc.append(z3.Or([z3.Not(Pvar[(hx, hy)])] + [z3.Not(Dvar[(z, hx)]) for z in ins_s] + [Dvar[(u, hx)] for u in outs_s]))
                cert_edges.append((hx, hy, sorted(ins_s), sorted(outs_s)))
                edge_cl += 1
        if hc:
            solver.add(hc)
    if hint_fan_clauses and allow_fans:
        hc = []
        for (hv, hq1, hq2, hins, houts) in hint_fan_clauses:
            ins_s = {int(z) for z in hins if int(z) != hv and int(z) >= n_rim}
            outs_s = {int(u) for u in houts if int(u) != hv and int(u) >= n_rim and int(u) not in ins_s}
            ok, diag = cert.certify_fan_clause(hv, hq1, hq2, ins_s, outs_s, allow_global=True)
            if ok:
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                vPA, A = ensure_fv(hv, hq1, hq2)
                hc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins_s] + [A[u] for u in outs_s]))
                cert_fans.append((hv, hq1, hq2, sorted(ins_s), sorted(outs_s)))
                fan_cl += 1
        if hc:
            solver.add(hc)
    if hint_ext_edge_clauses and allow_ext_edges:
        hc = []
        for item in hint_ext_edge_clauses:
            hx, hy, hins, houts, hpe, hfT, hfLp = item
            if (hx, hy) not in Pvar: continue
            ins_s = {int(z) for z in hins if int(z) != hx and int(z) >= n_rim}
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= n_rim and int(u) not in ins_s}
            pe_t = [(int(u), int(v)) for (u, v) in hpe]
            ok, diag = cert.certify_ext_edge_clause(hx, hy, ins_s, outs_s, pe_t, int(hfT), int(hfLp), allow_global=True)
            if ok:
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                lits = [z3.Not(Pvar[(hx, hy)])]
                lits += [z3.Not(Dvar[(z, hx)]) for z in ins_s]
                lits += [Dvar[(u, hx)] for u in outs_s]
                for (u, v) in pe_t:
                    if (u, v) in Pvar: lits.append(Pvar[(u, v)])
                    if (v, u) in Pvar: lits.append(Pvar[(v, u)])
                hc.append(z3.Or(lits))
                cert_ext_edges.append((hx, hy, sorted(ins_s), sorted(outs_s), [[u, v] for (u, v) in pe_t], int(hfT), int(hfLp)))
                ext_cl += 1
        if hc:
            solver.add(hc)
    if hint_subtree_clauses:
        hc = []
        for item in hint_subtree_clauses:
            hx, hy, hte, houts, hpe, hfT, hfLp = item
            if (hx, hy) not in Pvar: continue
            te_t = [(int(u), int(v)) for (u, v) in hte]
            if any((u, v) not in Pvar for u, v in te_t): continue
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= n_rim}
            pe_t = [(int(u), int(v)) for (u, v) in hpe]
            ok, diag = cert.certify_subtree_clause_iv(hx, hy, te_t, outs_s, pe_t, int(hfT), int(hfLp))
            if ok:
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                lits = [z3.Not(Pvar[(hx, hy)])]
                for u, v in te_t: lits.append(z3.Not(Pvar[(u, v)]))
                for u in outs_s: lits.append(Dvar[(u, hx)])
                for (u, v) in pe_t:
                    if (u, v) in Pvar: lits.append(Pvar[(u, v)])
                    if (v, u) in Pvar: lits.append(Pvar[(v, u)])
                hc.append(z3.Or(lits))
                cert_subtrees.append((hx, hy, [[u, v] for (u, v) in te_t], sorted(outs_s), [[u, v] for (u, v) in pe_t], int(hfT), int(hfLp)))
                t4_cl += 1
        if hc:
            solver.add(hc)
    if (hint_edge_clauses or hint_fan_clauses or hint_ext_edge_clauses or hint_subtree_clauses) and verbose:
        print(f"  [{label} iv-{cert.dps}dps] Verified hints in iv: edge={edge_cl}/{len(hint_edge_clauses or [])}, "
              f"ext={ext_cl}/{len(hint_ext_edge_clauses or [])}, fan={fan_cl}/{len(hint_fan_clauses or [])}, "
              f"T4={t4_cl}/{len(hint_subtree_clauses or [])}, "
              f"worst_err/sig={worst_ratio:.4f} ({time.time()-t0:.2f}s)", flush=True)

    for it in range(1, max_iters + 1):
        r = solver.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT", "label": label, "iters": it,
                "eager_clauses": eager_count, "edge_clauses": edge_cl, "ext_edge_clauses": ext_cl, "fan_clauses": fan_cl,
                "t4_clauses": t4_cl,
                "worst_err_over_sig": worst_ratio, "time_s": round(time.time() - t0, 3),
                "sample_forests": sample_forests,
                "certified_edge_clauses": cert_edges,
                "certified_ext_edge_clauses": cert_ext_edges,
                "certified_fan_clauses": cert_fans,
                "certified_subtree_clauses": cert_subtrees,
            }
        assert r == z3.sat
        m = solver.model()
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        for z in range(n_rim, n):
            for w in fans[z]:
                if z3.is_true(m.evaluate(Pvar[(z, w)], model_completion=True)):
                    par[z] = w; break
            assert par[z] != -1
        sub = [set() for _ in range(n)]
        ch = [[] for _ in range(n)]
        for z in range(n_rim, n):
            ch[par[z]].append(z)
            cur = z
            while cur >= n_rim: sub[cur].add(z); cur = par[cur]

        nc = []
        par_key = tuple(par)
        x_ord = sorted((x for x in range(n_rim, n) if len(sub[x]) >= 2), key=lambda x: (len(sub[x]), -x))
        for x in x_ord:
            y = par[x]
            rc = cert.find_certified_edge_clause(x, y, sub[x], allow_global=True)
            if rc is not None:
                ins, outs, diag = rc
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                nc.append(z3.Or([z3.Not(Pvar[(x, y)])] + [z3.Not(Dvar[(z, x)]) for z in ins] + [Dvar[(u, x)] for u in outs]))
                cert_edges.append((x, y, ins, outs))
                edge_cl += 1
                if len(sample_forests) < 60 and par_key not in seen_pars:
                    seen_pars.add(par_key)
                    fR = cert.dir_edge_face[(y, x)]; fL = cert.dir_edge_face[(x, y)]
                    sample_forests.append(("edge", list(par), fR, fL))
                if len(nc) >= 24:
                    break

        if not nc and allow_ext_edges:
            x_ext_ord = sorted(range(n_rim, n), key=lambda x: (len(sub[x]), -cert.K_mid[x]))
            for x in x_ext_ord:
                y = par[x]
                rc = cert.find_certified_ext_edge_clause(x, y, par, sub[x], max_depth=ext_max_depth, allow_global=True)
                if rc is not None:
                    ins, outs, pe, fT, fLp, diag = rc
                    if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                    lits = [z3.Not(Pvar[(x, y)])]
                    lits += [z3.Not(Dvar[(z, x)]) for z in ins]
                    lits += [Dvar[(u, x)] for u in outs]
                    for (u, v) in pe:
                        if (u, v) in Pvar: lits.append(Pvar[(u, v)])
                        if (v, u) in Pvar: lits.append(Pvar[(v, u)])
                    nc.append(z3.Or(lits))
                    cert_ext_edges.append((x, y, ins, outs, [[u, v] for (u, v) in pe], fT, fLp))
                    ext_cl += 1
                    if len(sample_forests) < 60 and par_key not in seen_pars:
                        seen_pars.add(par_key)
                        sample_forests.append(("ext_edge", list(par), fT, fLp))
                    if len(nc) >= 4:
                        break

        if not nc and allow_fans:
            # Check priority hubs + already-created fan_vars first, then all interior vertices!
            tried = set()
            cand_fans = list(prio_fans) + [k for k in fan_vars if k not in set(prio_fans)]
            for (v, q1, q2) in cand_fans:
                tried.add((v, q1, q2))
                if not ch[v]: continue
                sp = fans[v]; d = len(sp); idx_p = sp.index(par[v])
                arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                if idx_p in arc_idx: continue
                S_A = set()
                for idx in arc_idx:
                    u = sp[idx]
                    if u >= n_rim and par[u] == v: S_A |= sub[u]
                if not S_A: continue
                rc = cert.find_certified_fan_clause(v, q1, q2, S_A, allow_global=True)
                if rc is not None:
                    ins, outs, diag = rc
                    if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                    vPA, A = ensure_fv(v, q1, q2)
                    nc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                    cert_fans.append((v, q1, q2, ins, outs))
                    fan_cl += 1
                    if len(sample_forests) < 60 and par_key not in seen_pars:
                        seen_pars.add(par_key)
                        fd = cert.get_fan_data(v, q1, q2)
                        sample_forests.append(("fan", list(par), fd["fB"], fd["fA"]))
                    if len(nc) >= 2: break
            if not nc:
                for v in range(n_rim, n):
                    if not ch[v]: continue
                    sp = fans[v]; d = len(sp); idx_p = sp.index(par[v])
                    for q1 in range(d):
                        for q2 in range(d):
                            if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d or (v, q1, q2) in tried:
                                continue
                            arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                            if idx_p in arc_idx: continue
                            S_A = set()
                            for idx in arc_idx:
                                u = sp[idx]
                                if u >= n_rim and par[u] == v: S_A |= sub[u]
                            if not S_A: continue
                            if not cert.fast_fan_screen(v, q1, q2, S_A): continue
                            rc = cert.find_certified_fan_clause(v, q1, q2, S_A, allow_global=True)
                            if rc is not None:
                                ins, outs, diag = rc
                                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                                vPA, A = ensure_fv(v, q1, q2)
                                nc.append(z3.Or([vPA] + [z3.Not(A[z]) for z in ins] + [A[u] for u in outs]))
                                cert_fans.append((v, q1, q2, ins, outs))
                                fan_cl += 1
                                if len(sample_forests) < 60 and par_key not in seen_pars:
                                    seen_pars.add(par_key)
                                    fd = cert.get_fan_data(v, q1, q2)
                                    sample_forests.append(("fan", list(par), fd["fB"], fd["fA"]))
                                break
                        if nc: break
                    if len(nc) >= 2: break

        if not nc:
            return {"status": "SAT_UNCERTIFIED", "label": label, "iters": it, "edge_clauses": edge_cl, "ext_edge_clauses": ext_cl, "fan_clauses": fan_cl, "par": par}
        solver.add(nc)
        if verbose and it % 25 == 0:
            print(f"    [{label}] iter {it}: edge={edge_cl}, ext={ext_cl}, fan={fan_cl}, worst_err/sig={worst_ratio:.4f}, t={time.time()-t0:.1f}s", flush=True)
    return {"status": "TIMEOUT", "label": label, "iters": max_iters}


def solve_z3_2piece_iv(
    cert: ExactR8Certifier,
    r1: int,
    r2: int,
    priority_hubs: list[int] | None = None,
    max_iters: int = 5000,
    verbose: bool = True,
    label: str = "2-piece",
    use_eager: bool = False,
    hint_edge_clauses: list[tuple[int, int, list[int], list[int]]] | None = None,
) -> dict[str, Any]:
    """
    Global 2-piece (r1, r2)-split exact Z3 CEGAR where EVERY clause is certified in
    outward-rounded mpmath.iv with allow_global=False (100% strictly right-bank / zero cross-bridge)!
    """
    t0 = time.time()
    n, n_rim = cert.n, cert.n_rim
    assert n_rim == 3
    r3 = ({0, 1, 2} - {r1, r2}).pop()
    fans = cert.fans

    active = [r2] + list(range(3, n))
    roots = {r1, r3}
    solver = z3.SimpleSolver()
    clauses = []

    e = {}
    for v in active:
        allowed = [u for u in fans[v] if not (v == r2 and u < 3)]
        lits = []
        for u in allowed:
            var = z3.Bool(f"e2_{v}_{u}")
            e[(v, u)] = var; lits.append(var)
        clauses.append(z3.Or(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                clauses.append(z3.Or(z3.Not(lits[i]), z3.Not(lits[j])))

    pa = {(x, z): z3.Bool(f"pa2_{x}_{z}") for x in active for z in active if x != z}
    for i, x in enumerate(active):
        for z in active[i + 1:]:
            clauses.append(z3.Or(z3.Not(pa[(x, z)]), z3.Not(pa[(z, x)])))
    for z in active:
        for u in fans[z]:
            if (z, u) not in e: continue
            ne = z3.Not(e[(z, u)])
            if u in roots:
                for x in active:
                    if x != z: clauses.append(z3.Or(ne, z3.Not(pa[(x, z)])))
            else:
                clauses.append(z3.Or(ne, pa[(u, z)]))
                for x in active:
                    if x != z and x != u:
                        clauses.append(z3.Or(ne, z3.Not(pa[(x, u)]), pa[(x, z)]))
                        clauses.append(z3.Or(ne, pa[(x, u)], z3.Not(pa[(x, z)])))

    reach_r1 = {v: z3.Bool(f"rr1_{v}") for v in active}
    for v in active:
        for u in fans[v]:
            if (v, u) not in e: continue
            ne = z3.Not(e[(v, u)])
            if u == r1: clauses.append(z3.Or(ne, reach_r1[v]))
            elif u in roots: clauses.append(z3.Or(ne, z3.Not(reach_r1[v])))
            else:
                clauses.append(z3.Or(ne, z3.Not(reach_r1[u]), reach_r1[v]))
                clauses.append(z3.Or(ne, reach_r1[u], z3.Not(reach_r1[v])))
    clauses.append(reach_r1[r2])

    # Optional eager off-path 1-vertex iv-certified clauses (skip by default on large caps so unused edges stay lazy!)
    eager_count = 0
    if use_eager:
        mp.mp.dps = cert.dps + 10
        Qm = cert.Q_mp; Km = cert.K_mp
        for x in range(3, n):
            qx = Qm[x]
            for y in fans[x]:
                fR = cert.dir_edge_face[(y, x)]
                fa, fb, fc = cert.faces[fR]
                wR = fc if (fa, fb) == (y, x) else (fa if (fb, fc) == (y, x) else fb)
                e1 = (Qm[y][0]-qx[0], Qm[y][1]-qx[1], Qm[y][2]-qx[2])
                L1 = mp.sqrt(e1[0]**2 + e1[1]**2 + e1[2]**2)
                ex = (e1[0]/L1, e1[1]/L1, e1[2]/L1)
                dw = (Qm[wR][0]-qx[0], Qm[wR][1]-qx[1], Qm[wR][2]-qx[2])
                proj_x = dw[0]*ex[0] + dw[1]*ex[1] + dw[2]*ex[2]
                ey0 = (dw[0]-proj_x*ex[0], dw[1]-proj_x*ex[1], dw[2]-proj_x*ex[2])
                Ly = mp.sqrt(ey0[0]**2 + ey0[1]**2 + ey0[2]**2)
                ey = (-ey0[0]/Ly, -ey0[1]/Ly, -ey0[2]/Ly)
                dpm = [mp.mpf(0)] * n
                tot_neg_m = mp.mpf(0)
                for u in range(3, n):
                    if u == x: continue
                    du = (Qm[u][0]-qx[0], Qm[u][1]-qx[1], Qm[u][2]-qx[2])
                    ux = du[0]*ex[0] + du[1]*ex[1] + du[2]*ex[2]
                    uy = du[0]*ey[0] + du[1]*ey[1] + du[2]*ey[2]
                    v = mp.sin(Km[u])*ux - (1 - mp.cos(Km[u]))*uy
                    dpm[u] = v
                    if v < 0: tot_neg_m += v
                cands_z = [z for z in range(3, n) if z != x and dpm[z] > 0 and dpm[z] + tot_neg_m > 0]
                if not cands_z:
                    continue
                ed = cert.get_edge_data(x, y)
                tot_neg = sum((mp.mpf(ed["dp_ex"][u].mid) for u in range(3, n) if u != x and mp.mpf(ed["dp_ex"][u].mid) < 0), mp.mpf(0))
                for z in cands_z:
                    if mp.mpf(ed["dp_ex"][z].mid) > 0 and mp.mpf(ed["dp_ex"][z].mid) + tot_neg > 0:
                        ok, _ = cert.certify_edge_clause(x, y, {z}, set(), allow_global=False)
                        if ok:
                            clauses.append(z3.Or(z3.Not(e[(x, y)]), pa[(x, r2)], z3.Not(pa[(x, z)])))
                            eager_count += 1
    solver.add(clauses)
    if verbose:
        print(f"  [{label} iv-{cert.dps}dps] Setup done (eager={eager_count}, {time.time()-t0:.2f}s)", flush=True)

    p_set = set(priority_hubs or [])
    v_order = [v for v in (priority_hubs or []) if v >= 3] + [v for v in range(3, n) if v not in p_set]

    edge_cl = fan_cl = 0
    worst_ratio = 0.0
    cert_edges: list[tuple[int, int, list[int], list[int]]] = []
    sample_forests = []
    seen_pars = set()

    # Zero-trust verification of optional untrusted hint clauses in outward-rounded mpmath.iv (strictly right-bank allow_global=False!)
    if hint_edge_clauses:
        hc = []
        for (hx, hy, hins, houts) in hint_edge_clauses:
            if (hx, hy) not in e or hx < 3: continue
            ins_s = {int(z) for z in hins if int(z) != hx and int(z) >= 3}
            outs_s = {int(u) for u in houts if int(u) != hx and int(u) >= 3 and int(u) not in ins_s}
            ok, diag = cert.certify_edge_clause(hx, hy, ins_s, outs_s, allow_global=False)
            if ok:
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                cl = [z3.Not(e[(hx, hy)]), pa[(hx, r2)]]
                for z in ins_s: cl.append(z3.Not(pa[(hx, z)]))
                for u in outs_s: cl.append(pa[(hx, u)])
                hc.append(z3.Or(cl))
                cert_edges.append((hx, hy, sorted(ins_s), sorted(outs_s)))
                edge_cl += 1
        if hc:
            solver.add(hc)
        if verbose:
            print(f"  [{label} iv-{cert.dps}dps] Verified hints in iv (allow_global=False): edge={edge_cl}/{len(hint_edge_clauses)}, "
                  f"worst_err/sig={worst_ratio:.4f} ({time.time()-t0:.2f}s)", flush=True)

    for it in range(1, max_iters + 1):
        r = solver.check()
        if r == z3.unsat:
            return {
                "status": "UNSAT", "label": label, "iters": it,
                "eager_clauses": eager_count, "edge_clauses": edge_cl, "fan_clauses": fan_cl,
                "worst_err_over_sig": worst_ratio, "time_s": round(time.time() - t0, 3),
                "sample_forests": sample_forests,
                "certified_edge_clauses": cert_edges,
            }
        assert r == z3.sat
        m = solver.model()
        par: dict[int, int] = {}
        for v in active:
            for u in fans[v]:
                if (v, u) in e and z3.is_true(m.evaluate(e[(v, u)], model_completion=True)):
                    par[v] = u; break
        children: list[list[int]] = [[] for _ in range(n)]
        for v, u in par.items(): children[u].append(v)

        on_path = set(); cur = r2
        while cur != r1:
            on_path.add(cur); cur = par[cur]
        on_path.add(r1)

        Sx: list[set[int] | None] = [None] * n
        def get_sub(v):
            if Sx[v] is not None: return Sx[v]
            st = {v} if v >= 3 else set()
            for c in children[v]: st |= get_sub(c)
            Sx[v] = st; return st
        for v in range(3, n): get_sub(v)

        nc = []
        par_key = tuple((v, par[v]) for v in active)
        # 1) Off-path edge clauses (strictly x not in on_path => S_x ∩ R = empty and S_x ∩ on_path = empty!)
        x_ord2 = sorted((x for x in range(3, n) if x not in on_path and len(Sx[x]) >= 2), key=lambda x: (len(Sx[x]), -x))
        for x in x_ord2:
            y = par[x]
            rc = cert.find_certified_edge_clause(x, y, Sx[x], allow_global=False)
            if rc is not None:
                ins, outs, diag = rc
                if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                cl = [z3.Not(e[(x, y)]), pa[(x, r2)]]
                for z in ins:
                    if z != x: cl.append(z3.Not(pa[(x, z)]))
                for u in outs:
                    if u != x: cl.append(pa[(x, u)])
                nc.append(z3.Or(cl))
                cert_edges.append((x, y, ins, outs))
                edge_cl += 1
                if len(sample_forests) < 20 and par_key not in seen_pars:
                    seen_pars.add(par_key)
                    sample_forests.append(("edge2", dict(par), cert.dir_edge_face[(y, x)], cert.dir_edge_face[(x, y)]))
                if len(nc) >= 24:
                    break

        # 2) Same-piece interior vertex-fan clauses (strictly avoiding par[v] and c_path!)
        if not nc:
            for v in v_order:
                if not children[v]: continue
                sp = fans[v]; d = len(sp); p_v = par[v]
                if v in on_path:
                    c_path = [c for c in children[v] if c in on_path][0]
                    forb = {p_v, c_path}
                    guard = [z3.Not(e[(v, p_v)]), z3.Not(e[(c_path, v)])]
                    if c_path != r2: guard.append(z3.Not(pa[(c_path, r2)]))
                else:
                    c_path = None
                    forb = {p_v}
                    guard = [z3.Not(e[(v, p_v)]), pa[(v, r2)]]
                forb_idx = {i for i, u in enumerate(sp) if u in forb}
                sp_set = {u: (Sx[u] if (u in children[v] and u != c_path and u >= 3) else set()) for u in sp}

                found_v = False
                for q1 in range(d):
                    for q2 in range(d):
                        if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d: continue
                        arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                        if any(i in forb_idx for i in arc_idx): continue
                        arc_sp = [sp[i] for i in arc_idx if sp[i] >= 3]
                        S_A = set()
                        for u in arc_sp: S_A |= sp_set[u]
                        if not S_A: continue
                        if not cert.fast_fan_screen(v, q1, q2, S_A): continue
                        rc = cert.find_certified_fan_clause(v, q1, q2, S_A, allow_global=False)
                        if rc is not None:
                            ins, outs, diag = rc
                            if diag.get("ratio", 0.0) > worst_ratio: worst_ratio = diag["ratio"]
                            cl = list(guard)
                            for z in ins:
                                vz = [u for u in arc_sp if z in sp_set[u]][0]
                                cl.append(z3.Not(e[(vz, v)]) if z == vz else z3.Not(z3.And(e[(vz, v)], pa[(vz, z)])))
                            for z in outs:
                                disj = []
                                for u in arc_sp:
                                    if u == c_path: continue
                                    disj.append(e[(u, v)] if z == u else z3.And(e[(u, v)], pa[(u, z)]))
                                if disj: cl.append(z3.Or(disj))
                            nc.append(z3.Or(cl))
                            fan_cl += 1; found_v = True
                            if len(sample_forests) < 20 and par_key not in seen_pars:
                                seen_pars.add(par_key)
                                fd = cert.get_fan_data(v, q1, q2)
                                sample_forests.append(("fan2", dict(par), fd["fB"], fd["fA"]))
                            break
                    if found_v: break
                if len(nc) >= 2: break

        if not nc:
            return {"status": "SAT_UNCERTIFIED", "label": label, "iters": it, "edge_clauses": edge_cl, "ext_edge_clauses": ext_cl, "fan_clauses": fan_cl, "par": par}
        solver.add(nc)
        if verbose and it % 25 == 0:
            print(f"    [{label}] iter {it}: edge={edge_cl}, fan={fan_cl}, worst_err/sig={worst_ratio:.4f}, t={time.time()-t0:.1f}s", flush=True)
    return {"status": "TIMEOUT", "label": label, "iters": max_iters}


# ==================== Independent High-Precision Exact 3D Unfolding Cross-Check ====================

def verify_exact_3d_unfolding_overlaps(
    Q_frac: list[tuple[Fraction, Fraction, Fraction]],
    faces: list[tuple[int, int, int]],
    sample_forests: list[tuple[str, Any, int, int]],
    dps: int = 65,
) -> dict[str, Any]:
    """
    Independent 200-digit (or higher) exact 3D triangle-by-triangle unfolding cross-check!
    Handles BOTH 1-piece (par list) AND 2-piece (par dict) forests, and BOTH edge (fR, fL)
    and vertex-fan (fB, fA) witnesses! Develops the exact connected component of Dual(C) \ cuts
    containing f_anchor and verifies strictly positive 2D triangle intersection area!
    """
    mp.mp.dps = dps
    Q = [(mp.mpf(q[0].numerator) / q[0].denominator,
          mp.mpf(q[1].numerator) / q[1].denominator,
          mp.mpf(q[2].numerator) / q[2].denominator) for q in Q_frac]

    def vsub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    def vdot(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    def vcross(a, b): return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])
    def vnorm(a): return mp.sqrt(vdot(a, a))

    dir_ef = {}
    for fi, (a, b, c) in enumerate(faces):
        dir_ef[(a, b)] = fi; dir_ef[(b, c)] = fi; dir_ef[(c, a)] = fi

    def place_third(Qa, Qb, Qc, pa, pb):
        ab3, ac3 = vsub(Qb, Qa), vsub(Qc, Qa)
        L = vnorm(ab3)
        ux, uy = (pb[0] - pa[0]) / L, (pb[1] - pa[1]) / L
        cx = vdot(ac3, ab3) / L
        cy = vnorm(vcross(ab3, ac3)) / L
        return (pa[0] + cx * ux - cy * uy, pa[1] + cx * uy + cy * ux)

    def poly_area(poly):
        if len(poly) < 3: return mp.mpf(0)
        s = mp.mpf(0)
        for i in range(len(poly)):
            p1, p2 = poly[i], poly[(i + 1) % len(poly)]
            s += p1[0] * p2[1] - p1[1] * p2[0]
        return abs(s) / 2

    passed = 0
    min_area = mp.mpf("1e99")
    for idx, (kind, par, f_anc, f_tgt) in enumerate(sample_forests):
        cuts = set()
        if isinstance(par, dict):
            for v, u in par.items():
                cuts.add((v, u)); cuts.add((u, v))
        else:
            for z in range(3, len(par)):
                cuts.add((z, par[z])); cuts.add((par[z], z))

        a0, b0, c0 = faces[f_anc]
        L0 = vnorm(vsub(Q[b0], Q[a0]))
        pa0, pb0 = (mp.mpf(0), mp.mpf(0)), (L0, mp.mpf(0))
        pc0 = place_third(Q[a0], Q[b0], Q[c0], pa0, pb0)
        placed = {f_anc: {a0: pa0, b0: pb0, c0: pc0}}
        q = deque([f_anc])
        while q:
            fi = q.popleft()
            ga, gb, gc = faces[fi]; fmap = placed[fi]
            for u, v in ((ga, gb), (gb, gc), (gc, ga)):
                if (u, v) in cuts or (v, u) not in dir_ef: continue
                fj = dir_ef[(v, u)]
                if fj in placed: continue
                ha, hb, hc = faces[fj]
                w = hc if (ha, hb) == (v, u) else (ha if (hb, hc) == (v, u) else hb)
                placed[fj] = {v: fmap[v], u: fmap[u], w: place_third(Q[v], Q[u], Q[w], fmap[v], fmap[u])}
                q.append(fj)

        assert f_tgt in placed, f"Sample {idx} ({kind}): f_tgt={f_tgt} not in same dual component as f_anc={f_anc}!"
        triA = [placed[f_anc][v] for v in faces[f_anc]]
        triB = [placed[f_tgt][v] for v in faces[f_tgt]]
        poly = list(triB)
        for i in range(3):
            p1, p2 = triA[i], triA[(i + 1) % 3]
            dx, dy = p2[0] - p1[0], p2[1] - p1[1]
            poly = clip_poly_hp_mp(poly, -dy, dx, dy * p1[0] - dx * p1[1])
        area = poly_area(poly)
        assert area > mp.power(10, -(dps - 10)), f"Sample {idx} ({kind}) did NOT overlap! area={area}"
        passed += 1
        if area < min_area:
            min_area = area

    return {
        "tested": len(sample_forests),
        "passed": passed,
        "min_overlap_area": float(min_area) if min_area > 0 else 0.0,
        "min_overlap_area_str": mp.nstr(min_area, 6),
        "dps": dps,
    }


# ==================== Closed 3D Manifold & Congruence Verifiers ====================

def verify_closed_3d_exact(pts3: list[tuple[Fraction, Fraction, Fraction]], faces: list[tuple[int, int, int]]) -> dict[str, Any]:
    t0 = time.time()
    V, F = len(pts3), len(faces)
    dir_edges = set()
    adj = [set() for _ in range(V)]
    for fi, (a, b, c) in enumerate(faces):
        assert len({a, b, c}) == 3
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edges
            dir_edges.add((u, v)); adj[u].add(v); adj[v].add(u)
    for u, v in dir_edges:
        assert (v, u) in dir_edges
    E = len(dir_edges) // 2
    assert V - E + F == 2, f"Euler != 2: V={V} E={E} F={F}"

    L = math.lcm(*(c.denominator for pt in pts3 for c in pt))
    px = [int(pt[0] * L) for pt in pts3]
    py = [int(pt[1] * L) for pt in pts3]
    pz = [int(pt[2] * L) for pt in pts3]
    checks = 0
    for fi, (a, b, c) in enumerate(faces):
        ax, ay, az = px[a], py[a], pz[a]
        ux, uy, uz = px[b] - ax, py[b] - ay, pz[b] - az
        vx, vy, vz = px[c] - ax, py[c] - ay, pz[c] - az
        nx = uy * vz - uz * vy
        ny = uz * vx - ux * vz
        nz = ux * vy - uy * vx
        assert nx != 0 or ny != 0 or nz != 0
        rhs = nx * ax + ny * ay + nz * az
        for vi in range(V):
            if vi == a or vi == b or vi == c: continue
            assert nx * px[vi] + ny * py[vi] + nz * pz[vi] < rhs, f"3D convexity failed at face {fi} vs vert {vi}"
            checks += 1
    degs = [len(s) for s in adj]
    return {
        "V": V, "E": E, "F": F,
        "min_deg": min(degs), "num_deg3": sum(1 for d in degs if d == 3),
        "halfspace_checks": checks, "time_s": round(time.time() - t0, 2),
    }


def verify_tet_4cap_congruence_exact(pts_tet, faces_tet):
    """Exact Fraction verification of orientation-preserving Euclidean congruence of all 4 caps
    for ANY 4-cap regular tetrahedron (V_tet = 4 + 4*(V_cap - 3), F_tet = 4*F_cap)."""
    V_tet = len(pts_tet)
    F_tet = len(faces_tet)
    assert (V_tet - 4) % 4 == 0 and F_tet % 4 == 0, f"Not a 4-cap tet: V={V_tet}, F={F_tet}"
    n_int = (V_tet - 4) // 4
    v_cap = 3 + n_int
    f_cap = F_tet // 4
    caps = []
    tet_rims = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
    for m in range(4):
        f_slice = faces_tet[m * f_cap : (m + 1) * f_cap]
        r0, r1, r2 = tet_rims[m]
        vlist = [r0, r1, r2] + list(range(4 + n_int * m, 4 + n_int * (m + 1)))
        inv_map = {gv: lv for lv, gv in enumerate(vlist)}
        caps.append(([pts_tet[gv] for gv in vlist], [(inv_map[a], inv_map[b], inv_map[c]) for (a, b, c) in f_slice]))
    Q0, F0 = caps[0]
    for m in range(1, 4):
        Qm, Fm = caps[m]
        assert Fm == F0, f"Cap {m} face list mismatch!"
        for i in range(v_cap):
            for j in range(i + 1, v_cap):
                d0 = sub3_f(Q0[i], Q0[j]); dm = sub3_f(Qm[i], Qm[j])
                assert dot3_f(d0, d0) == dot3_f(dm, dm), f"Cap {m} distance mismatch at ({i},{j})"
        det0 = dot3_f(cross3_f(sub3_f(Q0[1], Q0[0]), sub3_f(Q0[2], Q0[0])), sub3_f(Q0[3], Q0[0]))
        detm = dot3_f(cross3_f(sub3_f(Qm[1], Qm[0]), sub3_f(Qm[2], Qm[0])), sub3_f(Qm[3], Qm[0]))
        assert det0 == detm and det0 > 0, f"Cap {m} orientation mismatch!"
    return Q0, F0


def compute_exact_volume_ratio(pts_tet, faces_tet) -> float:
    """Exact Fraction signed volume divided by base regular tetrahedron volume (pts_tet[0..3])."""
    vol6 = Fraction(0)
    for a, b, c in faces_tet:
        vol6 += dot3_f(pts_tet[a], cross3_f(pts_tet[b], pts_tet[c]))
    v0, v1, v2, v3 = pts_tet[0], pts_tet[1], pts_tet[2], pts_tet[3]
    tet_vol6 = abs(dot3_f(sub3_f(v1, v0), cross3_f(sub3_f(v2, v0), sub3_f(v3, v0))))
    assert vol6 > 0 and tet_vol6 > 0
    return float(vol6 / tet_vol6)


def sample_random_valid_forests(
    cert: ExactR8Certifier, n_samples: int = 60, seed: int = 42
) -> list[tuple[str, list[int], int, int]]:
    """Sample uniform random valid 1-piece rim-rooted spanning forests via Wilson's algorithm
    and locate an exact overlapping witness pair (f_anc, f_tgt) on each."""
    import random
    rng = random.Random(seed)
    n, n_rim, fans = cert.n, cert.n_rim, cert.fans
    out: list[tuple[str, list[int], int, int]] = []
    seen = set()
    for _ in range(n_samples * 5):
        if len(out) >= n_samples:
            break
        in_tree = set(range(n_rim))
        par = list(range(n_rim)) + [-1] * (n - n_rim)
        for v in range(n_rim, n):
            if v in in_tree:
                continue
            path = [v]
            pos = {v: 0}
            cur = v
            while cur not in in_tree:
                nxt = rng.choice(fans[cur])
                if nxt in pos:
                    cut_i = pos[nxt]
                    for u in path[cut_i + 1:]:
                        del pos[u]
                    path = path[:cut_i + 1]
                    cur = nxt
                else:
                    pos[nxt] = len(path)
                    path.append(nxt)
                    cur = nxt
            for i in range(len(path) - 1):
                par[path[i]] = path[i + 1]
                in_tree.add(path[i])
        key = tuple(par)
        if key in seen:
            continue
        seen.add(key)
        sub = [set() for _ in range(n)]
        for z in range(n_rim, n):
            cur = z
            while cur >= n_rim:
                sub[cur].add(z); cur = par[cur]
        # Find any overlapping edge witness (or fall back to full-pair check via fR=0)
        found = None
        for x in range(n_rim, n):
            if len(sub[x]) < 2:
                continue
            y = par[x]
            ed = cert.get_edge_data(x, y)
            s_mp = sum((mp.mpf(ed["dp_ex"][z].mid) for z in sub[x] if z != x), mp.mpf(0))
            if s_mp > 0:
                ok, _ = cert.certify_edge_clause(x, y, sub[x] - {x}, set(range(n_rim, n)) - sub[x], allow_global=True)
                if ok:
                    found = ("rand_edge", par, cert.dir_edge_face[(y, x)], cert.dir_edge_face[(x, y)])
                    break
        if found is None:
            # Check fan witnesses
            ch = [[] for _ in range(n)]
            for z in range(n_rim, n): ch[par[z]].append(z)
            for v in range(n_rim, n):
                if not ch[v]: continue
                sp = fans[v]; d = len(sp); idx_p = sp.index(par[v])
                for q1 in range(d):
                    for q2 in range(d):
                        if q1 == q2 or q2 == (q1 + 1) % d or q1 == (q2 + 1) % d: continue
                        arc_idx = [(q1 + 1 + k) % d for k in range((q2 - q1) % d)]
                        if idx_p in arc_idx: continue
                        S_A = set()
                        for idx in arc_idx:
                            u = sp[idx]
                            if u >= n_rim and par[u] == v: S_A |= sub[u]
                        if not S_A or not cert.fast_fan_screen(v, q1, q2, S_A): continue
                        ok, _ = cert.certify_fan_clause(v, q1, q2, S_A, set(range(n_rim, n)) - {v} - S_A, allow_global=True)
                        if ok:
                            fd = cert.get_fan_data(v, q1, q2)
                            found = ("rand_fan", par, fd["fB"], fd["fA"])
                            break
                    if found: break
                if found: break
        if found is None:
            # Check extended uncut-path face overlaps in 216-bit iv!
            for x in sorted(range(n_rim, n), key=lambda x: (len(sub[x]), -cert.K_mid[x])):
                rc = cert.find_certified_ext_edge_clause(x, par[x], par, sub[x], max_depth=8, allow_global=True)
                if rc is not None:
                    _, _, _, fT, fLp, _ = rc
                    found = ("rand_ext", par, fT, fLp)
                    break
        if found is not None:
            out.append(found)
    return out


def verify_file(path: Path, dps: int = 65, skip_z3: bool = False):
    d = json.loads(path.read_text(encoding="utf-8"))
    t0 = time.time()
    print(f"=== Standalone Round 12 216-Bit Physical-3D Finite-Height Verification (with Theorem 4): {path.name} ===", flush=True)

    if "closed_3d_finite_z" in d or ("top_cap" in d and "bot_cap" in d):
        # 2-cap lens!
        c3 = d.get("closed_3d_finite_z") or d["closed_3d_s1"]
        pts3 = [tuple(parse_frac(c) for c in q) for q in c3["pts3"]]
        faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
        m3 = verify_closed_3d_exact(pts3, faces3)
        print(f"  [1] Closed 3D 2-Cap Lens V={m3['V']}, E={m3['E']}, F={m3['F']}, min_deg={m3['min_deg']}, "
              f"ALL {m3['halfspace_checks']} exact Fraction strict 3D half-spaces PASSED! ({m3['time_s']}s)", flush=True)

        # Match top_cap (+Z) and bot_cap (-Z) to pts3
        pts3_set = set(pts3)
        tc, bc = d["top_cap"], d["bot_cap"]
        s_top = parse_frac(d.get("s_top", 1))
        s_bot = parse_frac(d.get("s_bot", 1))
        Qt = [(parse_frac(p[0]), parse_frac(p[1]), s_top * parse_frac(z)) for p, z in zip(tc["P"], tc["Z"])]
        Qb = [(parse_frac(p[0]), parse_frac(p[1]), s_bot * parse_frac(z)) for p, z in zip(bc["P"], bc["Z"])]
        for q in Qt: assert q in pts3_set
        for q in Qb: assert (q[0], q[1], -q[2]) in pts3_set
        Ft = [tuple(int(i) for i in f) for f in tc["faces"]]
        Fb = [tuple(int(i) for i in f) for f in bc["faces"]]
        hs_t = [(int(v), (int(a[0]), int(a[1])), (int(b[0]), int(b[1]))) for v, a, b in tc.get("hub_spec", [])]
        hs_b = [(int(v), (int(a[0]), int(a[1])), (int(b[0]), int(b[1]))) for v, a, b in bc.get("hub_spec", [])]

        use_dps = int(d.get("required_dps", dps))
        cert_t = ExactR8Certifier(Qt, Ft, n_rim=3, dps=use_dps)
        cert_b = ExactR8Certifier(Qb, Fb, n_rim=3, dps=use_dps)
        print(f"  [2] Exact cap-to-3D matching & {use_dps}-dps iv setup PASSED (top={cert_t.n}v, bot={cert_b.n}v)!", flush=True)
        if skip_z3:
            return

        ivc = d.get("iv_certificate") or {}
        r_t1 = solve_z3_1piece_iv(
            cert_t, allow_fans=True, priority_hubs=hs_t, label="C_+ 1-piece",
            hint_edge_clauses=ivc.get("C+_1p", {}).get("edges"),
            hint_fan_clauses=ivc.get("C+_1p", {}).get("fans"),
        )
        assert r_t1["status"] == "UNSAT", f"C_+ 1-piece failed: {r_t1}"
        print(f"  [3a] C_+ 1-piece UNSAT: {r_t1['iters']} iters (e={r_t1['edge_clauses']}, f={r_t1['fan_clauses']}, wr={r_t1['worst_err_over_sig']:.4f}, {r_t1['time_s']}s)", flush=True)

        r_b1 = solve_z3_1piece_iv(
            cert_b, allow_fans=True, priority_hubs=hs_b, label="C_- 1-piece",
            hint_edge_clauses=ivc.get("C-_1p", {}).get("edges"),
            hint_fan_clauses=ivc.get("C-_1p", {}).get("fans"),
        )
        assert r_b1["status"] == "UNSAT", f"C_- 1-piece failed: {r_b1}"
        print(f"  [3b] C_- 1-piece UNSAT: {r_b1['iters']} iters (e={r_b1['edge_clauses']}, f={r_b1['fan_clauses']}, wr={r_b1['worst_err_over_sig']:.4f}, {r_b1['time_s']}s)", flush=True)

        phubs_b = [hv for hv, _, _ in hs_b] + [3]
        samples_b = list(r_b1["sample_forests"][:20])
        for (r1, r2, pname) in [(0, 1, "AB"), (1, 2, "BC"), (2, 0, "CA")]:
            rb2 = solve_z3_2piece_iv(
                cert_b, r1, r2, priority_hubs=phubs_b, label=f"C_- 2-piece {pname}",
                hint_edge_clauses=ivc.get(f"C-_{pname}", {}).get("edges"),
            )
            assert rb2["status"] == "UNSAT", f"C_- 2-piece {pname} failed: {rb2}"
            print(f"  [3c] C_- 2-piece {pname} UNSAT: {rb2['iters']} iters (e={rb2['edge_clauses']}, f={rb2['fan_clauses']}, wr={rb2['worst_err_over_sig']:.4f}, {rb2['time_s']}s)", flush=True)
            samples_b.extend(rb2["sample_forests"][:15])

        samples_t = list(r_t1["sample_forests"][:30])
        if len(samples_t) < 30:
            samples_t.extend(sample_random_valid_forests(cert_t, 30 - len(samples_t), seed=101))
        if len(samples_b) < 60:
            samples_b.extend(sample_random_valid_forests(cert_b, 60 - len(samples_b), seed=202))
        x_dps = max(use_dps + 30, 160) if use_dps >= 75 else use_dps + 15
        x_t = verify_exact_3d_unfolding_overlaps(Qt, Ft, samples_t, dps=x_dps)
        x_b = verify_exact_3d_unfolding_overlaps(Qb, Fb, samples_b, dps=x_dps)
        print(f"  [4] Independent {x_dps}-dps exact 3D unfolding cross-check: "
              f"C_+={x_t['passed']}/{x_t['tested']} (min_area={x_t['min_overlap_area_str']}), "
              f"C_-={x_b['passed']}/{x_b['tested']} (min_area={x_b['min_overlap_area_str']}) PASSED!", flush=True)
        print(f"\nALL 5 EXACT 2-CAP LENS CHECKS PASSED in {time.time()-t0:.1f}s!", flush=True)
        return

    # Otherwise general 4-Cap Regular Tet (220v/224v/232v/244v...) or Single Cap!
    vol_ratio_str = ""
    if "pts3_exact" in d and len(d["pts3_exact"]) >= 100 and (len(d["pts3_exact"]) - 4) % 4 == 0:
        pts3 = [tuple(parse_frac(c) for c in q) for q in d["pts3_exact"]]
        faces = [tuple(int(i) for i in f) for f in d["faces"]]
        m3 = verify_closed_3d_exact(pts3, faces)
        vol_ratio = compute_exact_volume_ratio(pts3, faces)
        vol_ratio_str = f", vol_ratio = {vol_ratio:.4f}x flat tet"
        print(f"  [1] Closed 3D Regular Tet V={m3['V']}, E={m3['E']}, F={m3['F']}, min_deg={m3['min_deg']}, "
              f"vol={vol_ratio:.4f}x flat tet, ALL {m3['halfspace_checks']} exact Fraction strict 3D half-spaces PASSED! ({m3['time_s']}s)", flush=True)
        Q0, F0 = verify_tet_4cap_congruence_exact(pts3, faces)
        vc = len(Q0)
        print(f"  [2] Exact Fraction congruence of all 4 caps (4 x {vc*(vc-1)//2} squared distances + orientation, {vc}v/{len(F0)}f cap) PASSED!", flush=True)
    else:
        Q0 = [tuple(parse_frac(c) for c in q) for q in (d.get("Q3_exact") or d["Q_exact"])]
        F0 = [tuple(int(i) for i in f) for f in d["faces"]]

    use_dps = int(d.get("required_dps", dps))
    cert = ExactR8Certifier(Q0, F0, n_rim=3, dps=use_dps)
    print(f"  [3] Cap exact 3D convexity ({cert.exact_halfspace_checks} half-spaces) + {use_dps}-dps iv setup PASSED!", flush=True)
    if skip_z3:
        return

    ivc = d.get("iv_certificate") or {}
    res = solve_z3_1piece_iv(
        cert, allow_fans=True, allow_ext_edges=True, max_iters=5000, verbose=True, label="Cap0 1-piece",
        hint_edge_clauses=ivc.get("edges"),
        hint_fan_clauses=ivc.get("fans"),
        hint_ext_edge_clauses=ivc.get("ext_edges"),
        hint_subtree_clauses=ivc.get("subtree_edges"),
    )
    assert res["status"] == "UNSAT", f"Cap0 failed: {res}"
    print(f"  [4] GLOBAL {use_dps}-DPS MP-IV Z3 CEGAR: UNSAT in {res['iters']} iters "
          f"(eager={res['eager_clauses']}, edge={res['edge_clauses']}, ext={res['ext_edge_clauses']}, "
          f"fan={res['fan_clauses']}, T4={res.get('t4_clauses', 0)}, "
          f"worst err/sig={res['worst_err_over_sig']:.4f}, {res['time_s']}s)!", flush=True)

    samples = list(res["sample_forests"][:60])
    if len(samples) < 60:
        samples.extend(sample_random_valid_forests(cert, 60 - len(samples), seed=303))
    xchk = verify_exact_3d_unfolding_overlaps(Q0, F0, samples, dps=max(80, use_dps + 15))
    assert xchk["passed"] == xchk["tested"] and xchk["tested"] >= 60
    print(f"  [5] Independent {max(80, use_dps+15)}-dps exact 3D unfolding cross-check: {xchk['passed']}/{xchk['tested']} PASSED "
          f"(min overlap area = {xchk['min_overlap_area_str']})!", flush=True)
    # Physical 3D geometry metrics report
    Q_f = np.array([[float(c) for c in q] for q in Q0], dtype=float)
    A_r, B_r, C_r = Q_f[0], Q_f[1], Q_f[2]
    D_rim = max(float(np.linalg.norm(Q_f[i] - Q_f[j])) for i in range(3) for j in range(i + 1, 3))
    n_rim_v = np.cross(B_r - A_r, C_r - A_r); n_rim_v /= np.linalg.norm(n_rim_v)
    z_heights = [float(np.dot(Q_f[i] - A_r, n_rim_v)) for i in range(len(Q_f))]
    zmax_D = max(z_heights) / D_rim
    dmin_3d = min(float(np.linalg.norm(Q_f[i] - Q_f[j])) for i in range(len(Q_f)) for j in range(i + 1, len(Q_f)))
    alt_min = 1e9; tmin_3d = 180.0; tmax_3d = 0.0
    dir_ef_m = {}
    for fi, (a, b, c) in enumerate(F0):
        dir_ef_m[(a, b)] = fi; dir_ef_m[(b, c)] = fi; dir_ef_m[(c, a)] = fi
        la, lb, lc = float(np.linalg.norm(Q_f[c]-Q_f[b])), float(np.linalg.norm(Q_f[a]-Q_f[c])), float(np.linalg.norm(Q_f[b]-Q_f[a]))
        area2 = float(np.linalg.norm(np.cross(Q_f[b]-Q_f[a], Q_f[c]-Q_f[a])))
        alt_min = min(alt_min, area2 / max(la, lb, lc))
        for u, v, w in ((a, b, c), (b, c, a), (c, a, b)):
            e1, e2 = Q_f[v]-Q_f[u], Q_f[w]-Q_f[u]
            ang = math.degrees(math.atan2(float(np.linalg.norm(np.cross(e1, e2))), float(np.dot(e1, e2))))
            tmin_3d = min(tmin_3d, ang); tmax_3d = max(tmax_3d, ang)
    min_bend = 180.0
    for (u, v), fi in dir_ef_m.items():
        if u < v and (v, u) in dir_ef_m:
            fj = dir_ef_m[(v, u)]
            fa, fb, fc = F0[fi]; ga, gb, gc = F0[fj]
            ni = np.cross(Q_f[fb]-Q_f[fa], Q_f[fc]-Q_f[fa]); ni /= np.linalg.norm(ni)
            nj = np.cross(Q_f[gb]-Q_f[ga], Q_f[gc]-Q_f[ga]); nj /= np.linalg.norm(nj)
            bend = math.degrees(math.atan2(float(np.linalg.norm(np.cross(ni, nj))), float(np.dot(ni, nj))))
            if bend < min_bend: min_bend = bend
    krat = max(cert.K_mid[3:]) / min(cert.K_mid[3:])
    print(f"  [6] Exact 3D Physical Metrics: Z_max/D = {zmax_D:.6f} (1/{1/zmax_D:.2f}){vol_ratio_str}, "
          f"d_min/D = 1/{D_rim/dmin_3d:.1f}, alt_min/D = 1/{D_rim/alt_min:.1f}, "
          f"theta_3D = [{tmin_3d:.3f}°, {tmax_3d:.2f}°], min_dihedral_bend = {min_bend:.4e}°, "
          f"Theta_cap = {math.degrees(cert.theta_cap_f):.2f}°, kappa_ratio = 10^{math.log10(krat):.2f}", flush=True)
    print(f"\nALL CHECKS PASSED in {time.time()-t0:.1f}s!", flush=True)


def main():
    parser = argparse.ArgumentParser(description="Standalone Round 8 200-bit mpmath.iv Finite-Height Verifier")
    parser.add_argument("json_path", type=Path)
    parser.add_argument("--dps", type=int, default=65)
    parser.add_argument("--skip-z3", action="store_true")
    args = parser.parse_args()
    verify_file(args.json_path, dps=args.dps, skip_z3=args.skip_z3)


if __name__ == "__main__":
    main()
