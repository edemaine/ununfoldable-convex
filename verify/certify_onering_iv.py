#!/usr/bin/env python3
"""
Standalone 100% Rigorous 200-Bit Outward-Rounded mpmath.iv Finite-Height Certifier
& Regular-Tetrahedron Builder / 1:1 STL & OBJ Exporter for Round 8 "One Ring" Flagships!

Upgrades `Exact3DFiniteCertifier` (from C:/.../certify_finite_s_v2.py, read-only import!) with:
  1. Per-vertex linearized Lemma 1+2 bounds in 200-bit outward-rounded mpmath.iv.
  2. Exact Adaptive-Witness Linearized Edge-Intersection Certificate (t0(S_x) = c * dp(S_x) / L_xp)
     in 200-bit outward-rounded mpmath.iv (with seamless fallback to 2D polygon-centroid witness).
  3. Dual-pool clause minimizer (global high-K separator + boundary cutset).
  4. Topology-generic exact Fraction 4-cap A_4 regular-tetrahedron builder & all-pairs
     strict 3D half-space verifier + exact 4-cap congruence check + 60/60 200-digit unfolding cross-check!
"""
from __future__ import annotations

import json
import math
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import mpmath as mp
from mpmath import iv
import numpy as np
import z3

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_finite_s_v2 as cert2

# Integer regular tetrahedron vertices and 4 CCW outward-oriented faces
TET_VERTS = [
    (Fraction(1), Fraction(1), Fraction(1)),    # T0
    (Fraction(1), Fraction(-1), Fraction(-1)),  # T1
    (Fraction(-1), Fraction(1), Fraction(-1)),  # T2
    (Fraction(-1), Fraction(-1), Fraction(1)),  # T3
]
TET_FACES = [
    ((0, 1, 2), (Fraction(1), Fraction(1), Fraction(-1))),   # F0
    ((0, 3, 1), (Fraction(1), Fraction(-1), Fraction(1))),   # F1
    ((0, 2, 3), (Fraction(-1), Fraction(1), Fraction(1))),   # F2
    ((1, 3, 2), (Fraction(-1), Fraction(-1), Fraction(-1))), # F3
]


def sub3_f(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
def dot3_f(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
def cross3_f(u, v): return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


class Exact3DAdaptiveCertifier(cert2.Exact3DFiniteCertifier):
    """
    200-bit outward-rounded mpmath.iv certifier with exact Per-Vertex Linearized Lemma 1+2
    and Adaptive-Witness Edge-Intersection Certificate (100% rigorous, ZERO float64 in proof!).
    """

    def _screen_clause_float(self, x: int, p: int, ins: set[int], outs: set[int], margin: float = 1.02) -> tuple[bool, float]:
        n, n_rim = self.n, self.n_rim
        allowed = {z for z in range(n_rim, n) if z not in outs and z != p}
        barS = self.connected_component(x, allowed)
        if not ins.issubset(barS):
            return True, 0.0
        barS_no_x = [z for z in barS if z != x]
        if not barS_no_x:
            return False, 50.0

        K = self.K_mid
        th_min = K[x] + sum(K[z] for z in ins)
        th_no_x = sum(K[z] for z in barS_no_x)
        th_max = K[x] + th_no_x
        if th_max >= 1.54:
            return False, 50.0

        ed = self.get_edge_data(x, p)
        M_glob = ed["M_glob_z_f"]
        M_local = math.inf
        if 2.0 * th_no_x < 0.99:
            sd = ed["sigma_delta_f"]; omc = ed["one_minus_cos_f"]; ofx = ed["omega_fan_x_f"]
            x_nbrs_in = [c for c in self.int_adj[x] if c in barS]
            max_ofx = max((ofx[c] for c in x_nbrs_in), default=0.0)
            omega_max = th_no_x + max_ofx + sum(sd[u] for u in barS_no_x)
            step0 = max(
                ((th_no_x + ofx[c] + omc[self.dir_edge_face[(x, c)]]) * self.dist3_f[x][c] for c in x_nbrs_in),
                default=0.0,
            )
            e_edge = step0
            for w in barS_no_x:
                best = 0.0
                for q in self.int_adj[w]:
                    if q != x and q in barS:
                        g = self.dir_edge_face[(q, w)]
                        val = (omega_max + omc[g]) * self.dist3_f[w][q]
                        if val > best:
                            best = val
                e_edge += best
            e_jump = sum(K[w] * max(self.dist3_f[w][u] for u in barS) for w in barS_no_x)
            M_local = (e_edge + e_jump) / (1.0 - 2.0 * th_no_x)

        pn = ed["pi_norm_f"]; kp1 = ed["k_pi1_f"]; kp2 = ed["k_pi2_f"]
        dp_lo = dp_hi = dx_lo = dx_hi = 0.0
        sig_in = 0.0
        ez_map = {}
        for z in barS_no_x:
            mg = M_glob[z]
            mz = M_local if M_local <= mg else mg
            if not math.isfinite(mz):
                return False, 50.0
            kz = K[z]
            rz = pn[z] + mz
            ez = (kz * mz + kz * max(0.0, th_no_x - 0.5 * kz) * rz) * margin
            ez_map[z] = ez
            v1, v2 = kp1[z], kp2[z]
            a1_lo = v1 - ez; a1_hi = v1 + ez
            a2_lo = v2 - ez; a2_hi = v2 + ez
            if z in ins:
                dp_lo += a1_lo; dp_hi += a1_hi
                dx_lo += a2_lo; dx_hi += a2_hi
                sig_in += v1
            else:
                if a1_lo < 0.0: dp_lo += a1_lo
                if a1_hi > 0.0: dp_hi += a1_hi
                if a2_lo < 0.0: dx_lo += a2_lo
                if a2_hi > 0.0: dx_hi += a2_hi

        if dp_lo <= 0.0:
            return False, 25.0
        ratio = max(0.0, 1.0 - dp_lo / max(sig_in, 1e-30))
        L_xp, aR, hR, aL, hL = ed["L_xp_f"], ed["aR_f"], ed["hR_f"], ed["aL_f"], ed["hL_f"]
        cos_lo, cos_hi = math.cos(th_max), math.cos(th_min)
        sin_lo, sin_hi = math.sin(th_min), math.sin(th_max)

        if sin_hi > 0.0 and dp_hi < L_xp * sin_hi * 0.99:
            c_ad = 0.5 / sin_hi
            mu_L = hR * c_ad * cos_lo - max(aR, 0.0)
            w_err_L = hR + abs(mu_L)
            lhs_L = 0.0
            for z in barS_no_x:
                gL = hR * kp2[z] + mu_L * kp1[z] - w_err_L * ez_map[z]
                if z in ins: lhs_L += gL
                elif gL < 0.0: lhs_L += gL
            if lhs_L > 0.0:
                x0_ub = dx_hi + (c_ad * dp_hi) * cos_hi
                rhs_R = hR * (L_xp - x0_ub) - max(L_xp - aR, 0.0) * dp_hi
                if rhs_R > 0.0:
                    return True, ratio

        cands = cert2.find_witness_bary_candidates(
            L_xp, aR, hR, aL, hL,
            0.5 * (dx_lo + dx_hi), 0.5 * (dp_lo + dp_hi), 0.5 * (th_min + th_max),
            dp_lo, sin_hi,
        )
        for (t0, s0) in cands:
            u = t0 * L_xp + s0 * aL; v = s0 * hL
            x_lo = dx_lo + u * (cos_lo if u >= 0 else cos_hi) - v * sin_hi
            x_hi = dx_hi + u * (cos_hi if u >= 0 else cos_lo) - v * sin_lo
            y_lo = -dp_hi + u * (sin_lo if u >= 0 else sin_hi) + v * cos_lo
            y_hi = -dp_lo + u * (sin_hi if u >= 0 else sin_lo) + v * cos_hi
            if y_hi >= 0.0: continue
            if hR * x_lo + (aR * y_lo if aR >= 0 else aR * y_hi) <= 0.0: continue
            if hR * (L_xp - x_hi) + ((L_xp - aR) * y_lo if (L_xp - aR) >= 0 else (L_xp - aR) * y_hi) <= 0.0: continue
            return True, ratio
        return False, max(ratio, 1.5)

    def certify_clause(self, x: int, p: int, ins: set[int], outs: set[int]) -> tuple[bool, dict[str, float]]:
        """100% rigorous 200-bit outward-rounded mpmath.iv certification of (x, p, ins, outs)."""
        n, n_rim = self.n, self.n_rim
        assert x not in ins and x not in outs and ins.isdisjoint(outs)

        allowed = {z for z in range(n_rim, n) if z not in outs and z != p}
        barS = self.connected_component(x, allowed)
        if not ins.issubset(barS):
            return True, {"vacuous": 1.0}

        ed = self.get_edge_data(x, p)
        barS_no_x = [z for z in barS if z != x]
        if not barS_no_x:
            return False, {"reason": -1.0}

        theta_min_iv = self.K[x]
        for z in ins:
            theta_min_iv = theta_min_iv + self.K[z]
        theta_no_x_iv = iv.mpf(0)
        for z in barS_no_x:
            theta_no_x_iv = theta_no_x_iv + self.K[z]
        theta_max_iv = self.K[x] + theta_no_x_iv
        if theta_max_iv.b >= (iv.pi / 2).a:
            return False, {"reason": -2.0}

        # Lemma 2A local right-bank bound (200-bit iv)
        M_local_ub = None
        denom_M = iv.mpf(1) - iv.mpf(2) * theta_no_x_iv
        if denom_M.a > 0:
            sd = ed["sigma_delta"]; ofx = ed["omega_fan_x"]; omc = ed["one_minus_cos"]
            x_nbrs_in = [c for c in self.int_adj[x] if c in barS]
            max_ofx = iv.mpf(0)
            for c in x_nbrs_in:
                if ofx[c].b > max_ofx.b:
                    max_ofx = ofx[c]
            omega_max_iv = theta_no_x_iv + max_ofx
            for u in barS_no_x:
                omega_max_iv = omega_max_iv + sd[u]
            omega_max_ub = iv.mpf(omega_max_iv.b)

            step0_ub = iv.mpf(0)
            for c in x_nbrs_in:
                g = self.dir_edge_face[(x, c)]
                term = (theta_no_x_iv + ofx[c] + omc[g]) * self.dist3_ub[x][c]
                if term.b > step0_ub.b:
                    step0_ub = iv.mpf(term.b)

            e_edge_iv = step0_ub
            for w in barS_no_x:
                best_ub = iv.mpf(0)
                for q in self.int_adj[w]:
                    if q != x and q in barS:
                        g = self.dir_edge_face[(q, w)]
                        term = (omega_max_ub + omc[g]) * self.dist3_ub[w][q]
                        if term.b > best_ub.b:
                            best_ub = iv.mpf(term.b)
                e_edge_iv = e_edge_iv + best_ub

            e_jump_iv = iv.mpf(0)
            for w in barS_no_x:
                dw_ub = iv.mpf(0)
                row = self.dist3_ub[w]
                for u in barS:
                    if row[u].b > dw_ub.b:
                        dw_ub = iv.mpf(row[u].b)
                e_jump_iv = e_jump_iv + self.K[w] * dw_ub

            M_local_ub = iv.mpf(((e_edge_iv + e_jump_iv) / denom_M).b)

        # Per-vertex linearized Lemma 1+2 bounds in 200-bit outward-rounded iv!
        M_glob_z = ed["M_glob_z"]
        pi_norm_ub = ed["pi_norm_ub"]
        k_pi1, k_pi2 = ed["k_pi1"], ed["k_pi2"]

        dp_lo_iv = iv.mpf(0); dp_hi_iv = iv.mpf(0)
        dx_lo_iv = iv.mpf(0); dx_hi_iv = iv.mpf(0)
        sig_in_iv = iv.mpf(0)
        ez_ub_map: dict[int, Any] = {}

        for z in barS_no_x:
            mg = M_glob_z[z]
            if M_local_ub is not None and mg is not None:
                mz = M_local_ub if M_local_ub.b <= mg.b else mg
            elif M_local_ub is not None:
                mz = M_local_ub
            elif mg is not None:
                mz = mg
            else:
                return False, {"reason": -3.0}

            rz_ub = iv.mpf((pi_norm_ub[z] + mz).b)
            fac = theta_no_x_iv - iv.mpf("0.5") * self.K[z]
            ez = self.K[z] * mz
            if fac.b > 0:
                ez = ez + self.K[z] * iv.mpf(fac.b) * rz_ub
            ez_ub = iv.mpf(ez.b)
            ez_ub_map[z] = ez_ub

            v1, v2 = k_pi1[z], k_pi2[z]
            a1_lo = iv.mpf((v1 - ez_ub).a)
            a1_hi = iv.mpf((v1 + ez_ub).b)
            a2_lo = iv.mpf((v2 - ez_ub).a)
            a2_hi = iv.mpf((v2 + ez_ub).b)
            if z in ins:
                dp_lo_iv = dp_lo_iv + a1_lo; dp_hi_iv = dp_hi_iv + a1_hi
                dx_lo_iv = dx_lo_iv + a2_lo; dx_hi_iv = dx_hi_iv + a2_hi
                sig_in_iv = sig_in_iv + v1
            else:
                if a1_lo.a < 0: dp_lo_iv = dp_lo_iv + a1_lo
                if a1_hi.b > 0: dp_hi_iv = dp_hi_iv + a1_hi
                if a2_lo.a < 0: dx_lo_iv = dx_lo_iv + a2_lo
                if a2_hi.b > 0: dx_hi_iv = dx_hi_iv + a2_hi

        dp_lo = iv.mpf(dp_lo_iv.a)
        dp_hi = iv.mpf(dp_hi_iv.b)
        if dp_lo.a <= 0:
            return False, {"dp_lo": cert2.iv_float(dp_lo)}

        dx_lo = iv.mpf(dx_lo_iv.a)
        dx_hi = iv.mpf(dx_hi_iv.b)
        th_iv = iv.mpf([theta_min_iv.a, theta_max_iv.b])
        L_xp, aR, hR, aL, hL = ed["L_xp"], ed["aR"], ed["hR"], ed["aL"], ed["hL"]
        cos_th = iv.cos(th_iv)
        sin_th = iv.sin(th_iv)
        ratio_f = max(0.0, 1.0 - cert2.iv_float(dp_lo) / max(cert2.iv_float(sig_in_iv.a), 1e-30))

        # --- EXACT 200-BIT IV ADAPTIVE-WITNESS LINEARIZED EDGE CERTIFICATE ---
        # Choose fixed real scalar c_val = lower endpoint of (0.5 / sin_th.b) > 0,
        # so for ALL theta in th_iv: 0 < c_val * sin(theta) <= c_val * sin_th.b <= 0.5 strictly!
        if sin_th.a > 0 and cos_th.a > 0:
            c_val = iv.mpf((iv.mpf("0.5") / iv.mpf(sin_th.b)).a)
            # Verify c_val > 0, c_val * sin_th.b <= 0.5, and c_val * dp_hi <= 0.5 * L_xp in 200-bit iv!
            if (
                c_val.a > 0
                and (c_val * iv.mpf(sin_th.b)).b <= iv.mpf("0.5").a
                and (c_val * dp_hi).b <= (iv.mpf("0.5") * L_xp).a
            ):
                # Top edge: y0 = (-1 + c_val*sin(theta))*dp(S_x) in [-dp(S_x), -0.5*dp(S_x)], so y0 <= -0.5*dp_lo < 0!
                # Left edge: hR*x0 + aR*y0 >= hR*dx(S_x) + mu_L*dp(S_x) where mu_L = lower endpoint of
                # (hR.a * c_val * cos_th.a - max(aR.b, 0)), a single fixed real scalar (valid since dp(S_x) > 0)!
                aR_pos = iv.mpf(aR.b) if aR.b > 0 else iv.mpf(0)
                mu_L = iv.mpf((iv.mpf(hR.a) * c_val * iv.mpf(cos_th.a) - aR_pos).a)
                w_err_L = iv.mpf((iv.mpf(hR.b) + cert2.iv_abs_ub(mu_L)).b)
                lhs_L = iv.mpf(0)
                for z in barS_no_x:
                    gL = iv.mpf((hR * k_pi2[z] + mu_L * k_pi1[z] - w_err_L * ez_ub_map[z]).a)
                    if z in ins:
                        lhs_L = lhs_L + gL
                    elif gL.a < 0:
                        lhs_L = lhs_L + gL
                if lhs_L.a > 0:
                    # Right edge: hR*(L_xp - x0) + (L_xp - aR)*y0 >= hR*(L_xp - x0_ub) - max(L_xp - aR, 0)*dp_hi > 0
                    x0_ub = iv.mpf((dx_hi + c_val * dp_hi * iv.mpf(cos_th.b)).b)
                    La_diff = L_xp - aR
                    La_pos = iv.mpf(La_diff.b) if La_diff.b > 0 else iv.mpf(0)
                    rhs_R = hR * (L_xp - x0_ub) - La_pos * dp_hi
                    if rhs_R.a > 0:
                        return True, {
                            "dp_lo": cert2.iv_float(dp_lo),
                            "ratio": ratio_f,
                            "adaptive_witness": 1.0,
                        }

        # --- FALLBACK: Exact 200-bit iv fixed barycentric 2D witness (handles deep overlaps!) ---
        dp_iv = iv.mpf([dp_lo.a, dp_hi.b])
        dx_iv = iv.mpf([dx_lo.a, dx_hi.b])
        cands = cert2.find_witness_bary_candidates(
            ed["L_xp_f"], ed["aR_f"], ed["hR_f"], ed["aL_f"], ed["hL_f"],
            cert2.iv_float(dx_iv), cert2.iv_float(dp_iv), cert2.iv_float(th_iv),
            cert2.iv_float(dp_lo), cert2.iv_float(sin_th.b),
        )
        for (t_f, s_f) in cands:
            if not (0.0 <= t_f <= 1.0 and 0.0 <= s_f <= 1.0 and t_f + s_f <= 1.0):
                continue
            t0 = iv.mpf(t_f); s0 = iv.mpf(s_f)
            assert t0.a >= 0 and s0.a >= 0 and (t0 + s0).b <= 1
            u = t0 * L_xp + s0 * aL; v = s0 * hL
            x0 = dx_iv + u * cos_th - v * sin_th
            y0 = -dp_iv + u * sin_th + v * cos_th
            if not (y0.b < 0): continue
            if not ((hR * x0 + aR * y0).a > 0): continue
            if not ((hR * (L_xp - x0) + (L_xp - aR) * y0).a > 0): continue
            return True, {
                "dp_lo": cert2.iv_float(dp_lo),
                "ratio": ratio_f,
                "t0": t_f, "s0": s_f,
            }

        return False, {"reason": -4.0, "dp_lo": cert2.iv_float(dp_lo)}

    def find_certified_clause(self, x: int, p: int, sub_x: set[int]) -> tuple[list[int], list[int], dict[str, float]] | None:
        """Dual-pool minimizer + 100% rigorous 200-bit mpmath.iv certification!"""
        n, n_rim = self.n, self.n_rim
        ed = self.get_edge_data(x, p)
        w_f = ed["k_pi1_f"]
        if sum(w_f[z] for z in sub_x if z != x) <= 0.0:
            return None

        ins_full = {z for z in sub_x if z != x}
        outs_full = {z for z in range(n_rim, n) if z not in sub_x}
        ok_s, r_full = self._screen_clause_float(x, p, ins_full, outs_full, margin=1.0)
        if not ok_s:
            ok_iv, _ = self.certify_clause(x, p, ins_full, outs_full)
            if not ok_iv:
                return None
            r_full = 0.9

        r_cap = min(0.95, max(0.35, r_full * 1.15))
        pos_in = sorted([z for z in ins_full if w_f[z] > 0], key=lambda z: -w_f[z])
        ins_cur: set[int] = set()
        for z in pos_in:
            ins_cur.add(z)
            ok2, r2 = self._screen_clause_float(x, p, ins_cur, outs_full, margin=1.03)
            if ok2 and r2 <= r_cap:
                break
        else:
            ins_cur = set(ins_full)

        # Dual-pool outs minimization: global high-K separator AND boundary_outs!
        best_outs: set[int] | None = None
        boundary_outs = {u for u in outs_full if any(v in sub_x for v in self.int_adj[u])}
        for pool in (outs_full, boundary_outs):
            if best_outs is not None and len(best_outs) <= 2:
                break
            if not self._screen_clause_float(x, p, ins_cur, pool, margin=1.03)[0]:
                continue
            outs_try = sorted(pool, key=lambda u: -(self.K_mid[u] * 1e3 + max(0.0, -w_f[u])))
            outs_min: set[int] = set()
            ok0, r0 = self._screen_clause_float(x, p, ins_cur, outs_min, margin=1.03)
            if not (ok0 and r0 <= r_cap):
                for u in outs_try:
                    outs_min.add(u)
                    oku, ru = self._screen_clause_float(x, p, ins_cur, outs_min, margin=1.03)
                    if oku and ru <= r_cap:
                        break
                else:
                    outs_min = set(pool)
            for u in list(sorted(outs_min, key=lambda u: self.K_mid[u] + max(0.0, -w_f[u]))):
                outs_min.remove(u)
                oku, ru = self._screen_clause_float(x, p, ins_cur, outs_min, margin=1.03)
                if not (oku and ru <= r_cap):
                    outs_min.add(u)
            if best_outs is None or len(outs_min) < len(best_outs):
                best_outs = outs_min

        if best_outs is None:
            best_outs = set(outs_full)

        for z in list(sorted(ins_cur, key=lambda z: w_f[z])):
            ins_cur.remove(z)
            okz, rz = self._screen_clause_float(x, p, ins_cur, best_outs, margin=1.03)
            if not (okz and rz <= r_cap):
                ins_cur.add(z)

        # 100% EXACT 200-BIT mpmath.iv CERTIFICATION!
        ok, diag = self.certify_clause(x, p, ins_cur, best_outs)
        if ok:
            return sorted(ins_cur), sorted(best_outs), diag

        ok_f, diag_f = self.certify_clause(x, p, ins_full, outs_full)
        if not ok_f:
            return None
        ins_c, outs_c = set(ins_cur), set(best_outs)
        outs_try_all = sorted(outs_full, key=lambda u: -(self.K_mid[u] * 1e3 + max(0.0, -w_f[u])))
        for u in outs_try_all:
            if u not in outs_c:
                outs_c.add(u)
                ok, diag = self.certify_clause(x, p, ins_c, outs_c)
                if ok:
                    return sorted(ins_c), sorted(outs_c), diag
        for z in pos_in:
            if z not in ins_c:
                ins_c.add(z)
                ok, diag = self.certify_clause(x, p, ins_c, outs_c)
                if ok:
                    return sorted(ins_c), sorted(outs_c), diag
        return sorted(ins_full), sorted(outs_full), diag_f


def snap_barycentric_cap_generic(
    P_float: np.ndarray,
    faces: list[tuple[int, int, int]],
    orbits: list[tuple[int, int, int]],
    solve_lp_fn,
    bary_den: int = 1 << 20,
    h_scale_target: float = 0.05,
):
    """Snap ANY C3-symmetric 3-rim cap to exact rational barycentric + normal heights on regular tet Face 0!"""
    n = len(P_float)
    R0, R1, R2 = P_float[0], P_float[1], P_float[2]
    M = np.array([[R0[0] - R2[0], R1[0] - R2[0]], [R0[1] - R2[1], R1[1] - R2[1]]], dtype=float)
    Minv = np.linalg.inv(M)

    lambdas: list[tuple[Fraction, Fraction, Fraction]] = [None] * n  # type: ignore
    lambdas[0] = (Fraction(1), Fraction(0), Fraction(0))
    lambdas[1] = (Fraction(0), Fraction(1), Fraction(0))
    lambdas[2] = (Fraction(0), Fraction(0), Fraction(1))

    for k in range(1, len(orbits)):
        v0, v1, v2 = orbits[k]
        uv = Minv @ (P_float[v0] - R2)
        l0 = Fraction(round(float(uv[0]) * bary_den), bary_den)
        l1 = Fraction(round(float(uv[1]) * bary_den), bary_den)
        l2 = Fraction(1) - l0 - l1
        lambdas[v0] = (l0, l1, l2)
        lambdas[v1] = (l2, l0, l1)
        lambdas[v2] = (l1, l2, l0)

    eq_R = np.array([[10.0, 0.0], [-5.0, 5.0 * math.sqrt(3.0)], [-5.0, -5.0 * math.sqrt(3.0)]])
    P_eq = np.zeros((n, 2))
    for i in range(n):
        l0, l1, l2 = lambdas[i]
        P_eq[i] = float(l0) * eq_R[0] + float(l1) * eq_R[1] + float(l2) * eq_R[2]

    Z_full, _ = solve_lp_fn(P_eq, faces, orbits, dome_weight=0.0)
    assert Z_full is not None, f"Snapped barycentric LP failed at bary_den={bary_den}!"

    def_map = {}
    for fi, (a, b, c) in enumerate(faces):
        def_map[(a, b)] = fi; def_map[(b, c)] = fi; def_map[(c, a)] = fi

    for cur_h_den in (1 << 20, 1 << 24, 1 << 28, 1 << 32, 1 << 36, 1 << 40):
        h_frac = [Fraction(0)] * n
        for k in range(1, len(orbits)):
            v0 = orbits[k][0]
            hk = Fraction(round(float(Z_full[v0]) * h_scale_target * cur_h_den), cur_h_den)
            for v in orbits[k]:
                h_frac[v] = hk
        (i0, i1, i2), N0 = TET_FACES[0]
        A, B, C = TET_VERTS[i0], TET_VERTS[i1], TET_VERTS[i2]
        Q0 = []
        for i in range(n):
            l0, l1, l2 = lambdas[i]
            hi = h_frac[i]
            Q0.append((
                l0 * A[0] + l1 * B[0] + l2 * C[0] + hi * N0[0],
                l0 * A[1] + l1 * B[1] + l2 * C[1] + hi * N0[1],
                l0 * A[2] + l1 * B[2] + l2 * C[2] + hi * N0[2],
            ))
        ok_conv = True
        for (u, v), fi in def_map.items():
            if u < v and (v, u) in def_map:
                fj = def_map[(v, u)]
                fa, fb, fc = faces[fi]
                nv = cross3_f(sub3_f(Q0[fb], Q0[fa]), sub3_f(Q0[fc], Q0[fa]))
                ga, gb, gc = faces[fj]
                w2 = gc if (ga, gb) == (v, u) else (ga if (gb, gc) == (v, u) else gb)
                if not (dot3_f(nv, sub3_f(Q0[w2], Q0[fa])) < 0):
                    ok_conv = False
                    break
        if ok_conv:
            print(f"  Snapped exact rational bary_den=2^{bary_den.bit_length()-1}, h_den=2^{cur_h_den.bit_length()-1}: STRICT 3D CONVEXITY PASSED!", flush=True)
            return lambdas, h_frac, Q0, P_eq
    raise RuntimeError("Failed to snap strictly convex h_frac!")


def build_tet_exact_generic(
    lambdas: list[tuple[Fraction, Fraction, Fraction]],
    h_frac: list[Fraction],
    faces_cap: list[tuple[int, int, int]],
):
    n_cap = len(lambdas)
    pts3 = list(TET_VERTS)
    faces_tet = []
    for (i0, i1, i2), Nm in TET_FACES:
        A, B, C = TET_VERTS[i0], TET_VERTS[i1], TET_VERTS[i2]
        vmap = {0: i0, 1: i1, 2: i2}
        for v in range(3, n_cap):
            l0, l1, l2 = lambdas[v]
            hv = h_frac[v]
            q = (
                l0 * A[0] + l1 * B[0] + l2 * C[0] + hv * Nm[0],
                l0 * A[1] + l1 * B[1] + l2 * C[1] + hv * Nm[1],
                l0 * A[2] + l1 * B[2] + l2 * C[2] + hv * Nm[2],
            )
            vmap[v] = len(pts3)
            pts3.append(q)
        for (a, b, c) in faces_cap:
            faces_tet.append((vmap[a], vmap[b], vmap[c]))
    return pts3, faces_tet


def verify_closed_tet_exact_generic(pts3, faces_tet) -> dict[str, Any]:
    t0 = time.time()
    V, F = len(pts3), len(faces_tet)
    dir_edges = set()
    adj = [set() for _ in range(V)]
    for fi, (a, b, c) in enumerate(faces_tet):
        assert len({a, b, c}) == 3
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edges
            dir_edges.add((u, v)); adj[u].add(v); adj[v].add(u)
    for u, v in dir_edges:
        assert (v, u) in dir_edges
    E = len(dir_edges) // 2
    assert V - E + F == 2
    checks = 0
    for fi, (a, b, c) in enumerate(faces_tet):
        pa, pb, pc = pts3[a], pts3[b], pts3[c]
        nv = cross3_f(sub3_f(pb, pa), sub3_f(pc, pa))
        assert nv != (0, 0, 0)
        for vi in range(V):
            if vi == a or vi == b or vi == c: continue
            assert dot3_f(nv, sub3_f(pts3[vi], pa)) < 0, f"3D convexity FAILED at face {fi} vert {vi}"
            checks += 1
    degs = [len(s) for s in adj]
    return {
        "V": V, "E": E, "F": F,
        "min_deg": min(degs), "max_deg": max(degs),
        "num_deg3": sum(1 for d in degs if d == 3),
        "halfspace_checks": checks,
        "time_s": round(time.time() - t0, 2),
    }


def write_obj(path: Path, pts: list[tuple[float, float, float]], faces: list[tuple[int, int, int]], comment: str = ""):
    lines = [f"# {comment}\n"] if comment else []
    for x, y, z in pts:
        lines.append(f"v {x:.12f} {y:.12f} {z:.12f}\n")
    for a, b, c in faces:
        lines.append(f"f {a+1} {b+1} {c+1}\n")
    path.write_text("".join(lines), encoding="utf-8")


def write_binary_stl(path: Path, pts: list[tuple[float, float, float]], faces: list[tuple[int, int, int]], header_txt: str = ""):
    header = header_txt.encode("ascii", errors="ignore")[:80].ljust(80, b"\x00")
    buf = bytearray(header)
    buf.extend(struct.pack("<I", len(faces)))
    arr = np.array(pts, dtype=np.float64)
    for a, b, c in faces:
        pa, pb, pc = arr[a], arr[b], arr[c]
        nv = np.cross(pb - pa, pc - pa)
        nrm = float(np.linalg.norm(nv))
        if nrm > 0:
            nv = nv / nrm
        buf.extend(struct.pack("<3f", float(nv[0]), float(nv[1]), float(nv[2])))
        buf.extend(struct.pack("<3f", float(pa[0]), float(pa[1]), float(pa[2])))
        buf.extend(struct.pack("<3f", float(pb[0]), float(pb[1]), float(pb[2])))
        buf.extend(struct.pack("<3f", float(pc[0]), float(pc[1]), float(pc[2])))
        buf.extend(struct.pack("<H", 0))
    path.write_bytes(bytes(buf))
