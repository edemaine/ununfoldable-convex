#!/usr/bin/env python3
"""
Export the 220-vertex / 436-face pure-edge Dürer counterexample
(`polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json` +
 `cap_57v_r13_ns8_maxfmin_zm040_certified.json`)
to a self-contained, zero-sorry, zero-native_decide Lean 4.35 formal proof under
`Durer/Champions/Tet220TwinPeak/` and `Durer/Champions/Tet220TwinPeak.lean`.

Every kernel-evaluated predicate (`checkCapGeomCert`, `checkEdgeRefCert`,
`checkEdgeClauseCert`, `checkStructChunk`, `checkEdgeClauseChunk`, `checkR`)
is mirrored bit-for-bit in exact integer arithmetic here and pre-verified to 100%
before emitting Lean files.
"""

from __future__ import annotations

import heapq
import json
import math
import os
import pathlib
import subprocess
import sys
import tempfile
import time
from collections import deque
from fractions import Fraction
from typing import Any

import mpmath as mp

# ---------------------------------------------------------------------------
# Paths & Precision Parameters
# ---------------------------------------------------------------------------
REPO_ROOT = pathlib.Path(r"C:\Users\edemaine\Projects\durer-counterexamples")
POLY_JSON = REPO_ROOT / "examples" / "champions" / "polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json"
CAP_JSON = REPO_ROOT / "examples" / "champions" / "cap_57v_r13_ns8_maxfmin_zm040_certified.json"
CADICAL_EXE = pathlib.Path(r"C:\Users\edemaine\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")
LEAN_ROOT = REPO_ROOT / "lean"
OUT_DIR = LEAN_ROOT / "Durer" / "Champions" / "Tet220TwinPeak"
OUT_TOP = LEAN_ROOT / "Durer" / "Champions" / "Tet220TwinPeak.lean"

P = 256
POW2 = 1 << P
M_TRIG = 38  # 2*38+2 = 78 Taylor terms -> > 290 bits across [0, pi]
PI_M5 = 58
PI_M239 = 18


# ---------------------------------------------------------------------------
# 1. Exact Python Mirror of Lean's `Durer.Interval` (`Ival P`)
# ---------------------------------------------------------------------------
def fdiv(a: int, d: int) -> int:
    return a // d  # Python // is floor division, identical to Int.ediv for d > 0


def cdiv(a: int, d: int) -> int:
    return (a + d - 1) // d


def fdiv_pow2(a: int) -> int:
    return a >> P


def cdiv_pow2(a: int) -> int:
    return (a + POW2 - 1) >> P


class Ival:
    __slots__ = ("lo", "hi")

    def __init__(self, lo: int, hi: int):
        self.lo = int(lo)
        self.hi = int(hi)

    def __repr__(self) -> str:
        return f"⟨{self.lo}, {self.hi}⟩"

    @staticmethod
    def zero() -> "Ival":
        return Ival(0, 0)

    @staticmethod
    def one() -> "Ival":
        return Ival(POW2, POW2)

    @staticmethod
    def pt(a: int) -> "Ival":
        return Ival(a, a)

    @staticmethod
    def of_rat(num: int, den: int) -> "Ival":
        return Ival(fdiv(num * POW2, den), cdiv(num * POW2, den))

    @staticmethod
    def of_frac(f: Fraction) -> "Ival":
        return Ival.of_rat(f.numerator, f.denominator)

    def neg(self) -> "Ival":
        return Ival(-self.hi, -self.lo)

    def add(self, other: "Ival") -> "Ival":
        return Ival(self.lo + other.lo, self.hi + other.hi)

    def sub(self, other: "Ival") -> "Ival":
        return Ival(self.lo - other.hi, self.hi - other.lo)

    def scale_nat(self, n: int) -> "Ival":
        return Ival(n * self.lo, n * self.hi)

    def div_nat(self, n: int) -> "Ival":
        return Ival(fdiv(self.lo, n), cdiv(self.hi, n))

    def mul(self, other: "Ival") -> "Ival":
        p1 = self.lo * other.lo
        p2 = self.lo * other.hi
        p3 = self.hi * other.lo
        p4 = self.hi * other.hi
        return Ival(fdiv_pow2(min(p1, p2, p3, p4)), cdiv_pow2(max(p1, p2, p3, p4)))

    def sq(self) -> "Ival":
        if self.lo >= 0:
            return Ival(fdiv_pow2(self.lo * self.lo), cdiv_pow2(self.hi * self.hi))
        elif self.hi <= 0:
            return Ival(fdiv_pow2(self.hi * self.hi), cdiv_pow2(self.lo * self.lo))
        else:
            return Ival(0, cdiv_pow2(max(self.lo * self.lo, self.hi * self.hi)))

    def inv_pos(self) -> "Ival":
        assert self.lo > 0
        num = 1 << (2 * P)
        return Ival(fdiv(num, self.hi), cdiv(num, self.lo))

    def inv(self) -> "Ival":
        if self.lo > 0:
            return self.inv_pos()
        else:
            return self.neg().inv_pos().neg()

    def div(self, other: "Ival") -> "Ival":
        return self.mul(other.inv())

    def sqrt_exact(self) -> "Ival":
        assert self.lo >= 0
        a = math.isqrt(self.lo * POW2)
        hi_s = self.hi * POW2
        b0 = math.isqrt(hi_s)
        b = b0 if b0 * b0 == hi_s else b0 + 1
        return Ival(a, b)

    def hull_zero(self) -> "Ival":
        return Ival(min(0, self.lo), max(0, self.hi))


def ival_sub(I: Ival, J: Ival) -> bool:
    return J.lo <= I.lo and I.hi <= J.hi


def check_sqrt(I: Ival, W: Ival) -> bool:
    return (
        0 <= W.lo <= W.hi
        and W.lo * W.lo <= I.lo * POW2
        and I.hi * POW2 <= W.hi * W.hi
    )


def sum_ival(xs: list[Ival]) -> Ival:
    acc = Ival.zero()
    for x in xs:
        acc = acc.add(x)
    return acc


def atan_inv_nat_ival(k: int, m: int) -> Ival:
    # Mirrors Durer.Interval.atanInvNatIval
    k2 = k * k
    acc = Ival.zero()
    inv_k = Ival.of_rat(1, k)
    term = inv_k
    for n in range(2 * m + 1):
        t = term.div_nat(2 * n + 1)
        acc = acc.add(t) if n % 2 == 0 else acc.sub(t)
        term = term.div_nat(k2)
    t_last = term.div_nat(2 * (2 * m + 1) + 1)
    acc_even = acc.sub(t_last)
    return Ival(acc_even.lo, acc.hi)


def pi_ival(m5: int = PI_M5, m239: int = PI_M239) -> Ival:
    return atan_inv_nat_ival(5, m5).scale_nat(4).sub(atan_inv_nat_ival(239, m239)).scale_nat(4)


def cos_pt(a: int, m: int = M_TRIG) -> Ival:
    I = Ival.pt(a)
    sqI = I.sq()
    acc = Ival.zero()
    term = Ival.one()
    for n in range(2 * m + 1):
        acc = acc.add(term) if n % 2 == 0 else acc.sub(term)
        term = term.mul(sqI).div_nat((2 * n + 1) * (2 * n + 2))
    acc_even = acc.sub(term)
    return Ival(max(-POW2, acc_even.lo), min(POW2, acc.hi))


def sin_nonneg(I: Ival, m: int = M_TRIG) -> Ival:
    sqI = I.sq()
    acc = Ival.zero()
    term = I
    for n in range(2 * m + 1):
        acc = acc.add(term) if n % 2 == 0 else acc.sub(term)
        term = term.mul(sqI).div_nat((2 * n + 2) * (2 * n + 3))
    acc_even = acc.sub(term)
    return Ival(max(-POW2, acc_even.lo), min(POW2, acc.hi))


def sin_pt(a: int, m: int = M_TRIG) -> Ival:
    if a >= 0:
        return sin_nonneg(Ival.pt(a), m)
    else:
        return sin_nonneg(Ival.pt(-a), m).neg()


def cos_on_zero_pi(I: Ival, m: int = M_TRIG) -> Ival:
    return Ival(cos_pt(I.hi, m).lo, cos_pt(I.lo, m).hi)


def sin_on_half_pi(I: Ival, m: int = M_TRIG) -> Ival:
    return Ival(sin_pt(I.lo, m).lo, sin_pt(I.hi, m).hi)


def check_arccos(piI: Ival, I: Ival, W: Ival, m: int = M_TRIG) -> bool:
    return (
        0 <= W.lo <= W.hi <= piI.lo
        and cos_pt(W.hi, m).hi <= I.lo
        and I.hi <= cos_pt(W.lo, m).lo
    )


def compute_arccos_witness(piI: Ival, I: Ival, m: int = M_TRIG) -> Ival:
    mp.mp.dps = 110
    x_lo = mp.mpf(I.lo) / mp.mpf(POW2)
    x_hi = mp.mpf(I.hi) / mp.mpf(POW2)
    w_lo_f = mp.acos(min(mp.mpf(1), max(mp.mpf(-1), x_hi)))
    w_hi_f = mp.acos(min(mp.mpf(1), max(mp.mpf(-1), x_lo)))
    lo = max(0, int(mp.floor(w_lo_f * POW2)) - 4)
    hi = min(piI.lo, int(mp.ceil(w_hi_f * POW2)) + 4)
    # Widen slightly if needed until check_arccos holds
    step = 1
    while not check_arccos(piI, I, Ival(lo, hi), m):
        if cos_pt(hi, m).hi > I.lo:
            hi = min(piI.lo, hi + step)
        if I.hi > cos_pt(lo, m).lo:
            lo = max(0, lo - step)
        step *= 2
        if step > (1 << 80):
            raise RuntimeError(f"compute_arccos_witness failed on {I}")
    return Ival(lo, hi)


# 2D & 3D interval operations mirroring CapGeomCert.lean
Pt2I = tuple[Ival, Ival]
Pt3I = tuple[Ival, Ival, Ival]


def sub3_i(a: Pt3I, b: Pt3I) -> Pt3I:
    return (a[0].sub(b[0]), a[1].sub(b[1]), a[2].sub(b[2]))


def dot3_i(a: Pt3I, b: Pt3I) -> Ival:
    return a[0].mul(b[0]).add(a[1].mul(b[1])).add(a[2].mul(b[2]))


def norm_sq3_i(a: Pt3I) -> Ival:
    return a[0].sq().add(a[1].sq()).add(a[2].sq())


def dist_sq3_i(a: Pt3I, b: Pt3I) -> Ival:
    return norm_sq3_i(sub3_i(a, b))


def check_dist3_i(a: Pt3I, b: Pt3I, W: Ival) -> bool:
    return check_sqrt(dist_sq3_i(a, b), W)


def check_dist2_le(p: Pt2I, q: Pt2I, d: int) -> bool:
    dsq = p[0].sub(q[0]).sq().add(p[1].sub(q[1]).sq())
    return d >= 0 and dsq.hi * POW2 <= d * d


def check_norm2_le(p: Pt2I, r: int) -> bool:
    nsq = p[0].sq().add(p[1].sq())
    return r >= 0 and nsq.hi * POW2 <= r * r


def dist2_hi(p: Pt2I, q: Pt2I) -> int:
    dsq = p[0].sub(q[0]).sq().add(p[1].sub(q[1]).sq())
    hi_s = dsq.hi * POW2
    b0 = math.isqrt(hi_s)
    d = b0 if b0 * b0 == hi_s else b0 + 1
    assert check_dist2_le(p, q, d)
    return d


def norm2_hi(p: Pt2I) -> int:
    nsq = p[0].sq().add(p[1].sq())
    hi_s = nsq.hi * POW2
    b0 = math.isqrt(hi_s)
    r = b0 if b0 * b0 == hi_s else b0 + 1
    assert check_norm2_le(p, r)
    return r


def place_third_2d_i(qa: Pt3I, qb: Pt3I, qc: Pt3I, pa: Pt2I, pb: Pt2I, L: Ival, cy: Ival) -> Pt2I:
    e1 = sub3_i(qb, qa)
    e2 = sub3_i(qc, qa)
    cx = dot3_i(e2, e1).div(L)
    ex = pb[0].sub(pa[0]).div(L)
    ey = pb[1].sub(pa[1]).div(L)
    rx = pa[0].add(cx.mul(ex)).sub(cy.mul(ey))
    ry = pa[1].add(cx.mul(ey)).add(cy.mul(ex))
    return (rx, ry)


def check_place_third_2d_cy(qa: Pt3I, qb: Pt3I, qc: Pt3I, L: Ival, cy: Ival) -> bool:
    e1 = sub3_i(qb, qa)
    e2 = sub3_i(qc, qa)
    cx = dot3_i(e2, e1).div(L)
    hsq = norm_sq3_i(e2).sub(cx.sq())
    return L.lo > 0 and hsq.lo > 0 and cy.lo > 0 and check_sqrt(hsq, cy)


def compute_place_third_cy(qa: Pt3I, qb: Pt3I, qc: Pt3I, L: Ival) -> Ival:
    e1 = sub3_i(qb, qa)
    e2 = sub3_i(qc, qa)
    cx = dot3_i(e2, e1).div(L)
    hsq = norm_sq3_i(e2).sub(cx.sq())
    assert hsq.lo > 0, f"non-positive hsq: {hsq}"
    cy = hsq.sqrt_exact()
    assert check_place_third_2d_cy(qa, qb, qc, L, cy)
    return cy


def pt2_sub(p: Pt2I, q: Pt2I) -> bool:
    return ival_sub(p[0], q[0]) and ival_sub(p[1], q[1])


def is_cyclic_triple(f: tuple[int, int, int], a: int, b: int, c: int) -> bool:
    return (
        (f[0] == a and f[1] == b and f[2] == c)
        or (f[0] == b and f[1] == c and f[2] == a)
        or (f[0] == c and f[1] == a and f[2] == b)
    )


def has_dir_edge(f: tuple[int, int, int], a: int, b: int) -> bool:
    return (f[0] == a and f[1] == b) or (f[1] == a and f[2] == b) or (f[2] == a and f[0] == b)


def cyclic_pairs(l: list[int]) -> list[tuple[int, int]]:
    return [(l[i], l[(i + 1) % len(l)]) for i in range(len(l))]


def rotate_after(l: list[int], p: int) -> list[int]:
    idx = l.index(p)
    return l[idx + 1 :] + l[:idx]


# ---------------------------------------------------------------------------
# 2. Overlap Checkers (Bit-for-Bit Mirror of Finite3DOverlap & RefUnfolding)
# ---------------------------------------------------------------------------
def check_edge_witness_ival(
    piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, aL_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, t0: int, s0: int,
) -> bool:
    t0_I = Ival.pt(t0)
    s0_I = Ival.pt(s0)
    cos_th = cos_on_zero_pi(th_I)
    sin_th = sin_on_half_pi(th_I)
    u = t0_I.mul(L_I).add(s0_I.mul(aL_I))
    v = s0_I.mul(hL_I)
    x0 = dx_I.add(u.mul(cos_th).sub(v.mul(sin_th)))
    y0 = dp_I.neg().add(u.mul(sin_th).add(v.mul(cos_th)))
    s1 = hR_I.mul(x0).add(aR_I.mul(y0))
    s2 = hR_I.mul(L_I.sub(x0)).add(L_I.sub(aR_I).mul(y0))
    return (
        L_I.lo > 0 and hR_I.lo > 0 and hL_I.lo > 0
        and th_I.lo >= 0 and 2 * th_I.hi <= piI.lo and th_I.hi <= piI.lo
        and t0 >= 0 and s0 >= 0 and t0 + s0 <= POW2
        and y0.hi < 0 and s1.lo > 0 and s2.lo > 0
    )


def check_edge_witness_antiwrap_ival(
    piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, t0: int, y0_hi: int,
) -> bool:
    t0_I = Ival.pt(t0)
    cos_th = cos_on_zero_pi(th_I)
    sin_th = sin_on_half_pi(th_I)
    u = t0_I.mul(L_I)
    x0 = dx_I.add(u.mul(cos_th))
    y0_raw = dp_I.neg().add(u.mul(sin_th))
    y0 = Ival(y0_raw.lo, min(y0_raw.hi, y0_hi))
    s1 = hR_I.mul(x0).add(aR_I.mul(y0))
    s2 = hR_I.mul(L_I.sub(x0)).add(L_I.sub(aR_I).mul(y0))
    return (
        L_I.lo > 0 and hR_I.lo > 0 and hL_I.lo > 0
        and th_I.lo >= 0 and 2 * th_I.hi <= piI.lo and th_I.hi <= piI.lo
        and 0 <= t0 <= POW2
        and y0.hi < 0 and s1.lo > 0 and s2.lo > 0
    )


def check_adaptive_crossing_ival(
    piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, tc: int,
) -> bool:
    tc_I = Ival.pt(tc)
    cos_th = cos_on_zero_pi(th_I)
    sin_th = sin_on_half_pi(th_I)
    sin_hi = sin_pt(th_I.hi)
    if sin_hi.lo <= 0:
        return False
    cot_max = cos_pt(th_I.hi).div(sin_hi)
    xstar_lo_I = dx_I.add(dp_I.mul(cot_max))
    uc = tc_I.mul(L_I)
    xc = dx_I.add(uc.mul(cos_th))
    yc_raw = dp_I.neg().add(uc.mul(sin_th))
    yc_iv = Ival(min(yc_raw.lo, 0), 0)
    s1 = hR_I.mul(xc).add(aR_I.mul(yc_iv))
    s2 = hR_I.mul(L_I.sub(xc)).add(L_I.sub(aR_I).mul(yc_iv))
    return (
        L_I.lo > 0 and hR_I.lo > 0 and hL_I.lo > 0
        and th_I.lo > 0 and 2 * th_I.hi < piI.lo and th_I.hi <= piI.lo
        and dp_I.lo > 0 and 0 < tc < POW2
        and sin_hi.lo > 0
        and xstar_lo_I.lo > 0 and xc.hi < L_I.lo
        and s1.lo > 0 and s2.lo > 0
    )


def check_base_crossing_ival(
    piI: Ival, L_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dp_I: Ival, xstar_I: Ival,
) -> bool:
    sin_th = sin_on_half_pi(th_I)
    if sin_th.lo <= 0:
        return False
    u_hi = dp_I.div(sin_th)
    return (
        L_I.lo > 0 and hR_I.lo > 0 and hL_I.lo > 0
        and th_I.lo > 0 and 2 * th_I.hi < piI.lo
        and dp_I.lo > 0 and sin_th.lo > 0
        and u_hi.hi < L_I.lo and xstar_I.lo > 0 and xstar_I.hi < L_I.lo
    )


# ---------------------------------------------------------------------------
# 3. Geometry & Mesh Builders
# ---------------------------------------------------------------------------
def subZ(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] - b[2])


def dotZ(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def crossZ(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def tet_iso_z(k: int, p: tuple[int, int, int]) -> tuple[int, int, int]:
    x, y, z = p
    if k == 0:
        return (x, y, z)
    elif k == 1:
        return (x, -y, -z)
    elif k == 2:
        return (-x, y, -z)
    else:
        return (-x, -y, z)


def load_and_verify_mesh():
    poly = json.loads(POLY_JSON.read_text())
    pts_f_tmp = [[Fraction(s) for s in pt] for pt in poly["pts3_exact"]]
    c0_ids = [0, 1, 2] + [i for i in range(4, len(pts_f_tmp)) if pts_f_tmp[i][0] + pts_f_tmp[i][1] - pts_f_tmp[i][2] > 1]
    c0_map = {old: new for new, old in enumerate(c0_ids)}
    cap = {
        "V": len(c0_ids),
        "n_rim": 3,
        "Q3_exact": [poly["pts3_exact"][i] for i in c0_ids],
        "faces": [[c0_map[a], c0_map[b], c0_map[c]] for a, b, c in poly["faces"] if a in c0_map and b in c0_map and c in c0_map],
        "iv_certificate": poly["iv_certificate"],
    }
    V = poly["V"]
    F = poly["F"]
    assert V == 220 and F == 436

    # Common denominator
    fracs = [[Fraction(s) for s in pt] for pt in poly["pts3_exact"]]
    denom = 1
    for pt in fracs:
        for c in pt:
            denom = math.lcm(denom, c.denominator)
    print(f"[mesh] V={V}, F={F}, exact denom={denom} (2^{denom.bit_length()-1} = {1 << (denom.bit_length()-1)})")
    denom_bits = denom.bit_length() - 1
    assert denom == (1 << denom_bits)

    vertsZ = [tuple(int(c * denom) for c in pt) for pt in fracs]

    # Orient all 436 faces outward wrt q0 = (0,0,0)
    tris = []
    flipped_poly = 0
    for f in poly["faces"]:
        a, b, c = f
        pa, pb, pc = vertsZ[a], vertsZ[b], vertsZ[c]
        nf = crossZ(subZ(pb, pa), subZ(pc, pa))
        if dotZ(nf, pa) < 0:
            tris.append((a, c, b))
            flipped_poly += 1
        else:
            assert dotZ(nf, pa) > 0
            tris.append((a, b, c))
    print(f"[mesh] oriented 436 faces outward (flipped {flipped_poly})")

    # Build Cap0 (57v, 109f, n_rim=3) matching poly vertices
    n_cap = cap["V"]
    n_rim = cap["n_rim"]
    assert n_cap == 57 and n_rim == 3
    cap_pts_Z = [tuple(int(Fraction(s) * denom) for s in pt) for pt in cap["Q3_exact"]]
    z_to_vid = {p: i for i, p in enumerate(vertsZ)}

    vmaps = []
    for k in range(4):
        vm = [z_to_vid[tet_iso_z(k, p)] for p in cap_pts_Z]
        assert len(set(vm)) == n_cap
        vmaps.append(vm)

    # Orient cap0 faces outward (matching poly orientation)
    cap_faces = []
    flipped_cap = 0
    for f in cap["faces"]:
        a, b, c = f
        pa, pb, pc = cap_pts_Z[a], cap_pts_Z[b], cap_pts_Z[c]
        nf = crossZ(subZ(pb, pa), subZ(pc, pa))
        if dotZ(nf, pa) < 0:
            cap_faces.append((a, c, b))
            flipped_cap += 1
        else:
            assert dotZ(nf, pa) > 0
            cap_faces.append((a, b, c))
    print(f"[cap0] V={n_cap}, F={len(cap_faces)}, n_rim={n_rim} (flipped {flipped_cap})")

    # Verify 4-cap partition of M.tris
    def sort_tri(t):
        return tuple(sorted(t))

    all_mapped = []
    for k in range(4):
        vm = vmaps[k]
        all_mapped.extend(sort_tri((vm[a], vm[b], vm[c])) for a, b, c in cap_faces)
    assert sorted(sort_tri(t) for t in tris) == sorted(all_mapped), "4-cap partition mismatch!"

    # Build cap0 interior edges (sorted u < v, excluding rim-rim edges)
    edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(cap_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_faces.setdefault(e, []).append(fi)
    int_edges = sorted(e for e, fl in edge_faces.items() if len(fl) == 2)
    assert len(int_edges) == (n_cap - n_rim) + len(cap_faces) - 1, "Euler mismatch!"
    for e in int_edges:
        assert e[0] < e[1]
        assert not (e[0] < n_rim and e[1] < n_rim)

    # Build CapFanData: dirEdgeFace and cwFan
    dir_edge_face: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(cap_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edge_face
            dir_edge_face[(u, v)] = fi

    cw_fan: list[list[int]] = [[] for _ in range(n_cap)]
    for v in range(n_rim, n_cap):
        # Find all outgoing faces (a, v, b) around v
        nxt_map: dict[int, int] = {}
        for fi, (a, b, c) in enumerate(cap_faces):
            if a == v:
                nxt_map[c] = b
            elif b == v:
                nxt_map[a] = c
            elif c == v:
                nxt_map[b] = a
        start = min(nxt_map.keys())
        ring = [start]
        cur = nxt_map[start]
        while cur != start:
            ring.append(cur)
            cur = nxt_map[cur]
        assert len(ring) == len(nxt_map) and len(ring) >= 3
        # Verify isCyclicTriple for every (a, b) in cyclic_pairs(ring)
        for a, b in cyclic_pairs(ring):
            fi = dir_edge_face[(a, v)]
            assert is_cyclic_triple(cap_faces[fi], a, v, b)
        cw_fan[v] = ring
    max_deg = max(len(cw_fan[v]) for v in range(n_rim, n_cap))
    print(f"[cap0] int_edges={len(int_edges)}, max_deg={max_deg}")

    # Build dual spanning tree for M.tris (for IntMesh.checkDualTree)
    poly_edge_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (b, c), (c, a)):
            poly_edge_faces.setdefault((min(u, v), max(u, v)), []).append(fi)
    poly_adj = [[] for _ in range(F)]
    for fl in poly_edge_faces.values():
        assert len(fl) == 2
        poly_adj[fl[0]].append(fl[1])
        poly_adj[fl[1]].append(fl[0])
    parent_face = [-1] * F
    depth_face = [0] * F
    parent_face[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for w in poly_adj[u]:
            if parent_face[w] == -1:
                parent_face[w] = u
                depth_face[w] = depth_face[u] + 1
                q.append(w)
    assert all(p != -1 for p in parent_face)
    dual_tree = [(parent_face[i], depth_face[i]) for i in range(F)]

    return {
        "poly": poly,
        "cap": cap,
        "denom": denom,
        "vertsZ": vertsZ,
        "tris": tris,
        "vmaps": vmaps,
        "cap_pts_Z": cap_pts_Z,
        "cap_faces": cap_faces,
        "int_edges": int_edges,
        "edge_faces": edge_faces,
        "dir_edge_face": dir_edge_face,
        "cw_fan": cw_fan,
        "max_deg": max_deg,
        "n_cap": n_cap,
        "n_rim": n_rim,
        "dual_tree": dual_tree,
    }


# ---------------------------------------------------------------------------
# 4. SAT Encoding + CaDiCaL Core Trimming + Pure-RUP LRAT Replay Verification
# ---------------------------------------------------------------------------
def build_sat_and_lrat(data: dict[str, Any]):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cw_fan = data["cw_fan"]
    max_deg = data["max_deg"]
    n_int = n - n_rim

    def varP(v: int, k: int) -> int:
        return 1 + (v - n_rim) * max_deg + k

    def varD(x: int, z: int) -> int:
        return 1 + n_int * max_deg + (x - n_rim) * n_int + (z - n_rim)

    def lit_pos(var: int) -> int:
        return 2 * var

    def lit_neg(var: int) -> int:
        return 2 * var + 1

    def to_dimacs(lit: int) -> int:
        v = lit // 2
        return v if lit % 2 == 0 else -v

    def from_dimacs(d: int) -> int:
        return (2 * d) if d > 0 else (2 * (-d) + 1)

    fan_idx = [{u: k for k, u in enumerate(cw_fan[v])} if v >= n_rim else {} for v in range(n)]

    # Build ALL structural clauses with exact StructClause tags!
    struct_entries: list[tuple[tuple, list[int]]] = []
    # ALO + AMO
    for v in range(n_rim, n):
        deg = len(cw_fan[v])
        struct_entries.append((("alo", v), [lit_pos(varP(v, k)) for k in range(deg)]))
        for k1 in range(deg):
            for k2 in range(k1 + 1, deg):
                struct_entries.append((("amo", v, k1, k2), [lit_neg(varP(v, k1)), lit_neg(varP(v, k2))]))
    # ANTI
    for v in range(n_rim, n):
        for k1, u in enumerate(cw_fan[v]):
            if u >= n_rim and v < u:
                k2 = fan_idx[u][v]
                struct_entries.append((("anti", v, k1, u, k2), [lit_neg(varP(v, k1)), lit_neg(varP(u, k2))]))
    # IRREF
    for x in range(n_rim, n):
        struct_entries.append((("irref", x), [lit_neg(varD(x, x))]))
    # PAR_ANC: P(z, x) => D(x, z)
    for z in range(n_rim, n):
        for k, x in enumerate(cw_fan[z]):
            if x >= n_rim and z != x:
                struct_entries.append((("parAnc", z, k, x), [lit_neg(varP(z, k)), lit_pos(varD(x, z))]))
    # PROP: D(x, z) & P(w, z) => D(x, w)
    for x in range(n_rim, n):
        for z in range(n_rim, n):
            if z == x:
                continue
            for w in cw_fan[z]:
                if w >= n_rim:
                    kw = fan_idx[w][z]
                    struct_entries.append((
                        ("prop", x, z, w, kw),
                        [lit_neg(varD(x, z)), lit_neg(varP(w, kw)), lit_pos(varD(x, w))],
                    ))
    # UP_PROP & UP_RIM: D(x, z) & P(z, u) => D(x, u) (for u != x interior) or False (for u rim)
    for x in range(n_rim, n):
        for z in range(n_rim, n):
            if z == x:
                continue
            for kz, u in enumerate(cw_fan[z]):
                if u < n_rim:
                    struct_entries.append((
                        ("upRim", x, z, u, kz),
                        [lit_neg(varD(x, z)), lit_neg(varP(z, kz))],
                    ))
                elif u != x:
                    struct_entries.append((
                        ("upProp", x, z, u, kz),
                        [lit_neg(varD(x, z)), lit_neg(varP(z, kz)), lit_pos(varD(x, u))],
                    ))
    # ACYC_DD & ACYC_DP
    for x in range(n_rim, n):
        for z in range(x + 1, n):
            struct_entries.append((("acycDD", x, z), [lit_neg(varD(x, z)), lit_neg(varD(z, x))]))
        for k, z in enumerate(cw_fan[x]):
            if z >= n_rim:
                struct_entries.append((("acycDP", x, k, z), [lit_neg(varD(x, z)), lit_neg(varP(x, k))]))

    # Edge clauses from cap JSON
    raw_edges = data["cap"]["iv_certificate"]["edges"]
    edge_entries: list[tuple[tuple[int, int, list[int], list[int], int], list[int]]] = []
    for item in raw_edges:
        x, p, ins, outs = item[0], item[1], list(item[2]), list(item[3])
        kp = fan_idx[x][p]
        lits = (
            [lit_neg(varP(x, kp))]
            + [lit_neg(varD(x, z)) for z in ins]
            + [lit_pos(varD(x, u)) for u in outs]
        )
        edge_entries.append(((x, p, ins, outs, kp), lits))

    max_var = 1 + n_int * max_deg + n_int * n_int
    print(f"[sat] initial: max_var={max_var}, struct={len(struct_entries)}, edges={len(edge_entries)}")

    def run_cadical_pass(s_list, e_list):
        n_s = len(s_list)
        all_orig = [lits for _, lits in s_list] + [lits for _, lits in e_list]
        with tempfile.TemporaryDirectory() as td:
            cnf_path = pathlib.Path(td) / "prob.cnf"
            lrat_path = pathlib.Path(td) / "proof.lrat"
            with cnf_path.open("w") as f:
                f.write(f"p cnf {max_var} {len(all_orig)}\n")
                for lits in all_orig:
                    f.write(" ".join(str(to_dimacs(l)) for l in lits) + " 0\n")
            cmd = [
                str(CADICAL_EXE),
                "--lrat=true",
                "--binary=false",
                "--checkproof=2",
                "--elim=false",
                "--block=false",
                "--cover=false",
                "--condition=false",
                "--decompose=false",
                "--ternary=false",
                "--inprocessing=false",
                "--shrink=3",
                str(cnf_path),
                str(lrat_path),
            ]
            t0 = time.time()
            res = subprocess.run(cmd, capture_output=True, text=True)
            dt = time.time() - t0
            assert res.returncode == 20, f"CaDiCaL rc={res.returncode}\n{res.stdout[-500:]}\n{res.stderr[-500:]}"

            # Parse LRAT
            derived: dict[int, tuple[list[int], list[int]]] = {}
            empty_id = None
            for line in lrat_path.read_text().splitlines():
                toks = line.split()
                if not toks or toks[1] == "d":
                    continue
                cid = int(toks[0])
                nums = [int(t) for t in toks[1:]]
                z1 = nums.index(0)
                cl_dimacs = nums[:z1]
                z2 = nums.index(0, z1 + 1)
                hints = nums[z1 + 1 : z2]
                assert all(h > 0 for h in hints), f"RAT step found at clause {cid}: {hints}"
                cl_lits = [from_dimacs(d) for d in cl_dimacs]
                derived[cid] = (cl_lits, hints)
                if len(cl_lits) == 0:
                    empty_id = cid
                    break
            assert empty_id is not None

            # Backward reachability from empty_id
            used_orig = set()
            used_der = set()
            stack = [empty_id]
            while stack:
                cid = stack.pop()
                if cid <= len(all_orig):
                    used_orig.add(cid)
                elif cid not in used_der:
                    used_der.add(cid)
                    for h in derived[cid][1]:
                        stack.append(h)

            used_s = [s_list[i - 1] for i in sorted(used_orig) if i <= n_s]
            used_e = [e_list[i - 1 - n_s] for i in sorted(used_orig) if i > n_s]
            used_der_sorted = sorted(used_der)
            total_hints = sum(len(derived[cid][1]) for cid in used_der_sorted)
            print(
                f"  [cadical] dt={dt:.2f}s | used struct={len(used_s)}, edges={len(used_e)}, "
                f"derived={len(used_der_sorted)}, hints={total_hints}"
            )
            return used_s, used_e, derived, used_der_sorted, empty_id

    cur_s, cur_e = struct_entries, edge_entries
    best = None
    for p_idx in range(4):
        print(f"[sat] pass {p_idx + 1}...")
        used_s, used_e, derived, used_der_sorted, empty_id = run_cadical_pass(cur_s, cur_e)
        best = (used_s, used_e, derived, used_der_sorted, empty_id, cur_s, cur_e)
        if len(used_s) == len(cur_s) and len(used_e) == len(cur_e):
            break
        cur_s, cur_e = used_s, used_e

    # Re-index everything compactly into [0, nOrig + nDerived) using the FINAL trimmed pass!
    used_s, used_e, derived, used_der_sorted, empty_id, prev_s, prev_e = best
    # Map old 1-based LRAT IDs (against prev_s + prev_e) -> new 0-based Lean IDs!
    n_prev_s = len(prev_s)
    n_prev_orig = n_prev_s + len(prev_e)

    # Note: on the last pass, if used_s == prev_s and used_e == prev_e, old IDs 1..n_prev_orig map directly!
    # Otherwise do one final re-indexing map:
    old_to_new: dict[int, int] = {}
    new_struct: list[tuple[tuple, list[int]]] = []
    new_edges: list[tuple[tuple[int, int, list[int], list[int], int], list[int]]] = []

    used_s_set = set()
    used_e_set = set()
    # Recompute exact old IDs in prev_s + prev_e used
    stack = [empty_id]
    seen = set()
    while stack:
        cid = stack.pop()
        if cid in seen:
            continue
        seen.add(cid)
        if cid <= n_prev_orig:
            if cid <= n_prev_s:
                used_s_set.add(cid)
            else:
                used_e_set.add(cid)
        else:
            for h in derived[cid][1]:
                stack.append(h)

    idx = 0
    for old_id in sorted(used_s_set):
        old_to_new[old_id] = idx
        new_struct.append(prev_s[old_id - 1])
        idx += 1
    for old_id in sorted(used_e_set):
        old_to_new[old_id] = idx
        new_edges.append(prev_e[old_id - 1 - n_prev_s])
        idx += 1
    n_orig = idx

    new_derived: list[tuple[list[int], list[int]]] = []
    for old_id in sorted(cid for cid in seen if cid > n_prev_orig):
        cl_lits, old_hints = derived[old_id]
        new_hints = [old_to_new[h] for h in old_hints]
        assert all(nh < idx for nh in new_hints), "hint out of topological order!"
        old_to_new[old_id] = idx
        new_derived.append((cl_lits, new_hints))
        idx += 1

    assert len(new_derived[-1][0]) == 0, "last derived clause is not empty!"
    n_total = idx

    # Verify all packing limits & replay in Python mirroring Durer.Cert.checkR!
    all_clauses = [lits for _, lits in new_struct] + [lits for _, lits in new_edges] + [c for c, _ in new_derived]
    max_lits = max(len(c) for c in all_clauses)
    max_hints = max(len(hs) for _, hs in new_derived)
    total_hints = sum(len(hs) for _, hs in new_derived)
    assert max_lits <= 256, f"max_lits={max_lits} > 256"
    assert max_hints <= 1024, f"max_hints={max_hints} > 1024"
    assert n_total < (1 << 20) - 1, f"n_total={n_total} >= 2^20"
    for c in all_clauses:
        for l in c:
            assert 0 < l < 65536

    # Python RUP verification mirroring Durer.Cert.rupCheck!
    for offset, (cl, hs) in enumerate(new_derived):
        cid = n_orig + offset
        assign = 0
        for l in cl:
            assign |= 1 << (l ^ 1)
        conflict = False
        for h in hs:
            assert h < cid
            hc = all_clauses[h]
            u = 0
            for l in hc:
                if (assign >> (l ^ 1)) & 1:
                    continue
                if u == 0 and not ((assign >> l) & 1):
                    u = l + 2
                else:
                    u = 1
                    break
            if u == 0:
                conflict = True
                break
            elif u == 1:
                raise RuntimeError(f"RUP hint failed at clause {cid}, hint {h}")
            else:
                assign |= 1 << (u - 2)
        assert conflict, f"RUP did not derive conflict at clause {cid}"

    print(
        f"[sat] FINAL VERIFIED LRAT: struct={len(new_struct)}, edges={len(new_edges)}, "
        f"nOrig={n_orig}, derived={len(new_derived)}, nTotal={n_total}, "
        f"hints={total_hints}, max_lits={max_lits}, max_hints={max_hints}"
    )
    return {
        "struct_entries": new_struct,
        "edge_entries": new_edges,
        "derived": new_derived,
        "all_clauses": all_clauses,
        "n_struct": len(new_struct),
        "n_edges_cl": len(new_edges),
        "n_orig": n_orig,
        "n_derived": len(new_derived),
        "n_total": n_total,
        "total_hints": total_hints,
        "max_lits": max_lits,
        "max_hints": max_hints,
    }


# ---------------------------------------------------------------------------
# 5. Compute & Pre-Verify CapGeomCert, EdgeRefCerts, and EdgeClauseCerts
# ---------------------------------------------------------------------------
def build_cap_geom_cert(data: dict[str, Any]):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    denom = data["denom"]
    cap_pts_Z = data["cap_pts_Z"]
    cap_faces = data["cap_faces"]
    int_edges = data["int_edges"]
    cw_fan = data["cw_fan"]

    piI = pi_ival()
    print(f"[geom] piI width = {piI.hi - piI.lo} ulps")

    # Exact dyadic shift since denom = 2^denom_bits
    denom_bits = denom.bit_length() - 1
    shift = P - denom_bits
    ptsI: list[Pt3I] = []
    for x, y, z in cap_pts_Z:
        p = (Ival.pt(x << shift), Ival.pt(y << shift), Ival.pt(z << shift))
        ptsI.append(p)

    # Check vertex distinctness
    for i in range(n):
        for j in range(i + 1, n):
            a, b = ptsI[i], ptsI[j]
            disj = (
                a[0].hi < b[0].lo or b[0].hi < a[0].lo
                or a[1].hi < b[1].lo or b[1].hi < a[1].lo
                or a[2].hi < b[2].lo or b[2].hi < a[2].lo
            )
            assert disj

    # Distances for all pairs needed (faces + interior edges + fan spokes)
    needed_pairs: set[tuple[int, int]] = set()
    for a, b, c in cap_faces:
        for u, v in ((a, b), (b, c), (c, a), (b, a), (c, b), (a, c)):
            needed_pairs.add((u, v))
    for u, v in int_edges:
        needed_pairs.add((u, v))
        needed_pairs.add((v, u))
    for v in range(n_rim, n):
        for a, b in cyclic_pairs(cw_fan[v]):
            needed_pairs.add((a, v))
            needed_pairs.add((b, v))

    dist3I: dict[tuple[int, int], Ival] = {}
    for u, v in needed_pairs:
        if (v, u) in dist3I:
            dist3I[(u, v)] = dist3I[(v, u)]
        else:
            d = dist_sq3_i(ptsI[u], ptsI[v]).sqrt_exact()
            assert d.lo > 0 and check_dist3_i(ptsI[u], ptsI[v], d)
            dist3I[(u, v)] = d

    # Verify face positive heights
    for a, b, c in cap_faces:
        e1 = sub3_i(ptsI[b], ptsI[a])
        e2 = sub3_i(ptsI[c], ptsI[a])
        hsq = norm_sq3_i(e2).mul(norm_sq3_i(e1)).sub(dot3_i(e2, e1).sq())
        assert hsq.lo > 0

    # Corner angles and angle defects K_I, sinK_I, omcK_I, twoSinHalfK_I
    corner_angs: list[list[Ival]] = [[] for _ in range(n)]
    K_I = [Ival.zero() for _ in range(n)]
    sinK_I = [Ival.zero() for _ in range(n)]
    omcK_I = [Ival.zero() for _ in range(n)]
    twoSinHalfK_I = [Ival.zero() for _ in range(n)]

    for v in range(n_rim, n):
        angs = []
        for a, b in cyclic_pairs(cw_fan[v]):
            L1 = dist3I[(a, v)]
            L2 = dist3I[(b, v)]
            prod = L1.mul(L2)
            assert L1.lo > 0 and L2.lo > 0 and prod.lo > 0
            cos_iv = dot3_i(sub3_i(ptsI[a], ptsI[v]), sub3_i(ptsI[b], ptsI[v])).div(prod)
            ang = compute_arccos_witness(piI, cos_iv)
            assert check_arccos(piI, cos_iv, ang)
            angs.append(ang)
        corner_angs[v] = angs
        Kv = piI.scale_nat(2).sub(sum_ival(angs))
        assert 0 <= Kv.lo and 2 * Kv.hi <= piI.lo and Kv.hi <= piI.lo
        K_I[v] = Kv
        sinK_I[v] = sin_on_half_pi(Kv)
        omcK_I[v] = Ival.one().sub(cos_on_zero_pi(Kv))
        twoSinHalfK_I[v] = sin_on_half_pi(Kv.div_nat(2)).scale_nat(2)

    print(f"[geom] CapGeomCert verified 100%! sum K = {sum(k.hi for k in K_I[n_rim:]) / POW2:.6f} rad")
    return {
        "piI": piI,
        "ptsI": ptsI,
        "dist3I": dist3I,
        "corner_angs": corner_angs,
        "K_I": K_I,
        "sinK_I": sinK_I,
        "omcK_I": omcK_I,
        "twoSinHalfK_I": twoSinHalfK_I,
    }


def build_edge_ref_cert(data: dict[str, Any], geom: dict[str, Any], x: int, p: int, need_global: bool):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cap_faces = data["cap_faces"]
    int_edges = data["int_edges"]
    dir_edge_face = data["dir_edge_face"]
    cw_fan = data["cw_fan"]
    ptsI = geom["ptsI"]
    dist3I = geom["dist3I"]
    piI = geom["piI"]
    K_I = geom["K_I"]
    sinK_I = geom["sinK_I"]
    omcK_I = geom["omcK_I"]

    fR = dir_edge_face[(p, x)]
    fL = dir_edge_face[(x, p)]
    # Find wR, wL
    def third_vert(fi, u, v):
        a, b, c = cap_faces[fi]
        for w in (a, b, c):
            if w != u and w != v:
                return w
        raise AssertionError

    wR = third_vert(fR, p, x)
    wL = third_vert(fL, x, p)
    assert is_cyclic_triple(cap_faces[fR], p, x, wR)
    assert is_cyclic_triple(cap_faces[fL], x, p, wL)

    L_I = dist3I[(p, x)]
    cy_fR = compute_place_third_cy(ptsI[p], ptsI[x], ptsI[wR], L_I)
    cy_fL = compute_place_third_cy(ptsI[x], ptsI[p], ptsI[wL], dist3I[(x, p)])

    p_p2 = (L_I, Ival.zero())
    p_x2 = (Ival.zero(), Ival.zero())
    p_wR2 = place_third_2d_i(ptsI[p], ptsI[x], ptsI[wR], p_p2, p_x2, L_I, cy_fR)
    p_wL2 = place_third_2d_i(ptsI[x], ptsI[p], ptsI[wL], p_x2, p_p2, dist3I[(x, p)], cy_fL)
    aR_I, hR_I = p_wR2[0], p_wR2[1].neg()
    aL_I, hL_I = p_wL2[0], p_wL2[1]

    # Build rim-rooted spanning forest par0 via heavy-leaf Dijkstra with par0[x] = p (when possible)
    # matching verify_r11_tactile.py's `_build_f0_for_root`!
    K_mid = [0.5 * (K_I[v].lo + K_I[v].hi) / POW2 for v in range(n)]
    adj_primal: list[list[int]] = [[] for _ in range(n)]
    for u, v in int_edges:
        adj_primal[u].append(v)
        adj_primal[v].append(u)

    par0 = list(range(n_rim)) + [-1] * (n - n_rim)
    depth0 = [0] * n_rim + [-1] * (n - n_rim)
    pq = []
    for r in range(n_rim):
        for w in adj_primal[r]:
            if w >= n_rim and w != x and depth0[w] == -1:
                depth0[w] = 1
                par0[w] = r
                heapq.heappush(pq, (1, K_mid[w], w))
    while pq:
        du, _, u = heapq.heappop(pq)
        for w in adj_primal[u]:
            if w >= n_rim and w != x and depth0[w] == -1:
                depth0[w] = du + 1
                par0[w] = u
                heapq.heappush(pq, (du + 1, K_mid[w], w))
    if p < n_rim or depth0[p] != -1:
        par0[x] = p
        depth0[x] = (0 if p < n_rim else depth0[p]) + 1
    if any(depth0[w] == -1 for w in range(n_rim, n)):
        pq2 = [(depth0[u], K_mid[u], u) for u in range(n) if depth0[u] != -1]
        heapq.heapify(pq2)
        while pq2:
            du, _, u = heapq.heappop(pq2)
            for w in adj_primal[u]:
                if depth0[w] == -1:
                    depth0[w] = du + 1
                    par0[w] = u
                    heapq.heappush(pq2, (du + 1, K_mid[w], w))
    assert all(d >= 0 for d in depth0)

    # Uncut dual tree BFS starting from fR
    def face_pt2(fi, tri, v):
        a, b, c = cap_faces[fi]
        if v == a:
            return tri[0]
        elif v == b:
            return tri[1]
        else:
            return tri[2]

    def mk_face_tri2(fi, a, b, c, pa, pb, pc):
        fa, fb, fc = cap_faces[fi]
        def get(v):
            return pa if v == a else (pb if v == b else pc)
        return (get(fa), get(fb), get(fc))

    n_faces = len(cap_faces)
    placed: list[Any] = [None] * n_faces
    placed[fR] = mk_face_tri2(fR, p, x, wR, p_p2, p_x2, p_wR2)

    # Build uncut dual adjacency
    dual_adj: list[list[tuple[int, int, int]]] = [[] for _ in range(n_faces)]
    for k_idx, (u, v) in enumerate(int_edges):
        if par0[u] == v or par0[v] == u:
            continue
        f1 = dir_edge_face[(u, v)]
        f2 = dir_edge_face[(v, u)]
        dual_adj[f1].append((f2, u, v))  # f1 has directed edge (u, v), f2 has (v, u)
        dual_adj[f2].append((f1, v, u))

    bfs_steps = []
    fq = deque([fR])
    while fq:
        pf = fq.popleft()
        for cf, u, v in dual_adj[pf]:
            if placed[cf] is None:
                # parent pf has dir edge (u, v); child cf has dir edge (v, u, w')
                w_prime = third_vert(cf, v, u)
                assert has_dir_edge(cap_faces[pf], u, v)
                assert is_cyclic_triple(cap_faces[cf], v, u, w_prime)
                pv = face_pt2(pf, placed[pf], v)
                pu = face_pt2(pf, placed[pf], u)
                cy_w = compute_place_third_cy(ptsI[v], ptsI[u], ptsI[w_prime], dist3I[(v, u)])
                pw = place_third_2d_i(ptsI[v], ptsI[u], ptsI[w_prime], pv, pu, dist3I[(v, u)], cy_w)
                placed[cf] = mk_face_tri2(cf, v, u, w_prime, pv, pu, pw)
                bfs_steps.append((pf, cf, u, v, w_prime, cy_w))
                fq.append(cf)

    assert all(pl is not None for pl in placed), f"BFS did not cover all {n_faces} faces!"
    assert len(bfs_steps) == n_faces - 1

    # Fan walk around x starting from p
    rot_x = rotate_after(cw_fan[x], p)
    fan_cys: list[Ival] = []
    fan_pts: dict[int, Pt2I] = {}
    s_prev = p
    p_prev = p_p2
    for s_next in rot_x:
        cy = compute_place_third_cy(ptsI[s_prev], ptsI[x], ptsI[s_next], dist3I[(s_prev, x)])
        p_next = place_third_2d_i(ptsI[s_prev], ptsI[x], ptsI[s_next], p_prev, p_x2, dist3I[(s_prev, x)], cy)
        fan_cys.append(cy)
        fan_pts[s_next] = p_next
        s_prev = s_next
        p_prev = p_next

    # Canonical vertex face (first face containing v) & q0_I, δ0_hi, q0Norm_hi, dpEx_I, dxEx_I
    v_faces: list[list[int]] = [[] for _ in range(n)]
    for fi, (a, b, c) in enumerate(cap_faces):
        v_faces[a].append(fi)
        v_faces[b].append(fi)
        v_faces[c].append(fi)

    q0_I: list[Pt2I] = [(Ival.zero(), Ival.zero()) for _ in range(n)]
    delta0_hi = [0] * n
    q0_norm_hi = [0] * n
    dpEx_I = [Ival.zero() for _ in range(n)]
    dxEx_I = [Ival.zero() for _ in range(n)]
    q0_face = [0] * n
    for v in range(n_rim, n):
        q0_face[v] = v_faces[v][0]
        if v == x:
            q0_I[v] = p_x2
        elif v in fan_pts:
            q0_I[v] = fan_pts[v]
        else:
            f0 = v_faces[v][0]
            q0_I[v] = face_pt2(f0, placed[f0], v)
        d0 = 0
        for fi in v_faces[v]:
            pt_f = face_pt2(fi, placed[fi], v)
            d0 = max(d0, dist2_hi(pt_f, q0_I[v]))
        delta0_hi[v] = d0
        q0_norm_hi[v] = norm2_hi(q0_I[v])
        dpEx_I[v] = sinK_I[v].mul(q0_I[v][0]).sub(omcK_I[v].mul(q0_I[v][1]))
        dxEx_I[v] = omcK_I[v].mul(q0_I[v][0]).add(sinK_I[v].mul(q0_I[v][1]))

    # f0Paths: list of edge indices along par0 path from w to rim
    edge_to_idx = {e: k for k, e in enumerate(int_edges)}
    f0_paths: list[list[int]] = [[] for _ in range(n)]
    for w in range(n_rim, n):
        path_k = []
        u = w
        while u >= n_rim:
            pu = par0[u]
            k = edge_to_idx[(min(u, pu), max(u, pu))]
            path_k.append(k)
            u = pu
        f0_paths[w] = path_k

    # Optional GlobalFpWitness
    glob_witness = None
    M_glob_hi = None
    if need_global:
        glob_witness, M_glob_hi = compute_global_fp_witness(
            data, geom, x, p, fR, q0_I, delta0_hi, f0_paths
        )

    return {
        "x": x,
        "p": p,
        "fR": fR,
        "fL": fL,
        "wR": wR,
        "wL": wL,
        "L_I": L_I,
        "aR_I": aR_I,
        "hR_I": hR_I,
        "aL_I": aL_I,
        "hL_I": hL_I,
        "q0_I": q0_I,
        "delta0_hi": delta0_hi,
        "q0_norm_hi": q0_norm_hi,
        "dpEx_I": dpEx_I,
        "dxEx_I": dxEx_I,
        "f0_paths": f0_paths,
        "M_glob_hi": M_glob_hi,
        # Witness
        "cy_fR": cy_fR,
        "cy_fL": cy_fL,
        "par0": par0,
        "depth0": depth0,
        "bfs_steps": bfs_steps,
        "fan_cys": fan_cys,
        "q0_face": q0_face,
        "glob_witness": glob_witness,
    }


def compute_global_fp_witness(data, geom, x, p, fR, q0_I, delta0_hi, f0_paths):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cap_faces = data["cap_faces"]
    int_edges = data["int_edges"]
    dist3I = geom["dist3I"]
    piI = geom["piI"]
    K_I = geom["K_I"]
    int_verts = list(range(n_rim, n))

    sum_d0_K_I = sum_ival([K_I[w].scale_nat(len(f0_paths[w])) for w in int_verts])
    Theta_cap_I = sum_ival([K_I[w] for w in int_verts])
    if not (0 <= sum_d0_K_I.lo and sum_d0_K_I.hi <= piI.lo and 2 * sum_d0_K_I.div_nat(2).hi <= piI.lo):
        return None, None
    sin_glob = sin_on_half_pi(sum_d0_K_I.div_nat(2)).scale_nat(2)

    # dq_hi on interior vertices
    dq_hi = [[0] * n for _ in range(n)]
    for i, w in enumerate(int_verts):
        for u in int_verts[i + 1 :]:
            d = dist2_hi(q0_I[w], q0_I[u])
            dq_hi[w][u] = d
            dq_hi[u][w] = d

    J_q_hi = [0] * n
    for u in int_verts:
        rhs = sum_ival([K_I[w].mul(Ival.pt(dq_hi[w][u] + delta0_hi[w] + delta0_hi[u])) for w in int_verts if w != u])
        J_q_hi[u] = max(0, rhs.hi)

    # Weighted Dijkstra interior vertex paths from x (matching verify_r11_tactile.py!)
    int_adj: list[list[int]] = [[] for _ in range(n)]
    for u, v in int_edges:
        if u >= n_rim and v >= n_rim:
            int_adj[u].append(v)
            int_adj[v].append(u)
    fR_verts = set(cap_faces[fR])
    sin_g_f = sin_glob.hi / POW2
    Th_f = Theta_cap_I.hi / POW2
    dist_d = {u: math.inf for u in int_verts}
    parent_d: dict[int, int] = {}
    dist_d[x] = 0.0
    pq_d = [(0.0, x)]
    while pq_d:
        du, u = heapq.heappop(pq_d)
        if du > dist_d[u] + 1e-15:
            continue
        for w in int_adj[u]:
            on_anc = (u == x and (w in fR_verts))
            extra_r = 0.0 if on_anc else (((J_q_hi[x] + 2 * delta0_hi[x]) / POW2) if u == x else 0.0)
            nd = (
                du + extra_r
                + (0.0 if on_anc else sin_g_f * (dist3I[(u, w)].hi / POW2))
                + (J_q_hi[w] + 2 * delta0_hi[w]) / POW2
                + Th_f * 0.05
            )
            if nd < dist_d[w]:
                dist_d[w] = nd
                parent_d[w] = u
                heapq.heappush(pq_d, (nd, w))

    paths: list[list[int]] = [[] for _ in range(n)]
    paths[x] = [x]
    for z in int_verts:
        if z == x:
            continue
        pth = []
        cur = z
        while cur != x:
            pth.append(cur)
            cur = parent_d[cur]
        pth.append(x)
        pth.reverse()
        paths[z] = pth

    # Fixed-point iteration in floats -> inflate slightly -> verify exact integer strict contraction!
    M = [0.0] * n
    sin_g_f = sin_glob.hi / POW2
    K_f = [K_I[v].hi / POW2 for v in range(n)]
    Th_f = Theta_cap_I.hi / POW2
    for _ in range(200):
        M_new = [0.0] * n
        for z in int_verts:
            path = paths[z]
            on_anc = len(path) >= 2 and (path[1] in fR_verts)
            jvs = (path[1:] if on_anc else path) if len(path) >= 2 else [x]
            es = 0.0
            for i in range(len(path) - 1):
                if i == 0 and on_anc:
                    continue
                es += sin_g_f * (dist3I[(path[i], path[i + 1])].hi / POW2)
            jc = sum((J_q_hi[u] + 2 * delta0_hi[u]) / POW2 for u in jvs)
            jl = sum((Th_f - K_f[u]) * M[u] + sum(K_f[w] * M[w] for w in int_verts if w != u) for u in jvs)
            M_new[z] = es + jc + jl
        if max(M_new) > 1e6:
            return None, None
        if max(abs(M_new[z] - M[z]) for z in int_verts) < 1e-18:
            M = M_new
            break
        M = M_new

    # Scale up slightly (1 + 1e-9) + tiny epsilon to ensure strict integer inequality
    M_cand = [0] * n
    for z in int_verts:
        M_cand[z] = max(1, int(M[z] * (1.0 + 1e-6) * POW2) + (1 << 80))

    # Refine / check strict contraction exactly mirroring checkGlobalFpWitness
    for _ in range(30):
        ok = True
        new_M = list(M_cand)
        for z in int_verts:
            path = paths[z]
            on_anc = len(path) >= 2 and (path[1] in fR_verts)
            jvs = (path[1:] if on_anc else path) if len(path) >= 2 else [x]
            edge_sum = sum_ival([
                Ival.zero() if (i == 0 and on_anc) else sin_glob.mul(dist3I[(path[i], path[i + 1])])
                for i in range(len(path) - 1)
            ])
            jump_const = sum_ival([Ival.pt(J_q_hi[u] + 2 * delta0_hi[u]) for u in jvs])
            jump_lin = sum_ival([
                Theta_cap_I.sub(K_I[u]).mul(Ival.pt(M_cand[u])).add(
                    sum_ival([K_I[w].mul(Ival.pt(M_cand[w])) for w in int_verts if w != u])
                )
                for u in jvs
            ])
            tot = edge_sum.add(jump_const).add(jump_lin)
            if not (tot.hi < M_cand[z]):
                ok = False
                new_M[z] = tot.hi + max(1 << 80, tot.hi // 1000000)
        if ok:
            break
        M_cand = new_M
    else:
        return None, None

    M_glob_hi = [0] * n
    for z in int_verts:
        M_glob_hi[z] = M_cand[z] + delta0_hi[z]

    return {
        "sum_d0_K_I": sum_d0_K_I,
        "Theta_cap_I": Theta_cap_I,
        "dq_hi": dq_hi,
        "J_q_hi": J_q_hi,
        "paths": paths,
        "M_cand_hi": M_cand,
    }, M_glob_hi


def compute_rb_bound_py(data, geom, ref, barS, barS_no_x, dq_map):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    int_edges = data["int_edges"]
    K_I = geom["K_I"]
    dist3I = geom["dist3I"]
    piI = geom["piI"]
    x, p = ref["x"], ref["p"]
    barS_set = set(barS)

    def in_loc_edge(k):
        u, v = int_edges[k]
        return (u in barS_set or v in barS_set) and not ((u == x and v == p) or (u == p and v == x))

    int_verts = list(range(n_rim, n))
    Omega_loc_I = sum_ival([
        K_I[w].scale_nat(sum(1 for k in ref["f0_paths"][w] if in_loc_edge(k)))
        for w in int_verts
    ])
    Theta_S_I = sum_ival([K_I[w] for w in barS_no_x])
    half_Om = Omega_loc_I.div_nat(2)
    if not (
        0 <= Omega_loc_I.lo and Omega_loc_I.hi <= piI.lo and 2 * half_Om.hi <= piI.lo
        and 0 <= Theta_S_I.lo and 2 * Theta_S_I.hi < POW2
    ):
        return None
    sin_half_Om = Omega_loc_I
    adj_set = set()
    for u, v in int_edges:
        adj_set.add((u, v))
        adj_set.add((v, u))

    e_edge = 0
    for w in barS_no_x:
        be = 0
        for q in barS:
            if (w, q) in adj_set:
                be = max(be, sin_half_Om.mul(dist3I[(w, q)]).hi)
        e_edge += be
    e_d0 = sum(2 * ref["delta0_hi"][u] for u in barS)

    d_jump_terms = []
    for w in barS_no_x:
        dj = 0
        for u in barS:
            d = 0 if w == u else dq_map[(min(w, u), max(w, u))]
            dj = max(dj, d + ref["delta0_hi"][w] + ref["delta0_hi"][u])
        d_jump_terms.append(K_I[w].mul(Ival.pt(dj)))
    e_jump_I = sum_ival(d_jump_terms)
    num_I = Ival.pt(e_edge + e_d0 + e_jump_I.hi)
    den_I = Ival.one().sub(Theta_S_I.scale_nat(2))
    m_rb = num_I.div(den_I).hi
    return m_rb if m_rb >= 0 else None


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


def find_witness_cands_mp(L_I: Ival, aR_I: Ival, hR_I: Ival, aL_I: Ival, hL_I: Ival,
                          dx_I: Ival, dp_I: Ival, th_I: Ival, sin_hi_I: Ival):
    """Exact mpmath intersection-polygon centroid + edge witness candidates (matches verify_r11_tactile.py!)."""
    mp.mp.dps = 110
    def mid(I: Ival):
        return (mp.mpf(I.lo) + mp.mpf(I.hi)) / (2 * mp.mpf(POW2))
    L_xp = mid(L_I); aR = mid(aR_I); hR = mid(hR_I); aL = mid(aL_I); hL = mid(hL_I)
    dx_mid = mid(dx_I); dp_mid = mid(dp_I); th_mid = mid(th_I)
    dp_lo = mp.mpf(dp_I.lo) / mp.mpf(POW2)
    sin_hi = mp.mpf(sin_hi_I.hi) / mp.mpf(POW2)

    cands = []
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

    t_lim = dp_lo / (L_xp * sin_hi) if sin_hi > 0 else mp.mpf(1)
    if mp.mpf("0.5") < t_lim:
        cands.append((mp.mpf("0.5"), mp.mpf(0)))
    for frac in ("0.5", "0.25", "0.75", "0.1", "0.9", "0.02", "0.98"):
        f = mp.mpf(frac)
        t = min(mp.mpf("0.5"), t_lim * f) if f <= mp.mpf("0.5") else min(mp.mpf("0.98"), t_lim * f)
        if 0 < t < 1:
            cands.append((t, mp.mpf(0)))
    for t_s, s_s in (("0.5", "0.0"), ("0.25", "0.0"), ("0.1", "0.0"), ("0.05", "0.0"), ("0.01", "0.0"),
                     ("0.5", "0.1"), ("0.2", "0.2"), ("0.05", "0.05")):
        cands.append((mp.mpf(t_s), mp.mpf(s_s)))
    return cands


def build_edge_clause_cert(data, geom, ref, x, p, ins, outs, allow_glob: bool):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cw_fan = data["cw_fan"]
    K_I = geom["K_I"]
    piI = geom["piI"]
    twoSinHalfK_I = geom["twoSinHalfK_I"]

    # Compute barS (BFS from x on interior vertices avoiding outs ∪ {p})
    outs_set = set(outs)
    barS_set = {x}
    q = deque([x])
    while q:
        v = q.popleft()
        for u in cw_fan[v]:
            if u >= n_rim and u != p and u != x and u not in outs_set and u not in barS_set:
                barS_set.add(u)
                q.append(u)
    barS = sorted(barS_set)
    barS_no_x = [v for v in barS if v != x]
    ins_set = set(ins)

    # Check vacuous
    if any(z == x or z in outs_set or z not in barS_set for z in ins):
        return {
            "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
            "vacuous": True, "dqPairs": [], "useRb": False, "useGlob": False,
            "fanFp": None, "kind": ("direct", 0, 0),
        }, "vacuous"

    # Compute O(1) octagonal upper-bound distances on barS (matches `dist2OctHi` in EdgeClauseCertFast!)
    dq_map: dict[tuple[int, int], int] = {}
    for i, a in enumerate(barS):
        for b in barS[i + 1 :]:
            pa, pb = ref["q0_I"][a], ref["q0_I"][b]
            dx = max(pa[0].hi - pb[0].lo, pb[0].hi - pa[0].lo)
            dy = max(pa[1].hi - pb[1].lo, pb[1].hi - pa[1].lo)
            M, m = (dx, dy) if dx >= dy else (dy, dx)
            dq_map[(a, b)] = M + (107 * m + 255) // 256

    def try_config(use_rb: bool, use_glob: bool, use_fan_fp: bool):
        m_rb = None
        if use_rb:
            m_rb = compute_rb_bound_py(data, geom, ref, barS, barS_no_x, dq_map)
            if m_rb is None:
                return None
        if use_glob and ref["M_glob_hi"] is None:
            return None
        if barS_no_x and not (use_rb or use_glob):
            return None

        M_init = {}
        for z in barS_no_x:
            if use_rb and use_glob:
                M_init[z] = min(m_rb + ref["delta0_hi"][z], ref["M_glob_hi"][z])
            elif use_rb:
                M_init[z] = m_rb + ref["delta0_hi"][z]
            elif use_glob:
                M_init[z] = ref["M_glob_hi"][z]
            else:
                M_init[z] = 0
            if M_init[z] < 0:
                return None

        fan_fp = None
        M_final = dict(M_init)
        if use_fan_fp and barS_no_x:
            rot_x = set(rotate_after(cw_fan[x], p))
            T = [z for z in barS_no_x if z in rot_x]
            if T:
                # Fixed-point iteration on T
                T_set = set(T)
                M_cand = {z: max(1, M_init[z]) for z in barS_no_x}
                th_o = {}
                for z in T:
                    others = [w for w in barS_no_x if w != z]
                    th_o_I = sum_ival([K_I[w] for w in others])
                    if th_o_I.lo < 0:
                        return None
                    th_o[z] = th_o_I.hi

                # Float iteration first
                Mf = {z: M_cand[z] / POW2 for z in barS_no_x}
                for _ in range(80):
                    Mf_new = dict(Mf)
                    for z in T:
                        th_f = th_o[z] / POW2
                        c1 = (1.0 + th_f) * (K_I[z].hi / POW2) * Mf[z]
                        so = sum(
                            (K_I[w].hi / POW2) * ((dq_map[(min(w, z), max(w, z))] / POW2) + Mf[w])
                            for w in barS_no_x if w != z
                        )
                        Mf_new[z] = c1 + (2.0 + th_f) * so
                    if max(Mf_new[z] for z in T) > 1e6:
                        Mf_new = None
                        break
                    if max(abs(Mf_new[z] - Mf[z]) for z in T) < 1e-18:
                        Mf = Mf_new
                        break
                    Mf = Mf_new
                if Mf is not None:
                    M_try = {}
                    for z in T:
                        M_try[z] = max(1, int(Mf[z] * (1.0 + 1e-5) * POW2) + (1 << 80))
                    # Check & tighten strictly in exact Ival P
                    for _ in range(25):
                        ok = True
                        M_all = {z: (M_try[z] if z in T_set else max(1, M_init[z])) for z in barS_no_x}
                        for z in T:
                            others = [w for w in barS_no_x if w != z]
                            th_hi = th_o[z]
                            c1 = Ival.pt(POW2 + th_hi).mul(K_I[z].mul(Ival.pt(M_try[z])))
                            so = sum_ival([
                                K_I[w].mul(Ival.pt(dq_map[(min(w, z), max(w, z))] + M_all[w]))
                                for w in others
                            ])
                            c2 = Ival.pt(2 * POW2 + th_hi).mul(so)
                            rhs_hi = c1.add(c2).hi
                            if not (rhs_hi < M_try[z]):
                                ok = False
                                M_try[z] = rhs_hi + max(1 << 80, rhs_hi // 100000)
                        if ok:
                            # Only accept if strictly improves at least one z
                            if any(M_try[z] < M_init[z] for z in T):
                                fan_fp = (T, [(z, M_try[z]) for z in T])
                                for z in barS_no_x:
                                    M_final[z] = M_try[z] if z in T_set else max(1, M_init[z])
                            break

        # Linearization error e_tot_hi (mirroring checkEdgeClauseCert)
        Theta_no_x = sum_ival([K_I[z] for z in barS_no_x])
        half_Th = Theta_no_x.div_nat(2)
        if not (0 <= Theta_no_x.lo and Theta_no_x.hi <= piI.lo and 2 * half_Th.hi <= piI.lo):
            return None
        epos_I = sum_ival([twoSinHalfK_I[z].mul(Ival.pt(M_final[z])) for z in barS_no_x])
        Rmax = 0
        for z in barS_no_x:
            Rmax = max(Rmax, ref["q0_norm_hi"][z] + M_final[z])
        sumKsq_I = sum_ival([K_I[z].sq() for z in barS_no_x])
        erot1_I = Theta_no_x.sq().sub(sumKsq_I).div_nat(2).mul(Ival.pt(Rmax))
        erot2_ok = True
        erot2_terms = []
        for z in barS_no_x:
            rem = Ival.pt(Theta_no_x.hi).sub(K_I[z])
            half_rem = rem.div_nat(2)
            if not (0 <= rem.lo and 2 * half_rem.hi <= piI.lo):
                erot2_ok = False
                break
            s2 = rem
            erot2_terms.append(twoSinHalfK_I[z].mul(s2).mul(Ival.pt(ref["q0_norm_hi"][z] + M_final[z])))
        erot_hi = min(erot1_I.hi, sum_ival(erot2_terms).hi) if erot2_ok else erot1_I.hi
        e_tot_hi = 0 if not barS_no_x else max(0, erot_hi) + max(0, epos_I.hi)

        th_lo_I = K_I[x].add(sum_ival([K_I[z] for z in ins]))
        th_hi_I = K_I[x].add(Theta_no_x)
        th_I = Ival(th_lo_I.lo, th_hi_I.hi)
        dx_sum_I = sum_ival([ref["dxEx_I"][z] if z in ins_set else ref["dxEx_I"][z].hull_zero() for z in barS_no_x])
        dp_sum_I = sum_ival([ref["dpEx_I"][z] if z in ins_set else ref["dpEx_I"][z].hull_zero() for z in barS_no_x])
        dx_I = dx_sum_I.add(Ival(-e_tot_hi, e_tot_hi))
        dp_I = dp_sum_I.add(Ival(-e_tot_hi, e_tot_hi))

        L_I, aR_I, hR_I, aL_I, hL_I = ref["L_I"], ref["aR_I"], ref["hR_I"], ref["aL_I"], ref["hL_I"]
        if dp_I.lo <= 0 or th_I.lo < 0 or 2 * th_I.hi > piI.lo:
            return None

        # Try 1: Direct witness & Anti-wrapping witness (mpmath exact polygon centroid + edge witnesses)
        sin_th_I = sin_on_half_pi(th_I)
        cands = find_witness_cands_mp(L_I, aR_I, hR_I, aL_I, hL_I, dx_I, dp_I, th_I, sin_th_I)
        for t_mp, s_mp in cands:
            t0 = max(0, min(POW2, int(mp.nint(t_mp * POW2))))
            s0 = max(0, min(POW2 - t0, int(mp.nint(s_mp * POW2))))
            if check_edge_witness_ival(piI, L_I, aR_I, hR_I, aL_I, hL_I, th_I, dx_I, dp_I, t0, s0):
                return ("direct", t0, s0), fan_fp
            if s0 == 0:
                t0_I = Ival.pt(t0)
                u_I = t0_I.mul(L_I)
                yj_I = u_I.mul(K_I[x]).add(Ival.pt(e_tot_hi)).add(
                    sum_ival([
                        (u_I.mul(K_I[z]).sub(ref["dpEx_I"][z]))
                        if z in ins_set
                        else (u_I.mul(K_I[z]).sub(ref["dpEx_I"][z])).hull_zero()
                        for z in barS_no_x
                    ])
                )
                if check_edge_witness_antiwrap_ival(piI, L_I, aR_I, hR_I, hL_I, th_I, dx_I, dp_I, t0, yj_I.hi):
                    return ("directAw", t0), fan_fp

        # Try 2: Adaptive crossing
        for tc_num, tc_den in ((1, 2), (1, 4), (3, 4), (1, 10), (9, 10), (1, 8), (3, 8), (5, 8), (7, 8)):
            tc = (tc_num * POW2) // tc_den
            if check_adaptive_crossing_ival(piI, L_I, aR_I, hR_I, hL_I, th_I, dx_I, dp_I, tc):
                return ("adapt", tc), fan_fp

        # Try 3: Correlated base-edge crossing
        sinHi = sin_pt(th_I.hi)
        sinLo = sin_pt(th_I.lo)
        if sinHi.lo > 0 and sinLo.lo > 0:
            cosHi = cos_pt(th_I.hi)
            cosLo = cos_pt(th_I.lo)
            c_lo = cosHi.div(sinHi).lo
            c_hi = cosLo.div(sinLo).hi
            if c_lo >= 0 and c_hi >= 0:
                xs_lo_sum = sum_ival([
                    (ref["dxEx_I"][z].add(Ival.pt(c_lo).mul(ref["dpEx_I"][z])))
                    if z in ins_set
                    else (ref["dxEx_I"][z].add(Ival.pt(c_lo).mul(ref["dpEx_I"][z]))).hull_zero()
                    for z in barS_no_x
                ])
                xs_hi_sum = sum_ival([
                    (ref["dxEx_I"][z].add(Ival.pt(c_hi).mul(ref["dpEx_I"][z])))
                    if z in ins_set
                    else (ref["dxEx_I"][z].add(Ival.pt(c_hi).mul(ref["dpEx_I"][z]))).hull_zero()
                    for z in barS_no_x
                ])
                err_lo = Ival.pt(e_tot_hi).mul(Ival.pt(POW2 + c_lo))
                err_hi = Ival.pt(e_tot_hi).mul(Ival.pt(POW2 + c_hi))
                xs_I = Ival(xs_lo_sum.sub(err_lo).lo, xs_hi_sum.add(err_hi).hi)
                if check_base_crossing_ival(piI, L_I, hR_I, hL_I, th_I, dp_I, xs_I):
                    return ("base",), fan_fp

        return None

    # Escalation order: fast rb -> rb + fanFp -> rb+glob -> rb+glob+fanFp -> glob -> glob+fanFp
    configs = [(True, False, False), (True, False, True)]
    if allow_glob and ref["M_glob_hi"] is not None:
        configs += [
            (True, True, False),
            (True, True, True),
            (False, True, False),
            (False, True, True),
        ]

    for use_rb, use_glob, use_fan_fp in configs:
        res = try_config(use_rb, use_glob, use_fan_fp)
        if res is not None:
            kind, fan_fp = res
            need_dq = use_rb or (fan_fp is not None)
            dq_pairs = [(a, b, d) for (a, b), d in sorted(dq_map.items())] if need_dq else []
            return {
                "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                "vacuous": False, "dqPairs": dq_pairs, "useRb": use_rb, "useGlob": use_glob,
                "fanFp": fan_fp, "kind": kind,
            }, kind[0] + ("+glob" if use_glob else "") + ("+fp" if fan_fp else "")

    return None, "FAIL"


# ---------------------------------------------------------------------------
# 6. Packing & Lean Code Emission Helpers
# ---------------------------------------------------------------------------
def pack_clause(lits: list[int]) -> int:
    acc = 0
    for l in reversed(lits):
        acc = (acc << 16) + l
    return acc


def pack_hints(hints: list[int]) -> int:
    acc = 0
    for h in reversed(hints):
        acc = (acc << 20) + (h + 1)
    return acc


def fmt_ival(I: Ival) -> str:
    return f"⟨{I.lo}, {I.hi}⟩"


def fmt_pt2(p: Pt2I) -> str:
    return f"({fmt_ival(p[0])}, {fmt_ival(p[1])})"


def fmt_pt3(p: Pt3I) -> str:
    return f"({fmt_ival(p[0])}, {fmt_ival(p[1])}, {fmt_ival(p[2])})"


def fmt_fin(n: int, v: int) -> str:
    return f"⟨{v}, by decide⟩"


def emit_ctree(vals: list[int], lo: int, hi: int) -> str:
    if hi - lo == 1:
        return f"(CTree.leaf {vals[lo]})"
    mid = (lo + hi) // 2
    l_s = emit_ctree(vals, lo, mid)
    r_s = emit_ctree(vals, mid, hi)
    return f"(CTree.split {mid} {l_s} {r_s})"


def write_if_changed(path: Path, text: str) -> None:
    if path.exists() and path.read_text(encoding="utf-8") == text:
        return
    path.write_text(text, encoding="utf-8")


def emit_chunked_list_defs(base_name: str, ty: str, items: list[str], sub_size: int = 200) -> str:
    if len(items) <= sub_size:
        body = ",\n  ".join(items)
        return f"@[expose] def {base_name} : List ({ty}) := [\n  {body}\n]"
    parts = []
    names = []
    for k in range(0, len(items), sub_size):
        sub_name = f"{base_name}_p{k // sub_size}"
        body = ",\n  ".join(items[k : k + sub_size])
        parts.append(f"@[expose] def {sub_name} : List ({ty}) := [\n  {body}\n]")
        names.append(sub_name)
    parts.append(f"@[expose] def {base_name} : List ({ty}) :=\n  " + " ++ ".join(names))
    return "\n\n".join(parts)


def emit_fin_fn(n: int, items: list[str], ret_ty: str, default: str) -> str:
    lines = [f"fun i : Fin {n} => match i.val with"]
    for idx, val in enumerate(items):
        if val != default:
            lines.append(f"  | {idx} => {val}")
    lines.append(f"  | _ => {default}")
    return "\n".join(lines)


def emit_struct_clause(sc: tuple) -> str:
    tag = sc[0]
    if tag == "alo":
        return f".alo {sc[1]}"
    elif tag == "amo":
        return f".amo {sc[1]} {sc[2]} {sc[3]}"
    elif tag == "anti":
        return f".anti {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "irref":
        return f".irref {sc[1]}"
    elif tag == "parAnc":
        return f".parAnc {sc[1]} {sc[2]} {sc[3]}"
    elif tag == "prop":
        return f".prop {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "upProp":
        return f".upProp {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "upRim":
        return f".upRim {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "acycDD":
        return f".acycDD {sc[1]} {sc[2]}"
    elif tag == "acycDP":
        return f".acycDP {sc[1]} {sc[2]} {sc[3]}"
    elif tag == "trans":
        return f".trans {sc[1]} {sc[2]} {sc[3]}"
    raise ValueError(tag)


def emit_edge_clause_cert(cert: dict[str, Any]) -> str:
    kind = cert["kind"]
    if kind[0] == "direct":
        kind_s = f".direct ({kind[1]}) ({kind[2]})"
    elif kind[0] == "directAw":
        kind_s = f".directAw ({kind[1]})"
    elif kind[0] == "adapt":
        kind_s = f".adapt ({kind[1]})"
    else:
        kind_s = ".base"

    if cert["fanFp"] is None:
        ffp_s = "none"
    else:
        T, m_try = cert["fanFp"]
        t_s = "[" + ", ".join(str(v) for v in T) + "]"
        mt_s = "[" + ", ".join(f"({v}, {m})" for v, m in m_try) + "]"
        ffp_s = f"some ⟨{t_s}, {mt_s}⟩"

    ins_s = "[" + ", ".join(str(v) for v in cert["ins"]) + "]"
    outs_s = "[" + ", ".join(str(v) for v in cert["outs"]) + "]"
    bar_s = "[" + ", ".join(str(v) for v in cert["barS"]) + "]"
    return (
        f"⟨{cert['x']}, {cert['p']}, {ins_s}, {outs_s}, {bar_s}, "
        f"{'true' if cert['vacuous'] else 'false'}, "
        f"{'true' if cert['useRb'] else 'false'}, {'true' if cert['useGlob'] else 'false'}, "
        f"{ffp_s}, {kind_s}⟩"
    )


# ---------------------------------------------------------------------------
# 7. Main Export Pipeline
# ---------------------------------------------------------------------------
def main():
    t_start = time.time()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    data = load_and_verify_mesh()
    sat = build_sat_and_lrat(data)
    geom = build_cap_geom_cert(data)

    # Identify distinct used (x, p) edges and certify them!
    edge_entries = sat["edge_entries"]
    used_edges = sorted({(meta[0], meta[1]) for meta, _ in edge_entries})
    edge_to_id = {ep: i for i, ep in enumerate(used_edges)}
    print(f"[cert] distinct used (x, p) edges = {len(used_edges)} (for {len(edge_entries)} clauses)")

    # First pass: build EdgeRefCert WITHOUT global FP (fast!), try all clauses on each edge;
    # rebuild ONLY the edges where any clause needs global FP!
    refs_list: list[dict[str, Any]] = []
    clauses_by_edge: dict[tuple[int, int], list[int]] = {ep: [] for ep in used_edges}
    for ci, (meta, _) in enumerate(edge_entries):
        clauses_by_edge[(meta[0], meta[1])].append(ci)

    certs_list: list[dict[str, Any] | None] = [None] * len(edge_entries)
    stats: dict[str, int] = {}
    n_glob_edges = 0
    for ei, (x, p) in enumerate(used_edges):
        ref = build_edge_ref_cert(data, geom, x, p, need_global=False)
        failed = []
        for ci in clauses_by_edge[(x, p)]:
            _, _, ins, outs, _ = edge_entries[ci][0]
            cert, tag = build_edge_clause_cert(data, geom, ref, x, p, ins, outs, allow_glob=False)
            if cert is None:
                failed.append(ci)
            else:
                certs_list[ci] = cert
                stats[tag] = stats.get(tag, 0) + 1
        if failed:
            n_glob_edges += 1
            ref = build_edge_ref_cert(data, geom, x, p, need_global=True)
            assert ref["M_glob_hi"] is not None, f"Global FP failed on edge ({x}, {p})!"
            for ci in failed:
                _, _, ins, outs, _ = edge_entries[ci][0]
                cert, tag = build_edge_clause_cert(data, geom, ref, x, p, ins, outs, allow_glob=True)
                assert cert is not None, f"Clause {ci} on edge ({x}, {p}) failed even with Global FP!"
                certs_list[ci] = cert
                stats[tag] = stats.get(tag, 0) + 1
        refs_list.append(ref)

    assert all(c is not None for c in certs_list)
    print(f"[cert] ALL {len(certs_list)}/{len(certs_list)} used edge clauses CERTIFIED at P={P}, m={M_TRIG}!")
    print(f"[cert] global FP needed on {n_glob_edges}/{len(used_edges)} edges; breakdown: {stats}")

    # -----------------------------------------------------------------------
    # Emit Lean Modules
    # -----------------------------------------------------------------------
    n = data["n_cap"]
    n_rim = data["n_rim"]
    n_faces = len(data["cap_faces"])
    n_int_edges = len(data["int_edges"])
    max_deg = data["max_deg"]

    # 1. Data.lean
    print("[emit] Data.lean")
    verts_s = ",\n  ".join(f"({x}, {y}, {z})" for x, y, z in data["vertsZ"])
    tris_s = ",\n  ".join(f"({a}, {b}, {c})" for a, b, c in data["tris"])
    cap_faces_s = ",\n  ".join(f"({a}, {b}, {c})" for a, b, c in data["cap_faces"])
    int_edges_s = ",\n  ".join(f"({u}, {v})" for u, v in data["int_edges"])
    vmaps_s = "\n".join(
        f"  | {k} => [" + ", ".join(str(v) for v in data["vmaps"][k]) + "]"
        for k in range(4)
    )
    dual_tree_s = ", ".join(f"({pf}, {d})" for pf, d in data["dual_tree"])
    cw_fan_s = "\n".join(
        f"  | {v} => [" + ", ".join(str(u) for u in data["cw_fan"][v]) + "]"
        for v in range(n_rim, n)
    )
    dir_entries = sorted(data["dir_edge_face"].items())
    # Group dirEdgeFace by first vertex u for super-fast O(deg) kernel lookup!
    dir_by_u: dict[int, list[tuple[int, int]]] = {}
    for (u, v), fi in dir_entries:
        dir_by_u.setdefault(u, []).append((v, fi))
    dir_match_lines = []
    for u in range(n):
        if u in dir_by_u:
            arms = " ".join(f"| {v} => some {fi}" for v, fi in dir_by_u[u])
            dir_match_lines.append(f"  | {u} => match b.val with {arms} | _ => none")
    dir_match_s = "\n".join(dir_match_lines)

    # Compute exact BFS parents for `cap0` so `int_connected_to_rim` and `dual_connected`
    # have short, fast, zero-sorry proofs!
    cap_par_rim = [i for i in range(n)]
    cap_dep_rim = [-1] * n
    q = deque(range(n_rim))
    for r in range(n_rim):
        cap_dep_rim[r] = 0
    adj_cap = [[] for _ in range(n)]
    for u, v in data["int_edges"]:
        adj_cap[u].append(v)
        adj_cap[v].append(u)
    while q:
        u = q.popleft()
        for w in adj_cap[u]:
            if cap_dep_rim[w] == -1:
                cap_dep_rim[w] = cap_dep_rim[u] + 1
                cap_par_rim[w] = u
                q.append(w)
    assert all(d >= 0 for d in cap_dep_rim)

    # Dual BFS for cap0 (from face 0)
    cap_dual_adj = [[] for _ in range(n_faces)]
    for fl in data["edge_faces"].values():
        if len(fl) == 2:
            cap_dual_adj[fl[0]].append(fl[1])
            cap_dual_adj[fl[1]].append(fl[0])
    cap_fpar = [-1] * n_faces
    cap_fdep = [0] * n_faces
    cap_fpar[0] = 0
    fq = deque([0])
    while fq:
        u = fq.popleft()
        for w in cap_dual_adj[u]:
            if cap_fpar[w] == -1:
                cap_fpar[w] = u
                cap_fdep[w] = cap_fdep[u] + 1
                fq.append(w)
    assert all(p != -1 for p in cap_fpar)

    cap_par_s = "\n".join(f"  | {i} => {cap_par_rim[i]}" for i in range(n))
    cap_dep_s = "\n".join(f"  | {i} => {cap_dep_rim[i]}" for i in range(n))
    cap_fpar_s = "\n".join(f"  | {i} => {cap_fpar[i]}" for i in range(n_faces))
    cap_fdep_s = "\n".join(f"  | {i} => {cap_fdep[i]}" for i in range(n_faces))

    # Split meshVerts into 4 chunks of 55 to stay well under elaborator heartbeat limits
    v_chunks = [data["vertsZ"][i : i + 55] for i in range(0, len(data["vertsZ"]), 55)]
    verts_defs = []
    for vi, vc in enumerate(v_chunks):
        vs = ",\n  ".join(f"({x}, {y}, {z})" for x, y, z in vc)
        verts_defs.append(f"@[expose] def meshVerts{vi} : List Vec3Z := [\n  {vs}\n]")
    verts_defs.append(
        "@[expose] def meshVerts : List Vec3Z :=\n  "
        + " ++ ".join(f"meshVerts{vi}" for vi in range(len(v_chunks)))
    )
    verts_block = "\n\n".join(verts_defs)

    write_if_changed(OUT_DIR / "Data.lean", f"""module

public import Durer.Polytope
public import Durer.Forest
public import Durer.Finite3DCapBridge

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Finite3DCapBridge

@[expose] def denom : ℕ := {data['denom']}

{verts_block}

@[expose] def meshTris : List (ℕ × ℕ × ℕ) := [
  {tris_s}
]

@[expose] def mesh : IntMesh where
  scale := denom
  hscale := by decide
  verts := meshVerts
  tris := meshTris
  q0 := (0, 0, 0)

@[expose] def vmaps : Fin 4 → List ℕ
{vmaps_s}

@[expose] def dualTree : List (ℕ × ℕ) := [{dual_tree_s}]

@[expose] def capFacesList : List (Fin {n} × Fin {n} × Fin {n}) := [
  {cap_faces_s}
]

@[expose] def capIntEdgesList : List (Fin {n} × Fin {n}) := [
  {int_edges_s}
]

@[expose] def capParRim (v : Fin {n}) : Fin {n} := match v.val with
{cap_par_s}
  | _ => 0

@[expose] def capDepRim (v : Fin {n}) : ℕ := match v.val with
{cap_dep_s}
  | _ => 0

@[expose] def capDualPar (f : Fin {n_faces}) : Fin {n_faces} := match f.val with
{cap_fpar_s}
  | _ => 0

@[expose] def capDualDep (f : Fin {n_faces}) : ℕ := match f.val with
{cap_fdep_s}
  | _ => 0

lemma cap_int_connected_to_rim_aux : ∀ (d : ℕ) (v : Fin {n}), capDepRim v ≤ d →
    ∃ r : Fin {n}, r.val < {n_rim} ∧ Relation.ReflTransGen (primalAdj capIntEdgesList) v r := by
  have hbase : ∀ v : Fin {n}, capDepRim v = 0 → v.val < {n_rim} := by
    have hc : (List.finRange {n}).all (fun v : Fin {n} => !(capDepRim v == 0) || decide (v.val < {n_rim})) = true := by
      decide +kernel
    intro v hv
    have h := List.all_eq_true.mp hc v (List.mem_finRange v)
    simp only [hv, beq_self_eq_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h
    exact h
  have hstep : ∀ v : Fin {n}, 0 < capDepRim v →
      capDepRim (capParRim v) < capDepRim v ∧ primalAdj capIntEdgesList v (capParRim v) := by
    have hc : (List.finRange {n}).all (fun v : Fin {n} =>
        if capDepRim v == 0 then true
        else decide (capDepRim (capParRim v) < capDepRim v) &&
          capIntEdgesList.any fun e => (e.1 == v && e.2 == capParRim v) || (e.1 == capParRim v && e.2 == v)) = true := by
      decide +kernel
    intro v hpos
    have hv := List.all_eq_true.mp hc v (List.mem_finRange v)
    have hne : (capDepRim v == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true, Bool.or_eq_true, beq_iff_eq] at hv
    refine ⟨hv.1, ?_⟩
    rcases hv.2 with ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; have : e = (v, capParRim v) := Prod.ext h1 h2; rwa [← this]
    · right; have : e = (capParRim v, v) := Prod.ext h1 h2; rwa [← this]
  intro d; induction d with
  | zero =>
    intro v hd
    exact ⟨v, hbase v (by omega), Relation.ReflTransGen.refl⟩
  | succ d ih =>
    intro v hd
    by_cases h0 : capDepRim v = 0
    · exact ⟨v, hbase v h0, Relation.ReflTransGen.refl⟩
    · have ⟨hlt, hadj⟩ := hstep v (by omega)
      obtain ⟨r, hr, hpath⟩ := ih (capParRim v) (by omega)
      exact ⟨r, hr, Relation.ReflTransGen.head hadj hpath⟩

lemma cap_dual_connected_to_zero : ∀ (d : ℕ) (f : Fin {n_faces}), capDualDep f ≤ d →
    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) f ⟨0, by decide⟩ := by
  have hbase : ∀ f : Fin {n_faces}, capDualDep f = 0 → f = ⟨0, by decide⟩ := by
    have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} => !(capDualDep f == 0) || (f == ⟨0, by decide⟩)) = true := by
      decide +kernel
    intro f hf
    have h := List.all_eq_true.mp hc f (List.mem_finRange f)
    simp only [hf, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  have hstep : ∀ f : Fin {n_faces}, 0 < capDualDep f →
      capDualDep (capDualPar f) < capDualDep f ∧
      dualAdj capFacesList capIntEdgesList f (capDualPar f) := by
    have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} =>
        if capDualDep f == 0 then true
        else decide (capDualDep (capDualPar f) < capDualDep f ∧ f ≠ capDualPar f) &&
          capIntEdgesList.any fun e =>
            decide (edgeInFace e capFacesList[f] ∧ edgeInFace e capFacesList[capDualPar f])) = true := by
      decide +kernel
    intro f hpos
    have hf := List.all_eq_true.mp hc f (List.mem_finRange f)
    have hne : (capDualDep f == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      List.any_eq_true] at hf
    refine ⟨hf.1.1, hf.1.2, ?_⟩
    rcases hf.2 with ⟨e, he, hm⟩
    exact ⟨e, he, hm⟩
  intro d; induction d with
  | zero =>
    intro f hd; rw [hbase f (by omega)]; exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro f hd
    by_cases h0 : capDualDep f = 0
    · rw [hbase f h0]; exact Relation.ReflTransGen.refl
    · have ⟨hlt, hadj⟩ := hstep f (by omega)
      exact Relation.ReflTransGen.head hadj (ih (capDualPar f) (by omega))

lemma dualAdj_symm {{i j : Fin {n_faces}}}
    (h : dualAdj capFacesList capIntEdgesList i j) :
    dualAdj capFacesList capIntEdgesList j i := by
  rcases h with ⟨hne, e, he, h1, h2⟩
  exact ⟨hne.symm, e, he, h2, h1⟩

lemma capDepRim_le : ∀ u : Fin {n}, capDepRim u ≤ {n} := by
  have hc : (List.finRange {n}).all (fun u : Fin {n} => decide (capDepRim u ≤ {n})) = true := by
    decide +kernel
  intro u
  exact of_decide_eq_true (List.all_eq_true.mp hc u (List.mem_finRange u))

lemma capDualDep_le : ∀ f : Fin {n_faces}, capDualDep f ≤ {n_faces} := by
  have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} => decide (capDualDep f ≤ {n_faces})) = true := by
    decide +kernel
  intro f
  exact of_decide_eq_true (List.all_eq_true.mp hc f (List.mem_finRange f))

lemma cap0_euler : capIntEdgesList.length = ({n} - {n_rim}) + capFacesList.length - 1 := by decide +kernel
lemma cap0_intEdges_lt : ∀ e ∈ capIntEdgesList, e.1 < e.2 :=
  capIntEdgesLt_sound capIntEdgesList (by decide +kernel)
lemma cap0_intEdges_nodup : capIntEdgesList.Nodup :=
  capIntEdgesNodup_sound capIntEdgesList (by decide +kernel)
lemma cap0_edge_two_faces : ∀ k : Fin capIntEdgesList.length,
    (Finset.univ.filter fun i : Fin capFacesList.length => edgeInFace capIntEdgesList[k] capFacesList[i]).card = 2 :=
  capEdgeTwoFaces_sound capFacesList capIntEdgesList (by decide +kernel)
lemma cap0_intVert_two_edges_in_face : ∀ (i : Fin capFacesList.length) (v : Fin {n}),
    {n_rim} ≤ v.val → memFace v capFacesList[i] →
    (Finset.univ.filter fun k : Fin capIntEdgesList.length =>
      memEdge v capIntEdgesList[k] ∧ edgeInFace capIntEdgesList[k] capFacesList[i]).card = 2 :=
  capIntVertTwoEdges_sound {n} {n_rim} capFacesList capIntEdgesList (by decide +kernel)
lemma dualAdj_reflTransGen_symm {{a b : Fin capFacesList.length}}
    (h : Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) a b) :
    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail _ c _ hbc ih => exact Relation.ReflTransGen.head (dualAdj_symm hbc) ih

lemma cap0_dual_connected : ∀ i j : Fin capFacesList.length,
    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) i j := by
  intro i j
  have h1 := cap_dual_connected_to_zero {n_faces} i (capDualDep_le i)
  have h2 := cap_dual_connected_to_zero {n_faces} j (capDualDep_le j)
  exact h1.trans (dualAdj_reflTransGen_symm h2)

@[expose] def cap0 : CapComplex where
  n := {n}
  nRim := {n_rim}
  faces := capFacesList
  intEdges := capIntEdgesList
  nRim_ge := by decide
  nRim_le := by decide
  faces_nonempty := by decide
  euler := cap0_euler
  intEdges_lt := cap0_intEdges_lt
  intEdges_nodup := cap0_intEdges_nodup
  edge_two_faces := cap0_edge_two_faces
  intVert_two_edges_in_face := cap0_intVert_two_edges_in_face
  int_connected_to_rim := fun v => cap_int_connected_to_rim_aux {n} v (capDepRim_le v)
  dual_connected := cap0_dual_connected

instance : NeZero cap0.n := ⟨by have := cap0.nRim_ge; have := cap0.nRim_le; omega⟩
instance : NeZero cap0.faces.length := ⟨Nat.ne_of_gt cap0.faces_nonempty⟩

@[expose] def fan0 : CapFanData cap0 where
  cwFan v := match v.val with
{cw_fan_s}
    | _ => []
  dirEdgeFace a b := match a.val with
{dir_match_s}
    | _ => none

@[expose] def maxDeg : ℕ := {max_deg}

end Durer.Champions.Tet220TwinPeak

end
""")

    # 2. PolytopeConv0..3.lean + PolytopeCert.lean (4 separate convexity shards for < 1 GB RAM!)
    print("[emit] PolytopeConv0..3.lean + PolytopeCert.lean")
    conv_slices = [
        ("hconv0", "mesh.tris.take 109"),
        ("hconv1", "(mesh.tris.drop 109).take 109"),
        ("hconv2", "(mesh.tris.drop 218).take 109"),
        ("hconv3", "mesh.tris.drop 327"),
    ]
    for ci, (cname, cexpr) in enumerate(conv_slices):
        write_if_changed(OUT_DIR / f"PolytopeConv{ci}.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.Data

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Finite3DCapBridge

theorem {cname} : checkFacesConvexSlice mesh.verts ({cexpr}) = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
""")
    # Exact integer dMinSq / dMaxSq and feature-size bound (1/1467) & edge-ratio bound (1/230)
    vertsZ = data["vertsZ"]
    dmin_sq = None
    dmax_sq = 0
    for i in range(len(vertsZ)):
        for j in range(i + 1, len(vertsZ)):
            ds = sum((vertsZ[i][k] - vertsZ[j][k]) ** 2 for k in range(3))
            if dmin_sq is None or ds < dmin_sq:
                dmin_sq = ds
            if ds > dmax_sq:
                dmax_sq = ds
    edge_rho_den = 85
    feat_rho_den = 124
    assert dmin_sq * (edge_rho_den ** 2) >= dmax_sq, "Edge ratio 1/85 failed!"
    # Pre-verify exact integer feature size 1/1467
    rhs_mul = feat_rho_den * feat_rho_den
    for a, b, c in data["tris"]:
        for i, j in ((a, b), (b, c), (c, a)):
            if not (i < j):
                continue
            pu, pw = vertsZ[i], vertsZ[j]
            dv = (pw[0] - pu[0], pw[1] - pu[1], pw[2] - pu[2])
            len_sq = dv[0]*dv[0] + dv[1]*dv[1] + dv[2]*dv[2]
            for v_idx, pv in enumerate(vertsZ):
                if v_idx == i or v_idx == j:
                    continue
                rv = (pv[0] - pu[0], pv[1] - pu[1], pv[2] - pu[2])
                proj = rv[0]*dv[0] + rv[1]*dv[1] + rv[2]*dv[2]
                if proj <= 0:
                    assert dmax_sq <= rhs_mul * (rv[0]*rv[0] + rv[1]*rv[1] + rv[2]*rv[2])
                elif len_sq <= proj:
                    sv = (pv[0] - pw[0], pv[1] - pw[1], pv[2] - pw[2])
                    assert dmax_sq <= rhs_mul * (sv[0]*sv[0] + sv[1]*sv[1] + sv[2]*sv[2])
                else:
                    cr = crossZ(rv, dv)
                    assert dmax_sq * len_sq <= rhs_mul * (cr[0]*cr[0] + cr[1]*cr[1] + cr[2]*cr[2])
    print(f"[feat] Exact integer feature size >= 1/{feat_rho_den} and edge ratio >= 1/{edge_rho_den} PRE-VERIFIED!")

    print("[emit] PolytopeFeat0..3.lean")
    for ci, (_, cexpr) in enumerate(conv_slices):
        write_if_changed(OUT_DIR / f"PolytopeFeat{ci}.lean", f"""module

public import Durer.FeatureSize
public import Durer.Champions.Tet220TwinPeak.Data

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer

theorem hfeat{ci} : checkFeatureSizeSlice mesh.verts ({cexpr}) {dmax_sq} 1 {feat_rho_den} = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
""")

    write_if_changed(OUT_DIR / "PolytopeCert.lean", f"""module

public import Durer.FeatureSize
public import Durer.Champions.Tet220TwinPeak.Data
public import Durer.Champions.Tet220TwinPeak.PolytopeConv0
public import Durer.Champions.Tet220TwinPeak.PolytopeConv1
public import Durer.Champions.Tet220TwinPeak.PolytopeConv2
public import Durer.Champions.Tet220TwinPeak.PolytopeConv3
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat0
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat1
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat2
public import Durer.Champions.Tet220TwinPeak.PolytopeFeat3

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Finite3DCapBridge

theorem hstruct : mesh.checkStructure = true := by decide +kernel

private lemma htris_split : mesh.tris = mesh.tris.take 109 ++ (mesh.tris.drop 109).take 109 ++
    (mesh.tris.drop 218).take 109 ++ mesh.tris.drop 327 := by
  have h1 := (List.take_append_drop 109 mesh.tris).symm
  have h2 := (List.take_append_drop 109 (mesh.tris.drop 109)).symm
  have h3 := (List.take_append_drop 109 (mesh.tris.drop 218)).symm
  simp only [List.drop_drop] at h2 h3
  conv_lhs => rw [h1, h2, h3]
  simp [List.append_assoc]

theorem hconv : ∀ t ∈ mesh.tris,
    checkFaceConvexAt mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) = true := by
  intro t ht
  rw [htris_split] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv0 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv1 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv2 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv3 t h

theorem hEdgeRatio : checkEdgeRatio mesh.verts {dmin_sq} {dmax_sq} 1 {edge_rho_den} = true := by decide +kernel
theorem hDiamSq : checkDiamSqLE mesh.verts {dmax_sq} = true := by decide +kernel

theorem hfeat : ∀ t ∈ mesh.tris,
    (t.1 < t.2.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) ∧
    (t.2.1 < t.2.2 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) ∧
    (t.2.2 < t.1 → checkEdgeFeatureAllVerts mesh.verts (mesh.ptZ t.2.2) (mesh.ptZ t.1) (1 * 1 * {dmax_sq}) (({feat_rho_den} : ℤ) * ({feat_rho_den} : ℤ)) = true) := by
  intro t ht
  rw [htris_split] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((h | h) | h) | h
  · exact checkFeatureSizeSlice_spec mesh _ {dmax_sq} 1 {feat_rho_den} hfeat0 t h
  · exact checkFeatureSizeSlice_spec mesh _ {dmax_sq} 1 {feat_rho_den} hfeat1 t h
  · exact checkFeatureSizeSlice_spec mesh _ {dmax_sq} 1 {feat_rho_den} hfeat2 t h
  · exact checkFeatureSizeSlice_spec mesh _ {dmax_sq} 1 {feat_rho_den} hfeat3 t h

theorem hminDeg3 : checkMinDegree mesh.verts.length mesh.tris 3 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
""")

    # 3. CapGeomData.lean + CapGeomDef0..5.lean + CapGeomCert.lean (sharded for < 1 GB RAM!)
    print("[emit] CapGeomData.lean + CapGeomDef0..5.lean + CapGeomCert.lean")
    ptsI_fn = emit_fin_fn(n, [fmt_pt3(p) for p in geom["ptsI"]], f"Pt3I {P}", f"(Ival.zero {P}, Ival.zero {P}, Ival.zero {P})")
    dist_by_u: dict[int, list[tuple[int, Ival]]] = {}
    for (u, v), d in sorted(geom["dist3I"].items()):
        dist_by_u.setdefault(u, []).append((v, d))
    dist_lines = []
    for u in range(n):
        if u in dist_by_u:
            arms = " ".join(f"| {v} => {fmt_ival(d)}" for v, d in dist_by_u[u])
            dist_lines.append(f"  | {u} => match v.val with {arms} | _ => Ival.zero {P}")
    dist_fn = "fun u v : Fin " + str(n) + " => match u.val with\n" + "\n".join(dist_lines) + f"\n  | _ => Ival.zero {P}"
    K_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["K_I"]], f"Ival {P}", f"Ival.zero {P}")
    sinK_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["sinK_I"]], f"Ival {P}", f"Ival.zero {P}")
    omcK_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["omcK_I"]], f"Ival {P}", f"Ival.zero {P}")
    twoS_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["twoSinHalfK_I"]], f"Ival {P}", f"Ival.zero {P}")
    ang_lines = []
    for v in range(n_rim, n):
        al = ", ".join(fmt_ival(a) for a in geom["corner_angs"][v])
        ang_lines.append(f"  | {v} => [{al}]")
    ang_fn = f"fun v : Fin {n} => match v.val with\n" + "\n".join(ang_lines) + "\n  | _ => []"

    write_if_changed(OUT_DIR / "CapGeomData.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.PolytopeCert

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Finite3DCapBridge

@[expose] def piI : Ival {P} := {fmt_ival(geom['piI'])}

theorem mem_piI : Mem {P} Real.pi piI :=
  mem_of_ivalSub (mem_piIval {P} {PI_M5} {PI_M239}) (by decide +kernel)

@[expose] def capGeomData : CapGeomData {P} cap0 where
  m := {M_TRIG}
  piI := piI
  ptsI := {ptsI_fn}
  dist3I := {dist_fn}
  K_I := {K_fn}
  sinK_I := {sinK_fn}
  omcK_I := {omcK_fn}
  twoSinHalfK_I := {twoS_fn}

@[expose] def capGeomWitness : CapGeomWitness {P} cap0 where
  cornerAngs := {ang_fn}

theorem hCapGeomBasic : checkCapGeomBasic cap0 capGeomData = true := by decide +kernel

/-- Exact 3D points of Cap 0 inside `mesh`. -/
@[expose] noncomputable def pts0 : Fin cap0.n → E3 :=
  fun v => mesh.pt ((vmaps 0).getD v.val 0)

theorem hCapPtsMatch : ∀ i : Fin cap0.n, Mem3 {P} (pts0 i) (capGeomData.ptsI i) := by
  have hc : (List.finRange {n}).all (fun i : Fin {n} =>
      let idx := (vmaps 0).getD i.val 0
      if h : idx < mesh.verts.length then
        checkIntMeshPtI mesh ⟨idx, h⟩ (capGeomData.ptsI i)
      else false) = true := by decide +kernel
  intro i
  have hi := List.all_eq_true.mp hc i (List.mem_finRange i)
  dsimp only at hi
  split_ifs at hi with hlt
  have hmem := mem3_of_checkIntMeshPtI mesh ⟨(vmaps 0).getD i.val 0, hlt⟩ (capGeomData.ptsI i) hi
  simpa [pts0, IntMesh.pt, IntMesh.ptZ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hmem

end Durer.Champions.Tet220TwinPeak

end
""")

    DEF_CHUNK = 9
    def_ranges = [(lo, min(n, lo + DEF_CHUNK)) for lo in range(0, n, DEF_CHUNK)]
    for di, (dlo, dhi) in enumerate(def_ranges):
        write_if_changed(OUT_DIR / f"CapGeomDef{di}.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.CapGeomData

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Finite3DCapBridge

theorem hCapGeomDef_{di} :
    ∀ v : Fin cap0.n, {dlo} ≤ v.val → v.val < {dhi} →
      checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness v = true := by
  have hc : ((List.finRange {n}).filter fun v : Fin {n} => decide ({dlo} ≤ v.val ∧ v.val < {dhi})).all
      (checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness) = true := by decide +kernel
  intro v h1 h2
  exact List.all_eq_true.mp hc v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨h1, h2⟩⟩)

end Durer.Champions.Tet220TwinPeak

end
""")

    def_imports = "\n".join(f"public import Durer.Champions.Tet220TwinPeak.CapGeomDef{di}" for di in range(len(def_ranges)))
    def_cases = "\n".join(
        f"  by_cases hd{di} : v.val < {dhi}\n  · exact hCapGeomDef_{di} v (by omega) hd{di}"
        for di, (dlo, dhi) in enumerate(def_ranges)
    )
    write_if_changed(OUT_DIR / "CapGeomCert.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.CapGeomData
{def_imports}

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Finite3DCapBridge

instance : NeZero cap0.intEdges.length := ⟨by decide +kernel⟩

theorem hCapGeomCheck : checkCapGeomCert cap0 fan0 capGeomData capGeomWitness = true := by
  refine checkCapGeomCert_of_parts cap0 fan0 capGeomData capGeomWitness hCapGeomBasic ?_
  intro v
  have hv_lt : v.val < {n} := v.isLt
{def_cases}
  omega

theorem hCapGeomSound : CapGeomSound cap0 fan0 pts0 capGeomData :=
  capGeomCert_sound cap0 fan0 hFD pts0 capGeomData capGeomWitness
    mem_piI hCapPtsMatch (capFacesDistinct_sound cap0 hfacesDistinct) hCapGeomCheck

/-- Split `checkEdgeRefCert` into two independent kernel checks (base + global FP) so the kernel
clears its WHNF cache between them. -/
lemma checkEdgeRefCert_of_split {{P : ℕ}} (C : CapComplex) (FD : CapFanData C)
    (G : CapGeomData P C) (S : EdgeRefSummary P C) (W : EdgeRefWitness P C)
    (M_g : Fin C.n → ℤ) (gw : GlobalFpWitness P C)
    (hS : S.M_glob_hi? = some M_g) (hW : W.glob? = some gw)
    (h1 : checkEdgeRefCert C FD G {{ S with M_glob_hi? := none }} {{ W with glob? := none }} = true)
    (h2 : checkGlobalFpWitness C G S gw M_g = true) :
    checkEdgeRefCert C FD G S W = true := by
  unfold checkEdgeRefCert at h1 ⊢
  dsimp only at h1 ⊢
  rw [hS, hW]
  simp only [Bool.and_eq_true] at h1 ⊢
  refine ⟨h1.1, ?_⟩
  have hrest := h1.2
  cases hfan : runFanWalkI C G S.x S.p (G.dist3I S.p S.x, Ival.zero P) (rotateAfter (FD.cwFan S.x) S.p) W.fanCy with
  | none => rw [hfan] at hrest; simp at hrest
  | some fanPts =>
    rw [hfan] at hrest
    cases hbfs : runBfsStepsI C G W.bfsSteps ((List.replicate C.faces.length none).set S.fR.val
      (some (mkFaceTri2 C.faces[S.fR] S.p S.x S.wR (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P)
        (placeThird2DI (G.ptsI S.p) (G.ptsI S.x) (G.ptsI S.wR) (G.dist3I S.p S.x, Ival.zero P) (Ival.zero P, Ival.zero P) (G.dist3I S.p S.x) W.cy_fR)))) with
    | none => rw [hbfs] at hrest; simp at hrest
    | some placed =>
      rw [hbfs] at hrest
      simp only [Bool.and_eq_true, Bool.and_true] at hrest ⊢
      exact ⟨hrest, h2⟩

end Durer.Champions.Tet220TwinPeak

end
""")

    # 4. EdgeRefCert0..K-1.lean + EdgeRefAll.lean (10 edges/file for < 1 GB RAM!)
    REF_CHUNK = 10
    n_ref_chunks = (len(refs_list) + REF_CHUNK - 1) // REF_CHUNK
    print(f"[emit] EdgeRefCert0..{n_ref_chunks - 1}.lean ({len(refs_list)} edges, {REF_CHUNK}/file)")
    for ci in range(n_ref_chunks):
        lo = ci * REF_CHUNK
        hi = min(len(refs_list), (ci + 1) * REF_CHUNK)
        blocks = []
        check_terms = []
        for idx in range(lo, hi):
            ref = refs_list[idx]
            q0_fn = emit_fin_fn(n, [fmt_pt2(p) for p in ref["q0_I"]], f"Pt2I {P}", f"(Ival.zero {P}, Ival.zero {P})")
            d0_fn = emit_fin_fn(n, [str(v) for v in ref["delta0_hi"]], "ℤ", "0")
            qn_fn = emit_fin_fn(n, [str(v) for v in ref["q0_norm_hi"]], "ℤ", "0")
            dp_fn = emit_fin_fn(n, [fmt_ival(v) for v in ref["dpEx_I"]], f"Ival {P}", f"Ival.zero {P}")
            dx_fn = emit_fin_fn(n, [fmt_ival(v) for v in ref["dxEx_I"]], f"Ival {P}", f"Ival.zero {P}")
            f0p_fn = emit_fin_fn(
                n,
                ["[" + ", ".join(str(k) for k in ref["f0_paths"][v]) + "]" for v in range(n)],
                "List cap0.EdgeIdx",
                "[]",
            )
            if ref["M_glob_hi"] is None:
                mg_s = "none"
            else:
                mg_fn = emit_fin_fn(n, [str(v) for v in ref["M_glob_hi"]], "ℤ", "0")
                mg_s = f"some ({mg_fn})"

            par0_fn = emit_fin_fn(n, [str(v) for v in ref["par0"]], f"Fin {n}", "0")
            dep0_fn = emit_fin_fn(n, [str(v) for v in ref["depth0"]], "ℕ", "0")
            bfs_s = ",\n    ".join(
                f"⟨{pf}, {cf}, {u}, {v}, {wp}, {fmt_ival(cy)}⟩"
                for pf, cf, u, v, wp, cy in ref["bfs_steps"]
            )
            def _bal_nat(var: str, ents: list[tuple[int, str]], default: str) -> str:
                if not ents:
                    return default
                if len(ents) <= 3:
                    out = default
                    for k, val in reversed(ents):
                        out = f"(if {var} == {k} then {val} else {out})"
                    return out
                mid = len(ents) // 2
                piv = ents[mid][0]
                return f"(if {var} < {piv} then {_bal_nat(var, ents[:mid], default)} else {_bal_nat(var, ents[mid:], default)})"

            fancys_s = ", ".join(fmt_ival(cy) for cy in ref["fan_cys"])
            dq_def_s = ""
            if ref["glob_witness"] is None:
                gw_s = "none"
            else:
                gw = ref["glob_witness"]
                # Upper-triangular balanced binary-tree lookup (depth <= 12, half size, symmetric by construction)
                w_ents = []
                for w in range(n_rim, n - 1):
                    u_ents = []
                    for u in range(w + 1, n):
                        assert gw["dq_hi"][w][u] == gw["dq_hi"][u][w]
                        u_ents.append((u, str(gw["dq_hi"][w][u])))
                    w_ents.append((w, _bal_nat("b", u_ents, "0")))
                dq_def_s = f"@[expose] def dqUpper_{idx} (a b : ℕ) : ℤ :=\n  {_bal_nat('a', w_ents, '0')}\n\n"
                dq_fn = f"fun w u : Fin {n} => if w.val < u.val then dqUpper_{idx} w.val u.val else if u.val < w.val then dqUpper_{idx} u.val w.val else 0"
                jq_fn = emit_fin_fn(n, [str(v) for v in gw["J_q_hi"]], "ℤ", "0")
                pth_fn = emit_fin_fn(
                    n,
                    ["[" + ", ".join(str(v) for v in gw["paths"][z]) + "]" for z in range(n)],
                    f"List (Fin {n})",
                    "[]",
                )
                mc_fn = emit_fin_fn(n, [str(v) for v in gw["M_cand_hi"]], "ℤ", "0")
                gw_s = (
                    f"some ⟨({pth_fn}), {fmt_ival(gw['sum_d0_K_I'])}, {fmt_ival(gw['Theta_cap_I'])}, "
                    f"({jq_fn}), ({mc_fn}), ({dq_fn})⟩"
                )
            q0f_fn = emit_fin_fn(n, [str(v) for v in ref["q0_face"]], "cap0.FaceIdx", "0")

            if ref["glob_witness"] is None:
                thm_s = f"""theorem hEdgeRef_{idx} : EdgeRefSound cap0 fan0 pts0 capGeomData edgeRefS_{idx} :=
  edgeRefCert_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound edgeRefS_{idx} edgeRefW_{idx} (by decide +kernel)"""
            else:
                thm_s = f"""private theorem hEdgeRef_{idx}_base :
    checkEdgeRefCert cap0 fan0 capGeomData {{ edgeRefS_{idx} with M_glob_hi? := none }} {{ edgeRefW_{idx} with glob? := none }} = true := by decide +kernel

private theorem hEdgeRef_{idx}_glob :
    checkGlobalFpWitness cap0 capGeomData edgeRefS_{idx} (edgeRefW_{idx}.glob?.get rfl) (edgeRefS_{idx}.M_glob_hi?.get rfl) = true := by decide +kernel

theorem hEdgeRef_{idx} : EdgeRefSound cap0 fan0 pts0 capGeomData edgeRefS_{idx} :=
  edgeRefCert_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound edgeRefS_{idx} edgeRefW_{idx}
    (checkEdgeRefCert_of_split cap0 fan0 capGeomData edgeRefS_{idx} edgeRefW_{idx} _ _ rfl rfl
      hEdgeRef_{idx}_base hEdgeRef_{idx}_glob)"""

            blocks.append(f"""{dq_def_s}@[expose] def edgeRefS_{idx} : EdgeRefSummary {P} cap0 where
  x := {ref['x']}
  p := {ref['p']}
  fR := {ref['fR']}
  fL := {ref['fL']}
  wR := {ref['wR']}
  wL := {ref['wL']}
  L_I := {fmt_ival(ref['L_I'])}
  aR_I := {fmt_ival(ref['aR_I'])}
  hR_I := {fmt_ival(ref['hR_I'])}
  aL_I := {fmt_ival(ref['aL_I'])}
  hL_I := {fmt_ival(ref['hL_I'])}
  q0_I := {q0_fn}
  δ0_hi := {d0_fn}
  piNorm_hi := {qn_fn}
  dpEx_I := {dp_fn}
  dxEx_I := {dx_fn}
  f0Paths := {f0p_fn}
  M_glob_hi? := {mg_s}

@[expose] def edgeRefW_{idx} : EdgeRefWitness {P} cap0 where
  par0 := {par0_fn}
  depth0 := {dep0_fn}
  cy_fR := {fmt_ival(ref['cy_fR'])}
  cy_fL := {fmt_ival(ref['cy_fL'])}
  fanCy := [{fancys_s}]
  bfsSteps := [
    {bfs_s}
  ]
  q0Face := {q0f_fn}
  glob? := {gw_s}

{thm_s}
""")
        write_if_changed(OUT_DIR / f"EdgeRefCert{ci}.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.CapGeomCert

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Finite3DCapBridge

""" + "\n".join(blocks) + "\nend Durer.Champions.Tet220TwinPeak\n\nend\n")

    # EdgeRefAll.lean
    ref_imports = "\n".join(f"public import Durer.Champions.Tet220TwinPeak.EdgeRefCert{ci}" for ci in range(n_ref_chunks))
    ref_match = "\n".join(f"  | {i} => edgeRefS_{i}" for i in range(len(refs_list)))
    ref_sound_match = "\n".join(f"  | ⟨{i}, _⟩ => hEdgeRef_{i}" for i in range(len(refs_list)))
    write_if_changed(OUT_DIR / "EdgeRefAll.lean", f"""module

{ref_imports}

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Finite3DCapBridge

@[expose] def nEdges : ℕ := {len(refs_list)}

instance : NeZero nEdges := ⟨by decide⟩

@[expose] def allRefs (e : Fin nEdges) : EdgeRefSummary {P} cap0 :=
  match e.val with
{ref_match}
  | _ => edgeRefS_0

theorem allRefs_sound (e : Fin nEdges) : EdgeRefSound cap0 fan0 pts0 capGeomData (allRefs e) :=
  match e with
{ref_sound_match}
  | ⟨_ + {len(refs_list)}, h⟩ => absurd h (by simp [nEdges])

end Durer.Champions.Tet220TwinPeak

end
""")

    # 5. Clauses0..3.lean + Clauses.lean (sharded balanced CTree for fast < 500 MB elaboration!)
    print(f"[emit] Clauses0..3.lean + Clauses.lean ({sat['n_total']} packed clauses)")
    packed_clauses = [pack_clause(c) for c in sat["all_clauses"]]
    CT_FILES = 4
    SUBS_PER_FILE = 16
    CT_CHUNKS = CT_FILES * SUBS_PER_FILE
    ct_size = (len(packed_clauses) + CT_CHUNKS - 1) // CT_CHUNKS

    def combine_subtrees(items):
        if len(items) == 1:
            return items[0][2]
        mid = len(items) // 2
        pivot = items[mid][0]
        return f"(CTree.split {pivot} {combine_subtrees(items[:mid])} {combine_subtrees(items[mid:])})"

    file_ranges = []
    for fi in range(CT_FILES):
        sub_defs = []
        sub_ranges = []
        for sk in range(SUBS_PER_FILE):
            k = fi * SUBS_PER_FILE + sk
            lo = k * ct_size
            hi = min(len(packed_clauses), (k + 1) * ct_size)
            if lo < hi:
                tree_s = emit_ctree(packed_clauses, lo, hi)
                sub_defs.append(f"@[expose] def ctree_{k} : CTree := {tree_s}")
                sub_ranges.append((lo, hi, f"ctree_{k}"))
        file_tree_s = combine_subtrees(sub_ranges)
        file_ranges.append((sub_ranges[0][0], sub_ranges[-1][1], f"clauseTree_{fi}"))
        write_if_changed(OUT_DIR / f"Clauses{fi}.lean", f"""module

public import Durer.Lrat

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer.Cert

set_option maxRecDepth 2000

""" + "\n\n".join(sub_defs) + f"""

@[expose] def clauseTree_{fi} : CTree := {file_tree_s}

end Durer.Champions.Tet220TwinPeak

end
""")

    top_tree_s = combine_subtrees(file_ranges)
    cl_imports = "\n".join(f"public import Durer.Champions.Tet220TwinPeak.Clauses{fi}" for fi in range(CT_FILES))
    write_if_changed(OUT_DIR / "Clauses.lean", f"""module

public import Durer.Lrat
{cl_imports}

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer.Cert

@[expose] def nStruct : Nat := {sat['n_struct']}
@[expose] def nEdgeCl : Nat := {sat['n_edges_cl']}
@[expose] def nOrig : Nat := {sat['n_orig']}
@[expose] def nTotal : Nat := {sat['n_total']}

@[expose] def clauseTree : CTree := {top_tree_s}

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end Durer.Champions.Tet220TwinPeak

end
""")

    # 6. StructCert0..S-1.lean (chunked sublists of 200 to avoid maxRecDepth!)
    STRUCT_CHUNK = 2600
    n_struct_chunks = (sat["n_struct"] + STRUCT_CHUNK - 1) // STRUCT_CHUNK
    print(f"[emit] StructCert0..{n_struct_chunks - 1}.lean ({sat['n_struct']} clauses, {STRUCT_CHUNK}/file)")
    for si in range(n_struct_chunks):
        lo = si * STRUCT_CHUNK
        hi = min(sat["n_struct"], (si + 1) * STRUCT_CHUNK)
        sc_items = [emit_struct_clause(sat["struct_entries"][i][0]) for i in range(lo, hi)]
        sc_defs = emit_chunked_list_defs(f"structChunk_{si}", "StructClause cap0", sc_items, 200)
        write_if_changed(OUT_DIR / f"StructCert{si}.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.PolytopeCert
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Cert Durer.Finite3DCapBridge

{sc_defs}

theorem hStructChunk_{si} {{par : Fin cap0.n → Fin cap0.n}} (hrim : cap0.IsRimForest par) :
    ∀ j, {lo} ≤ j → j < {hi} → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  have hc : checkStructChunk cap0 fan0 maxDeg clauseDB {lo} structChunk_{si} = true := by decide +kernel
  have hlen : structChunk_{si}.length = {hi - lo} := by decide +kernel
  intro j h1 h2
  exact checkStructChunk_sound hFD hrim {lo} structChunk_{si} hc j h1 (by omega)

end Durer.Champions.Tet220TwinPeak

end
""")

    # 7. EdgeClauseCert0..E-1.lean (50 clauses/file, 1 decide +kernel per clause so WHNF cache clears!)
    EDGE_CL_CHUNK = 50
    n_ec_chunks = (len(edge_entries) + EDGE_CL_CHUNK - 1) // EDGE_CL_CHUNK
    print(f"[emit] EdgeClauseCert0..{n_ec_chunks - 1}.lean ({len(edge_entries)} clauses, {EDGE_CL_CHUNK}/file)")
    for ei in range(n_ec_chunks):
        lo = ei * EDGE_CL_CHUNK
        hi = min(len(edge_entries), (ei + 1) * EDGE_CL_CHUNK)
        abs_lo = sat["n_struct"] + lo
        abs_hi = sat["n_struct"] + hi
        item_blocks = []
        match_arms = []
        for idx_off, i in enumerate(range(lo, hi)):
            abs_i = sat["n_struct"] + i
            e_id = edge_to_id[(edge_entries[i][0][0], edge_entries[i][0][1])]
            kp = edge_entries[i][0][4]
            cs = emit_edge_clause_cert(certs_list[i])
            item_blocks.append(
                f"@[expose] def ecItem_{i} : List (Fin nEdges × ℕ × EdgeClauseCertFast {P} cap0) :=\n"
                f"  [({e_id}, {kp}, {cs})]\n\n"
                f"private theorem hEC_{i} :\n"
                f"    checkEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB {abs_i} ecItem_{i} = true := by\n"
                f"  decide +kernel"
            )
            match_arms.append(
                f"  | {idx_off}, _ => checkEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual {abs_i} ecItem_{i} hEC_{i} {abs_i} le_rfl (Nat.lt_succ_self _)"
            )
        items_s = "\n\n".join(item_blocks)
        arms_s = "\n".join(match_arms)
        write_if_changed(OUT_DIR / f"EdgeClauseCert{ei}.lean", f"""module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import Durer.Champions.Tet220TwinPeak.EdgeRefAll
public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

{items_s}

theorem hEdgeClauseChunk_{ei}
    {{φ : Finset E3 → E3 → E2}} {{par : Fin cap0.n → Fin cap0.n}} {{Tstar : Finset cap0.EdgeIdx}}
    (hdev : IsDevelopment (cap0.faceFinsets pts0) φ)
    (hno : ¬ Overlaps (cap0.faceFinsets pts0) φ)
    (hrim : cap0.IsRimForest par)
    (hTconn : cap0.dualGraph.Connected Tstar)
    (hhinged : ∀ k ∈ Tstar, Hinged φ (cap0.faceFinset pts0 (cap0.face1 k)) (cap0.faceFinset pts0 (cap0.face2 k)))
    (hcompl : ∀ k : cap0.EdgeIdx, k ∉ Tstar ↔ par cap0.intEdges[k].1 = cap0.intEdges[k].2 ∨ par cap0.intEdges[k].2 = cap0.intEdges[k].1)
    (hdual : ∀ (u : Fin cap0.n), cap0.nRim ≤ u.val → ∀ (k₀ : cap0.EdgeIdx),
      (cap0.intEdges[k₀] = (u, par u) ∨ cap0.intEdges[k₀] = (par u, u)) →
      ∀ (P : List cap0.EdgeIdx), cap0.dualGraph.IsTrail Tstar (cap0.face1 k₀) (cap0.face2 k₀) P →
      ∀ k ∈ Tstar,
        (k ∈ P ↔
          (FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].1 ↔
            ¬ FinGraph.IsAncestor cap0.rimVerts par u cap0.intEdges[k].2))) :
    ∀ j, {abs_lo} ≤ j → j < {abs_hi} → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = {abs_lo} + (j - {abs_lo}) := by omega
  have hlt : j - {abs_lo} < {hi - lo} := by omega
  rw [hsub]
  exact match j - {abs_lo}, hlt with
{arms_s}
  | _ + {hi - lo}, h => absurd h (by omega)

end Durer.Champions.Tet220TwinPeak

end
""")

    # 8. Replay0..R-1.lean (sharded by total hints <= 12,000/file for ~10s and < 1.5 GB RAM!)
    MAX_HINTS_PER_FILE = 12000
    rep_ranges: list[tuple[int, int]] = []
    cur_lo = 0
    cur_hints = 0
    for idx_d in range(sat["n_derived"]):
        nh = len(sat["derived"][idx_d][1]) + 1
        if cur_lo < idx_d and cur_hints + nh > MAX_HINTS_PER_FILE:
            rep_ranges.append((cur_lo, idx_d))
            cur_lo = idx_d
            cur_hints = 0
        cur_hints += nh
    if cur_lo < sat["n_derived"]:
        rep_ranges.append((cur_lo, sat["n_derived"]))
    n_rep_chunks = len(rep_ranges)
    print(f"[emit] Replay0..{n_rep_chunks - 1}.lean ({sat['n_derived']} derived clauses, <= {MAX_HINTS_PER_FILE} hints/file)")
    for ri, (lo, hi) in enumerate(rep_ranges):
        abs_lo = sat["n_orig"] + lo
        abs_hi = sat["n_orig"] + hi
        hint_items = [str(pack_hints(sat["derived"][i][1])) for i in range(lo, hi)]
        hints_defs = emit_chunked_list_defs(f"hints_{ri}", "Nat", hint_items, 200)
        write_if_changed(OUT_DIR / f"Replay{ri}.lean", f"""module

public import Durer.Champions.Tet220TwinPeak.Clauses

public section

namespace Durer.Champions.Tet220TwinPeak

open Durer.Cert

{hints_defs}

theorem hReplay_{ri} (ν : Nat → Bool)
    (hprev : ∀ j, j < {abs_lo} → ClauseTrue ν (clauseOf clauseDB j)) :
    ∀ j, j < {abs_hi} → ClauseTrue ν (clauseOf clauseDB j) := by
  have hc : checkR clauseDB {abs_lo} hints_{ri} = true := by decide +kernel
  have hlen : hints_{ri}.length = {hi - lo} := by decide +kernel
  intro j hj
  exact checkR_sound clauseDB hints_{ri} {abs_lo} hc hprev j (by omega)

end Durer.Champions.Tet220TwinPeak

end
""")

    # 9. Top-level Durer/Champions/Tet220TwinPeak.lean
    print(f"[emit] {OUT_TOP.name}")
    struct_imports = "\n".join(f"import Durer.Champions.Tet220TwinPeak.StructCert{si}" for si in range(n_struct_chunks))
    ec_imports = "\n".join(f"import Durer.Champions.Tet220TwinPeak.EdgeClauseCert{ei}" for ei in range(n_ec_chunks))
    rep_imports = "\n".join(f"import Durer.Champions.Tet220TwinPeak.Replay{ri}" for ri in range(n_rep_chunks))

    # Build interval dispatch for hOrig
    orig_cases = []
    for si in range(n_struct_chunks):
        lo = si * STRUCT_CHUNK
        hi = min(sat["n_struct"], (si + 1) * STRUCT_CHUNK)
        orig_cases.append(f"    by_cases hs{si} : j < {hi}\n    · exact hStructChunk_{si} hrim j (by omega) hs{si}")
    for ei in range(n_ec_chunks):
        lo = sat["n_struct"] + ei * EDGE_CL_CHUNK
        hi = sat["n_struct"] + min(len(edge_entries), (ei + 1) * EDGE_CL_CHUNK)
        orig_cases.append(
            f"    by_cases he{ei} : j < {hi}\n    · exact hEdgeClauseChunk_{ei} hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he{ei}"
        )
    orig_dispatch = "\n".join(orig_cases) + "\n    omega"

    # Build upTo_trans chain for hReplay
    chain = "h0"
    for ri in range(n_rep_chunks):
        chain = f"upTo_trans ({chain}) (hReplay_{ri} ν)"

    OUT_TOP.write_text(f"""module

public import Durer.Defs
public import Durer.FeatureSize

import Durer.Polytope
import Durer.Finite3DCapBridge
import Durer.Champions.Tet220TwinPeak.PolytopeCert
import Durer.Champions.Tet220TwinPeak.CapGeomCert
import Durer.Champions.Tet220TwinPeak.Clauses
{struct_imports}
{ec_imports}
{rep_imports}

public section

/-!
# End-to-End Formalized Counterexample to Dürer's Conjecture (`Tet220TwinPeak`)

Formalizes `polyhedron_220v_436f_r15_tp7_maxfmin_zm015_certified.json`:
- **220 vertices, 654 edges, 436 triangular faces, minimum vertex degree 3**
- **Rational polytope** (exact dyadic coordinates with denominator `2^128`)
- **No squeeze** (`s = 1`, `Z_max / D = 1/66.7`, `Vol = 1.08×`, `f_min / D = 1/123.7 > 1/124`, `d_min / D = 1/84.3 > 1/85` regular tetrahedron)
- **4-cap `V_4 ⊂ A_4` regular tetrahedron symmetry**, each cap a 57-vertex / 109-face dome
- **100% pure-edge overlap certificate** (`P = {P}`, `m = {M_TRIG}`): `{sat['n_struct']}` structural clauses,
  `{sat['n_edges_cl']}` certified edge clauses (across `{len(refs_list)}` distinct edges),
  `{sat['n_derived']}` RUP-only derived LRAT clauses (`{sat['total_hints']}` hints).
- **Zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.**
-/

namespace Durer.Champions.Tet220TwinPeak

open Durer Durer.Cert Durer.Finite3DCapBridge

private theorem hCap0_noNet : ∀ ψ, ¬ IsNet (cap0.faceFinsets pts0) ψ := by
  refine cap_no_isNet_of_lrat cap0 fan0 maxDeg pts0 hCapGeomSound.hpts_inj hCapGeomSound.hface_inj
    (capSharedEdgesInt_sound cap0 hsharedEdgesInt)
    clauseDB nOrig nTotal (by decide) ?_ ?_ hEmptyClause
  · intro φ par Tstar hdev hno hrim hTconn hhinged hcompl hdual j hj
    have hj_lt : j < {sat['n_orig']} := hj
{orig_dispatch}
  · intro ν h0
    exact {chain}

/-- **End-to-End Formalized Counterexample to Dürer's Conjecture (`220v / 436f`, pure-edge, `s = 1`):**
There exists a 220-vertex, 436-face, minimum-degree-3 rational triangulated convex polyhedron
with no non-overlapping connected edge unfolding. -/
theorem tet220_twinPeak_counterexample :
    ∃ S : Finset E3, S.card = 220 ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 436 ∧
      MinVertexDegreeGE S 3 ∧
      MinFeatureSizeGE S (1 / 124) ∧
      MinEdgeRatioGE S (1 / 85) ∧
      HasNoNet (faces S) := by
  refine ⟨mesh.vertSet, ?_, mesh.isRationalPolytope_vertSet,
    mesh.isTriangulatedPolytope_of_checks hstruct hconv, ?_,
    mesh.minVertexDegreeGE_of_check 3 hstruct hconv hminDeg3,
    mesh.minFeatureSizeGE_of_checks (ρ_num := 1) (ρ_den := 124) (by decide) (by norm_num) (by decide)
      hstruct hconv hDiamSq hfeat,
    mesh.minEdgeRatioGE_of_check (ρ_num := 1) (ρ_den := 85) (by decide) (by norm_num) (by decide)
      hEdgeRatio,
    ?_⟩
  · have hdist : mesh.checkVertsDistinct = true := by decide +kernel
    have hlen : mesh.verts.length = 220 := by decide +kernel
    rw [mesh.vertSet_card_of_distinct hdist, hlen]
  · have hfc := mesh.faces_card_of_checks hstruct hconv
    have hlen : mesh.tris.length = 436 := by decide +kernel
    rw [hfc, hlen]
  · exact regtet_hasNoNet_of_cap0 mesh cap0 vmaps dualTree hstruct hconv hdualTree h4cap hCap0_noNet

/-- **Disproof of Dürer's Conjecture** via `tet220_twinPeak_counterexample`. -/
theorem not_durerConjecture_by_tet220_twinPeak : ¬ DurerConjecture := by
  intro hDurer
  obtain ⟨S, _, _, hpoly, _, _, _, _, hnoNet⟩ := tet220_twinPeak_counterexample
  obtain ⟨φ, hnet⟩ := hDurer S hpoly
  exact hnoNet.2 φ hnet

end Durer.Champions.Tet220TwinPeak

end
""")
    # Write build_order.txt for strictly sequential 1-module-at-a-time Lean builds
    bo = [
        "Durer.Champions.Tet220TwinPeak.Data",
        "Durer.Champions.Tet220TwinPeak.PolytopeConv0",
        "Durer.Champions.Tet220TwinPeak.PolytopeConv1",
        "Durer.Champions.Tet220TwinPeak.PolytopeConv2",
        "Durer.Champions.Tet220TwinPeak.PolytopeConv3",
        "Durer.Champions.Tet220TwinPeak.PolytopeFeat0",
        "Durer.Champions.Tet220TwinPeak.PolytopeFeat1",
        "Durer.Champions.Tet220TwinPeak.PolytopeFeat2",
        "Durer.Champions.Tet220TwinPeak.PolytopeFeat3",
        "Durer.Champions.Tet220TwinPeak.PolytopeCert",
        "Durer.Champions.Tet220TwinPeak.CapGeomData",
    ]
    bo += [f"Durer.Champions.Tet220TwinPeak.CapGeomDef{k}" for k in range(len(def_ranges))]
    bo += ["Durer.Champions.Tet220TwinPeak.CapGeomCert"]
    bo += [f"Durer.Champions.Tet220TwinPeak.EdgeRefCert{k}" for k in range(n_ref_chunks)]
    bo += ["Durer.Champions.Tet220TwinPeak.EdgeRefAll"]
    bo += [f"Durer.Champions.Tet220TwinPeak.Clauses{k}" for k in range(CT_FILES)]
    bo += ["Durer.Champions.Tet220TwinPeak.Clauses"]
    bo += [f"Durer.Champions.Tet220TwinPeak.StructCert{k}" for k in range(n_struct_chunks)]
    bo += [f"Durer.Champions.Tet220TwinPeak.EdgeClauseCert{k}" for k in range(n_ec_chunks)]
    bo += [f"Durer.Champions.Tet220TwinPeak.Replay{k}" for k in range(n_rep_chunks)]
    bo += ["Durer.Champions.Tet220TwinPeak"]
    (OUT_DIR / "build_order.txt").write_text("\n".join(bo) + "\n", encoding="utf-8")
    print(f"[done] Export completed in {time.time() - t_start:.1f}s! ({len(bo)} modules)")


if __name__ == "__main__":
    main()
