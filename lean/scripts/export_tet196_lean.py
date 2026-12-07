#!/usr/bin/env python3
"""
Export the 196-vertex / 388-face Sub-200v NS7 Super-Dome Dürer counterexample
(`polyhedron_196v_ns7_r12_sub200_zm2360_certified.json` +
 `tet196_superdome_lrat.json`)
to a self-contained, zero-sorry, zero-native_decide Lean 4.35 formal proof under
`Durer/Champions/Tet196SuperDome/` and `Durer/Champions/Tet196SuperDome.lean`.

Every kernel-evaluated predicate (`checkCapGeomCert`, `checkEdgeRefCert`,
`checkEdgeClauseCertFast`, `checkEdgeClauseCert`, `checkExtEdgeClauseCertFast`,
`checkStructChunk`, `checkR`) is mirrored bit-for-bit in exact integer arithmetic
and pre-verified 100% before emitting Lean files.
"""

from __future__ import annotations

import heapq
import json
import math
import pathlib
import sys
import time
from collections import deque
from fractions import Fraction
from typing import Any

import mpmath as mp

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

# ---------------------------------------------------------------------------
# Paths & Precision Parameters
# ---------------------------------------------------------------------------
REPO_ROOT = pathlib.Path(r"C:\Users\edemaine\Projects\durer-counterexamples")
POLY_JSON = REPO_ROOT / "examples" / "champions" / "polyhedron_196v_ns7_r12_sub200_zm2360_certified.json"
LRAT_JSON = REPO_ROOT / "lean" / "scripts" / "out" / "tet196_superdome_lrat.json"
LEAN_ROOT = REPO_ROOT / "lean"
OUT_DIR = LEAN_ROOT / "Durer" / "Champions" / "Tet196SuperDome"
OUT_TOP = LEAN_ROOT / "Durer" / "Champions" / "Tet196SuperDome.lean"

P = 128
POW2 = 1 << P
M_TRIG = 24
M_OV_FAST = min(M_TRIG, 10)
PI_M5 = 30
PI_M239 = 10


# ---------------------------------------------------------------------------
# 1. Exact Python Mirror of Lean's `Durer.Interval` (`Ival P`)
# ---------------------------------------------------------------------------
def fdiv(a: int, d: int) -> int:
    return a // d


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
    sqI = Ival.pt(a).sq()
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
    mp.mp.dps = 60
    x_lo = mp.mpf(I.lo) / mp.mpf(POW2)
    x_hi = mp.mpf(I.hi) / mp.mpf(POW2)
    w_lo_f = mp.acos(min(mp.mpf(1), max(mp.mpf(-1), x_hi)))
    w_hi_f = mp.acos(min(mp.mpf(1), max(mp.mpf(-1), x_lo)))
    lo = max(0, int(mp.floor(w_lo_f * POW2)) - 4)
    hi = min(piI.lo, int(mp.ceil(w_hi_f * POW2)) + 4)
    step = 1
    while not check_arccos(piI, I, Ival(lo, hi), m):
        if cos_pt(hi, m).hi > I.lo:
            hi = min(piI.lo, hi + step)
        if I.hi > cos_pt(lo, m).lo:
            lo = max(0, lo - step)
        step *= 2
        if step > (1 << 40):
            raise RuntimeError(f"compute_arccos_witness failed on {I}")
    return Ival(lo, hi)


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
    dx = max(p[0].hi - q[0].lo, q[0].hi - p[0].lo)
    dy = max(p[1].hi - q[1].lo, q[1].hi - p[1].lo)
    return d >= 0 and dx * dx + dy * dy <= d * d


def check_norm2_le(p: Pt2I, r: int) -> bool:
    dx = max(p[0].hi, -p[0].lo)
    dy = max(p[1].hi, -p[1].lo)
    return r >= 0 and dx * dx + dy * dy <= r * r


def dist2_hi(p: Pt2I, q: Pt2I) -> int:
    dx = max(p[0].hi - q[0].lo, q[0].hi - p[0].lo)
    dy = max(p[1].hi - q[1].lo, q[1].hi - p[1].lo)
    s = dx * dx + dy * dy
    b0 = math.isqrt(s)
    d = b0 if b0 * b0 == s else b0 + 1
    assert check_dist2_le(p, q, d)
    return d


def norm2_hi(p: Pt2I) -> int:
    dx = max(p[0].hi, -p[0].lo)
    dy = max(p[1].hi, -p[1].lo)
    s = dx * dx + dy * dy
    b0 = math.isqrt(s)
    r = b0 if b0 * b0 == s else b0 + 1
    assert check_norm2_le(p, r)
    return r


def dist2_oct_hi(pa: Pt2I, pb: Pt2I) -> int:
    dx = max(pa[0].hi - pb[0].lo, pb[0].hi - pa[0].lo)
    dy = max(pa[1].hi - pb[1].lo, pb[1].hi - pa[1].lo)
    M, m = (dx, dy) if dx >= dy else (dy, dx)
    return M + (107 * m + 255) // 256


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
# 2. Overlap Checkers (Bit-for-Bit Mirror of Lean Checkers)
# ---------------------------------------------------------------------------
def check_edge_witness_ival(
    m: int, piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, aL_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, t0: int, s0: int,
) -> bool:
    t0_I = Ival.pt(t0)
    s0_I = Ival.pt(s0)
    cos_th = cos_on_zero_pi(th_I, m)
    sin_th = sin_on_half_pi(th_I, m)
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
    m: int, piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, t0: int, y0_hi: int,
) -> bool:
    t0_I = Ival.pt(t0)
    cos_th = cos_on_zero_pi(th_I, m)
    sin_th = sin_on_half_pi(th_I, m)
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
    m: int, piI: Ival, L_I: Ival, aR_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dx_I: Ival, dp_I: Ival, tc: int,
) -> bool:
    tc_I = Ival.pt(tc)
    cos_th = cos_on_zero_pi(th_I, m)
    sin_th = sin_on_half_pi(th_I, m)
    sin_hi = sin_pt(th_I.hi, m)
    if sin_hi.lo <= 0:
        return False
    cot_max = cos_pt(th_I.hi, m).div(sin_hi)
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
    m: int, piI: Ival, L_I: Ival, hR_I: Ival, hL_I: Ival,
    th_I: Ival, dp_I: Ival, xstar_I: Ival,
) -> bool:
    sin_th = sin_on_half_pi(th_I, m)
    if sin_th.lo <= 0:
        return False
    u_hi = dp_I.div(sin_th)
    return (
        L_I.lo > 0 and hR_I.lo > 0 and hL_I.lo > 0
        and th_I.lo > 0 and 2 * th_I.hi < piI.lo
        and dp_I.lo > 0 and sin_th.lo > 0
        and u_hi.hi < L_I.lo and xstar_I.lo > 0 and xstar_I.hi < L_I.lo
    )


def det_ival(ax: Ival, ay: Ival, bx: Ival, by_: Ival, cx: Ival, cy: Ival) -> Ival:
    return bx.sub(ax).mul(cy.sub(ay)).sub(by_.sub(ay).mul(cx.sub(ax)))


def check_general_tri_witness_ival(
    m: int, piI: Ival, T0: Pt2I, T1: Pt2I, T2: Pt2I, L0: Pt2I, L1: Pt2I, L2: Pt2I,
    th_I: Ival, tx_I: Ival, ty_I: Ival, alpha: int, beta: int,
) -> bool:
    cos_th = cos_on_zero_pi(th_I, m)
    sin_th = sin_on_half_pi(th_I, m)
    aI = Ival.pt(alpha)
    bI = Ival.pt(beta)
    w0 = Ival.one().sub(aI).sub(bI)
    px = w0.mul(L0[0]).add(aI.mul(L1[0])).add(bI.mul(L2[0]))
    py = w0.mul(L0[1]).add(aI.mul(L1[1])).add(bI.mul(L2[1]))
    qx = px.mul(cos_th).sub(py.mul(sin_th)).add(tx_I)
    qy = px.mul(sin_th).add(py.mul(cos_th)).add(ty_I)
    dT = det_ival(T0[0], T0[1], T1[0], T1[1], T2[0], T2[1])
    dL = det_ival(L0[0], L0[1], L1[0], L1[1], L2[0], L2[1])
    d1 = det_ival(T0[0], T0[1], T1[0], T1[1], qx, qy)
    d2 = det_ival(T1[0], T1[1], T2[0], T2[1], qx, qy)
    d3 = det_ival(T2[0], T2[1], T0[0], T0[1], qx, qy)
    return (
        0 <= th_I.lo and 2 * th_I.hi <= piI.lo and th_I.hi <= piI.lo
        and 0 <= alpha and 0 <= beta and alpha + beta <= POW2
        and dT.lo > 0 and dL.lo > 0 and d1.lo > 0 and d2.lo > 0 and d3.lo > 0
    )


# ---------------------------------------------------------------------------
# 3. Geometry & Mesh Loading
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
    lrat = json.loads(LRAT_JSON.read_text())
    fracs = [tuple(Fraction(s) for s in pt) for pt in poly["pts3_exact"]]
    V = len(fracs)
    F = len(poly["faces"])
    assert V == 196 and F == 388

    denom = 1
    for pt in fracs:
        for c in pt:
            denom = math.lcm(denom, c.denominator)
    print(f"[mesh] V={V}, F={F}, exact denom bit_length={denom.bit_length()}")

    vertsZ = [tuple(int(c * denom) for c in pt) for pt in fracs]

    tris = []
    for a, b, c in poly["faces"]:
        pa, pb, pc = vertsZ[a], vertsZ[b], vertsZ[c]
        nf = crossZ(subZ(pb, pa), subZ(pc, pa))
        assert dotZ(nf, pa) > 0, f"Face {(a, b, c)} not outward!"
        tris.append((a, b, c))

    # Extract Cap0 (51v, 97f, n_rim=3)
    n_int = (V - 4) // 4
    n_cap = 3 + n_int
    f_cap = F // 4
    n_rim = 3
    assert n_cap == 51 and f_cap == 97
    vlist = [0, 1, 2] + list(range(4, 4 + n_int))
    inv_map = {gv: lv for lv, gv in enumerate(vlist)}
    cap_pts_frac = [fracs[gv] for gv in vlist]
    cap_pts_Z = [vertsZ[gv] for gv in vlist]
    cap_faces = [(inv_map[a], inv_map[b], inv_map[c]) for (a, b, c) in tris[:f_cap]]

    z_to_vid = {p: i for i, p in enumerate(vertsZ)}
    vmaps = []
    for k in range(4):
        vm = [z_to_vid[tet_iso_z(k, p)] for p in cap_pts_Z]
        assert len(set(vm)) == n_cap
        vmaps.append(vm)

    # Verify 4-cap partition of M.tris
    def sort_tri(t):
        return tuple(sorted(t))

    all_mapped = []
    for k in range(4):
        vm = vmaps[k]
        all_mapped.extend(sort_tri((vm[a], vm[b], vm[c])) for a, b, c in cap_faces)
    assert sorted(sort_tri(t) for t in tris) == sorted(all_mapped), "4-cap partition mismatch!"

    # Build cap0 interior edges & CapFanData
    edge_faces: dict[tuple[int, int], list[int]] = {}
    dir_edge_face: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(cap_faces):
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edge_face
            dir_edge_face[(u, v)] = fi
            e = (min(u, v), max(u, v))
            edge_faces.setdefault(e, []).append(fi)
    int_edges = sorted(e for e, fl in edge_faces.items() if len(fl) == 2)
    assert len(int_edges) == (n_cap - n_rim) + len(cap_faces) - 1

    cw_fan: list[list[int]] = [[] for _ in range(n_cap)]
    for v in range(n_rim, n_cap):
        nxt_map: dict[int, int] = {}
        for a, b, c in cap_faces:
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
        for a, b in cyclic_pairs(ring):
            fi = dir_edge_face[(a, v)]
            assert is_cyclic_triple(cap_faces[fi], a, v, b)
        cw_fan[v] = ring
    max_deg = max(len(cw_fan[v]) for v in range(n_rim, n_cap))
    print(f"[cap0] V={n_cap}, F={len(cap_faces)}, int_edges={len(int_edges)}, max_deg={max_deg}")

    # Dual spanning tree for M.tris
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
        "lrat": lrat,
        "denom": denom,
        "vertsZ": vertsZ,
        "tris": tris,
        "vmaps": vmaps,
        "cap_pts_frac": cap_pts_frac,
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
# 4. CapGeomCert, EdgeRefCert, EdgeClauseCert (Fast+Exact), ExtEdgeClauseCertFast
# ---------------------------------------------------------------------------
def build_cap_geom_cert(data: dict[str, Any]):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    denom = data["denom"]
    cap_pts_frac = data["cap_pts_frac"]
    cap_pts_Z = data["cap_pts_Z"]
    cap_faces = data["cap_faces"]
    int_edges = data["int_edges"]
    cw_fan = data["cw_fan"]

    piI = pi_ival()
    ptsI: list[Pt3I] = [tuple(Ival.of_frac(c) for c in pt) for pt in cap_pts_frac]

    # Pre-verify checkIntMeshPtI for every cap vertex!
    for i in range(n):
        pz = cap_pts_Z[i]
        for ci in range(3):
            assert ptsI[i][ci].lo * denom <= pz[ci] * POW2 <= ptsI[i][ci].hi * denom

    # Vertex distinctness
    for i in range(n):
        for j in range(i + 1, n):
            a, b = ptsI[i], ptsI[j]
            assert (
                a[0].hi < b[0].lo or b[0].hi < a[0].lo
                or a[1].hi < b[1].lo or b[1].hi < a[1].lo
                or a[2].hi < b[2].lo or b[2].hi < a[2].lo
            )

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

    for a, b, c in cap_faces:
        e1 = sub3_i(ptsI[b], ptsI[a])
        e2 = sub3_i(ptsI[c], ptsI[a])
        hsq = norm_sq3_i(e2).mul(norm_sq3_i(e1)).sub(dot3_i(e2, e1).sq())
        assert hsq.lo > 0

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

    print(f"[geom] CapGeomCert verified 100% at P={P}, m={M_TRIG}! sum K = {sum(k.hi for k in K_I[n_rim:]) / POW2:.6f} rad")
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


def third_vert(cap_faces, fi, u, v):
    a, b, c = cap_faces[fi]
    for w in (a, b, c):
        if w != u and w != v:
            return w
    raise AssertionError


def build_edge_ref_cert(data: dict[str, Any], geom: dict[str, Any], x: int, p: int):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cap_faces = data["cap_faces"]
    int_edges = data["int_edges"]
    dir_edge_face = data["dir_edge_face"]
    cw_fan = data["cw_fan"]
    ptsI = geom["ptsI"]
    dist3I = geom["dist3I"]
    K_I = geom["K_I"]
    sinK_I = geom["sinK_I"]
    omcK_I = geom["omcK_I"]

    fR = dir_edge_face[(p, x)]
    fL = dir_edge_face[(x, p)]
    wR = third_vert(cap_faces, fR, p, x)
    wL = third_vert(cap_faces, fL, x, p)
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

    def face_pt2(fi, tri, v):
        a, b, c = cap_faces[fi]
        return tri[0] if v == a else (tri[1] if v == b else tri[2])

    def mk_face_tri2(fi, a, b, c, pa, pb, pc):
        fa, fb, fc = cap_faces[fi]
        def get(v):
            return pa if v == a else (pb if v == b else pc)
        return (get(fa), get(fb), get(fc))

    n_faces = len(cap_faces)
    placed: list[Any] = [None] * n_faces
    placed[fR] = mk_face_tri2(fR, p, x, wR, p_p2, p_x2, p_wR2)

    dual_adj: list[list[tuple[int, int, int]]] = [[] for _ in range(n_faces)]
    for u, v in int_edges:
        if par0[u] == v or par0[v] == u:
            continue
        f1 = dir_edge_face[(u, v)]
        f2 = dir_edge_face[(v, u)]
        dual_adj[f1].append((f2, u, v))
        dual_adj[f2].append((f1, v, u))

    bfs_steps = []
    fq = deque([fR])
    while fq:
        pf = fq.popleft()
        for cf, u, v in dual_adj[pf]:
            if placed[cf] is None:
                w_prime = third_vert(cap_faces, cf, v, u)
                assert has_dir_edge(cap_faces[pf], u, v)
                assert is_cyclic_triple(cap_faces[cf], v, u, w_prime)
                pv = face_pt2(pf, placed[pf], v)
                pu = face_pt2(pf, placed[pf], u)
                cy_w = compute_place_third_cy(ptsI[v], ptsI[u], ptsI[w_prime], dist3I[(v, u)])
                pw = place_third_2d_i(ptsI[v], ptsI[u], ptsI[w_prime], pv, pu, dist3I[(v, u)], cy_w)
                placed[cf] = mk_face_tri2(cf, v, u, w_prime, pv, pu, pw)
                bfs_steps.append((pf, cf, u, v, w_prime, cy_w))
                fq.append(cf)
    assert all(pl is not None for pl in placed) and len(bfs_steps) == n_faces - 1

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
            d0 = max(d0, dist2_hi(face_pt2(fi, placed[fi], v), q0_I[v]))
        delta0_hi[v] = d0
        q0_norm_hi[v] = norm2_hi(q0_I[v])
        dpEx_I[v] = sinK_I[v].mul(q0_I[v][0]).sub(omcK_I[v].mul(q0_I[v][1]))
        dxEx_I[v] = omcK_I[v].mul(q0_I[v][0]).add(sinK_I[v].mul(q0_I[v][1]))

    edge_to_idx = {e: k for k, e in enumerate(int_edges)}
    f0_paths: list[list[int]] = [[] for _ in range(n)]
    for w in range(n_rim, n):
        path_k = []
        u = w
        while u >= n_rim:
            pu = par0[u]
            path_k.append(edge_to_idx[(min(u, pu), max(u, pu))])
            u = pu
        f0_paths[w] = path_k

    return {
        "x": x, "p": p, "fR": fR, "fL": fL, "wR": wR, "wL": wL,
        "L_I": L_I, "aR_I": aR_I, "hR_I": hR_I, "aL_I": aL_I, "hL_I": hL_I,
        "q0_I": q0_I, "delta0_hi": delta0_hi, "q0_norm_hi": q0_norm_hi,
        "dpEx_I": dpEx_I, "dxEx_I": dxEx_I, "f0_paths": f0_paths,
        "cy_fR": cy_fR, "cy_fL": cy_fL, "par0": par0, "depth0": depth0,
        "bfs_steps": bfs_steps, "fan_cys": fan_cys, "q0_face": q0_face,
    }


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


def compute_barS(data, x, p, outs):
    n_rim = data["n_rim"]
    cw_fan = data["cw_fan"]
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
    return barS, [v for v in barS if v != x]


def compute_rb_bound_py(data, geom, ref, barS, barS_no_x, dq_map, fast: bool):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    int_edges = data["int_edges"]
    cw_fan = data["cw_fan"]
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
    sin_half_Om = Omega_loc_I if fast else sin_on_half_pi(half_Om, M_TRIG).scale_nat(2)

    e_edge = 0
    for w in barS_no_x:
        be = 0
        for q in cw_fan[w]:
            if q in barS_set:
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


def compute_bounds_and_intervals(data, geom, ref, x, p, ins, outs, barS, barS_no_x, dq_map, use_rb: bool, use_fan_fp: bool, fast: bool):
    cw_fan = data["cw_fan"]
    K_I = geom["K_I"]
    piI = geom["piI"]
    twoSinHalfK_I = geom["twoSinHalfK_I"]
    ins_set = set(ins)

    m_rb = None
    if use_rb:
        m_rb = compute_rb_bound_py(data, geom, ref, barS, barS_no_x, dq_map, fast=fast)
        if m_rb is None:
            return None
    if barS_no_x and not use_rb:
        return None

    M_init = {z: (m_rb + ref["delta0_hi"][z] if use_rb else 0) for z in barS_no_x}
    if any(M_init[z] < 0 for z in barS_no_x):
        return None

    fan_fp = None
    M_final = dict(M_init)
    if use_fan_fp and barS_no_x:
        rot_x = set(rotate_after(cw_fan[x], p))
        T = [z for z in barS_no_x if z in rot_x]
        if T:
            T_set = set(T)
            M_cand = {z: max(1, M_init[z]) for z in barS_no_x}
            th_o = {}
            for z in T:
                th_o_I = sum_ival([K_I[w] for w in barS_no_x if w != z])
                if th_o_I.lo < 0:
                    return None
                th_o[z] = th_o_I.hi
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
                    Mf = None
                    break
                if max(abs(Mf_new[z] - Mf[z]) for z in T) < 1e-18:
                    Mf = Mf_new
                    break
                Mf = Mf_new
            if Mf is not None:
                eps_shift = 40 if not fast else 60
                M_try = {z: max(1, int(Mf[z] * (1.0 + 1e-6) * POW2) + (1 << eps_shift)) for z in T}
                for _ in range(25):
                    ok = True
                    M_all = {z: (M_try[z] if z in T_set else max(1, M_init[z])) for z in barS_no_x}
                    for z in T:
                        th_hi = th_o[z]
                        c1 = Ival.pt(POW2 + th_hi).mul(K_I[z].mul(Ival.pt(M_try[z])))
                        so = sum_ival([
                            K_I[w].mul(Ival.pt(dq_map[(min(w, z), max(w, z))] + M_all[w]))
                            for w in barS_no_x if w != z
                        ])
                        c2 = Ival.pt(2 * POW2 + th_hi).mul(so)
                        rhs_hi = c1.add(c2).hi
                        if not (rhs_hi < M_try[z]):
                            ok = False
                            M_try[z] = rhs_hi + max(1 << eps_shift, rhs_hi // 1000000)
                    if ok:
                        if any(M_try[z] < M_init[z] for z in T):
                            fan_fp = (T, [(z, M_try[z]) for z in T])
                            for z in barS_no_x:
                                M_final[z] = M_try[z] if z in T_set else max(1, M_init[z])
                        break

    Theta_no_x = sum_ival([K_I[z] for z in barS_no_x])
    half_Th = Theta_no_x.div_nat(2)
    if not (0 <= Theta_no_x.lo and Theta_no_x.hi <= piI.lo and 2 * half_Th.hi <= piI.lo):
        return None
    if not barS_no_x:
        e_tot_hi = 0
    else:
        epos_I = sum_ival([twoSinHalfK_I[z].mul(Ival.pt(M_final[z])) for z in barS_no_x])
        Rmax = max([0] + [ref["q0_norm_hi"][z] + M_final[z] for z in barS_no_x])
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
            s2 = rem if fast else sin_on_half_pi(half_rem, M_TRIG).scale_nat(2)
            erot2_terms.append(twoSinHalfK_I[z].mul(s2).mul(Ival.pt(ref["q0_norm_hi"][z] + M_final[z])))
        erot_hi = min(erot1_I.hi, sum_ival(erot2_terms).hi) if erot2_ok else erot1_I.hi
        e_tot_hi = max(0, erot_hi) + max(0, epos_I.hi)

    th_lo_I = K_I[x].add(sum_ival([K_I[z] for z in ins]))
    th_hi_I = K_I[x].add(Theta_no_x)
    th_I = Ival(th_lo_I.lo, th_hi_I.hi)
    dx_sum_I = sum_ival([ref["dxEx_I"][z] if z in ins_set else ref["dxEx_I"][z].hull_zero() for z in barS_no_x])
    dp_sum_I = sum_ival([ref["dpEx_I"][z] if z in ins_set else ref["dpEx_I"][z].hull_zero() for z in barS_no_x])
    dx_I = dx_sum_I.add(Ival(-e_tot_hi, e_tot_hi))
    dp_I = dp_sum_I.add(Ival(-e_tot_hi, e_tot_hi))
    return th_I, dx_I, dp_I, e_tot_hi, fan_fp


def find_edge_witness_cands_mp(L_I, aR_I, hR_I, aL_I, hL_I, dx_I, dp_I, th_I, sin_hi_I):
    mp.mp.dps = 55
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


def build_edge_clause_cert(data, geom, ref, x, p, ins, outs, fast: bool):
    piI = geom["piI"]
    K_I = geom["K_I"]
    barS, barS_no_x = compute_barS(data, x, p, outs)
    ins_set = set(ins)
    outs_set = set(outs)
    barS_set = set(barS)

    if any(z == x or z in outs_set or z not in barS_set for z in ins):
        return {
            "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
            "vacuous": True, "dqPairs": [], "useRb": False, "useGlob": False,
            "fanFp": None, "kind": ("direct", 0, 0),
        }, "vacuous"

    dq_map: dict[tuple[int, int], int] = {}
    for i, a in enumerate(barS):
        for b in barS[i + 1 :]:
            dq_map[(a, b)] = dist2_oct_hi(ref["q0_I"][a], ref["q0_I"][b]) if fast else dist2_hi(ref["q0_I"][a], ref["q0_I"][b])

    m_ov = M_OV_FAST if fast else M_TRIG
    L_I, aR_I, hR_I, aL_I, hL_I = ref["L_I"], ref["aR_I"], ref["hR_I"], ref["aL_I"], ref["hL_I"]
    configs = [(True, False), (True, True)] if barS_no_x else [(False, False)]
    for use_rb, use_fp in configs:
        res = compute_bounds_and_intervals(data, geom, ref, x, p, ins, outs, barS, barS_no_x, dq_map, use_rb, use_fp, fast=fast)
        if res is None:
            continue
        th_I, dx_I, dp_I, e_tot_hi, fan_fp = res
        if dp_I.lo <= 0 or th_I.lo < 0 or 2 * th_I.hi > piI.lo:
            continue

        sin_th_I = sin_on_half_pi(th_I, m_ov)
        cands = find_edge_witness_cands_mp(L_I, aR_I, hR_I, aL_I, hL_I, dx_I, dp_I, th_I, sin_th_I)
        for t_mp, s_mp in cands:
            t0 = max(0, min(POW2, int(mp.nint(t_mp * POW2))))
            s0 = max(0, min(POW2 - t0, int(mp.nint(s_mp * POW2))))
            if check_edge_witness_ival(m_ov, piI, L_I, aR_I, hR_I, aL_I, hL_I, th_I, dx_I, dp_I, t0, s0):
                kind = ("direct", t0, s0)
                return {
                    "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                    "vacuous": False,
                    "dqPairs": [] if fast else [(a, b, d) for (a, b), d in sorted(dq_map.items())],
                    "useRb": use_rb, "useGlob": False, "fanFp": fan_fp, "kind": kind,
                }, "direct" + ("+fp" if fan_fp else "")
            if s0 == 0:
                u_I = Ival.pt(t0).mul(L_I)
                yj_I = u_I.mul(K_I[x]).add(Ival.pt(e_tot_hi)).add(sum_ival([
                    (u_I.mul(K_I[z]).sub(ref["dpEx_I"][z])) if z in ins_set else (u_I.mul(K_I[z]).sub(ref["dpEx_I"][z])).hull_zero()
                    for z in barS_no_x
                ]))
                if check_edge_witness_antiwrap_ival(m_ov, piI, L_I, aR_I, hR_I, hL_I, th_I, dx_I, dp_I, t0, yj_I.hi):
                    kind = ("directAw", t0)
                    return {
                        "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                        "vacuous": False,
                        "dqPairs": [] if fast else [(a, b, d) for (a, b), d in sorted(dq_map.items())],
                        "useRb": use_rb, "useGlob": False, "fanFp": fan_fp, "kind": kind,
                    }, "directAw" + ("+fp" if fan_fp else "")

        for tc_num, tc_den in ((1, 2), (1, 4), (3, 4), (1, 10), (9, 10), (1, 8), (3, 8), (5, 8), (7, 8)):
            tc = (tc_num * POW2) // tc_den
            if check_adaptive_crossing_ival(m_ov, piI, L_I, aR_I, hR_I, hL_I, th_I, dx_I, dp_I, tc):
                kind = ("adapt", tc)
                return {
                    "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                    "vacuous": False,
                    "dqPairs": [] if fast else [(a, b, d) for (a, b), d in sorted(dq_map.items())],
                    "useRb": use_rb, "useGlob": False, "fanFp": fan_fp, "kind": kind,
                }, "adapt" + ("+fp" if fan_fp else "")

        sinHi = sin_pt(th_I.hi, m_ov)
        sinLo = sin_pt(th_I.lo, m_ov)
        if sinHi.lo > 0 and sinLo.lo > 0:
            c_lo = cos_pt(th_I.hi, m_ov).div(sinHi).lo
            c_hi = cos_pt(th_I.lo, m_ov).div(sinLo).hi
            if c_lo >= 0 and c_hi >= 0:
                xs_lo_sum = sum_ival([
                    (ref["dxEx_I"][z].add(Ival.pt(c_lo).mul(ref["dpEx_I"][z]))) if z in ins_set
                    else (ref["dxEx_I"][z].add(Ival.pt(c_lo).mul(ref["dpEx_I"][z]))).hull_zero()
                    for z in barS_no_x
                ])
                xs_hi_sum = sum_ival([
                    (ref["dxEx_I"][z].add(Ival.pt(c_hi).mul(ref["dpEx_I"][z]))) if z in ins_set
                    else (ref["dxEx_I"][z].add(Ival.pt(c_hi).mul(ref["dpEx_I"][z]))).hull_zero()
                    for z in barS_no_x
                ])
                err_lo = Ival.pt(e_tot_hi).mul(Ival.pt(POW2 + c_lo))
                err_hi = Ival.pt(e_tot_hi).mul(Ival.pt(POW2 + c_hi))
                xs_I = Ival(xs_lo_sum.sub(err_lo).lo, xs_hi_sum.add(err_hi).hi)
                if check_base_crossing_ival(m_ov, piI, L_I, hR_I, hL_I, th_I, dp_I, xs_I):
                    kind = ("base",)
                    return {
                        "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                        "vacuous": False,
                        "dqPairs": [] if fast else [(a, b, d) for (a, b), d in sorted(dq_map.items())],
                        "useRb": use_rb, "useGlob": False, "fanFp": fan_fp, "kind": kind,
                    }, "base" + ("+fp" if fan_fp else "")
    return None, "FAIL"


def build_ext_edge_clause_cert(data, geom, ref, x, p, ins, outs, pe, fT, fLp, fan_idx):
    n_rim = data["n_rim"]
    cap_faces = data["cap_faces"]
    dir_ef = data["dir_edge_face"]
    ptsI = geom["ptsI"]
    dist3I = geom["dist3I"]
    piI = geom["piI"]

    barS, barS_no_x = compute_barS(data, x, p, outs)
    outs_set = set(outs)
    barS_set = set(barS)

    active_edges = []
    for u, v in pe:
        ku = fan_idx[u][v] if u >= n_rim else None
        kv = fan_idx[v][u] if v >= n_rim else None
        active_edges.append((u, v, ku, kv))

    if any(z == x or z in outs_set or z not in barS_set for z in ins):
        return {
            "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
            "activeEdges": active_edges, "fT": fT, "fLp": fLp,
            "rSteps": [], "lSteps": [], "vacuous": True,
            "useRb": False, "useGlob": False, "fanFp": None, "alpha": 0, "beta": 0,
        }, "ext_vacuous"

    ex_u = (min(x, p), max(x, p))
    pe_set = {(min(u, v), max(u, v)) for u, v in pe if (min(u, v), max(u, v)) != ex_u}

    def unfold_with_steps(f_start, a0, b0, c0, pa0, pb0, pc0, f_goal):
        if f_start == f_goal:
            return (f_start, a0, b0, c0, pa0, pb0, pc0), []
        vis = {f_start: ((f_start, a0, b0, c0, pa0, pb0, pc0), [])}
        q = deque([f_start])
        while q:
            fi = q.popleft()
            (_, a, b, c, pa, pb, pc), steps = vis[fi]
            for eidx, (u, v, pu, pv) in enumerate(((a, b, pa, pb), (b, c, pb, pc), (c, a, pc, pa))):
                if (min(u, v), max(u, v)) not in pe_set:
                    continue
                if (v, u) not in dir_ef:
                    continue
                fj = dir_ef[(v, u)]
                if fj in vis or fj == fi:
                    continue
                wp = third_vert(cap_faces, fj, v, u)
                assert is_cyclic_triple(cap_faces[fj], v, u, wp)
                cy = compute_place_third_cy(ptsI[v], ptsI[u], ptsI[wp], dist3I[(v, u)])
                pw = place_third_2d_i(ptsI[v], ptsI[u], ptsI[wp], pv, pu, dist3I[(v, u)], cy)
                nsteps = steps + [(eidx, fj, wp, cy)]
                vis[fj] = ((fj, v, u, wp, pv, pu, pw), nsteps)
                if fj == f_goal:
                    return vis[fj]
                q.append(fj)
        raise RuntimeError(f"Unreachable face in ext_edge {(x, p)} {f_start}->{f_goal}")

    L_I, aR_I, hR_I, aL_I, hL_I = ref["L_I"], ref["aR_I"], ref["hR_I"], ref["aL_I"], ref["hL_I"]
    p_x2 = (Ival.zero(), Ival.zero())
    p_p2 = (L_I, Ival.zero())
    p_wR2 = (aR_I, hR_I.neg())
    p_wL2 = (aL_I, hL_I)

    stT, rSteps = unfold_with_steps(ref["fR"], p, x, ref["wR"], p_p2, p_x2, p_wR2, fT)
    stL, lSteps = unfold_with_steps(ref["fL"], x, p, ref["wL"], p_x2, p_p2, p_wL2, fLp)
    T0, T1, T2 = stT[4], stT[5], stT[6]
    L0, L1, L2 = stL[4], stL[5], stL[6]

    dq_map = {(a, b): dist2_oct_hi(ref["q0_I"][a], ref["q0_I"][b]) for i, a in enumerate(barS) for b in barS[i + 1 :]}
    configs = [(True, False), (True, True)] if barS_no_x else [(False, False)]
    for use_rb, use_fp in configs:
        res = compute_bounds_and_intervals(data, geom, ref, x, p, ins, outs, barS, barS_no_x, dq_map, use_rb, use_fp, fast=True)
        if res is None:
            continue
        th_I, dx_I, dp_I, _, fan_fp = res
        if th_I.lo < 0 or 2 * th_I.hi > piI.lo:
            continue
        tx_I = dx_I
        ty_I = dp_I.neg()

        mp.mp.dps = 55
        def mid(I: Ival):
            return (mp.mpf(I.lo) + mp.mpf(I.hi)) / (2 * mp.mpf(POW2))
        tTm = [(mid(pt[0]), mid(pt[1])) for pt in (T0, T1, T2)]
        tLm = [(mid(pt[0]), mid(pt[1])) for pt in (L0, L1, L2)]
        dxm, dpm, thm = mid(dx_I), mid(dp_I), mid(th_I)
        ct, st_ = mp.cos(thm), mp.sin(thm)
        poly = [(dxm + ct * pt[0] - st_ * pt[1], -dpm + st_ * pt[0] + ct * pt[1]) for pt in tLm]
        for i in range(3):
            p1, p2 = tTm[i], tTm[(i + 1) % 3]
            ddx, ddy = p2[0] - p1[0], p2[1] - p1[1]
            poly = clip_poly_hp_mp(poly, -ddy, ddx, ddy * p1[0] - ddx * p1[1])
            if len(poly) < 3:
                break
        cands = []
        v1x, v1y = tLm[1][0] - tLm[0][0], tLm[1][1] - tLm[0][1]
        v2x, v2y = tLm[2][0] - tLm[0][0], tLm[2][1] - tLm[0][1]
        det = v1x * v2y - v1y * v2x
        if len(poly) >= 3 and abs(det) > 0:
            qx = sum(pt[0] for pt in poly) / len(poly)
            qy = sum(pt[1] for pt in poly) / len(poly)
            for tx_, ty_ in [(qx, qy)] + [((qx + pt[0]) / 2, (qy + pt[1]) / 2) for pt in poly[:4]]:
                rx, ry = tx_ - dxm, ty_ + dpm
                px_ = ct * rx + st_ * ry
                py_ = -st_ * rx + ct * ry
                al = ((px_ - tLm[0][0]) * v2y - (py_ - tLm[0][1]) * v2x) / det
                be = (v1x * (py_ - tLm[0][1]) - v1y * (px_ - tLm[0][0])) / det
                if al >= 0 and be >= 0 and al + be <= 1:
                    cands.append((al, be))
        for a_s, b_s in (("0.333333333333", "0.333333333333"), ("0.5", "0.25"), ("0.25", "0.5"), ("0.2", "0.2")):
            cands.append((mp.mpf(a_s), mp.mpf(b_s)))

        for al_m, be_m in cands:
            al = max(0, min(POW2, int(mp.nint(al_m * POW2))))
            be = max(0, min(POW2 - al, int(mp.nint(be_m * POW2))))
            if check_general_tri_witness_ival(M_OV_FAST, piI, T0, T1, T2, L0, L1, L2, th_I, tx_I, ty_I, al, be):
                tag = "ext_leaf" if not barS_no_x else ("ext_rb" + ("+fp" if fan_fp else ""))
                return {
                    "x": x, "p": p, "ins": ins, "outs": outs, "barS": barS,
                    "activeEdges": active_edges, "fT": fT, "fLp": fLp,
                    "rSteps": rSteps, "lSteps": lSteps, "vacuous": False,
                    "useRb": use_rb, "useGlob": False, "fanFp": fan_fp, "alpha": al, "beta": be,
                }, tag
    return None, "FAIL"


# ---------------------------------------------------------------------------
# 5. Remap Pre-Trimmed Pure-RUP LRAT Proof to Lean's `(varP, varD)` Encoding
# ---------------------------------------------------------------------------
def build_remapped_lrat(data: dict[str, Any], geom: dict[str, Any]):
    n = data["n_cap"]
    n_rim = data["n_rim"]
    cw_fan = data["cw_fan"]
    max_deg = data["max_deg"]
    n_int = n - n_rim
    pr = data["lrat"]["proof"]
    vt = pr["var_table"]
    fan_idx = [{u: k for k, u in enumerate(cw_fan[v])} if v >= n_rim else {} for v in range(n)]

    def varP(v: int, k: int) -> int:
        return 1 + (v - n_rim) * max_deg + k

    def varD(x: int, z: int) -> int:
        return 1 + n_int * max_deg + (x - n_rim) * n_int + (z - n_rim)

    def lit_pos(var: int) -> int:
        return 2 * var

    def lit_neg(var: int) -> int:
        return 2 * var + 1

    # Map old 1-based var ID -> new var ID
    old_var_to_new: dict[int, int] = {}
    for idx0, entry in enumerate(vt):
        old_v = idx0 + 1
        if entry[0] == "P":
            _, z, w = entry
            old_var_to_new[old_v] = varP(z, fan_idx[z][w])
        elif entry[0] == "D":
            _, z, x = entry  # D[z, x] in JSON means x is strict ancestor of z -> varD(x, z) in Lean!
            old_var_to_new[old_v] = varD(x, z)
        else:
            raise ValueError(f"Unknown var_table entry: {entry}")

    def remap_lit(l: int) -> int:
        v = l // 2
        nv = old_var_to_new[v]
        return 2 * nv + (l % 2)

    # First collect all distinct (x, p) needed by edge & ext_edge clauses and build EdgeRefs!
    needed_xp: set[tuple[int, int]] = set()
    for kind, meta in zip(pr["orig_kinds"], pr["orig_meta"]):
        if kind in ("ovl_edge", "ovl_ext_edge"):
            needed_xp.add((meta["x"], meta["y"]))
    used_xp = sorted(needed_xp)
    edge_to_id = {ep: i for i, ep in enumerate(used_xp)}
    print(f"[cert] building {len(used_xp)} EdgeRefCerts (all without global FP)...")
    refs_list = [build_edge_ref_cert(data, geom, x, p) for x, p in used_xp]

    # Classify & certify all 12,074 original clauses into 4 clean blocks:
    #   struct, edge_fast, edge_exact, ext_edge
    struct_items: list[tuple[int, tuple, list[int]]] = []
    edge_fast_items: list[tuple[int, tuple, dict, list[int]]] = []
    edge_exact_items: list[tuple[int, tuple, dict, list[int]]] = []
    ext_items: list[tuple[int, tuple, dict, list[int]]] = []
    stats: dict[str, int] = {}

    for old_cid, (kind, meta, old_lits) in enumerate(zip(pr["orig_kinds"], pr["orig_meta"], pr["orig_clauses_lrat"])):
        remapped_set = {remap_lit(l) for l in old_lits}
        if kind == "struct_P_alo":
            z = meta[0]
            sc = ("alo", z)
            lits = [lit_pos(varP(z, k)) for k in range(len(cw_fan[z]))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_P_amo":
            z, u1, u2 = meta
            k1, k2 = fan_idx[z][u1], fan_idx[z][u2]
            sc = ("amo", z, k1, k2)
            lits = [lit_neg(varP(z, k1)), lit_neg(varP(z, k2))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_D_asym":
            z, w = meta
            kz = fan_idx[z][w]
            sc = ("acycDP", z, kz, w)
            lits = [lit_neg(varD(z, w)), lit_neg(varP(z, kz))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_D_child":
            z, w = meta
            kz = fan_idx[z][w]
            sc = ("parAnc", z, kz, w)
            lits = [lit_neg(varP(z, kz)), lit_pos(varD(w, z))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_D_dn":
            z, w, x = meta
            kz = fan_idx[z][w]
            sc = ("prop", x, w, z, kz)
            lits = [lit_neg(varD(x, w)), lit_neg(varP(z, kz)), lit_pos(varD(x, z))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_D_rim":
            z, r, x = meta
            kz = fan_idx[z][r]
            sc = ("upRim", x, z, r, kz)
            lits = [lit_neg(varD(x, z)), lit_neg(varP(z, kz))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "struct_D_up":
            z, w, x = meta
            kz = fan_idx[z][w]
            sc = ("upProp", x, z, w, kz)
            lits = [lit_neg(varD(x, z)), lit_neg(varP(z, kz)), lit_pos(varD(x, w))]
            assert set(lits) == remapped_set
            struct_items.append((old_cid, sc, lits))
        elif kind == "ovl_edge":
            x, p = meta["x"], meta["y"]
            ins, outs = list(meta["ins"]), list(meta["outs"])
            kp = fan_idx[x][p]
            lits = (
                [lit_neg(varP(x, kp))]
                + [lit_neg(varD(x, z)) for z in ins]
                + [lit_pos(varD(x, u)) for u in outs]
            )
            assert set(lits) == remapped_set
            ref = refs_list[edge_to_id[(x, p)]]
            cert, tag = build_edge_clause_cert(data, geom, ref, x, p, ins, outs, fast=True)
            if cert is not None:
                edge_fast_items.append((old_cid, (x, p, kp), cert, lits))
                stats["edge_fast:" + tag] = stats.get("edge_fast:" + tag, 0) + 1
            else:
                cert2, tag2 = build_edge_clause_cert(data, geom, ref, x, p, ins, outs, fast=False)
                assert cert2 is not None, f"Exact edge clause failed at old_cid={old_cid} {(x, p)}!"
                edge_exact_items.append((old_cid, (x, p, kp), cert2, lits))
                stats["edge_exact:" + tag2] = stats.get("edge_exact:" + tag2, 0) + 1
        elif kind == "ovl_ext_edge":
            x, p = meta["x"], meta["y"]
            ins, outs = list(meta["ins"]), list(meta["outs"])
            pe = [(int(a), int(b)) for a, b in meta["pe"]]
            fT, fLp = int(meta["fT"]), int(meta["fLp"])
            kp = fan_idx[x][p]
            pe_lits = []
            for u, v in pe:
                if u >= n_rim:
                    pe_lits.append(lit_pos(varP(u, fan_idx[u][v])))
                if v >= n_rim:
                    pe_lits.append(lit_pos(varP(v, fan_idx[v][u])))
            lits = (
                [lit_neg(varP(x, kp))]
                + [lit_neg(varD(x, z)) for z in ins]
                + [lit_pos(varD(x, u)) for u in outs]
                + pe_lits
            )
            assert set(lits) == remapped_set
            ref = refs_list[edge_to_id[(x, p)]]
            cert, tag = build_ext_edge_clause_cert(data, geom, ref, x, p, ins, outs, pe, fT, fLp, fan_idx)
            assert cert is not None, f"ExtEdge clause failed at old_cid={old_cid} {(x, p)}!"
            ext_items.append((old_cid, (x, p, kp), cert, lits))
            stats[tag] = stats.get(tag, 0) + 1
        else:
            raise ValueError(f"Unknown orig_kind: {kind}")

    print(f"[cert] 100% CERTIFIED: struct={len(struct_items)}, edge_fast={len(edge_fast_items)}, "
          f"edge_exact={len(edge_exact_items)}, ext_edge={len(ext_items)}")
    print(f"[cert] breakdown: {stats}")

    # Re-index all clauses into [0 .. nOrig + nDerived)
    old_to_new: dict[int, int] = {}
    all_clauses: list[list[int]] = []
    idx = 0
    for old_cid, _, lits in struct_items:
        old_to_new[old_cid] = idx
        all_clauses.append(lits)
        idx += 1
    for old_cid, _, _, lits in edge_fast_items:
        old_to_new[old_cid] = idx
        all_clauses.append(lits)
        idx += 1
    for old_cid, _, _, lits in edge_exact_items:
        old_to_new[old_cid] = idx
        all_clauses.append(lits)
        idx += 1
    for old_cid, _, _, lits in ext_items:
        old_to_new[old_cid] = idx
        all_clauses.append(lits)
        idx += 1
    n_orig = idx
    assert n_orig == pr["used_orig_clauses"]

    derived: list[tuple[list[int], list[int]]] = []
    for off, (old_cl, old_hints) in enumerate(zip(pr["derived_clauses_lrat"], pr["derived_hints_0based"])):
        old_cid = n_orig + off
        new_cl = [remap_lit(l) for l in old_cl]
        new_hs = [old_to_new[h] for h in old_hints]
        assert all(nh < idx for nh in new_hs), f"Hint out of order at {idx}"
        old_to_new[old_cid] = idx
        all_clauses.append(new_cl)
        derived.append((new_cl, new_hs))
        idx += 1
    n_total = idx
    assert len(derived[-1][0]) == 0, "Final clause is not empty!"

    max_lits = max(len(c) for c in all_clauses)
    max_hints = max(len(hs) for _, hs in derived)
    total_hints = sum(len(hs) for _, hs in derived)
    max_lit_val = max(l for c in all_clauses for l in c)
    assert max_lits <= 256, f"max_lits={max_lits}"
    assert max_hints <= 1024, f"max_hints={max_hints}"
    assert n_total < (1 << 20) - 1, f"n_total={n_total}"
    assert max_lit_val < 65536, f"max_lit={max_lit_val}"
    for c in all_clauses:
        for l in c:
            assert 0 < l < 65536

    # Exact bit-for-bit RUP check mirroring Durer.Cert.rupCheck!
    t_rup = time.time()
    for off, (cl, hs) in enumerate(derived):
        cid = n_orig + off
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
    print(f"[sat] VERIFIED ALL {len(derived)} RUP steps ({total_hints} hints) in {time.time() - t_rup:.2f}s! "
          f"max_lits={max_lits}, max_hints={max_hints}, max_lit={max_lit_val}")

    return {
        "used_xp": used_xp,
        "edge_to_id": edge_to_id,
        "refs_list": refs_list,
        "struct_items": struct_items,
        "edge_fast_items": edge_fast_items,
        "edge_exact_items": edge_exact_items,
        "ext_items": ext_items,
        "derived": derived,
        "all_clauses": all_clauses,
        "n_struct": len(struct_items),
        "n_edge_fast": len(edge_fast_items),
        "n_edge_exact": len(edge_exact_items),
        "n_ext": len(ext_items),
        "n_orig": n_orig,
        "n_derived": len(derived),
        "n_total": n_total,
        "total_hints": total_hints,
        "stats": stats,
    }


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


def emit_ctree(vals: list[int], lo: int, hi: int) -> str:
    if hi - lo == 1:
        return f"(CTree.leaf {vals[lo]})"
    mid = (lo + hi) // 2
    return f"(CTree.split {mid} {emit_ctree(vals, lo, mid)} {emit_ctree(vals, mid, hi)})"


def write_if_changed(path: pathlib.Path, text: str) -> None:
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


def emit_fin_fn(n: int, items: list[str], default: str) -> str:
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
    elif tag == "parAnc":
        return f".parAnc {sc[1]} {sc[2]} {sc[3]}"
    elif tag == "prop":
        return f".prop {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "upProp":
        return f".upProp {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "upRim":
        return f".upRim {sc[1]} {sc[2]} {sc[3]} {sc[4]}"
    elif tag == "acycDP":
        return f".acycDP {sc[1]} {sc[2]} {sc[3]}"
    raise ValueError(tag)


def fmt_fan_fp(ffp) -> str:
    if ffp is None:
        return "none"
    T, m_try = ffp
    t_s = "[" + ", ".join(str(v) for v in T) + "]"
    mt_s = "[" + ", ".join(f"({v}, {m})" for v, m in m_try) + "]"
    return f"some ⟨{t_s}, {mt_s}⟩"


def emit_edge_clause_cert_fast(cert: dict[str, Any]) -> str:
    kind = cert["kind"]
    if kind[0] == "direct":
        kind_s = f".direct ({kind[1]}) ({kind[2]})"
    elif kind[0] == "directAw":
        kind_s = f".directAw ({kind[1]})"
    elif kind[0] == "adapt":
        kind_s = f".adapt ({kind[1]})"
    else:
        kind_s = ".base"
    ins_s = "[" + ", ".join(str(v) for v in cert["ins"]) + "]"
    outs_s = "[" + ", ".join(str(v) for v in cert["outs"]) + "]"
    bar_s = "[" + ", ".join(str(v) for v in cert["barS"]) + "]"
    return (
        f"⟨{cert['x']}, {cert['p']}, {ins_s}, {outs_s}, {bar_s}, "
        f"{'true' if cert['vacuous'] else 'false'}, "
        f"{'true' if cert['useRb'] else 'false'}, false, "
        f"{fmt_fan_fp(cert['fanFp'])}, {kind_s}⟩"
    )


def emit_edge_clause_cert_exact(cert: dict[str, Any]) -> str:
    kind = cert["kind"]
    if kind[0] == "direct":
        kind_s = f".direct ({kind[1]}) ({kind[2]})"
    elif kind[0] == "directAw":
        kind_s = f".directAw ({kind[1]})"
    elif kind[0] == "adapt":
        kind_s = f".adapt ({kind[1]})"
    else:
        kind_s = ".base"
    ins_s = "[" + ", ".join(str(v) for v in cert["ins"]) + "]"
    outs_s = "[" + ", ".join(str(v) for v in cert["outs"]) + "]"
    bar_s = "[" + ", ".join(str(v) for v in cert["barS"]) + "]"
    dq_s = "[" + ", ".join(f"({a}, {b}, {d})" for a, b, d in cert["dqPairs"]) + "]"
    return (
        f"⟨{cert['x']}, {cert['p']}, {ins_s}, {outs_s}, {bar_s}, "
        f"{'true' if cert['vacuous'] else 'false'}, {dq_s}, "
        f"{'true' if cert['useRb'] else 'false'}, false, "
        f"{fmt_fan_fp(cert['fanFp'])}, {kind_s}⟩"
    )


def emit_ext_edge_clause_cert_fast(cert: dict[str, Any]) -> str:
    ins_s = "[" + ", ".join(str(v) for v in cert["ins"]) + "]"
    outs_s = "[" + ", ".join(str(v) for v in cert["outs"]) + "]"
    bar_s = "[" + ", ".join(str(v) for v in cert["barS"]) + "]"
    act_s = "[" + ", ".join(
        f"⟨{u}, {v}, {'some ' + str(ku) if ku is not None else 'none'}, {'some ' + str(kv) if kv is not None else 'none'}⟩"
        for u, v, ku, kv in cert["activeEdges"]
    ) + "]"
    rs_s = "[" + ", ".join(f"⟨{eidx}, {fj}, {wp}, {fmt_ival(cy)}⟩" for eidx, fj, wp, cy in cert["rSteps"]) + "]"
    ls_s = "[" + ", ".join(f"⟨{eidx}, {fj}, {wp}, {fmt_ival(cy)}⟩" for eidx, fj, wp, cy in cert["lSteps"]) + "]"
    return (
        f"⟨{cert['x']}, {cert['p']}, {ins_s}, {outs_s}, {bar_s}, "
        f"{act_s}, {cert['fT']}, {cert['fLp']}, {rs_s}, {ls_s}, "
        f"{'true' if cert['vacuous'] else 'false'}, "
        f"{'true' if cert['useRb'] else 'false'}, false, "
        f"{fmt_fan_fp(cert['fanFp'])}, ({cert['alpha']}), ({cert['beta']})⟩"
    )


# ---------------------------------------------------------------------------
# 7. Main Export Pipeline
# ---------------------------------------------------------------------------
def main():
    t_start = time.time()
    OUT_DIR.mkdir(parents=True, exist_ok=True)

    data = load_and_verify_mesh()
    geom = build_cap_geom_cert(data)
    sat = build_remapped_lrat(data, geom)

    n = data["n_cap"]
    n_rim = data["n_rim"]
    n_faces = len(data["cap_faces"])
    max_deg = data["max_deg"]
    refs_list = sat["refs_list"]
    edge_to_id = sat["edge_to_id"]
    NS = "Durer.Champions.Tet196SuperDome"

    # 1. Data.lean
    print("[emit] Data.lean")
    tris_s = ",\n  ".join(f"({a}, {b}, {c})" for a, b, c in data["tris"])
    cap_faces_s = ",\n  ".join(f"({a}, {b}, {c})" for a, b, c in data["cap_faces"])
    int_edges_s = ",\n  ".join(f"({u}, {v})" for u, v in data["int_edges"])
    vmaps_s = "\n".join(f"  | {k} => [" + ", ".join(str(v) for v in data["vmaps"][k]) + "]" for k in range(4))
    dual_tree_s = ", ".join(f"({pf}, {d})" for pf, d in data["dual_tree"])
    cw_fan_s = "\n".join(f"  | {v} => [" + ", ".join(str(u) for u in data["cw_fan"][v]) + "]" for v in range(n_rim, n))

    dir_by_u: dict[int, list[tuple[int, int]]] = {}
    for (u, v), fi in sorted(data["dir_edge_face"].items()):
        dir_by_u.setdefault(u, []).append((v, fi))
    dir_match_s = "\n".join(
        f"  | {u} => match b.val with " + " ".join(f"| {v} => some {fi}" for v, fi in dir_by_u[u]) + " | _ => none"
        for u in range(n) if u in dir_by_u
    )

    cap_par_rim = [i for i in range(n)]
    cap_dep_rim = [0] * n_rim + [-1] * (n - n_rim)
    adj_cap = [[] for _ in range(n)]
    for u, v in data["int_edges"]:
        adj_cap[u].append(v); adj_cap[v].append(u)
    q = deque(range(n_rim))
    while q:
        u = q.popleft()
        for w in adj_cap[u]:
            if cap_dep_rim[w] == -1:
                cap_dep_rim[w] = cap_dep_rim[u] + 1; cap_par_rim[w] = u; q.append(w)
    assert all(d >= 0 for d in cap_dep_rim)

    cap_dual_adj = [[] for _ in range(n_faces)]
    for fl in data["edge_faces"].values():
        if len(fl) == 2:
            cap_dual_adj[fl[0]].append(fl[1]); cap_dual_adj[fl[1]].append(fl[0])
    cap_fpar = [-1] * n_faces; cap_fdep = [0] * n_faces; cap_fpar[0] = 0
    fq = deque([0])
    while fq:
        u = fq.popleft()
        for w in cap_dual_adj[u]:
            if cap_fpar[w] == -1:
                cap_fpar[w] = u; cap_fdep[w] = cap_fdep[u] + 1; fq.append(w)
    assert all(p != -1 for p in cap_fpar)

    cap_par_s = "\n".join(f"  | {i} => {cap_par_rim[i]}" for i in range(n))
    cap_dep_s = "\n".join(f"  | {i} => {cap_dep_rim[i]}" for i in range(n))
    cap_fpar_s = "\n".join(f"  | {i} => {cap_fpar[i]}" for i in range(n_faces))
    cap_fdep_s = "\n".join(f"  | {i} => {cap_fdep[i]}" for i in range(n_faces))

    v_chunks = [data["vertsZ"][i : i + 49] for i in range(0, len(data["vertsZ"]), 49)]
    verts_defs = []
    for vi, vc in enumerate(v_chunks):
        vs = ",\n  ".join(f"({x}, {y}, {z})" for x, y, z in vc)
        verts_defs.append(f"@[expose] def meshVerts{vi} : List Vec3Z := [\n  {vs}\n]")
    verts_defs.append("@[expose] def meshVerts : List Vec3Z :=\n  " + " ++ ".join(f"meshVerts{vi}" for vi in range(len(v_chunks))))
    verts_block = "\n\n".join(verts_defs)

    write_if_changed(OUT_DIR / "Data.lean", f"""module

public import Durer.Polytope
public import Durer.Forest
public import Durer.Finite3DCapBridge

public section

namespace {NS}

open Durer Durer.Finite3DCapBridge

@[expose] def denom : ℕ := {data['denom']}

{verts_block}

@[expose] def meshTris : List (ℕ × ℕ × ℕ) := [
  {tris_s}
]

@[expose] def mesh : IntMesh where
  scale := denom
  hscale := by decide +kernel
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

end {NS}

end
""")

    # 2. PolytopeConv0..7.lean + PolytopeCert.lean (8 convexity shards of ~49 faces for < 500 MB RAM!)
    print("[emit] PolytopeConv0..7.lean + PolytopeCert.lean")
    CONV_SLICES = [
        (0, 49), (49, 98), (98, 147), (147, 196),
        (196, 245), (245, 294), (294, 343), (343, 388),
    ]
    for ci, (slo, shi) in enumerate(CONV_SLICES):
        if slo == 0:
            cexpr = f"mesh.tris.take {shi}"
        elif shi == 388:
            cexpr = f"mesh.tris.drop {slo}"
        else:
            cexpr = f"(mesh.tris.drop {slo}).take {shi - slo}"
        write_if_changed(OUT_DIR / f"PolytopeConv{ci}.lean", f"""module

public import {NS}.Data

public section

namespace {NS}

open Durer Durer.Finite3DCapBridge

theorem hconv{ci} : checkFacesConvexSlice mesh.verts ({cexpr}) = true := by decide +kernel

end {NS}

end
""")

    conv_imports = "\n".join(f"public import {NS}.PolytopeConv{ci}" for ci in range(len(CONV_SLICES)))
    write_if_changed(OUT_DIR / "PolytopeCert.lean", f"""module

public import {NS}.Data
{conv_imports}

public section

namespace {NS}

open Durer Durer.Finite3DCapBridge

theorem hstruct : mesh.checkStructure = true := by decide +kernel

theorem hconv : ∀ t ∈ mesh.tris,
    checkFaceConvexAt mesh.verts (mesh.ptZ t.1) (mesh.ptZ t.2.1) (mesh.ptZ t.2.2) = true := by
  intro t ht
  have hsplit : mesh.tris =
      mesh.tris.take 49 ++ (mesh.tris.drop 49).take 49 ++
      (mesh.tris.drop 98).take 49 ++ (mesh.tris.drop 147).take 49 ++
      (mesh.tris.drop 196).take 49 ++ (mesh.tris.drop 245).take 49 ++
      (mesh.tris.drop 294).take 49 ++ mesh.tris.drop 343 := by
    have h1 := (List.take_append_drop 49 mesh.tris).symm
    have h2 := (List.take_append_drop 49 (mesh.tris.drop 49)).symm
    have h3 := (List.take_append_drop 49 (mesh.tris.drop 98)).symm
    have h4 := (List.take_append_drop 49 (mesh.tris.drop 147)).symm
    have h5 := (List.take_append_drop 49 (mesh.tris.drop 196)).symm
    have h6 := (List.take_append_drop 49 (mesh.tris.drop 245)).symm
    have h7 := (List.take_append_drop 49 (mesh.tris.drop 294)).symm
    simp only [List.drop_drop] at h2 h3 h4 h5 h6 h7
    conv_lhs => rw [h1, h2, h3, h4, h5, h6, h7]
    simp [List.append_assoc]
  rw [hsplit] at ht
  simp only [List.mem_append] at ht
  rcases ht with ((((((h | h) | h) | h) | h) | h) | h) | h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv0 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv1 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv2 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv3 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv4 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv5 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv6 t h
  · simpa [checkFacesConvexSlice, BitTree.getD_ofList, IntMesh.ptZ] using List.all_eq_true.mp hconv7 t h

theorem hminDeg4 : checkMinDegree mesh.verts.length mesh.tris 4 = true := by decide +kernel
theorem hdualTree : checkDualTree mesh.tris dualTree = true := by decide +kernel
theorem h4cap : checkFourCapTet mesh cap0 vmaps = true := by decide +kernel
theorem hFD : checkCapFanData cap0 fan0 = true := by decide +kernel
theorem hfacesDistinct : checkCapFacesDistinct cap0 = true := by decide +kernel
theorem hsharedEdgesInt : checkCapSharedEdgesInt cap0 = true := by decide +kernel

end {NS}

end
""")

    # 3. CapGeomData.lean + CapGeomDef0..5.lean + CapGeomCert.lean
    print("[emit] CapGeomData.lean + CapGeomDef0..5.lean + CapGeomCert.lean")
    ptsI_fn = emit_fin_fn(n, [fmt_pt3(p) for p in geom["ptsI"]], f"(Ival.zero {P}, Ival.zero {P}, Ival.zero {P})")
    dist_by_u: dict[int, list[tuple[int, Ival]]] = {}
    for (u, v), d in sorted(geom["dist3I"].items()):
        dist_by_u.setdefault(u, []).append((v, d))
    dist_fn = (
        f"fun u v : Fin {n} => match u.val with\n"
        + "\n".join(
            f"  | {u} => match v.val with " + " ".join(f"| {v} => {fmt_ival(d)}" for v, d in dist_by_u[u]) + f" | _ => Ival.zero {P}"
            for u in range(n) if u in dist_by_u
        )
        + f"\n  | _ => Ival.zero {P}"
    )
    K_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["K_I"]], f"Ival.zero {P}")
    sinK_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["sinK_I"]], f"Ival.zero {P}")
    omcK_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["omcK_I"]], f"Ival.zero {P}")
    twoS_fn = emit_fin_fn(n, [fmt_ival(x) for x in geom["twoSinHalfK_I"]], f"Ival.zero {P}")
    ang_fn = (
        f"fun v : Fin {n} => match v.val with\n"
        + "\n".join(f"  | {v} => [" + ", ".join(fmt_ival(a) for a in geom["corner_angs"][v]) + "]" for v in range(n_rim, n))
        + "\n  | _ => []"
    )

    write_if_changed(OUT_DIR / "CapGeomData.lean", f"""module

public import {NS}.PolytopeCert

public section

namespace {NS}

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

end {NS}

end
""")

    DEF_CHUNK = 9
    def_ranges = [(lo, min(n, lo + DEF_CHUNK)) for lo in range(0, n, DEF_CHUNK)]
    for di, (dlo, dhi) in enumerate(def_ranges):
        write_if_changed(OUT_DIR / f"CapGeomDef{di}.lean", f"""module

public import {NS}.CapGeomData

public section

namespace {NS}

open Durer Durer.Interval Durer.Finite3DCapBridge

theorem hCapGeomDef_{di} :
    ∀ v : Fin cap0.n, {dlo} ≤ v.val → v.val < {dhi} →
      checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness v = true := by
  have hc : ((List.finRange {n}).filter fun v : Fin {n} => decide ({dlo} ≤ v.val ∧ v.val < {dhi})).all
      (checkCapGeomDefectAt cap0 fan0 capGeomData capGeomWitness) = true := by decide +kernel
  intro v h1 h2
  exact List.all_eq_true.mp hc v (List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true ⟨h1, h2⟩⟩)

end {NS}

end
""")

    def_imports = "\n".join(f"public import {NS}.CapGeomDef{di}" for di in range(len(def_ranges)))
    def_cases = "\n".join(
        f"  by_cases hd{di} : v.val < {dhi}\n  · exact hCapGeomDef_{di} v (by omega) hd{di}"
        for di, (dlo, dhi) in enumerate(def_ranges)
    )
    write_if_changed(OUT_DIR / "CapGeomCert.lean", f"""module

public import {NS}.CapGeomData
{def_imports}

public section

namespace {NS}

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

end {NS}

end
""")

    # 4. EdgeRefCert0..K-1.lean + EdgeRefAll.lean (10 edges/file, ZERO global FP!)
    REF_CHUNK = 10
    n_ref_chunks = (len(refs_list) + REF_CHUNK - 1) // REF_CHUNK
    print(f"[emit] EdgeRefCert0..{n_ref_chunks - 1}.lean ({len(refs_list)} edges, {REF_CHUNK}/file)")
    for ci in range(n_ref_chunks):
        lo = ci * REF_CHUNK
        hi = min(len(refs_list), (ci + 1) * REF_CHUNK)
        blocks = []
        for idx in range(lo, hi):
            ref = refs_list[idx]
            q0_fn = emit_fin_fn(n, [fmt_pt2(p) for p in ref["q0_I"]], f"(Ival.zero {P}, Ival.zero {P})")
            d0_fn = emit_fin_fn(n, [str(v) for v in ref["delta0_hi"]], "0")
            qn_fn = emit_fin_fn(n, [str(v) for v in ref["q0_norm_hi"]], "0")
            dp_fn = emit_fin_fn(n, [fmt_ival(v) for v in ref["dpEx_I"]], f"Ival.zero {P}")
            dx_fn = emit_fin_fn(n, [fmt_ival(v) for v in ref["dxEx_I"]], f"Ival.zero {P}")
            f0p_fn = emit_fin_fn(n, ["[" + ", ".join(str(k) for k in ref["f0_paths"][v]) + "]" for v in range(n)], "[]")
            par0_fn = emit_fin_fn(n, [str(v) for v in ref["par0"]], "0")
            dep0_fn = emit_fin_fn(n, [str(v) for v in ref["depth0"]], "0")
            bfs_s = ",\n    ".join(f"⟨{pf}, {cf}, {u}, {v}, {wp}, {fmt_ival(cy)}⟩" for pf, cf, u, v, wp, cy in ref["bfs_steps"])
            fancys_s = ", ".join(fmt_ival(cy) for cy in ref["fan_cys"])
            q0f_fn = emit_fin_fn(n, [str(v) for v in ref["q0_face"]], "0")
            blocks.append(f"""@[expose] def edgeRefS_{idx} : EdgeRefSummary {P} cap0 where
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
  M_glob_hi? := none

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
  glob? := none

theorem hEdgeRef_{idx} : EdgeRefSound cap0 fan0 pts0 capGeomData edgeRefS_{idx} :=
  edgeRefCert_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound edgeRefS_{idx} edgeRefW_{idx} (by decide +kernel)
""")
        write_if_changed(OUT_DIR / f"EdgeRefCert{ci}.lean", f"""module

public import {NS}.CapGeomCert

public section

namespace {NS}

open Durer Durer.Interval Durer.Finite3DCapBridge

""" + "\n".join(blocks) + f"\nend {NS}\n\nend\n")

    ref_imports = "\n".join(f"public import {NS}.EdgeRefCert{ci}" for ci in range(n_ref_chunks))
    ref_match = "\n".join(f"  | {i} => edgeRefS_{i}" for i in range(len(refs_list)))
    ref_sound_match = "\n".join(f"  | ⟨{i}, _⟩ => hEdgeRef_{i}" for i in range(len(refs_list)))
    write_if_changed(OUT_DIR / "EdgeRefAll.lean", f"""module

{ref_imports}

public section

namespace {NS}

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

end {NS}

end
""")

    # 5. Clauses0..3.lean + Clauses.lean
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
        return f"(CTree.split {items[mid][0]} {combine_subtrees(items[:mid])} {combine_subtrees(items[mid:])})"

    file_ranges = []
    for fi in range(CT_FILES):
        sub_defs = []
        sub_ranges = []
        for sk in range(SUBS_PER_FILE):
            k = fi * SUBS_PER_FILE + sk
            lo = k * ct_size
            hi = min(len(packed_clauses), (k + 1) * ct_size)
            if lo < hi:
                sub_defs.append(f"@[expose] def ctree_{k} : CTree := {emit_ctree(packed_clauses, lo, hi)}")
                sub_ranges.append((lo, hi, f"ctree_{k}"))
        file_tree_s = combine_subtrees(sub_ranges)
        file_ranges.append((sub_ranges[0][0], sub_ranges[-1][1], f"clauseTree_{fi}"))
        write_if_changed(OUT_DIR / f"Clauses{fi}.lean", f"""module

public import Durer.Lrat

public section

namespace {NS}

open Durer.Cert

set_option maxRecDepth 2000

""" + "\n\n".join(sub_defs) + f"""

@[expose] def clauseTree_{fi} : CTree := {file_tree_s}

end {NS}

end
""")

    top_tree_s = combine_subtrees(file_ranges)
    cl_imports = "\n".join(f"public import {NS}.Clauses{fi}" for fi in range(CT_FILES))
    write_if_changed(OUT_DIR / "Clauses.lean", f"""module

public import Durer.Lrat
{cl_imports}

public section

namespace {NS}

open Durer.Cert

@[expose] def nStruct : Nat := {sat['n_struct']}
@[expose] def nEdgeFast : Nat := {sat['n_edge_fast']}
@[expose] def nEdgeExact : Nat := {sat['n_edge_exact']}
@[expose] def nExtEdge : Nat := {sat['n_ext']}
@[expose] def nOrig : Nat := {sat['n_orig']}
@[expose] def nTotal : Nat := {sat['n_total']}

@[expose] def clauseTree : CTree := {top_tree_s}

@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get

theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel

end {NS}

end
""")

    # 6. StructCert0..S-1.lean
    STRUCT_CHUNK = 2600
    n_struct_chunks = (sat["n_struct"] + STRUCT_CHUNK - 1) // STRUCT_CHUNK
    print(f"[emit] StructCert0..{n_struct_chunks - 1}.lean ({sat['n_struct']} clauses, {STRUCT_CHUNK}/file)")
    for si in range(n_struct_chunks):
        lo = si * STRUCT_CHUNK
        hi = min(sat["n_struct"], (si + 1) * STRUCT_CHUNK)
        sc_items = [emit_struct_clause(sat["struct_items"][i][1]) for i in range(lo, hi)]
        sc_defs = emit_chunked_list_defs(f"structChunk_{si}", "StructClause cap0", sc_items, 200)
        write_if_changed(OUT_DIR / f"StructCert{si}.lean", f"""module

public import {NS}.PolytopeCert
public import {NS}.Clauses

public section

namespace {NS}

open Durer Durer.Cert Durer.Finite3DCapBridge

{sc_defs}

theorem hStructChunk_{si} {{par : Fin cap0.n → Fin cap0.n}} (hrim : cap0.IsRimForest par) :
    ∀ j, {lo} ≤ j → j < {hi} → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  have hc : checkStructChunk cap0 fan0 maxDeg clauseDB {lo} structChunk_{si} = true := by decide +kernel
  have hlen : structChunk_{si}.length = {hi - lo} := by decide +kernel
  intro j h1 h2
  exact checkStructChunk_sound hFD hrim {lo} structChunk_{si} hc j h1 (by omega)

end {NS}

end
""")

    # 7a. EdgeClauseCert0..E-1.lean (fast edge clauses, 50/file)
    EDGE_CL_CHUNK = 50
    edge_fast_items = sat["edge_fast_items"]
    n_ef_chunks = (len(edge_fast_items) + EDGE_CL_CHUNK - 1) // EDGE_CL_CHUNK
    base_ef = sat["n_struct"]
    print(f"[emit] EdgeClauseCert0..{n_ef_chunks - 1}.lean ({len(edge_fast_items)} fast edge clauses, {EDGE_CL_CHUNK}/file)")
    for ei in range(n_ef_chunks):
        lo = ei * EDGE_CL_CHUNK
        hi = min(len(edge_fast_items), (ei + 1) * EDGE_CL_CHUNK)
        abs_lo = base_ef + lo
        abs_hi = base_ef + hi
        item_blocks = []
        match_arms = []
        for idx_off, i in enumerate(range(lo, hi)):
            abs_i = base_ef + i
            _, (x, p, kp), cert, _ = edge_fast_items[i]
            e_id = edge_to_id[(x, p)]
            cs = emit_edge_clause_cert_fast(cert)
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
        write_if_changed(OUT_DIR / f"EdgeClauseCert{ei}.lean", f"""module

public import Durer.Finite3DCapBridge.EdgeClauseCertFast
public import {NS}.EdgeRefAll
public import {NS}.Clauses

public section

namespace {NS}

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

""" + "\n\n".join(item_blocks) + f"""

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
""" + "\n".join(match_arms) + f"""
  | _ + {hi - lo}, h => absurd h (by omega)

end {NS}

end
""")

    # 7b. EdgeClauseExactCert0.lean (the 6 ultra-tight exact edge clauses!)
    edge_exact_items = sat["edge_exact_items"]
    base_ex = base_ef + len(edge_fast_items)
    print(f"[emit] EdgeClauseExactCert0.lean ({len(edge_exact_items)} exact edge clauses)")
    ex_blocks = []
    ex_arms = []
    for idx_off, (_, (x, p, kp), cert, _) in enumerate(edge_exact_items):
        abs_i = base_ex + idx_off
        e_id = edge_to_id[(x, p)]
        cs = emit_edge_clause_cert_exact(cert)
        ex_blocks.append(
            f"@[expose] def exItem_{idx_off} : List (Fin nEdges × ℕ × EdgeClauseCert {P} cap0) :=\n"
            f"  [({e_id}, {kp}, {cs})]\n\n"
            f"private theorem hEX_{idx_off} :\n"
            f"    checkEdgeClauseChunk cap0 fan0 maxDeg capGeomData allRefs clauseDB {abs_i} exItem_{idx_off} = true := by\n"
            f"  decide +kernel"
        )
        ex_arms.append(
            f"  | {idx_off}, _ => checkEdgeClauseChunk_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual {abs_i} exItem_{idx_off} hEX_{idx_off} {abs_i} le_rfl (Nat.lt_succ_self _)"
        )
    write_if_changed(OUT_DIR / "EdgeClauseExactCert0.lean", f"""module

public import Durer.Finite3DCapBridge.EdgeClauseCert
public import {NS}.EdgeRefAll
public import {NS}.Clauses

public section

namespace {NS}

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

""" + "\n\n".join(ex_blocks) + f"""

theorem hEdgeClauseExactChunk_0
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
    ∀ j, {base_ex} ≤ j → j < {base_ex + len(edge_exact_items)} → ClauseTrue (valOfForest cap0 fan0 maxDeg par) (clauseOf clauseDB j) := by
  intro j h1 h2
  have hsub : j = {base_ex} + (j - {base_ex}) := by omega
  have hlt : j - {base_ex} < {len(edge_exact_items)} := by omega
  rw [hsub]
  exact match j - {base_ex}, hlt with
""" + "\n".join(ex_arms) + f"""
  | _ + {len(edge_exact_items)}, h => absurd h (by omega)

end {NS}

end
""")

    # 7c. ExtEdgeClauseCert0..X-1.lean (323 ext_edge clauses, 40/file)
    EXT_CL_CHUNK = 40
    ext_items = sat["ext_items"]
    n_ext_chunks = (len(ext_items) + EXT_CL_CHUNK - 1) // EXT_CL_CHUNK
    base_ext = base_ex + len(edge_exact_items)
    print(f"[emit] ExtEdgeClauseCert0..{n_ext_chunks - 1}.lean ({len(ext_items)} ext_edge clauses, {EXT_CL_CHUNK}/file)")
    for xi in range(n_ext_chunks):
        lo = xi * EXT_CL_CHUNK
        hi = min(len(ext_items), (xi + 1) * EXT_CL_CHUNK)
        abs_lo = base_ext + lo
        abs_hi = base_ext + hi
        item_blocks = []
        match_arms = []
        for idx_off, i in enumerate(range(lo, hi)):
            abs_i = base_ext + i
            _, (x, p, kp), cert, _ = ext_items[i]
            e_id = edge_to_id[(x, p)]
            cs = emit_ext_edge_clause_cert_fast(cert)
            item_blocks.append(
                f"@[expose] def extItem_{i} : List (Fin nEdges × ℕ × ExtEdgeClauseCertFast {P} cap0) :=\n"
                f"  [({e_id}, {kp}, {cs})]\n\n"
                f"private theorem hEXT_{i} :\n"
                f"    checkExtEdgeClauseChunkFast cap0 fan0 maxDeg capGeomData allRefs clauseDB {abs_i} extItem_{i} = true := by\n"
                f"  decide +kernel"
            )
            match_arms.append(
                f"  | {idx_off}, _ => checkExtEdgeClauseChunkFast_sound cap0 fan0 hFD pts0 capGeomData hCapGeomSound allRefs allRefs_sound maxDeg clauseDB hdev hno hrim hTconn hhinged hcompl hdual {abs_i} extItem_{i} hEXT_{i} {abs_i} le_rfl (Nat.lt_succ_self _)"
            )
        write_if_changed(OUT_DIR / f"ExtEdgeClauseCert{xi}.lean", f"""module

public import Durer.Finite3DCapBridge.ExtEdgeClauseCertFast
public import {NS}.EdgeRefAll
public import {NS}.Clauses

public section

namespace {NS}

open Durer Durer.Interval Durer.Cert Durer.Finite3DCapBridge

""" + "\n\n".join(item_blocks) + f"""

theorem hExtEdgeClauseChunk_{xi}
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
""" + "\n".join(match_arms) + f"""
  | _ + {hi - lo}, h => absurd h (by omega)

end {NS}

end
""")

    # 8. Replay0..R-1.lean (<= 12,000 hints/file)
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

public import {NS}.Clauses

public section

namespace {NS}

open Durer.Cert

{hints_defs}

theorem hReplay_{ri} (ν : Nat → Bool)
    (hprev : ∀ j, j < {abs_lo} → ClauseTrue ν (clauseOf clauseDB j)) :
    ∀ j, j < {abs_hi} → ClauseTrue ν (clauseOf clauseDB j) := by
  have hc : checkR clauseDB {abs_lo} hints_{ri} = true := by decide +kernel
  have hlen : hints_{ri}.length = {hi - lo} := by decide +kernel
  intro j hj
  exact checkR_sound clauseDB hints_{ri} {abs_lo} hc hprev j (by omega)

end {NS}

end
""")

    # 9. Top-level Durer/Champions/Tet196SuperDome.lean
    print(f"[emit] {OUT_TOP.name}")
    struct_imports = "\n".join(f"import {NS}.StructCert{si}" for si in range(n_struct_chunks))
    ef_imports = "\n".join(f"import {NS}.EdgeClauseCert{ei}" for ei in range(n_ef_chunks))
    ext_imports = "\n".join(f"import {NS}.ExtEdgeClauseCert{xi}" for xi in range(n_ext_chunks))
    rep_imports = "\n".join(f"import {NS}.Replay{ri}" for ri in range(n_rep_chunks))

    orig_cases = []
    for si in range(n_struct_chunks):
        hi = min(sat["n_struct"], (si + 1) * STRUCT_CHUNK)
        orig_cases.append(f"    by_cases hs{si} : j < {hi}\n    · exact hStructChunk_{si} hrim j (by omega) hs{si}")
    for ei in range(n_ef_chunks):
        hi = base_ef + min(len(edge_fast_items), (ei + 1) * EDGE_CL_CHUNK)
        orig_cases.append(f"    by_cases he{ei} : j < {hi}\n    · exact hEdgeClauseChunk_{ei} hdev hno hrim hTconn hhinged hcompl hdual j (by omega) he{ei}")
    orig_cases.append(f"    by_cases hex0 : j < {base_ex + len(edge_exact_items)}\n    · exact hEdgeClauseExactChunk_0 hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hex0")
    for xi in range(n_ext_chunks):
        hi = base_ext + min(len(ext_items), (xi + 1) * EXT_CL_CHUNK)
        orig_cases.append(f"    by_cases hxt{xi} : j < {hi}\n    · exact hExtEdgeClauseChunk_{xi} hdev hno hrim hTconn hhinged hcompl hdual j (by omega) hxt{xi}")
    orig_dispatch = "\n".join(orig_cases) + "\n    omega"

    chain = "h0"
    for ri in range(n_rep_chunks):
        chain = f"upTo_trans ({chain}) (hReplay_{ri} ν)"

    write_if_changed(OUT_TOP, f"""module

public import Durer.Defs

import Durer.Polytope
import Durer.Finite3DCapBridge
import {NS}.PolytopeCert
import {NS}.CapGeomCert
import {NS}.Clauses
{struct_imports}
{ef_imports}
import {NS}.EdgeClauseExactCert0
{ext_imports}
{rep_imports}

public section

/-!
# End-to-End Formalized Counterexample to Dürer's Conjecture (`Tet196SuperDome`)

Formalizes `polyhedron_196v_ns7_r12_sub200_zm2360_certified.json`:
- **196 vertices, 582 edges, 388 triangular faces, minimum vertex degree 4**
- **Macroscopic sub-200v Super-Dome**: `s = 1` literal coordinates, `Z_max / D = 0.23600 = 1/4.237`,
  `Vol = 2.1742×` regular tetrahedron, `Θ_cap = 41.02°`
- **4-cap `V_4 ⊂ A_4` regular tetrahedron symmetry**, each cap a 51-vertex / 97-face dome (`0` fans)
- **Pure-kernel `Ival {P}` (`m = {M_TRIG}`) + 100% pure-RUP LRAT proof**:
  `{sat['n_struct']}` structural clauses, `{sat['n_edge_fast']}` fast edge + `{sat['n_edge_exact']}` exact edge
  + `{sat['n_ext']}` extended-edge (`ext_edge`) clauses across `{len(refs_list)}` distinct edges,
  `{sat['n_derived']}` RUP-only derived LRAT clauses (`{sat['total_hints']}` hints).
- **Pure-kernel proof** (standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace {NS}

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

/-- **End-to-End Formalized Sub-200v Macroscopic Super-Dome Counterexample to Dürer's Conjecture (`196v / 388f`, `s = 1`):**
There exists a 196-vertex, 388-face, minimum-degree-4 rational triangulated convex polyhedron
with no non-overlapping connected edge unfolding. -/
theorem tet196_superDome_counterexample :
    ∃ S : Finset E3, S.card = 196 ∧ IsRationalPolytope S ∧
      IsTriangulatedPolytope S ∧ (faces S).card = 388 ∧
      MinVertexDegreeGE S 4 ∧ HasNoNet (faces S) := by
  refine ⟨mesh.vertSet, ?_, mesh.isRationalPolytope_vertSet,
    mesh.isTriangulatedPolytope_of_checks hstruct hconv, ?_,
    mesh.minVertexDegreeGE_of_check 4 hstruct hconv hminDeg4, ?_⟩
  · have hdist : mesh.checkVertsDistinct = true := by decide +kernel
    have hlen : mesh.verts.length = 196 := by decide +kernel
    rw [mesh.vertSet_card_of_distinct hdist, hlen]
  · have hfc := mesh.faces_card_of_checks hstruct hconv
    have hlen : mesh.tris.length = 388 := by decide +kernel
    rw [hfc, hlen]
  · exact regtet_hasNoNet_of_cap0 mesh cap0 vmaps dualTree hstruct hconv hdualTree h4cap hCap0_noNet

/-- **Disproof of Dürer's Conjecture** via `tet196_superDome_counterexample`. -/
theorem not_durerConjecture_by_tet196 : ¬ DurerConjecture := by
  intro hDurer
  obtain ⟨S, _, _, hpoly, _, _, hnoNet⟩ := tet196_superDome_counterexample
  obtain ⟨φ, hnet⟩ := hDurer S hpoly
  exact hnoNet.2 φ hnet

end {NS}

end
""")

    # Print exact sequential build list!
    mods = (
        [f"{NS}.Data"]
        + [f"{NS}.PolytopeConv{i}" for i in range(len(CONV_SLICES))]
        + [f"{NS}.PolytopeCert", f"{NS}.CapGeomData"]
        + [f"{NS}.CapGeomDef{i}" for i in range(len(def_ranges))]
        + [f"{NS}.CapGeomCert"]
        + [f"{NS}.EdgeRefCert{i}" for i in range(n_ref_chunks)]
        + [f"{NS}.EdgeRefAll"]
        + [f"{NS}.Clauses{i}" for i in range(CT_FILES)]
        + [f"{NS}.Clauses"]
        + [f"{NS}.StructCert{i}" for i in range(n_struct_chunks)]
        + [f"{NS}.EdgeClauseCert{i}" for i in range(n_ef_chunks)]
        + [f"{NS}.EdgeClauseExactCert0"]
        + [f"{NS}.ExtEdgeClauseCert{i}" for i in range(n_ext_chunks)]
        + [f"{NS}.Replay{i}" for i in range(n_rep_chunks)]
        + [NS]
    )
    (OUT_DIR / "build_order.txt").write_text("\n".join(mods) + "\n", encoding="utf-8")
    print(f"[DONE] Exported {len(mods)} Lean modules in {time.time() - t_start:.2f}s! Build order saved to {OUT_DIR / 'build_order.txt'}")


if __name__ == "__main__":
    main()
