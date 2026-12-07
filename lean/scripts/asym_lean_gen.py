"""Reusable exact-Q asymptotic cap -> Lean 4 certificate generator.

Generates compact, modular, zero-sorry, zero-native_decide Lean 4 modules targeting
`Durer.AsymptoticCapBridge`:
- `Data.lean`      : CapComplex (with BFS rim/dual proofs), RawRat P/Z/grad/kappa,
                     nbrs, leftF, edgeWLo, fanSpecs, varOf (BitTree).
- `GeomCert.lean`  : `ofAnisoRatCap` + `decide +kernel` checks for injectivity,
                     orientation, gradients, curvatures, Mode A `edgeWLo`, Mode B `fanSpecs`.
- `Clauses*.lean`  : Packed `CTree` clause database (`nOrig`, `nTotal`, `hEmptyClause`).
- `OrigCert*.lean` : Sharded `checkOrigRange` (`decide +kernel`, ~2500 clauses/shard).
- `Replay*.lean`   : Sharded `Durer.Cert.checkR` (`decide +kernel`, <= 12,000 hints/shard).
- `NoNet.lean`     : Combines OrigCert + Replay + hEmptyClause into `hCap_noNet`!
"""

import math
import os
from collections import deque
from fractions import Fraction


def lcm(a: int, b: int) -> int:
    return math.lcm(a, b)


def write_if_changed(path: str, content: str) -> None:
    if os.path.exists(path):
        with open(path, "r", encoding="utf-8") as f:
            if f.read() == content:
                return
    with open(path, "w", encoding="utf-8") as f:
        f.write(content)


def pack_clause(lits: list[int]) -> int:
    v = 0
    for i, l in enumerate(lits):
        assert 2 <= l < (1 << 16), f"Literal out of 16-bit range: {l}"
        v |= l << (16 * i)
    return v


def pack_hints(hints_0based: list[int]) -> int:
    v = 0
    for i, h in enumerate(hints_0based):
        assert 0 <= h + 1 < (1 << 20), f"Hint out of 20-bit range: {h}"
        v |= (h + 1) << (20 * i)
    return v


def build_ctree_expr(vals: list[int], offset: int) -> str:
    n = len(vals)
    assert n >= 1
    if n == 1:
        return f"(CTree.leaf {vals[0]})"
    mid = n // 2
    left = build_ctree_expr(vals[:mid], offset)
    right = build_ctree_expr(vals[mid:], offset + mid)
    return f"(CTree.split {offset + mid} {left} {right})"


def build_ctree_from_names(names_and_ranges: list[tuple[str, int, int]]) -> str:
    n = len(names_and_ranges)
    assert n >= 1
    if n == 1:
        return names_and_ranges[0][0]
    mid = n // 2
    left = build_ctree_from_names(names_and_ranges[:mid])
    right = build_ctree_from_names(names_and_ranges[mid:])
    pivot = names_and_ranges[mid][1]
    return f"(CTree.split {pivot} {left} {right})"


def rawrat_lit(q: Fraction) -> str:
    return f"({q.numerator}, {q.denominator})"


def det2_frac(a, b, c) -> Fraction:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def det2_0_frac(u, v) -> Fraction:
    return u[0] * v[1] - u[1] * v[0]


def rawrat_sub_den(a_den: int, b_den: int) -> int:
    return a_den * b_den


def det2raw0_den(u, v) -> int:
    # det2Raw0 (u0, u1) (v0, v1) = RawRat.sub (RawRat.mul u0 v1) (RawRat.mul u1 v0)
    return (u[0].denominator * v[1].denominator) * (u[1].denominator * v[0].denominator)


def orient_faces_ccw(P: list[tuple[Fraction, Fraction]], faces: list[list[int]]) -> list[tuple[int, int, int]]:
    out = []
    for f in faces:
        a, b, c = int(f[0]), int(f[1]), int(f[2])
        d = det2_frac(P[a], P[b], P[c])
        if d > 0:
            out.append((a, b, c))
        elif d < 0:
            out.append((a, c, b))
        else:
            raise ValueError(f"Degenerate face {(a, b, c)}")
    return out


def compute_cap_combinatorics(n: int, n_rim: int, faces: list[tuple[int, int, int]]):
    """Compute intEdges, nbrs, leftF, BFS rimPar/rimDep, BFS dualPar/dualDep."""
    edge_faces: dict[tuple[int, int], list[int]] = {}
    dir_edge_face: dict[tuple[int, int], int] = {}
    for fi, (a, b, c) in enumerate(faces):
        for u, v in ((a, b), (b, c), (c, a)):
            assert (u, v) not in dir_edge_face, f"Duplicate directed edge {(u, v)}"
            dir_edge_face[(u, v)] = fi
            e = (min(u, v), max(u, v))
            edge_faces.setdefault(e, []).append(fi)

    int_edges = sorted([e for e, fs in edge_faces.items() if len(fs) == 2])
    expected_e = (n - n_rim) + len(faces) - 1
    assert len(int_edges) == expected_e, f"Euler mismatch: {len(int_edges)} != {expected_e}"
    for e in int_edges:
        assert not (e[0] < n_rim and e[1] < n_rim), f"Rim-rim edge in intEdges: {e}"

    nbrs = [[] for _ in range(n)]
    for u, v in int_edges:
        nbrs[u].append(v)
        nbrs[v].append(u)
    for u in range(n):
        nbrs[u].sort()

    # Check leftF exists for every directed interior edge
    leftF: dict[tuple[int, int], int] = {}
    for u in range(n):
        for v in nbrs[u]:
            assert (u, v) in dir_edge_face, f"Missing leftFace({u}, {v})"
            leftF[(u, v)] = dir_edge_face[(u, v)]

    # Primal BFS to rim (0..n_rim-1)
    rim_dep = [-1] * n
    rim_par = list(range(n))
    q = deque()
    for r in range(n_rim):
        rim_dep[r] = 0
        rim_par[r] = r
        q.append(r)
    while q:
        u = q.popleft()
        for v in nbrs[u]:
            if rim_dep[v] == -1:
                rim_dep[v] = rim_dep[u] + 1
                rim_par[v] = u
                q.append(v)
    assert all(d >= 0 for d in rim_dep), "Disconnected cap vertices!"

    # Dual BFS to face 0
    m = len(faces)
    dual_adj = [[] for _ in range(m)]
    for e in int_edges:
        f1, f2 = edge_faces[e]
        dual_adj[f1].append(f2)
        dual_adj[f2].append(f1)
    dual_dep = [-1] * m
    dual_par = list(range(m))
    dual_dep[0] = 0
    q = deque([0])
    while q:
        f = q.popleft()
        for g in dual_adj[f]:
            if dual_dep[g] == -1:
                dual_dep[g] = dual_dep[f] + 1
                dual_par[g] = f
                q.append(g)
    assert all(d >= 0 for d in dual_dep), "Disconnected dual graph!"

    return int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep


def compute_grads_kappas(
    n: int,
    n_rim: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    Z: list[Fraction],
    nbrs: list[list[int]],
    leftF: dict[tuple[int, int], int],
):
    """Exact face gradients and vertex Gaussian curvatures (without A, B scaling)."""
    grads: list[tuple[Fraction, Fraction]] = []
    for a, b, c in faces:
        dx1, dy1 = P[b][0] - P[a][0], P[b][1] - P[a][1]
        dx2, dy2 = P[c][0] - P[a][0], P[c][1] - P[a][1]
        dz1, dz2 = Z[b] - Z[a], Z[c] - Z[a]
        det = dx1 * dy2 - dy1 * dx2
        assert det > 0
        gx = (dz1 * dy2 - dy1 * dz2) / det
        gy = (dx1 * dz2 - dz1 * dx2) / det
        assert dx1 * gx + dy1 * gy == dz1
        assert dx2 * gx + dy2 * gy == dz2
        grads.append((gx, gy))

    kaps: list[Fraction] = [Fraction(0)] * n
    kap_dens: list[int] = [1] * n
    for z in range(n_rim, n):
        s = Fraction(0)
        kd = 1
        for w in nbrs[z]:
            g_l = grads[leftF[(w, z)]]
            g_r = grads[leftF[(z, w)]]
            s += det2_0_frac(g_l, g_r)
            kd = lcm(kd, det2raw0_den(g_l, g_r))
        k = s / 2
        assert k > 0, f"Non-positive curvature at vertex {z}: {k}"
        kaps[z] = k
        kap_dens[z] = kd
    return grads, kaps, kap_dens


def ccw_fan_spokes(v: int, nbrs: list[list[int]], leftF: dict[tuple[int, int], int], faces: list[tuple[int, int, int]]) -> list[int]:
    """Return spokes around interior vertex `v` in CCW cyclic order matching lrat_core.py!"""
    # Given spoke u, the face to the left of (v -> u) is leftF[(v, u)] = (v, u, u_next) cyclically!
    def next_spoke(u: int) -> int:
        f = faces[leftF[(v, u)]]
        if f[0] == v and f[1] == u:
            return f[2]
        if f[1] == v and f[2] == u:
            return f[0]
        if f[2] == v and f[0] == u:
            return f[1]
        raise AssertionError(f"Broken face orientation for ({v}, {u}) in {f}")

    # Find canonical start or match lrat_core's exact spoke order? Wait: we'll match PA_pos/PA_neg/FA_in/FA_out!
    start = nbrs[v][0]
    cyc = [start]
    cur = next_spoke(start)
    while cur != start:
        cyc.append(cur)
        cur = next_spoke(cur)
    assert len(cyc) == len(nbrs[v]), f"Non-simple fan at {v}"
    return cyc


def reconstruct_fan_specs(
    A: int,
    B: int,
    n: int,
    n_rim: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    nbrs: list[list[int]],
    leftF: dict[tuple[int, int], int],
    proof: dict,
):
    """Extract all Mode B fans (v, q1, q2) from var_table, verify arc against PA/FA clauses,
    and build verified FanSpecData entries with integer lower bounds c1Lo, c2Lo!"""
    vt = proof["var_table"]
    fan_keys_set = set()
    for entry in vt:
        if entry[0] in ("PA", "FA"):
            fan_keys_set.add((int(entry[1]), int(entry[2]), int(entry[3])))
    fan_keys = sorted(fan_keys_set)
    if not fan_keys:
        return [], {}

    fan_index = {fk: idx for idx, fk in enumerate(fan_keys)}

    # Collect constraints on `arc` from struct_PA_pos, struct_PA_neg, struct_FA_in, struct_FA_out
    arc_must_in: dict[tuple[int, int, int], set[int]] = {fk: set() for fk in fan_keys}
    arc_must_out: dict[tuple[int, int, int], set[int]] = {fk: set() for fk in fan_keys}
    fan_clauses: dict[tuple[int, int, int], list[tuple[list[int], list[int]]]] = {fk: [] for fk in fan_keys}

    for cl, knd in zip(proof["orig_clauses_lrat"], proof["orig_kinds"]):
        dec = [(l % 2 == 0, vt[l // 2 - 1]) for l in cl]
        if knd == "struct_PA_pos":
            # [-P(v, w), +PA(v, q1, q2)]
            w = int(dec[0][1][2])
            fk = (int(dec[1][1][1]), int(dec[1][1][2]), int(dec[1][1][3]))
            arc_must_in[fk].add(w)
        elif knd == "struct_PA_neg":
            w = int(dec[0][1][2])
            fk = (int(dec[1][1][1]), int(dec[1][1][2]), int(dec[1][1][3]))
            arc_must_out[fk].add(w)
        elif knd == "struct_FA_in":
            u = int(dec[0][1][1])
            fk = (int(dec[1][1][1]), int(dec[1][1][2]), int(dec[1][1][3]))
            arc_must_in[fk].add(u)
        elif knd == "struct_FA_out":
            u = int(dec[0][1][1])
            fk = (int(dec[1][1][1]), int(dec[1][1][2]), int(dec[1][1][3]))
            arc_must_out[fk].add(u)
        elif knd == "ovl_fan":
            fk = (int(dec[0][1][1]), int(dec[0][1][2]), int(dec[0][1][3]))
            ins = [int(v[4]) for pos, v in dec[1:] if not pos]
            outs = [int(v[4]) for pos, v in dec[1:] if pos]
            fan_clauses[fk].append((ins, outs))

    def succ_in_face(f: tuple[int, int, int], v: int) -> int:
        if f[0] == v: return f[1]
        if f[1] == v: return f[2]
        if f[2] == v: return f[0]
        raise AssertionError()

    def pred_in_face(f: tuple[int, int, int], v: int) -> int:
        if f[0] == v: return f[2]
        if f[1] == v: return f[0]
        if f[2] == v: return f[1]
        raise AssertionError()

    specs = []
    for fk in fan_keys:
        v, q1, q2 = fk
        cyc = ccw_fan_spokes(v, nbrs, leftF, faces)
        d = len(cyc)
        # Reconstruct exact cyclic arc consistent with arc_must_in, arc_must_out, and ovl_fan cone!
        # In lrat_core.py, fans[v] is sorted by angle atan2(P[w]-P[v]) (which is a cyclic shift of `cyc`!).
        # Let's try all cyclic shifts of `cyc` so we find the EXACT `arc` matching q1, q2 AND PA/FA clauses!
        found = None
        for shift in range(d):
            sp = cyc[shift:] + cyc[:shift]
            arc_len = (q2 - q1) % d
            if arc_len == 0:
                continue
            arc = [sp[(q1 + 1 + k) % d] for k in range(arc_len)]
            rest = [u for u in sp if u not in arc]
            if not arc_must_in[fk].issubset(arc):
                continue
            if not arc_must_out[fk].isdisjoint(arc):
                continue
            fB = leftF[(arc[0], v)]
            fA = leftF[(v, arc[-1])]
            if fB == fA:
                continue
            # Verify chain
            chain_ok = all(leftF[(v, arc[k])] == leftF[(arc[k + 1], v)] for k in range(len(arc) - 1))
            if not chain_ok:
                continue
            # Compute the 4 cone rays
            rays = [
                (P[succ_in_face(faces[fB], v)][0] - P[v][0], P[succ_in_face(faces[fB], v)][1] - P[v][1]),
                (P[pred_in_face(faces[fB], v)][0] - P[v][0], P[pred_in_face(faces[fB], v)][1] - P[v][1]),
                (P[v][0] - P[succ_in_face(faces[fA], v)][0], P[v][1] - P[succ_in_face(faces[fA], v)][1]),
                (P[v][0] - P[pred_in_face(faces[fA], v)][0], P[v][1] - P[pred_in_face(faces[fA], v)][1]),
            ]
            # Try all pairs (r1, r2) with det2_0(r1, r2) > 0
            best_pair = None
            for r1_idx in range(4):
                for r2_idx in range(4):
                    r1, r2 = rays[r1_idx], rays[r2_idx]
                    if det2_0_frac(r1, r2) <= 0:
                        continue
                    c1_ex = [Fraction(0)] * n
                    c2_ex = [Fraction(0)] * n
                    for z in range(n_rim, n):
                        if z == v:
                            continue
                        dx, dy = P[z][0] - P[v][0], P[z][1] - P[v][1]
                        c1_ex[z] = kaps[z] * (A * r1[0] * dx + B * r1[1] * dy)
                        c2_ex[z] = -kaps[z] * (A * r2[0] * dx + B * r2[1] * dy)
                    # Check all ovl_fan clauses on this fk
                    min_margin = Fraction(10**18)
                    ok_all = True
                    for ins, outs in fan_clauses[fk]:
                        if set(ins) & set(outs):
                            continue
                        s1 = sum(
                            c1_ex[z] if z in ins else (Fraction(0) if z in outs else min(Fraction(0), c1_ex[z]))
                            for z in range(n_rim, n) if z != v
                        )
                        s2 = sum(
                            c2_ex[z] if z in ins else (Fraction(0) if z in outs else min(Fraction(0), c2_ex[z]))
                            for z in range(n_rim, n) if z != v
                        )
                        if s1 <= 0 or s2 <= 0:
                            ok_all = False
                            break
                        min_margin = min(min_margin, s1, s2)
                    if ok_all:
                        if best_pair is None or min_margin > best_pair[0]:
                            best_pair = (min_margin, r1_idx, r2_idx, c1_ex, c2_ex)
            if best_pair is not None:
                found = (arc, rest, fB, fA, best_pair)
                break
        assert found is not None, f"Failed to reconstruct valid FanSpecData for {fk}!"
        arc, rest, fB, fA, (margin, r1_idx, r2_idx, c1_ex, c2_ex) = found
        # Pick integer fanScale so floor(fanScale * c_ex) preserves strictly positive minSetScoreInt!
        fan_scale = 10**12
        while True:
            c1_lo = [math.floor(c1_ex[z] * fan_scale) if (z >= n_rim and z != v) else 0 for z in range(n)]
            c2_lo = [math.floor(c2_ex[z] * fan_scale) if (z >= n_rim and z != v) else 0 for z in range(n)]
            ok_sc = True
            for ins, outs in fan_clauses[fk]:
                if set(ins) & set(outs):
                    continue
                s1 = sum(c1_lo[z] if z in ins else (0 if z in outs else min(0, c1_lo[z])) for z in range(n_rim, n) if z != v)
                s2 = sum(c2_lo[z] if z in ins else (0 if z in outs else min(0, c2_lo[z])) for z in range(n_rim, n) if z != v)
                if s1 <= 0 or s2 <= 0:
                    ok_sc = False
                    break
            if ok_sc:
                break
            fan_scale *= 100
        specs.append({
            "key": fk,
            "v": v,
            "fB": fB,
            "fA": fA,
            "arc": arc,
            "rest": rest,
            "r1Idx": r1_idx,
            "r2Idx": r2_idx,
            "fanScale": fan_scale,
            "c1Lo": c1_lo,
            "c2Lo": c2_lo,
        })
    return specs, fan_index


def compute_edge_w_lo(
    A: int,
    B: int,
    n: int,
    n_rim: int,
    P: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    proof: dict,
):
    """Compute active (x, y) Mode A edge integer lower-bound table `edgeWLo` via zero-min center-radius arithmetic."""
    vt = proof["var_table"]
    edge_clauses: dict[tuple[int, int], list[tuple[list[int], list[int]]]] = {}
    for cl, knd in zip(proof["orig_clauses_lrat"], proof["orig_kinds"]):
        if knd == "ovl_edge":
            dec = [(l % 2 == 0, vt[l // 2 - 1]) for l in cl]
            assert not dec[0][0] and dec[0][1][0] == "P"
            x, y = int(dec[0][1][1]), int(dec[0][1][2])
            ins = [int(v[1]) for pos, v in dec[1:] if not pos]
            outs = [int(v[1]) for pos, v in dec[1:] if pos]
            edge_clauses.setdefault((x, y), []).append((ins, outs))

    edge_scale = 10**12
    while True:
        # Choose p_scale and kap_scale so center-radius error is << 1/edge_scale!
        p_scale = max(10**18, edge_scale * 10**6)
        kap_scale = max(10**18, edge_scale * 10**6)
        px = [math.floor(P[v][0] * p_scale) for v in range(n)]
        py = [math.floor(P[v][1] * p_scale) for v in range(n)]
        kap = [math.floor(kaps[v] * kap_scale) if v >= n_rim else 0 for v in range(n)]
        denom = kap_scale * p_scale * p_scale

        lo_table: dict[tuple[int, int], list[int]] = {}
        ok = True
        for x, y in sorted(edge_clauses.keys()):
            dxy = px[y] - px[x]
            ey = py[y] - py[x]
            adxy = abs(dxy)
            aey = abs(ey)
            ws = [0] * n
            for z in range(n_rim, n):
                if z == x:
                    continue
                dzx = px[z] - px[x]
                ez = py[z] - py[x]
                dot0 = A * (dzx * dxy) + B * (ez * ey)
                dot_err = A * (abs(dzx) + adxy + 1) + B * (abs(ez) + aey + 1)
                kz = kap[z]
                prod_lo = kz * dot0 - (abs(kz) + 1) * dot_err - abs(dot0)
                ws[z] = (prod_lo * edge_scale) // denom
            for ins, outs in edge_clauses[(x, y)]:
                if set(ins) & set(outs):
                    continue
                sc = sum(ws[z] if z in ins else (0 if z in outs else min(0, ws[z])) for z in range(n_rim, n) if z != x)
                if sc <= 0:
                    ok = False
                    break
            if not ok:
                break
            lo_table[(x, y)] = ws
        if ok:
            break
        edge_scale *= 10**5
        assert edge_scale <= 10**130, "Failed to find edgeScale!"
    return p_scale, kap_scale, edge_scale, px, py, kap, lo_table


def verify_all_orig_clauses_py(
    n: int,
    n_rim: int,
    nbrs: list[list[int]],
    fan_specs: list[dict],
    fan_index: dict,
    lo_table: dict[tuple[int, int], list[int]],
    proof: dict,
):
    """Mirror `checkOrigClauseAuto` in Python to guarantee 100% pass rate BEFORE writing Lean!"""
    vt = proof["var_table"]
    nbrs_set = [set(nb) for nb in nbrs]
    fan_arcs = [set(fs["arc"]) for fs in fan_specs]

    def dec_lit(l: int):
        pos = (l % 2 == 0)
        vid = l // 2
        if vid < 1 or vid > len(vt):
            return (pos, None)
        e = vt[vid - 1]
        if e[0] == "P":
            return (pos, ("P", int(e[1]), int(e[2])))
        if e[0] == "D":
            return (pos, ("D", int(e[1]), int(e[2])))
        if e[0] == "PA":
            return (pos, ("PA", fan_index[(int(e[1]), int(e[2]), int(e[3]))]))
        if e[0] == "FA":
            return (pos, ("FA", fan_index[(int(e[1]), int(e[2]), int(e[3]))], int(e[4])))
        return (pos, None)

    for ci, (cl, knd) in enumerate(zip(proof["orig_clauses_lrat"], proof["orig_kinds"])):
        assert len(cl) >= 1, f"Empty orig clause {ci}"
        p0, v0 = dec_lit(cl[0])
        rest = cl[1:]
        rest_dec = [dec_lit(l) for l in rest]
        ok = False
        if p0 and v0 is not None and v0[0] == "P":
            z = v0[1]
            all_pos_p = {dec_lit(l)[1][2] for l in cl if dec_lit(l)[0] and dec_lit(l)[1][0] == "P" and dec_lit(l)[1][1] == z}
            ok = (z >= n_rim) and nbrs_set[z].issubset(all_pos_p)
        elif p0 and v0 is not None and v0[0] == "PA":
            fi = v0[1]
            fs = fan_specs[fi]
            ins, outs = [], []
            tail_ok = True
            for p, v in rest_dec:
                if v is None or v[0] != "FA" or v[1] != fi:
                    tail_ok = False
                    break
                if p: outs.append(v[2])
                else: ins.append(v[2])
            if tail_ok:
                if set(ins) & set(outs):
                    ok = True
                else:
                    s1 = sum(fs["c1Lo"][z] if z in ins else (0 if z in outs else min(0, fs["c1Lo"][z])) for z in range(n_rim, n) if z != fs["v"])
                    s2 = sum(fs["c2Lo"][z] if z in ins else (0 if z in outs else min(0, fs["c2Lo"][z])) for z in range(n_rim, n) if z != fs["v"])
                    ok = (s1 > 0 and s2 > 0)
        elif (not p0) and v0 is not None and v0[0] == "P":
            z, w = v0[1], v0[2]
            is_struct = False
            if len(rest_dec) == 1:
                p1, v1 = rest_dec[0]
                if v1 is not None:
                    if not p1 and v1[0] == "P":
                        is_struct = (z == v1[1] and w != v1[2])
                    elif not p1 and v1[0] == "D":
                        is_struct = ((z == v1[1] and w < n_rim and v1[2] >= n_rim) or (z >= n_rim and v1[1] == w and v1[2] == z))
                    elif p1 and v1[0] == "D":
                        is_struct = (z >= n_rim and z == v1[1] and w == v1[2] and z != w)
                    elif p1 and v1[0] == "PA":
                        is_struct = (z == fan_specs[v1[1]]["v"] and w in fan_arcs[v1[1]])
                    elif not p1 and v1[0] == "PA":
                        is_struct = (z == fan_specs[v1[1]]["v"] and w not in fan_arcs[v1[1]])
                    elif p1 and v1[0] == "FA":
                        is_struct = (z >= n_rim and z == v1[2] and w == fan_specs[v1[1]]["v"] and z in fan_arcs[v1[1]])
                    elif not p1 and v1[0] == "FA":
                        is_struct = ((z == v1[2] and w < n_rim) or (z >= n_rim and z == v1[2] and w == fan_specs[v1[1]]["v"] and z not in fan_arcs[v1[1]]))
            elif len(rest_dec) == 2:
                (p1, v1), (p2, v2) = rest_dec
                if v1 is not None and v2 is not None:
                    if not p1 and p2 and v1[0] == "D" and v2[0] == "D":
                        is_struct = (z >= n_rim and z == v1[1] and w == v2[1] and v1[2] == v2[2] and v1[2] != w)
                    elif p1 and not p2 and v1[0] == "D" and v2[0] == "D":
                        is_struct = (z >= n_rim and z == v1[1] and w == v2[1] and v1[2] == v2[2] and v1[2] != z)
                    elif not p1 and p2 and v1[0] == "FA" and v2[0] == "FA":
                        is_struct = (z >= n_rim and z == v1[2] and w == v2[2] and v1[1] == v2[1] and w != fan_specs[v1[1]]["v"])
                    elif p1 and not p2 and v1[0] == "FA" and v2[0] == "FA":
                        is_struct = (z >= n_rim and z == v1[2] and w == v2[2] and v1[1] == v2[1] and w != fan_specs[v1[1]]["v"])
            if is_struct:
                ok = True
            elif z >= n_rim and (z, w) in lo_table:
                ins, outs = [], []
                tail_ok = True
                for p, v in rest_dec:
                    if v is None or v[0] != "D" or v[2] != z:
                        tail_ok = False
                        break
                    if p: outs.append(v[1])
                    else: ins.append(v[1])
                if tail_ok:
                    if set(ins) & set(outs):
                        ok = True
                    else:
                        ws = lo_table[(z, w)]
                        sc = sum(ws[u] if u in ins else (0 if u in outs else min(0, ws[u])) for u in range(n_rim, n) if u != z)
                        ok = (sc > 0)
        assert ok, f"Clause {ci} ({knd}) failed Python checkOrigClauseAuto! dec={[dec_lit(l) for l in cl]}"


def emit_cap_modules(
    out_dir: str,
    mod_prefix: str,
    namespace: str,
    A: int,
    B: int,
    n: int,
    n_rim: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    Z: list[Fraction],
    proof: dict,
    frame_expr: str = "CapFrame.vertical",
    bary_coords: list[tuple[Fraction, Fraction, Fraction]] | None = None,
    extra_data_lines: str = "",
    orig_chunk_size: int = 2500,
    max_hints_per_shard: int = 12000,
    clauses_per_file: int = 12000,
) -> list[str]:
    """Emit all Lean modules for ONE asymptotic cap refutation; returns sequential build order."""
    os.makedirs(out_dir, exist_ok=True)
    int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep = compute_cap_combinatorics(n, n_rim, faces)
    grads, kaps, kap_dens = compute_grads_kappas(n, n_rim, faces, P, Z, nbrs, leftF)
    fan_specs, fan_index = reconstruct_fan_specs(A, B, n, n_rim, faces, P, kaps, nbrs, leftF, proof)
    p_scale, kap_scale, edge_scale, px_arr, py_arr, kap_arr, lo_table = compute_edge_w_lo(
        A, B, n, n_rim, P, kaps, proof
    )
    verify_all_orig_clauses_py(n, n_rim, nbrs, fan_specs, fan_index, lo_table, proof)

    n_faces = len(faces)
    n_fans = len(fan_specs)
    build_order: list[str] = []

    # 1. Data.lean
    data_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        f"@[expose] def capN : ℕ := {n}",
        f"@[expose] def capNRim : ℕ := {n_rim}",
        "",
        f"@[expose] def capFacesList : List (Fin {n} × Fin {n} × Fin {n}) := [",
    ]
    for i, (a, b, c) in enumerate(faces):
        sep = "," if i + 1 < n_faces else ""
        data_lines.append(f"  ({a}, {b}, {c}){sep}")
    data_lines.append("]")
    data_lines.append("")
    data_lines.append(f"@[expose] def capIntEdgesList : List (Fin {n} × Fin {n}) := [")
    for i, (u, v) in enumerate(int_edges):
        sep = "," if i + 1 < len(int_edges) else ""
        data_lines.append(f"  ({u}, {v}){sep}")
    data_lines.append("]")
    data_lines.append("")
    data_lines.append(f"@[expose] def capParRim (u : Fin {n}) : Fin {n} :=")
    data_lines.append("  match u.val with")
    for u in range(n):
        data_lines.append(f"  | {u} => ⟨{rim_par[u]}, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.append("")
    data_lines.append(f"@[expose] def capDepRim (u : Fin {n}) : ℕ :=")
    data_lines.append("  match u.val with")
    for u in range(n):
        data_lines.append(f"  | {u} => {rim_dep[u]}")
    data_lines.append("  | _ => 0")
    data_lines.append("")
    data_lines.append(f"@[expose] def capDualPar (f : Fin {n_faces}) : Fin {n_faces} :=")
    data_lines.append("  match f.val with")
    for f in range(n_faces):
        data_lines.append(f"  | {f} => ⟨{dual_par[f]}, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.append("")
    data_lines.append(f"@[expose] def capDualDep (f : Fin {n_faces}) : ℕ :=")
    data_lines.append("  match f.val with")
    for f in range(n_faces):
        data_lines.append(f"  | {f} => {dual_dep[f]}")
    data_lines.append("  | _ => 0")
    data_lines.append("")
    # CapComplex proofs (exact fast pattern from Tet220PureEdge/Data.lean!)
    data_lines.extend([
        f"private lemma cap_rim_step_ok : ∀ u : Fin {n}, {n_rim} ≤ u.val →",
        "    primalAdj capIntEdgesList u (capParRim u) ∧ capDepRim (capParRim u) < capDepRim u := by",
        f"  have hc : (List.finRange {n}).all (fun u : Fin {n} =>",
        f"    if u.val < {n_rim} then true else",
        "    capIntEdgesList.any (fun e => (e.1 == u && e.2 == capParRim u) || (e.1 == capParRim u && e.2 == u)) &&",
        "    decide (capDepRim (capParRim u) < capDepRim u)) = true := by decide +kernel",
        "  intro u hu",
        "  have h := List.all_eq_true.mp hc u (List.mem_finRange u)",
        "  simp only [Nat.not_lt.mpr hu, ↓reduceIte, Bool.and_eq_true, List.any_eq_true, Bool.or_eq_true,",
        "    beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨e, he, hmatch⟩, hlt⟩ := h",
        "  refine ⟨?_, hlt⟩",
        "  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩",
        "  · have he' : e = (u, capParRim u) := Prod.ext h1 h2; exact Or.inl (he' ▸ he)",
        "  · have he' : e = (capParRim u, u) := Prod.ext h1 h2; exact Or.inr (he' ▸ he)",
        "",
        f"private lemma cap_int_connected_aux : ∀ k (u : Fin {n}), capDepRim u ≤ k →",
        f"    ∃ r : Fin {n}, r.val < {n_rim} ∧ Relation.ReflTransGen (primalAdj capIntEdgesList) u r := by",
        "  intro k; induction k with",
        "  | zero =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · exfalso; have ⟨_, hlt⟩ := cap_rim_step_ok u (Nat.le_of_not_lt hr); omega",
        "  | succ k ih =>",
        f"    intro u hu; by_cases hr : u.val < {n_rim}",
        "    · exact ⟨u, hr, Relation.ReflTransGen.refl⟩",
        "    · have ⟨hadj, hlt⟩ := cap_rim_step_ok u (Nat.le_of_not_lt hr)",
        "      obtain ⟨r, hr_lt, hpath⟩ := ih (capParRim u) (by omega)",
        "      exact ⟨r, hr_lt, Relation.ReflTransGen.head hadj hpath⟩",
        "",
        f"private lemma cap_dual_step_ok : ∀ f : Fin {n_faces}, f.val ≠ 0 →",
        "    dualAdj capFacesList capIntEdgesList f (capDualPar f) ∧ capDualDep (capDualPar f) < capDualDep f := by",
        f"  have hc : (List.finRange {n_faces}).all (fun f : Fin {n_faces} =>",
        "    if f.val == 0 then true else",
        "    let g := capDualPar f",
        "    (f != g) &&",
        "    capIntEdgesList.any (fun e =>",
        "      let f1 := capFacesList[f]; let f2 := capFacesList[g]",
        "      ((e.1 == f1.1 || e.1 == f1.2.1 || e.1 == f1.2.2) && (e.2 == f1.1 || e.2 == f1.2.1 || e.2 == f1.2.2)) &&",
        "      ((e.1 == f2.1 || e.1 == f2.2.1 || e.1 == f2.2.2) && (e.2 == f2.1 || e.2 == f2.2.1 || e.2 == f2.2.2))) &&",
        "    decide (capDualDep g < capDualDep f)) = true := by decide +kernel",
        "  intro f hf",
        "  have h := List.all_eq_true.mp hc f (List.mem_finRange f)",
        "  have hf0 : (f.val == 0) = false := beq_false_of_ne hf",
        "  simp only [hf0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, List.any_eq_true,",
        "    Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h",
        "  obtain ⟨⟨hne, e, he, ⟨h11, h12⟩, ⟨h21, h22⟩⟩, hlt⟩ := h",
        "  have hmem : ∀ {v : Fin " + str(n) + "} {f : Fin " + str(n) + " × Fin " + str(n) + " × Fin " + str(n) + "},",
        "      ((v = f.1 ∨ v = f.2.1) ∨ v = f.2.2) → memFace v f := by",
        "    intro v f hm; unfold memFace; rcases hm with (h | h) | h",
        "    · exact Or.inl h",
        "    · exact Or.inr (Or.inl h)",
        "    · exact Or.inr (Or.inr h)",
        "  exact ⟨⟨hne, e, he, ⟨hmem h11, hmem h12⟩, ⟨hmem h21, hmem h22⟩⟩, hlt⟩",
        "",
        f"private lemma cap_dual_to_zero : ∀ k (f : Fin {n_faces}), capDualDep f ≤ k →",
        "    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) f ⟨0, by decide⟩ := by",
        "  intro k; induction k with",
        "  | zero =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · exfalso; have ⟨_, hlt⟩ := cap_dual_step_ok f h0; omega",
        "  | succ k ih =>",
        "    intro f hf; by_cases h0 : f.val = 0",
        "    · have : f = ⟨0, by decide⟩ := Fin.ext h0; rw [this]; exact Relation.ReflTransGen.refl",
        "    · have ⟨hadj, hlt⟩ := cap_dual_step_ok f h0",
        "      exact Relation.ReflTransGen.head hadj (ih (capDualPar f) (by omega))",
        "",
        f"private lemma cap_dual_symm {{i j : Fin {n_faces}}} (h : dualAdj capFacesList capIntEdgesList i j) :",
        "    dualAdj capFacesList capIntEdgesList j i := by",
        "  rcases h with ⟨hne, e, he, h1, h2⟩; exact ⟨hne.symm, e, he, h2, h1⟩",
        "",
        f"private lemma cap_dual_rtg_symm {{a b : Fin {n_faces}}}",
        "    (h : Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) a b) :",
        "    Relation.ReflTransGen (dualAdj capFacesList capIntEdgesList) b a := by",
        "  induction h with",
        "  | refl => exact Relation.ReflTransGen.refl",
        "  | @tail _ c _ hbc ih => exact Relation.ReflTransGen.head (cap_dual_symm hbc) ih",
        "",
        "@[expose] def capC : CapComplex where",
        f"  n := {n}",
        f"  nRim := {n_rim}",
        "  faces := capFacesList",
        "  intEdges := capIntEdgesList",
        "  nRim_ge := by decide",
        "  nRim_le := by decide",
        "  faces_nonempty := by decide",
        "  euler := by decide +kernel",
        "  intEdges_lt := capIntEdgesLt_sound capIntEdgesList (by decide +kernel)",
        "  intEdges_nodup := capIntEdgesNodup_sound capIntEdgesList (by decide +kernel)",
        "  edge_two_faces := capEdgeTwoFaces_sound capFacesList capIntEdgesList (by decide +kernel)",
        f"  intVert_two_edges_in_face := capIntVertTwoEdges_sound {n} {n_rim} capFacesList capIntEdgesList (by decide +kernel)",
        "  int_connected_to_rim := fun v => by",
        f"    have hle : (List.finRange {n}).all (fun u : Fin {n} => decide (capDepRim u ≤ {n})) = true := by decide +kernel",
        f"    exact cap_int_connected_aux {n} v (of_decide_eq_true (List.all_eq_true.mp hle v (List.mem_finRange v)))",
        "  dual_connected := fun i j => by",
        f"    have hle : (List.finRange {n_faces}).all (fun f : Fin {n_faces} => decide (capDualDep f ≤ {n_faces})) = true := by decide +kernel",
        f"    have hi := cap_dual_to_zero {n_faces} i (of_decide_eq_true (List.all_eq_true.mp hle i (List.mem_finRange i)))",
        f"    have hj := cap_dual_to_zero {n_faces} j (of_decide_eq_true (List.all_eq_true.mp hle j (List.mem_finRange j)))",
        "    exact hi.trans (cap_dual_rtg_symm hj)",
        "",
    ])

    # PR, ZR, gradR, kapR, kapDen, nbrs, leftF, edgeWLo, fanSpecs, varOf
    if bary_coords is not None:
        data_lines.append(f"@[expose] def capBaryR (v : Fin {n}) : RawRat × RawRat × RawRat :=")
        data_lines.append("  match v.val with")
        for v in range(n):
            b0, b1, b2 = bary_coords[v]
            data_lines.append(f"  | {v} => ({rawrat_lit(b0)}, {rawrat_lit(b1)}, {rawrat_lit(b2)})")
        data_lines.append("  | _ => ((0, 1), (0, 1), (0, 1))")
        data_lines.append("")
        data_lines.append(f"@[expose] def capPR (v : Fin {n}) : RawRat × RawRat := baryToPQRaw (capBaryR v)")
    else:
        data_lines.append(f"@[expose] def capPR (v : Fin {n}) : RawRat × RawRat :=")
        data_lines.append("  match v.val with")
        for v in range(n):
            data_lines.append(f"  | {v} => ({rawrat_lit(P[v][0])}, {rawrat_lit(P[v][1])})")
        data_lines.append("  | _ => ((0, 1), (0, 1))")
    data_lines.append("")
    data_lines.append(f"@[expose] def capZR (v : Fin {n}) : RawRat :=")
    data_lines.append("  match v.val with")
    for v in range(n):
        data_lines.append(f"  | {v} => {rawrat_lit(Z[v])}")
    data_lines.append("  | _ => (0, 1)")
    data_lines.append("")
    data_lines.append(f"@[expose] def capGradR (fi : Fin {n_faces}) : RawRat × RawRat :=")
    data_lines.append("  match fi.val with")
    for fi in range(n_faces):
        data_lines.append(f"  | {fi} => ({rawrat_lit(grads[fi][0])}, {rawrat_lit(grads[fi][1])})")
    data_lines.append("  | _ => ((0, 1), (0, 1))")
    data_lines.append("")
    data_lines.append(f"@[expose] def capKapR (v : Fin {n}) : RawRat :=")
    data_lines.append("  match v.val with")
    for v in range(n):
        data_lines.append(f"  | {v} => {rawrat_lit(kaps[v])}")
    data_lines.append("  | _ => (0, 1)")
    data_lines.append("")
    data_lines.append(f"@[expose] def capKapDen (v : Fin {n}) : ℕ :=")
    data_lines.append("  match v.val with")
    for v in range(n):
        data_lines.append(f"  | {v} => {kap_dens[v]}")
    data_lines.append("  | _ => 1")
    data_lines.append("")
    data_lines.append(f"@[expose] def capNbrs (v : Fin {n}) : List (Fin {n}) :=")
    data_lines.append("  match v.val with")
    for v in range(n):
        nb_str = ", ".join(str(w) for w in nbrs[v])
        data_lines.append(f"  | {v} => [{nb_str}]")
    data_lines.append("  | _ => []")
    data_lines.append("")
    data_lines.append(f"@[expose] def capLeftF (a b : Fin {n}) : Fin {n_faces} :=")
    data_lines.append("  match a.val with")
    for a in range(n):
        branches = " ".join(f"| {b} => ⟨{leftF[(a, b)]}, by decide⟩" for b in nbrs[a])
        data_lines.append(f"  | {a} => match b.val with {branches} | _ => ⟨0, by decide⟩")
    data_lines.append("  | _ => ⟨0, by decide⟩")
    data_lines.append("")
    data_lines.append(f"@[expose] def capPScale : ℕ := {p_scale}")
    data_lines.append(f"@[expose] def capKapScale : ℕ := {kap_scale}")
    data_lines.append(f"@[expose] def capEdgeScale : ℕ := {edge_scale}")
    data_lines.append("")
    for fname, arr in [
        ("capPx", px_arr), ("capPy", py_arr), ("capKap", kap_arr),
    ]:
        data_lines.append(f"@[expose] def {fname} (v : Fin {n}) : ℤ :=")
        data_lines.append("  match v.val with")
        for v in range(n):
            data_lines.append(f"  | {v} => {arr[v]}")
        data_lines.append("  | _ => 0")
        data_lines.append("")
    by_x: dict[int, list[tuple[int, list[int]]]] = {}
    for (x, y), ws in sorted(lo_table.items()):
        by_x.setdefault(x, []).append((y, ws))
    for x, ylist in sorted(by_x.items()):
        data_lines.append(f"@[expose] def capEdgeWLo_{x} (y : ℕ) : Option (List ℤ) :=")
        data_lines.append("  match y with")
        for y, ws in ylist:
            ws_str = ", ".join(str(w) for w in ws)
            data_lines.append(f"  | {y} => some [{ws_str}]")
        data_lines.append("  | _ => none")
        data_lines.append("")
    data_lines.append(f"@[expose] def capEdgeWLo (x y : Fin {n}) : Option (List ℤ) :=")
    data_lines.append("  match x.val with")
    for x in sorted(by_x.keys()):
        data_lines.append(f"  | {x} => capEdgeWLo_{x} y.val")
    data_lines.append("  | _ => none")
    data_lines.append("")
    data_lines.append(f"@[expose] def capNFans : ℕ := {n_fans}")
    data_lines.append("")
    if n_fans == 0:
        data_lines.append("@[expose] def capFanSpecs : Fin capNFans → FanSpecData capC := fun fi => Fin.elim0 fi")
    else:
        data_lines.append(f"@[expose] def capFanSpecs (fi : Fin {n_fans}) : FanSpecData capC :=")
        data_lines.append("  match fi.val with")
        first_spec_lit = ""
        for fi, fs in enumerate(fan_specs):
            arc_s = ", ".join(f"⟨{u}, by decide⟩" for u in fs["arc"])
            rest_s = ", ".join(f"⟨{u}, by decide⟩" for u in fs["rest"])
            c1_s = ", ".join(str(c) for c in fs["c1Lo"])
            c2_s = ", ".join(str(c) for c in fs["c2Lo"])
            spec_lit = (
                f"{{ v := ⟨{fs['v']}, by decide⟩, fB := ⟨{fs['fB']}, by decide⟩, "
                f"fA := ⟨{fs['fA']}, by decide⟩, arc := [{arc_s}], rest := [{rest_s}], "
                f"r1Idx := ⟨{fs['r1Idx']}, by decide⟩, r2Idx := ⟨{fs['r2Idx']}, by decide⟩, "
                f"fanScale := {fs['fanScale']}, c1Lo := [{c1_s}], c2Lo := [{c2_s}] }}"
            )
            if fi == 0:
                first_spec_lit = spec_lit
            data_lines.append(f"  | {fi} => {spec_lit}")
        data_lines.append(f"  | _ => {first_spec_lit}")
    data_lines.append("")

    # varOf as BitTree (O(log V) lookup!)
    vt = proof["var_table"]
    var_elems = ["none"]  # index 0 = none; indices 1..num_vars = var_table[0..num_vars-1]
    for e in vt:
        if e[0] == "P":
            var_elems.append(f"some (.varP ⟨{int(e[1])}, by decide⟩ ⟨{int(e[2])}, by decide⟩)")
        elif e[0] == "D":
            var_elems.append(f"some (.varD ⟨{int(e[1])}, by decide⟩ ⟨{int(e[2])}, by decide⟩)")
        elif e[0] == "PA":
            fi = fan_index[(int(e[1]), int(e[2]), int(e[3]))]
            var_elems.append(f"some (.varPA ⟨{fi}, by decide⟩)")
        elif e[0] == "FA":
            fi = fan_index[(int(e[1]), int(e[2]), int(e[3]))]
            var_elems.append(f"some (.varFA ⟨{fi}, by decide⟩ ⟨{int(e[4])}, by decide⟩)")
        else:
            raise ValueError(f"Unknown var_table entry: {e}")

    # Emit varTable in chunks of 400 to avoid deep list literals
    chunk_sz = 400
    v_parts = []
    for ci in range(0, len(var_elems), chunk_sz):
        part = var_elems[ci:ci + chunk_sz]
        pname = f"capVarList_{ci // chunk_sz}"
        v_parts.append(pname)
        data_lines.append(f"@[expose] def {pname} : List (Option (AsymVar capC capNFans)) := [")
        for j, el in enumerate(part):
            sep = "," if j + 1 < len(part) else ""
            data_lines.append(f"  {el}{sep}")
        data_lines.append("]")
        data_lines.append("")
    data_lines.append(f"@[expose] def capVarTree : BitTree (Option (AsymVar capC capNFans)) :=")
    data_lines.append(f"  BitTree.ofList ({' ++ '.join(v_parts)})")
    data_lines.append("")
    data_lines.append("@[expose] def capVarOf (vid : ℕ) : Option (AsymVar capC capNFans) := capVarTree.getD vid none")
    data_lines.append("")
    if extra_data_lines:
        data_lines.append(extra_data_lines)
        data_lines.append("")
    data_lines.append(f"end {namespace}")
    data_lines.append("")
    data_lines.append("end")
    write_if_changed(os.path.join(out_dir, "Data.lean"), "\n".join(data_lines) + "\n")
    build_order.append(f"{mod_prefix}.Data")

    # 2. GeomCert.lean
    geom_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        f"public import {mod_prefix}.Data",
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        "",
        "lemma hDen : checkRawDenPos capPR capZR = true := by decide +kernel",
        "lemma hDist : checkPRDistinct capPR = true := by decide +kernel",
        "lemma hPos : checkFacesPosRaw capC capPR = true := by decide +kernel",
        "lemma hFDist : checkCapFacesDistinct capC = true := by decide +kernel",
        "lemma hShared : checkCapSharedEdgesInt capC = true := by decide +kernel",
        "lemma hOpp : checkEdgeOppOrient capC = true := by decide +kernel",
        "",
        f"@[expose] noncomputable def capAC : AsymptoticCap :=",
        f"  ofAnisoRatCap {A} {B} (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp",
        "",
        "lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by decide +kernel",
        "lemma hNbrs : checkNbrs capC capNbrs = true := by decide +kernel",
        "lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := by decide +kernel",
        "lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by decide +kernel",
        "lemma hCoordKapBnd : checkCoordKapFloor capPScale capKapScale capC capPR capKapR capPx capPy capKap = true := by decide +kernel",
        "",
    ]
    # Balance slices by active edge count (~50 active edges per decide +kernel call!)
    active_per_x = [len(by_x.get(x, [])) for x in range(n)]
    eslices = []
    cur_lo = 0
    cur_cnt = 0
    for x in range(n):
        if cur_cnt > 0 and cur_cnt + active_per_x[x] > 50:
            eslices.append((cur_lo, x))
            cur_lo = x
            cur_cnt = 0
        cur_cnt += active_per_x[x]
    if cur_lo < n:
        eslices.append((cur_lo, n))
    for si, (xlo, xhi) in enumerate(eslices):
        geom_lines.append(
            f"private lemma hEdgeW_{si} : checkEdgeWLoSliceInt {A} {B} capEdgeScale capPScale capKapScale capC "
            f"capPx capPy capKap capEdgeWLo {xlo} {xhi} = true := by decide +kernel"
        )
    geom_lines.extend([
        "",
        "theorem hEdgeW : ∀ (x y : Fin capC.n) (ws : List ℤ), capEdgeWLo x y = some ws →",
        "    ws.length = capC.n ∧ ∀ z : Fin capC.n, capC.nRim ≤ z.val → z ≠ x →",
        "      RawRat.leB (ws.getD z.val 0, capEdgeScale)",
        f"        (RawRat.mul (capKapR z) (dot2AnisoRaw {A} {B} (sub2Raw (capPR z) (capPR x)) (sub2Raw (capPR y) (capPR x)))) = true := by",
        "  intro x y ws hxy",
    ])
    for si, (xlo, xhi) in enumerate(eslices):
        if si + 1 < len(eslices):
            geom_lines.append(f"  by_cases h{si} : x.val < {xhi}")
            geom_lines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) h{si} hxy")
        else:
            geom_lines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) x.isLt hxy")
    geom_lines.append("")
    if n_fans == 0:
        geom_lines.append(f"lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := fun fi => Fin.elim0 fi")
    else:
        geom_lines.extend([
            f"lemma hFanSpecs : ∀ fi : Fin capNFans, checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi) = true := by",
            f"  have hc : (List.finRange capNFans).all (fun fi => checkFanSpecData {A} {B} capC capPR capKapR capNbrs capLeftF (capFanSpecs fi)) = true := by decide +kernel",
            "  exact fun fi => List.all_eq_true.mp hc fi (List.mem_finRange fi)",
        ])
    geom_lines.extend(["", f"end {namespace}", "", "end"])
    write_if_changed(os.path.join(out_dir, "GeomCert.lean"), "\n".join(geom_lines) + "\n")
    build_order.append(f"{mod_prefix}.GeomCert")

    # 3. Clauses*.lean
    all_clauses = proof["orig_clauses_lrat"] + proof["derived_clauses_lrat"]
    packed_clauses = [pack_clause(cl) for cl in all_clauses]
    n_orig = len(proof["orig_clauses_lrat"])
    n_total = len(packed_clauses)
    assert all_clauses[-1] == [], "Last derived clause must be empty!"

    cl_submods = []
    sub_ctree_size = 384
    for file_idx, start in enumerate(range(0, n_total, clauses_per_file)):
        end = min(start + clauses_per_file, n_total)
        sub_name = f"Clauses{file_idx}"
        cl_submods.append((sub_name, start, end))
        cl_lines = [
            "module",
            "",
            "public import Durer.Lrat",
            "",
            "public section",
            "",
            f"namespace {namespace}",
            "",
            "open Durer.Cert",
            "",
            "set_option maxHeartbeats 2000000",
            "",
            "set_option maxRecDepth 2000",
            "",
        ]
        sub_trees = []
        for t_idx, s0 in enumerate(range(start, end, sub_ctree_size)):
            e0 = min(s0 + sub_ctree_size, end)
            tname = f"ctree_{file_idx}_{t_idx}"
            sub_trees.append((tname, s0, e0))
            expr = build_ctree_expr(packed_clauses[s0:e0], s0)
            cl_lines.append(f"@[expose] def {tname} : CTree := {expr}")
            cl_lines.append("")
        root_expr = build_ctree_from_names(sub_trees)
        cl_lines.append(f"@[expose] def clauseTree_{file_idx} : CTree := {root_expr}")
        cl_lines.append("")
        cl_lines.append(f"end {namespace}")
        cl_lines.append("")
        cl_lines.append("end")
        write_if_changed(os.path.join(out_dir, f"{sub_name}.lean"), "\n".join(cl_lines) + "\n")
        build_order.append(f"{mod_prefix}.{sub_name}")

    # Clauses.lean
    cl_top = [
        "module",
        "",
        "public import Durer.Lrat",
    ]
    for sub_name, _, _ in cl_submods:
        cl_top.append(f"public import {mod_prefix}.{sub_name}")
    cl_top.extend([
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer.Cert",
        "",
        f"@[expose] def nOrig : Nat := {n_orig}",
        f"@[expose] def nTotal : Nat := {n_total}",
        "",
        f"@[expose] def clauseTree : CTree := {build_ctree_from_names([(f'clauseTree_{i}', s, e) for i, (_, s, e) in enumerate(cl_submods)])}",
        "",
        "@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get",
        "",
        "theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel",
        "",
        f"end {namespace}",
        "",
        "end",
    ])
    write_if_changed(os.path.join(out_dir, "Clauses.lean"), "\n".join(cl_top) + "\n")
    build_order.append(f"{mod_prefix}.Clauses")

    # 4. OrigCert*.lean (weighted cost sub-chunking so each decide +kernel uses < 300 MB RAM!)
    orig_kinds = proof["orig_kinds"]
    def _clause_cost(i: int) -> int:
        k = orig_kinds[i]
        if k.startswith("ovl_"):
            return 10
        if k == "struct_P_alo":
            return 12
        return 1

    # First partition into small sub-lemmas (cost <= 400 -> <= 40 ovl or <= 400 struct)
    sub_ranges: list[tuple[int, int]] = []
    cur_s = 0
    cur_c = 0
    for i in range(n_orig):
        w = _clause_cost(i)
        if i > cur_s and cur_c + w > 400:
            sub_ranges.append((cur_s, i - cur_s))
            cur_s = i
            cur_c = 0
        cur_c += w
    if cur_s < n_orig:
        sub_ranges.append((cur_s, n_orig - cur_s))

    # Group up to 6 sub-lemmas per OrigCert file (~2400 cost/file, <= 240 ovl/file)
    orig_shards = []
    subs_per_file = 6
    for oi, si0 in enumerate(range(0, len(sub_ranges), subs_per_file)):
        group = sub_ranges[si0:si0 + subs_per_file]
        start = group[0][0]
        count = sum(c for _, c in group)
        sname = f"OrigCert{oi}"
        orig_shards.append((sname, start, count))
        olines = [
            "module",
            "",
            "public import Durer.AsymptoticCapBridge",
            f"public import {mod_prefix}.Data",
            f"public import {mod_prefix}.Clauses",
            "",
            "public section",
            "",
            f"namespace {namespace}",
            "",
            "open Durer.AsymptoticCapBridge",
            "",
        ]
        if len(group) == 1:
            olines.extend([
                f"theorem hOrigChunk_{oi} :",
                f"    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB {start} {count} = true := by",
                "  decide +kernel",
            ])
        else:
            olines.extend([
                "private lemma checkOrigRange_cat (s c1 c2 : ℕ)",
                "    (h1 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s c1 = true)",
                "    (h2 : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB (s + c1) c2 = true) :",
                "    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB s (c1 + c2) = true := by",
                "  induction c1 generalizing s with",
                "  | zero => simpa using h2",
                "  | succ k ih =>",
                "    rw [Nat.succ_add]",
                "    simp only [checkOrigRange, Bool.and_eq_true] at h1 ⊢",
                "    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩",
                "",
            ])
            for gi, (gs, gc) in enumerate(group):
                olines.append(
                    f"private lemma hSub_{oi}_{gi} : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB {gs} {gc} = true := by decide +kernel"
                )
            olines.append("")
            olines.append(f"theorem hOrigChunk_{oi} :")
            olines.append(f"    checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB {start} {count} = true := by")
            acc_len = group[0][1]
            olines.append(f"  have h0 := hSub_{oi}_0")
            for gi in range(1, len(group)):
                gc = group[gi][1]
                olines.append(
                    f"  have h{gi} : checkOrigRange capC capNbrs capFanSpecs capVarOf capEdgeWLo clauseDB {start} {acc_len + gc} = true :="
                )
                olines.append(
                    f"    checkOrigRange_cat {start} {acc_len} {gc} h{gi - 1} hSub_{oi}_{gi}"
                )
                acc_len += gc
            olines.append(f"  exact h{len(group) - 1}")
        olines.extend(["", f"end {namespace}", "", "end"])
        write_if_changed(os.path.join(out_dir, f"{sname}.lean"), "\n".join(olines) + "\n")
        build_order.append(f"{mod_prefix}.{sname}")

    # 5. Replay*.lean (<= max_hints_per_shard hints each!)
    deriv_hints = proof["derived_hints_0based"]
    replay_shards = []
    cur_start = n_orig
    cur_packed: list[int] = []
    cur_hint_sum = 0
    for idx, hs in enumerate(deriv_hints):
        h_len = max(1, len(hs))
        if cur_packed and cur_hint_sum + h_len > max_hints_per_shard:
            replay_shards.append((cur_start, cur_packed))
            cur_start += len(cur_packed)
            cur_packed = []
            cur_hint_sum = 0
        cur_packed.append(pack_hints(hs))
        cur_hint_sum += h_len
    if cur_packed:
        replay_shards.append((cur_start, cur_packed))
    assert replay_shards[-1][0] + len(replay_shards[-1][1]) == n_total

    for ri, (rstart, rpacked) in enumerate(replay_shards):
        rend = rstart + len(rpacked)
        sname = f"Replay{ri}"
        rlines = [
            "module",
            "",
            f"public import {mod_prefix}.Clauses",
            "",
            "public section",
            "",
            f"namespace {namespace}",
            "",
            "open Durer.Cert",
            "",
            "set_option maxHeartbeats 2000000",
            "",
        ]
        part_sz = 200
        pnames = []
        for pi in range(0, len(rpacked), part_sz):
            part = rpacked[pi:pi + part_sz]
            pn = f"hints_{ri}_p{pi // part_sz}"
            pnames.append(pn)
            rlines.append(f"@[expose] def {pn} : List Nat := [")
            for j, val in enumerate(part):
                sep = "," if j + 1 < len(part) else ""
                rlines.append(f"  {val}{sep}")
            rlines.append("]")
            rlines.append("")
        rlines.append(f"@[expose] def hints_{ri} : List Nat := {' ++ '.join(pnames)}")
        rlines.append("")
        rlines.append(f"theorem hReplay_{ri} (ν : Nat → Bool)")
        rlines.append(f"    (hprev : ∀ j, j < {rstart} → ClauseTrue ν (clauseOf clauseDB j)) :")
        rlines.append(f"    ∀ j, j < {rend} → ClauseTrue ν (clauseOf clauseDB j) := by")
        rlines.append(f"  have hc : checkR clauseDB {rstart} hints_{ri} = true := by decide +kernel")
        rlines.append(f"  have hlen : hints_{ri}.length = {len(rpacked)} := by decide +kernel")
        rlines.append("  intro j hj")
        rlines.append(f"  exact checkR_sound clauseDB hints_{ri} {rstart} hc hprev j (by omega)")
        rlines.append("")
        rlines.append(f"end {namespace}")
        rlines.append("")
        rlines.append("end")
        write_if_changed(os.path.join(out_dir, f"{sname}.lean"), "\n".join(rlines) + "\n")
        build_order.append(f"{mod_prefix}.{sname}")

    # 6. NoNet.lean
    nlines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.GeomCert",
        f"public import {mod_prefix}.Clauses",
    ]
    for sname, _, _ in orig_shards:
        nlines.append(f"public import {mod_prefix}.{sname}")
    for ri in range(len(replay_shards)):
        nlines.append(f"public import {mod_prefix}.Replay{ri}")
    nlines.extend([
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge",
        "",
        "theorem hCap_noNet :",
        f"    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets {frame_expr} s) := by",
        f"  apply asymptotic_cap_hasNoNet_of_chunked_lrat capAC {frame_expr}",
        "    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)",
        "  · intro par hrim hnoA hnoB j hj",
        f"    have hnOrig : nOrig = {n_orig} := rfl",
        "    have hsc_pos : 0 < capEdgeScale := by decide",
        f"    have hchunk := checkOrigRange_sound (A := {A}) (B := {B}) (hA := by decide) (hB := by decide)",
        "      (C := capC) (PR := capPR) (ZR := capZR)",
        "      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)",
        "      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB",
        "      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB",
    ])
    # Dispatch j < nOrig across orig_shards
    for oi, (_, start, count) in enumerate(orig_shards):
        end = start + count
        if oi + 1 < len(orig_shards):
            nlines.append(f"    by_cases h{oi} : j < {end}")
            nlines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) h{oi}")
        else:
            nlines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) (by omega)")
    nlines.append("  · intro ν h0")
    for ri in range(len(replay_shards)):
        prev = "h0" if ri == 0 else f"hr{ri - 1}"
        nlines.append(f"    have hr{ri} := hReplay_{ri} ν {prev}")
    nlines.append(f"    exact hr{len(replay_shards) - 1}")
    nlines.append("  · exact hEmptyClause")
    nlines.extend(["", f"end {namespace}", "", "end"])
    write_if_changed(os.path.join(out_dir, "NoNet.lean"), "\n".join(nlines) + "\n")
    build_order.append(f"{mod_prefix}.NoNet")

    print(
        f"  [gen] {mod_prefix}: V={n}, F={n_faces}, nRim={n_rim}, fans={n_fans}, "
        f"orig={n_orig} ({len(orig_shards)} shards), deriv={n_total - n_orig} ({len(replay_shards)} shards), "
        f"edgeScale={edge_scale}"
    )
    return build_order
