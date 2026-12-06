#!/usr/bin/env python3
"""
FAST EXACT VERIFICATION OF THE RIM-SUBTENSION & CONVEX-CORE DICHOTOMY THEOREM:
  1. In a 3-rim equilateral triangle (regular tetrahedron base, rim subtension 120° > 90°):
     Test 120 arbitrary distorted convex pentagons + unequal K_i at k_margin = 0.0° across ALL valid collars & interiors!
     Also test 80 arbitrary distorted convex quads (k=4).
  2. In a 5-rim regular pentagon (rim subtension 72° < 90°):
     Verify 0-escape PENT5 with 100% PHYSICALLY INTERIOR wings (strictly inside collar triangle (R_i, R_{i+1}, h_i)!)
     and find exact max k_margin! Also test 4-rim square (90° boundary) and 5-rim HEX6!
"""
from __future__ import annotations
import itertools, math, random, time
import numpy as np


def cross2(a, b):
    return float(a[0] * b[1] - a[1] * b[0])


def ang_deg(u, v):
    lu = math.hypot(u[0], u[1])
    lv = math.hypot(v[0], v[1])
    if lu < 1e-12 or lv < 1e-12:
        return 180.0
    c = max(-1.0, min(1.0, (u[0] * v[0] + u[1] * v[1]) / (lu * lv)))
    return math.degrees(math.acos(c))


def is_convex_ccw(pts):
    k = len(pts)
    for i in range(k):
        a, b, c = pts[i], pts[(i + 1) % k], pts[(i + 2) % k]
        if cross2(b - a, c - b) <= 1e-6:
            return False
    return True


def point_strictly_inside_ccw_poly(pt, poly, margin=0.05):
    m = len(poly)
    for i in range(m):
        a, b = poly[i], poly[(i + 1) % m]
        edge = b - a
        L = math.hypot(edge[0], edge[1])
        if cross2(edge, pt - a) / L <= margin:
            return False
    return True


def all_pentagon_triangulations(hub_ids):
    """All 5 Catalan triangulations of a 5-cycle (each adds 2 diagonals from hub_ids[i])."""
    out = []
    for i in range(5):
        out.append((f"fan_{i}", [(hub_ids[i], hub_ids[(i + 2) % 5]), (hub_ids[i], hub_ids[(i + 3) % 5])]))
    return out


def build_valid_collar_triangulations(rim_pts, hub_pts):
    """Enumerate valid planar triangulations of the annulus between CCW rim_pts and CCW hub_pts."""
    R = len(rim_pts)
    K = len(hub_pts)
    P = np.vstack([rim_pts, hub_pts])

    def seg_cross(p1, p2, p3, p4):
        d1 = cross2(p2 - p1, p3 - p1)
        d2 = cross2(p2 - p1, p4 - p1)
        d3 = cross2(p4 - p3, p1 - p3)
        d4 = cross2(p4 - p3, p2 - p3)
        return (d1 * d2 < -1e-9) and (d3 * d4 < -1e-9)

    def diag_visible(r_idx, h_idx):
        p_r = rim_pts[r_idx]
        p_h = hub_pts[h_idx]
        for i in range(K):
            a, b = hub_pts[i], hub_pts[(i + 1) % K]
            if i != h_idx and (i + 1) % K != h_idx:
                if seg_cross(p_r, p_h, a, b):
                    return False
        mid = 0.5 * (p_r + p_h)
        if all(cross2(hub_pts[(i + 1) % K] - hub_pts[i], mid - hub_pts[i]) > 1e-6 for i in range(K)):
            return False
        if not all(cross2(rim_pts[(i + 1) % R] - rim_pts[i], mid - rim_pts[i]) > 1e-6 for i in range(R)):
            return False
        return True

    vis = {(r, h): diag_visible(r, h) for r in range(R) for h in range(K)}
    collar_sets = set()
    collars = []

    for r0 in range(R):
        if not vis[(r0, 0)]:
            continue
        for r_positions in itertools.combinations(range(R + K), R):
            r_pos_set = set(r_positions)
            ri, hi = r0, 0
            tris = []
            edges = set()
            ok = True
            for step in range(R + K):
                r_id = ri % R
                h_id = R + (hi % K)
                if step in r_pos_set:
                    rn = (ri + 1) % R
                    if cross2(P[rn] - P[r_id], P[h_id] - P[r_id]) <= 1e-5 or not vis[(rn, hi % K)]:
                        ok = False
                        break
                    tris.append((r_id, rn, h_id))
                    edges.add((r_id, h_id))
                    edges.add((rn, h_id))
                    ri += 1
                else:
                    hn = (hi + 1) % K
                    if cross2(P[R + hn] - P[r_id], P[h_id] - P[r_id]) <= 1e-5 or not vis[(r_id, hn)]:
                        ok = False
                        break
                    tris.append((r_id, R + hn, h_id))
                    edges.add((r_id, h_id))
                    edges.add((r_id, R + hn))
                    hi += 1
            if ok:
                key = frozenset(edges)
                if key not in collar_sets:
                    collar_sets.add(key)
                    collars.append((sorted(edges), tris))
    return collars


def fast_check_pent5_3rim(rim_pts, hub_pts, k_margin=0.0, K_weights=None):
    """Fast exact check: returns (min_escapes, witness_info). Only checks C_5 boundary + interior chords."""
    R = len(rim_pts); K = len(hub_pts)
    P = np.vstack([rim_pts, hub_pts])
    if K_weights is None:
        K_weights = [1.0] * K
    hub_ids = list(range(R, R + K))
    collars = build_valid_collar_triangulations(rim_pts, hub_pts)
    if not collars:
        return None
    interiors = all_pentagon_triangulations(hub_ids) if K == 5 else [("d02", [(hub_ids[0], hub_ids[2])]), ("d13", [(hub_ids[1], hub_ids[3])])]

    # Precompute pairwise angles ang(P[v]-P[u], P[w]-P[u]) for speed
    half = math.radians(90.0 - k_margin)

    def maximal_killed(h, adj_h):
        rim_nbrs = [v for v in adj_h if v < R]
        if not rim_nbrs: return []
        events = []
        for v in adj_h:
            d = P[v] - P[h]
            phi = math.atan2(d[1], d[0])
            events.append((phi - half) % (2*math.pi))
            events.append((phi + half) % (2*math.pi))
        events = sorted(set(events))
        valid = {}
        for i in range(len(events)):
            a = events[i]; b = events[(i+1) % len(events)]
            if b <= a: b += 2*math.pi
            ang = 0.5*(a + b)
            w = np.array([math.cos(ang), math.sin(ang)])
            if not all(ang_deg(P[r]-P[h], w) < 90.0 - k_margin - 1e-9 for r in rim_nbrs):
                continue
            ks = frozenset(v for v in adj_h if ang_deg(P[v]-P[h], w) < 90.0 - k_margin - 1e-9)
            if ks not in valid: valid[ks] = math.degrees(ang) % 360.0
        items = list(valid.items())
        return [(ks, deg) for ks, deg in items if not any(ks < ks2 for ks2, _ in items)]

    # Fast test: check ONLY pure C_K cycle edges + rim edges FIRST!
    # Wait: adding interior diagonals ONLY ADDS MORE forests (strictly harder to get 0 escapes),
    # EXCEPT it also lets wings kill diagonals (which doesn't affect forests that don't use diagonals!).
    # Wait: ANY forest using ONLY C_K boundary edges + rim edges is a valid forest in EVERY interior triangulation!
    # And whether a wing w_h kills a boundary/rim neighbor does NOT depend on interior diagonals!
    # THAT'S HUGE: a NECESSARY condition for 0 escapes is 0 escapes on the C_K boundary + rim subgraph!
    best = None
    for ci, (c_edges, _) in enumerate(collars):
        adj = {v: set() for v in range(R + K)}
        for i in range(K):
            u, v = hub_ids[i], hub_ids[(i+1) % K]
            adj[u].add(v); adj[v].add(u)
        for u, v in c_edges:
            adj[u].add(v); adj[v].add(u)

        w_opts = []
        ok_w = True
        for h in hub_ids:
            opts = maximal_killed(h, adj[h])
            if not opts:
                ok_w = False; break
            w_opts.append(opts)
        if not ok_w:
            continue

        nbrs = [sorted(adj[h]) for h in hub_ids]
        forests = []
        for tup in itertools.product(*nbrs):
            par = {hub_ids[i]: tup[i] for i in range(K)}
            cyc_ok = True
            for h in hub_ids:
                cur = h
                for _ in range(K + 1):
                    if cur < R: break
                    cur = par[cur]
                else:
                    cyc_ok = False; break
            if not cyc_ok: continue
            sub = {h: {h} for h in hub_ids}
            for h in hub_ids:
                cur = par[h]
                while cur >= R:
                    sub[cur].add(h); cur = par[cur]
            killed_macro = False
            for u in hub_ids:
                others = sub[u] - {u}
                if not others: continue
                vec = sum(K_weights[z - R] * (P[z] - P[u]) for z in others)
                if math.hypot(vec[0], vec[1]) > 1e-12 and ang_deg(P[par[u]] - P[u], vec) < 90.0 - k_margin:
                    killed_macro = True; break
            if not killed_macro:
                leaves = [(u, par[u]) for u in hub_ids if len(sub[u]) == 1]
                forests.append((par, leaves))

        for combo in itertools.product(*w_opts):
            ksets = {hub_ids[i]: combo[i][0] for i in range(K)}
            esc = 0; first = None
            for par, leaves in forests:
                if not any(p in ksets[u] for u, p in leaves):
                    esc += 1
                    if first is None: first = par
                    if esc >= 3: break
            if esc == 0:
                return (0, ci, [round(c[1], 1) for c in combo], first)
            if best is None or esc < best[0]:
                best = (esc, ci, [round(c[1], 1) for c in combo], first)
    return best


def verify_5rim_physical_interior_wings():
    """Verify 5-rim PENT5 (and 5-rim HEX6) with STRICTLY INTERIOR wing rays inside collar triangle (R_i, R_{i+1}, h_i)!"""
    print("\n=== TEST B: 5-rim Pentagon (72° rim subtension < 90°) with STRICTLY INTERIOR Physical Wings ===")
    rim5 = np.array([[10.0 * math.cos(math.radians(72 * k)), 10.0 * math.sin(math.radians(72 * k))] for k in range(5)])
    for r in [0.5, 1.0, 1.5, 2.0, 2.5]:
        best_km = -1.0; best_info = None
        for rot in range(0, 72, 2):
            hub5 = np.array([[r * math.cos(math.radians(72 * k + rot)), r * math.sin(math.radians(72 * k + rot))] for k in range(5)])
            P = np.vstack([rim5, hub5])
            # C5-symmetric twisted collar: hub 5+k connects to rim (k+s)%5 and (k+s+1)%5
            for s in range(5):
                # Check collar triangle CCW orientation
                ok_t = True
                for k in range(5):
                    ra = (k + s) % 5; rb = (k + s + 1) % 5
                    h = 5 + k; hn = 5 + (k + 1) % 5
                    if cross2(P[rb]-P[ra], P[h]-P[ra]) <= 1e-4 or cross2(P[hn]-P[rb], P[h]-P[rb]) <= 1e-4:
                        ok_t = False; break
                if not ok_t: continue
                # For hub 5 (k=0), rim_nbrs are ra=s, rb=(s+1)%5, CCW hub nbr is 6, CW hub nbr is 9.
                ra = s; rb = (s + 1) % 5
                # Strictly interior wing ray w inside cone (5->ra, 5->rb): parameterized by t in (0.05, 0.95)
                v_a = (P[ra] - P[5]) / np.linalg.norm(P[ra] - P[5])
                v_b = (P[rb] - P[5]) / np.linalg.norm(P[rb] - P[5])
                # Check if ALL macro exits are killed for a given k_margin!
                # Specifically: w must kill ra, rb, AND either 6 (CCW) or 9 (CW)!
                # If w kills 6 (CCW), then leaves must go CW (6->5), so root 5 with child 6 exiting to ra or rb
                # must be killed by 6: max(ang(5->ra, 5->6), ang(5->rb, 5->6)) < 90 - km!
                for t in np.linspace(0.05, 0.95, 19):
                    w = (1 - t) * v_a + t * v_b
                    w /= np.linalg.norm(w)
                    # Try killing CCW (6) vs CW (9)
                    for nb_kill in (6, 9):
                        km_w = 90.0 - max(ang_deg(P[ra]-P[5], w), ang_deg(P[rb]-P[5], w), ang_deg(P[nb_kill]-P[5], w))
                        # And macro-kill of 2-hub root 5 when child is nb_kill!
                        km_root = 90.0 - max(ang_deg(P[ra]-P[5], P[nb_kill]-P[5]), ang_deg(P[rb]-P[5], P[nb_kill]-P[5]))
                        km_eff = min(km_w, km_root)
                        if km_eff > best_km:
                            # Confirm exhaustively over ALL 5-hub forests (including interior diagonals fan_0)!
                            adj = {v: set() for v in range(10)}
                            for k in range(5):
                                h = 5 + k; hn = 5 + (k + 1) % 5
                                adj[h].add(hn); adj[hn].add(h)
                                r1 = (k + s) % 5; r2 = (k + s + 1) % 5
                                adj[h].add(r1); adj[r1].add(h); adj[h].add(r2); adj[r2].add(h)
                            # Add fan_0 diagonals (5,7) and (5,8)
                            adj[5].update([7, 8]); adj[7].add(5); adj[8].add(5)
                            # Rotate w by C5
                            KSET = {}
                            for k in range(5):
                                ang_r = math.radians(72 * k)
                                Rk = np.array([[math.cos(ang_r), -math.sin(ang_r)], [math.sin(ang_r), math.cos(ang_r)]])
                                wk = Rk @ w
                                h = 5 + k
                                KSET[h] = {v for v in adj[h] if ang_deg(P[v]-P[h], wk) < 90.0 - km_eff + 1e-6}
                            # Exhaustive forest check!
                            nbrs = [sorted(adj[h]) for h in range(5, 10)]
                            esc = 0
                            for tup in itertools.product(*nbrs):
                                par = {5+i: tup[i] for i in range(5)}
                                cyc = False
                                for h in range(5, 10):
                                    cur = h
                                    for _ in range(6):
                                        if cur < 5: break
                                        cur = par[cur]
                                    else:
                                        cyc = True; break
                                if cyc: continue
                                sub = {h: {h} for h in range(5, 10)}
                                for h in range(5, 10):
                                    cur = par[h]
                                    while cur >= 5: sub[cur].add(h); cur = par[cur]
                                killed = False
                                for u in range(5, 10):
                                    if len(sub[u]) == 1:
                                        if par[u] in KSET[u]: killed = True; break
                                    else:
                                        vec = sum(P[z] - P[u] for z in sub[u] if z != u)
                                        if np.linalg.norm(vec) > 1e-12 and ang_deg(P[par[u]]-P[u], vec) < 90.0 - km_eff + 1e-6:
                                            killed = True; break
                                if not killed:
                                    esc += 1; break
                            if esc == 0:
                                best_km = km_eff
                                best_info = (r, rot, s, round(float(t), 2), nb_kill, round(km_eff, 2))
        print(f"  5-rim PENT5 r={r:.1f}: MAX strictly-interior-wing 0-escape k_margin = {best_km:.2f}°  info={best_info}")


def main():
    t0 = time.time()
    rim3 = np.array([[10.0 * math.cos(math.radians(120 * k)), 10.0 * math.sin(math.radians(120 * k))] for k in range(3)])
    rim4 = np.array([[10.0 * math.cos(math.radians(90 * k)), 10.0 * math.sin(math.radians(90 * k))] for k in range(4)])
    rng = random.Random(20261206)

    print("=== TEST A: 3-rim Equilateral Triangle (Regular Tet Base) — Necessary C_k Subgraph Gate (k_margin = 0.0°) ===")
    for K, n_trials in [(5, 150), (4, 100)]:
        tested = 0; zeros = 0; min_esc = 10**9; best_w = None
        while tested < n_trials:
            angs = sorted(rng.uniform(0, 2*math.pi) for _ in range(K))
            cx, cy = rng.uniform(-2.0, 2.0), rng.uniform(-2.0, 2.0)
            sx, sy = rng.uniform(0.25, 3.2), rng.uniform(0.25, 3.2)
            rot = rng.uniform(0, 2*math.pi); cr, sr = math.cos(rot), math.sin(rot)
            pts = []
            for a in angs:
                rr = rng.uniform(0.5, 1.8)
                x0, y0 = sx*rr*math.cos(a), sy*rr*math.sin(a)
                pts.append(np.array([cx + cr*x0 - sr*y0, cy + sr*x0 + cr*y0]))
            hubs = np.array(pts)
            if not is_convex_ccw(hubs): continue
            if not all(point_strictly_inside_ccw_poly(p, rim3, margin=0.2) for p in hubs): continue
            K_w = [10.0 ** rng.uniform(-1.5, 1.5) for _ in range(K)] if tested % 2 == 1 else [1.0] * K
            res = fast_check_pent5_3rim(rim3, hubs, k_margin=0.0, K_weights=K_w)
            if res is None: continue
            tested += 1
            if res[0] == 0:
                zeros += 1
                print(f"  *** ZERO-ESCAPE FOUND for K={K} in 3-rim!! *** {res}")
                break
            if res[0] < min_esc:
                min_esc = res[0]; best_w = (res, hubs, K_w)
        print(f"  [3-rim, convex {K}-gon, k_margin=0.0°]: tested={tested} (incl. distorted + unequal K_i) -> ZERO-ESCAPES = {zeros}, min_escapes = {min_esc}")
        if best_w and zeros == 0:
            print(f"    closest witness escape: {best_w[0][3]}")

    # Also test 4-rim square with PENT5 and QUAD4!
    print("\n=== TEST A2: 4-rim Square (90° rim subtension boundary) at k_margin = 5.0° & 0.0° ===")
    for km in [5.0, 0.0]:
        hub5 = np.array([[1.5 * math.cos(math.radians(72 * k + 18)), 1.5 * math.sin(math.radians(72 * k + 18))] for k in range(5)])
        r5 = fast_check_pent5_3rim(rim4, hub5, k_margin=km)
        hub4 = np.array([[1.5 * math.cos(math.radians(90 * k + 20)), 1.5 * math.sin(math.radians(90 * k + 20))] for k in range(4)])
        r4 = fast_check_pent5_3rim(rim4, hub4, k_margin=km)
        print(f"  4-rim km={km:4.1f}°: PENT5 min_esc={r5[0] if r5 else None}, QUAD4 min_esc={r4[0] if r4 else None}")

    verify_5rim_physical_interior_wings()
    print(f"\nDone in {time.time() - t0:.1f}s!")


if __name__ == "__main__":
    main()
