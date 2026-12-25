"""Compress the 2,116v / 4,228f (151.8474 deg) RegTet SNSF-Q86 LRAT DAG!

Replaces the 18 monolithic L2_bridges (7,966,397 hints) and 84 L1_clusters (3,612 hints)
with hierarchical bottom-up unified (U, fb) wing DAGs (bay -> bay+top -> intervals ->
prefixes/suffixes -> P16 -> hub lattice -> PURE / COMP / PLUS), reusing the verified
L3_sector_{3,4,5} (1,144,558 hints) and L4_global (3,119 hints) subproofs.

Runs all 6 wings in parallel, prunes strictly to reachable nodes from L4_global,
verifies every subproof with lrat_core.verify_packed_lrat, and writes:
  lean/scripts/out/tet2116_151deg_compressed_dag_lrat.json
"""

from __future__ import annotations

import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

sys.set_int_max_str_digits(0)
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)
import lrat_core as lc
import z3

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
GEOM_JSON = os.path.join(
    ROOT, "examples", "champions",
    "polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json",
)
OLD_LRAT_JSON = os.path.join(SCRIPT_DIR, "out", "tet2116_151deg_lrat.json")
OUT_JSON = os.path.join(SCRIPT_DIR, "out", "tet2116_151deg_compressed_dag_lrat.json")

WINGS = [
    # (widx, wname, base, s_rim, c_dom, r1_sep)
    (0, "W0", 11,  9,   3, 6),
    (1, "W1", 97,  10,  3, 6),
    (2, "W2", 185, 183, 4, 7),
    (3, "W3", 271, 184, 4, 7),
    (4, "W4", 359, 357, 5, 8),
    (5, "W5", 445, 358, 5, 8),
]


def load_cap_weights():
    dg = json.loads(open(GEOM_JSON, "r", encoding="utf-8").read())
    tet_v = [tuple(Fraction(c) for c in pt) for pt in dg["tet_vertices_exact"]]
    tf0 = dg["tet_faces"][0]
    va_, vb_, vc_ = tf0["rim_indices"]
    n0 = tuple(Fraction(c) for c in tf0["outward_normal"])
    bary = [tuple(Fraction(c) for c in bc) for bc in dg["cap_template_barycentric_exact"]]
    Z_cap = [Fraction(z) for z in dg["cap_template_Z_exact"]]
    F_cap = [tuple(int(i) for i in f) for f in dg["cap_template_faces"]]
    n_cap = len(bary)

    def add3(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
    def sub3(a, b): return (a[0] - b[0], a[1] - b[1], a[2] - b[2])
    def scale3(s, a): return (s * a[0], s * a[1], s * a[2])
    def dot3(a, b): return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]
    def cross3(a, b):
        return (
            a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0],
        )

    P3 = [
        add3(add3(scale3(l0, tet_v[va_]), scale3(l1, tet_v[vb_])), scale3(l2, tet_v[vc_]))
        for l0, l1, l2 in bary
    ]
    edge_left = {}
    for fi, (a, b, c) in enumerate(F_cap):
        for u, v in ((a, b), (b, c), (c, a)):
            edge_left[(u, v)] = fi
    grads = []
    for a, b, c in F_cap:
        d1, d2 = sub3(P3[b], P3[a]), sub3(P3[c], P3[a])
        h1, h2 = Z_cap[b] - Z_cap[a], Z_cap[c] - Z_cap[a]
        D = dot3(n0, cross3(d1, d2))
        num = cross3(sub3(scale3(h1, d2), scale3(h2, d1)), n0)
        grads.append((num[0] / D, num[1] / D, num[2] / D))
    kappas = [Fraction(0)] * n_cap
    for z in range(3, n_cap):
        sk = Fraction(0)
        for fi, (a, b, c) in enumerate(F_cap):
            if z in (a, b, c):
                succ = b if z == a else (c if z == b else a)
                sk += dot3(n0, cross3(grads[edge_left[(succ, z)]], grads[fi]))
        kappas[z] = sk
    adj_sets = [set() for _ in range(n_cap)]
    for a, b, c in F_cap:
        adj_sets[a].update([b, c])
        adj_sets[b].update([a, c])
        adj_sets[c].update([a, b])
    adj = [sorted(s) for s in adj_sets]

    Lp0 = math.lcm(*(c.denominator for pt in P3 for c in pt))
    P0i = [(int(pt[0] * Lp0), int(pt[1] * Lp0), int(pt[2] * Lp0)) for pt in P3]
    min_k_bits = min(k.numerator.bit_length() - k.denominator.bit_length() for k in kappas[3:])
    B_shift = max(128, -min_k_bits + 128)
    K_lo = [0] * 3 + [(kappas[z].numerator << B_shift) // kappas[z].denominator for z in range(3, n_cap)]
    K_hi = [0] * 3 + [kl + 1 for kl in K_lo[3:]]
    # W_pos[(x,y)][z] is a conservative LOWER BOUND on kappa(z) * <(P(z) - P(x)), (P(y) - P(x))>
    # (matching RatCert.lean's POSITIVE Mode A overlap sign: sum_{z in subtree(x)} W_pos > 0!)
    W_pos = {}
    for x in range(3, n_cap):
        px_ = P0i[x]
        diffs = [(P0i[z][0] - px_[0], P0i[z][1] - px_[1], P0i[z][2] - px_[2]) for z in range(n_cap)]
        for y in adj[x]:
            dyx = (P0i[y][0] - px_[0], P0i[y][1] - px_[1], P0i[y][2] - px_[2])
            row = [0] * n_cap
            for z in range(3, n_cap):
                if z == x:
                    continue
                dt = dyx[0] * diffs[z][0] + dyx[1] * diffs[z][1] + dyx[2] * diffs[z][2]
                # Lower bound on kappa(z) * dt: use K_lo if dt >= 0, K_hi if dt < 0!
                row[z] = (K_lo[z] if dt >= 0 else K_hi[z]) * dt
            W_pos[(x, y)] = row
    return n_cap, adj, W_pos


def lemma_edges(adj: list[list[int]], U: set[int], fb: set[tuple[int, int]]) -> list[tuple[int, int]]:
    """Canonical sorted list of directed edges (u, w) in the subgraph lemma clause:
      \\/_{(u,w) in fb} P(u,w) \\/ \\/_{u in U, b not in U, b >= 3, b in adj[u]} P(b,u)
    """
    edges = set(fb)
    for u in U:
        for b in adj[u]:
            if b not in U and b >= 3:
                edges.add((b, u))
    return sorted(edges)


def solve_subgraph_node(
    name: str,
    U: set[int],
    fb: set[tuple[int, int]],
    child_lemmas: list[tuple[str, set[int], set[tuple[int, int]]]],
    adj: list[list[int]],
    W_pos: dict[tuple[int, int], list[int]],
    max_passes: int = 4,
    try_configs: bool = True,
    verbose: bool = False,
) -> dict:
    """Prove subgraph lemma (U, fb) UNSAT via Z3 CEGAR + CaDiCaL multipass pure-RUP LRAT.

    Variable conventions match Durer.AsymptoticCapBridge.RatCert / HierLrat:
      - ('P', z, w) for z in U, w in adj[z], (z, w) not in fb
      - ('D', z, x) for z in U, x in U, z != x   (meaning z in subtree(x), i.e. x is ancestor of z!)
    """
    U_l = sorted(U)
    U_set = set(U_l)
    fb_set = set(fb)

    # 1. Build CNFBuilder and mirrored Z3 CEGAR solver
    cnf = lc.CNFBuilder()
    ctx = z3.Context()
    solver = z3.SimpleSolver(ctx=ctx)
    solver.set("timeout", 60000)

    p_var = {}
    p_z3 = {}
    for z in U_l:
        nbrs = [w for w in adj[z] if (z, w) not in fb_set]
        assert nbrs, f"{name}: vertex {z} has no allowed neighbors!"
        dimacs_lits = []
        z3_lits = []
        for w in nbrs:
            v = cnf.var(("P", z, w))
            p_var[(z, w)] = v
            zv = z3.Bool(f"P_{z}_{w}", ctx=ctx)
            p_z3[(z, w)] = zv
            dimacs_lits.append(v)
            z3_lits.append(zv)
        cnf.add_clause(dimacs_lits, kind="struct_P_alo", meta=[z])
        solver.add(z3.Or(z3_lits))
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                cnf.add_clause(
                    [-p_var[(z, nbrs[i])], -p_var[(z, nbrs[j])]],
                    kind="struct_P_amo",
                    meta=[z, nbrs[i], nbrs[j]],
                )
                solver.add(z3.Or(z3.Not(z3_lits[i]), z3.Not(z3_lits[j])))

    # D(z, x) means z is in subtree(x) (x is ancestor of z), z != x, z, x in U
    d_var = {}
    d_z3 = {}
    for z in U_l:
        for x in U_l:
            if z != x:
                d_var[(z, x)] = cnf.var(("D", z, x))
                d_z3[(z, x)] = z3.Bool(f"D_{z}_{x}", ctx=ctx)

    for z in U_l:
        for x in U_l:
            if z < x:
                cnf.add_clause([-d_var[(z, x)], -d_var[(x, z)]], kind="struct_D_asym2", meta=[z, x])
                solver.add(z3.Or(z3.Not(d_z3[(z, x)]), z3.Not(d_z3[(x, z)])))
            if z != x:
                for w in adj[z]:
                    if (z, w) not in p_var:
                        continue
                    vp = p_var[(z, w)]
                    zp = z3.Not(p_z3[(z, w)])
                    if w not in U_set:
                        # struct_D_ext: -P(z, w) \/ -D(z, x)
                        cnf.add_clause([-vp, -d_var[(z, x)]], kind="struct_D_ext", meta=[z, w, x])
                        solver.add(z3.Or(zp, z3.Not(d_z3[(z, x)])))
                    elif w == x:
                        # struct_D_child: -P(z, x) \/ +D(z, x)
                        cnf.add_clause([-vp, d_var[(z, x)]], kind="struct_D_child", meta=[z, x])
                        solver.add(z3.Or(zp, d_z3[(z, x)]))
                    else:
                        # struct_D_dn: -P(z, w) \/ -D(w, x) \/ +D(z, x)
                        cnf.add_clause([-vp, -d_var[(w, x)], d_var[(z, x)]], kind="struct_D_dn", meta=[z, w, x])
                        solver.add(z3.Or(zp, z3.Not(d_z3[(w, x)]), d_z3[(z, x)]))
                        # struct_D_up: -P(z, w) \/ +D(w, x) \/ -D(z, x)
                        cnf.add_clause([-vp, d_var[(w, x)], -d_var[(z, x)]], kind="struct_D_up", meta=[z, w, x])
                        solver.add(z3.Or(zp, d_z3[(w, x)], z3.Not(d_z3[(z, x)])))

    # Inject child subgraph lemmas (each child has U_c <= U!)
    seen_lem_clauses = set()
    for cname, Uc, fbc in child_lemmas:
        if not Uc.issubset(U_set):
            continue
        edges = lemma_edges(adj, Uc, fbc)
        dlits = []
        zlits = []
        trivially_true = False
        for u, w in edges:
            if u not in U_set:
                # External entry into Uc from outside U -> FALSE under no external entry into U!
                continue
            if (u, w) in fb_set:
                # Forbidden exit in parent U -> FALSE!
                continue
            if (u, w) in p_var:
                dlits.append(p_var[(u, w)])
                zlits.append(p_z3[(u, w)])
            else:
                trivially_true = True
                break
        if trivially_true:
            continue
        key = tuple(sorted(set(dlits)))
        if key in seen_lem_clauses:
            continue
        seen_lem_clauses.add(key)
        assert dlits, f"{name}: child lemma {cname} projected to empty clause!"
        cnf.add_clause(list(key), kind="lemma_sub", meta={"child": cname})
        solver.add(z3.Or(zlits))

    # Pre-seed short Mode A edge overlap clauses (|outs| <= 4) on U!
    # Condition: sum_{z in ins} W_pos[z] + sum_{z in U \ {x} \ ins \ outs} min(0, W_pos[z]) > 0
    for x in U_l:
        for y in adj[x]:
            if (x, y) not in p_var:
                continue
            row = W_pos[(x, y)]
            neg_l = sorted([u for u in U_l if u != x and row[u] < 0], key=lambda u: row[u])
            sum_neg = sum(row[u] for u in neg_l)
            # Single-z in ins: row[z] > 0
            for z in U_l:
                if z == x or row[z] <= 0:
                    continue
                rem = sum_neg
                outs = []
                for u in neg_l:
                    if row[z] + rem > 0:
                        break
                    outs.append(u)
                    rem -= row[u]
                    if len(outs) > 4:
                        break
                if row[z] + rem > 0 and len(outs) <= 4:
                    cl = [-p_var[(x, y)], -d_var[(z, x)]] + [d_var[(u, x)] for u in outs]
                    cnf.add_clause(cl, kind="ovl_edge_sub", meta={"x": x, "y": y, "ins": [z], "outs": outs})
                    solver.add(z3.Or([z3.Not(p_z3[(x, y)]), z3.Not(d_z3[(z, x)])] + [d_z3[(u, x)] for u in outs]))

    # CEGAR loop in Z3 to collect needed Mode A edge overlap clauses on U
    t_cegar = time.time()
    for it in range(1, 500):
        rc = solver.check()
        if rc == z3.unsat:
            break
        if rc != z3.sat:
            raise RuntimeError(f"{name}: Z3 returned {rc} at iter {it}")
        m = solver.model()
        par = {}
        ch = {v: [] for v in U_l}
        for x in U_l:
            for y in adj[x]:
                if (x, y) in p_z3 and z3.is_true(m.evaluate(p_z3[(x, y)], model_completion=True)):
                    par[x] = y
                    if y in U_set:
                        ch[y].append(x)
                    break
        sub = {}
        def get_sub(v):
            if v in sub:
                return sub[v]
            st = {v}
            for c in ch[v]:
                st |= get_sub(c)
            sub[v] = st
            return st
        for x in U_l:
            get_sub(x)

        added = 0
        for x in U_l:
            y = par[x]
            row = W_pos[(x, y)]
            sx = sub[x]
            sc = sum(row[z] for z in sx if z != x)
            if sc > 0:
                # Shrink ins (positive terms in sx) and outs (negative terms outside sx) greedily!
                pos_in = sorted([z for z in sx if z != x and row[z] > 0], key=lambda z: -row[z])
                neg_out = sorted([u for u in U_l if u != x and u not in sx and row[u] < 0], key=lambda u: row[u])
                # Minimal subset of pos_in + minimal subset of neg_out with minSetScore > 0
                base_neg_all = sum(row[u] for u in U_l if u != x and row[u] < 0)
                # Start with all pos_in and all neg_out, then drop unnecessary ones
                ins = list(pos_in)
                outs = list(neg_out)
                # Compute current score = sum(row[z] for z in ins) + sum(row[u] for u in U\{x}\ins\outs if row[u] < 0)
                cur_neg = base_neg_all - sum(row[u] for u in outs)
                cur_pos = sum(row[z] for z in ins)
                assert cur_pos + cur_neg > 0
                # Drop smallest ins if possible
                ins_kept = []
                for z in reversed(ins):
                    if cur_pos - row[z] + cur_neg > 0:
                        cur_pos -= row[z]
                    else:
                        ins_kept.append(z)
                ins = list(reversed(ins_kept))
                # Drop smallest-magnitude outs if possible
                outs_kept = []
                for u in reversed(outs):
                    if cur_pos + cur_neg + row[u] > 0:
                        cur_neg += row[u]
                    else:
                        outs_kept.append(u)
                outs = list(reversed(outs_kept))
                cl = [-p_var[(x, y)]] + [-d_var[(z, x)] for z in ins] + [d_var[(u, x)] for u in outs]
                cnf.add_clause(cl, kind="ovl_edge_sub", meta={"x": x, "y": y, "ins": ins, "outs": outs})
                solver.add(z3.Or(
                    [z3.Not(p_z3[(x, y)])]
                    + [z3.Not(d_z3[(z, x)]) for z in ins]
                    + [d_z3[(u, x)] for u in outs]
                ))
                added += 1
        if added == 0:
            raise RuntimeError(f"{name}: SAT model found with NO Mode A overlap violation!")
    else:
        raise RuntimeError(f"{name}: CEGAR did not converge in 500 iters!")

    # 2. Multipass pure-RUP LRAT trimming in CaDiCaL
    pr = lc.multipass_trim_cnf(
        cnf,
        max_passes=max_passes,
        try_configs=try_configs,
        timeout_s=180,
        label=name,
        verbose=verbose,
    )
    assert not pr["has_rat"], f"{name}: RAT step found!"
    assert pr["lrat_sim_ok"], f"{name}: LRAT simulation failed!"
    assert pr["num_vars"] <= lc.MAX_VARS
    assert pr["total_clauses"] < lc.MAX_CLAUSE_ID

    # Extract direct child dependencies actually used in trimmed proof
    deps = sorted({
        m["child"]
        for k, m in zip(pr["orig_kinds"], pr["orig_meta"])
        if k == "lemma_sub"
    })
    return {
        "name": name,
        "node_type": "subgraph",
        "U": U_l,
        "fb": [list(e) for e in sorted(fb_set)],
        "lemma_edges": [list(e) for e in lemma_edges(adj, U_set, fb_set)],
        "deps": deps,
        "proof": pr,
        "cegar_s": round(time.time() - t_cegar, 2),
    }


def compress_one_wing(args):
    widx, wname, base, s_rim, c_dom, r1_sep = args
    t0 = time.time()
    n_cap, adj, W_pos = load_cap_weights()

    hub1, hub2 = base, base + 1
    tops = [base + 2 + k for k in range(17)]
    spines = [base + 19 + k for k in range(16)]
    spine_set = set(spines)
    bays = [set(range(base + 35 + 3 * k, base + 38 + 3 * k)) for k in range(17)]
    P16 = set(range(base + 2, base + 86))

    nodes: dict[str, dict] = {}
    pool: list[tuple[str, set[int], set[tuple[int, int]]]] = []

    def add_node(short: str, U: set[int], fb: set[tuple[int, int]], extra_pool=None, passes=4, configs=True):
        full = f"{wname}_{short}"
        use_pool = pool if extra_pool is None else extra_pool
        nd = solve_subgraph_node(full, U, fb, use_pool, adj, W_pos, max_passes=passes, try_configs=configs)
        nodes[full] = nd
        pool.append((full, set(U), set(fb)))
        return nd

    def fb_spines_c(U: set[int]) -> set[tuple[int, int]]:
        forb_targets = spine_set | {c_dom}
        return {(u, w) for u in U for w in adj[u] if w not in U and w in forb_targets}

    def fb_c(U: set[int]) -> set[tuple[int, int]]:
        return {(u, c_dom) for u in U if c_dom in adj[u]}

    # Tier 0: 17 single bays (matches L1_cluster for k not in {7,8,9}!)
    for k in range(17):
        U = bays[k]
        fb = {(u, w) for u in U for w in adj[u] if w not in U and w != tops[k]}
        add_node(f"bay_{k}", U, fb, extra_pool=[], passes=2, configs=False)

    # Tier 1: 17 bay+top
    for k in range(17):
        U = bays[k] | {tops[k]}
        add_node(f"bt_{k}", U, fb_spines_c(U), passes=2, configs=False)

    # Tier 2: contiguous intervals len 2 and 3
    for L in (2, 3):
        for k in range(18 - L):
            U = set()
            for j in range(k, k + L):
                U |= bays[j] | {tops[j]}
            for j in range(k, k + L - 1):
                U.add(spines[j])
            add_node(f"I{k}_L{L}", U, fb_spines_c(U), passes=2, configs=False)

    # Tier 3: Prefixes P_3..P_7 and Suffixes Q_13..Q_9
    for k in range(3, 8):
        U = set()
        for j in range(k + 1):
            U |= bays[j] | {tops[j]}
        for j in range(k):
            U.add(spines[j])
        add_node(f"P_{k}", U, fb_spines_c(U), passes=3, configs=False)

    for k in range(13, 8, -1):
        U = set()
        for j in range(k, 17):
            U |= bays[j] | {tops[j]}
        for j in range(k, 16):
            U.add(spines[j])
        add_node(f"Q_{k}", U, fb_spines_c(U), passes=3, configs=False)

    # Tier 4: Full arch P16 (84 verts, fb = c_dom)
    nd_p16 = add_node("P16", P16, fb_c(P16), passes=4, configs=True)

    # Tier 5: 1-hub extensions
    add_node("P16_h1", P16 | {hub1}, fb_c(P16 | {hub1}), passes=4, configs=True)
    add_node("P16_h2", P16 | {hub2}, fb_c(P16 | {hub2}), passes=4, configs=True)
    add_node("P16_s",  P16 | {s_rim}, fb_c(P16 | {s_rim}), passes=4, configs=True)
    add_node("P16_r1", P16 | {r1_sep}, fb_c(P16 | {r1_sep}), passes=4, configs=True)

    # Tier 6: PURE (86v) and COMP (87v)
    nd_pure = add_node("PURE", P16 | {hub1, hub2}, fb_c(P16 | {hub1, hub2}), passes=4, configs=True)
    nd_comp = add_node("COMP", P16 | {hub1, hub2, s_rim}, fb_c(P16 | {hub1, hub2, s_rim}), passes=4, configs=True)

    # Tier 7: Compare Direct PLUS vs Stepped PLUS (via r1_h1 + r1_PURE)
    U_plus = P16 | {hub1, hub2, s_rim, r1_sep}
    nd_plus_direct = solve_subgraph_node(
        f"{wname}_PLUS", U_plus, fb_c(U_plus), pool, adj, W_pos, max_passes=4, try_configs=True
    )

    # Also try stepped via r1_h1 + r1_PURE
    pool_step = list(pool)
    nd_r1_h1 = solve_subgraph_node(
        f"{wname}_r1_h1", P16 | {r1_sep, hub1}, fb_c(P16 | {r1_sep, hub1}),
        pool_step, adj, W_pos, max_passes=4, try_configs=True
    )
    pool_step.append((f"{wname}_r1_h1", P16 | {r1_sep, hub1}, fb_c(P16 | {r1_sep, hub1})))
    nd_r1_pure = solve_subgraph_node(
        f"{wname}_r1_PURE", P16 | {r1_sep, hub1, hub2}, fb_c(P16 | {r1_sep, hub1, hub2}),
        pool_step, adj, W_pos, max_passes=4, try_configs=True
    )
    pool_step.append((f"{wname}_r1_PURE", P16 | {r1_sep, hub1, hub2}, fb_c(P16 | {r1_sep, hub1, hub2})))
    nd_plus_stepped = solve_subgraph_node(
        f"{wname}_PLUS", U_plus, fb_c(U_plus), pool_step, adj, W_pos, max_passes=4, try_configs=True
    )

    cost_direct = nd_plus_direct["proof"]["total_hints"]
    cost_stepped = (
        nd_plus_stepped["proof"]["total_hints"]
        + (nd_r1_pure["proof"]["total_hints"] if f"{wname}_r1_PURE" in nd_plus_stepped["deps"] else 0)
        + (nd_r1_h1["proof"]["total_hints"] if f"{wname}_r1_h1" in nd_plus_stepped["deps"] or (f"{wname}_r1_PURE" in nd_plus_stepped["deps"] and f"{wname}_r1_h1" in nd_r1_pure["deps"]) else 0)
    )
    if cost_direct <= cost_stepped:
        nodes[f"{wname}_PLUS"] = nd_plus_direct
        chosen = f"DIRECT ({cost_direct} <= {cost_stepped})"
    else:
        nodes[f"{wname}_r1_h1"] = nd_r1_h1
        nodes[f"{wname}_r1_PURE"] = nd_r1_pure
        nodes[f"{wname}_PLUS"] = nd_plus_stepped
        chosen = f"STEPPED ({cost_stepped} < {cost_direct})"

    # Compute reachable hints within this wing for PURE + COMP + PLUS
    reach = set()
    stack = [f"{wname}_PURE", f"{wname}_COMP", f"{wname}_PLUS"]
    while stack:
        cur = stack.pop()
        if cur in reach:
            continue
        reach.add(cur)
        for dp in nodes[cur]["deps"]:
            stack.append(dp)
    tot_h = sum(nodes[k]["proof"]["total_hints"] for k in reach)
    print(
        f"[{wname}] done in {time.time()-t0:.1f}s: P16={nd_p16['proof']['total_hints']}, "
        f"PURE={nd_pure['proof']['total_hints']}, COMP={nd_comp['proof']['total_hints']}, "
        f"PLUS={chosen} | wing reachable={tot_h} hints ({len(reach)} nodes)",
        flush=True,
    )
    return wname, nodes


def main():
    t_all = time.time()
    n_cap, adj, W_pos = load_cap_weights()
    old = json.loads(open(OLD_LRAT_JSON, "r", encoding="utf-8").read())

    print("Compressing all 6 wings in parallel (6 workers)...", flush=True)
    all_nodes: dict[str, dict] = {}
    with ProcessPoolExecutor(max_workers=6) as ex:
        for wname, wnodes in ex.map(compress_one_wing, WINGS):
            all_nodes.update(wnodes)

    # Index wing nodes by canonical lemma_edges set so L3_sectors and L4_global link automatically!
    edges_to_node: dict[tuple[tuple[int, int], ...], str] = {}
    for k, nd in all_nodes.items():
        ek = tuple(tuple(e) for e in nd["lemma_edges"])
        edges_to_node[ek] = k

    # Attach L3_sector_3, L3_sector_4, L3_sector_5 and L4_global from old LRAT JSON,
    # mapping every lemma_bridge and lemma_cluster clause to its exact compressed wing node!
    sector_specs = [
        ("L3_sector_3", 3, 6, {3, 6, 9, 10} | set(range(11, 183))),
        ("L3_sector_4", 4, 7, {4, 7, 183, 184} | set(range(185, 357))),
        ("L3_sector_5", 5, 8, {5, 8, 357, 358} | set(range(359, 531))),
    ]
    for sname, c_dom, r1_sep, U_sec in sector_specs:
        pr = old["subproofs"][sname]["proof"]
        vt = pr["var_table"]
        deps = set()
        new_kinds = []
        new_meta = []
        for cl, knd, meta in zip(pr["orig_clauses_lrat"], pr["orig_kinds"], pr["orig_meta"]):
            if knd in ("lemma_bridge", "lemma_cluster"):
                # Decode all positive P(u, w) literals
                cedges = []
                for lit in cl:
                    assert lit % 2 == 0, f"{sname}: negative lit in {knd}!"
                    ent = vt[lit // 2 - 1]
                    assert ent[0] == "P", f"{sname}: non-P var in {knd}!"
                    cedges.append((int(ent[1]), int(ent[2])))
                ek = tuple(sorted(set(cedges)))
                assert ek in edges_to_node, f"{sname}: unmatched {knd} meta={meta} edges[:4]={ek[:4]}"
                child_name = edges_to_node[ek]
                deps.add(child_name)
                new_kinds.append("lemma_sub")
                new_meta.append({"child": child_name, "orig_kind": knd})
            else:
                new_kinds.append(knd)
                new_meta.append(meta)
        pr_copy = dict(pr)
        pr_copy["orig_kinds"] = new_kinds
        pr_copy["orig_meta"] = new_meta
        fb_sec = sorted([(c_dom, w) for w in adj[c_dom] if w not in U_sec])
        all_nodes[sname] = {
            "name": sname,
            "node_type": "sector",
            "c_dom": c_dom,
            "r1_sep": r1_sep,
            "U": sorted(U_sec),
            "fb": [list(e) for e in fb_sec],
            "lemma_edges": [list(e) for e in lemma_edges(adj, U_sec, set(fb_sec))],
            "deps": sorted(deps),
            "proof": pr_copy,
        }

    # L4_global
    pr_g = old["subproofs"]["L4_global"]["proof"]
    vt_g = pr_g["var_table"]
    g_deps = set()
    g_kinds = []
    g_meta = []
    for cl, knd, meta in zip(pr_g["orig_clauses_lrat"], pr_g["orig_kinds"], pr_g["orig_meta"]):
        if knd == "lemma_bridge":
            cedges = []
            for lit in cl:
                assert lit % 2 == 0
                ent = vt_g[lit // 2 - 1]
                assert ent[0] == "P"
                cedges.append((int(ent[1]), int(ent[2])))
            ek = tuple(sorted(set(cedges)))
            assert ek in edges_to_node, f"L4_global: unmatched lemma_bridge meta={meta}"
            child_name = edges_to_node[ek]
            g_deps.add(child_name)
            g_kinds.append("lemma_sub")
            g_meta.append({"child": child_name, "orig_kind": knd})
        elif knd == "lemma_sector":
            c_dom = int(meta["c_dom"])
            sname = f"L3_sector_{c_dom}"
            g_deps.add(sname)
            g_kinds.append("lemma_sector")
            g_meta.append({"child": sname, "c_dom": c_dom, "u": int(meta["u"])})
        else:
            g_kinds.append(knd)
            g_meta.append(meta)
    pr_g_copy = dict(pr_g)
    pr_g_copy["orig_kinds"] = g_kinds
    pr_g_copy["orig_meta"] = g_meta
    all_nodes["L4_global"] = {
        "name": "L4_global",
        "node_type": "global",
        "U": list(range(3, n_cap)),
        "fb": [],
        "lemma_edges": [],
        "deps": sorted(g_deps),
        "proof": pr_g_copy,
    }

    # Prune strictly to reachable DAG from L4_global in topological order!
    visited = set()
    topo_order = []
    def dfs(u: str):
        if u in visited:
            return
        visited.add(u)
        for dp in all_nodes[u]["deps"]:
            dfs(dp)
        topo_order.append(u)
    dfs("L4_global")

    pruned_nodes = {k: all_nodes[k] for k in topo_order}
    total_hints = sum(pruned_nodes[k]["proof"]["total_hints"] for k in topo_order)
    wing_hints = sum(pruned_nodes[k]["proof"]["total_hints"] for k in topo_order if pruned_nodes[k]["node_type"] == "subgraph")
    sec_hints = sum(pruned_nodes[k]["proof"]["total_hints"] for k in topo_order if pruned_nodes[k]["node_type"] == "sector")
    glob_hints = pruned_nodes["L4_global"]["proof"]["total_hints"]

    # Independent verification of EVERY reachable subproof!
    print(f"\nVerifying all {len(topo_order)} reachable subproofs...", flush=True)
    for k in topo_order:
        pr = pruned_nodes[k]["proof"]
        assert not pr["has_rat"], f"{k}: has_rat!"
        assert pr["lrat_sim_ok"], f"{k}: lrat_sim_ok is False!"
        assert pr["num_vars"] <= lc.MAX_VARS, f"{k}: num_vars={pr['num_vars']}"
        assert pr["total_clauses"] < lc.MAX_CLAUSE_ID, f"{k}: total_clauses={pr['total_clauses']}"
        # Re-run independent packed LRAT simulator
        vres = lc.verify_packed_lrat(
            pr["orig_clauses_lrat"],
            pr["derived_clauses_lrat"],
            pr["derived_hints_0based"],
            has_rat=pr["has_rat"],
        )
        assert vres.get("lrat_sim_ok", vres.get("ok", False)), f"{k}: verify_packed_lrat failed: {vres}"

    out_obj = {
        "flagship": "tet2116_151deg_compressed_dag",
        "source_geom": GEOM_JSON,
        "source_old_lrat": OLD_LRAT_JSON,
        "V_poly": 2116,
        "F_poly": 4228,
        "cap_V": n_cap,
        "cap_F": 1057,
        "n_rim": 3,
        "mode": "A_only_hierarchical_dag",
        "summary": {
            "num_nodes": len(topo_order),
            "old_total_hints": 9117686,
            "new_total_hints": total_hints,
            "compression_ratio": round(9117686 / total_hints, 2),
            "wing_hints": wing_hints,
            "sector_hints": sec_hints,
            "global_hints": glob_hints,
            "est_lean_kernel_s": round(total_hints / 13300.0, 1),
            "build_time_s": round(time.time() - t_all, 1),
        },
        "topo_order": topo_order,
        "nodes": pruned_nodes,
    }
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(out_obj, f)

    print("\n=== COMPRESSION SUMMARY ===", flush=True)
    print(json.dumps(out_obj["summary"], indent=2), flush=True)
    print(f"Wrote {OUT_JSON} ({os.path.getsize(OUT_JSON) / 1e6:.1f} MB)", flush=True)


if __name__ == "__main__":
    main()
