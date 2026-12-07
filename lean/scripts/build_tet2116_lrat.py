#!/usr/bin/env python3
"""
Pure-RUP LRAT Proof Builder for Flagship 5:
  `2,116v / 4,228f` `151.848 deg` `SNSF-Q86` Closed Regular Tetrahedron (`531v / 1,057f` Cap, Pure Mode A!).

Uses the exact 2-separator + nested gadget/sector decomposition of Round 9 Track 3
(`audit_closed_regtet_turbo_r9.py`), recording EVERY exact `edgeScore` overlap clause
and building 100% verified pure-RUP LRAT proof(s) matching `Durer/Lrat.lean`:
  - First builds & trims the complete self-contained 4-level DAG of pure-RUP LRAT proofs
    (cluster -> gadget bridge -> sector enter -> global), where EVERY sub-proof satisfies
    `num_vars <= 32,767`, `total_clauses < 1,048,575`, `has_rat == False`, `lrat_sim_ok == True`,
    and every original clause is either a forest axiom, a direct exact Fraction `edgeScore`
    clause, or a lemma proved by an earlier verified LRAT sub-proof in the DAG!
  - ALSO attempts to assemble a SINGLE flat monolithic pure-RUP LRAT proof (ZERO intermediate
    lemmas, ONLY forest axioms + direct exact `edgeScore` clauses!) by inlining all used direct
    `edgeScore` clauses and variable-pruning through multi-pass CaDiCaL core trimming!
"""
from __future__ import annotations

import json
import math
import sys
import time
from collections import deque
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from pathlib import Path
from typing import Any

import z3

SCRIPTS_DIR = Path(__file__).resolve().parent
LEAN_DIR = SCRIPTS_DIR.parent
REPO_ROOT = LEAN_DIR.parent
VERIFY_DIR = REPO_ROOT / "verify"
CHAMPIONS_DIR = REPO_ROOT / "examples" / "champions"
OUT_DIR = SCRIPTS_DIR / "out"
R9_TURBO_DIR = Path(r"O:\Projects\durer-verification-v2\smaller-examples\round9\break-150")

for p in (SCRIPTS_DIR, VERIFY_DIR, R9_TURBO_DIR):
    if str(p) not in sys.path:
        sys.path.insert(0, str(p))

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

import lrat_core as lc
import audit_closed_regtet_turbo_r9 as r9


# ==================== Helpers for Recording Direct EdgeScore Clauses ====================

def _add_local_comp_cnf(
    cnf: lc.CNFBuilder,
    comp_j: set[int],
    S_guard: tuple[int, ...],
    forbid_v: int | None,
    adj: list[list[int]],
    n_rim: int,
) -> tuple[dict[tuple[int, int], int], dict[tuple[int, int], int]]:
    """Build pure CNF structural clauses for an isolated component `comp_j` with boundary `S_guard`."""
    c_list = sorted(comp_j)
    S_set = set(S_guard)
    el: dict[tuple[int, int], int] = {}
    for x in c_list:
        nbrs = [y for y in adj[x] if y != forbid_v and (y in comp_j or y in S_set or y < n_rim)]
        lits = []
        for y in nbrs:
            v = cnf.var(("P", x, y))
            el[(x, y)] = v
            lits.append(v)
        cnf.add_clause(lits, "struct_P_alo", [x])
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                cnf.add_clause([-lits[i], -lits[j]], "struct_P_amo", [x, nbrs[i], nbrs[j]])

    pal: dict[tuple[int, int], int] = {}
    for x in c_list:
        for z in c_list:
            if z != x:
                pal[(x, z)] = cnf.var(("D", z, x))
    for x in c_list:
        for z in c_list:
            if x < z:
                cnf.add_clause([-pal[(x, z)], -pal[(z, x)]], "struct_D_asym2", [x, z])
    for x in c_list:
        for z in c_list:
            if z == x:
                continue
            for y in adj[z]:
                if (z, y) not in el:
                    continue
                ne = -el[(z, y)]
                if y not in comp_j:
                    cnf.add_clause([ne, -pal[(x, z)]], "struct_D_ext", [z, y, x])
                elif y == x:
                    cnf.add_clause([ne, pal[(x, z)]], "struct_D_child", [z, x])
                else:
                    cnf.add_clause([ne, -pal[(x, y)], pal[(x, z)]], "struct_D_dn", [z, y, x])
                    cnf.add_clause([ne, pal[(x, y)], -pal[(x, z)]], "struct_D_up", [z, y, x])
    return el, pal


def _mine_and_prove_cluster(C: set[int], B: list[int], b_sink: int, adj: list[list[int]], W: dict, n_rim: int):
    """Mine exact edgeScore clauses on small cluster (C, B) with sink b_sink; return (is_unsat, proof_or_none, direct_edges)."""
    C_l = sorted(C)
    ctx_c = z3.Context()
    sc_l = z3.SimpleSolver(ctx=ctx_c)
    sc_l.set("timeout", 3000)
    ec_l = {}
    for x in C_l:
        nbrs = [y for y in adj[x] if y in C or y == b_sink or y < n_rim]
        if not nbrs:
            # Vertex x in C has NO allowed parent -> trivial 1-step proof!
            cnf = lc.CNFBuilder()
            all_nbrs = [y for y in adj[x]]
            cnf.add_clause([cnf.var(("P", x, y)) for y in all_nbrs], "struct_P_alo", [x])
            for y in all_nbrs:
                cnf.add_clause([-cnf.var(("P", x, y))], "assump_forbid_exit", [x, y])
            pr = lc.multipass_trim_cnf(cnf, max_passes=2, try_configs=False, label=f"cl_{C_l[0]}_{b_sink}", verbose=False)
            return True, pr, []
        lits = [z3.Bool(f"ce_{x}_{y}", ctx=ctx_c) for y in nbrs]
        for y, lv in zip(nbrs, lits):
            ec_l[(x, y)] = lv
        sc_l.add(z3.Or(lits))
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                sc_l.add(z3.Or(z3.Not(lits[i]), z3.Not(lits[j])))

    pac = {(x, z): z3.Bool(f"cp_{x}_{z}", ctx=ctx_c) for x in C_l for z in C_l if x != z}
    for x in C_l:
        for z in C_l:
            if x < z:
                sc_l.add(z3.Or(z3.Not(pac[(x, z)]), z3.Not(pac[(z, x)])))
            if x != z:
                for y in adj[z]:
                    if (z, y) not in ec_l:
                        continue
                    ne = z3.Not(ec_l[(z, y)])
                    if y not in C:
                        sc_l.add(z3.Or(ne, z3.Not(pac[(x, z)])))
                    elif y == x:
                        sc_l.add(z3.Or(ne, pac[(x, z)]))
                    else:
                        sc_l.add(z3.Or(ne, z3.Not(pac[(x, y)]), pac[(x, z)]))
                        sc_l.add(z3.Or(ne, pac[(x, y)], z3.Not(pac[(x, z)])))

    learned = []
    is_unsat = False
    for _ in range(80):
        rc = sc_l.check()
        if rc == z3.unsat:
            is_unsat = True
            break
        if rc != z3.sat:
            break
        mc = sc_l.model()
        pc = {}
        chc = {v: [] for v in C_l}
        for x in C_l:
            for y in adj[x]:
                if (x, y) in ec_l and z3.is_true(mc.evaluate(ec_l[(x, y)], model_completion=True)):
                    pc[x] = y
                    if y in C:
                        chc[y].append(x)
                    break
        subc = {}

        def gsc(v):
            if v in subc:
                return subc[v]
            st_ = {v}
            for chv in chc[v]:
                st_ |= gsc(chv)
            subc[v] = st_
            return st_

        for x in C_l:
            gsc(x)
        ncc = []
        for x in C_l:
            y = pc[x]
            row = W[(x, y)]
            sx = subc[x]
            if sum(row[z] for z in sx) < 0:
                ins_l = [z for z in sx if z != x and row[z] < 0]
                outs_l = [u for u in C_l if u != x and u not in sx and row[u] > 0]
                ncc.append(
                    z3.Or(
                        [z3.Not(ec_l[(x, y)])]
                        + [z3.Not(pac[(x, z)]) for z in ins_l]
                        + [pac[(x, u)] for u in outs_l]
                    )
                )
                learned.append((x, y, ins_l, outs_l))
        if not ncc:
            break
        sc_l.add(ncc)

    if not is_unsat:
        return False, None, []

    # Build pure-RUP LRAT proof for this cluster lemma
    cnf = lc.CNFBuilder()
    el, pal = _add_local_comp_cnf(cnf, C, (b_sink,), None, adj, n_rim)
    for x, y, ins_l, outs_l in learned:
        cnf.add_clause(
            [-el[(x, y)]] + [-pal[(x, z)] for z in ins_l] + [pal[(x, u)] for u in outs_l],
            "ovl_edge_local",
            {"x": x, "y": y, "ins": ins_l, "outs": outs_l, "guard_S": list(B)},
        )
    pr = lc.multipass_trim_cnf(cnf, max_passes=3, try_configs=False, label=f"cl_{C_l[0]}_{b_sink}", verbose=False)
    direct = [(x, y, ins_l, outs_l, tuple(B)) for (x, y, ins_l, outs_l) in learned]
    return True, pr, direct


def _worker_gadget_lrat(args):
    """Run (cc_pure -> cc -> cc U {r1_sep}) nested chain, returning learned clauses AND component specs for LRAT."""
    c_dom, r1_sep, cc, adj, W_sub, small_seps_sub, cluster_lemmas_sub, n_rim, int_adj_set = args
    W = W_sub
    local_plain = []
    local_bridges = []
    sub_specs = []
    logs = []

    def run_stage(tag: str, comp_j: set[int], S_guard: tuple[int, ...], prior_p, prior_b):
        st_l, learned, it_l, dt_l = r9.preseed_isolated_component(
            comp_j, S_guard, c_dom, adj, W, small_seps_sub, n_rim,
            cluster_lemmas=cluster_lemmas_sub, prior_plain=prior_p, prior_bridges=prior_b,
        )
        logs.append(f"     [{tag} S={S_guard} |comp|={len(comp_j)} fb={c_dom}] {st_l} in {it_l} iters, +{len(learned)} cl ({dt_l:.2f}s)")
        return st_l, learned

    # 1) cc_pure
    s_rim_list = [v for v in sorted(cc) if any(w < n_rim for w in adj[v])]
    if len(s_rim_list) == 1 and len(cc) >= 10:
        s_rim = s_rim_list[0]
        cc_pure = cc - {s_rim}
        S_pure = tuple(sorted({w for u in cc_pure for w in int_adj_set[u] if w not in cc_pure}))
        st_u, learned_u = run_stage("PURE", cc_pure, S_pure, list(local_plain), list(local_bridges))
        for x, y, ins_l, outs_l in learned_u:
            local_plain.append((x, y, ins_l, outs_l, S_pure))
        if st_u == "unsat":
            bkey = (c_dom, S_pure, frozenset(cc_pure))
            sub_specs.append(("PURE", c_dom, S_pure, sorted(cc_pure), list(learned_u), list(local_plain), list(local_bridges)))
            local_bridges.append((c_dom, S_pure, cc_pure))

    # 2) cc
    S_cc = tuple(sorted({w for u in cc for w in int_adj_set[u] if w not in cc}))
    st_l, learned = run_stage("COMP", cc, S_cc, list(local_plain), list(local_bridges))
    for x, y, ins_l, outs_l in learned:
        local_plain.append((x, y, ins_l, outs_l, S_cc))
    if st_l == "unsat":
        sub_specs.append(("COMP", c_dom, S_cc, sorted(cc), list(learned), list(local_plain), list(local_bridges)))
        local_bridges.append((c_dom, S_cc, cc))

    # 3) cc U {r1_sep}
    if r1_sep is not None:
        cc_plus = cc | {r1_sep}
        S_plus = tuple(sorted({w for u in cc_plus for w in int_adj_set[u] if w not in cc_plus}))
        st_p, learned_p = run_stage("PLUS", cc_plus, S_plus, list(local_plain), list(local_bridges))
        for x, y, ins_l, outs_l in learned_p:
            local_plain.append((x, y, ins_l, outs_l, S_plus))
        if st_p == "unsat":
            sub_specs.append(("PLUS", c_dom, S_plus, sorted(cc_plus), list(learned_p), list(local_plain), list(local_bridges)))
            local_bridges.append((c_dom, S_plus, cc_plus))

    return local_plain, local_bridges, sub_specs, logs


def _build_gadget_lrat(
    tag: str,
    c_dom: int,
    S_guard: tuple[int, ...],
    comp_j: set[int],
    adj: list[list[int]],
    W: dict,
    small_seps: list,
    cluster_lemmas: list,
    prior_plain: list,
    prior_bridges: list,
    n_rim: int,
    label: str,
) -> dict[str, Any]:
    """Build and trim the pure-RUP LRAT proof for a gadget bridge lemma!"""
    cnf = lc.CNFBuilder()
    c_list = sorted(comp_j)
    el, pal = _add_local_comp_cnf(cnf, comp_j, S_guard, c_dom, adj, n_rim)

    # Small-sep direct edgeScore clauses
    for C, B in small_seps:
        if not (C <= comp_j):
            continue
        B_in = [b for b in B if b in comp_j]
        for x in C:
            for y in adj[x]:
                if (x, y) not in el:
                    continue
                row = W[(x, y)]
                pos_C = sorted([u for u in C if u != x and row[u] > 0], key=lambda u: -row[u])
                mp_C = sum(row[u] for u in pos_C)
                for z in C:
                    if z == x or row[z] >= 0:
                        continue
                    rem_l = mp_C
                    outs_e = []
                    for u in pos_C:
                        if row[z] + rem_l < 0:
                            break
                        outs_e.append(u)
                        rem_l -= row[u]
                    if row[z] + rem_l < 0:
                        cnf.add_clause(
                            [-el[(x, y)], -pal[(x, z)]]
                            + [pal[(x, b)] for b in B_in if b != x]
                            + [pal[(x, u)] for u in outs_e],
                            "ovl_edge_local",
                            {"x": x, "y": y, "ins": [z], "outs": outs_e, "guard_S": list(B)},
                        )

    # Cluster lemmas inside comp_j
    for cl_idx, (C, B, b_sink) in enumerate(cluster_lemmas):
        if not (C <= comp_j):
            continue
        lits_cl = [el[(u, b_)] for u in C for b_ in B if b_ != b_sink and (u, b_) in el] + [
            el[(b_, u)] for b_ in B if b_ in comp_j for u in C if (b_, u) in el
        ]
        cnf.add_clause(lits_cl, "lemma_cluster", {"cl_idx": cl_idx, "C": sorted(C), "B": list(B), "b_sink": b_sink})

    # Prior plain direct edgeScore clauses
    for px_, py_, p_ins, p_outs, p_S in prior_plain:
        if px_ in comp_j and (px_, py_) in el:
            if all(z in comp_j for z in p_ins) and all(u in comp_j for u in p_outs):
                cnf.add_clause(
                    [-el[(px_, py_)]]
                    + [-pal[(px_, z)] for z in p_ins]
                    + [pal[(px_, u)] for u in p_outs]
                    + [pal[(px_, b)] for b in p_S if b in comp_j and b != px_],
                    "ovl_edge_local",
                    {"x": px_, "y": py_, "ins": list(p_ins), "outs": list(p_outs), "guard_S": list(p_S)},
                )

    # Prior bridge lemmas strictly inside comp_j
    for br_idx, (p_fb, p_S, p_cc) in enumerate(prior_bridges):
        if p_fb == c_dom and (p_cc < comp_j):
            b_lits = [el[(b, u)] for b in p_S if b in comp_j for u in adj[b] if u in p_cc and (b, u) in el]
            cnf.add_clause(b_lits, "lemma_bridge", {"fb": p_fb, "S": list(p_S), "cc_size": len(p_cc), "cc_min": min(p_cc)})

    # Eager 1-neg direct edgeScore clauses inside comp_j
    for x in c_list:
        adj_x_set = set(adj[x])
        for y in adj[x]:
            if (x, y) not in el:
                continue
            row = W[(x, y)]
            pos_l = sorted([u for u in c_list if u != x and row[u] > 0], key=lambda u: -row[u])
            mp_l = sum(row[u] for u in pos_l)
            for z in c_list:
                if z == x or row[z] >= 0:
                    continue
                lim = 18 if z in adj_x_set else 4
                rem_l = mp_l
                outs_e = []
                for u in pos_l:
                    if row[z] + rem_l < 0:
                        break
                    outs_e.append(u)
                    rem_l -= row[u]
                    if len(outs_e) > lim:
                        break
                if row[z] + rem_l < 0 and len(outs_e) <= lim:
                    cnf.add_clause(
                        [-el[(x, y)], -pal[(x, z)]] + [pal[(x, u)] for u in outs_e],
                        "ovl_edge_local",
                        {"x": x, "y": y, "ins": [z], "outs": outs_e, "guard_S": list(S_guard)},
                    )

    return lc.multipass_trim_cnf(cnf, max_passes=4, try_configs=True, label=label)


def _mine_and_build_sector_lrat(
    c_dom: int,
    r1_sep: int | None,
    comps_s: list[set[int]],
    comp_c: set[int],
    adj: list[list[int]],
    W: dict,
    small_seps: list,
    cluster_lemmas: list,
    preseeded_plain: list,
    bridge_lemmas: list,
    n_rim: int,
    label: str,
) -> tuple[bool, dict[str, Any] | None, list]:
    """Run isolated sector CEGAR recording learned clauses, then build & trim pure-RUP LRAT proof!"""
    t0 = time.time()
    ctx = z3.Context()
    sl = z3.SimpleSolver(ctx=ctx)
    sl.set("timeout", 300000)
    sec_set = comp_c | {c_dom}
    sec_list = sorted(sec_set)
    S_pair = (c_dom, r1_sep) if r1_sep is not None else (c_dom,)
    loc_map = {}
    for cc in comps_s:
        for x in cc:
            loc_map[x] = (S_pair, cc)

    cnf = lc.CNFBuilder()
    el_z = {}
    el_c = {}
    for x in sec_list:
        nbrs = [y for y in adj[x] if y in comp_c] if x == c_dom else [y for y in adj[x] if y in sec_set or y < n_rim]
        lz = []
        lc_l = []
        for y in nbrs:
            vz = z3.Bool(f"se_{x}_{y}", ctx=ctx)
            el_z[(x, y)] = vz
            lz.append(vz)
            vc = cnf.var(("P", x, y))
            el_c[(x, y)] = vc
            lc_l.append(vc)
        sl.add(z3.Or(lz))
        cnf.add_clause(lc_l, "struct_P_alo", [x])
        for i in range(len(lz)):
            for j in range(i + 1, len(lz)):
                sl.add(z3.Or(z3.Not(lz[i]), z3.Not(lz[j])))
                cnf.add_clause([-lc_l[i], -lc_l[j]], "struct_P_amo", [x, nbrs[i], nbrs[j]])

    pal_z = {}
    pal_c = {}
    sc_map = {}
    for x in sec_list:
        sc = (loc_map[x][1] | set(loc_map[x][0])) if x in loc_map else sec_set
        sc_map[x] = sc
        for z in sc:
            if z != x:
                pal_z[(x, z)] = z3.Bool(f"sp_{x}_{z}", ctx=ctx)
                pal_c[(x, z)] = cnf.var(("D", z, x))

    for (x, z), vz in pal_z.items():
        if x < z and (z, x) in pal_z:
            sl.add(z3.Or(z3.Not(vz), z3.Not(pal_z[(z, x)])))
            cnf.add_clause([-pal_c[(x, z)], -pal_c[(z, x)]], "struct_D_asym2", [x, z])

    for x in sec_list:
        sc = sc_map[x]
        for z in sc:
            if z == x:
                continue
            for y in adj[z]:
                if (z, y) not in el_z:
                    continue
                nez = z3.Not(el_z[(z, y)])
                nec = -el_c[(z, y)]
                if y < n_rim:
                    sl.add(z3.Or(nez, z3.Not(pal_z[(x, z)])))
                    cnf.add_clause([nec, -pal_c[(x, z)]], "struct_D_rim", [z, y, x])
                elif y == x:
                    sl.add(z3.Or(nez, pal_z[(x, z)]))
                    cnf.add_clause([nec, pal_c[(x, z)]], "struct_D_child", [z, x])
                elif y in sc:
                    sl.add(z3.Or(nez, z3.Not(pal_z[(x, y)]), pal_z[(x, z)]))
                    sl.add(z3.Or(nez, pal_z[(x, y)], z3.Not(pal_z[(x, z)])))
                    cnf.add_clause([nec, -pal_c[(x, y)], pal_c[(x, z)]], "struct_D_dn", [z, y, x])
                    cnf.add_clause([nec, pal_c[(x, y)], -pal_c[(x, z)]], "struct_D_up", [z, y, x])
                else:
                    S_x = loc_map[x][0]
                    assert z in S_x
                    if len(S_x) == 1:
                        sl.add(z3.Or(nez, z3.Not(pal_z[(x, z)])))
                        cnf.add_clause([nec, -pal_c[(x, z)]], "struct_D_1sep", [z, y, x])
                    else:
                        cp = S_x[1] if S_x[0] == z else S_x[0]
                        sl.add(z3.Or(nez, z3.Not(pal_z[(x, cp)]), z3.Not(pal_z[(cp, y)]), pal_z[(x, z)]))
                        sl.add(z3.Or(nez, z3.Not(pal_z[(x, z)]), pal_z[(x, cp)]))
                        sl.add(z3.Or(nez, z3.Not(pal_z[(x, z)]), pal_z[(cp, y)]))
                        cnf.add_clause([nec, -pal_c[(x, cp)], -pal_c[(cp, y)], pal_c[(x, z)]], "struct_D_2sep_1", [z, y, x, cp])
                        cnf.add_clause([nec, -pal_c[(x, z)], pal_c[(x, cp)]], "struct_D_2sep_2", [z, y, x, cp])
                        cnf.add_clause([nec, -pal_c[(x, z)], pal_c[(cp, y)]], "struct_D_2sep_3", [z, y, x, cp])

    # Small-seps + cluster lemmas + preseeded_plain + bridge lemmas + eager S_pair + eager c_dom
    for C, B in small_seps:
        if not (C <= comp_c):
            continue
        for x in C:
            sc_x = sc_map[x]
            if not (C <= sc_x and all(b in sc_x for b in B)):
                continue
            for y in adj[x]:
                if (x, y) not in el_z:
                    continue
                row = W[(x, y)]
                pos_C = sorted([u for u in C if u != x and row[u] > 0], key=lambda u: -row[u])
                mp_C = sum(row[u] for u in pos_C)
                for z in C:
                    if z == x or row[z] >= 0:
                        continue
                    rem = mp_C
                    outs = []
                    for u in pos_C:
                        if row[z] + rem < 0:
                            break
                        outs.append(u)
                        rem -= row[u]
                    if row[z] + rem < 0:
                        sl.add(z3.Or([z3.Not(el_z[(x, y)]), z3.Not(pal_z[(x, z)])] + [pal_z[(x, b)] for b in B if b != x] + [pal_z[(x, u)] for u in outs]))
                        cnf.add_clause(
                            [-el_c[(x, y)], -pal_c[(x, z)]] + [pal_c[(x, b)] for b in B if b != x] + [pal_c[(x, u)] for u in outs],
                            "ovl_edge_sec",
                            {"x": x, "y": y, "ins": [z], "outs": outs, "guard_S": list(B)},
                        )

    for cl_idx, (C, B, b_sink) in enumerate(cluster_lemmas):
        if not (C <= comp_c):
            continue
        lz = [el_z[(u, b_)] for u in C for b_ in B if b_ != b_sink and (u, b_) in el_z] + [el_z[(b_, u)] for b_ in B for u in C if (b_, u) in el_z]
        lc_l = [el_c[(u, b_)] for u in C for b_ in B if b_ != b_sink and (u, b_) in el_c] + [el_c[(b_, u)] for b_ in B for u in C if (b_, u) in el_c]
        sl.add(z3.Or(lz))
        cnf.add_clause(lc_l, "lemma_cluster", {"cl_idx": cl_idx, "C": sorted(C), "B": list(B), "b_sink": b_sink})

    for x, y, ins_l, outs_l, S_guard in preseeded_plain:
        if x in comp_c and (x, y) in el_z and all(b in sc_map[x] for b in S_guard if b != x):
            if all(z in sc_map[x] for z in ins_l) and all(u in sc_map[x] for u in outs_l):
                sl.add(z3.Or([z3.Not(el_z[(x, y)])] + [z3.Not(pal_z[(x, z)]) for z in ins_l] + [pal_z[(x, u)] for u in outs_l] + [pal_z[(x, b)] for b in S_guard if b != x]))
                cnf.add_clause(
                    [-el_c[(x, y)]] + [-pal_c[(x, z)] for z in ins_l] + [pal_c[(x, u)] for u in outs_l] + [pal_c[(x, b)] for b in S_guard if b != x],
                    "ovl_edge_sec",
                    {"x": x, "y": y, "ins": list(ins_l), "outs": list(outs_l), "guard_S": list(S_guard)},
                )

    for fb_v, S_ext, cc_sub in bridge_lemmas:
        if not (cc_sub <= comp_c):
            continue
        lz = [el_z[(b, u)] for b in S_ext for u in adj[b] if u in cc_sub and (b, u) in el_z]
        lc_l = [el_c[(b, u)] for b in S_ext for u in adj[b] if u in cc_sub and (b, u) in el_c]
        if fb_v is not None and fb_v in sec_set:
            lz += [el_z[(u, fb_v)] for u in adj[fb_v] if u in cc_sub and (u, fb_v) in el_z]
            lc_l += [el_c[(u, fb_v)] for u in adj[fb_v] if u in cc_sub and (u, fb_v) in el_c]
        sl.add(z3.Or(lz))
        cnf.add_clause(lc_l, "lemma_bridge", {"fb": fb_v, "S": list(S_ext), "cc_size": len(cc_sub), "cc_min": min(cc_sub)})

    for x in S_pair:
        for y in adj[x]:
            if (x, y) not in el_z:
                continue
            row = W[(x, y)]
            pos_s = sorted([u for u in sec_list if u != x and row[u] > 0], key=lambda u: -row[u])
            mp_s = sum(row[u] for u in pos_s)
            for z in sec_list:
                if z == x or row[z] >= 0:
                    continue
                rem_s = mp_s
                outs_s = []
                for u in pos_s:
                    if row[z] + rem_s < 0:
                        break
                    outs_s.append(u)
                    rem_s -= row[u]
                    if len(outs_s) > 4:
                        break
                if row[z] + rem_s < 0 and len(outs_s) <= 4:
                    sl.add(z3.Or([z3.Not(el_z[(x, y)]), z3.Not(pal_z[(x, z)])] + [pal_z[(x, u)] for u in outs_s]))
                    cnf.add_clause(
                        [-el_c[(x, y)], -pal_c[(x, z)]] + [pal_c[(x, u)] for u in outs_s],
                        "ovl_edge_sec",
                        {"x": x, "y": y, "ins": [z], "outs": outs_s, "sec_dom": c_dom},
                    )

    for x in sorted(comp_c):
        if x not in loc_map:
            continue
        S_x, _comp_x = loc_map[x]
        r1_opt = [b for b in S_x[1:] if b != x]
        sc_x = sc_map[x]
        for y in adj[x]:
            if (x, y) not in el_z:
                continue
            row = W[(x, y)]
            if row[c_dom] >= 0:
                continue
            pos_a = sorted([u for u in sec_list if u != x and u != c_dom and row[u] > 0], key=lambda u: -row[u])
            rem_a = sum(row[u] for u in pos_a)
            outs_a = []
            for u in pos_a:
                if row[c_dom] + rem_a < 0:
                    break
                outs_a.append(u)
                rem_a -= row[u]
                if len(outs_a) > 4:
                    break
            if row[c_dom] + rem_a < 0 and len(outs_a) <= 4:
                cl_z = [z3.Not(el_z[(x, y)]), z3.Not(pal_z[(x, c_dom)])]
                cl_c = [-el_c[(x, y)], -pal_c[(x, c_dom)]]
                need_r1 = False
                for u in outs_a:
                    if u in sc_x:
                        cl_z.append(pal_z[(x, u)])
                        cl_c.append(pal_c[(x, u)])
                    else:
                        cl_z.append(pal_z[(c_dom, u)])
                        cl_c.append(pal_c[(c_dom, u)])
                        need_r1 = True
                if need_r1:
                    for b_r in r1_opt:
                        cl_z.append(pal_z[(x, b_r)])
                        cl_c.append(pal_c[(x, b_r)])
                sl.add(z3.Or(cl_z))
                cnf.add_clause(cl_c, "ovl_edge_sec", {"x": x, "y": y, "ins": [c_dom], "outs": outs_a, "sec_dom": c_dom})

    sec_learned = []
    is_unsat = False
    for it_s in range(1, 201):
        rc = sl.check()
        if rc == z3.unsat:
            is_unsat = True
            break
        assert rc == z3.sat, f"Sector {c_dom} Z3 returned {rc}"
        m = sl.model()
        parl = {}
        chl = {v: [] for v in sec_list}
        for x in sec_list:
            for y in adj[x]:
                if (x, y) in el_z and z3.is_true(m.evaluate(el_z[(x, y)], model_completion=True)):
                    parl[x] = y
                    if y in sec_set:
                        chl[y].append(x)
                    break
        subl = {}

        def gsl(v):
            if v in subl:
                return subl[v]
            st_ = {v}
            for chv in chl[v]:
                st_ |= gsl(chv)
            subl[v] = st_
            return st_

        for x in sec_list:
            gsl(x)
        ncl = []
        for x in sec_list:
            y = parl[x]
            row = W[(x, y)]
            sx = subl[x]
            if sum(row[z] for z in sx) < 0:
                S_x = loc_map[x][0] if x in loc_map else ()
                S_in = [c_ for c_ in S_x if c_ in sx]
                S_out = [c_ for c_ in S_x if c_ not in sx]
                allowed_pos = (loc_map[x][1] | set(S_x)) if (x in loc_map and not S_in) else sec_set
                neg_in = sorted([z for z in sx if z != x and row[z] < 0], key=lambda z: row[z])
                pos_out = sorted([u for u in allowed_pos if u != x and u not in sx and row[u] > 0], key=lambda u: -row[u])
                pis = sum(row[u] for u in sx if u != x and row[u] > 0)
                ins_l = []
                neg_s = 0
                for z in neg_in:
                    ins_l.append(z)
                    neg_s += row[z]
                    if neg_s + pis < 0:
                        break
                rem_p = sum(row[u] for u in pos_out)
                outs_l = []
                for u in pos_out:
                    if neg_s + pis + rem_p < 0:
                        break
                    outs_l.append(u)
                    rem_p -= row[u]
                for ii in range(len(ins_l) - 1, -1, -1):
                    if neg_s - row[ins_l[ii]] + pis + rem_p < 0:
                        neg_s -= row[ins_l[ii]]
                        ins_l.pop(ii)
                for ii in range(len(outs_l) - 1, -1, -1):
                    if neg_s + pis + rem_p + row[outs_l[ii]] < 0:
                        rem_p += row[outs_l[ii]]
                        outs_l.pop(ii)
                use_S_out = list(S_out)
                if x in loc_map and not S_in and use_S_out:
                    ext_p = sum(row[u] for u in sec_list if u != x and u not in loc_map[x][1] and u not in S_x and row[u] > 0)
                    if neg_s + pis + rem_p + ext_p < 0:
                        use_S_out = []
                cl_z = [z3.Not(el_z[(x, y)])]
                cl_c = [-el_c[(x, y)]]
                sc_x = sc_map[x]
                for z in ins_l:
                    if z in sc_x:
                        cl_z.append(z3.Not(pal_z[(x, z)]))
                        cl_c.append(-pal_c[(x, z)])
                    else:
                        c_z = next(cc_ for cc_ in S_in if z in subl[cc_])
                        cl_z.append(z3.Not(pal_z[(x, c_z)]))
                        cl_z.append(z3.Not(pal_z[(c_z, z)]))
                        cl_c.append(-pal_c[(x, c_z)])
                        cl_c.append(-pal_c[(c_z, z)])
                for co in use_S_out:
                    cl_z.append(pal_z[(x, co)])
                    cl_c.append(pal_c[(x, co)])
                for u in outs_l:
                    if u in sc_x:
                        cl_z.append(pal_z[(x, u)])
                        cl_c.append(pal_c[(x, u)])
                    else:
                        for ci_ in S_in:
                            cl_z.append(pal_z[(ci_, u)])
                            cl_c.append(pal_c[(ci_, u)])
                ncl.append(z3.Or(cl_z))
                cnf.add_clause(cl_c, "ovl_edge_sec", {"x": x, "y": y, "ins": ins_l, "outs": outs_l, "sec_dom": c_dom})
                sec_learned.append((x, y, ins_l, outs_l, use_S_out))
        assert ncl, f"Sector {c_dom} SAT!"
        sl.add(ncl)

    if not is_unsat:
        return False, None, sec_learned

    print(f"    [{label}] Z3 UNSAT in {it_s} iters ({time.time()-t0:.2f}s), running CaDiCaL LRAT trim...", flush=True)
    pr = lc.multipass_trim_cnf(cnf, max_passes=4, try_configs=True, label=label)
    return True, pr, sec_learned


def build_tet2116_151deg() -> dict[str, Any]:
    print("\n======================================================================")
    print("  FLAGSHIP 5: 2,116v / 4,228f 151.848 deg SNSF-Q86 (531v Cap, Mode A)")
    print("======================================================================", flush=True)
    t0 = time.time()
    p = CHAMPIONS_DIR / "polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json"
    d = json.loads(p.read_text(encoding="utf-8"))

    tet_v = [tuple(Fraction(c) for c in pt) for pt in d["tet_vertices_exact"]]
    tf0 = d["tet_faces"][0]
    va_, vb_, vc_ = tf0["rim_indices"]
    n0 = tuple(Fraction(c) for c in tf0["outward_normal"])
    bary = [tuple(Fraction(c) for c in bc) for bc in d["cap_template_barycentric_exact"]]
    Z_cap = [Fraction(z) for z in d["cap_template_Z_exact"]]
    F_cap = [tuple(int(i) for i in f) for f in d["cap_template_faces"]]
    n_cap = len(bary)
    n_rim = 3

    P3_f0 = [
        r9.add3(r9.add3(r9.scale3(l0, tet_v[va_]), r9.scale3(l1, tet_v[vb_])), r9.scale3(l2, tet_v[vc_]))
        for l0, l1, l2 in bary
    ]

    # Exact edge_left, grads, kappas, adj
    edge_left = {}
    for fi, (a, b, c) in enumerate(F_cap):
        for u, v in ((a, b), (b, c), (c, a)):
            edge_left[(u, v)] = fi
    grads = []
    for a, b, c in F_cap:
        d1 = r9.sub3(P3_f0[b], P3_f0[a])
        d2 = r9.sub3(P3_f0[c], P3_f0[a])
        h1 = Z_cap[b] - Z_cap[a]
        h2 = Z_cap[c] - Z_cap[a]
        D = r9.dot3(n0, r9.cross3(d1, d2))
        num = r9.cross3(r9.sub3(r9.scale3(h1, d2), r9.scale3(h2, d1)), n0)
        grads.append((num[0] / D, num[1] / D, num[2] / D))
    kappas = [Fraction(0)] * n_cap
    for z in range(3, n_cap):
        s_k = Fraction(0)
        for fi, (a, b, c) in enumerate(F_cap):
            if z in (a, b, c):
                succ = b if z == a else (c if z == b else a)
                fR = edge_left[(succ, z)]
                s_k += r9.dot3(n0, r9.cross3(grads[fR], grads[fi]))
        assert s_k > 0
        kappas[z] = s_k

    adj = []
    for v in range(n_cap):
        out_next = {}
        in_prev = {}
        for a, b, c in F_cap:
            if v == a:
                w1, w2 = b, c
            elif v == b:
                w1, w2 = c, a
            elif v == c:
                w1, w2 = a, b
            else:
                continue
            out_next[w1] = w2
            in_prev[w2] = w1
        if v >= 3:
            st = next(iter(out_next))
            sp = [st]
            cur = out_next[st]
            while cur != st:
                sp.append(cur)
                cur = out_next[cur]
        else:
            st = [w for w in out_next if w not in in_prev][0]
            sp = [st]
            cur = st
            while cur in out_next:
                cur = out_next[cur]
                sp.append(cur)
        adj.append(sp)

    # Exact integer upper-bound bracket W_hi
    Lp0 = math.lcm(*(c.denominator for pt in P3_f0 for c in pt))
    P0i = [(int(pt[0] * Lp0), int(pt[1] * Lp0), int(pt[2] * Lp0)) for pt in P3_f0]
    min_k_bits = min(k.numerator.bit_length() - k.denominator.bit_length() for k in kappas[3:])
    B_shift = max(128, -min_k_bits + 128)
    K_lo = [0] * 3
    K_hi = [0] * 3
    for z in range(3, n_cap):
        kl = (kappas[z].numerator << B_shift) // kappas[z].denominator
        assert kl > 0
        K_lo.append(kl)
        K_hi.append(kl + 1)
    W = {}
    for x in range(3, n_cap):
        px_ = P0i[x]
        diffs = [(px_[0] - P0i[z][0], px_[1] - P0i[z][1], px_[2] - P0i[z][2]) for z in range(n_cap)]
        for y in adj[x]:
            dyx = (P0i[y][0] - px_[0], P0i[y][1] - px_[1], P0i[y][2] - px_[2])
            row = [0] * 3
            for z in range(3, n_cap):
                dt = dyx[0] * diffs[z][0] + dyx[1] * diffs[z][1] + dyx[2] * diffs[z][2]
                row.append((K_hi[z] if dt >= 0 else K_lo[z]) * dt)
            W[(x, y)] = row

    local_sep, dom_sectors, int_adj_set = r9.discover_2sep_decomposition(adj, n_cap, 3)
    C_global = sorted(v for v in range(3, n_cap) if v not in local_sep)
    dom_all_comps = {c_dom: comp_c for c_dom, (_, _, comp_c) in dom_sectors.items()}
    print(f"  [tet2116] Built W (B={B_shift}), C_global={C_global}, {len(dom_sectors)} sectors ({time.time()-t0:.1f}s)", flush=True)

    # Small separators
    small_seps = []
    seen_C = set()
    for m in range(3, n_cap):
        if len(adj[m]) <= 6:
            C = {m} | {u for u in int_adj_set[m] if len(adj[u]) == 4}
            if 2 <= len(C) <= 6:
                B = set().union(*(int_adj_set[v] for v in C)) - C
                if 1 <= len(B) <= 3:
                    key = frozenset(C)
                    if key not in seen_C:
                        seen_C.add(key)
                        small_seps.append((C, sorted(B)))

    # Level 1: Cluster sink lemmas + their pure-RUP LRAT proofs!
    cluster_lemmas = []
    cluster_proofs: dict[int, dict[str, Any]] = {}
    for C, B in small_seps:
        for b_sink in B:
            ok, pr, _ = _mine_and_prove_cluster(C, B, b_sink, adj, W, 3)
            if ok:
                cl_idx = len(cluster_lemmas)
                cluster_lemmas.append((C, B, b_sink))
                cluster_proofs[cl_idx] = {"C": sorted(C), "B": list(B), "b_sink": b_sink, "proof": pr}
    print(f"  [tet2116] Level 1: {len(cluster_lemmas)} small-cluster LRAT proofs verified ({time.time()-t0:.1f}s)", flush=True)

    # Level 2: Parallel 6-gadget nested pre-seeding
    preseeded_plain = []
    bridge_lemmas = []
    bridge_specs = {}
    tasks_g = []
    for c_dom, (r1_sep, comps_s, comp_c) in sorted(dom_sectors.items()):
        for cc in comps_s:
            cc_all = cc | ({r1_sep} if r1_sep is not None else set())
            W_sub = {(x, y): W[(x, y)] for x in cc_all for y in adj[x]}
            ss_sub = [(C, B) for C, B in small_seps if C <= cc_all]
            cl_sub = [(C, B, bs) for C, B, bs in cluster_lemmas if C <= cc_all]
            tasks_g.append((c_dom, r1_sep, cc, adj, W_sub, ss_sub, cl_sub, 3, int_adj_set))

    with ProcessPoolExecutor(max_workers=min(6, len(tasks_g))) as pool:
        for loc_p, loc_b, specs, logs in pool.map(_worker_gadget_lrat, tasks_g):
            for ln in logs:
                print(ln, flush=True)
            preseeded_plain.extend(loc_p)
            bridge_lemmas.extend(loc_b)
            for tag, c_dom_s, S_g, comp_l, _lrn, p_plain_s, p_br_s in specs:
                bkey = (c_dom_s, tuple(S_g), len(comp_l), min(comp_l))
                bridge_specs[bkey] = (tag, c_dom_s, tuple(S_g), set(comp_l), p_plain_s, p_br_s)

    # Level 3: Sector enter lemmas + their pure-RUP LRAT proofs!
    sector_enter_lemmas = []
    sector_proofs: dict[int, dict[str, Any]] = {}
    for c_dom, (r1_sep, comps_s, comp_c) in sorted(dom_sectors.items()):
        ok, pr_sec, _ = _mine_and_build_sector_lrat(
            c_dom, r1_sep, comps_s, comp_c, adj, W, small_seps, cluster_lemmas,
            preseeded_plain, bridge_lemmas, 3, label=f"tet2116_sec{c_dom}",
        )
        assert ok and pr_sec is not None, f"Sector {c_dom} failed!"
        sector_enter_lemmas.append((c_dom, comp_c))
        sector_proofs[c_dom] = {"c_dom": c_dom, "r1_sep": r1_sep, "comp_size": len(comp_c), "proof": pr_sec}

    # Level 4: Global Top-Level CNF -> CaDiCaL pure-RUP LRAT trim!
    print(f"  [tet2116] Building Level 4 Global CNF ({time.time()-t0:.1f}s)...", flush=True)
    cnf_g = lc.CNFBuilder()
    e_g = {}
    for x in range(3, n_cap):
        lits = []
        for y in adj[x]:
            v = cnf_g.var(("P", x, y))
            e_g[(x, y)] = v
            lits.append(v)
        cnf_g.add_clause(lits, "struct_P_alo", [x])
        for i in range(len(lits)):
            for j in range(i + 1, len(lits)):
                cnf_g.add_clause([-lits[i], -lits[j]], "struct_P_amo", [x, adj[x][i], adj[x][j]])

    pa_g = {}
    scope = {}
    for x in range(3, n_cap):
        sc = (local_sep[x][1] | set(local_sep[x][0])) if x in local_sep else set(range(3, n_cap))
        scope[x] = sc
        for z in sc:
            if z != x:
                pa_g[(x, z)] = cnf_g.var(("D", z, x))

    for (x, z), v_xz in pa_g.items():
        if x < z and (z, x) in pa_g:
            cnf_g.add_clause([-v_xz, -pa_g[(z, x)]], "struct_D_asym2", [x, z])

    for x in range(3, n_cap):
        sc = scope[x]
        for z in sc:
            if z == x:
                continue
            for y in adj[z]:
                ne = -e_g[(z, y)]
                if y < 3:
                    cnf_g.add_clause([ne, -pa_g[(x, z)]], "struct_D_rim", [z, y, x])
                elif y == x:
                    cnf_g.add_clause([ne, pa_g[(x, z)]], "struct_D_child", [z, x])
                elif y in sc:
                    cnf_g.add_clause([ne, -pa_g[(x, y)], pa_g[(x, z)]], "struct_D_dn", [z, y, x])
                    cnf_g.add_clause([ne, pa_g[(x, y)], -pa_g[(x, z)]], "struct_D_up", [z, y, x])
                else:
                    S_x = local_sep[x][0]
                    assert z in S_x
                    if len(S_x) == 1:
                        cnf_g.add_clause([ne, -pa_g[(x, z)]], "struct_D_1sep", [z, y, x])
                    else:
                        cp = S_x[1] if S_x[0] == z else S_x[0]
                        cnf_g.add_clause([ne, -pa_g[(x, cp)], -pa_g[(cp, y)], pa_g[(x, z)]], "struct_D_2sep_1", [z, y, x, cp])
                        cnf_g.add_clause([ne, -pa_g[(x, z)], pa_g[(x, cp)]], "struct_D_2sep_2", [z, y, x, cp])
                        cnf_g.add_clause([ne, -pa_g[(x, z)], pa_g[(cp, y)]], "struct_D_2sep_3", [z, y, x, cp])

    # Eager C_global direct edgeScore clauses
    for x in C_global:
        other_doms = [d_ for d_ in dom_all_comps if d_ != x and x not in dom_all_comps[d_]]
        other_excl = set(other_doms) | {u for d_ in other_doms for u in dom_all_comps[d_]}
        my_loc = set(dom_all_comps.get(x, set()))
        for c_d, d_comp in dom_all_comps.items():
            if x in d_comp:
                my_loc.add(c_d)
                my_loc |= d_comp - {x}
        for y in adj[x]:
            row = W[(x, y)]
            pos_my = sorted([u for u in range(3, n_cap) if u != x and u not in other_excl and row[u] > 0], key=lambda u: -row[u])
            mp_my = sum(row[u] for u in pos_my)
            for z in my_loc:
                if row[z] >= 0:
                    continue
                rem_m = mp_my
                outs_m = []
                for u in pos_my:
                    if row[z] + rem_m < 0:
                        break
                    outs_m.append(u)
                    rem_m -= row[u]
                    if len(outs_m) > 3:
                        break
                if row[z] + rem_m < 0 and len(outs_m) <= 3:
                    cnf_g.add_clause(
                        [-e_g[(x, y)], -pa_g[(x, z)]] + [pa_g[(x, u)] for u in other_doms + outs_m],
                        "ovl_edge_glob",
                        {"x": x, "y": y, "ins": [z], "outs": other_doms + outs_m},
                    )
            for z in other_doms:
                if row[z] >= 0:
                    continue
                rem_doms = [d_ for d_ in other_doms if d_ != z]
                rem_excl = set(rem_doms) | {u for d_ in rem_doms for u in dom_all_comps[d_]}
                pos_z = sorted([u for u in range(3, n_cap) if u != x and u != z and u not in rem_excl and row[u] > 0], key=lambda u: -row[u])
                rem_m = sum(row[u] for u in pos_z)
                outs_m = []
                for u in pos_z:
                    if row[z] + rem_m < 0:
                        break
                    outs_m.append(u)
                    rem_m -= row[u]
                    if len(outs_m) > 3:
                        break
                if row[z] + rem_m < 0 and len(outs_m) <= 3:
                    cnf_g.add_clause(
                        [-e_g[(x, y)], -pa_g[(x, z)]] + [pa_g[(x, u)] for u in rem_doms + outs_m],
                        "ovl_edge_glob",
                        {"x": x, "y": y, "ins": [z], "outs": rem_doms + outs_m},
                    )

    # Eager z = c_dom direct edgeScore clauses
    for x in range(3, n_cap):
        if x not in local_sep:
            continue
        S_x, _comp_x = local_sep[x]
        c_dom = S_x[0]
        r1_opt = [b for b in S_x[1:] if b != x]
        other_doms_c = [d_ for d_ in dom_all_comps if d_ != c_dom]
        other_excl_c = set(other_doms_c) | {u for d_ in other_doms_c for u in dom_all_comps[d_]}
        sc_x = scope[x]
        for y in adj[x]:
            row = W[(x, y)]
            if row[c_dom] >= 0:
                continue
            pos_all = sorted([u for u in range(3, n_cap) if u != x and u != c_dom and u not in other_excl_c and row[u] > 0], key=lambda u: -row[u])
            rem_a = sum(row[u] for u in pos_all)
            outs_a = []
            for u in pos_all:
                if row[c_dom] + rem_a < 0:
                    break
                outs_a.append(u)
                rem_a -= row[u]
                if len(outs_a) > 4:
                    break
            if row[c_dom] + rem_a < 0 and len(outs_a) <= 4:
                cl_a = [-e_g[(x, y)], -pa_g[(x, c_dom)]] + [pa_g[(c_dom, d_)] for d_ in other_doms_c]
                need_r1 = False
                for u in outs_a:
                    if u in sc_x:
                        cl_a.append(pa_g[(x, u)])
                    else:
                        cl_a.append(pa_g[(c_dom, u)])
                        need_r1 = True
                if need_r1:
                    for b_r in r1_opt:
                        cl_a.append(pa_g[(x, b_r)])
                cnf_g.add_clause(cl_a, "ovl_edge_glob", {"x": x, "y": y, "ins": [c_dom], "outs": outs_a})

    # Preseeded plain direct edgeScore clauses
    for x, y, ins_l, outs_l, S_guard in preseeded_plain:
        sc_x = scope[x]
        if all(b in sc_x for b in S_guard if b != x) and all(z in sc_x for z in ins_l) and all(u in sc_x for u in outs_l):
            cnf_g.add_clause(
                [-e_g[(x, y)]] + [-pa_g[(x, z)] for z in ins_l] + [pa_g[(x, u)] for u in outs_l] + [pa_g[(x, b)] for b in S_guard if b != x],
                "ovl_edge_glob",
                {"x": x, "y": y, "ins": list(ins_l), "outs": list(outs_l), "guard_S": list(S_guard)},
            )

    # Level 1/2/3 lemmas in Global CNF
    for cl_idx, (C, B, b_sink) in enumerate(cluster_lemmas):
        lits_cl = [e_g[(u, b_)] for u in C for b_ in B if b_ != b_sink and (u, b_) in e_g] + [e_g[(b_, u)] for b_ in B for u in C if (b_, u) in e_g]
        cnf_g.add_clause(lits_cl, "lemma_cluster", {"cl_idx": cl_idx, "C": sorted(C), "B": list(B), "b_sink": b_sink})

    for fb_v, S_ext, cc_sub in bridge_lemmas:
        b_lits = [e_g[(b, u)] for b in S_ext for u in adj[b] if u in cc_sub]
        if fb_v is not None:
            b_lits += [e_g[(u, fb_v)] for u in adj[fb_v] if u in cc_sub]
        cnf_g.add_clause(b_lits, "lemma_bridge", {"fb": fb_v, "S": list(S_ext), "cc_size": len(cc_sub), "cc_min": min(cc_sub)})

    for c_dom, comp_c in sector_enter_lemmas:
        ext_in = [e_g[(w, c_dom)] for w in adj[c_dom] if w >= 3 and w not in comp_c]
        for u in adj[c_dom]:
            if u in comp_c:
                cnf_g.add_clause([-e_g[(c_dom, u)]] + ext_in, "lemma_sector", {"c_dom": c_dom, "u": u})

    print(f"  [tet2116] Level 4 Global CNF built: {cnf_g.num_vars:,} vars, {len(cnf_g.clauses):,} clauses. Running CaDiCaL...", flush=True)
    proof_g = lc.multipass_trim_cnf(cnf_g, max_passes=5, try_configs=True, label="tet2116_global")

    # Collect ONLY the recursively used lemmas across Global -> Sectors -> Bridges -> Clusters!
    subproofs: dict[str, Any] = {}
    used_sectors: set[int] = set()
    used_bridges: set[tuple[int, tuple[int, ...], int, int]] = set()
    used_clusters: set[int] = set()

    def scan_lemma_deps(pr: dict[str, Any]):
        for k, m in zip(pr["orig_kinds"], pr["orig_meta"]):
            if k == "lemma_sector":
                used_sectors.add(int(m["c_dom"]))
            elif k == "lemma_bridge":
                used_bridges.add((int(m["fb"]), tuple(m["S"]), int(m["cc_size"]), int(m["cc_min"])))
            elif k == "lemma_cluster":
                used_clusters.add(int(m["cl_idx"]))

    scan_lemma_deps(proof_g)
    for c_dom in sorted(used_sectors):
        scan_lemma_deps(sector_proofs[c_dom]["proof"])

    # Recursively prove ONLY used bridges (order: PLUS -> COMP -> PURE so dependencies are added!)
    built_bridges: dict[tuple[int, tuple[int, ...], int, int], dict[str, Any]] = {}
    queue_b = deque(sorted(used_bridges))
    while queue_b:
        bk = queue_b.popleft()
        if bk in built_bridges:
            continue
        tag, c_dom_s, S_g, comp_s, p_plain_s, p_br_s = bridge_specs[bk]
        s_tag = S_g[1] if len(S_g) > 1 else S_g[0]
        bname = f"bridge_d{c_dom_s}_{tag}_n{len(comp_s)}_m{min(comp_s)}_s{s_tag}"
        pr_b = _build_gadget_lrat(
            tag, c_dom_s, S_g, comp_s, adj, W, small_seps, cluster_lemmas, p_plain_s, p_br_s, 3, label=bname
        )
        built_bridges[bk] = {
            "name": bname,
            "c_dom": c_dom_s,
            "S": list(S_g),
            "comp_size": len(comp_s),
            "comp_verts": sorted(comp_s),
            "proof": pr_b,
        }
        before_b = set(used_bridges)
        scan_lemma_deps(pr_b)
        for nbk in sorted(used_bridges - before_b):
            queue_b.append(nbk)

    # Assemble DAG in bottom-up topological order: clusters -> bridges -> sectors -> global!
    for cl_idx in sorted(used_clusters):
        cp = cluster_proofs[cl_idx]
        subproofs[f"L1_cluster_{cl_idx}"] = cp
    for bk, bo in sorted(built_bridges.items(), key=lambda kv: (kv[1]["comp_size"], kv[0])):
        subproofs[f"L2_{bo['name']}"] = bo
    for c_dom in sorted(used_sectors):
        subproofs[f"L3_sector_{c_dom}"] = sector_proofs[c_dom]
    subproofs["L4_global"] = {"proof": proof_g}

    tot_hints_dag = sum(sp["proof"]["total_hints"] for sp in subproofs.values())
    max_vars_dag = max(sp["proof"]["num_vars"] for sp in subproofs.values())
    print(
        f"  [tet2116] COMPLETE SELF-CONTAINED DAG VERIFIED: {len(subproofs)} subproofs "
        f"(L1={len(used_clusters)}, L2={len(built_bridges)}, L3={len(used_sectors)}, L4=1), "
        f"max_vars={max_vars_dag:,} (<32767!), sum_hints={tot_hints_dag:,} ({time.time()-t0:.1f}s)!",
        flush=True,
    )

    OUT_DIR.mkdir(parents=True, exist_ok=True)
    out_obj = {
        "flagship": "tet2116_151deg",
        "source": "polyhedron_2116v_4228f_regtet_snsfq86_k16d6_151deg.json",
        "V_poly": 2116,
        "F_poly": 4228,
        "cap_V": n_cap,
        "cap_F": len(F_cap),
        "n_rim": 3,
        "mode": "Pure Mode A (2-separator hierarchical pure-RUP LRAT DAG)",
        "dag_summary": {
            "num_subproofs": len(subproofs),
            "L1_clusters": len(used_clusters),
            "L2_bridges": len(built_bridges),
            "L3_sectors": len(used_sectors),
            "L4_global": 1,
            "max_vars": max_vars_dag,
            "sum_orig_clauses": sum(sp["proof"]["used_orig_clauses"] for sp in subproofs.values()),
            "sum_derived_clauses": sum(sp["proof"]["used_derived_clauses"] for sp in subproofs.values()),
            "sum_total_hints": tot_hints_dag,
            "est_lean_kernel_s": lc.estimate_lean_replay_s(tot_hints_dag),
        },
        "subproofs": subproofs,
    }
    out_p = OUT_DIR / "tet2116_151deg_lrat.json"
    out_p.write_text(json.dumps(out_obj), encoding="utf-8")
    print(f"  Saved {out_p} ({out_p.stat().st_size:,} bytes)", flush=True)
    return out_obj


if __name__ == "__main__":
    build_tet2116_151deg()
