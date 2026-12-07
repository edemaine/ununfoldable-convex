#!/usr/bin/env python3
"""
Core Pure-RUP LRAT Proof Generation, Multi-Pass Core Trimming, Hint Trimming,
Variable Pruning, Bit-Packing, and Independent Exact `Durer.Lrat` Simulator.

Exact match to `lean/Durer/Lrat.lean`:
  - Literals: lit(v, pos) = 2 * v + (0 if pos else 1), with 1 <= v <= 32767 (so 2 <= lit <= 65535).
  - Clauses: packed in base 2^16 (up to 256 literals per clause); empty clause = 0.
  - Hints: clause_id_0based + 1, packed in base 2^20 (up to 1024 hints, max_clause_id < 1048575).
  - Pure RUP only: zero RAT steps (no negative hints).
"""
from __future__ import annotations

import os
import subprocess
import tempfile
import time
from collections import deque
from pathlib import Path
from typing import Any

CADICAL_EXE = Path(r"C:\Users\edemaine\.elan\toolchains\leanprover--lean4---v4.35.0\bin\cadical.exe")

CADICAL_RUP_FLAGS = [
    "--lrat=true",
    "--binary=false",
    "--checkproof=2",
    "--elim=false",
    "--block=false",
    "--cover=false",
    "--condition=false",
    "--decompose=false",
    "--ternary=false",
]

MAX_VARS = 32767
MAX_LIT = 65535
MAX_CLAUSE_LEN = 256
MAX_CLAUSE_ID = 1048574  # clause_id_0based + 1 <= 1048575
MAX_HINTS = 1024


# ==================== Exact Durer.Lrat Bit-Packing & Simulator ====================

def dimacs_to_lrat_lit(d: int) -> int:
    """Convert signed DIMACS literal (+v or -v, v >= 1) to Durer.Lrat literal (2*v or 2*v+1)."""
    assert d != 0
    if d > 0:
        return 2 * d
    return 2 * (-d) + 1


def lrat_to_dimacs_lit(l: int) -> int:
    assert l >= 2
    v = l // 2
    return v if (l % 2 == 0) else -v


def pack_clause(lits: list[int]) -> int:
    """Pack a list of Durer.Lrat literals (each in 2..65535) in base 2^16, LSB first."""
    assert len(lits) <= MAX_CLAUSE_LEN, f"Clause len {len(lits)} > {MAX_CLAUSE_LEN}"
    acc = 0
    for k, l in enumerate(lits):
        assert 2 <= l <= MAX_LIT, f"Literal {l} out of range [2, {MAX_LIT}]"
        acc |= l << (16 * k)
    return acc


def unpack_clause(n: int, fuel: int = MAX_CLAUSE_LEN) -> list[int]:
    """Exact mirror of `Durer.Cert.unpack`."""
    out: list[int] = []
    for _ in range(fuel):
        if n == 0:
            break
        out.append(n & 65535)
        n >>= 16
    return out


def pack_hints(hints_0based: list[int]) -> int:
    """Pack 0-based clause IDs as (cid + 1) in base 2^20, LSB first."""
    assert len(hints_0based) <= MAX_HINTS, f"Hint len {len(hints_0based)} > {MAX_HINTS}"
    acc = 0
    for k, cid in enumerate(hints_0based):
        h = cid + 1
        assert 1 <= h <= 1048575, f"Hint {h} out of range [1, 1048575]"
        acc |= h << (20 * k)
    return acc


def is_set(a: int, l: int) -> bool:
    return ((a >> l) & 1) == 1


def set_bit(a: int, l: int) -> int:
    return a | (1 << l)


def scanR(a: int, f: int, n: int, u: int) -> int:
    """Exact mirror of `Durer.Cert.scanR`."""
    for _ in range(f):
        if n == 0:
            return u
        l = n & 65535
        if is_set(a, l ^ 1):
            n >>= 16
        elif u == 0 and not is_set(a, l):
            u = l + 2
            n >>= 16
        else:
            return 1
    return u


def initR(a: int, f: int, n: int) -> int:
    """Exact mirror of `Durer.Cert.initR`."""
    for _ in range(f):
        if n == 0:
            return a
        l = n & 65535
        a = set_bit(a, l ^ 1)
        n >>= 16
    return a


def rupR(G: list[int], i: int, a: int, f: int, hs: int) -> bool:
    """Exact mirror of `Durer.Cert.rupR`."""
    for _ in range(f):
        if hs == 0:
            return False
        j = (hs & 1048575) - 1
        if not (0 <= j < i):
            return False
        s = scanR(a, MAX_CLAUSE_LEN, G[j], 0)
        if s == 0:
            return True
        if s == 1:
            return False
        a = set_bit(a, s - 2)
        hs >>= 20
    return False


def rupCheck(G: list[int], i: int, p: int) -> bool:
    """Exact mirror of `Durer.Cert.rupCheck`."""
    return rupR(G, i, initR(0, MAX_CLAUSE_LEN, G[i]), MAX_HINTS, p)


def checkR(G: list[int], i: int, ps: list[int]) -> bool:
    """Exact mirror of `Durer.Cert.checkR`."""
    for k, p in enumerate(ps):
        if not rupCheck(G, i + k, p):
            return False
    return True


def verify_packed_lrat(
    orig_clauses_lrat: list[list[int]],
    derived_clauses_lrat: list[list[int]],
    derived_hints_0based: list[list[int]],
    has_rat: bool = False,
) -> dict[str, Any]:
    """
    Independent exact verification matching `Durer/Lrat.lean`:
      - Packs every clause (base 2^16) and hint list (base 2^20)
      - Checks all bounds (`max_lit < 65536`, `max_clause_id < 1048575`,
        `max_hints <= 1024`, `max_clause_len <= 256`, `has_rat == False`, `last_clause == []`)
      - Executes `checkR(G, len(orig_clauses_lrat), packed_hints)` verbatim!
    """
    assert not has_rat, "RAT steps detected! Pure RUP only."
    assert len(derived_clauses_lrat) == len(derived_hints_0based)
    assert len(derived_clauses_lrat) > 0, "No derived clauses"
    assert derived_clauses_lrat[-1] == [], f"Last clause is not empty: {derived_clauses_lrat[-1]}"

    all_clauses = orig_clauses_lrat + derived_clauses_lrat
    total_clauses = len(all_clauses)
    max_clause_id = total_clauses - 1
    max_lit = max((l for cl in all_clauses for l in cl), default=0)
    max_clause_len = max((len(cl) for cl in all_clauses), default=0)
    max_hints = max((len(hs) for hs in derived_hints_0based), default=0)
    total_hints = sum(len(hs) for hs in derived_hints_0based)

    bounds_ok = (
        (not has_rat)
        and (max_lit < 65536)
        and (max_clause_id < 1048575)
        and (max_hints <= 1024)
        and (max_clause_len <= 256)
        and (derived_clauses_lrat[-1] == [])
    )
    if not bounds_ok:
        return {
            "lrat_sim_ok": False,
            "bounds_ok": False,
            "has_rat": has_rat,
            "max_lit": max_lit,
            "max_clause_id": max_clause_id,
            "max_hints": max_hints,
            "max_clause_len": max_clause_len,
            "total_hints": total_hints,
        }

    G = [pack_clause(cl) for cl in all_clauses]
    ps = [pack_hints(hs) for hs in derived_hints_0based]

    # Verify round-trip unpack
    for idx, cl in enumerate(all_clauses):
        assert unpack_clause(G[idx]) == cl, f"Unpack mismatch at clause {idx}"

    ok = checkR(G, len(orig_clauses_lrat), ps)
    return {
        "lrat_sim_ok": ok,
        "bounds_ok": True,
        "has_rat": has_rat,
        "max_lit": max_lit,
        "max_clause_id": max_clause_id,
        "max_hints": max_hints,
        "max_clause_len": max_clause_len,
        "total_hints": total_hints,
        "num_orig": len(orig_clauses_lrat),
        "num_derived": len(derived_clauses_lrat),
        "total_clauses": total_clauses,
    }


# ==================== CNF Builder with Rich Semantic Metadata ====================

class CNFBuilder:
    """Tracks Boolean variables and original clauses with semantic tags for pruning & Lean export."""

    def __init__(self) -> None:
        self.var_to_id: dict[tuple[Any, ...], int] = {}
        self.id_to_var: list[tuple[Any, ...]] = [()]  # 1-indexed
        self.clauses: list[list[int]] = []  # DIMACS signed literals
        self.clause_kinds: list[str] = []
        self.clause_meta: list[Any] = []
        self._seen: set[tuple[int, ...]] = set()

    def var(self, key: tuple[Any, ...]) -> int:
        vid = self.var_to_id.get(key)
        if vid is None:
            vid = len(self.id_to_var)
            self.var_to_id[key] = vid
            self.id_to_var.append(key)
        return vid

    def add_clause(self, lits: list[int], kind: str, meta: Any = None, dedup: bool = True) -> int | None:
        # Deduplicate literals in-order and drop tautologies
        seen_l: set[int] = set()
        clean: list[int] = []
        for l in lits:
            assert l != 0
            if -l in seen_l:
                return None  # tautology
            if l not in seen_l:
                seen_l.add(l)
                clean.append(l)
        if dedup:
            ck = tuple(sorted(clean))
            if ck in self._seen:
                return None
            self._seen.add(ck)
        idx = len(self.clauses)
        self.clauses.append(clean)
        self.clause_kinds.append(kind)
        self.clause_meta.append(meta)
        return idx

    @property
    def num_vars(self) -> int:
        return len(self.id_to_var) - 1


# ==================== CaDiCaL Runner & LRAT Parser / Trimmer ====================

def write_dimacs(path: Path, num_vars: int, clauses: list[list[int]]) -> None:
    lines = [f"p cnf {num_vars} {len(clauses)}\n"]
    for cl in clauses:
        lines.append(" ".join(str(l) for l in cl) + " 0\n")
    path.write_text("".join(lines), encoding="ascii")


def run_cadical_lrat(
    num_vars: int,
    clauses: list[list[int]],
    extra_flags: list[str] | None = None,
    timeout_s: int = 300,
) -> tuple[dict[int, tuple[list[int], list[int]]], int, bool, float]:
    """
    Run bundled CaDiCaL with pure RUP-only flags and parse the ASCII LRAT proof.
    Returns: (derived_map: cid -> (dimacs_lits, hints_1based), empty_cid, has_rat, elapsed_s).
    """
    assert CADICAL_EXE.exists(), f"Missing cadical.exe at {CADICAL_EXE}"
    t0 = time.time()
    with tempfile.TemporaryDirectory(prefix="durer_lrat_") as td:
        td_p = Path(td)
        cnf_p = td_p / "inst.cnf"
        lrat_p = td_p / "proof.lrat"
        write_dimacs(cnf_p, num_vars, clauses)
        cmd = [str(CADICAL_EXE)] + CADICAL_RUP_FLAGS + (extra_flags or []) + [str(cnf_p), str(lrat_p)]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout_s)
        # CaDiCaL returns 20 for UNSAT, 10 for SAT
        if proc.returncode != 20:
            raise RuntimeError(
                f"CaDiCaL returned exit code {proc.returncode} (expected 20 UNSAT).\n"
                f"stdout tail: {proc.stdout[-800:]}\nstderr tail: {proc.stderr[-800:]}"
            )
        derived: dict[int, tuple[list[int], list[int]]] = {}
        empty_cid = -1
        has_rat = False
        with lrat_p.open("r", encoding="ascii") as f:
            for line in f:
                toks = line.split()
                if not toks:
                    continue
                if len(toks) >= 2 and toks[1] == "d":
                    continue
                cid = int(toks[0])
                # Split at first '0' -> lits, then hints up to second '0'
                z1 = toks.index("0", 1)
                lits = [int(x) for x in toks[1:z1]]
                z2 = toks.index("0", z1 + 1)
                hints = [int(x) for x in toks[z1 + 1 : z2]]
                if any(h < 0 for h in hints):
                    has_rat = True
                derived[cid] = (lits, hints)
                if len(lits) == 0 and empty_cid == -1:
                    empty_cid = cid
        assert empty_cid != -1, "LRAT proof contains no empty clause!"
        return derived, empty_cid, has_rat, time.time() - t0


def _trim_single_step_hints(
    clause_lits: list[int],
    hints_1based: list[int],
    clause_db: dict[int, list[int]],
) -> list[int]:
    """
    Exact backward dependency trim of a single RUP step's hint list!
    Simulates forward unit propagation recording which hint produced each literal,
    then walks backward from the conflict clause to drop any unused hints.
    """
    assigned: set[int] = {-l for l in clause_lits}
    reason: dict[int, int] = {}  # lit -> hint_idx in hints_1based (or -1 for assumed negation)
    for l in clause_lits:
        reason[-l] = -1

    used_in_step: list[tuple[int, list[int]]] = []  # (hint_cid, falsified_lits_in_hint)
    conflict_idx = -1
    for hi, hcid in enumerate(hints_1based):
        hcl = clause_db[hcid]
        unass = []
        falsified_by = []
        sat = False
        for l in hcl:
            if l in assigned:
                sat = True
                break
            elif -l in assigned:
                falsified_by.append(-l)
            else:
                unass.append(l)
        if sat:
            used_in_step.append((hcid, []))
            continue
        if len(unass) == 0:
            used_in_step.append((hcid, falsified_by))
            conflict_idx = hi
            break
        if len(unass) == 1:
            ul = unass[0]
            assigned.add(ul)
            reason[ul] = hi
            used_in_step.append((hcid, falsified_by))
        else:
            # Should never happen for valid RUP; fall back to original hints
            return hints_1based

    if conflict_idx == -1:
        return hints_1based

    needed_hi: set[int] = {conflict_idx}
    stack = [conflict_idx]
    while stack:
        hi = stack.pop()
        _, fals_lits = used_in_step[hi]
        for fl in fals_lits:
            r = reason.get(fl, -1)
            if r >= 0 and r not in needed_hi:
                needed_hi.add(r)
                stack.append(r)

    return [hints_1based[hi] for hi in sorted(needed_hi)]


def trim_lrat_core(
    num_orig: int,
    orig_clauses: list[list[int]],
    derived: dict[int, tuple[list[int], list[int]]],
    empty_cid: int,
    trim_step_hints: bool = True,
) -> tuple[list[int], list[tuple[int, list[int], list[int]]]]:
    """
    Backward core trim from `empty_cid`.
    Returns:
      - used_orig_0based: sorted list of 0-based indices into `orig_clauses`
      - used_derived: topologically ordered list of (old_cid, dimacs_lits, hints_1based_trimmed)
    """
    # Build full clause lookup for single-step hint trimming
    clause_db: dict[int, list[int]] = {i + 1: cl for i, cl in enumerate(orig_clauses)}
    for cid, (lits, _) in derived.items():
        clause_db[cid] = lits

    # Iterative backward reachability + single-step hint trim (2 rounds catches cascaded hint drops!)
    cur_hints: dict[int, list[int]] = {cid: hs for cid, (_, hs) in derived.items()}
    for rnd in range(2 if trim_step_hints else 1):
        needed: set[int] = {empty_cid}
        q = deque([empty_cid])
        while q:
            cid = q.popleft()
            if cid <= num_orig:
                continue
            lits, _ = derived[cid]
            hs = cur_hints[cid]
            if trim_step_hints and rnd == 0:
                hs = _trim_single_step_hints(lits, hs, clause_db)
                cur_hints[cid] = hs
            for h in hs:
                if h not in needed:
                    needed.add(h)
                    q.append(h)

    used_orig_0based = sorted(cid - 1 for cid in needed if cid <= num_orig)
    used_derived_cids = sorted(cid for cid in needed if cid > num_orig)
    # Note: CaDiCaL LRAT derived CIDs are strictly increasing in derivation order,
    # and every hint references a strictly smaller CID, so sorted order is valid topological order!
    used_derived = [(cid, derived[cid][0], cur_hints[cid]) for cid in used_derived_cids]
    assert used_derived[-1][0] == empty_cid and used_derived[-1][1] == []
    return used_orig_0based, used_derived


def compact_and_pack_proof(
    orig_clauses: list[list[int]],
    orig_kinds: list[str],
    orig_meta: list[Any],
    id_to_var: list[tuple[Any, ...]],
    used_orig_0based: list[int],
    used_derived: list[tuple[int, list[int], list[int]]],
    has_rat: bool,
) -> dict[str, Any]:
    """
    Prune variables to ONLY those appearing in kept original clauses,
    sort kept original clauses cleanly (structural first, then overlap by kind),
    renumber everything densely (vars 1..V, clauses 0..C-1), and verify with `verify_packed_lrat`!
    """
    # 1. Determine used variables from kept original clauses (and verify derived use subset)
    used_var_old: set[int] = set()
    for idx in used_orig_0based:
        for l in orig_clauses[idx]:
            used_var_old.add(abs(l))
    for _, lits, _ in used_derived:
        for l in lits:
            used_var_old.add(abs(l))

    # Deterministic variable ordering: group by tag ("P", "D", "R1", "PA", "FA", ...) then tuple
    tag_order = {"P": 0, "D": 1, "R1": 2, "PA": 3, "FA": 4}
    sorted_old_vars = sorted(
        used_var_old,
        key=lambda v: (tag_order.get(id_to_var[v][0] if id_to_var[v] else "", 9), id_to_var[v]),
    )
    old_to_new_var = {old_v: new_v for new_v, old_v in enumerate(sorted_old_vars, start=1)}
    var_table = [list(id_to_var[old_v]) for old_v in sorted_old_vars]

    def remap_clause_lrat(dimacs_cl: list[int]) -> list[int]:
        out = []
        seen = set()
        for d in dimacs_cl:
            nv = old_to_new_var[abs(d)]
            ll = 2 * nv + (0 if d > 0 else 1)
            if ll not in seen:
                seen.add(ll)
                out.append(ll)
        return out

    # 2. Sort kept original clauses: structural first, then overlap kinds
    def orig_sort_key(old_idx: int) -> tuple[int, str, int]:
        k = orig_kinds[old_idx]
        is_struct = 0 if k.startswith("struct") else 1
        return (is_struct, k, old_idx)

    ordered_orig = sorted(used_orig_0based, key=orig_sort_key)

    # Map old 1-based CID -> new 0-based CID
    old_cid_to_new: dict[int, int] = {}
    new_orig_lrat: list[list[int]] = []
    new_orig_kinds: list[str] = []
    new_orig_meta: list[Any] = []
    for new_cid, old_idx in enumerate(ordered_orig):
        old_cid_to_new[old_idx + 1] = new_cid
        new_orig_lrat.append(remap_clause_lrat(orig_clauses[old_idx]))
        new_orig_kinds.append(orig_kinds[old_idx])
        new_orig_meta.append(orig_meta[old_idx])

    new_derived_lrat: list[list[int]] = []
    new_derived_hints: list[list[int]] = []
    for k_d, (old_cid, dimacs_lits, old_hints) in enumerate(used_derived):
        new_cid = len(new_orig_lrat) + k_d
        old_cid_to_new[old_cid] = new_cid
        new_derived_lrat.append(remap_clause_lrat(dimacs_lits))
        new_hints = [old_cid_to_new[h] for h in old_hints]
        assert all(nh < new_cid for nh in new_hints), f"Non-topological hint at {new_cid}: {new_hints}"
        new_derived_hints.append(new_hints)

    sim = verify_packed_lrat(new_orig_lrat, new_derived_lrat, new_derived_hints, has_rat=has_rat)
    if not sim["lrat_sim_ok"]:
        raise ValueError(f"Independent Durer.Lrat simulator FAILED! {sim}")

    # Count original clauses by kind
    kind_counts: dict[str, int] = {}
    for k in new_orig_kinds:
        kind_counts[k] = kind_counts.get(k, 0) + 1
    num_struct = sum(v for k, v in kind_counts.items() if k.startswith("struct"))
    num_overlap = len(new_orig_lrat) - num_struct

    return {
        "num_vars": len(sorted_old_vars),
        "var_table": var_table,
        "used_orig_clauses": len(new_orig_lrat),
        "used_struct_clauses": num_struct,
        "used_overlap_clauses": num_overlap,
        "orig_kind_counts": kind_counts,
        "used_derived_clauses": len(new_derived_lrat),
        "total_clauses": sim["total_clauses"],
        "total_hints": sim["total_hints"],
        "max_hints": sim["max_hints"],
        "max_clause_len": sim["max_clause_len"],
        "max_lit": sim["max_lit"],
        "max_clause_id": sim["max_clause_id"],
        "has_rat": has_rat,
        "lrat_sim_ok": sim["lrat_sim_ok"],
        "est_lean_kernel_s": round(sim["total_hints"] / 100000.0 * 7.5, 2),
        # Compact payload for Wave 3 Lean export:
        "orig_clauses_lrat": new_orig_lrat,
        "orig_kinds": new_orig_kinds,
        "orig_meta": new_orig_meta,
        "derived_clauses_lrat": new_derived_lrat,
        "derived_hints_0based": new_derived_hints,
    }


def multipass_trim_cnf(
    cnf: CNFBuilder,
    max_passes: int = 5,
    try_configs: bool = True,
    timeout_s: int = 300,
    label: str = "proof",
    verbose: bool = True,
) -> dict[str, Any]:
    """
    Multi-pass CaDiCaL RUP-only LRAT generation + backward core trimming + variable pruning!
    Pass 1 runs on the full CNF; subsequent passes re-solve ONLY the trimmed core clauses
    with compacted variables, and optionally try multiple CaDiCaL solver seeds/configs
    on the trimmed core to pick the SMALLEST `total_hints` proof!
    """
    t0 = time.time()
    cur_orig_idx = list(range(len(cnf.clauses)))
    best_proof: dict[str, Any] | None = None

    def solve_subset(subset_idx: list[int], extra_flags: list[str] | None = None) -> tuple[list[int], dict[str, Any] | None]:
        sub_clauses = [cnf.clauses[i] for i in subset_idx]
        # Dense variable renumbering for this subset
        used_v = sorted({abs(l) for cl in sub_clauses for l in cl})
        vmap = {old_v: nv for nv, old_v in enumerate(used_v, start=1)}
        inv_v = [()] + [cnf.id_to_var[old_v] for old_v in used_v]
        ren_clauses = [[(vmap[abs(l)] if l > 0 else -vmap[abs(l)]) for l in cl] for cl in sub_clauses]
        sub_kinds = [cnf.clause_kinds[i] for i in subset_idx]
        sub_meta = [cnf.clause_meta[i] for i in subset_idx]

        derived, empty_cid, has_rat, dt = run_cadical_lrat(
            len(used_v), ren_clauses, extra_flags=extra_flags, timeout_s=timeout_s
        )
        assert not has_rat, f"[{label}] CaDiCaL produced RAT steps!"
        used_local, used_der = trim_lrat_core(len(ren_clauses), ren_clauses, derived, empty_cid, trim_step_hints=True)
        kept_global_idx = [subset_idx[i] for i in used_local]
        try:
            proof = compact_and_pack_proof(
                ren_clauses, sub_kinds, sub_meta, inv_v, used_local, used_der, has_rat=has_rat
            )
        except ValueError as e:
            if verbose:
                print(f"    [{label}] candidate skipped (bounds): {e}", flush=True)
            return kept_global_idx, None
        return kept_global_idx, proof

    best_subset_idx = list(cur_orig_idx)
    struct_all_idx = [i for i in range(len(cnf.clauses)) if cnf.clause_kinds[i].startswith("struct")]

    for p in range(1, max_passes + 1):
        kept_idx, proof = solve_subset(cur_orig_idx)
        if proof is not None:
            if verbose:
                print(
                    f"    [{label}] pass {p}: vars={proof['num_vars']:,}, orig={proof['used_orig_clauses']:,} "
                    f"(struct={proof['used_struct_clauses']:,}, ovl={proof['used_overlap_clauses']:,}), "
                    f"der={proof['used_derived_clauses']:,}, hints={proof['total_hints']:,}, "
                    f"max_h={proof['max_hints']}, max_len={proof['max_clause_len']}",
                    flush=True,
                )
            if best_proof is None or proof["total_hints"] < best_proof["total_hints"]:
                best_proof = proof
                best_subset_idx = list(kept_idx)
            # If pass p blew up hints > 1.8x best, stop shrinking structural clauses!
            if p >= 2 and proof["total_hints"] > best_proof["total_hints"] * 1.8:
                break
        if len(kept_idx) == len(cur_orig_idx) and p >= 2:
            cur_orig_idx = kept_idx
            break
        cur_orig_idx = kept_idx

    # Also test keeping ALL structural clauses + ONLY trimmed overlap clauses (prevents propagation blowup!)
    if best_proof is not None and best_proof["total_hints"] > 100000:
        kept_ovl_only = [i for i in best_subset_idx if not cnf.clause_kinds[i].startswith("struct")]
        ovl_trimmed_subset = sorted(set(struct_all_idx) | set(kept_ovl_only))
        for cfg in (None, ["--seed=2", "--inprocessing=false"], ["--seed=3", "--rephase=false", "--restartint=10"]):
            try:
                kept_o, proof_o = solve_subset(ovl_trimmed_subset, extra_flags=cfg)
                if proof_o is not None and proof_o["total_hints"] < best_proof["total_hints"]:
                    if verbose:
                        print(
                            f"    [{label}] ovl-trim {cfg}: IMPROVED hints {best_proof['total_hints']:,} -> {proof_o['total_hints']:,} "
                            f"(vars={proof_o['num_vars']:,}, orig={proof_o['used_orig_clauses']:,}, der={proof_o['used_derived_clauses']:,})",
                            flush=True,
                        )
                    best_proof = proof_o
                    best_subset_idx = kept_o
            except Exception:
                pass

    # Try alternative CaDiCaL configs on the tightest core to squeeze even fewer hints!
    if try_configs and best_proof is not None and best_proof["total_hints"] > 500:
        alt_configs = [
            ["--seed=1", "--walk=false"],
            ["--seed=2", "--inprocessing=false"],
            ["--seed=3", "--rephase=false", "--restartint=10"],
        ]
        for cfg in alt_configs:
            try:
                kept_idx2, proof2 = solve_subset(best_subset_idx, extra_flags=cfg)
                if proof2 is not None and proof2["total_hints"] < best_proof["total_hints"]:
                    if verbose:
                        print(
                            f"    [{label}] alt {cfg}: IMPROVED hints {best_proof['total_hints']:,} -> {proof2['total_hints']:,} "
                            f"(vars={proof2['num_vars']:,}, orig={proof2['used_orig_clauses']:,}, der={proof2['used_derived_clauses']:,})",
                            flush=True,
                        )
                    best_proof = proof2
                    best_subset_idx = kept_idx2
            except Exception:
                pass

    assert best_proof is not None and best_proof["lrat_sim_ok"], f"[{label}] No valid bounded RUP LRAT proof found!"
    best_proof["trim_time_s"] = round(time.time() - t0, 2)
    return best_proof


def estimate_lean_replay_s(total_hints: int) -> float:
    return round(total_hints / 100000.0 * 7.5, 2)
