"""Generate `Durer.Champions.Lens87ZeroDeg3` Lean 4 formalization.

Formalizes the all-time smallest closed 3D zero-degree-3 counterexample to Dürer's conjecture
(`V = 87, E = 255, F = 170, min_deg = 4`, 2-cap lens with `28v/51f` top cap `C_+` and `62v/119f`
bottom cap `C_-` sharing rim `{0, 1, 2}`), using the 8.43x DAG-compressed 5-case pure-RUP LRAT:
- `Top` (`C+_1p`, 28v/51f, 238,842 hints)
- `Bot/K1` (28v/51f sub-cap of `C_-`, 205,678 hints) + `Bot/K2` (28v/51f sub-cap of `C_-`, 168,898 hints)
- `Bot/EmbedCert` (proves `C-_1p` in 0 hints via `bot_hasNoNet_1p_of_two_disjoint_subcaps` + provides
  2-piece sub-cap entry lemmas for `AB`, `BC`, `CA`)
- `Bot/AB` (205,120 hints), `Bot/BC` (186,173 hints), `Bot/CA` (140,304 hints)
- `MeshData` + `PolyCert0..9` (10 slices of 17 faces each) + `PolytopeCert`
- Top-level `Durer/Champions/Lens87ZeroDeg3.lean` exporting:
  1. `lens87_zerodeg3_counterexample`
  2. `not_durerConjecture_by_lens87`
  3. `not_strongFlatDurer_by_lens87`
"""

import json
import math
import os
from collections import deque
from fractions import Fraction

from asym_lean_gen import (
    build_ctree_expr,
    build_ctree_from_names,
    ccw_fan_spokes,
    compute_cap_combinatorics,
    compute_grads_kappas,
    det2_0_frac,
    emit_cap_modules,
    orient_faces_ccw,
    pack_clause,
    pack_hints,
    rawrat_lit,
    write_if_changed,
)

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
LEAN_DIR = os.path.join(ROOT, "lean")
CHAMP_DIR = os.path.join(LEAN_DIR, "Durer", "Champions", "Lens87ZeroDeg3")
CHAMP_JSON = os.path.join(
    ROOT, "examples", "champions", "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json"
)
DAG_JSON = os.path.join(LEAN_DIR, "scripts", "out", "lens87_asymptotic_5cases_dag_lrat.json")


def compute_dual_tree_for_tris(tris: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    m = len(tris)
    edge_to_faces: dict[tuple[int, int], list[int]] = {}
    for fi, (a, b, c) in enumerate(tris):
        for u, v in ((a, b), (b, c), (c, a)):
            e = (min(u, v), max(u, v))
            edge_to_faces.setdefault(e, []).append(fi)
    adj = [[] for _ in range(m)]
    for _, fs in edge_to_faces.items():
        if len(fs) == 2:
            adj[fs[0]].append(fs[1])
            adj[fs[1]].append(fs[0])
    par = [0] * m
    dep = [-1] * m
    dep[0] = 0
    q = deque([0])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dep[v] == -1:
                dep[v] = dep[u] + 1
                par[v] = u
                q.append(v)
    assert all(d >= 0 for d in dep), "Dual graph not connected!"
    return [(par[i], dep[i]) for i in range(m)]


def find_rim_faces(faces: list[tuple[int, int, int]]) -> list[int]:
    """Return [rimFace 0, rimFace 1, rimFace 2] for rim edges (0,1), (1,2), (0,2)."""
    rim_edges = [(0, 1), (1, 2), (0, 2)]
    out = []
    for a, b in rim_edges:
        hits = [fi for fi, f in enumerate(faces) if a in f and b in f]
        assert len(hits) == 1, f"Expected unique rim face for {(a, b)}, got {hits}"
        out.append(hits[0])
    return out


def find_face_embedding(
    sub_faces: list[tuple[int, int, int]],
    bot_faces: list[tuple[int, int, int]],
    vmap: list[int],
) -> list[int]:
    """Map each sub-cap face index to its cyclically-matching bottom-cap face index."""
    bot_cyc: dict[tuple[int, int, int], int] = {}
    for bi, (a, b, c) in enumerate(bot_faces):
        bot_cyc[(a, b, c)] = bi
        bot_cyc[(b, c, a)] = bi
        bot_cyc[(c, a, b)] = bi
    out = []
    for a, b, c in sub_faces:
        key = (vmap[a], vmap[b], vmap[c])
        assert key in bot_cyc, f"Sub-cap face {(a, b, c)} -> {key} not found in bot_faces!"
        out.append(bot_cyc[key])
    assert len(set(out)) == len(out)
    return out


def emit_subwit_module(out_dir: str, mod_prefix: str, namespace: str, proof: dict, orig_shards: list, replay_shards: list) -> str:
    n_orig = len(proof["orig_clauses_lrat"])
    lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {mod_prefix}.Data",
        f"public import {mod_prefix}.GeomCert",
        f"public import {mod_prefix}.Clauses",
    ]
    for sname, _, _, _ in orig_shards:
        lines.append(f"public import {mod_prefix}.{sname}")
    for ri in range(len(replay_shards)):
        lines.append(f"public import {mod_prefix}.Replay{ri}")
    lines.extend([
        "",
        "public section",
        "",
        f"namespace {namespace}",
        "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge",
        "",
        "theorem hSubWit :",
        "    ∀ par : Fin capAC.C.n → Fin capAC.C.n, capAC.C.IsRimForest par →",
        "      (∃ x : Fin capAC.C.n, capAC.C.nRim ≤ x.val ∧ 0 < capAC.edgeScoreLin par x) ∨",
        "      (∃ spec : capAC.VertexFanSpec, spec.HasOverlapCone par) := by",
        "  apply exists_overlap_of_chunked_lrat capAC",
        "    (valOfAsymForest capC capFanSpecs capVarOf) clauseDB nOrig nTotal (by decide)",
        "  · intro par hrim hnoA hnoB j hj",
        f"    have hnOrig : nOrig = {n_orig} := rfl",
        "    have hsc_pos : 0 < capEdgeScale := by decide",
        "    have hchunk := checkOrigRange_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)",
        "      (C := capC) (PR := capPR) (ZR := capZR)",
        "      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)",
        "      capGradR capNbrs capLeftF capKapR capKapDen capFanSpecs capVarOf capEdgeWLo clauseDB",
        "      hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs hrim hnoA hnoB",
    ])
    for oi, (_, start, count, _) in enumerate(orig_shards):
        end = start + count
        if oi + 1 < len(orig_shards):
            lines.append(f"    by_cases h{oi} : j < {end}")
            lines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) h{oi}")
        else:
            lines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) (by omega)")
    lines.append("  · intro ν h0")
    for ri in range(len(replay_shards)):
        prev = "h0" if ri == 0 else f"hr{ri - 1}"
        lines.append(f"    have hr{ri} := hReplay_{ri} ν {prev}")
    lines.append(f"    exact hr{len(replay_shards) - 1}")
    lines.append("  · exact hEmptyClause")
    lines.extend(["", f"end {namespace}", "", "end"])
    write_if_changed(os.path.join(out_dir, "SubWit.lean"), "\n".join(lines) + "\n")
    return f"{mod_prefix}.SubWit"


def compute_orig_and_replay_shard_meta(proof: dict, max_hints_per_shard: int = 12000):
    """Match asym_lean_gen.py's exact shard partitioning so SubWit.lean imports match."""
    n_orig = len(proof["orig_clauses_lrat"])
    orig_kinds = proof["orig_kinds"]

    def _clause_cost(i: int) -> int:
        k = orig_kinds[i]
        if k.startswith("ovl_"):
            return 10
        if k == "struct_P_alo" or k.startswith("lemma_"):
            return 12
        return 1

    sub_ranges = []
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

    orig_shards = []
    subs_per_file = 6
    for oi, si0 in enumerate(range(0, len(sub_ranges), subs_per_file)):
        group = sub_ranges[si0:si0 + subs_per_file]
        start = group[0][0]
        count = sum(c for _, c in group)
        orig_shards.append((f"OrigCert{oi}", start, count, group))

    deriv_hints = proof["derived_hints_0based"]
    replay_shards = []
    cur_start = n_orig
    cur_packed = []
    cur_hint_sum = 0
    for hs in deriv_hints:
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
    return orig_shards, replay_shards


def emit_bot_shared_geom(
    bot_dir: str,
    n: int,
    n_rim: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    Z: list[Fraction],
) -> tuple[list[str], list[tuple[int, int]], list[list[int]], dict[tuple[int, int], int], list[Fraction]]:
    """Emit shared `Bot/Data.lean` and `Bot/GeomCert.lean` ONCE for the 62v/119f bottom cap."""
    os.makedirs(bot_dir, exist_ok=True)
    int_edges, nbrs, leftF, rim_par, rim_dep, dual_par, dual_dep = compute_cap_combinatorics(n, n_rim, faces)
    grads, kaps, kap_dens = compute_grads_kappas(n, n_rim, faces, P, Z, nbrs, leftF)
    n_faces = len(faces)
    ns = "Durer.Champions.Lens87ZeroDeg3.Bot"
    mp = ns

    data_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        "",
        "public section",
        "",
        f"namespace {ns}",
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
        f"  have hmem : ∀ {{v : Fin {n}}} {{f : Fin {n} × Fin {n} × Fin {n}}},",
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
    data_lines.extend(["", f"end {ns}", "", "end"])
    write_if_changed(os.path.join(bot_dir, "Data.lean"), "\n".join(data_lines) + "\n")

    geom_lines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge",
        f"public import {mp}.Data",
        "",
        "public section",
        "",
        f"namespace {ns}",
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
        "@[expose] noncomputable def capAC : AsymptoticCap :=",
        "  ofAnisoRatCap 1 1 (by decide) (by decide) capC capPR capZR hDen hDist hPos hFDist hShared hOpp",
        "",
        "lemma hGrad : checkGradsRaw capC capPR capZR capGradR = true := by decide +kernel",
        "lemma hNbrs : checkNbrs capC capNbrs = true := by decide +kernel",
        "lemma hLeftF : checkLeftF capC capNbrs capLeftF = true := by decide +kernel",
        "lemma hKap : checkKappasRaw capC capGradR capNbrs capLeftF capKapR capKapDen = true := by decide +kernel",
        "",
        f"end {ns}",
        "",
        "end",
    ]
    write_if_changed(os.path.join(bot_dir, "GeomCert.lean"), "\n".join(geom_lines) + "\n")
    return [f"{mp}.Data", f"{mp}.GeomCert"], int_edges, nbrs, leftF, kaps


def reconstruct_fan_specs_2p(
    n: int,
    n_rim: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    nbrs: list[list[int]],
    leftF: dict[tuple[int, int], int],
    proof: dict,
    r2: int,
):
    vt = proof["var_table"]
    fan_keys = sorted({(int(e[1]), int(e[2]), int(e[3])) for e in vt if e[0] in ("PA", "FA")})
    if not fan_keys:
        return [], {}
    fan_index = {fk: idx for idx, fk in enumerate(fan_keys)}
    arc_must_in = {fk: set() for fk in fan_keys}
    arc_must_out = {fk: set() for fk in fan_keys}
    fan_clauses = {fk: [] for fk in fan_keys}

    for cl, knd in zip(proof["orig_clauses_lrat"], proof["orig_kinds"]):
        dec = [(l % 2 == 0, vt[l // 2 - 1]) for l in cl]
        if knd == "struct_PA_pos":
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
        elif knd == "ovl_fan2":
            fk = (int(dec[0][1][1]), int(dec[0][1][2]), int(dec[0][1][3]))
            assert dec[1][0] and dec[1][1][0] == "FA" and int(dec[1][1][4]) == r2
            ins = [int(v[4]) for pos, v in dec[2:] if not pos]
            outs = [int(v[4]) for pos, v in dec[2:] if pos]
            fan_clauses[fk].append((ins, outs))

    def succ_in_face(f, v):
        return f[1] if f[0] == v else (f[2] if f[1] == v else f[0])

    def pred_in_face(f, v):
        return f[2] if f[0] == v else (f[0] if f[1] == v else f[1])

    specs = []
    for fk in fan_keys:
        v, q1, q2 = fk
        cyc = ccw_fan_spokes(v, nbrs, leftF, faces)
        d = len(cyc)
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
            if not all(leftF[(v, arc[k])] == leftF[(arc[k + 1], v)] for k in range(len(arc) - 1)):
                continue
            rays = [
                (P[succ_in_face(faces[fB], v)][0] - P[v][0], P[succ_in_face(faces[fB], v)][1] - P[v][1]),
                (P[pred_in_face(faces[fB], v)][0] - P[v][0], P[pred_in_face(faces[fB], v)][1] - P[v][1]),
                (P[v][0] - P[succ_in_face(faces[fA], v)][0], P[v][1] - P[succ_in_face(faces[fA], v)][1]),
                (P[v][0] - P[pred_in_face(faces[fA], v)][0], P[v][1] - P[pred_in_face(faces[fA], v)][1]),
            ]
            best_pair = None
            for r1_idx in range(4):
                for r2_idx in range(4):
                    ray1, ray2 = rays[r1_idx], rays[r2_idx]
                    if det2_0_frac(ray1, ray2) <= 0:
                        continue
                    c1_ex = [Fraction(0)] * n
                    c2_ex = [Fraction(0)] * n
                    for z in range(n_rim, n):
                        if z == v:
                            continue
                        dx, dy = P[z][0] - P[v][0], P[z][1] - P[v][1]
                        c1_ex[z] = kaps[z] * (ray1[0] * dx + ray1[1] * dy)
                        c2_ex[z] = -kaps[z] * (ray2[0] * dx + ray2[1] * dy)
                    min_margin = Fraction(10**18)
                    ok_all = True
                    for ins, outs in fan_clauses[fk]:
                        if set(ins) & set(outs):
                            continue
                        s1 = sum(c1_ex[z] if z in ins else (Fraction(0) if z in outs else min(Fraction(0), c1_ex[z])) for z in range(n_rim, n) if z != v)
                        s2 = sum(c2_ex[z] if z in ins else (Fraction(0) if z in outs else min(Fraction(0), c2_ex[z])) for z in range(n_rim, n) if z != v)
                        if s1 <= 0 or s2 <= 0:
                            ok_all = False
                            break
                        min_margin = min(min_margin, s1, s2)
                    if ok_all and (best_pair is None or min_margin > best_pair[0]):
                        best_pair = (min_margin, r1_idx, r2_idx, c1_ex, c2_ex)
            if best_pair is not None:
                found = (arc, rest, fB, fA, best_pair)
                break
        assert found is not None, f"Failed to reconstruct 2p FanSpecData for {fk}"
        arc, rest, fB, fA, (_, r1_idx, r2_idx, c1_ex, c2_ex) = found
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
            "key": fk, "v": v, "fB": fB, "fA": fA, "arc": arc, "rest": rest,
            "r1Idx": r1_idx, "r2Idx": r2_idx, "fanScale": fan_scale, "c1Lo": c1_lo, "c2Lo": c2_lo,
        })
    return specs, fan_index


def compute_edge_w_lo_2p(
    n: int,
    n_rim: int,
    P: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    proof: dict,
    r2: int,
):
    vt = proof["var_table"]
    edge_clauses: dict[tuple[int, int], list[tuple[list[int], list[int]]]] = {}
    for cl, knd in zip(proof["orig_clauses_lrat"], proof["orig_kinds"]):
        if knd == "ovl_edge2":
            dec = [(l % 2 == 0, vt[l // 2 - 1]) for l in cl]
            assert not dec[0][0] and dec[0][1][0] == "P"
            x, y = int(dec[0][1][1]), int(dec[0][1][2])
            assert dec[1][0] and dec[1][1][0] == "D" and int(dec[1][1][1]) == r2 and int(dec[1][1][2]) == x
            ins = [int(v[1]) for pos, v in dec[2:] if not pos]
            outs = [int(v[1]) for pos, v in dec[2:] if pos]
            edge_clauses.setdefault((x, y), []).append((ins, outs))

    edge_scale = 10**12
    while True:
        p_scale = max(10**18, edge_scale * 10**6)
        kap_scale = max(10**18, edge_scale * 10**6)
        px = [math.floor(P[v][0] * p_scale) for v in range(n)]
        py = [math.floor(P[v][1] * p_scale) for v in range(n)]
        kap = [math.floor(kaps[v] * kap_scale) if v >= n_rim else 0 for v in range(n)]
        denom = kap_scale * p_scale * p_scale
        lo_table = {}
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
                dot0 = dzx * dxy + ez * ey
                dot_err = (abs(dzx) + adxy + 1) + (abs(ez) + aey + 1)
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
        assert edge_scale <= 10**150, "Failed to find 2p edgeScale!"
    return p_scale, kap_scale, edge_scale, px, py, kap, lo_table


def verify_all_orig_clauses_2p_py(
    n: int,
    r1: int,
    r2: int,
    r3: int,
    nbrs: list[list[int]],
    fan_specs: list[dict],
    fan_index: dict,
    lo_table: dict[tuple[int, int], list[int]],
    subcap_edges: list[list[tuple[int, int]]],
    proof: dict,
):
    """Exact Python mirror of `checkOrigClauseAuto2` — guarantees 100% pass BEFORE emitting Lean!"""
    vt = proof["var_table"]
    nbrs_set = [set(nb) for nb in nbrs]
    fan_arcs = [set(fs["arc"]) for fs in fan_specs]

    def dec_lit(l: int):
        pos = (l % 2 == 0)
        vid = l // 2
        if vid < 1 or vid > len(vt):
            return (pos, None)
        e = vt[vid - 1]
        if e[0] == "P": return (pos, ("P", int(e[1]), int(e[2])))
        if e[0] == "D": return (pos, ("D", int(e[1]), int(e[2])))
        if e[0] == "PA": return (pos, ("PA", fan_index[(int(e[1]), int(e[2]), int(e[3]))]))
        if e[0] == "FA": return (pos, ("FA", fan_index[(int(e[1]), int(e[2]), int(e[3]))], int(e[4])))
        if e[0] == "R1": return (pos, ("R1", int(e[1])))
        return (pos, None)

    for ci, (cl, knd) in enumerate(zip(proof["orig_clauses_lrat"], proof["orig_kinds"])):
        assert len(cl) >= 1
        p0, v0 = dec_lit(cl[0])
        rest_dec = [dec_lit(l) for l in cl[1:]]
        ok = False
        if p0 and v0 is not None and v0[0] == "R1":
            ok = (len(rest_dec) == 0 and v0[1] == r2)
        elif (not p0) and v0 is not None and v0[0] == "D":
            if len(rest_dec) == 1:
                p1, v1 = rest_dec[0]
                ok = (not p1) and v1 is not None and v1[0] == "D" and v0[1] != v0[2] and v0[1] == v1[2] and v0[2] == v1[1]
        elif p0 and v0 is not None and v0[0] == "P":
            z = v0[1]
            all_pos_p = {(dec_lit(l)[1][1], dec_lit(l)[1][2]) for l in cl if dec_lit(l)[0] and dec_lit(l)[1][0] == "P"}
            is_alo = (z != r1 and z != r3) and all((z, w) in all_pos_p for w in nbrs_set[z])
            is_sub = any(all(e in all_pos_p for e in edges) for edges in subcap_edges)
            ok = is_alo or is_sub
        elif p0 and v0 is not None and v0[0] == "PA":
            fi = v0[1]
            fs = fan_specs[fi]
            if len(rest_dec) >= 1:
                p1, v1 = rest_dec[0]
                if p1 and v1 is not None and v1[0] == "FA" and v1[1] == fi and v1[2] == r2:
                    ins, outs = [], []
                    tail_ok = True
                    for p, v in rest_dec[1:]:
                        if v is None or v[0] != "FA" or v[1] != fi:
                            tail_ok = False
                            break
                        (outs if p else ins).append(v[2])
                    if tail_ok:
                        if set(ins) & set(outs):
                            ok = True
                        else:
                            s1 = sum(fs["c1Lo"][z] if z in ins else (0 if z in outs else min(0, fs["c1Lo"][z])) for z in range(3, n) if z != fs["v"])
                            s2 = sum(fs["c2Lo"][z] if z in ins else (0 if z in outs else min(0, fs["c2Lo"][z])) for z in range(3, n) if z != fs["v"])
                            ok = (s1 > 0 and s2 > 0)
        elif (not p0) and v0 is not None and v0[0] == "P":
            z, w = v0[1], v0[2]
            z_act = (z != r1 and z != r3)
            w_root = (w == r1 or w == r3)
            is_struct = False
            if len(rest_dec) == 1:
                p1, v1 = rest_dec[0]
                if v1 is not None:
                    if not p1 and v1[0] == "P":
                        is_struct = (z == v1[1] and w != v1[2])
                    elif p1 and v1[0] == "D":
                        is_struct = (z_act and z == v1[1] and w == v1[2])
                    elif not p1 and v1[0] == "D":
                        is_struct = (w_root and z == v1[1] and v1[2] != z and v1[2] != r1 and v1[2] != r3)
                    elif p1 and v1[0] == "PA":
                        is_struct = (z == fan_specs[v1[1]]["v"] and w in fan_arcs[v1[1]])
                    elif not p1 and v1[0] == "PA":
                        is_struct = (z == fan_specs[v1[1]]["v"] and w not in fan_arcs[v1[1]])
                    elif p1 and v1[0] == "FA":
                        is_struct = (z_act and v1[2] == z and w == fan_specs[v1[1]]["v"] and z in fan_arcs[v1[1]])
                    elif not p1 and v1[0] == "FA":
                        is_struct = (z_act and v1[2] == z and ((w == fan_specs[v1[1]]["v"] and z not in fan_arcs[v1[1]]) or w_root))
                    elif p1 and v1[0] == "R1":
                        is_struct = (z_act and v1[1] == z and w == r1)
                    elif not p1 and v1[0] == "R1":
                        is_struct = (z_act and v1[1] == z and w == r3)
            elif len(rest_dec) == 2:
                (p1, v1), (p2, v2) = rest_dec
                if v1 is not None and v2 is not None:
                    if (not p1) and p2 and v1[0] == "D" and v2[0] == "D":
                        is_struct = z_act and v1[2] == v2[2] and ((v1[1] == w and v2[1] == z) or (v1[1] == z and v2[1] == w and z != v1[2]))
                    elif p1 and (not p2) and v1[0] == "D" and v2[0] == "D":
                        is_struct = z_act and v1[2] == v2[2] and ((v1[1] == z and v2[1] == w) or (v1[1] == w and v2[1] == z and z != v1[2]))
                    elif p1 and (not p2) and v1[0] == "FA" and v2[0] == "FA":
                        is_struct = z_act and v1[1] == v2[1] and w != fan_specs[v1[1]]["v"] and ((v1[2] == z and v2[2] == w) or (v1[2] == w and v2[2] == z))
                    elif (not p1) and p2 and v1[0] == "FA" and v2[0] == "FA":
                        is_struct = z_act and v1[1] == v2[1] and w != fan_specs[v1[1]]["v"] and ((v1[2] == w and v2[2] == z) or (v1[2] == z and v2[2] == w))
                    elif (not p1) and p2 and v1[0] == "R1" and v2[0] == "R1":
                        is_struct = z_act and ((v1[1] == w and v2[1] == z) or (v1[1] == z and v2[1] == w))
                    elif p1 and (not p2) and v1[0] == "R1" and v2[0] == "R1":
                        is_struct = z_act and ((v1[1] == z and v2[1] == w) or (v1[1] == w and v2[1] == z))
            if is_struct:
                ok = True
            elif z >= 3 and (z, w) in lo_table and len(rest_dec) >= 1:
                p1, v1 = rest_dec[0]
                if p1 and v1 is not None and v1[0] == "D" and v1[1] == r2 and v1[2] == z:
                    ins, outs = [], []
                    tail_ok = True
                    for p, v in rest_dec[1:]:
                        if v is None or v[0] != "D" or v[2] != z:
                            tail_ok = False
                            break
                        (outs if p else ins).append(v[1])
                    if tail_ok:
                        if set(ins) & set(outs):
                            ok = True
                        else:
                            ws = lo_table[(z, w)]
                            sc = sum(ws[u] if u in ins else (0 if u in outs else min(0, ws[u])) for u in range(3, n) if u != z)
                            ok = (sc > 0)
        assert ok, f"2p Clause {ci} ({knd}) failed Python checkOrigClauseAuto2! dec={[dec_lit(l) for l in cl]}"


def emit_2p_case_modules(
    case_name: str,
    r1: int,
    r2: int,
    r3: int,
    n: int,
    faces: list[tuple[int, int, int]],
    P: list[tuple[Fraction, Fraction]],
    kaps: list[Fraction],
    nbrs: list[list[int]],
    leftF: dict[tuple[int, int], int],
    k1_entry_edges: list[tuple[int, int]],
    k2_entry_edges: list[tuple[int, int]],
    proof: dict,
    max_hints_per_shard: int = 12000,
    clauses_per_file: int = 12000,
) -> list[str]:
    out_dir = os.path.join(CHAMP_DIR, "Bot", case_name)
    os.makedirs(out_dir, exist_ok=True)
    mp = f"Durer.Champions.Lens87ZeroDeg3.Bot.{case_name}"
    ns = mp
    bot_mp = "Durer.Champions.Lens87ZeroDeg3.Bot"

    fan_specs, fan_index = reconstruct_fan_specs_2p(n, 3, faces, P, kaps, nbrs, leftF, proof, r2)
    p_scale, kap_scale, edge_scale, px_arr, py_arr, kap_arr, lo_table = compute_edge_w_lo_2p(
        n, 3, P, kaps, proof, r2
    )
    verify_all_orig_clauses_2p_py(
        n, r1, r2, r3, nbrs, fan_specs, fan_index, lo_table, [k1_entry_edges, k2_entry_edges], proof
    )

    n_fans = len(fan_specs)
    build_order = []

    # 1. Vars.lean (edgeScale, edgeWLo, hEdgeW, fanSpecs, hFanSpecs, varOf, subCaps)
    vlines = [
        "module",
        "",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {bot_mp}.Data",
        f"public import {bot_mp}.GeomCert",
        f"public import {bot_mp}.EmbedCert",
        "",
        "public section",
        "",
        f"namespace {ns}",
        "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.Finite3DCapBridge Durer.AsymptoticCapBridge",
        f"open {bot_mp} (capC capPR capZR capGradR capKapR capKapDen capNbrs capLeftF capAC hDen hDist hPos hFDist hShared hOpp hGrad hNbrs hLeftF hKap)",
        "",
        f"@[expose] def r1 : Fin {n} := ⟨{r1}, by decide⟩",
        f"@[expose] def r2 : Fin {n} := ⟨{r2}, by decide⟩",
        f"@[expose] def r3 : Fin {n} := ⟨{r3}, by decide⟩",
        "",
        f"@[expose] def casePScale : ℕ := {p_scale}",
        f"@[expose] def caseKapScale : ℕ := {kap_scale}",
        f"@[expose] def caseEdgeScale : ℕ := {edge_scale}",
        "",
    ]
    for fname, arr in [("casePx", px_arr), ("casePy", py_arr), ("caseKap", kap_arr)]:
        vlines.append(f"@[expose] def {fname} (v : Fin {n}) : ℤ :=")
        vlines.append("  match v.val with")
        for v in range(n):
            vlines.append(f"  | {v} => {arr[v]}")
        vlines.append("  | _ => 0")
        vlines.append("")
    by_x: dict[int, list[tuple[int, list[int]]]] = {}
    for (x, y), ws in sorted(lo_table.items()):
        by_x.setdefault(x, []).append((y, ws))
    for x, ylist in sorted(by_x.items()):
        vlines.append(f"@[expose] def caseEdgeWLo_{x} (y : ℕ) : Option (List ℤ) :=")
        vlines.append("  match y with")
        for y, ws in ylist:
            vlines.append(f"  | {y} => some [{', '.join(str(w) for w in ws)}]")
        vlines.append("  | _ => none")
        vlines.append("")
    vlines.append(f"@[expose] def caseEdgeWLo (x y : Fin {n}) : Option (List ℤ) :=")
    vlines.append("  match x.val with")
    for x in sorted(by_x.keys()):
        vlines.append(f"  | {x} => caseEdgeWLo_{x} y.val")
    vlines.append("  | _ => none")
    vlines.append("")
    vlines.append(f"@[expose] def caseNFans : ℕ := {n_fans}")
    vlines.append("")
    if n_fans == 0:
        vlines.append("@[expose] def caseFanSpecs : Fin caseNFans → FanSpecData capC := fun fi => Fin.elim0 fi")
    else:
        vlines.append(f"@[expose] def caseFanSpecs (fi : Fin {n_fans}) : FanSpecData capC :=")
        vlines.append("  match fi.val with")
        first_lit = ""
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
                first_lit = spec_lit
            vlines.append(f"  | {fi} => {spec_lit}")
        vlines.append(f"  | _ => {first_lit}")
    vlines.append("")

    # varOf as BitTree (AsymVar2)
    vt = proof["var_table"]
    var_elems = ["none"]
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
        elif e[0] == "R1":
            var_elems.append(f"some (.varR1 ⟨{int(e[1])}, by decide⟩)")
        else:
            raise ValueError(f"Unknown 2p var: {e}")

    chunk_sz = 400
    v_parts = []
    for ci in range(0, len(var_elems), chunk_sz):
        part = var_elems[ci:ci + chunk_sz]
        pname = f"caseVarList_{ci // chunk_sz}"
        v_parts.append(pname)
        vlines.append(f"@[expose] def {pname} : List (Option (AsymVar2 capC caseNFans)) := [")
        for j, el in enumerate(part):
            sep = "," if j + 1 < len(part) else ""
            vlines.append(f"  {el}{sep}")
        vlines.append("]")
        vlines.append("")
    vlines.append("@[expose] def caseVarTree : BitTree (Option (AsymVar2 capC caseNFans)) :=")
    vlines.append(f"  BitTree.ofList ({' ++ '.join(v_parts)})")
    vlines.append("")
    vlines.append("@[expose] def caseVarOf (vid : ℕ) : Option (AsymVar2 capC caseNFans) := caseVarTree.getD vid none")
    vlines.append("")
    vlines.append("@[expose] def caseSubCaps : List (List (Fin capC.n × Fin capC.n)) :=")
    vlines.append(f"  [subCapEntryEdges {bot_mp}.K1.capC capC {bot_mp}.fK1 r1 r3,")
    vlines.append(f"   subCapEntryEdges {bot_mp}.K2.capC capC {bot_mp}.fK2 r1 r3]")
    vlines.append("")
    vlines.append("lemma hCoordKapBnd : checkCoordKapFloor casePScale caseKapScale capC capPR capKapR casePx casePy caseKap = true := by decide +kernel")
    vlines.append("")

    # Balance edgeWLo slices (<= 50 active edges per slice)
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
        vlines.append(
            f"private lemma hEdgeW_{si} : checkEdgeWLoSliceInt 1 1 caseEdgeScale casePScale caseKapScale capC "
            f"casePx casePy caseKap caseEdgeWLo {xlo} {xhi} = true := by decide +kernel"
        )
    vlines.extend([
        "",
        "theorem hEdgeW : ∀ (x y : Fin capC.n) (ws : List ℤ), caseEdgeWLo x y = some ws →",
        "    ws.length = capC.n ∧ ∀ z : Fin capC.n, capC.nRim ≤ z.val → z ≠ x →",
        "      RawRat.leB (ws.getD z.val 0, caseEdgeScale)",
        "        (RawRat.mul (capKapR z) (dot2AnisoRaw 1 1 (sub2Raw (capPR z) (capPR x)) (sub2Raw (capPR y) (capPR x)))) = true := by",
        "  intro x y ws hxy",
    ])
    for si, (xlo, xhi) in enumerate(eslices):
        if si + 1 < len(eslices):
            vlines.append(f"  by_cases h{si} : x.val < {xhi}")
            vlines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) h{si} hxy")
        else:
            vlines.append(f"  · exact checkEdgeWLoSliceInt_sound hCoordKapBnd {xlo} {xhi} hEdgeW_{si} x y ws (by omega) x.isLt hxy")
    vlines.append("")
    if n_fans == 0:
        vlines.append("lemma hFanSpecs : ∀ fi : Fin caseNFans, checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (caseFanSpecs fi) = true := fun fi => Fin.elim0 fi")
    else:
        vlines.extend([
            "lemma hFanSpecs : ∀ fi : Fin caseNFans, checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (caseFanSpecs fi) = true := by",
            "  have hc : (List.finRange caseNFans).all (fun fi => checkFanSpecData 1 1 capC capPR capKapR capNbrs capLeftF (caseFanSpecs fi)) = true := by decide +kernel",
            "  exact fun fi => List.all_eq_true.mp hc fi (List.mem_finRange fi)",
        ])
    vlines.extend(["", f"end {ns}", "", "end"])
    write_if_changed(os.path.join(out_dir, "Vars.lean"), "\n".join(vlines) + "\n")
    build_order.append(f"{mp}.Vars")

    # 2. Clauses*.lean
    all_clauses = proof["orig_clauses_lrat"] + proof["derived_clauses_lrat"]
    packed_clauses = [pack_clause(cl) for cl in all_clauses]
    n_orig = len(proof["orig_clauses_lrat"])
    n_total = len(packed_clauses)
    assert all_clauses[-1] == []

    cl_submods = []
    sub_ctree_size = 384
    for file_idx, start in enumerate(range(0, n_total, clauses_per_file)):
        end = min(start + clauses_per_file, n_total)
        sub_name = f"Clauses{file_idx}"
        cl_submods.append((sub_name, start, end))
        cl_lines = [
            "module", "", "public import Durer.Lrat", "", "public section", "",
            f"namespace {ns}", "", "open Durer.Cert", "",
            "set_option maxHeartbeats 2000000", "", "set_option maxRecDepth 2000", "",
        ]
        sub_trees = []
        for t_idx, s0 in enumerate(range(start, end, sub_ctree_size)):
            e0 = min(s0 + sub_ctree_size, end)
            tname = f"ctree_{file_idx}_{t_idx}"
            sub_trees.append((tname, s0, e0))
            cl_lines.append(f"@[expose] def {tname} : CTree := {build_ctree_expr(packed_clauses[s0:e0], s0)}")
            cl_lines.append("")
        cl_lines.append(f"@[expose] def clauseTree_{file_idx} : CTree := {build_ctree_from_names(sub_trees)}")
        cl_lines.extend(["", f"end {ns}", "", "end"])
        write_if_changed(os.path.join(out_dir, f"{sub_name}.lean"), "\n".join(cl_lines) + "\n")
        build_order.append(f"{mp}.{sub_name}")

    cl_top = ["module", "", "public import Durer.Lrat"]
    for sub_name, _, _ in cl_submods:
        cl_top.append(f"public import {mp}.{sub_name}")
    cl_top.extend([
        "", "public section", "", f"namespace {ns}", "", "open Durer.Cert", "",
        f"@[expose] def nOrig : Nat := {n_orig}",
        f"@[expose] def nTotal : Nat := {n_total}", "",
        f"@[expose] def clauseTree : CTree := {build_ctree_from_names([(f'clauseTree_{i}', s, e) for i, (_, s, e) in enumerate(cl_submods)])}",
        "", "@[expose] noncomputable def clauseDB : Nat → Nat := clauseTree.get", "",
        "theorem hEmptyClause : clauseOf clauseDB (nTotal - 1) = [] := by decide +kernel", "",
        f"end {ns}", "", "end",
    ])
    write_if_changed(os.path.join(out_dir, "Clauses.lean"), "\n".join(cl_top) + "\n")
    build_order.append(f"{mp}.Clauses")

    # 3. OrigCert*.lean + Replay*.lean
    orig_shards, replay_shards = compute_orig_and_replay_shard_meta(proof, max_hints_per_shard=max_hints_per_shard)
    for oi, (sname, start, count, group) in enumerate(orig_shards):
        olines = [
            "module", "",
            "public import Durer.AsymptoticCapBridge.LensBridge",
            f"public import {bot_mp}.Data",
            f"public import {mp}.Vars",
            f"public import {mp}.Clauses",
            "", "public section", "", f"namespace {ns}", "",
            "open Durer.AsymptoticCapBridge",
            f"open {bot_mp} (capC capNbrs)", "",
        ]
        if len(group) == 1:
            olines.extend([
                f"theorem hOrigChunk_{oi} :",
                f"    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB {start} {count} = true := by",
                "  decide +kernel",
            ])
        else:
            olines.extend([
                "private lemma checkOrigRange2_cat (s c1 c2 : ℕ)",
                "    (h1 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB s c1 = true)",
                "    (h2 : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB (s + c1) c2 = true) :",
                "    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB s (c1 + c2) = true := by",
                "  induction c1 generalizing s with",
                "  | zero => simpa using h2",
                "  | succ k ih =>",
                "    rw [Nat.succ_add]",
                "    simp only [checkOrigRange2, Bool.and_eq_true] at h1 ⊢",
                "    exact ⟨h1.1, ih (s + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 k] using h2)⟩",
                "",
            ])
            for gi, (gs, gc) in enumerate(group):
                olines.append(
                    f"private lemma hSub_{oi}_{gi} : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB {gs} {gc} = true := by decide +kernel"
                )
            olines.append("")
            olines.append(f"theorem hOrigChunk_{oi} :")
            olines.append(f"    checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB {start} {count} = true := by")
            acc_len = group[0][1]
            olines.append(f"  have h0 := hSub_{oi}_0")
            for gi in range(1, len(group)):
                gc = group[gi][1]
                olines.append(
                    f"  have h{gi} : checkOrigRange2 capC r1 r2 r3 capNbrs caseFanSpecs caseVarOf caseEdgeWLo caseSubCaps clauseDB {start} {acc_len + gc} = true :="
                )
                olines.append(f"    checkOrigRange2_cat {start} {acc_len} {gc} h{gi - 1} hSub_{oi}_{gi}")
                acc_len += gc
            olines.append(f"  exact h{len(group) - 1}")
        olines.extend(["", f"end {ns}", "", "end"])
        write_if_changed(os.path.join(out_dir, f"{sname}.lean"), "\n".join(olines) + "\n")
        build_order.append(f"{mp}.{sname}")

    for ri, (rstart, rpacked) in enumerate(replay_shards):
        rend = rstart + len(rpacked)
        sname = f"Replay{ri}"
        rlines = [
            "module", "", f"public import {mp}.Clauses", "", "public section", "",
            f"namespace {ns}", "", "open Durer.Cert", "",
            "set_option maxHeartbeats 2000000", "",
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
        rlines.extend(["", f"end {ns}", "", "end"])
        write_if_changed(os.path.join(out_dir, f"{sname}.lean"), "\n".join(rlines) + "\n")
        build_order.append(f"{mp}.{sname}")

    # 4. CaseCert.lean
    clines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {bot_mp}.Data",
        f"public import {bot_mp}.GeomCert",
        f"public import {bot_mp}.EmbedCert",
        f"public import {mp}.Vars",
        f"public import {mp}.Clauses",
    ]
    for sname, _, _, _ in orig_shards:
        clines.append(f"public import {mp}.{sname}")
    for ri in range(len(replay_shards)):
        clines.append(f"public import {mp}.Replay{ri}")
    clines.extend([
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Cert Durer.Asymptotic Durer.AsymptoticCapBridge",
        f"open {bot_mp} (capC capPR capZR capGradR capKapR capKapDen capNbrs capLeftF capAC hDen hDist hPos hFDist hShared hOpp hGrad hNbrs hLeftF hKap embK1 embK2)",
        "",
        "lemma hRimTriple : IsRimTriple capAC.C r1 r2 r3 := by",
        "  exact ⟨rfl, by decide, by decide, by decide,",
        "    fun h => by have := congrArg Fin.val h; simp [r1, r2] at this,",
        "    fun h => by have := congrArg Fin.val h; simp [r1, r3] at this,",
        "    fun h => by have := congrArg Fin.val h; simp [r2, r3] at this⟩",
        "",
        "theorem hCaseNoNet :",
        "    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →",
        "      ∀ (φ : Finset E3 → E3 → E2), IsDevelopment (capAC.capFaceFinsets verticalNeg s) φ →",
        "        ¬ Overlaps (capAC.capFaceFinsets verticalNeg s) φ →",
        "        ∀ (Fstar : Finset capAC.C.EdgeIdx) (P_bridge : List capAC.C.EdgeIdx) (par : Fin capAC.C.n → Fin capAC.C.n),",
        "          IsTwoPieceForest capAC.C r1 r2 r3 par →",
        "          FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par r1 r2 →",
        "          Fstar.card ≤ capAC.C.faces.length →",
        "          (∀ k ∈ Fstar, Hinged φ (capAC.C.faceFinset (capAC.pts verticalNeg s) (capAC.C.face1 k))",
        "                                 (capAC.C.faceFinset (capAC.pts verticalNeg s) (capAC.C.face2 k))) →",
        "          (∀ k : capAC.C.EdgeIdx,",
        "            k ∉ Fstar ↔ par capAC.C.intEdges[k].1 = capAC.C.intEdges[k].2 ∨ par capAC.C.intEdges[k].2 = capAC.C.intEdges[k].1) →",
        "          (∀ k : capAC.C.EdgeIdx, k ∉ P_bridge → capAC.C.dualGraph.Reachable Fstar (capAC.C.face1 k) (capAC.C.face2 k)) →",
        "          (∀ k ∈ P_bridge,",
        "            ∃ x : Fin capAC.C.n, x ≠ r1 ∧ x ≠ r3 ∧",
        "              (capAC.C.intEdges[k] = (x, par x) ∨ capAC.C.intEdges[k] = (par x, x)) ∧",
        "              FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par x r2) → False := by",
        "  apply twoPiece_no_nonoverlapping_of_chunked_lrat capAC verticalNeg r1 r2 r3 hRimTriple",
        "    (valOfAsymForest2 capC r1 r3 caseFanSpecs caseVarOf) clauseDB nOrig nTotal (by decide)",
        "  · intro par h2p hr1 hnoA hnoB j hj",
        f"    have hnOrig : nOrig = {n_orig} := rfl",
        "    have hsc_pos : 0 < caseEdgeScale := by decide",
        "    have hSubEntry : ∀ edges ∈ caseSubCaps, ∃ e ∈ edges, par e.1 = e.2 := by",
        "      intro edges hedges",
        "      simp only [caseSubCaps, List.mem_cons, List.not_mem_nil, or_false] at hedges",
        "      rcases hedges with rfl | rfl",
        f"      · exact exists_mem_subCapEntryEdges_of_2p embK1 {bot_mp}.K1.hSubWit hRimTriple h2p hnoA hnoB",
        f"      · exact exists_mem_subCapEntryEdges_of_2p embK2 {bot_mp}.K2.hSubWit hRimTriple h2p hnoA hnoB",
        "    have hnoB_pa : ¬ ∃ spec : capAC.VertexFanSpec,",
        "        par spec.v ∉ spec.arc ∧",
        "        (¬ ∃ u ∈ spec.arc, u ≠ r1 ∧ u ≠ r3 ∧ par u = spec.v ∧",
        "          FinGraph.IsAncestor ({r1, r3} : Finset (Fin capAC.C.n)) par u r2) ∧",
        "        spec.HasOverlapCone (parRim capAC.C par) :=",
        "      fun ⟨spec, hpa, hfa, hc⟩ => hnoB ⟨spec, Or.inl ⟨hpa, hfa⟩, hc⟩",
        "    have hchunk := checkOrigRange2_sound (A := 1) (B := 1) (hA := by decide) (hB := by decide)",
        "      (C := capC) (PR := capPR) (ZR := capZR)",
        "      (hden := hDen) (hdist := hDist) (hpos := hPos) (hfdist := hFDist) (hshared := hShared) (hopp := hOpp)",
        "      r1 r2 r3 hRimTriple capGradR capNbrs capLeftF capKapR capKapDen caseFanSpecs caseVarOf caseEdgeWLo",
        "      caseSubCaps clauseDB hGrad hNbrs hLeftF hKap hsc_pos hEdgeW hFanSpecs h2p hr1 hSubEntry hnoA hnoB_pa",
    ])
    for oi, (_, start, count, _) in enumerate(orig_shards):
        end = start + count
        if oi + 1 < len(orig_shards):
            clines.append(f"    by_cases h{oi} : j < {end}")
            clines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) h{oi}")
        else:
            clines.append(f"    · exact hchunk {count} {start} hOrigChunk_{oi} j (by omega) (by omega)")
    clines.append("  · intro ν h0")
    for ri in range(len(replay_shards)):
        prev = "h0" if ri == 0 else f"hr{ri - 1}"
        clines.append(f"    have hr{ri} := hReplay_{ri} ν {prev}")
    clines.append(f"    exact hr{len(replay_shards) - 1}")
    clines.append("  · exact hEmptyClause")
    clines.extend(["", f"end {ns}", "", "end"])
    write_if_changed(os.path.join(out_dir, "CaseCert.lean"), "\n".join(clines) + "\n")
    build_order.append(f"{mp}.CaseCert")

    print(
        f"  [gen2p] {mp}: r=({r1},{r2},{r3}), fans={n_fans}, edges={len(lo_table)}, "
        f"orig={n_orig} ({len(orig_shards)} shards), deriv={n_total - n_orig} ({len(replay_shards)} shards), "
        f"edgeScale={edge_scale}"
    )
    return build_order


def emit_embed_cert(
    bot_dir: str,
    vmap_k1: list[int],
    fmap_k1: list[int],
    vmap_k2: list[int],
    fmap_k2: list[int],
) -> str:
    ns = "Durer.Champions.Lens87ZeroDeg3.Bot"
    lines = [
        "module", "",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {ns}.Data",
        f"public import {ns}.GeomCert",
        f"public import {ns}.K1.Data",
        f"public import {ns}.K1.GeomCert",
        f"public import {ns}.K1.SubWit",
        f"public import {ns}.K2.Data",
        f"public import {ns}.K2.GeomCert",
        f"public import {ns}.K2.SubWit",
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Asymptotic Durer.AsymptoticCapBridge", "",
        f"@[expose] def fK1 (v : Fin {len(vmap_k1)}) : Fin 62 :=",
        "  match v.val with",
    ]
    for i, b in enumerate(vmap_k1):
        lines.append(f"  | {i} => ⟨{b}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.append("")
    lines.append(f"@[expose] def fFaceK1 (i : Fin {len(fmap_k1)}) : Fin 119 :=")
    lines.append("  match i.val with")
    for i, bf in enumerate(fmap_k1):
        lines.append(f"  | {i} => ⟨{bf}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.append("")
    lines.append(f"@[expose] def fK2 (v : Fin {len(vmap_k2)}) : Fin 62 :=")
    lines.append("  match v.val with")
    for i, b in enumerate(vmap_k2):
        lines.append(f"  | {i} => ⟨{b}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.append("")
    lines.append(f"@[expose] def fFaceK2 (i : Fin {len(fmap_k2)}) : Fin 119 :=")
    lines.append("  match i.val with")
    for i, bf in enumerate(fmap_k2):
        lines.append(f"  | {i} => ⟨{bf}, by decide⟩")
    lines.append("  | _ => ⟨0, by decide⟩")
    lines.extend([
        "",
        "theorem hEmbedK1 : checkSubCapEmbed K1.capC capC K1.capPR K1.capZR K1.capKapR capPR capZR capKapR fK1 fFaceK1 = true := by",
        "  decide +kernel",
        "",
        "theorem hEmbedK2 : checkSubCapEmbed K2.capC capC K2.capPR K2.capZR K2.capKapR capPR capZR capKapR fK2 fFaceK2 = true := by",
        "  decide +kernel",
        "",
        "theorem embK1 : SubCapEmbedSpec K1.capAC capAC fK1 fFaceK1 :=",
        "  checkSubCapEmbed_sound K1.hGrad K1.hNbrs K1.hLeftF K1.hKap hGrad hNbrs hLeftF hKap fK1 fFaceK1 hEmbedK1",
        "",
        "theorem embK2 : SubCapEmbedSpec K2.capAC capAC fK2 fFaceK2 :=",
        "  checkSubCapEmbed_sound K2.hGrad K2.hNbrs K2.hLeftF K2.hKap hGrad hNbrs hLeftF hKap fK2 fFaceK2 hEmbedK2",
        "",
        "theorem hBot_noNet_1p :",
        "    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ → HasNoNet (capAC.capFaceFinsets verticalNeg s) := by",
        "  refine bot_hasNoNet_1p_of_two_disjoint_subcaps verticalNeg embK1 embK2 K1.hSubWit K2.hSubWit ⟨3, by decide⟩ ?_ ?_ ?_",
        "  · have hc : (List.finRange 28).all (fun b : Fin 28 => if b.val < 3 then decide ((fK1 b).val < 3 ∨ fK1 b = ⟨3, by decide⟩) else true) = true := by decide +kernel",
        "    intro b hb; have h := List.all_eq_true.mp hc b (List.mem_finRange b)",
        "    simp only [hb, ↓reduceIte, decide_eq_true_eq] at h; exact h",
        "  · have hc : (List.finRange 28).all (fun b : Fin 28 => if b.val < 3 then decide ((fK2 b).val < 3 ∨ fK2 b = ⟨3, by decide⟩) else true) = true := by decide +kernel",
        "    intro b hb; have h := List.all_eq_true.mp hc b (List.mem_finRange b)",
        "    simp only [hb, ↓reduceIte, decide_eq_true_eq] at h; exact h",
        "  · have hc : (List.finRange 28).all (fun u : Fin 28 => (List.finRange 28).all fun v : Fin 28 =>",
        "      if decide (3 ≤ u.val) && decide (3 ≤ v.val) then fK1 u != fK2 v else true) = true := by decide +kernel",
        "    intro u v hu hv; have h := List.all_eq_true.mp (List.all_eq_true.mp hc u (List.mem_finRange u)) v (List.mem_finRange v)",
        "    simp only [decide_eq_true hu, decide_eq_true hv, Bool.and_self, ↓reduceIte, bne_iff_ne] at h; exact h",
        "",
        f"end {ns}",
        "",
        "end",
    ])
    write_if_changed(os.path.join(bot_dir, "EmbedCert.lean"), "\n".join(lines) + "\n")
    return f"{ns}.EmbedCert"


def emit_mesh_and_poly_certs(
    c3: dict,
    vmap_top: list[int],
    vmap_bot: list[int],
    rim_face_top: list[int],
    rim_face_bot: list[int],
) -> list[str]:
    ns = "Durer.Champions.Lens87ZeroDeg3"
    pts3 = [[Fraction(x) for x in p] for p in c3["pts3"]]
    den = 1
    for p in pts3:
        for x in p:
            den = math.lcm(den, x.denominator)
    ptsZ = [[int(x * den) for x in p] for p in pts3]
    q0Z = [sum(p[k] for p in ptsZ) // len(ptsZ) for k in range(3)]
    tris = []
    for a, b, c in c3["faces"]:
        a, b, c = int(a), int(b), int(c)
        u = [ptsZ[b][k] - ptsZ[a][k] for k in range(3)]
        v = [ptsZ[c][k] - ptsZ[a][k] for k in range(3)]
        nrm = [u[1]*v[2] - u[2]*v[1], u[2]*v[0] - u[0]*v[2], u[0]*v[1] - u[1]*v[0]]
        dt = sum(nrm[k] * (q0Z[k] - ptsZ[a][k]) for k in range(3))
        assert dt != 0
        tris.append((a, b, c) if dt < 0 else (a, c, b))
    assert len(ptsZ) == 87 and len(tris) == 170
    dual_tree = compute_dual_tree_for_tris(tris)

    # 1. MeshData.lean
    mlines = [
        "module", "", "public import Durer.Polytope", "", "public section", "",
        f"namespace {ns}", "", "open Durer", "",
        f"@[expose] def lensScale : ℕ := {den}", "",
        "@[expose] def lensVerts : List Vec3Z := [",
    ]
    for i, (x, y, z) in enumerate(ptsZ):
        sep = "," if i + 1 < len(ptsZ) else ""
        mlines.append(f"  ({x}, {y}, {z}){sep}")
    mlines.extend([
        "]", "",
        f"@[expose] def lensQ0 : Vec3Z := ({q0Z[0]}, {q0Z[1]}, {q0Z[2]})", "",
        "@[expose] def lensTris : List (ℕ × ℕ × ℕ) := [",
    ])
    for i, (a, b, c) in enumerate(tris):
        sep = "," if i + 1 < len(tris) else ""
        mlines.append(f"  ({a}, {b}, {c}){sep}")
    mlines.extend([
        "]", "",
        "@[expose] def lensMesh : IntMesh where",
        "  scale := lensScale",
        "  hscale := by decide",
        "  verts := lensVerts",
        "  q0 := lensQ0",
        "  tris := lensTris",
        "",
        f"@[expose] def vmapTop : List ℕ := [{', '.join(str(x) for x in vmap_top)}]",
        f"@[expose] def vmapBot : List ℕ := [{', '.join(str(x) for x in vmap_bot)}]",
        "",
        "@[expose] def rimFaceTop : Fin 3 → Fin 51",
        f"  | ⟨0, _⟩ => ⟨{rim_face_top[0]}, by decide⟩",
        f"  | ⟨1, _⟩ => ⟨{rim_face_top[1]}, by decide⟩",
        f"  | ⟨2, _⟩ => ⟨{rim_face_top[2]}, by decide⟩",
        "",
        "@[expose] def rimFaceBot : Fin 3 → Fin 119",
        f"  | ⟨0, _⟩ => ⟨{rim_face_bot[0]}, by decide⟩",
        f"  | ⟨1, _⟩ => ⟨{rim_face_bot[1]}, by decide⟩",
        f"  | ⟨2, _⟩ => ⟨{rim_face_bot[2]}, by decide⟩",
        "",
        "@[expose] def lensDualTree : List (ℕ × ℕ) := [",
    ])
    for i, (p, d) in enumerate(dual_tree):
        sep = "," if i + 1 < len(dual_tree) else ""
        mlines.append(f"  ({p}, {d}){sep}")
    mlines.extend(["]", "", f"end {ns}", "", "end"])
    write_if_changed(os.path.join(CHAMP_DIR, "MeshData.lean"), "\n".join(mlines) + "\n")
    bo = [f"{ns}.MeshData"]

    # 2. PolyCert0..9.lean (10 slices of 17 faces each -> very fast & low RAM even with 1324-digit ints!)
    n_slices = 10
    slice_sz = 17
    for si in range(n_slices):
        start = si * slice_sz
        plines = [
            "module", "",
            "public import Durer.Polytope",
            f"public import {ns}.MeshData",
            "", "public section", "", f"namespace {ns}", "", "open Durer", "",
            f"theorem hLensConv_{si} : checkFacesConvexSlice lensMesh.verts ((lensMesh.tris.drop {start}).take {slice_sz}) = true := by decide +kernel",
            "", f"end {ns}", "", "end",
        ]
        write_if_changed(os.path.join(CHAMP_DIR, f"PolyCert{si}.lean"), "\n".join(plines) + "\n")
        bo.append(f"{ns}.PolyCert{si}")

    # 3. PolytopeCert.lean
    pclines = [
        "module", "",
        "public import Durer.Polytope",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {ns}.MeshData",
    ]
    for si in range(n_slices):
        pclines.append(f"public import {ns}.PolyCert{si}")
    pclines.extend([
        f"public import {ns}.Top.GeomCert",
        f"public import {ns}.Bot.GeomCert",
        "", "public section", "", f"namespace {ns}", "",
        "open Durer Durer.Asymptotic Durer.AsymptoticCapBridge", "",
        "theorem hLensStruct : lensMesh.checkStructure = true := by decide +kernel", "",
        "theorem hLensMinDeg4 : checkMinDegree lensMesh.verts.length lensMesh.tris 4 = true := by decide +kernel", "",
        "theorem hLensDualTree : checkDualTree lensMesh.tris lensDualTree = true := by decide +kernel", "",
        "theorem hLensConv : ∀ t ∈ lensMesh.tris,",
        "    checkFaceConvexAt lensMesh.verts (lensMesh.ptZ t.1) (lensMesh.ptZ t.2.1) (lensMesh.ptZ t.2.2) = true := by",
        "  intro t ht",
        "  have hsplit : lensMesh.tris =",
        "      (lensMesh.tris.drop 0).take 17 ++ (lensMesh.tris.drop 17).take 17 ++",
        "      (lensMesh.tris.drop 34).take 17 ++ (lensMesh.tris.drop 51).take 17 ++",
        "      (lensMesh.tris.drop 68).take 17 ++ (lensMesh.tris.drop 85).take 17 ++",
        "      (lensMesh.tris.drop 102).take 17 ++ (lensMesh.tris.drop 119).take 17 ++",
        "      (lensMesh.tris.drop 136).take 17 ++ (lensMesh.tris.drop 153).take 17 := by decide",
        "  rw [hsplit] at ht",
        "  simp only [List.mem_append] at ht",
        "  rcases ht with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9",
    ])
    for si in range(n_slices):
        pclines.append(f"  · exact checkFacesConvexSlice_spec lensMesh _ hLensConv_{si} t h{si}")
    pclines.extend([
        "",
        "private def checkEdgeInCap (C : CapComplex) (h3 : 3 ≤ C.n) (a b : Fin C.n) : Bool :=",
        "  let p := if a < b then (a, b) else (b, a)",
        "  C.intEdges.contains p || (List.finRange 3).any fun t => p == triRimEdge C.n h3 t",
        "",
        "private def checkTriRimCapFast (C : CapComplex) (rimFace : Fin 3 → Fin C.faces.length) : Bool :=",
        "  (C.nRim == 3) &&",
        "  if h3 : 3 ≤ C.n then",
        "    (List.finRange 3).all (fun t =>",
        "      let re := triRimEdge C.n h3 t",
        "      !(C.intEdges.contains re) &&",
        "      (List.finRange C.faces.length).all fun i =>",
        "        (memFaceB re.1 C.faces[i] && memFaceB re.2 C.faces[i]) == (i == rimFace t)) &&",
        "    (List.finRange C.faces.length).all (fun i =>",
        "      let f := C.faces[i]",
        "      (f.1 != f.2.1) && (f.1 != f.2.2) && (f.2.1 != f.2.2) &&",
        "      checkEdgeInCap C h3 f.1 f.2.1 &&",
        "      checkEdgeInCap C h3 f.1 f.2.2 &&",
        "      checkEdgeInCap C h3 f.2.1 f.2.2)",
        "  else false",
        "",
        "private lemma checkEdgeInCap_eq {C : CapComplex} {h3 : 3 ≤ C.n} {a b u v : Fin C.n}",
        "    (h : checkEdgeInCap C h3 a b = true) (huv : u < v)",
        "    (hpair : (u = a ∧ v = b) ∨ (u = b ∧ v = a)) :",
        "    (C.intEdges.contains (u, v) || (List.finRange 3).any fun t => (u, v) == triRimEdge C.n h3 t) = true := by",
        "  unfold checkEdgeInCap at h",
        "  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩",
        "  · simp only [huv, ↓reduceIte] at h; exact h",
        "  · have hnot : ¬ (v < u) := lt_asymm huv",
        "    simp only [hnot, ↓reduceIte] at h; exact h",
        "",
        "private lemma checkTriRimCap_of_fast {C : CapComplex} {rimFace : Fin 3 → Fin C.faces.length}",
        "    (hf : checkTriRimCapFast C rimFace = true) : checkTriRimCap C rimFace = true := by",
        "  unfold checkTriRimCapFast at hf",
        "  unfold checkTriRimCap",
        "  have h3 : 3 ≤ C.n := by have := C.nRim_ge; have := C.nRim_le; omega",
        "  simp only [h3, ↓reduceDIte, Bool.and_eq_true, List.all_eq_true] at hf ⊢",
        "  refine ⟨hf.1, hf.2.1, fun i hi => ?_⟩",
        "  have hfi := hf.2.2 i hi",
        "  refine ⟨hfi.1.1.1, fun u _ v _ => ?_⟩",
        "  split_ifs with hcond",
        "  · simp only [decide_eq_true_eq, memFaceB, Bool.or_eq_true, beq_iff_eq] at hcond",
        "    obtain ⟨⟨huv, hu⟩, hv⟩ := hcond",
        "    have hne : u ≠ v := ne_of_lt huv",
        "    rcases hu with (rfl | rfl) | rfl <;> rcases hv with (rfl | rfl) | rfl",
        "    · exact absurd rfl hne",
        "    · exact checkEdgeInCap_eq hfi.1.1.2 huv (Or.inl ⟨rfl, rfl⟩)",
        "    · exact checkEdgeInCap_eq hfi.1.2 huv (Or.inl ⟨rfl, rfl⟩)",
        "    · exact checkEdgeInCap_eq hfi.1.1.2 huv (Or.inr ⟨rfl, rfl⟩)",
        "    · exact absurd rfl hne",
        "    · exact checkEdgeInCap_eq hfi.2 huv (Or.inl ⟨rfl, rfl⟩)",
        "    · exact checkEdgeInCap_eq hfi.1.2 huv (Or.inr ⟨rfl, rfl⟩)",
        "    · exact checkEdgeInCap_eq hfi.2 huv (Or.inr ⟨rfl, rfl⟩)",
        "    · exact absurd rfl hne",
        "  · rfl",
        "",
        "theorem hTriTop : checkTriRimCap Top.capC rimFaceTop = true :=",
        "  checkTriRimCap_of_fast (by decide +kernel)", "",
        "theorem hTriBot : checkTriRimCap Bot.capC rimFaceBot = true :=",
        "  checkTriRimCap_of_fast (by decide +kernel)", "",
        "theorem hLensPart2 : checkTwoCapLensPartition lensMesh (mkTriRimCap Top.capC rimFaceTop hTriTop)",
        "    (mkTriRimCap Bot.capC rimFaceBot hTriBot) vmapTop vmapBot = true := by decide +kernel", "",
        "theorem hMatchTop : checkIntMeshCapMatch 1 lensMesh Top.capC vmapTop Top.capPR Top.capZR = true := by decide +kernel", "",
        "theorem hMatchBot : checkIntMeshCapMatch (-1) lensMesh Bot.capC vmapBot Bot.capPR Bot.capZR = true := by decide +kernel", "",
        f"end {ns}", "", "end",
    ])
    write_if_changed(os.path.join(CHAMP_DIR, "PolytopeCert.lean"), "\n".join(pclines) + "\n")
    bo.append(f"{ns}.PolytopeCert")
    return bo


def emit_top_level_champion() -> str:
    ns = "Durer.Champions.Lens87ZeroDeg3"
    lines = [
        "module", "",
        "public import Durer.Defs",
        "public import Durer.AsymptoticCapBridge.LensBridge",
        f"public import {ns}.Top.NoNet",
        f"public import {ns}.Bot.EmbedCert",
        f"public import {ns}.Bot.AB.CaseCert",
        f"public import {ns}.Bot.BC.CaseCert",
        f"public import {ns}.Bot.CA.CaseCert",
        f"public import {ns}.PolytopeCert",
        "", "public section", "",
        "/-!",
        "# All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (`Lens87ZeroDeg3`)",
        "",
        "Machine-verified, pure-kernel Lean 4 formalization of the **87-vertex,",
        "170-face, zero-degree-3** (`MinVertexDegreeGE S 4`) strictly convex rational 2-cap lens",
        "counterexample to Dürer's conjecture and the Strong Flat Dürer Conjecture.",
        "",
        "- Top cap `C_+` (`28v / 51f`): 1-piece pure-RUP LRAT (`238,842` hints).",
        "- Bottom cap `C_-` (`62v / 119f`): 2-level DAG pure-RUP LRAT using two disjoint embedded",
        "  `28v / 51f` sub-caps `K1` (`205,678` hints) and `K2` (`168,898` hints):",
        "  - `C-_1p`: `0` hints (refuted directly from `K1` + `K2` via `bot_hasNoNet_1p_of_two_disjoint_subcaps`).",
        "  - `C-_AB`: `205,120` hints, `C-_BC`: `186,173` hints, `C-_CA`: `140,304` hints.",
        "  - Total across all 5 cases: `1,145,015` hints (8.43x smaller than the flat 9.65M-hint LRAT).",
        "-/", "",
        f"namespace {ns}", "",
        "open Durer Durer.Asymptotic Durer.AsymptoticCapBridge", "",
        "private theorem hLens_squeezed_no_isNet :",
        "    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s : ℝ, 0 < s → s ≤ s₀ →",
        "      ∀ φ, ¬ IsNet (faces (squeezed lensMesh.vertSet e₃ s)) φ := by",
        "  refine lens_squeezed_no_isNet lensMesh Top.capAC Bot.capAC rimFaceTop rimFaceBot",
        "    hTriTop hTriBot vmapTop vmapBot hLensStruct hLensConv hLensPart2",
        "    (checkIntMeshCapMatch_vertical lensMesh Top.capC vmapTop Top.capPR Top.capZR",
        "      (hden := Top.hDen) (hdist := Top.hDist) (hpos := Top.hPos)",
        "      (hfdist := Top.hFDist) (hshared := Top.hShared) (hopp := Top.hOpp) hMatchTop)",
        "    (checkIntMeshCapMatch_verticalNeg lensMesh Bot.capC vmapBot Bot.capPR Bot.capZR",
        "      (hden := Bot.hDen) (hdist := Bot.hDist) (hpos := Bot.hPos)",
        "      (hfdist := Bot.hFDist) (hshared := Bot.hShared) (hopp := Bot.hOpp) hMatchBot)",
        "    Top.hCap_noNet Bot.hBot_noNet_1p Bot.AB.hCaseNoNet Bot.BC.hCaseNoNet Bot.CA.hCaseNoNet",
        "",
        "/-- **All-Time Smallest Closed 3D Counterexample to Dürer's Conjecture (87v / 170f, min_deg ≥ 4):**",
        "Exists an 87-vertex, 170-face strictly convex rational triangulated polyhedron with minimum",
        "vertex degree `≥ 4` admitting no edge-unfolding net. -/",
        "theorem lens87_zerodeg3_counterexample :",
        "    ∃ S : Finset E3, S.card = 87 ∧ Durer.IsRationalPolytope S ∧",
        "      Durer.IsTriangulatedPolytope S ∧ (Durer.faces S).card = 170 ∧",
        "      Durer.MinVertexDegreeGE S 4 ∧ Durer.HasNoNet (Durer.faces S) := by",
        "  obtain ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩ :=",
        "    lens_rational_counterexample_of_squeezed lensMesh lensDualTree 4",
        "      hLensStruct hLensConv hLensMinDeg4 hLensDualTree hLens_squeezed_no_isNet",
        "  exact ⟨S, hV, hRat, hPoly, hF, hDeg, hNo⟩",
        "",
        "/-- **Refutation of Dürer's Conjecture (`¬ Durer.DurerConjecture`)**",
        "via the 87v/170f zero-degree-3 2-cap lens. -/",
        "theorem not_durerConjecture_by_lens87 : ¬ Durer.DurerConjecture := by",
        "  intro h",
        "  obtain ⟨S, _, _, hPoly, _, _, hNo⟩ := lens87_zerodeg3_counterexample",
        "  obtain ⟨φ, hφ⟩ := h S hPoly",
        "  exact hNo.2 φ hφ",
        "",
        "/-- **Refutation of the Strong Flat Dürer Conjecture (`¬ Durer.StrongFlatDurer`)**",
        "via the 87v/170f zero-degree-3 2-cap lens squeezed along `e₃`. -/",
        "theorem not_strongFlatDurer_by_lens87 : ¬ Durer.StrongFlatDurer :=",
        "  not_strongFlatDurer_of_lens lensMesh hLensStruct hLensConv hLens_squeezed_no_isNet",
        "",
        f"end {ns}", "", "end",
    ]
    top_path = os.path.join(LEAN_DIR, "Durer", "Champions", "Lens87ZeroDeg3.lean")
    write_if_changed(top_path, "\n".join(lines) + "\n")
    return ns


def main():
    os.makedirs(CHAMP_DIR, exist_ok=True)
    champ = json.load(open(CHAMP_JSON, "r", encoding="utf-8"))
    dag = json.load(open(DAG_JSON, "r", encoding="utf-8"))

    s_top = Fraction(champ["s_top"])
    s_bot = Fraction(champ["s_bot"])
    c3 = champ["closed_3d_finite_z"]
    pts3 = [(Fraction(p[0]), Fraction(p[1]), Fraction(p[2])) for p in c3["pts3"]]
    pt_to_idx = {p: i for i, p in enumerate(pts3)}

    top_cap = champ["top_cap"]
    bot_cap = champ["bot_cap"]

    P_top = [(Fraction(x), Fraction(y)) for x, y in top_cap["P"]]
    Z_top = [s_top * Fraction(z) for z in top_cap["Z"]]
    F_top = orient_faces_ccw(P_top, top_cap["faces"])
    vmap_top = [pt_to_idx[(P_top[i][0], P_top[i][1], Z_top[i])] for i in range(len(P_top))]

    P_bot = [(Fraction(x), Fraction(y)) for x, y in bot_cap["P"]]
    Z_bot = [s_bot * Fraction(z) for z in bot_cap["Z"]]
    F_bot = orient_faces_ccw(P_bot, bot_cap["faces"])
    vmap_bot = [pt_to_idx[(P_bot[i][0], P_bot[i][1], -Z_bot[i])] for i in range(len(P_bot))]

    assert vmap_top[:3] == [0, 1, 2] and vmap_bot[:3] == [0, 1, 2]
    print(f"Verified exact 3D coordinate match: Top={len(vmap_top)}v/{len(F_top)}f, Bot={len(vmap_bot)}v/{len(F_bot)}f")

    build_order: list[str] = []

    # 1. Top (C+_1p)
    bo_top = emit_cap_modules(
        out_dir=os.path.join(CHAMP_DIR, "Top"),
        mod_prefix="Durer.Champions.Lens87ZeroDeg3.Top",
        namespace="Durer.Champions.Lens87ZeroDeg3.Top",
        A=1, B=1, n=len(P_top), n_rim=3, faces=F_top, P=P_top, Z=Z_top,
        proof=dag["cases"]["C+_1p"]["proof"],
        frame_expr="CapFrame.vertical",
    )
    build_order.extend(bo_top)

    # 2. Bot shared Data + GeomCert
    bot_dir = os.path.join(CHAMP_DIR, "Bot")
    bo_bot_geom, bot_int_edges, bot_nbrs, bot_leftF, bot_kaps = emit_bot_shared_geom(
        bot_dir, len(P_bot), 3, F_bot, P_bot, Z_bot
    )
    build_order.extend(bo_bot_geom)

    # 3. Sub-caps K1 and K2
    sub_info = {}
    for kname in ("K1", "K2"):
        sc = dag["subcaps"][kname]
        vmap_k = [int(v) for v in sc["vmap_in_bot"]]
        P_k = [P_bot[v] for v in vmap_k]
        Z_k = [Z_bot[v] for v in vmap_k]
        F_k = orient_faces_ccw(P_k, sc["faces"])
        fmap_k = find_face_embedding(F_k, F_bot, vmap_k)
        k_dir = os.path.join(bot_dir, kname)
        k_mp = f"Durer.Champions.Lens87ZeroDeg3.Bot.{kname}"
        bo_k = emit_cap_modules(
            out_dir=k_dir,
            mod_prefix=k_mp,
            namespace=k_mp,
            A=1, B=1, n=len(P_k), n_rim=3, faces=F_k, P=P_k, Z=Z_k,
            proof=sc["proof"],
            frame_expr="verticalNeg",
        )
        # Drop NoNet from K1/K2 build_order (we only need SubWit, not NoNet!)
        bo_k = [m for m in bo_k if not m.endswith(".NoNet")]
        orig_sh, rep_sh = compute_orig_and_replay_shard_meta(sc["proof"])
        subwit_mod = emit_subwit_module(k_dir, k_mp, k_mp, sc["proof"], orig_sh, rep_sh)
        bo_k.append(subwit_mod)
        build_order.extend(bo_k)
        int_edges_k, _, _, _, _, _, _ = compute_cap_combinatorics(len(P_k), 3, F_k)
        adj_k = set()
        for u, v in int_edges_k:
            adj_k.add((u, v))
            adj_k.add((v, u))
        sub_info[kname] = (vmap_k, fmap_k, adj_k)

    # 4. Bot/EmbedCert.lean (K1/K2 embeddings + 0-hint C-_1p!)
    embed_mod = emit_embed_cert(
        bot_dir,
        sub_info["K1"][0], sub_info["K1"][1],
        sub_info["K2"][0], sub_info["K2"][1],
    )
    build_order.append(embed_mod)

    # 5. Bot/AB, Bot/BC, Bot/CA (2-piece cases)
    for cname, key, (r1, r2, r3) in [
        ("AB", "C-_AB", (0, 1, 2)),
        ("BC", "C-_BC", (1, 2, 0)),
        ("CA", "C-_CA", (2, 0, 1)),
    ]:
        def _entry_edges(kname):
            vm, _, adj_k = sub_info[kname]
            out = []
            for b in range(3):
                fb = vm[b]
                if fb != r1 and fb != r3:
                    for u in range(3, len(vm)):
                        if (b, u) in adj_k:
                            out.append((fb, vm[u]))
            return out

        bo_case = emit_2p_case_modules(
            case_name=cname, r1=r1, r2=r2, r3=r3,
            n=len(P_bot), faces=F_bot, P=P_bot, kaps=bot_kaps,
            nbrs=bot_nbrs, leftF=bot_leftF,
            k1_entry_edges=_entry_edges("K1"),
            k2_entry_edges=_entry_edges("K2"),
            proof=dag["cases"][key]["proof"],
        )
        build_order.extend(bo_case)

    # 6. MeshData + PolyCert0..9 + PolytopeCert
    rim_face_top = find_rim_faces(F_top)
    rim_face_bot = find_rim_faces(F_bot)
    bo_poly = emit_mesh_and_poly_certs(c3, vmap_top, vmap_bot, rim_face_top, rim_face_bot)
    build_order.extend(bo_poly)

    # 7. Top-level Lens87ZeroDeg3.lean
    top_mod = emit_top_level_champion()
    build_order.append(top_mod)

    bo_path = os.path.join(CHAMP_DIR, "build_order.txt")
    write_if_changed(bo_path, "\n".join(build_order) + "\n")
    print(f"\nGenerated {len(build_order)} Lean modules! Build order written to {bo_path}")


if __name__ == "__main__":
    main()
