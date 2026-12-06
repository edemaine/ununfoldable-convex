#!/usr/bin/env python3
"""
Standalone, Builder-Independent, ZERO-Float64 Exact Fraction + Outward-Rounded mpmath.iv
+ 300-Digit Full-Closed-Polyhedron Wilson Spanning Tree Disk Auditor for Round 12 Track 2:
  - Record A: 104v / 204f Zero-Deg-3 Regular Tetrahedron (min_deg = 4)
  - Record B: 87v / 170f Zero-Deg-3 Closed 2-Cap Lens (min_deg = 4)

Verifies directly from disk with ZERO trust:
  1) Exact Fraction closed 3D manifold (V - E + F = 2, min_deg = 4, num_deg3 = 0)
     & ALL F*(V-3) exact LCM-integer strict 3D half-spaces < 0 (20,604 for 104v; 14,280 for 87v)
  2) Exact Fraction 4-cap orientation-preserving Euclidean congruence for 104v (4 x 378 distances + orientation)
     and exact cap-to-3D coordinate matching for 87v
  3) Outward-rounded mpmath.iv global Z3 CEGAR UNSAT (strictly right-bank allow_global=False in 2-piece):
     - Cap 0 1p for 104v (worst err/sig < 1.0)
     - ALL 5 Dual-Tree classes (C_+ 1p, C_- 1p, AB, BC, CA) for 87v (worst err/sig < 1.0)
  4) Independent 160-dps+ exact 3D cap unfolding cross-checks (60/60 for 104v; 95/95 = 30+65 for 87v)
  5) Independent 300-dps FULL CLOSED 3D POLYHEDRON Wilson spanning tree cross-checks (60/60!)
     using the literal finite-height 3D coordinates pts3 from disk!
  6) Exported 1:1 100mm .obj and .stl watertight manifold check!
"""
from __future__ import annotations

import argparse
import json
import struct
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

VERIFY_DIR = Path(__file__).resolve().parent
REPO_ROOT = VERIFY_DIR.parent
if str(VERIFY_DIR) not in sys.path:
    sys.path.insert(0, str(VERIFY_DIR))

import verify_all as va
import verify_r8_finite_z as vr8
import audit_r10_noncap_small_v as aud10

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)


def check_mesh_files(json_path: Path, expected_V: int, expected_F: int) -> dict:
    stem = json_path.stem
    search_dirs = [json_path.parent, REPO_ROOT / "models"]
    obj_p = next((d / f"{stem}_1to1_100mm.obj" for d in search_dirs if (d / f"{stem}_1to1_100mm.obj").exists()), None)
    stl_p = next((d / f"{stem}_1to1_100mm.stl" for d in search_dirs if (d / f"{stem}_1to1_100mm.stl").exists()), None)
    assert obj_p is not None and obj_p.exists(), f"Missing OBJ for {stem} in {search_dirs}"
    assert stl_p is not None and stl_p.exists(), f"Missing STL for {stem} in {search_dirs}"

    v_cnt = 0
    f_list = []
    for line in obj_p.read_text(encoding="utf-8").splitlines():
        if line.startswith("v "):
            v_cnt += 1
        elif line.startswith("f "):
            parts = [int(tok.split("/")[0]) - 1 for tok in line.split()[1:4]]
            f_list.append(tuple(parts))
    assert v_cnt == expected_V and len(f_list) == expected_F, f"OBJ mismatch: V={v_cnt}, F={len(f_list)}"
    dir_edges = Counter()
    for a, b, c in f_list:
        dir_edges[(a, b)] += 1; dir_edges[(b, c)] += 1; dir_edges[(c, a)] += 1
    assert all(c == 1 for c in dir_edges.values())
    assert all((v, u) in dir_edges for (u, v) in dir_edges)

    raw = stl_p.read_bytes()
    stl_tris = struct.unpack("<I", raw[80:84])[0]
    assert stl_tris == expected_F and len(raw) == 84 + 50 * expected_F, f"STL mismatch: tris={stl_tris}, bytes={len(raw)}"
    return {"obj": obj_p.name, "stl": stl_p.name, "V": v_cnt, "F": expected_F, "watertight": True}


def audit_104v(path: Path, n_wilson: int = 60, wilson_dps: int = 300) -> dict:
    t0 = time.time()
    d = json.loads(path.read_text(encoding="utf-8"))
    print(f"\n======================================================================")
    print(f"  R12 STANDALONE ZERO-TRUST AUDITOR (104v REGTET): {path.name}")
    print(f"======================================================================", flush=True)

    pts3 = [tuple(va.parse_frac(c) for c in pt) for pt in d["pts3_exact"]]
    faces3 = [tuple(int(i) for i in f) for f in d["faces"]]
    m3 = vr8.verify_closed_3d_exact(pts3, faces3)
    assert m3["V"] == 104 and m3["E"] == 306 and m3["F"] == 204 and m3["min_deg"] == 4 and m3["num_deg3"] == 0
    assert m3["halfspace_checks"] == 204 * 101 == 20604
    print(f"  [1] Closed 3D Manifold: V={m3['V']}, E={m3['E']}, F={m3['F']}, Euler=2, min_deg={m3['min_deg']}, num_deg3=0", flush=True)
    print(f"      ALL {m3['halfspace_checks']:,} exact LCM-integer strict 3D half-spaces < 0 PASSED! ({m3['time_s']}s)", flush=True)

    cap_V, cap_F = 28, 51
    int_per = cap_V - 3
    tet_rims = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
    caps = []
    for m in range(4):
        f_slice = faces3[m * cap_F : (m + 1) * cap_F]
        r0, r1, r2 = tet_rims[m]
        vlist = [r0, r1, r2] + list(range(4 + int_per * m, 4 + int_per * (m + 1)))
        imap = {gv: lv for lv, gv in enumerate(vlist)}
        caps.append(([pts3[gv] for gv in vlist], [(imap[a], imap[b], imap[c]) for a, b, c in f_slice]))
    Q0, F0 = caps[0]
    for m in range(1, 4):
        Qm, Fm = caps[m]
        assert Fm == F0
        for i in range(cap_V):
            for j in range(i + 1, cap_V):
                d0 = va.sub3(Q0[i], Q0[j]); dm = va.sub3(Qm[i], Qm[j])
                assert va.dot3(d0, d0) == va.dot3(dm, dm)
        det0 = va.dot3(va.cross3(va.sub3(Q0[1], Q0[0]), va.sub3(Q0[2], Q0[0])), va.sub3(Q0[3], Q0[0]))
        detm = va.dot3(va.cross3(va.sub3(Qm[1], Qm[0]), va.sub3(Qm[2], Qm[0])), va.sub3(Qm[3], Qm[0]))
        assert det0 == detm and det0 > 0
    print(f"  [2] Exact Fraction orientation-preserving congruence of ALL 4 28v caps (4 x 378 dists + orientation) PASSED!", flush=True)

    use_dps = int(d["required_dps"])
    cert = vr8.ExactR8Certifier(Q0, F0, n_rim=3, dps=use_dps)
    ivc = d.get("iv_certificate") or {}
    res = vr8.solve_z3_1piece_iv(
        cert, allow_fans=True, max_iters=2000, verbose=False, label="Audit_104v_Cap0",
        hint_edge_clauses=ivc.get("edges"), hint_fan_clauses=ivc.get("fans"),
    )
    assert res["status"] == "UNSAT" and res["worst_err_over_sig"] < 1.0
    print(f"  [3] Global {use_dps}-dps mpmath.iv Z3 CEGAR UNSAT: it={res['iters']}, e={res['edge_clauses']}, f={res['fan_clauses']}, wr={res['worst_err_over_sig']:.4f}, t={res['time_s']}s!", flush=True)

    samples = list(res["sample_forests"][:30])
    if len(samples) < 60:
        samples.extend(vr8.sample_random_valid_forests(cert, 60 - len(samples), seed=12104))
    x_dps = max(use_dps + 40, 160)
    xchk = vr8.verify_exact_3d_unfolding_overlaps(Q0, F0, samples[:60], dps=x_dps)
    assert xchk["passed"] == xchk["tested"] == 60
    print(f"  [4] Independent {x_dps}-dps Cap 0 exact 3D unfolding cross-check: {xchk['passed']}/{xchk['tested']} PASSED (min_area={xchk['min_overlap_area_str']})!", flush=True)

    wres = aud10.check_300dps_full_closed_polyhedron_wilson(pts3, faces3, n_trees=n_wilson, dps=wilson_dps, seed=20261206)
    assert wres["passed"] == wres["tested"] == n_wilson
    print(f"  [5] Independent {wilson_dps}-dps FULL CLOSED 3D POLYHEDRON Wilson cross-check: {wres['passed']}/{wres['tested']} PASSED (cut_hits={wres['cut_edge_hits']}, other_hits={wres['other_hits']}, min_area={wres['min_overlap_area_str']}, t={wres['time_s']}s)!", flush=True)

    mesh = check_mesh_files(path, 104, 204)
    print(f"  [6] Watertight 1:1 100mm meshes verified: {mesh['obj']}, {mesh['stl']}", flush=True)
    print(f"ALL CHECKS PASSED for {path.name} in {time.time()-t0:.1f}s!", flush=True)
    return {"file": path.name, "status": "ALL CHECKS PASSED", "manifold": m3, "z3_iv": res["worst_err_over_sig"], "cap_crosscheck": xchk, "wilson_300dps": wres, "mesh": mesh}


def audit_87v(path: Path, n_wilson: int = 60, wilson_dps: int = 300) -> dict:
    t0 = time.time()
    d = json.loads(path.read_text(encoding="utf-8"))
    print(f"\n======================================================================")
    print(f"  R12 STANDALONE ZERO-TRUST AUDITOR (87v LENS): {path.name}")
    print(f"======================================================================", flush=True)

    c3 = d["closed_3d_finite_z"]
    pts3 = [tuple(va.parse_frac(c) for c in q) for q in c3["pts3"]]
    faces3 = [tuple(int(i) for i in f) for f in c3["faces"]]
    s_top = va.parse_frac(d["s_top"])
    s_bot = va.parse_frac(d["s_bot"])
    m3 = vr8.verify_closed_3d_exact(pts3, faces3)
    assert m3["V"] == 87 and m3["E"] == 255 and m3["F"] == 170 and m3["min_deg"] == 4 and m3["num_deg3"] == 0
    assert m3["halfspace_checks"] == 170 * 84 == 14280
    print(f"  [1] Closed 3D Manifold: V={m3['V']}, E={m3['E']}, F={m3['F']}, Euler=2, min_deg={m3['min_deg']}, num_deg3=0", flush=True)
    print(f"      ALL {m3['halfspace_checks']:,} exact LCM-integer strict 3D half-spaces < 0 PASSED! ({m3['time_s']}s)", flush=True)

    tc, bc = d["top_cap"], d["bot_cap"]
    Pt = [(va.parse_frac(x), va.parse_frac(y)) for x, y in tc["P"]]
    Zt = [va.parse_frac(z) for z in tc["Z"]]
    Ft = [tuple(int(i) for i in f) for f in tc["faces"]]
    Pb = [(va.parse_frac(x), va.parse_frac(y)) for x, y in bc["P"]]
    Zb = [va.parse_frac(z) for z in bc["Z"]]
    Fb = [tuple(int(i) for i in f) for f in bc["faces"]]

    Qt = [(p[0], p[1], s_top * z) for p, z in zip(Pt, Zt)]
    Qb = [(p[0], p[1], s_bot * z) for p, z in zip(Pb, Zb)]
    pts3_set = set(pts3)
    for q in Qt: assert q in pts3_set
    for q in Qb: assert (q[0], q[1], -q[2]) in pts3_set
    print(f"  [2] Exact cap-to-3D coordinate consistency PASSED (top={len(Pt)}v, bot={len(Pb)}v)!", flush=True)

    use_dps = int(d["required_dps"])
    cert_t = vr8.ExactR8Certifier(Qt, Ft, n_rim=3, dps=use_dps)
    cert_b = vr8.ExactR8Certifier(Qb, Fb, n_rim=3, dps=use_dps)
    ivc = d.get("iv_certificate") or {}

    r_t1 = vr8.solve_z3_1piece_iv(
        cert_t, allow_fans=True, label="Audit_87v_C+_1p",
        hint_edge_clauses=ivc.get("C+_1p", {}).get("edges"),
        hint_fan_clauses=ivc.get("C+_1p", {}).get("fans"),
    )
    assert r_t1["status"] == "UNSAT" and r_t1["worst_err_over_sig"] < 1.0
    print(f"  [3a] C_+ 1-piece UNSAT ({use_dps}-dps): it={r_t1['iters']}, e={r_t1['edge_clauses']}, f={r_t1['fan_clauses']}, wr={r_t1['worst_err_over_sig']:.4f}, t={r_t1['time_s']}s", flush=True)

    r_b1 = vr8.solve_z3_1piece_iv(
        cert_b, allow_fans=True, label="Audit_87v_C-_1p",
        hint_edge_clauses=ivc.get("C-_1p", {}).get("edges"),
        hint_fan_clauses=ivc.get("C-_1p", {}).get("fans"),
    )
    assert r_b1["status"] == "UNSAT" and r_b1["worst_err_over_sig"] < 1.0
    print(f"  [3b] C_- 1-piece UNSAT ({use_dps}-dps): it={r_b1['iters']}, e={r_b1['edge_clauses']}, f={r_b1['fan_clauses']}, wr={r_b1['worst_err_over_sig']:.4f}, t={r_b1['time_s']}s", flush=True)

    phubs = [3] + sorted([v for v in range(4, len(Pb)) if len(cert_b.fans[v]) >= 8], key=lambda v: -len(cert_b.fans[v]))[:4]
    samples_b = list(r_b1["sample_forests"][:20])
    r_b2 = {}
    for (r1, r2, pname) in [(0, 1, "AB"), (1, 2, "BC"), (2, 0, "CA")]:
        rb2 = vr8.solve_z3_2piece_iv(
            cert_b, r1, r2, priority_hubs=phubs, label=f"Audit_87v_C-_{pname}",
            hint_edge_clauses=ivc.get(f"C-_{pname}", {}).get("edges"),
        )
        assert rb2["status"] == "UNSAT" and rb2["worst_err_over_sig"] < 1.0
        print(f"  [3c] C_- 2-piece {pname} UNSAT ({use_dps}-dps, allow_global=False): it={rb2['iters']}, e={rb2['edge_clauses']}, f={rb2['fan_clauses']}, wr={rb2['worst_err_over_sig']:.4f}, t={rb2['time_s']}s", flush=True)
        r_b2[pname] = rb2
        samples_b.extend(rb2["sample_forests"][:15])

    samples_t = list(r_t1["sample_forests"][:30])
    if len(samples_t) < 30:
        samples_t.extend(vr8.sample_random_valid_forests(cert_t, 30 - len(samples_t), seed=12087))
    if len(samples_b) < 65:
        samples_b.extend(vr8.sample_random_valid_forests(cert_b, 65 - len(samples_b), seed=12088))

    x_dps = max(use_dps + 40, 160)
    x_t = vr8.verify_exact_3d_unfolding_overlaps(Qt, Ft, samples_t[:30], dps=x_dps)
    x_b = vr8.verify_exact_3d_unfolding_overlaps(Qb, Fb, samples_b[:65], dps=x_dps)
    assert x_t["passed"] == x_t["tested"] == 30
    assert x_b["passed"] == x_b["tested"] == 65
    print(f"  [4] Independent {x_dps}-dps exact 3D cap cross-check: C_+={x_t['passed']}/{x_t['tested']} (min_area={x_t['min_overlap_area_str']}), "
          f"C_-={x_b['passed']}/{x_b['tested']} (min_area={x_b['min_overlap_area_str']}) [95/95 PASSED!]", flush=True)

    wres = aud10.check_300dps_full_closed_polyhedron_wilson(pts3, faces3, n_trees=n_wilson, dps=wilson_dps, seed=20261206)
    assert wres["passed"] == wres["tested"] == n_wilson
    print(f"  [5] Independent {wilson_dps}-dps FULL CLOSED 3D POLYHEDRON Wilson cross-check (literal pts3!): "
          f"{wres['passed']}/{wres['tested']} PASSED (cut_hits={wres['cut_edge_hits']}, other_hits={wres['other_hits']}, min_area={wres['min_overlap_area_str']}, t={wres['time_s']}s)!", flush=True)

    mesh = check_mesh_files(path, 87, 170)
    print(f"  [6] Watertight 1:1 100mm meshes verified: {mesh['obj']}, {mesh['stl']}", flush=True)
    print(f"ALL CHECKS PASSED for {path.name} in {time.time()-t0:.1f}s!", flush=True)
    return {
        "file": path.name, "status": "ALL CHECKS PASSED", "manifold": m3,
        "worst_err_over_sig_all5": max(r_t1["worst_err_over_sig"], r_b1["worst_err_over_sig"], *(r_b2[p]["worst_err_over_sig"] for p in ("AB", "BC", "CA"))),
        "cap_crosscheck": {"top": x_t, "bot": x_b}, "wilson_300dps": wres, "mesh": mesh,
    }


def audit_path(path: Path, n_wilson: int = 60, wilson_dps: int = 300) -> dict:
    d = json.loads(path.read_text(encoding="utf-8"))
    if "closed_3d_finite_z" in d:
        return audit_87v(path, n_wilson=n_wilson, wilson_dps=wilson_dps)
    elif "pts3_exact" in d:
        return audit_104v(path, n_wilson=n_wilson, wilson_dps=wilson_dps)
    raise ValueError(f"Unrecognized Round 12 Track 2 JSON schema: {path}")


def main():
    champions = REPO_ROOT / "examples" / "champions"
    ap = argparse.ArgumentParser(
        description="Standalone ZERO-float64 266-bit mpmath.iv + 300-dps Closed-3D Auditor for Round 12 87v & 104v."
    )
    ap.add_argument("paths", nargs="*", type=Path, help="Optional JSON path(s) to audit (default: both 104v and 87v champions).")
    ap.add_argument("--only", choices=["104v", "87v", "both"], default="both")
    ap.add_argument("--n-wilson", type=int, default=60)
    ap.add_argument("--wilson-dps", type=int, default=300)
    ap.add_argument("--write-report", type=Path, default=None)
    args = ap.parse_args()

    targets: list[Path] = []
    if args.paths:
        targets = [p.resolve() for p in args.paths]
    else:
        if args.only in ("104v", "both"):
            targets.append(champions / "polyhedron_104v_204f_regtet_zerodeg3_r12_finite_z_certified.json")
        if args.only in ("87v", "both"):
            targets.append(champions / "polyhedron_87v_170f_zerodeg3_r12_finite_z_certified.json")

    report = {}
    for p in targets:
        report[p.stem] = audit_path(p, n_wilson=args.n_wilson, wilson_dps=args.wilson_dps)

    if args.write_report is not None:
        args.write_report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"\nALL CHECKS PASSED! Saved report to {args.write_report}", flush=True)
    else:
        print(f"\nALL CHECKS PASSED ({len(targets)}/{len(targets)})!", flush=True)


if __name__ == "__main__":
    main()
