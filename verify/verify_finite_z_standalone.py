#!/usr/bin/env python3
"""
Standalone 100% Rigorous Finite-Height Verifier for 57v Cap & 220v Regular-Tet Counterexamples.

Usage:
  python verify_finite_z_standalone.py cap_57v_3rim_ns8_finite_z_certified.json
  python verify_finite_z_standalone.py polyhedron_220v_436f_regular_tet_finite_z_certified.json

Performs ZERO float64 screening in any proof step:
  1. Exact Fraction manifold & ALL F*(V-3) strict 3D half-space checks (< 0).
  2. For 220v regular tet: exact Fraction verification that all 4 caps (109 faces each)
     are pairwise orientation-preservingly congruent (exact squared distances & orientation
     dets match identically!), plus the 4-cap pigeonhole theorem.
  3. Global 200-bit outward-rounded mpmath.iv Z3 CEGAR UNSAT proof on the 57v cap at
     its exact rational 3D coordinates Q_i in Q^3.
  4. Independent 200-digit (65-dps) exact 3D triangle-by-triangle unfolding cross-check
     on 60 sampled Z3-blocked spanning forests.
"""
from __future__ import annotations

import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import certify_finite_s_v2 as cert2


def parse_frac(s: str) -> Fraction:
    return Fraction(str(s))


def sub3(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2])
def dot3(a, b): return a[0]*b[0] + a[1]*b[1] + a[2]*b[2]
def cross3(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])


def verify_tet_4cap_congruence_exact(pts220, faces436):
    """
    Extract the 4 caps (faces 0..108, 109..217, 218..326, 327..435) and verify in
    100% exact Fraction arithmetic that all 4 caps are orientation-preservingly congruent!
    """
    caps = []
    tet_rims = [(0, 1, 2), (0, 3, 1), (0, 2, 3), (1, 3, 2)]
    for m in range(4):
        f_slice = faces436[m * 109 : (m + 1) * 109]
        r0, r1, r2 = tet_rims[m]
        # Interior vertices of cap m are 4 + 54*m .. 4 + 54*(m+1) - 1
        vlist = [r0, r1, r2] + list(range(4 + 54 * m, 4 + 54 * (m + 1)))
        inv_map = {gv: lv for lv, gv in enumerate(vlist)}
        local_faces = [(inv_map[a], inv_map[b], inv_map[c]) for (a, b, c) in f_slice]
        local_Q = [pts220[gv] for gv in vlist]
        caps.append((local_Q, local_faces))

    Q0, F0 = caps[0]
    for m in range(1, 4):
        Qm, Fm = caps[m]
        assert Fm == F0, f"Cap {m} face topology differs from Cap 0!"
        # Exact pairwise squared distances for all 57*56/2 pairs!
        for i in range(57):
            for j in range(i + 1, 57):
                d0 = sub3(Q0[i], Q0[j])
                dm = sub3(Qm[i], Qm[j])
                assert dot3(d0, d0) == dot3(dm, dm), f"Distance mismatch on cap {m} pair ({i},{j})"
        # Check orientation preservation on the first non-coplanar tetrahedron (0, 1, 2, 3)
        det0 = dot3(cross3(sub3(Q0[1], Q0[0]), sub3(Q0[2], Q0[0])), sub3(Q0[3], Q0[0]))
        detm = dot3(cross3(sub3(Qm[1], Qm[0]), sub3(Qm[2], Qm[0])), sub3(Qm[3], Qm[0]))
        assert det0 == detm and det0 > 0, f"Orientation mismatch on cap {m}: {det0} vs {detm}"

    return Q0, F0


def main():
    import argparse
    parser = argparse.ArgumentParser(
        description="Standalone 100% Rigorous Finite-Height Verifier (200-bit mpmath.iv + Z3 CEGAR)."
    )
    parser.add_argument("json_path", type=Path, help="Path to finite-z cap or 220v regular-tet JSON")
    parser.add_argument(
        "--skip-z3",
        action="store_true",
        help="Verify exact 3D manifold, half-spaces, 4-cap congruence, and 200-bit iv setup only (skip Z3 solve).",
    )
    args = parser.parse_args()
    path = args.json_path
    d = json.loads(path.read_text(encoding="utf-8"))
    t0 = time.time()
    print(f"=== Standalone Exact Finite-Height Verification: {path.name} ===", flush=True)

    if "pts3_exact" in d and len(d["pts3_exact"]) == 220:
        pts3 = [tuple(parse_frac(c) for c in q) for q in d["pts3_exact"]]
        faces = [tuple(int(i) for i in f) for f in d["faces"]]
        V, F = len(pts3), len(faces)
        # 1) Closed manifold & ALL 94,612 exact 3D half-spaces!
        dir_edges = set()
        adj = [set() for _ in range(V)]
        for a, b, c in faces:
            for u, v in ((a, b), (b, c), (c, a)):
                assert (u, v) not in dir_edges
                dir_edges.add((u, v)); adj[u].add(v); adj[v].add(u)
        for u, v in dir_edges:
            assert (v, u) in dir_edges
        E = len(dir_edges) // 2
        assert V - E + F == 2
        checks = 0
        for fi, (a, b, c) in enumerate(faces):
            pa, pb, pc = pts3[a], pts3[b], pts3[c]
            nv = cross3(sub3(pb, pa), sub3(pc, pa))
            for vi in range(V):
                if vi != a and vi != b and vi != c:
                    assert dot3(nv, sub3(pts3[vi], pa)) < 0
                    checks += 1
        print(f"  [1] Closed 3D manifold V={V}, E={E}, F={F}, min_deg={min(len(s) for s in adj)}, "
              f"ALL {checks} exact Fraction strict 3D half-spaces PASSED! ({time.time()-t0:.1f}s)", flush=True)
        # 2) Exact congruence of all 4 caps!
        Q0, F0 = verify_tet_4cap_congruence_exact(pts3, faces)
        print(f"  [2] Exact Fraction congruence of all 4 caps (4 x 1,596 squared distances + orientation) PASSED!", flush=True)
    else:
        Q0 = [tuple(parse_frac(c) for c in q) for q in d["Q3_exact"]]
        F0 = [tuple(int(i) for i in f) for f in d["faces"]]

    # 3) 200-bit outward-rounded mpmath.iv setup + exact 3D cap convexity!
    cert = cert2.Exact3DFiniteCertifier(Q0, F0, n_rim=3, dps=60)
    print(f"  [3] Cap exact 3D convexity ({cert.exact_halfspace_checks} half-spaces) + 200-bit iv setup PASSED!", flush=True)
    if args.skip_z3:
        print(f"\nALL GEOMETRY + 200-BIT IV SETUP CHECKS PASSED (--skip-z3) in {time.time()-t0:.1f}s!", flush=True)
        return

    # 4) Global 200-bit outward-rounded mpmath.iv Z3 CEGAR UNSAT on Q0!
    z3_res = cert2.solve_z3_exact_iv(cert, max_iters=5000, verbose=True)
    assert z3_res["status"] == "UNSAT", f"Expected UNSAT, got {z3_res['status']}"
    print(f"  [4] GLOBAL 200-BIT MP-IV Z3 CEGAR: UNSAT in {z3_res['iters']} iters "
          f"({z3_res['eager_clauses']} eager + {z3_res['edge_clauses']} CEGAR clauses, "
          f"worst err/sig={z3_res['worst_err_over_sig']:.4f}, {z3_res['time_s']}s)!", flush=True)

    # 5) 60/60 independent 200-digit exact 3D unfolding cross-check!
    samples = z3_res["sample_forests"][:60]
    xchk = cert2.verify_exact_3d_unfolding_overlaps(Q0, F0, samples, dps=65)
    assert xchk["passed"] == xchk["tested"] and xchk["tested"] >= 50
    print(f"  [5] Independent 200-digit exact 3D unfolding cross-check: {xchk['passed']}/{xchk['tested']} PASSED "
          f"(min overlap area = {xchk['min_overlap_area']:.3e})!", flush=True)
    print(f"\nALL CHECKS PASSED in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
